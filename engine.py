"""Движок личного SMM-менеджера: разбирает материалы, придумывает и монтирует контент,
публикует в Instagram по расписанию, снимает статистику и учится на ней.
Все материалы и черновики хранятся в ветке data в зашифрованном виде (AES-256-GCM)."""
import base64, gzip, io, json, math, os, random, re, subprocess, sys, tempfile, time, traceback, uuid, wave
from datetime import datetime, timedelta, timezone
from pathlib import Path
from zoneinfo import ZoneInfo
import numpy as np, requests
from cryptography.hazmat.primitives.ciphers.aead import AESGCM
from PIL import Image, ImageDraw, ImageEnhance, ImageFilter, ImageFont, ImageOps
try:
    import pillow_heif; pillow_heif.register_heif_opener()
except Exception: pass

E = os.environ.get
REPO = E("GITHUB_REPOSITORY", "")
GH_API = E("GH_API", "https://api.github.com"); RAW = E("RAW_BASE", "https://raw.githubusercontent.com")
GEM = E("GEM_API", "https://generativelanguage.googleapis.com/v1beta")
IG = E("IG_API", "https://graph.instagram.com"); IGV = IG + "/v25.0"
RUP = E("RUPLOAD", "https://rupload.facebook.com")
FAST = bool(E("SMM_TEST"))
PART = 20 * 1024 * 1024
FEED, TALL = (1080, 1350), (1080, 1920)
TMP = Path(tempfile.mkdtemp(prefix="smm"))
now = lambda: datetime.now(timezone.utc)
iso = lambda d: d.astimezone(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
dt = lambda s: datetime.fromisoformat(s.replace("Z", "+00:00"))
nid = lambda: uuid.uuid4().hex[:10]
clamp = lambda v, a, b: max(a, min(b, v))

class AIError(Exception): pass
class IGError(Exception):
    def __init__(s, msg, code=0): super().__init__(msg); s.code = code

# ---------- шифрование и хранилище ----------
_k = E("STUDIO_KEY", "").strip()
AES = AESGCM(base64.urlsafe_b64decode(_k + "=" * (-len(_k) % 4))) if _k else None
def enc(b): iv = os.urandom(12); return iv + AES.encrypt(iv, b, None)
def dec(b): return AES.decrypt(b[:12], b[12:], None)

class Hub:
    def __init__(s):
        s.h = requests.Session(); s.h.headers.update({"Authorization": "Bearer " + E("GITHUB_TOKEN", ""), "X-GitHub-Api-Version": "2022-11-28"})
        s.files, s.dirty, s.left = {}, False, 1000; s.known = set()
        r = s.q("GET", "git/ref/heads/data", ok404=True)
        if r: s.files = s.tree(r["object"]["sha"])
    def q(s, m, p, j=None, ok404=False, raw=False):
        for i in range(4):
            try: r = s.h.request(m, f"{GH_API}/repos/{REPO}/{p}", json=j, timeout=180, headers={"Accept": "application/vnd.github.raw+json" if raw else "application/vnd.github+json"})
            except requests.RequestException:
                if i == 3: raise
                time.sleep(3 * i + 2); continue
            s.left = int(r.headers.get("x-ratelimit-remaining", s.left))
            if r.status_code == 404 and ok404: return None
            if r.status_code in (403, 429, 500, 502, 503) and i < 3: time.sleep(5 * (i + 1)); continue
            if not r.ok: raise RuntimeError(f"GitHub {m} {p}: {r.status_code} {r.text[:200]}")
            return r.content if raw else (r.json() if r.content else {})
    def tree(s, commit):
        t = s.q("GET", f"git/commits/{commit}")["tree"]["sha"]
        return {e["path"]: e["sha"] for e in s.q("GET", f"git/trees/{t}?recursive=1")["tree"] if e["type"] == "blob"}
    def blob(s, sha): return s.q("GET", f"git/blobs/{sha}", raw=True)
    def mkblob(s, b): return s.q("POST", "git/blobs", {"content": base64.b64encode(b).decode(), "encoding": "base64"})["sha"]
    def commit(s, files, msg):
        t = s.q("POST", "git/trees", {"tree": [{"path": p, "mode": "100644", "type": "blob", "sha": h} for p, h in files.items()]})
        return s.q("POST", "git/commits", {"message": msg, "tree": t["sha"], "parents": []})["sha"]
    def setref(s, name, sha):
        if name in s.known: s.q("PATCH", f"git/refs/heads/{name}", {"sha": sha, "force": True}); return
        if s.q("GET", f"git/ref/heads/{name}", ok404=True): s.q("PATCH", f"git/refs/heads/{name}", {"sha": sha, "force": True})
        else: s.q("POST", "git/refs", {"ref": f"refs/heads/{name}", "sha": sha})
        s.known.add(name)
    def delref(s, name): s.known.discard(name); s.q("DELETE", f"git/refs/heads/{name}", ok404=True)
    # зашифрованные файлы, большие — частями
    def put(s, path, b):
        s.rm(path); e = enc(b); n = max(1, math.ceil(len(e) / PART))
        for i in range(n): s.files[f"{path}.{i}"] = s.mkblob(e[i * PART:(i + 1) * PART])
        s.dirty = True; return n
    def get(s, path):
        o, i = b"", 0
        while f"{path}.{i}" in s.files: o += s.blob(s.files[f"{path}.{i}"]); i += 1
        if not o: raise FileNotFoundError(path)
        return dec(o)
    def rm(s, path):
        for p in [p for p in s.files if p.rsplit(".", 1)[0] == path]: del s.files[p]; s.dirty = True
    def public(s, blobs):
        """Временно выкладывает готовые файлы открыто: Instagram забирает их по ссылке."""
        d = nid(); fs = {f"{d}/{i}.{x}": s.mkblob(b) for i, (b, x) in enumerate(blobs)}
        c = s.commit(fs, "pub"); s.setref("pub", c); return [f"{RAW}/{REPO}/{c}/{p}" for p in fs]

gunz = lambda b: gzip.decompress(b) if b[:2] == b"\x1f\x8b" else b
hub = S = K = None
PROFILE = {"name": "", "topic": "", "audience": "", "known": "", "tone": "живой, искренний, без пафоса", "taboo": "", "goal": "", "city": "", "tz": "Europe/Moscow",
           "week": {"reel": 4, "carousel": 2, "post": 1, "story": 7}, "autopilot": True, "look": "natural", "font": "modern", "color": "#e8311a", "ready": False, "auto": True, "fix": ""}
def load():
    global hub, S, K
    hub = Hub()
    S = json.loads(gunz(hub.get("state"))) if "state.0" in hub.files else {}
    K = json.loads(hub.get("keys")) if "keys.0" in hub.files else {}
    for k, v in {"assets": [], "items": [], "strategy": {}, "growth": {"followers": [], "learn": [], "report": ""}, "account": {}, "history": [], "done": [], "log": [], "last": {}, "refs": [], "people": [], "packs": {}, "portrait": {}, "ban": {"p": [], "v": 0}, "nude": 0}.items(): S.setdefault(k, v)
    for a in S["assets"]:                                  # разбор первой версии не знал о людях в кадре — повторяем
        if a.get("ai") and a["type"] != "audio" and "ppl" not in a["ai"]: a.pop("ai"); a["tries"] = 0
    S["profile"] = {**PROFILE, **S.get("profile", {})}
def save(work=""):
    S["work"], S["seen"] = work, iso(now()); S["log"] = S["log"][-60:]; S["done"] = S["done"][-400:]
    S["study"] = {"all": len(S["assets"]), "seen": sum(1 for a in S["assets"] if a.get("t") or a.get("ai") or a.get("drop") or a["type"] == "audio"), "deep": sum(1 for a in S["assets"] if a.get("ai")), "good": len(usable()), "guard": bool(GUARD), "nude": sum(1 for a in S["assets"] if a.get("drop") == NUDE), "banned": sum(1 for a in S["assets"] if a.get("drop") == "запретный альбом"), "people": sum(1 for a in S["assets"] if a.get("ai") and any(P(i) and P(i)["ok"] is None for i in a["ai"].get("ppl", []))), "bytes": size()}
    S["keys"] = {"ai": bool(K.get("ai")), "ig": bool(K.get("ig")), "igbad": K.get("igbad", ""), "aibad": K.get("aibad", "")}
    S["growth"]["hours"] = {k: {h: round(v, 2) for h, v in hours(k, now().astimezone(tz()).weekday()).items()} for k in ("reel", "story")}
    hub.put("state", gzip.compress(json.dumps(S, ensure_ascii=False, separators=(",", ":")).encode(), 6)); hub.setref("data", hub.commit(hub.files, "data")); hub.dirty = False
def say(*a):
    if FAST: print(*a, flush=True)                          # журнал Actions публичный, поэтому на сервере молчим
def log(t, bad=False): t = re.sub(r"(access_token|key)=[^&\s'\"]+", r"\1=…", t); say("*", t); S["log"].append({"t": iso(now()), "m": t[:300], "bad": bad})
A = lambda i: next((a for a in S["assets"] if a["id"] == i), None)
I = lambda i: next((x for x in S["items"] if x["id"] == i), None)
P = lambda i: next((x for x in S["people"] if x["id"] == i), None)
size = lambda: sum(p["b"] for p in S["packs"].values()) + sum(a.get("b", 0) for a in S["assets"])
BUDGET = 4 * 1024 ** 3                                     # больше держать в репозитории GitHub нельзя
tz = lambda: ZoneInfo(S["profile"].get("tz") or "Europe/Moscow")

# ---------- защита: обнажённое не хранится, не уходит в ИИ и не публикуется ----------
class Unsafe(Exception): pass
HARD = {"FEMALE_GENITALIA_EXPOSED", "MALE_GENITALIA_EXPOSED", "ANUS_EXPOSED", "BUTTOCKS_EXPOSED", "FEMALE_BREAST_EXPOSED"}
GUARD = None
def guard_up():
    """Без работающего детектора движок ничего не принимает и не публикует."""
    global GUARD
    try:
        from nudenet import NudeDetector
        d = NudeDetector(); p = TMP / "g0.jpg"; Image.new("RGB", (320, 320), (90, 120, 90)).save(p)
        if not isinstance(d.detect(str(p)), list): raise RuntimeError
        GUARD = d
    except Exception: say(traceback.format_exc()); GUARD = None
    return GUARD
def nude(im, zoom=True):
    """2 — обнажённое, 1 — спорное, 0 — чисто. Смотрим кадр целиком и четыре увеличенных фрагмента."""
    if not GUARD: raise Unsafe("детектор не запущен")
    im = im.convert("RGB"); im.thumbnail((1600, 1600)); W, H = im.size; v = [im]
    if zoom: v += [im.crop((int(x * W), int(y * H), int((x + .6) * W), int((y + .6) * H))) for x in (0, .4) for y in (0, .4)]
    top = 0
    for i, t in enumerate(v):
        p = TMP / f"g{i}.jpg"; t.save(p, quality=92)
        for z in GUARD.detect(str(p)):
            c, q = z["class"], z["score"]
            if c in HARD: top = max(top, 2 if q >= .35 else 1)
            elif c == "MALE_BREAST_EXPOSED" and q >= .5: top = max(top, 1)
        if top == 2: break
    return top
def nude_video(path, fps=1):
    d = TMP / ("gv" + nid()); d.mkdir(); top = 0
    try:
        ff("-i", path, "-vf", f"fps={fps},scale=640:640:force_original_aspect_ratio=decrease", "-q:v", "3", d / "%05d.jpg"); fs = sorted(d.glob("*.jpg"))
        if not fs: raise Unsafe("видео не проверено")
        for f in fs:
            top = max(top, nude(Image.open(f), zoom=False))
            if top == 2: break
    finally: subprocess.run(["rm", "-rf", str(d)])
    return top
def verify(blobs):
    """Последняя проверка готовых файлов — тех самых, что уйдут в Instagram."""
    for b, x in blobs:
        if x == "mp4": p = TMP / "final.mp4"; p.write_bytes(b); n = nude_video(p, 3)
        else: n = nude(Image.open(io.BytesIO(b)))
        if n == 2: raise Unsafe("в готовом кадре найдена обнажёнка")
NUDE = "обнажёнка"
def banned(ph): 
    h = int(ph, 16); return any((h ^ int(b, 16)).bit_count() <= 8 for b in S["ban"]["p"])
def purge(a, why):
    """Кадр убираем из хранилища совсем, вместе с превью."""
    if a.get("pk"):
        pid = a["pk"][0]; l = [x for x in S["assets"] if x is not a and x.get("pk", [0])[0] == pid]; o = b""
        for x in l: b = cut("pk", x["pk"]); x["pk"] = [pid, len(o), len(b)]; o += b
        if l: hub.put("pk/" + pid, o); (TMP / f"pk_{pid}").write_bytes(o); S["packs"][pid]["b"] = len(o)
        else: hub.rm("pk/" + pid); S["packs"].pop(pid, None)
    if a.get("tp"):
        pid, o, n = a["tp"]; b = bytearray(pfile("tp", pid).read_bytes()); b[o:o + n] = bytes(n); hub.put("tp/" + pid, bytes(b)); (TMP / f"tp_{pid}").write_bytes(b)
    hub.rm("a/" + a["id"]); hub.rm("t/" + a["id"])
    for k in ("pk", "tp", "b", "ai", "t"): a.pop(k, None)
    a["drop"] = why; S["refs"] = [i for i in S["refs"] if i != a["id"]]; p = _c.pop(a["id"], None); _tile.pop(a["id"], None)
    if p: p.unlink(missing_ok=True)
    for x in list(S["items"]):
        if a["id"] in x["used"] and x["status"] != "published": drop(x); S["items"].remove(x)
def rescan(limit=300):
    """Файлы, принятые прошлыми версиями, проверяем тем же детектором."""
    n = 0
    for a in [a for a in S["assets"] if a["type"] != "audio" and not a.get("g") and not a.get("drop")][:limit]:
        v = nude(opn(a)) if a["type"] == "photo" else nude_video(afile(a)); a["g"] = 1
        if v == 2: purge(a, NUDE); n += 1
        elif v: a["drop"] = "спорный кадр"
    if n: log(f"Нашёл и удалил обнажённых кадров: {n}")

# ---------- медиа ----------
def run(*a):
    r = subprocess.run([str(x) for x in a], capture_output=True)
    if r.returncode: raise RuntimeError("ffmpeg: " + r.stderr.decode(errors="ignore")[-400:])
    return r.stdout
def ff(*a): return run("ffmpeg", "-hide_banner", "-loglevel", "error", "-y", *a)
def probe(p): return json.loads(run("ffprobe", "-v", "error", "-show_streams", "-show_format", "-of", "json", p))
def jpg(im, q=92): b = io.BytesIO(); im.convert("RGB").save(b, "JPEG", quality=q, optimize=True); return b.getvalue()
SDR = "zscale=t=linear:npl=203,format=gbrpf32le,zscale=p=bt709,tonemap=hable:desat=0,zscale=t=bt709:m=bt709:r=tv,format=yuv420p"
def ingest(raw, name, mime):
    """Приводит исходник к рабочему формату, кладёт в библиотеку."""
    a = {"id": nid(), "name": name[:80], "added": iso(now()), "used": 0}; src = TMP / ("in_" + a["id"]); src.write_bytes(raw)
    if mime.startswith("audio"):
        o = TMP / "o.m4a"; ff("-i", src, "-vn", "-t", "240", "-c:a", "aac", "-b:a", "192k", "-ar", "48000", o)
        a.update(type="audio", dur=float(probe(o)["format"]["duration"]), ai={"desc": name}); hub.put("a/" + a["id"], o.read_bytes()); src.unlink(); return a
    im = None
    if not mime.startswith("video"):
        try: im = ImageOps.exif_transpose(Image.open(io.BytesIO(raw))).convert("RGB")
        except Exception: im = None
    if im:
        g = nude(im.copy()); a["g"] = 1
        if g == 2: src.unlink(); a.update(type="photo", drop=NUDE); return a
        if g: a["drop"] = "спорный кадр"
        im.thumbnail((2160, 2700), Image.LANCZOS); a.update(type="photo", w=im.width, h=im.height); hub.put("a/" + a["id"], jpg(im, 93))
    else:
        p = probe(src); v = next(s for s in p["streams"] if s["codec_type"] == "video"); o = TMP / "o.mp4"
        hdr = v.get("color_transfer") in ("arib-std-b67", "smpte2084")
        vf = (SDR + "," if hdr else "") + "scale='if(gt(iw,ih),-2,min(1080,iw))':'if(gt(iw,ih),min(1080,ih),-2)',fps=30,format=yuv420p"
        snd = any(s["codec_type"] == "audio" for s in p["streams"])
        ff("-i", src, "-t", "600", "-map", "0:v:0", *(["-map", "0:a:0"] if snd else []), "-vf", vf, "-c:v", "libx264", "-preset", "veryfast", "-crf", "20", "-maxrate", "12M", "-bufsize", "24M", *(["-c:a", "aac", "-b:a", "160k", "-ar", "48000", "-ac", "2"] if snd else []), "-map_metadata", "-1", "-movflags", "+faststart", o)
        g = nude_video(o); a["g"] = 1
        if g == 2: src.unlink(); o.unlink(); a.update(type="video", dur=0, drop=NUDE); return a
        if g: a["drop"] = "спорный кадр"
        q = probe(o); w = next(s for s in q["streams"] if s["codec_type"] == "video")
        a.update(type="video", w=w["width"], h=w["height"], dur=round(float(q["format"]["duration"]), 2), snd=snd); hub.put("a/" + a["id"], o.read_bytes())
        a["b"] = o.stat().st_size; a["d"] = (p["format"].get("tags", {}).get("com.apple.quicktime.creationdate") or p["format"].get("tags", {}).get("creation_time") or "")[:10]; fr = []
        for k in (.12, .37, .62, .87):
            ff("-ss", a["dur"] * k, "-i", o, "-frames:v", "1", TMP / "f.jpg")
            if (TMP / "f.jpg").exists(): fr.append(Image.open(TMP / "f.jpg").convert("RGB")); (TMP / "f.jpg").unlink()
        a["od"] = a["dur"]; ff("-ss", a["dur"] / 2, "-i", o, "-frames:v", "1", TMP / "f.jpg"); a["vh"] = dhash(thumb(Image.open(TMP / "f.jpg")))
        im = max(fr, key=lambda f: sharp(thumb(f))[0]); g = Image.new("RGB", (600, 600))
        for k, f in enumerate(fr): g.paste(ImageOps.fit(f, (300, 300)), (k % 2 * 300, k // 2 * 300))
        _tile[a["id"]] = g
    t = im.copy(); t.thumbnail((480, 480)); hub.put("t/" + a["id"], jpg(t, 80)); src.unlink(); return a
def thumb(im, n=360): t = im.convert("RGB"); t.thumbnail((n, n)); return t
def dhash(t): g = np.asarray(t.convert("L").resize((9, 8), Image.BILINEAR), dtype=int); return "%016x" % int("".join("1" if x else "0" for x in (g[:, 1:] > g[:, :-1]).ravel()), 2)
def sharp(t): g = np.asarray(t.convert("L"), dtype=float); return round(float((4 * g[1:-1, 1:-1] - g[:-2, 1:-1] - g[2:, 1:-1] - g[1:-1, :-2] - g[1:-1, 2:]).var()), 1), float(g.mean())
def pack(c, sha):
    """Пачка фото остаётся в хранилище как пришла; отдельно сохраняем только превью."""
    b = dec(hub.blob(sha)); pid = nid(); have = {a.get("k") for a in S["assets"]}; new, th = [], b""
    hs = [(a, int(a["ph"], 16)) for a in S["assets"] if a.get("ph") and not a.get("drop")]
    for x in c["items"]:
        if x["k"] in have:
            a = next(a for a in S["assets"] if a.get("k") == x["k"])
            if x.get("me") and a["id"] not in S["refs"]: S["refs"] = (S["refs"] + [a["id"]])[-3:]
            continue
        try: im = ImageOps.exif_transpose(Image.open(io.BytesIO(b[x["o"]:x["o"] + x["l"]]))).convert("RGB")
        except Exception: continue
        t = thumb(im); j = jpg(t, 74); s, m = sharp(t); a = {"id": nid(), "k": x["k"], "type": "photo", "d": str(x.get("d", ""))[:10], "w": im.width, "h": im.height, "used": 0, "pk": [pid, x["o"], x["l"]], "tp": [pid, len(th), len(j)], "ph": dhash(t), "s": s}; th += j; have.add(x["k"])
        if x.get("me"): S["refs"] = (S["refs"] + [a["id"]])[-3:]
        elif m < 12: a["drop"] = "слишком темно"
        else:                                              # почти одинаковые кадры: оставляем самый резкий
            h = int(a["ph"], 16)
            for o, q in hs:
                if (h ^ q).bit_count() <= 5 and not o.get("drop") and o["id"] not in S["refs"] and not o["used"]:
                    (a if s <= o["s"] else o)["drop"] = "повтор"
                    if a.get("drop"): break
        new.append(a); S["assets"].append(a)
        if not a.get("drop"): hs.append((a, int(a["ph"], 16)))
    for a in new:                                          # запретное и обнажённое не сохраняем вовсе
        if banned(a["ph"]): a["drop"] = "запретный альбом"; continue
        v = nude(ImageOps.exif_transpose(Image.open(io.BytesIO(b[a["pk"][1]:a["pk"][1] + a["pk"][2]])))); a["g"] = 1
        if v == 2: a["drop"] = NUDE
        elif v and not a.get("drop"): a["drop"] = "спорный кадр"
    out = [a for a in new if a.get("drop") in (NUDE, "запретный альбом")]
    if out:
        z = bytearray(th); o = b""
        for a in out: z[a["tp"][1]:a["tp"][1] + a["tp"][2]] = bytes(a["tp"][2]); a.pop("pk"); a.pop("tp"); S["refs"] = [i for i in S["refs"] if i != a["id"]]
        th = bytes(z); keep = [a for a in new if a.get("pk")]
        for a in keep: q = b[a["pk"][1]:a["pk"][1] + a["pk"][2]]; a["pk"] = [pid, len(o), len(q)]; o += q
        if keep: hub.put("pk/" + pid, o); hub.put("tp/" + pid, th); S["packs"][pid] = {"b": len(o)}
        log(f"Не взял кадров: {len(out)} (обнажёнка или запретный альбом)")
    elif new: hub.files[f"pk/{pid}.0"] = sha; S["packs"][pid] = {"b": len(b)}; hub.put("tp/" + pid, th)
    log(f"Принял фото: {len(new)}" + (f", повторов {sum(1 for a in new if a.get('drop') == 'повтор')}" if any(a.get("drop") == "повтор" for a in new) else ""))
def pfile(kind, pid):
    p = TMP / f"{kind}_{pid}"
    if not p.exists(): p.write_bytes(hub.get(f"{kind}/{pid}"))
    return p
def cut(kind, ref):
    with open(pfile(kind, ref[0]), "rb") as f: f.seek(ref[1]); return f.read(ref[2])
def opn(a): return ImageOps.exif_transpose(Image.open(afile(a))).convert("RGB")
def tile(a):
    if a["id"] in _tile: return _tile[a["id"]]
    return Image.open(io.BytesIO(cut("tp", a["tp"]) if a.get("tp") else hub.get("t/" + a["id"]))).convert("RGB")
def compact():
    """Освобождает место: из пачек убирает отбракованное, при нехватке — самые слабые видео."""
    n = 0
    for pid in list(S["packs"]):
        l = [a for a in S["assets"] if a.get("pk", [0])[0] == pid]
        if n > 3 or any(not (a.get("t") or a.get("drop") or a.get("ai")) for a in l): continue
        keep = [a for a in l if not a.get("drop")]; kb = sum(a["pk"][2] for a in keep)
        if kb > S["packs"][pid]["b"] * .6: continue
        if keep:
            o = b""
            for a in keep: b = cut("pk", a["pk"]); a["pk"] = [pid, len(o), len(b)]; o += b
            hub.put("pk/" + pid, o); (TMP / f"pk_{pid}").write_bytes(o); S["packs"][pid]["b"] = len(o); n += 1
        else: hub.rm("pk/" + pid); del S["packs"][pid]
        for a in l:
            if a.get("drop"): a.pop("pk", None)
    for a in sorted([a for a in S["assets"] if a["type"] == "video" and a.get("b")], key=lambda a: (a.get("t") or {}).get("q", 5) - 3 * bool(a["used"])):
        if a.get("drop") or size() > BUDGET: a["drop"] = a.get("drop") or "не хватило места"; hub.rm("a/" + a["id"]); a.pop("b")
_c, _tile = {}, {}
def afile(a):
    if a["id"] not in _c and a.get("pk"): p = TMP / (a["id"] + ".jpg"); p.write_bytes(cut("pk", a["pk"])); _c[a["id"]] = p
    if a["id"] not in _c:
        p = TMP / (a["id"] + {"photo": ".jpg", "video": ".mp4", "audio": ".m4a"}[a["type"]]); p.write_bytes(hub.get("a/" + a["id"])); _c[a["id"]] = p
    return _c[a["id"]]

# ---------- ИИ (Gemini) ----------
def models():
    if not hasattr(models, "l"):
        l = ["gemini-flash-latest", "gemini-flash-lite-latest"]
        try:
            r = requests.get(GEM + "/models?pageSize=200", headers={"x-goog-api-key": K["ai"]}, timeout=30).json().get("models", [])
            n = sorted((m["name"].split("/")[-1] for m in r if "generateContent" in m.get("supportedGenerationMethods", []) and re.fullmatch(r"gemini-[\d.]+-flash(-lite)?", m["name"].split("/")[-1])), reverse=True)
            l += n[:4]
        except Exception: pass
        models.l = l
    return models.l
def ai(prompt, media=(), temp=0.9, given=()):
    try: return ask(prompt, media, temp)
    except AIError as e:
        if "не по форме" not in str(e):            # сбой связи или лимит — не вина файла, попробуем позже
            for a in given: a["tries"] -= 1
        raise
def ask(prompt, media, temp):
    if not K.get("ai"): raise AIError("нет ключа Gemini")
    parts = [{"inlineData": {"mimeType": m, "data": base64.b64encode(b).decode()}} if m else {"text": b} for m, b in media] + [{"text": prompt}]
    err = ""
    for i, m in enumerate(models()):
        for t in range(2):
            try: r = requests.post(f"{GEM}/models/{m}:generateContent", headers={"x-goog-api-key": K["ai"]}, timeout=300, json={
                "systemInstruction": {"parts": [{"text": SYS}]}, "contents": [{"role": "user", "parts": parts}], "generationConfig": {"responseMimeType": "application/json", "temperature": temp}})
            except requests.RequestException as e: err = str(e)[:120]; continue
            if r.status_code in (400, 401, 403) and re.search("API.?key|API_KEY|location", r.text, re.I):
                K["aibad"] = "Ключ Gemini не принят. Проверьте его в настройках."; hub.put("keys", json.dumps(K).encode()); raise AIError(K["aibad"])
            if r.status_code == 429 and t == 0: err = "лимит запросов Gemini"; time.sleep(0 if FAST else 35); continue
            if not r.ok: err = f"Gemini {r.status_code}"; break
            try:
                x = "".join(p.get("text", "") for p in r.json()["candidates"][0]["content"]["parts"] if not p.get("thought"))
                K.pop("aibad", None); return json.loads(re.sub(r"^```(json)?|```$", "", x.strip()).strip())
            except Exception: err = "Gemini ответил не по форме"
    raise AIError(err)
SYS = """Ты — сильный русскоязычный SMM-стратег и монтажёр, ведёшь личный бренд одного человека в Instagram. Отвечаешь только валидным JSON по заданной форме.
Правила, которые нельзя нарушать:
- Факты берёшь только из анкеты и из того, что видно и слышно в материалах. Не выдумываешь биографию, события, цены, результаты, цитаты, отзывы, имена, даты и места.
- Пишешь от первого лица, голосом этого человека: конкретно, живо, короткими фразами. Без канцелярита, без штампов («в современном мире», «не просто X, а Y», «друзья, сегодня»), без кликбейта и манипуляций.
- Не рекламируешь товары, услуги и чужие бренды, не призываешь купить. Можно звать подписаться, сохранить, ответить в комментариях.
- Соблюдаешь нормы сообщества Instagram: без обнажённости и сексуального подтекста, насилия, опасных действий, наркотиков, травли, чужих личных данных и накрутки.
- Не делаешь выводов о национальности, вере, здоровье, ориентации, политике и доходах — ни о хозяине, ни о других. О людях рядом говоришь только то, что видно, родство и отношения не угадываешь.
- Архивные кадры не выдаёшь за сегодняшние: смотри на дату и при необходимости честно пиши, что это архив.
- Каждая единица контента даёт причину досмотреть, сохранить или переслать: польза, эмоция, история или узнавание себя.
- Первая строка подписи и первый кадр работают как зацепка."""
def person():
    p = S["profile"]; g = S["growth"]; s = S["strategy"]
    q = {"имя": p["name"], "о чём блог": p["topic"], "для кого": p["audience"], "чем хочет быть известен": p["known"], "тон": p["tone"], "нельзя": p["taboo"], "цель": p["goal"], "город": p["city"], "подписчиков": S["account"].get("followers_count")}
    q = {k: v for k, v in q.items() if v}; pt = S["portrait"]
    return ("АНКЕТА (что хозяин сказал сам, это главнее всего): " if any(p[k] for k in ("topic", "known", "audience")) else "АНКЕТА НЕ ЗАПОЛНЕНА, опирайся на портрет: ") + json.dumps(q, ensure_ascii=False) + (f"\nПОПРАВКИ ХОЗЯИНА К ПОРТРЕТУ: {p['fix']}" if p["fix"] else "") + ("\nПОРТРЕТ ПО АРХИВУ: " + json.dumps({k: pt.get(k) for k in ("look", "circle", "life", "strengths", "angle")}, ensure_ascii=False) if pt else "") + ("\nСТРАТЕГИЯ: " + json.dumps({k: s.get(k) for k in ("positioning", "pillars", "voice")}, ensure_ascii=False) if s else "") + ("\nЧТО УЖЕ ПОНЯТНО ПО ЦИФРАМ: " + "; ".join(g["learn"]) if g["learn"] else "")

def refs():
    o = []
    for i in S["refs"]:
        a = A(i)
        if a: t = opn(a); t.thumbnail((640, 640)); o += [(None, "Это хозяин блога:"), ("image/jpeg", jpg(t, 80))]
    return o
def backlog(): return [a for a in S["assets"] if a["type"] != "audio" and not a.get("t") and not a.get("drop")]
def sort_out(limit=12):
    """Первый проход: весь архив листами по 20 кадров — быстро и экономно."""
    todo = backlog(); me = refs()
    for i in range(0, min(len(todo), limit * 40), 40):
        b = todo[i:i + 40]; med = list(me)
        for k in range(0, len(b), 20):
            im = Image.new("RGB", (1540, 1232), (255, 255, 255)); d = ImageDraw.Draw(im); f = font("text", 34)
            for n, a in enumerate(b[k:k + 20]):
                x, y = n % 5 * 308, n // 5 * 308; t = ImageOps.contain(tile(a), (300, 300)); im.paste(t, (x, y)); d.rectangle((x, y, x + 66, y + 42), fill=(255, 255, 0)); d.text((x + 5, y + 1), str(k + n + 1), font=f, fill=(0, 0, 0))
            med.append(("image/jpeg", jpg(im, 84)))
        r = ai(f'''На листах {len(b)} пронумерованных кадров из личного архива (у видео — четыре кадра в одной клетке). {"Сравни с образцами: на каких кадрах хозяин блога." if me else ""}
Для каждого номера: {{"items":[{{"n":1,"q":1-10 (насколько сильный кадр для личного блога: свет, эмоция, сюжет, качество),"me":true если хозяин узнаётся,"people":сколько ещё людей видно лицом,"kid":true если виден ребёнок,"bad":"" или одно из: скриншот, документ, чужая картинка, брак,"nude":"нет|спорно|да" (да — видны гениталии, ягодицы, женская грудь, человек голый; спорно — бельё, просвечивает, сексуальная поза; обычный купальник на пляже — нет),"d":"что происходит и где, до 8 слов"}}]}}''', med, .1)
        g = {int(num(x.get("n"))): x for x in (r.get("items") or []) if isinstance(x, dict)}
        for n, a in enumerate(b, 1):
            x = g.get(n)
            if not x: a["miss"] = a.get("miss", 0) + 1; a.update({"t": {"q": 5, "d": "", "me": False, "n": 0}} if a["miss"] > 2 else {}); continue
            a["t"] = {"q": round(clamp(num(x.get("q"), 5), 1, 10)), "me": bool(x.get("me")), "n": int(num(x.get("people"))), "d": str(x.get("d") or "")[:90]}
            if x.get("kid"): a["t"]["kid"] = 1
            if str(x.get("nude")).lower() == "да": purge(a, NUDE); continue
            if str(x.get("nude")).lower() == "спорно": a["drop"] = "спорный кадр"; continue
            if a["id"] in S["refs"]: a["t"]["me"] = True
            elif x.get("bad") or a["t"]["q"] < 3: a["drop"] = str(x.get("bad") or "слабый кадр")[:30]
        log(f"Просмотрел кадров: {len(b)}")
        if i % 160 == 120: save("Изучаю архив")
def deep(photos=30, videos=5):
    """Второй проход: подробно разбираем лучшие кадры, чтобы всегда был запас."""
    free = [a for a in usable() if not a["used"]]; rank = lambda a: -(a["t"]["q"] + 2 * a["t"]["me"] - .7 * min(a["t"]["n"], 3) - 9 * bool(a["t"].get("kid")) + random.random())
    q = [a for a in S["assets"] if a.get("t") and not a.get("ai") and not a.get("drop") and a.get("tries", 0) < 4]
    ph = sorted([a for a in q if a["type"] == "photo"], key=rank)[:photos if sum(a["type"] == "photo" for a in free) < 45 else 0]
    vd = sorted([a for a in q if a["type"] == "video"], key=rank)[:videos if sum(a["type"] == "video" for a in free) < 12 else 0]
    F = '"desc":"что на кадре, 1–2 фразы","mood":"настроение","tags":["…"],"quality":1-10,"fx":0-1,"fy":0-1 (центр лица или главного объекта),"me":true если в кадре хозяин,"look":"во что одет хозяин, причёска, образ — если он в кадре","people":[{"id":"номер из галереи знакомых или new","note":"приметы: одежда, волосы, борода","box":[верх,лево,низ,право] лица, 0-1000}] — другие люди с узнаваемым лицом, без случайных прохожих на фоне,"kid":true если виден ребёнок,"check":"" или причина, почему без хозяина публиковать нельзя: документы, адрес, номер машины или карты, интимное, чужая работа, алкоголь или наркотики крупно, оружие, травмы","nude":"нет|спорно|да (обнажённость, бельё, сексуальный подтекст)'
    def known():
        l = sorted(S["people"], key=lambda p: -p["n"])[:16]
        if not l: return []
        im = Image.new("RGB", (4 * 200, math.ceil(len(l) / 4) * 200), (255, 255, 255)); d = ImageDraw.Draw(im); f = font("text", 28)
        for n, p in enumerate(l):
            x, y = n % 4 * 200, n // 4 * 200
            try: im.paste(ImageOps.fit(Image.open(io.BytesIO(face(p["id"]))), (196, 196)), (x, y))
            except Exception: pass
            d.rectangle((x, y, x + 70, y + 34), fill=(255, 255, 0)); d.text((x + 4, y), p["id"], font=f, fill=(0, 0, 0))
        return [(None, "Галерея знакомых людей:"), ("image/jpeg", jpg(im, 84))]
    me = refs() if ph or vd else []
    for i in range(0, len(ph), 6):
        b = ph[i:i + 6]; med = me + known()
        for a in b: a["tries"] = a.get("tries", 0) + 1; im = opn(a); im.thumbnail((896, 896)); med += [(None, "Фото id=" + a["id"]), ("image/jpeg", jpg(im, 82))]
        r = ai(f'{person()}\nРазбери каждое фото для блога. Форма: {{"items":[{{"id":"…",{F}}}]}}', med, .2, b)
        for x in r.get("items", []):
            a = next((a for a in b if a["id"] == str(x.get("id"))), None)
            if a: a["ai"] = clean(x); circle(a, x, opn(a))
        log(f"Подробно разобрал фото: {len(b)}")
        if i % 18 == 12: save("Изучаю лучшие кадры")
    for a in vd:
        a["tries"] = a.get("tries", 0) + 1; o = TMP / "proxy.mp4"
        ff("-i", afile(a), "-t", "300", "-vf", "scale='if(gt(iw,ih),640,-2)':'if(gt(iw,ih),-2,640)',fps=8", "-c:v", "libx264", "-preset", "veryfast", "-crf", "31", "-maxrate", "300k", "-bufsize", "600k", "-c:a", "aac", "-b:a", "40k", "-ac", "1", o)
        r = ai(f'{person()}\nРазбери видео ({a["dur"]} с) для монтажа Reels. Форма: {{{F},"moments":[{{"t0":сек,"t1":сек,"what":"что происходит","score":1-10}}] (лучшие отрезки по 1.5–8 с, до 10 штук, границы по движению и фразам, без тряски и смаза),"face":сек (момент, где лучше всего видны люди из people),"voice":true/false (есть ли разборчивая речь хозяина),"speech":[{{"t0":сек,"t1":сек,"text":"дословно, до 7 слов"}}] (если есть речь)}}', me + known() + [("video/mp4", o.read_bytes())], .2, [a])
        a["ai"] = clean(r, a["dur"])
        circle(a, r, frame(a, clamp(num(r.get("face"), a["dur"] / 2), 0, max(0, a["dur"] - .2))))
        if a["dur"] > 45: squeeze(a)
        log("Разобрал видео: " + a["ai"]["desc"][:70]); save("Изучаю видео")
def face(i):
    if i not in _face: _face[i] = hub.get("pp/" + i)
    return _face[i]
_face = {}
def circle(a, x, im):
    """Люди рядом: заводим карточку, публикуем только с тем, кого хозяин разрешил."""
    q = a["ai"]; q["check"] = q["check"] or ("спорный кадр: " + str(x["nude"]) if str(x.get("nude") or "нет").lower() != "нет" else ""); q["me"] = bool(x.get("me")) or a["id"] in S["refs"]; q["look"] = str(x.get("look") or "")[:160]; q["ppl"] = []
    if x.get("kid"): q["check"] = q["check"] or "в кадре ребёнок"
    for y in (x.get("people") or [])[:8]:
        if not isinstance(y, dict): continue
        p = P(str(y.get("id")))
        if not p:
            p = {"id": "P" + str(1 + max([int(z["id"][1:]) for z in S["people"]] + [0])), "note": str(y.get("note") or "")[:80], "n": 0, "ok": None}
            try: t, l, b, r = [clamp(num(v), 0, 1000) / 1000 for v in y["box"]]; m = max(b - t, .06) * .5; c = im.crop((int(max(0, l - m) * im.width), int(max(0, t - m) * im.height), int(min(1, r + m) * im.width), int(min(1, b + m) * im.height))); c.thumbnail((260, 260)); j = jpg(c, 82)
            except Exception: j = jpg(thumb(im, 260), 80)
            _face[p["id"]] = j; hub.put("pp/" + p["id"], j); S["people"].append(p)
        if p["id"] not in q["ppl"]: q["ppl"].append(p["id"]); p["n"] += 1
def squeeze(a):
    """Длинное видео ужимаем до лучших отрезков: место в хранилище ограничено."""
    seg = []
    for m in sorted(a["ai"]["moments"] + a["ai"]["speech"][:30], key=lambda m: m["t0"]):
        u, v = max(0, m["t0"] - .4), min(a["dur"], m["t1"] + .4)
        if seg and u <= seg[-1][1]: seg[-1][1] = max(seg[-1][1], v)
        else: seg.append([u, v])
    if sum(v - u for u, v in seg) > a["dur"] * .7: return
    sel = "+".join(f"between(t,{u:.3f},{v:.3f})" for u, v in seg); o = TMP / "sq.mp4"
    ff("-i", afile(a), "-vf", f"select='{sel}',setpts=N/30/TB", *(["-af", f"aselect='{sel}',asetpts=N/SR/TB"] if a.get("snd") else []), "-r", "30", "-c:v", "libx264", "-preset", "veryfast", "-crf", "20", "-maxrate", "12M", "-bufsize", "24M", *(["-c:a", "aac", "-b:a", "160k"] if a.get("snd") else []), "-movflags", "+faststart", o)
    def mv(t):
        p = 0
        for u, v in seg:
            if t <= v: return round(p + max(0, t - u), 2)
            p += v - u
        return round(p, 2)
    dur = round(float(probe(o)["format"]["duration"]), 2)
    for l in ("moments", "speech"):
        for m in a["ai"][l]: m["t0"], m["t1"] = min(mv(m["t0"]), dur), min(mv(m["t1"]), dur)
        a["ai"][l] = [m for m in a["ai"][l] if m["t1"] - m["t0"] >= .3]
    a["dur"] = dur; a["b"] = o.stat().st_size; hub.put("a/" + a["id"], o.read_bytes()); _c.pop(a["id"], None)
def portrait():
    l = [a for a in S["assets"] if a.get("t") and not a.get("drop")]; mine = [a for a in l if a["t"]["me"] or a.get("ai", {}).get("me")]
    best = sorted(mine, key=lambda a: -a["t"]["q"])[:16]; med = refs()
    if best:
        im = Image.new("RGB", (1240, 1240), (255, 255, 255))
        for n, a in enumerate(best): im.paste(ImageOps.fit(tile(a), (300, 300)), (n % 4 * 310, n // 4 * 310))
        med += [(None, "Лучшие кадры с хозяином:"), ("image/jpeg", jpg(im, 85))]
    rnd = random.Random(1); smp = sorted(l if len(l) < 350 else rnd.sample(l, 350), key=lambda a: a.get("d") or ""); looks = [a["ai"]["look"] for a in l if a.get("ai", {}).get("look")][:40]
    r = ai(f'''{person()}
Перед тобой личный архив человека: {len(l)} годных кадров, на {len(mine)} из них он сам. Кадры по датам:
{chr(10).join(f"{a.get('d') or '—'} | {a['type']} | {'хозяин' if a['t']['me'] else ''} | людей рядом {a['t']['n']} | {a['t']['d']}" for a in smp)}
Образы хозяина: {"; ".join(looks)}
Люди, которые повторяются: {json.dumps([{"кто": p["note"], "кадров": p["n"]} for p in sorted(S["people"], key=lambda p: -p["n"])[:12] if p["ok"]], ensure_ascii=False)}
Изучи его и найди личный бренд, который вырастет именно на этом материале. Пиши прямо, уважительно, по делу. Угол выбирай по тому, что повторяется в архиве, отличает его от других и интересно незнакомым людям. Не угадывай профессию и биографию: если неясно, вынеси в questions.
Форма: {{"look":"внешний образ: типаж в кадре, стиль, цвета, что узнаётся с первого взгляда, как лучше сниматься","circle":"в какой среде и компании он бывает, как держится с людьми, что это даёт блогу","life":[{{"title":"тема жизни","share":примерный процент кадров,"about":"что видно"}}] (3–6),"strengths":["чем он цепляет незнакомого зрителя"] (3–5),"angles":[{{"title":"вариант бренда","why":"почему сработает","risk":"слабое место"}}] (3),"angle":"какой выбираю и почему, 2 фразы","questions":["чего не понять по кадрам, до 3 вопросов"]}}''', med, .6)
    S["portrait"] = {**{k: str(r.get(k) or "")[:700] for k in ("look", "circle", "angle")}, **{k: [str(x)[:220] for x in (r.get(k) or [])][:5] for k in ("strengths", "questions")}, "life": [{"title": str(x.get("title", ""))[:50], "share": clamp(num(x.get("share")), 0, 100), "about": str(x.get("about", ""))[:220]} for x in (r.get("life") or []) if isinstance(x, dict)][:6], "angles": [{k: str(x.get(k, ""))[:240] for k in ("title", "why", "risk")} for x in (r.get("angles") or []) if isinstance(x, dict)][:3], "n": len(l), "at": iso(now())}
    S["last"].pop("strategy", None); log(f"Составил ваш портрет по {len(l)} кадрам"); save("Формирую бренд")
def num(v, d=0.0):
    try: return float(v)
    except Exception: return d
def clean(x, dur=0):
    o = {"desc": str(x.get("desc", ""))[:400], "mood": str(x.get("mood", ""))[:60], "tags": [str(t)[:30] for t in (x.get("tags") or [])][:8], "q": clamp(num(x.get("quality"), 6), 1, 10), "fx": clamp(num(x.get("fx"), .5), 0, 1), "fy": clamp(num(x.get("fy"), .45), 0, 1), "check": str(x.get("check") or "")[:200]}
    if dur:
        seg = lambda l, k: [{"t0": round(clamp(num(m.get("t0")), 0, dur), 2), "t1": round(clamp(num(m.get("t1")), 0, dur), 2), k: str(m.get(k, ""))[:200], "score": num(m.get("score"), 6)} for m in (l or []) if isinstance(m, dict) and num(m.get("t1")) - num(m.get("t0")) >= .3 and num(m.get("t0")) < dur]
        o["moments"] = seg(x.get("moments"), "what")[:12] or [{"t0": 0, "t1": min(dur, 6), "what": "начало", "score": 5}]; o["speech"] = seg(x.get("speech"), "text")[:80]; o["voice"] = bool(x.get("voice")) and bool(o["speech"])
    return o

def shelf(l):
    o = []
    for a in l:
        q = a["ai"]; s = f'{a["id"]} | {"фото" if a["type"] == "photo" else "видео %.0f с" % a["dur"]} | {q["desc"]} | {q["mood"]} | {"хозяин в кадре" if q.get("me") else "без хозяина"} | снято {a.get("d") or "неизвестно когда"} | качество {q["q"]:.0f} | уже использовано {a["used"]}'
        if a["type"] == "video": s += " | моменты: " + "; ".join(f'{m["t0"]}–{m["t1"]} {m["what"]} ({m["score"]:.0f})' for m in q["moments"]) + (" | РЕЧЬ: " + " ".join(f'[{m["t0"]}–{m["t1"]}] {m["text"]}' for m in q["speech"])[:900] if q.get("voice") else "")
        o.append(s)
    return "\n".join(o)
def usable():
    ok = {p["id"] for p in S["people"] if p["ok"]}
    return [a for a in S["assets"] if a.get("ai") and a["type"] in ("photo", "video") and a.get("g") and not a.get("drop") and not a["ai"]["check"] and set(a["ai"].get("ppl", [])) <= ok]
def past():
    h = [{"формат": x["kind"], "зацепка": x["hook"], "результат": {k: x["stats"].get(k) for k in ("reach", "saved", "shares", "comments", "likes") if x["stats"].get(k) is not None}} for x in S["items"] if x["status"] == "published" and x.get("stats")][-25:]
    return json.dumps(h, ensure_ascii=False) if h else json.dumps(S["history"][:15], ensure_ascii=False)

def strategy():
    r = ai(f'''{person()}
МАТЕРИАЛЫ:\n{shelf(usable()[-60:])}
ПРОШЛЫЕ ПУБЛИКАЦИИ: {past()}
Собери стратегию личного бренда, которая растит подписчиков за счёт охватов новых людей (Reels, пересылки, сохранения) и превращает зашедших в профиль в подписчиков. Опирайся на то, что реально есть в материалах.
Форма: {{"positioning":"одна фраза: кто я, для кого, чем отличаюсь","name":"строка «Имя» профиля с ключевыми словами для поиска, до 60 знаков","bio":"шапка профиля, до 140 знаков, строки через \\n","voice":"как говорить: 2–3 правила","pillars":[{{"title":"рубрика","about":"о чём и зачем подписчику"}}] (3–5),"highlights":[{{"title":"до 12 знаков","about":"что туда складывать","asset":"id фото или видео для обложки"}}] (4–5),"shotlist":["что снять на телефон за 1–5 минут: сюжет, ракурс, фраза в кадр"] (6 штук, под рубрики и то, чего не хватает),"signature":"приём узнаваемости, который повторяется из поста в пост","week":{{"reel":2-7,"carousel":1-4,"post":0-2,"story":3-7}} (темп, который материалы выдержат хотя бы месяц),"style":{{"look":"natural|warm|cool|film|bw","font":"modern|elegant|bold","color":"#rrggbb — фирменный цвет из образа и кадров хозяина"}}}}''')
    s = {k: r.get(k) for k in ("positioning", "name", "bio", "voice", "pillars", "highlights", "shotlist", "signature")}
    s["pillars"] = [p for p in (s["pillars"] or []) if isinstance(p, dict)][:5]; s["shotlist"] = [str(x) for x in (s["shotlist"] or [])][:8]
    s["highlights"] = [{"title": str(h.get("title", ""))[:15], "about": str(h.get("about", "")), "asset": h.get("asset")} for h in (s["highlights"] or []) if isinstance(h, dict)][:6]
    p = S["profile"]
    if p["auto"]:
        w = r.get("week") or {}; p["week"] = {k: int(clamp(num(w.get(k), p["week"][k]), a, b)) for k, (a, b) in {"reel": (2, 7), "carousel": (1, 4), "post": (0, 2), "story": (3, 7)}.items()}; y = r.get("style") or {}
        if y.get("look") in LOOK: p["look"] = y["look"]
        if y.get("font") in ("modern", "elegant", "bold"): p["font"] = y["font"]
        if re.fullmatch("#[0-9a-fA-F]{6}", str(y.get("color"))): p["color"] = y["color"]
    pool = usable()
    for i, h in enumerate(s["highlights"]):
        a = A(h["asset"]) or (pool[i % len(pool)] if pool else None)
        if a: hub.put(f"h/{i}", jpg(hl_cover(a)))
    s["at"] = iso(now()); S["strategy"] = s; S["last"]["strategy"] = iso(now()); log("Обновил стратегию и обложки «Актуального»"); save("Строю стратегию")

# ---------- время ----------
PRIOR = {8: .5, 9: .6, 10: .45, 11: .5, 12: .7, 13: .65, 14: .45, 15: .45, 16: .5, 17: .65, 18: .85, 19: 1, 20: 1, 21: .9, 22: .6}
STORY = {8: .9, 9: 1, 10: .7, 12: .8, 13: .8, 18: .7, 20: .8, 21: .9}
def hours(kind, wd):
    """Оценка часа: сначала типовые часы, затем всё сильнее — собственные результаты аккаунта."""
    p = STORY if kind == "story" else PRIOR; o = {}
    pts = [x for x in S["items"] if x["status"] == "published" and x.get("score") and (x["kind"] == "story") == (kind == "story")]
    for h, w in p.items():
        n, d = w * 3, 3.0
        for x in pts:
            t = dt(x["at"]).astimezone(tz()); k = math.exp(-((t.hour + t.minute / 60 - h) ** 2) / 3) * (1 if (t.weekday() > 4) == (wd > 4) else .4); n += k * clamp(x["score"], 0, 3) * .8; d += k
        o[h] = n / d
    return o
def besttime(day, kind, busy=()):
    o = hours(kind, day.weekday()); l = sorted(o, key=o.get, reverse=True); l = [l[1], l[0], *l[2:]] if random.random() < .2 and len(l) > 1 else l
    for h in l:
        t = datetime(day.year, day.month, day.day, h, random.randint(2, 26), tzinfo=tz())
        if t > now() + timedelta(minutes=25) and all(abs((t - b).total_seconds()) > 5400 for b in busy): return t
def slots(force=False):
    p = S["profile"]["week"]; n = now(); end = n + timedelta(days=7)
    live = [x for x in S["items"] if x["status"] in ("scheduled", "review", "publishing") and dt(x["at"]) > n - timedelta(hours=1)]
    busy = [dt(x["at"]) for x in live]; pub = [dt(x["at"]) for x in S["items"] if x["status"] == "published" and x["kind"] != "story"]
    day0 = n.astimezone(tz()).date(); days = [day0 + timedelta(days=i) for i in range(7)]; o = []
    left = {a["id"]: (max(0, 2 - a["used"]) * (1 if a["type"] == "video" else .34)) for a in usable() if a["ai"]["q"] >= 4 and not a["ai"]["check"]}
    cap = math.floor(sum(left.values()) + .35)
    need = {k: max(0, int(p.get(k, 0)) - sum(1 for x in live if x["kind"] == k and dt(x["at"]) < end)) for k in ("reel", "carousel", "post", "story")}
    S["need"] = cap < 2
    order = []
    while any(need[k] for k in ("reel", "carousel", "post")):
        for k in ("reel", "carousel", "reel", "post"):
            if need[k]: order.append(k); need[k] -= 1
    cnt = {d: sum(1 for b in busy + pub if b.astimezone(tz()).date() == d) for d in days}
    for k in order[:max(1 if force and left else 0, cap)]:
        for d in sorted(days, key=lambda d: (cnt[d], d)):
            t = besttime(d, k, busy)
            if t: o.append((k, t)); busy.append(t); cnt[d] += 1; break
    sd = {dt(x["at"]).astimezone(tz()).date() for x in S["items"] if x["kind"] == "story" and x["status"] in ("scheduled", "review", "published", "manual")}
    ns = min(need["story"], len([a for a in usable() if a["used"] < 4]))
    for d in days:
        if ns and d not in sd:
            t = besttime(d, "story", busy)
            if t: o.append(("story", t)); busy.append(t); ns -= 1
    return sorted(o, key=lambda x: x[1])

# ---------- сценарии ----------
FORM = '''{"kind":"…","pillar":"рубрика","title":"рабочее название до 40 знаков","hook":"зацепка до 60 знаков","caption":"подпись целиком, абзацы через \\n, 300–900 знаков (reel 150–500, story — пусто)","hashtags":["3–5 точных тегов без #"],"alt":"описание для незрячих","highlight":"в какое «Актуальное» положить (для story)","why":"почему это приведёт новых людей, 1 фраза","check":"" или что должен проверить хозяин перед публикацией (только если есть реальный риск ошибки),
"slides":[{"asset":"id фото","style":"photo|title|text|cta","head":"до 45 знаков","body":"до 140 знаков"}] — для carousel 5–8 слайдов, post 1, story 1. Первый слайд карусели — title с сильным заголовком, последний — cta. photo — чистый кадр без текста, text — текст на фирменном фоне (asset не нужен). В story asset может быть видео.
"shots":[{"asset":"id","t0":сек,"t1":сек,"text":"титр до 45 знаков или пусто","sound":true если важна речь в кадре}] — только для reel: 4–12 планов, всего 8–35 с. Первый план самый сильный, меняй планы каждые 1–3 с (планы с речью длиннее, их не режь посреди фразы). Для фото t0=0, t1=1.5–2.5. Титры рассказывают историю даже без звука.
"music":"calm|warm|drive","cover":"текст обложки до 30 знаков"}'''
def fix(x, kind, at):
    x = x if isinstance(x, dict) else {}; g = lambda k, n: re.sub(r"[ \t]+", " ", str(x.get(k) or "")).strip()[:n]
    it = {"id": nid(), "kind": kind, "at": iso(at), "pillar": g("pillar", 60), "title": g("title", 60) or g("hook", 60), "hook": g("hook", 120), "caption": g("caption", 2000) if kind != "story" else "", "tags": [t for t in (re.sub(r"[^\w]", "", str(t)) for t in (x.get("hashtags") or [])) if t][:5], "alt": g("alt", 400), "highlight": g("highlight", 30), "why": g("why", 300), "check": g("check", 240), "music": g("music", 10) or "warm", "cover": g("cover", 50), "made": iso(now())}
    can = {a["id"] for a in usable()}
    if kind == "reel":
        sh = []
        for s in x.get("shots") or []:
            a = A(s.get("asset")) if isinstance(s, dict) else None
            if not a or a["type"] == "audio" or a["id"] not in can: continue
            if a["type"] == "photo": t0, t1 = 0, clamp(num(s.get("t1"), 2) - num(s.get("t0")), 1.2, 3.5)
            else:
                t0 = clamp(num(s.get("t0")), 0, max(0, a["dur"] - .8)); t1 = clamp(num(s.get("t1"), t0 + 2), t0 + .8, min(a["dur"], t0 + 15))
            sh.append({"asset": a["id"], "t0": round(t0, 2), "t1": round(t1, 2), "text": str(s.get("text") or "")[:70], "sound": bool(s.get("sound")) and bool(a.get("snd"))})
        tot, o = 0, []
        for s in sh[:16]:
            if tot + s["t1"] - s["t0"] > 60: break
            tot += s["t1"] - s["t0"]; o.append(s)
        if tot < 3.2: raise ValueError("мало планов")
        it["shots"] = o
    else:
        o = []
        for s in (x.get("slides") or [])[:10 if kind == "carousel" else 1]:
            if not isinstance(s, dict): continue
            a = A(s.get("asset")); a = a if a and a["id"] in can else None; st = s.get("style") if s.get("style") in ("photo", "title", "text", "cta") else "photo"
            if a and (a["type"] == "audio" or a["type"] == "video" and kind != "story"): a = None if a["type"] == "audio" else a
            if not a and st == "photo": st = "text"
            if st == "text" and not (s.get("head") or s.get("body")): continue
            o.append({"asset": a["id"] if a else None, "style": st, "head": str(s.get("head") or "")[:70], "body": str(s.get("body") or "")[:220]})
        if len(o) < (2 if kind == "carousel" else 1): raise ValueError("мало слайдов")
        if kind != "carousel" and not o[0]["asset"] and kind == "post": raise ValueError("пост без фото")
        it["slides"] = o
    it["used"] = sorted({s["asset"] for s in it.get("shots", it.get("slides", [])) if s.get("asset")})
    bad = [A(i)["ai"]["check"] for i in it["used"] if A(i)["ai"]["check"]]
    if bad and not it["check"]: it["check"] = bad[0]
    return it
def settle(it): it["status"] = "scheduled" if S["profile"]["autopilot"] and not it["check"] else "review"
def plan(force=False):
    sl = slots(force)
    if not sl: return
    sl = sl[:8]; pool = [a for a in usable() if not a["ai"]["check"]]; pool = sorted(pool, key=lambda a: (a["used"], -a["ai"]["q"]))[:70]
    W = "пн вт ср чт пт сб вс".split(); recent = [x["hook"] for x in S["items"][-25:]]
    r = ai(f'''{person()}
Рубрики для «Актуального»: {", ".join(h["title"] for h in S["strategy"].get("highlights", []))}. Фирменный приём: {S["strategy"].get("signature")}
МАТЕРИАЛЫ (id | тип | описание | настроение | качество):\n{shelf(pool)}
ПРОШЛЫЕ РЕЗУЛЬТАТЫ: {past()}
НЕ ПОВТОРЯЙ зацепки: {json.dumps(recent, ensure_ascii=False)}
Лицо хозяина должно запоминаться: он в кадре минимум в двух публикациях из трёх, если материал позволяет. Одну публикацию из набора сделай экспериментом: новая тема, подача или длина; начни её "why" со слова «Проверяю».
Собери контент ровно под эти слоты, в том же порядке: {"; ".join(f"{i + 1}) {k} — {W[t.astimezone(tz()).weekday()]} {t.astimezone(tz()):%d.%m %H:%M}" for i, (k, t) in enumerate(sl))}.
Один и тот же кадр не ставь в разные публикации, кроме историй. Форматы, рубрики и зацепки чередуй. Истории поддерживают связь с аудиторией и ведут к ближайшему посту.
Форма: {{"items":[{FORM}]}}''')
    n = 0; items = r.get("items") or []
    for (k, t), x in zip(sl, items):
        try: it = fix(x, k, t); make(it)
        except Exception as e: log(f"Не собрал {k}: {str(e)[:120]}", True); continue
        for i in it["used"]: A(i)["used"] += 1
        settle(it); S["items"].append(it); n += 1; save("Монтирую контент")
    if n: S["last"]["plan"] = iso(now()); log(f"Подготовил публикаций: {n}")
    elif items: S["last"]["plan"] = iso(now())
def redo(it, wish):
    pool = sorted([a for a in usable() if not a["ai"]["check"] or a["id"] in it["used"]], key=lambda a: (a["id"] not in it["used"], a["used"]))[:50]
    cur = {k: it.get(k) for k in ("kind", "hook", "caption", "slides", "shots", "cover", "music")}
    r = ai(f'{person()}\nМАТЕРИАЛЫ:\n{shelf(pool)}\nТЕКУЩИЙ ВАРИАНТ: {json.dumps(cur, ensure_ascii=False)}\nПеределай публикацию (формат {it["kind"]} сохрани). Пожелание хозяина: «{wish or "сделай заметно сильнее, другой угол"}».\nФорма: {FORM}')
    r = (r.get("items") or [r])[0] if isinstance(r, dict) else r[0]
    n = fix(r, it["kind"], dt(it["at"])); n["id"] = it["id"]
    try: make(n)
    except Unsafe: drop(it); S["items"].remove(it); log("Убрал из плана: в новом варианте нашлась обнажёнка", True); return
    for i in set(n["used"]) - set(it["used"]): A(i)["used"] += 1
    n["check"] = n["check"] or ""; it.clear(); it.update(n); settle(it); log("Переделал: " + it["title"])

# ---------- графика ----------
GF = "https://raw.githubusercontent.com/google/fonts/main/ofl/"
FONTS = {"modern": ("unbounded/Unbounded%5Bwght%5D.ttf", 700, .86), "elegant": ("playfairdisplay/PlayfairDisplay%5Bwght%5D.ttf", 700, 1.05), "bold": ("oswald/Oswald%5Bwght%5D.ttf", 700, 1.15), "text": ("manrope/Manrope%5Bwght%5D.ttf", 600, 1)}
def font(kind, size):
    path, w, k = FONTS.get(kind, FONTS["modern"]); f = Path(E("FONT_DIR", str(TMP))) / (path.split("/")[0] + ".ttf")
    if not f.exists() and not FAST:
        try: r = requests.get(GF + path, timeout=30); r.raise_for_status(); f.write_bytes(r.content)
        except Exception: pass
    if f.exists():
        t = ImageFont.truetype(str(f), int(size * k))
        try: t.set_variation_by_axes([w])
        except Exception: pass
        return t
    return ImageFont.truetype("DejaVuSans-Bold.ttf" if kind != "text" else "DejaVuSans.ttf", int(size * .88))
plain = lambda t: re.sub(r"\s+", " ", re.sub(r"[^\w\s.,!?:;—–\-«»\"'()%№/+…&₽$€°]", "", str(t))).strip()
def rgb(h): h = (h or "#e8311a").lstrip("#"); return tuple(int(h[i:i + 2], 16) for i in (0, 2, 4)) if re.fullmatch("[0-9a-fA-F]{6}", h) else (232, 49, 26)
def ink(c): return (17, 17, 17) if (c[0] * .299 + c[1] * .587 + c[2] * .114) > 150 else (255, 255, 255)
def wrap(t, f, w):
    o, c = [], ""
    for x in t.split():
        n = (c + " " + x).strip()
        if f.getlength(n) <= w or not c: c = n
        else: o.append(c); c = x
    return o + [c] if c else o
def fit(t, kind, size, w, lines, low=30):
    while True:
        f = font(kind, size); l = wrap(t, f, w)
        if size <= low or len(l) <= lines and all(f.getlength(x) <= w for x in l): return f, l
        size -= 4
def block(d, x, y, l, f, fill, lh=1.14, anchor="l", stroke=0):
    s = int(f.size * lh)
    for i, t in enumerate(l): d.text((x, y + i * s), t, font=f, fill=fill, anchor=anchor + "a", stroke_width=stroke, stroke_fill=(0, 0, 0))
    return y + len(l) * s
LOOK = {"natural": (1.03, 1.05, (1, 1, 1)), "warm": (1.03, 1.05, (1.05, 1.0, .93)), "cool": (1.05, .97, (.95, 1.0, 1.06)), "film": (.94, .88, (1.03, 1.0, .95)), "bw": (1.12, 0, (1, 1, 1))}
def grade(im):
    c, s, m = LOOK.get(S["profile"]["look"], LOOK["natural"]); im = Image.blend(im, ImageOps.autocontrast(im, cutoff=.4, preserve_tone=True), .5)
    im = ImageEnhance.Color(ImageEnhance.Contrast(im).enhance(c)).enhance(s)
    if m != (1, 1, 1): im = Image.merge("RGB", [b.point(lambda v, k=k: min(255, int(v * k))) for b, k in zip(im.split(), m)])
    return im.filter(ImageFilter.UnsharpMask(1.2, 45, 3))
def vgrade():
    c, s, m = LOOK.get(S["profile"]["look"], LOOK["natural"]); f = f"eq=contrast={c}:saturation={s}"
    return f + ("" if m == (1, 1, 1) else f",colorchannelmixer=rr={m[0]}:gg={m[1]}:bb={m[2]}")
def crop(a, size, im=None):
    im = im or opn(a); W, H = size; k = max(W / im.width, H / im.height); w, h = W / k, H / k; q = a["ai"]
    x = clamp(q["fx"] * im.width - w / 2, 0, im.width - w); y = clamp(q["fy"] * im.height - h * .45, 0, im.height - h)
    return im.resize(size, Image.LANCZOS, box=(x, y, x + w, y + h))
def frame(a, t=None):
    if a["type"] == "photo": return opn(a)
    p = TMP / "fr.jpg"; ff("-ss", t if t is not None else (a["ai"]["moments"][0]["t0"] + .2), "-i", afile(a), "-frames:v", "1", "-q:v", "2", p); return Image.open(p).convert("RGB")
def shade(im, y0, y1, a=205):
    m = Image.new("L", (1, im.height)); m.putdata([int(a * clamp((y - y0) / (y1 - y0), 0, 1) ** 1.3) for y in range(im.height)])
    im.paste((12, 10, 10), (0, 0), m.resize(im.size)); return im
def slide(s, size, i=0, n=1, tall=False):
    W, H = size; P = S["profile"]; c = rgb(P["color"]); a = A(s["asset"]) if s["asset"] else None; head, body = plain(s["head"]), plain(s["body"]); m = 84; bot = H - (330 if tall else 96); w = W - 2 * m
    if s["style"] in ("text",) or not a:
        bg = c if (i // 2) % 2 == 0 or s["style"] == "cta" else (246, 244, 240) if ink(c) == (255, 255, 255) else (20, 20, 20)
        fg = ink(bg); im = Image.new("RGB", size, bg); d = ImageDraw.Draw(im); f, l = fit(head, P["font"], 88, w, 6); fb, lb = fit(body, "text", 46, w, 9)
        h = len(l) * f.size * 1.14 + (50 + len(lb) * fb.size * 1.36 if lb else 0); y = (H - h) / 2 - 20
        y = block(d, m, y, l, f, fg)
        if lb: block(d, m, y + 50, lb, fb, fg, 1.36)
    else:
        im = grade(crop(a, size, frame(a))); 
        if s["style"] == "photo" and not (tall and (head or body)): return im
        f, l = fit(head, P["font"], 92 if s["style"] == "title" else 76, w, 5); fb, lb = fit(body, "text", 42, w, 5)
        h = len(l) * f.size * 1.14 + (28 + len(lb) * fb.size * 1.34 if lb else 0); y = bot - h; shade(im, y - 340, H - 60); d = ImageDraw.Draw(im)
        if head: d.rectangle((m, y - 42, m + 96, y - 30), fill=c)
        y = block(d, m, y, l, f, (255, 255, 255))
        if lb: block(d, m, y + 28, lb, fb, (255, 255, 255), 1.34)
    if n > 1:
        d = ImageDraw.Draw(im); f = font("text", 30); fg = ink(im.getpixel((W - 60, 50))) if s["style"] == "text" or not a else (255, 255, 255)
        if S["account"].get("username"): d.text((m, 56), "@" + S["account"]["username"], font=f, fill=fg, stroke_width=0 if fg != (255, 255, 255) or not a else 1, stroke_fill=(0, 0, 0))
        if i < n - 1: x, y = W - m, 74; d.line((x - 58, y, x, y), fill=fg, width=5); d.line((x - 20, y - 18, x, y), fill=fg, width=5); d.line((x - 20, y + 18, x, y), fill=fg, width=5)
    return im
def hl_cover(a):
    im = grade(crop(a, (1080, 1080), frame(a))); o = Image.new("RGB", TALL, rgb(S["profile"]["color"])); o.paste(im, (0, 420)); return o
def title(text, y=330, sub=False):
    """Титр для видео: прозрачный слой в безопасной зоне Reels."""
    im = Image.new("RGBA", TALL, (0, 0, 0, 0)); d = ImageDraw.Draw(im); t = plain(text)
    if not t: return im
    f, l = fit(t, "text" if sub else S["profile"]["font"], 58 if sub else 78, 860, 3); s = int(f.size * 1.3); c = (255, 255, 255) if sub else rgb(S["profile"]["color"])
    y = 1330 if sub else y
    for i, x in enumerate(l):
        w = f.getlength(x); X = (1080 - w) / 2 if sub else 80; Y = y + i * s; d.rounded_rectangle((X - 24, Y - 8, X + w + 24, Y + s - 6), 14, fill=(*((15, 15, 15) if sub else c), 235)); d.text((X, Y + (s - 14) / 2), x, font=f, fill=(*((255, 255, 255) if sub else ink(c)), 255), anchor="lm")
    return im

# ---------- звук и ролики ----------
def tune(mood, sec, seed):
    """Простая собственная музыкальная подложка — без чужих авторских прав."""
    r = random.Random(seed); sr = 48000; bpm = {"calm": 80, "drive": 120}.get(mood, 100); b = 60 / bpm; n = int(sr * (sec + .5)); t = np.arange(n) / sr; o = np.zeros(n)
    root = r.choice([45, 47, 48, 50]); prog = r.choice([[(0, 3, 7, 10), (8, 12, 15, 19), (3, 7, 10, 14), (10, 14, 17, 20)], [(0, 4, 7, 11), (9, 12, 16, 19), (5, 9, 12, 16), (7, 11, 14, 17)]]); hz = lambda m: 440 * 2 ** ((m - 69) / 12)
    def add(at, x):
        i = int(at * sr); e = min(n, i + len(x)); 
        if i < n: o[i:e] += x[:e - i]
    L = int(b * 4 * sr); T = np.arange(L + 9600) / sr; bar = 0
    while bar * b * 4 < sec:
        ch = prog[bar % 4]; env = np.minimum(1, T / .35) * np.minimum(1, np.maximum(0, (T[-1] - T) / .2))
        add(bar * b * 4, sum((np.sin(2 * np.pi * hz(root + c + 12) * T * k) + .35 * np.sin(4 * np.pi * hz(root + c + 12) * T * k)) for c in ch for k in (.998, 1.002)) * env * .022)
        for q in range(8):
            if mood != "calm" or q % 2 == 0:
                x = np.arange(int(sr * .5)) / sr; add((bar * 4 + q / 2) * b, np.sin(2 * np.pi * hz(root + 24 + r.choice(ch)) * x) * np.exp(-x * 9) * .07)
        for q in range(4):
            x = np.arange(int(sr * .28)) / sr
            if q % 2 == 0 or mood == "drive": add((bar * 4 + q) * b, np.sin(2 * np.pi * (48 * x + 9 * (1 - np.exp(-x * 30)))) * np.exp(-x * 13) * (.2 if mood == "calm" else .36))
            x = np.arange(int(sr * .05)) / sr; add((bar * 4 + q + .5) * b, np.random.default_rng(q).normal(size=len(x)) * np.exp(-x * 90) * .035)
        bar += 1
    p = TMP / "tune.wav"; o = np.tanh(o * 1.3) * .8
    with wave.open(str(p), "wb") as w: w.setnchannels(1); w.setsampwidth(2); w.setframerate(sr); w.writeframes((o * 32000).astype("<i2").tobytes())
    return p, b
X264 = ["-c:v", "libx264", "-preset", "ultrafast" if FAST else "medium", "-crf", "20", "-maxrate", "9M", "-bufsize", "18M", "-bf", "0", "-g", "60", "-flags", "+cgop", "-pix_fmt", "yuv420p", "-color_primaries", "bt709", "-color_trc", "bt709", "-colorspace", "bt709", "-r", "30", "-video_track_timescale", "30000"]
def shot(s, i, first=False):
    a = A(s["asset"]); d = round(s["t1"] - s["t0"], 2); o = TMP / f"s{i}.mp4"; fr = max(2, round(d * 30)); d = fr / 30; ov = []
    if s["text"]: ov.append((title(s["text"]), 0, d))
    if s["sound"] and a["type"] == "video":
        for m in a["ai"].get("speech", []):
            u, v = max(m["t0"], s["t0"]) - s["t0"], min(m["t1"], s["t1"]) - s["t0"]
            if v - u > .25: ov.append((title(m["text"], sub=True), u, v))
    inp, F = [], ""
    if a["type"] == "photo":
        p = TMP / f"p{i}.jpg"; crop(a, (1620, 2880)).save(p, quality=94); z = f"1+0.10*on/{fr}" if i % 2 == 0 else f"1.10-0.10*on/{fr}"
        inp = ["-i", p]; F = f"[0:v]zoompan=z='{z}':x='iw/2-(iw/zoom/2)':y='ih/2-(ih/zoom/2)':d={fr}:s=1080x1920:fps=30,{vgrade()},setsar=1[b]"
    else:
        inp = ["-ss", s["t0"], "-t", d + .2, "-i", afile(a)]; q = a["ai"]
        if a["w"] > a["h"] * 1.15: F = f"[0:v]split[x][y];[x]scale=270:480:force_original_aspect_ratio=increase,crop=270:480,gblur=12,scale=1080:1920,eq=brightness=-0.08[g];[y]scale=-2:900,crop=1080:900:'(iw-1080)*{q['fx']}':0[f];[g][f]overlay=0:510,{vgrade()},fps=30,tpad=stop_mode=clone:stop_duration=1,setsar=1[b]"
        else: F = f"[0:v]scale=1080:1920:force_original_aspect_ratio=increase,crop=1080:1920:'(iw-1080)*{q['fx']}':'(ih-1920)*{q['fy']}',{vgrade()},fps=30,tpad=stop_mode=clone:stop_duration=1,setsar=1[b]"
    last, k = "b", 1
    for im, u, v in ov:
        p = TMP / f"o{i}_{k}.png"; im.save(p); inp += ["-i", p]; F += f";[{last}][{k}:v]overlay=0:0:enable='between(t,{u:.2f},{v:.2f})'[v{k}]"; last = f"v{k}"; k += 1
    snd = s["sound"] and a.get("snd")
    if not snd: inp += ["-f", "lavfi", "-t", d, "-i", "anullsrc=r=48000:cl=stereo"]
    F += f";[{'0' if snd else k}:a]aresample=48000,aformat=channel_layouts=stereo," + ("loudnorm=I=-16:TP=-1.5," if snd else "") + f"aresample=48000,apad,atrim=0:{d:.3f}" + (f",afade=t=in:d=0.04,afade=t=out:st={max(0, d - .05):.2f}:d=0.05" if snd else "") + "[a]"
    ff(*inp, "-filter_complex", F, "-map", f"[{last}]", "-map", "[a]", "-frames:v", fr, *X264, "-c:a", "pcm_s16le", "-ar", "48000", o.with_suffix(".mov")); return o.with_suffix(".mov"), d
def reel(it):
    sh = it["shots"]; own = [a for a in S["assets"] if a["type"] == "audio"]; tot = sum(s["t1"] - s["t0"] for s in sh)
    voice = any(s["sound"] for s in sh)
    if own: a = min(own, key=lambda a: a["used"]); a["used"] += 1; mus, beat = afile(a), 0
    else:
        mus, beat = tune(it["music"], tot + 4, it["id"])
        for s in sh:   # склейки попадают в долю
            if not s["sound"]:
                a = A(s["asset"]); d = max(2, round((s["t1"] - s["t0"]) / beat)) * beat
                if a["type"] == "photo" or s["t0"] + d <= a["dur"]: s["t1"] = round(s["t0"] + d, 3)
    ps = [shot(s, i) for i, s in enumerate(sh)]; tot = sum(d for _, d in ps); (TMP / "l.txt").write_text("".join(f"file '{p}'\n" for p, _ in ps)); o = TMP / "reel.mp4"
    vol = f"volume='" + "+".join(f"0.16*between(t,{sum(d for _, d in ps[:i]):.2f},{sum(d for _, d in ps[:i + 1]):.2f})" if s["sound"] else f"0.75*between(t,{sum(d for _, d in ps[:i]):.2f},{sum(d for _, d in ps[:i + 1]):.2f})" for i, s in enumerate(sh)) + "':eval=frame"
    ff("-f", "concat", "-safe", "0", "-i", TMP / "l.txt", "-stream_loop", "-1", "-i", mus, "-filter_complex", f"[1:a]aresample=48000,aformat=channel_layouts=stereo,{vol},atrim=0:{tot:.3f},afade=t=in:d=0.2,afade=t=out:st={max(0, tot - .9):.2f}:d=0.9[m];[0:a][m]amix=inputs=2:normalize=0:duration=first,alimiter=limit=0.93[a]", "-map", "0:v", "-map", "[a]", "-c:v", "copy", "-c:a", "aac", "-b:a", "128k", "-ar", "48000", "-t", f"{tot:.3f}", "-use_editlist", "0", "-movflags", "+faststart", o)
    a = A(sh[0]["asset"]); cv = slide({"asset": a["id"], "style": "title", "head": it["cover"] or it["hook"], "body": ""}, TALL, tall=True) if a["type"] == "photo" else None
    if cv is None:
        im = grade(crop(a, TALL, frame(a, s["t0"] if (s := sh[0]) else 0))); f, l = fit(plain(it["cover"] or it["hook"]), S["profile"]["font"], 92, 912, 4); h = len(l) * f.size * 1.14; y = 1920 - 480 - h; shade(im, y - 340, 1860); d = ImageDraw.Draw(im); d.rectangle((84, y - 42, 180, y - 30), fill=rgb(S["profile"]["color"])); block(d, 84, y, l, f, (255, 255, 255)); cv = im
    it["dur"] = round(tot, 1); return o.read_bytes(), jpg(cv)
def make(it):
    """Собирает готовые файлы публикации."""
    for p in {p.rsplit(".", 1)[0] for p in hub.files if p.startswith(f"m/{it['id']}/")}: hub.rm(p)
    fs = []
    def out(b, x): p = f"m/{it['id']}/{len(fs)}-{nid()[:4]}{x}"; fs.append({"p": p, "n": hub.put(p, b), "x": x}); 
    if it["kind"] == "reel": v, c = reel(it); out(v, "mp4"); out(c, "jpg")
    elif it["kind"] == "story":
        s = it["slides"][0]; a = A(s["asset"]) if s["asset"] else None
        if a and a["type"] == "video":
            m = max(a["ai"]["moments"], key=lambda m: m["score"]); e = clamp(m["t1"], min(a["dur"], m["t0"] + 3.2), m["t0"] + 15); q = {"asset": a["id"], "t0": m["t0"], "t1": e, "text": s["head"], "sound": bool(a.get("snd"))}
            if e - m["t0"] < 3.1: q["t0"] = max(0, e - 3.2)
            if e - q["t0"] < 3.05: s["style"] = "title"; out(jpg(slide(s, TALL, tall=True)), "jpg")
            else: p, d = shot(q, 0); o = TMP / "st.mp4"; ff("-i", p, "-c:v", "copy", "-c:a", "aac", "-b:a", "128k", "-use_editlist", "0", "-movflags", "+faststart", o); out(o.read_bytes(), "mp4"); out(jpg(crop(a, TALL, frame(a, q["t0"]))), "jpg")
        else: out(jpg(slide(s, TALL, tall=True)), "jpg")
    else:
        for i, s in enumerate(it["slides"]): out(jpg(slide(s, FEED, i, len(it["slides"]))), "jpg")
    it["files"] = fs; bl = [(hub.get(f["p"]), f["x"]) for f in fs]
    try: verify(bl)
    except Unsafe:
        drop(it); it["files"] = []; raise
    im = Image.new("RGB", (1500, 1000), (255, 255, 255)); sh = []
    for b, x in bl:
        if x != "mp4": sh.append(Image.open(io.BytesIO(b))); continue
        p = TMP / "chk.mp4"; p.write_bytes(b); D = float(probe(p)["format"]["duration"])
        for k in range(7): ff("-ss", D * (k + .5) / 7, "-i", p, "-frames:v", "1", TMP / "ck.jpg"); sh.append(Image.open(TMP / "ck.jpg").convert("RGB"))
    for k, f in enumerate(sh[:10]): im.paste(ImageOps.contain(f.convert("RGB"), (296, 496)), (k % 5 * 300, k // 5 * 500))
    try:
        r = ai("Ты модератор Instagram. Перед тобой кадры готовой публикации и её текст: «" + caption(it)[:1200] + "». Есть ли нарушение норм сообщества: обнажённость, сексуальный подтекст, насилие, наркотики, оружие, травля, чужие личные данные, реклама? Форма: {\"ok\":true|false,\"nude\":true|false,\"why\":\"коротко\"}", [("image/jpeg", jpg(im, 82))], .1)
        if r.get("nude"): drop(it); it["files"] = []; raise Unsafe("модератор увидел обнажёнку")
        if not r.get("ok"): it["check"] = it["check"] or "Может нарушать нормы Instagram: " + str(r.get("why") or "")[:180]
    except AIError: it["check"] = it["check"] or "ИИ не смог проверить публикацию на нормы Instagram. Посмотрите сами."
    th = Image.open(io.BytesIO(hub.get(fs[-1 if fs[0]["x"] == "mp4" else 0]["p"]))); th.thumbnail((420, 640)); hub.put("t/" + it["id"], jpg(th, 80)); it["rev"] = nid()[:6]

# ---------- Instagram ----------
def ig(m, path, base=None, **kw):
    kw["access_token"] = K["ig"]
    try: r = requests.request(m, f"{base or IGV}/{path}", timeout=90, **({"params": kw} if m == "GET" else {"data": kw})); j = r.json()
    except (requests.RequestException, ValueError) as e: raise IGError("Instagram не ответил: " + type(e).__name__)
    if "error" in j or not r.ok:
        e = j.get("error") or {}; e = e if isinstance(e, dict) else {"message": str(e)}
        if e.get("code") == 190: K["igbad"] = "Доступ к Instagram истёк или отозван. Нужен новый ключ."; hub.put("keys", json.dumps(K).encode())
        raise IGError(e.get("error_user_msg") or e.get("message") or r.text[:200], e.get("code", r.status_code))
    return j
ready = lambda: bool(K.get("ig")) and not K.get("igbad")
def account():
    j = ig("GET", "me", fields="user_id,username,name,account_type,followers_count,media_count"); S["account"] = {**S["account"], **j, "at": iso(now())}
    d = now().astimezone(tz()).strftime("%Y-%m-%d"); f = S["growth"]["followers"]
    if j.get("followers_count") is not None:
        if f and f[-1]["d"] == d: f[-1]["n"] = j["followers_count"]
        else: f.append({"d": d, "n": j["followers_count"]})
        S["growth"]["followers"] = f[-400:]
    if not S["history"]:
        own = {x.get("ig", {}).get("id") for x in S["items"]}
        S["history"] = [{"формат": m.get("media_type"), "подпись": (m.get("caption") or "")[:140], "лайки": m.get("like_count"), "комментарии": m.get("comments_count")} for m in ig("GET", "me/media", fields="caption,media_type,like_count,comments_count,timestamp", limit=30).get("data", []) if m["id"] not in own]
    if (now() - dt(K.get("ig_at", iso(now())))).days >= 7:
        try: r = ig("GET", "refresh_access_token", base=IG, grant_type="ig_refresh_token"); K["ig"] = r["access_token"]; K["ig_at"] = iso(now()); hub.put("keys", json.dumps(K).encode())
        except IGError as e: log("Не продлил доступ к Instagram: " + str(e), True)
def wait(cid):
    for i in range(40):
        s = ig("GET", cid, fields="status_code,status"); c = s.get("status_code")
        if c in ("FINISHED", "PUBLISHED"): return c
        if c in ("ERROR", "EXPIRED"): raise IGError("Instagram не принял файл: " + str(s.get("status"))[:160])
        time.sleep(.05 if FAST else 10)
    raise IGError("Instagram слишком долго обрабатывает файл")
def video(uid, b, **kw):
    """Сначала прямая загрузка, при отказе — по временной ссылке."""
    try:
        c = ig("POST", f"{uid}/media", upload_type="resumable", **kw); u = c.get("uri") or f"{RUP}/ig-api-upload/v25.0/{c['id']}"
        r = requests.post(u, data=b, timeout=600, headers={"Authorization": "OAuth " + K["ig"], "offset": "0", "file_size": str(len(b))})
        if not r.ok: raise IGError("загрузка видео: " + r.text[:120])
        wait(c["id"]); return c["id"]
    except (IGError, requests.RequestException) as e:
        if K.get("igbad"): raise
        say("resumable:", e); c = ig("POST", f"{uid}/media", video_url=hub.public([(b, "mp4")])[0], **kw); wait(c["id"]); return c["id"]
def caption(it): return (it["caption"].strip() + ("\n\n" + " ".join("#" + t for t in it["tags"]) if it["tags"] else ""))[:2200]
def publish(it):
    uid = S["account"].get("user_id") or ig("GET", "me", fields="user_id")["user_id"]; g = it.setdefault("ig", {})
    try:
        if g.get("cid") and it["status"] == "publishing":      # прошлый запуск оборвался — проверяем, не вышел ли пост
            try: done = ig("GET", g["cid"], fields="status_code").get("status_code") == "PUBLISHED"
            except IGError: done = False
            if done: it["status"] = "published"; log("Опубликовано: " + it["title"]); return
        it["status"] = "publishing"; f = [(hub.get(x["p"]), x["x"]) for x in it["files"]]; verify(f)
        if it["kind"] == "reel": cid = video(uid, f[0][0], media_type="REELS", caption=caption(it), share_to_feed="true", cover_url=hub.public([f[1]])[0])
        elif it["kind"] == "story": cid = video(uid, f[0][0], media_type="STORIES") if f[0][1] == "mp4" else ig("POST", f"{uid}/media", media_type="STORIES", image_url=hub.public(f[:1])[0])["id"]
        elif len(f) == 1: cid = ig("POST", f"{uid}/media", image_url=hub.public(f)[0], caption=caption(it), **({"alt_text": it["alt"]} if it["alt"] else {}))["id"]
        else:
            ch = [ig("POST", f"{uid}/media", image_url=u, is_carousel_item="true")["id"] for u in hub.public(f)]
            for c in ch: wait(c)
            cid = ig("POST", f"{uid}/media", media_type="CAROUSEL", children=",".join(ch), caption=caption(it))["id"]
        wait(cid); g["cid"] = cid; save("Публикую")
        g["id"] = ig("POST", f"{uid}/media_publish", creation_id=cid)["id"]; it["status"] = "published"; it["at"] = iso(now()); it.pop("error", None)
        try: g["url"] = ig("GET", g["id"], fields="permalink").get("permalink")
        except IGError: pass
        log("Опубликовано: " + it["title"])
    except Unsafe as e:
        log(f"Остановил «{it['title']}»: {e}", True)
        if GUARD: drop(it); S["items"].remove(it)
        else: it["status"] = "scheduled"
    except (IGError, requests.RequestException, RuntimeError) as e:
        it["tries"] = it.get("tries", 0) + 1; it["error"] = str(e)[:240]; log(f"Не вышло опубликовать «{it['title']}»: {e}", True)
        if K.get("igbad"): it["status"] = "scheduled"; it["tries"] = 0
        elif it["tries"] >= 3: it["status"] = "manual"
        elif not g.get("cid"): it["status"] = "scheduled"; it["at"] = iso(now() + timedelta(minutes=0 if FAST else 15))
    finally: hub.delref("pub"); save()
def due():
    n = now()
    if not GUARD: return
    for it in sorted(S["items"], key=lambda x: x["at"]):
        if it["status"] == "publishing" and ready(): publish(it); continue
        if it["status"] != "scheduled" or dt(it["at"]) > n: continue
        if not K.get("ig"): it["status"] = "manual"; log("Пора выложить: " + it["title"]); continue
        if not ready(): continue
        if (n - dt(it["at"])).total_seconds() > 6 * 3600:
            t = besttime(n.astimezone(tz()).date(), it["kind"]) or besttime(n.astimezone(tz()).date() + timedelta(days=1), it["kind"]); it["at"] = iso(t); log("Перенёс опоздавшее: " + it["title"]); continue
        publish(it)
FEEDM = "reach,views,likes,comments,saved,shares,total_interactions"
def stats():
    n = now(); q = False
    for it in S["items"]:
        if it["status"] != "published" or not it.get("ig", {}).get("id"): continue
        age = (n - dt(it["at"])).total_seconds() / 3600; seen = (n - dt(it["stat_at"])).total_seconds() / 3600 if it.get("stat_at") else 999
        if it["kind"] == "story" and age > 25 or age > 24 * 45 or seen < (1 if it["kind"] == "story" else 3 if age < 72 else 20): continue
        sets = {"story": ["reach,views,replies,shares,follows,profile_visits", "reach,replies"], "reel": [FEEDM + ",ig_reels_avg_watch_time", "reach,likes,comments,saved,shares"]}.get(it["kind"], [FEEDM + ",follows,profile_visits", "reach,likes,comments,saved,shares"])
        for m in sets:
            try:
                o = {}
                for d in ig("GET", it["ig"]["id"] + "/insights", metric=m).get("data", []):
                    v = (d.get("total_value") or {}).get("value"); v = v if v is not None else (d.get("values") or [{}])[0].get("value")
                    if isinstance(v, (int, float)): o[d["name"]] = v
                if o: it["stats"] = {**it.get("stats", {}), **o}; it["stat_at"] = iso(n); q = True
                break
            except IGError as e:
                if K.get("igbad"): return
    if q:
        for st in (True, False):
            l = [x for x in S["items"] if x.get("stats", {}).get("reach") and (x["kind"] == "story") == st]
            if l:
                v = lambda x: x["stats"]["reach"] + 8 * x["stats"].get("shares", 0) + 6 * x["stats"].get("saved", 0) + 15 * x["stats"].get("follows", 0); med = sorted(map(v, l))[len(l) // 2] or 1
                for x in l: x["score"] = round(v(x) / med, 2)
def review():
    l = [{"формат": x["kind"], "рубрика": x["pillar"], "зацепка": x["hook"], "время": dt(x["at"]).astimezone(tz()).strftime("%a %H:%M"), "длина": x.get("dur"), "цифры": x["stats"]} for x in S["items"] if x["status"] == "published" and x.get("stats")][-40:]
    if len(l) < 4: return
    r = ai(f'{person()}\nПУБЛИКАЦИИ С ЦИФРАМИ: {json.dumps(l, ensure_ascii=False)}\nПОДПИСЧИКИ ПО ДНЯМ: {json.dumps(S["growth"]["followers"][-30:])}\nРазбери результаты. Различай закономерность и случайность: если данных мало, прямо скажи. Форма: {{"report":"3–5 простых фраз хозяину: что сработало, что нет, что меняю","learn":["до 6 конкретных правил для следующих публикаций"]}}', temp=.4)
    S["growth"].update(report=str(r.get("report", ""))[:900], learn=[str(x)[:200] for x in (r.get("learn") or [])][:6], at=iso(now())); S["last"]["review"] = iso(now()); log("Разобрал результаты недели")

# ---------- команды из приложения ----------
def inbox():
    n = 0; gone = []; S.pop("later", None)
    def flush():
        if gone: save("Принимаю материалы"); [hub.delref(x) for x in gone]; gone.clear()
    for r in sorted(hub.q("GET", "git/matching-refs/heads/in/", ok404=True) or [], key=lambda r: r["ref"]):
        name = r["ref"][11:]; cid = name[3:]
        if cid in S["done"]: hub.delref(name); continue
        if hub.left < 150: S["later"] = 1; break           # лимит запросов GitHub: продолжим в следующий запуск
        try:
            m = hub.q("GET", "git/commits/" + r["object"]["sha"]); fs = {e["path"]: e["sha"] for e in hub.q("GET", "git/trees/" + m["tree"]["sha"])["tree"]}
            if "cmd" in fs: 
                c = json.loads(dec(hub.blob(fs["cmd"])))
                if not GUARD and c["t"] in ("upload", "redo", "now"): S["later"] = 1; continue
                command(c, fs)
            else:
                c = json.loads(dec(base64.b64decode(m["message"])))
                if not GUARD: S["later"] = 1; continue
                pack(c, fs["f0"])
        except AIError as e:
            log("ИИ пока недоступен: " + str(e), True)
            if c.get("t") == "redo" and I(c.get("id")): I(c["id"])["error"] = "ИИ сейчас недоступен, попробуйте позже"
        except Exception as e:
            say(traceback.format_exc()); k = S.setdefault("retry", {}); k[cid] = k.get(cid, 0) + 1
            if k[cid] < 3: S["later"] = 1; continue          # сбой связи: файлы не теряем, пробуем снова
            k.pop(cid); log("Не удалось выполнить команду: " + str(e)[:160], True)
        S.get("retry", {}).pop(cid, None); S["done"].append(cid); gone.append(name); n += 1
        if len(gone) >= 4: flush()
    flush(); return n
def command(c, fs):
    t = c["t"]; it = I(c.get("id")) if c.get("id") else None
    if t == "upload":
        if c.get("k") and any(a.get("k") == c["k"] for a in S["assets"]): return
        raw = b"".join(dec(hub.blob(fs[f"f{i}"])) for i in range(c["parts"])); a = ingest(raw, c.get("name", "файл"), c.get("mime", "")); a["k"] = c.get("k"); a["d"] = a.get("d") or str(c.get("d", ""))[:10]; S["assets"].append(a); log("Не взял видео: найдена обнажёнка" if a.get("drop") == NUDE else "Принял: " + a["name"])
    elif t == "keys":
        for k in ("ai", "ig"):
            if c.get(k): K[k] = c[k].strip(); K.pop(k + "bad", None); K[k + "_at"] = iso(now()); S["last"].pop("account" if k == "ig" else "plan", None)
        if c.get("ig") == "": K.pop("ig", None); S["account"] = {}
        hub.put("keys", json.dumps(K).encode())
    elif t == "profile":
        old = dict(S["profile"]); S["profile"] = {**old, **{k: v for k, v in c["p"].items() if k in PROFILE}}
        if any(old[k] != S["profile"][k] for k in ("topic", "audience", "known", "tone", "goal", "fix")): S["last"].pop("strategy", None); S["last"].pop("portrait", None)
        if not old["autopilot"] and S["profile"]["autopilot"]:
            for x in S["items"]:
                if x["status"] == "review" and not x["check"] and dt(x["at"]) > now(): x["status"] = "scheduled"
        if old["autopilot"] and not S["profile"]["autopilot"]:
            for x in S["items"]:
                if x["status"] == "scheduled" and not x.get("ok"): x["status"] = "review"
    elif t == "plan": S["force"] = True
    elif t == "strategy": S["last"].pop("strategy", None)
    elif t == "person":
        for p in S["people"]:
            if p["id"] in c["ids"]: p["ok"] = bool(c["ok"])
        S["last"].pop("plan", None)
        if not c["ok"]:                                    # запрет действует и на уже готовое
            for x in list(S["items"]):
                if x["status"] in ("scheduled", "review", "manual") and any(set((A(i).get("ai") or {}).get("ppl", [])) & set(c["ids"]) for i in x["used"] if A(i)): drop(x); S["items"].remove(x)
    elif t == "ban":                                       # отпечатки запретных альбомов: сами снимки телефон не присылает
        S["ban"]["p"] = sorted(set(S["ban"]["p"]) | set(c["p"])); S["ban"]["on"] = 1; S["ban"]["v"] = S["ban"].get("v") or []; S["ban"]["v"] += [v for v in c.get("v", []) if v not in S["ban"]["v"]]; n = 0
        for a in S["assets"]:
            if a.get("ph") and not a.get("drop") == "запретный альбом" and banned(a["ph"]): purge(a, "запретный альбом"); n += 1
            elif a.get("vh") and a.get("drop") != "запретный альбом" and any(abs(v[1] - a["od"]) <= 1.5 and (int(v[0], 16) ^ int(a["vh"], 16)).bit_count() <= 8 for v in S["ban"]["v"]): purge(a, "запретный альбом"); n += 1
        log(f"Запомнил запретных снимков: {len(c['p']) + len(c.get('v', []))}" + (f", удалил уже загруженных: {n}" if n else ""))
    elif t == "okasset" and A(c["id"]) and A(c["id"]).get("drop") not in (NUDE, "запретный альбом"):
        a = A(c["id"]); a.pop("drop", None)
        if a.get("ai"): a["ai"]["check"] = ""
        elif a.get("t"): a["t"].update(q=10, kid=0)
    elif t == "delasset": S["assets"] = [a for a in S["assets"] if a["id"] != c["id"]]; S["refs"] = [i for i in S["refs"] if i != c["id"]]; hub.rm("a/" + c["id"]); hub.rm("t/" + c["id"])
    elif it and t == "edit":
        for k in ("caption", "tags", "at"):
            if k in c: it[k] = c[k]
    elif it and t == "ok":
        it["check"] = ""; it["ok"] = True; it["status"] = "scheduled"; it.pop("error", None); it["tries"] = 0
        if dt(it["at"]) < now(): d = now().astimezone(tz()).date(); it["at"] = iso(besttime(d, it["kind"]) or besttime(d + timedelta(days=1), it["kind"]))
    elif it and t == "now": it.update(check="", ok=True, status="scheduled", at=iso(now()), tries=0)
    elif it and t == "skip":
        for i in it["used"]:
            if A(i): A(i)["used"] = max(0, A(i)["used"] - 1)
        drop(it); S["items"].remove(it)
    elif it and t == "posted": it["status"] = "published"; it["at"] = iso(now())
    elif it and t == "redo": redo(it, c.get("wish", ""))
def drop(it):
    for p in {p.rsplit(".", 1)[0] for p in hub.files if p.startswith(f"m/{it['id']}/")}: hub.rm(p)
def old(k, h): return k not in S["last"] or (now() - dt(S["last"][k])).total_seconds() > h * 3600
def safe(f, *a):
    try: f(*a); return True
    except AIError as e: log("ИИ пока недоступен: " + str(e), True)
    except IGError as e: log("Instagram: " + str(e), True)
    except Exception as e: say(traceback.format_exc()); log(f"Сбой ({f.__name__}): {str(e)[:160]}", True)
def cycle():
    inbox()
    if ready() and old("account", 6): S["last"]["account"] = iso(now()); safe(account)
    due()
    more = False
    if K.get("ai") and not K.get("aibad") and (S["refs"] or S["profile"]["ready"]) and S["assets"]:
        go = bool(GUARD)
        if go: safe(rescan)
        if go and backlog(): save("Изучаю архив"); go = safe(sort_out)
        if inbox(): more = True
        if go: go = safe(deep)
        compact(); seen = sum(1 for a in S["assets"] if a.get("t") and not a.get("drop")); left = backlog(); more = more or bool(left) and bool(go)
        if go and usable() and (not left or seen >= 300):  # архив изучен целиком или его уже хватает для выводов
            if "portrait" not in S["last"] or seen > S["portrait"].get("n", 0) * 1.5 or old("portrait", 24 * 45):
                save("Составляю портрет"); S["last"]["portrait"] = iso(now())
                if not safe(portrait): S["last"].pop("portrait")
            if old("strategy", 24 * 14): save("Строю стратегию"); safe(strategy)
            if S["strategy"] and (S.get("force") or old("plan", 5)): save("Монтирую контент"); safe(plan, S.pop("force", False))
        if old("review", 24 * 7) and ready(): safe(review)
    if ready(): safe(stats)
    for it in S["items"]:   # архив: тяжёлые файлы вышедших публикаций не храним дольше 30 дней
        if it["status"] == "published" and (now() - dt(it["at"])).days > 30 and it.get("files"): drop(it); it["files"] = []
    due(); save(); return more
def main():
    if not AES: sys.exit("Нет STUDIO_KEY: откройте приложение и нажмите «Подключить»")
    load()
    if not guard_up(): log("Проверка на обнажёнку не запустилась. Пока она не работает, я ничего не принимаю и не публикую.", True)
    more = cycle(); t0 = time.time()
    while more and hub.left > 200 and time.time() - t0 < 50 * 60: more = cycle()
    try: hub.q("PUT", "actions/workflows/smm.yml/enable")
    except Exception: pass
    end = time.time() + 32 * 60                             # ждём близкую публикацию, чтобы выйти минута в минуту
    while not FAST and time.time() < end and hub.left > 200:
        nx = [dt(x["at"]) for x in S["items"] if x["status"] == "scheduled"]; new = hub.q("GET", "git/matching-refs/heads/in/", ok404=True)
        if new and not S.get("later") or any(t <= now() for t in nx) and ready(): cycle(); continue
        if not any(t < now() + timedelta(minutes=30) for t in nx) and time.time() > end - 30 * 60: break
        time.sleep(20)
if __name__ == "__main__":
    try: main()
    except Exception as e:
        say(traceback.format_exc()); sys.exit("Сбой движка: " + type(e).__name__)
