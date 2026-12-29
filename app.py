from flask import Flask, request, jsonify, Response
import asyncio
from Crypto.Cipher import AES
from Crypto.Util.Padding import pad
from google.protobuf.json_format import MessageToJson
import binascii
import aiohttp
import requests
import json
import like_pb2
import like_count_pb2
import uid_generator_pb2
import time
import random
import os
import urllib.parse
import urllib3
import re
import base64
import threading
from collections import defaultdict
from datetime import datetime, timezone, timedelta

urllib3.disable_warnings(urllib3.exceptions.InsecureRequestWarning)

app = Flask(__name__)

app.config["JSONIFY_PRETTYPRINT_REGULAR"] = True
app.config["JSON_SORT_KEYS"] = False
try:
    app.json.ensure_ascii = False
    app.json.sort_keys = False
except Exception:
    pass

# ============================================================
# CONSTANTS
# ============================================================
OB_VERSION = "OB56"
APP_VERSION = "1.132.12"

JWT_TIMEOUT = 10
FAILED_TTL = 300
RACE_TIMEOUT = 20
LIKE_TOTAL_TIMEOUT = 60

# ============================================================
# API KEY + CREDITS
# ============================================================
LIKE_API_KEY = "KHUSHBU"
tgUsername = "@SABBIR_ZAYAN"

# ============================================================
# FOLDER CONFIG
# ============================================================
ACCOUNTS_DIR = "LIKE-ACCOUNTS"
TOKENS_DIR = "LIKE-TOKENS"

os.makedirs(ACCOUNTS_DIR, exist_ok=True)
os.makedirs(TOKENS_DIR, exist_ok=True)

# ============================================================
# SERVER URLS — region-wise
# ============================================================
REGION_TO_SERVER = {
    "BD":  "https://clientbp.ppmainecoonghj.com",
    "IND": "https://clientbp.freefireind.in",
    "ID":  "https://clientbp.ppmainecoonghj.com",
    "ME":  "https://clientbp.ppmainecoonghj.com",
    "PK":  "https://clientbp.ppmainecoonghj.com",
    "RU":  "https://clientbp.ppmainecoonghj.com",
    "BR":  "https://client.us.freefiremobile.com",
    "US":  "https://client.us.freefiremobile.com",
    "SAC": "https://client.us.freefiremobile.com",
    "NA":  "https://client.us.freefiremobile.com",
}

REGION_FAMILY = {
    "BD": "BD", "ID": "BD", "ME": "BD", "PK": "BD", "RU": "BD",
    "IND": "IND",
    "BR": "US", "US": "US", "SAC": "US", "NA": "US",
}

VALID_SERVERS = ["IND", "BR", "US", "SAC", "NA", "BD", "RU", "ID", "ME", "PK"]

# ============================================================
# FILES PER SERVER (txt accounts + json tokens)
# ============================================================
ACCOUNT_FILES = {
    s: os.path.join(ACCOUNTS_DIR, f"account-{s.lower()}.txt")
    for s in VALID_SERVERS
}
TOKEN_FILES = {
    s: os.path.join(TOKENS_DIR, f"token-{s.lower()}.json")
    for s in VALID_SERVERS
}

# ============================================================
# JWT API URLS — guest API only
# ============================================================
JWT_API_URLS = [
    "https://guest-to-token-es.vercel.app/guest?uid={uid}&password={password}",
]

# ============================================================
# CACHES
# ============================================================
liked_cache = defaultdict(set)
token_cache = {}
failed_accounts = {}
TOKEN_MAX_AGE = 86400
TOKEN_MIN_VALIDITY = 1800
CHECK_INTERVAL_MIN = 30
JWT_CONCURRENCY = 50
LIKE_CONCURRENCY = 50

DEAD_ACCOUNT_LOG = defaultdict(set)
DEAD_LOCK = threading.Lock()

# ============================================================
# UID_GENERATOR FIELD DETECTION (FIX FOR AttributeError)
# ============================================================
def _detect_uid_fields():
    """
    uid_generator_pb2.uid_generator মেসেজের প্রকৃত ফিল্ডের নাম স্বয়ংক্রিয়ভাবে সনাক্ত করে।
    রিটার্ন: (uid_field_name, flag_field_name)
    """
    uid_candidates = [
        "krishna_", "saturn_", "uid", "user_id", "account_id",
        "player_uid", "target_uid", "id", "saturn", "krishna"
    ]
    flag_candidates = [
        "teamXdarks", "garena", "team_xdarks", "flag", "team",
        "source", "type", "platform", "game"
    ]
    try:
        desc = uid_generator_pb2.uid_generator.DESCRIPTOR
        available = {f.name for f in desc.fields}
        uid_field = next((c for c in uid_candidates if c in available), None)
        flag_field = next((c for c in flag_candidates if c in available), None)
        if uid_field is None and available:
            # যেকোনো int/uint ফিল্ড fallback
            for f in desc.fields:
                if f.type in (3, 4, 5, 13):  # int32, uint32, int64, uint64
                    uid_field = f.name
                    break
        if flag_field is None:
            # uid_field বাদে অন্য কোনো int ফিল্ড
            for f in desc.fields:
                if f.name != uid_field and f.type in (3, 4, 5, 13):
                    flag_field = f.name
                    break
        return uid_field, flag_field
    except Exception as e:
        print(f"[!] _detect_uid_fields failed: {e}")
        return None, None

_UID_FIELD, _FLAG_FIELD = _detect_uid_fields()
print(f"[*] uid_generator fields → uid='{_UID_FIELD}', flag='{_FLAG_FIELD}'")

# ============================================================
# JWT HELPERS
# ============================================================
def _extract_jwt_claim(token, claim):
    try:
        parts = token.split(".")
        if len(parts) < 2:
            return None
        p = parts[1] + "=" * (-len(parts[1]) % 4)
        payload = json.loads(base64.urlsafe_b64decode(p).decode("utf-8", errors="ignore"))
        return payload.get(claim)
    except Exception:
        return None

def _extract_release_version(token_info):
    v = token_info.get("version", "")
    if v and "OB" in v:
        m = re.search(r"OB\d+", v)
        if m:
            return m.group(0)
    jwt_ob = _extract_jwt_claim(token_info.get("token", ""), "release_version")
    if jwt_ob:
        return str(jwt_ob)
    return OB_VERSION

def resolve_server_url(token_info, fallback_region="BD"):
    if token_info.get("server_url"):
        return token_info["server_url"].rstrip("/")
    lock = (token_info.get("lock_region") or fallback_region).upper()
    return REGION_TO_SERVER.get(lock, REGION_TO_SERVER["BD"])

def region_matches(token_lock, requested_server):
    a = REGION_FAMILY.get((token_lock or "").upper())
    b = REGION_FAMILY.get((requested_server or "").upper())
    if a is None or b is None:
        return (token_lock or "").upper() == (requested_server or "").upper()
    return a == b

# ============================================================
# REQUEST ID GENERATOR
# ============================================================
REQUEST_ID_CHARS = "123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ"

def generate_request_id():
    random_part = ''.join(random.choices(REQUEST_ID_CHARS, k=8))
    return f"ES-LIKE-{random_part}"

# ============================================================
# AUTO-DELETE DEAD ACCOUNTS
# ============================================================
def remove_dead_accounts(server, dead_uids, reason=""):
    if not dead_uids:
        return 0
    fname = ACCOUNT_FILES.get(server)
    if not fname or not os.path.exists(fname):
        return 0
    dead_set = set(str(u) for u in dead_uids)
    kept_lines = []
    removed_count = 0
    try:
        with open(fname, "r", encoding="utf-8") as f:
            for line in f:
                raw = line.rstrip("\n")
                stripped = raw.strip()
                if not stripped or stripped.startswith("#"):
                    kept_lines.append(raw)
                    continue
                if ":" in stripped:
                    uid = stripped.split(":", 1)[0].strip()
                    if uid in dead_set:
                        removed_count += 1
                        continue
                kept_lines.append(raw)
    except Exception as e:
        print(f"⚠️ FAILED TO READ {fname} FOR CLEANUP : {e}")
        return 0
    try:
        tmp = fname + ".tmp"
        with open(tmp, "w", encoding="utf-8") as f:
            for l in kept_lines:
                f.write(l + "\n")
        os.replace(tmp, fname)
    except Exception as e:
        print(f"⚠️ FAILED TO REWRITE {fname} : {e}")
        return 0
    with DEAD_LOCK:
        for uid in dead_set:
            token_cache.pop(uid, None)
            DEAD_ACCOUNT_LOG[server].add(uid)
    purge_tokens_for_server(server, dead_set)
    print(f"🗑️ [{server}] REMOVED {removed_count} DEAD ACCOUNTS FROM {fname} ({reason})")
    return removed_count

def purge_tokens_for_server(server, dead_uids):
    fname = TOKEN_FILES.get(server)
    if not fname or not os.path.exists(fname):
        return
    try:
        with open(fname, "r", encoding="utf-8") as f:
            data = json.load(f)
        tokens = data.get("tokens") or {}
        before = len(tokens)
        for uid in dead_uids:
            tokens.pop(str(uid), None)
        data["tokens"] = tokens
        data["total"] = len(tokens)
        data["updated_at"] = datetime.now(timezone.utc).isoformat()
        with open(fname, "w", encoding="utf-8") as f:
            json.dump(data, f, indent=2)
        removed = before - len(tokens)
        if removed:
            print(f"🧹 [{server}] PURGED {removed} DEAD TOKENS FROM {fname}")
    except Exception as e:
        print(f"⚠️ FAILED TO PURGE TOKENS : {e}")

# ============================================================
# TOKEN FILE PERSISTENCE
# ============================================================
def save_tokens_for_server(server, uids):
    fname = TOKEN_FILES.get(server)
    if not fname:
        return False
    try:
        os.makedirs(os.path.dirname(fname), exist_ok=True)
        tokens = {}
        for uid in uids:
            c = token_cache.get(uid)
            if not c:
                continue
            tokens[uid] = {
                "token": c.get("token"),
                "expires_at": c["expires_at"].isoformat() if isinstance(c.get("expires_at"), datetime) else str(c.get("expires_at")),
                "login_url": c.get("login_url"),
                "region": c.get("region"),
                "fetched_at": c.get("fetched_at"),
            }
        data = {
            "server": server,
            "updated_at": datetime.now(timezone.utc).isoformat(),
            "total": len(tokens),
            "tokens": tokens,
        }
        with open(fname, "w", encoding="utf-8") as f:
            json.dump(data, f, indent=2)
        print(f"💾 Saved {len(tokens)} tokens → {fname}")
        return True
    except Exception as e:
        print(f"⚠️ Failed to save {fname}: {e}")
        return False

def load_tokens_from_file(server):
    fname = TOKEN_FILES.get(server)
    if not fname or not os.path.exists(fname):
        return 0
    try:
        with open(fname, "r", encoding="utf-8") as f:
            data = json.load(f)
        now = datetime.now(timezone.utc)
        loaded = 0
        skipped = 0
        for uid, c in (data.get("tokens") or {}).items():
            try:
                exp = datetime.fromisoformat(c["expires_at"])
                if (exp - now).total_seconds() > TOKEN_MIN_VALIDITY:
                    token_cache[uid] = {
                        "token": c["token"],
                        "expires_at": exp,
                        "login_url": c.get("login_url"),
                        "region": c.get("region"),
                        "fetched_at": c.get("fetched_at", time.time()),
                    }
                    loaded += 1
                else:
                    skipped += 1
            except Exception:
                continue
        print(f"📂 Loaded {loaded} tokens from {fname} (skipped {skipped} expired)")
        return loaded
    except Exception as e:
        print(f"⚠️ Failed to load {fname}: {e}")
        return 0

def load_all_tokens_from_files():
    total = 0
    for srv in TOKEN_FILES.keys():
        total += load_tokens_from_file(srv)
    return total

def token_is_valid(uid):
    c = token_cache.get(uid)
    if not c:
        return False
    try:
        exp = c["expires_at"]
        if not isinstance(exp, datetime):
            return True
        remaining = (exp - datetime.now(timezone.utc)).total_seconds()
        return remaining > TOKEN_MIN_VALIDITY
    except Exception:
        return False

def token_time_left(uid):
    c = token_cache.get(uid)
    if not c:
        return -1
    try:
        exp = c["expires_at"]
        if not isinstance(exp, datetime):
            return TOKEN_MAX_AGE
        return (exp - datetime.now(timezone.utc)).total_seconds()
    except Exception:
        return -1

# ============================================================
# JWT GENERATION — guest API only (AUTO GENERATOR)
# ============================================================
async def generate_jwt_token(uid, password, region="BD"):
    try:
        encoded_password = urllib.parse.quote(str(password))
        last_err = None
        for url_tpl in JWT_API_URLS:
            url = url_tpl.format(uid=uid, password=encoded_password)
            try:
                timeout = aiohttp.ClientTimeout(total=JWT_TIMEOUT)
                async with aiohttp.ClientSession(timeout=timeout) as session:
                    async with session.get(url) as response:
                        if response.status != 200:
                            body = await response.text()
                            last_err = f"HTTP {response.status}: {body[:120]!r}"
                            continue
                        data = await response.json()
                        if not isinstance(data, dict):
                            last_err = f"non-dict response: {str(data)[:100]}"
                            continue
                        tok = data.get("jwtToken") or data.get("token") or data.get("accessToken")
                        if not tok:
                            last_err = f"no token field: keys={list(data.keys())[:10]}"
                            continue
                        lock_region = (
                            data.get("lock_region")
                            or data.get("region")
                            or _extract_jwt_claim(tok, "lock_region")
                            or _extract_jwt_claim(tok, "region")
                            or _extract_jwt_claim(tok, "lockRegion")
                            or region
                        )
                        lock_region = str(lock_region).upper()
                        version = (
                            data.get("version")
                            or _extract_jwt_claim(tok, "release_version")
                            or _extract_jwt_claim(tok, "releaseVersion")
                            or f"{APP_VERSION} ({OB_VERSION})"
                        )
                        real_uid = (
                            data.get("real_uid")
                            or data.get("account_id")
                            or data.get("freefireuid")
                        )
                        server_url = data.get("server_url") or REGION_TO_SERVER.get(
                            lock_region,
                            REGION_TO_SERVER.get(region.upper(), REGION_TO_SERVER["BD"])
                        )
                        return {
                            "token": tok,
                            "server_url": server_url,
                            "lock_region": lock_region,
                            "version": str(version),
                            "real_uid": str(real_uid) if real_uid else None,
                            "nickname": data.get("nickname"),
                            "access_token": data.get("accessToken"),
                        }
            except Exception as e:
                last_err = str(e)
        print(f"[-] JWT fail {uid}: {last_err}")
        return None
    except Exception as e:
        print(f"[-] generate_jwt_token exc: {e}")
        return None

async def get_valid_token_info(uid, password, region="BD"):
    now = time.time()
    if uid in token_cache:
        if token_is_valid(uid):
            return token_cache[uid]
    fresh = await generate_jwt_token(uid, password, region)
    if fresh:
        tok = fresh["token"]
        try:
            exp_ts = _extract_jwt_claim(tok, "exp") or (now + TOKEN_MAX_AGE)
            exp = datetime.fromtimestamp(exp_ts, tz=timezone.utc)
        except Exception:
            exp = datetime.now(timezone.utc) + timedelta(seconds=TOKEN_MAX_AGE)
        region_val = fresh.get("lock_region") or region
        login_url = fresh.get("server_url") or REGION_TO_SERVER.get(region_val, REGION_TO_SERVER["BD"])
        token_cache[uid] = {
            "token": tok,
            "expires_at": exp,
            "login_url": login_url,
            "region": region_val,
            "fetched_at": now,
        }
        return token_cache[uid]
    if uid in token_cache:
        return token_cache[uid]
    return None

# ============================================================
# FAST RACE — soft region match for guest tokens
# ============================================================
async def acquire_working_token(accounts, server_name, max_parallel=20, race_timeout=RACE_TIMEOUT):
    now = time.time()
    candidates = [
        a for a in accounts
        if a['uid'] not in failed_accounts
        or (now - failed_accounts[a['uid']] >= FAILED_TTL)
    ]
    if not candidates:
        return None
    found = {"acc": None, "info": None}
    event = asyncio.Event()
    sem = asyncio.Semaphore(max_parallel)

    async def worker(acc):
        async with sem:
            if event.is_set():
                return
            if acc.get('token'):
                found['acc'] = acc
                found['info'] = {
                    "token": acc['token'],
                    "lock_region": server_name,
                    "version": f"{APP_VERSION} ({OB_VERSION})",
                    "server_url": None,
                    "real_uid": None,
                }
                event.set()
                return
            info = await get_valid_token_info(acc['uid'], acc['password'], server_name)
            if info and info.get('token'):
                if not region_matches(info.get('lock_region') or info.get('region'), server_name):
                    guest_region = (info.get('lock_region') or info.get('region') or "").upper()
                    if guest_region not in REGION_FAMILY:
                        return
                    if found['acc'] is None:
                        found['acc'] = acc
                        found['info'] = info
                        event.set()
                    return
                if found['acc'] is None:
                    found['acc'] = acc
                    found['info'] = info
                    event.set()
            else:
                failed_accounts[acc['uid']] = time.time()

    tasks = [asyncio.create_task(worker(acc)) for acc in candidates[:100]]
    try:
        await asyncio.wait_for(event.wait(), timeout=race_timeout)
    except asyncio.TimeoutError:
        pass
    finally:
        for t in tasks:
            if not t.done():
                t.cancel()
    if found['acc']:
        return found['acc'], found['info']
    return None

# ============================================================
# ENCRYPTION
# ============================================================
def encrypt_message(plaintext):
    key = b'4>!?DMF*4U+:T$.4'
    iv = b'tru1*eN!tIC.b}j~'
    cipher = AES.new(key, AES.MODE_CBC, iv)
    padded = pad(plaintext, AES.block_size)
    return binascii.hexlify(cipher.encrypt(padded)).decode('utf-8')

def enc(uid):
    """
    FIX: uid_generator মেসেজের প্রকৃত ফিল্ডের নাম স্বয়ংক্রিয়ভাবে ব্যবহার করে।
    krishna_ / saturn_ / uid — যেকোনোটি থাকলে কাজ করবে।
    """
    message = uid_generator_pb2.uid_generator()
    uid_field = _UID_FIELD
    flag_field = _FLAG_FIELD

    if uid_field is None:
        raise AttributeError(
            "uid_generator_pb2.uid_generator has no usable UID field. "
            "Check uid_generator_pb2.py DESCRIPTOR."
        )

    setattr(message, uid_field, int(uid))

    if flag_field:
        try:
            setattr(message, flag_field, 1)
        except Exception:
            pass

    return encrypt_message(message.SerializeToString())

def create_protobuf_message(user_id, region):
    message = like_pb2.like()
    message.uid = int(user_id)
    message.region = region
    return message.SerializeToString()

# ============================================================
# ACCOUNTS LOADING — TXT only (LIKE-ACCOUNTS folder)
# ============================================================
def is_placeholder(u, p):
    bad = {"uid", "password", "user", "pass", "your_uid", "your_password"}
    return u.lower() in bad or p.lower() in bad

def load_accounts(server_name):
    try:
        txt_path = ACCOUNT_FILES.get(server_name)
        if not txt_path or not os.path.exists(txt_path):
            return []
        accounts = []
        seen = set()
        with open(txt_path, "r", encoding="utf-8", errors="ignore") as f:
            for line in f:
                line = line.strip()
                if not line or line.startswith('#'):
                    continue
                if ':' in line:
                    uid, password = line.split(':', 1)
                    uid, password = uid.strip(), password.strip()
                    if not uid or not password or is_placeholder(uid, password):
                        continue
                    if uid in seen:
                        continue
                    seen.add(uid)
                    accounts.append({"uid": uid, "password": password, "token": None})
        if accounts:
            print(f"[+] Loaded {len(accounts)} accounts from {txt_path}")
        return accounts
    except Exception as e:
        print(f"[-] Error loading accounts: {e}")
        return []

def load_accounts_by_file():
    result = {}
    for srv in VALID_SERVERS:
        a = load_accounts(srv)
        if a:
            result[srv] = a
    return result

# ============================================================
# PLAYER INFO
# ============================================================
def decode_protobuf(binary):
    try:
        items = like_count_pb2.Info()
        items.ParseFromString(binary)
        return items
    except Exception as e:
        print(f"[!] decode_protobuf failed: {e}")
        return None

def get_player_info(encrypted_uid, server_url, token, release_version):
    url = f"{server_url.rstrip('/')}/GetPlayerPersonalShow"
    edata = bytes.fromhex(encrypted_uid)
    headers = {
        'User-Agent': "Dalvik/2.1.0 (Linux; U; Android 9; ASUS_Z01QD Build/PI)",
        'Authorization': f"Bearer {token}",
        'Content-Type': "application/x-www-form-urlencoded",
        'X-GA': "v1 1",
        'ReleaseVersion': release_version,
    }
    try:
        response = requests.post(url, data=edata, headers=headers, verify=False, timeout=10)
        if response.status_code != 200:
            return None
        return decode_protobuf(response.content)
    except Exception:
        return None

# ============================================================
# LIKE SENDING
# ============================================================
async def send_like(encrypted_uid, token, url, release_version, account_uid="?"):
    try:
        edata = bytes.fromhex(encrypted_uid)
        headers = {
            'User-Agent': "Dalvik/2.1.0 (Linux; U; Android 9; ASUS_Z01QD Build/PI)",
            'Authorization': f"Bearer {token}",
            'Content-Type': "application/x-www-form-urlencoded",
            'X-GA': "v1 1",
            'X-Unova': "1",
            'ReleaseVersion': release_version,
        }
        async with aiohttp.ClientSession() as session:
            async with session.post(url, data=edata, headers=headers, timeout=5, ssl=False) as response:
                return response.status
    except Exception:
        return 500

async def process_account(target_uid, encrypted_uid, account, like_url, semaphore, server_name, release_version):
    async with semaphore:
        now = time.time()
        if account['uid'] in failed_accounts and (now - failed_accounts[account['uid']] < FAILED_TTL):
            return 499, account['uid']
        token_info = None
        if account.get('token'):
            token_info = {
                "token": account['token'],
                "lock_region": server_name,
                "version": f"{APP_VERSION} ({OB_VERSION})",
                "server_url": None,
                "real_uid": None,
            }
        else:
            token_info = await get_valid_token_info(account['uid'], account['password'], server_name)
        if not token_info:
            failed_accounts[account['uid']] = time.time()
            return 500, account['uid']
        if not region_matches(token_info.get('lock_region') or token_info.get('region'), server_name):
            return 498, account['uid']
        status = await send_like(
            encrypted_uid, token_info["token"], like_url, release_version,
            account_uid=account['uid']
        )
        if status == 200:
            liked_cache[target_uid].add(account['uid'])
        return status, account['uid']

async def send_all_likes(target_uid, server_name, like_url, release_version, total_timeout=LIKE_TOTAL_TIMEOUT):
    protobuf_message = create_protobuf_message(target_uid, server_name)
    encrypted_uid = encrypt_message(protobuf_message)
    accounts = load_accounts(server_name)
    if not accounts:
        return {'success': 0, 'failed': 0, 'skipped': 0, 'total': 0, 'already_liked': 0}
    already_liked = liked_cache.get(target_uid, set())
    now = time.time()
    fresh = [
        acc for acc in accounts
        if acc['uid'] not in already_liked
        and (acc['uid'] not in failed_accounts or now - failed_accounts[acc['uid']] >= FAILED_TTL)
    ]
    if not fresh:
        return {
            'success': 0, 'failed': 0, 'skipped': 0,
            'total': len(accounts), 'already_liked': len(already_liked),
            'fresh_used': 0
        }
    cached_first = [a for a in fresh if a['uid'] in token_cache]
    rest = [a for a in fresh if a['uid'] not in token_cache]
    random.shuffle(rest)
    fresh = cached_first + rest
    semaphore = asyncio.Semaphore(LIKE_CONCURRENCY)
    tasks = [
        asyncio.create_task(process_account(target_uid, encrypted_uid, acc, like_url, semaphore, server_name, release_version))
        for acc in fresh[:2000]
    ]
    results = []
    deadline = time.time() + total_timeout
    try:
        while tasks:
            remaining = deadline - time.time()
            if remaining <= 0:
                break
            done, pending = await asyncio.wait(tasks, timeout=remaining, return_when=asyncio.FIRST_COMPLETED)
            tasks = list(pending)
            for t in done:
                if not t.cancelled():
                    try:
                        r = t.result()
                        if isinstance(r, tuple):
                            results.append(r)
                    except Exception:
                        pass
    finally:
        for t in tasks:
            if not t.done():
                t.cancel()
    successful = 0
    failed = 0
    skipped = 0
    for status, _ in results:
        if status == 200:
            successful += 1
        elif status == 499:
            skipped += 1
        else:
            failed += 1
    return {
        'success': successful,
        'failed': failed,
        'skipped': skipped,
        'total': len(accounts),
        'already_liked': len(already_liked),
        'fresh_used': len(results)
    }

# ============================================================
# PREWARM / HEALTH
# ============================================================
async def prewarm_tokens(accs, server=None, force=False, auto_delete=True):
    need_fetch = []
    already_valid = []
    for a in accs:
        if not force and token_is_valid(a['uid']):
            already_valid.append(a)
        else:
            need_fetch.append(a)
    tag = server or "BD"
    valid_fetched = []
    dead_uids = []
    if need_fetch:
        sem = asyncio.Semaphore(JWT_CONCURRENCY)
        connector = aiohttp.TCPConnector(limit=JWT_CONCURRENCY * 2, force_close=False)
        timeout = aiohttp.ClientTimeout(total=JWT_TIMEOUT)
        async with aiohttp.ClientSession(connector=connector, timeout=timeout) as session:
            async def one(a):
                async with sem:
                    t = await get_valid_token_info(a['uid'], a['password'], tag)
                    if not t or not t.get("token"):
                        return ("dead", a['uid'])
                    return ("ok", a)
            results = await asyncio.gather(*[one(a) for a in need_fetch], return_exceptions=True)
        for r in results:
            if isinstance(r, tuple):
                kind, payload = r
                if kind == "ok":
                    valid_fetched.append(payload)
                elif kind == "dead":
                    dead_uids.append(payload)
    if auto_delete and dead_uids and server:
        remove_dead_accounts(server, dead_uids, reason=f"PREWARM FAIL ({len(dead_uids)})")
    combined = already_valid + valid_fetched
    if server is not None:
        filtered = []
        for a in combined:
            c = token_cache.get(a['uid']) or {}
            if region_matches(c.get("lock_region") or c.get("region"), server):
                filtered.append(a)
        combined = filtered
    return combined

async def health_check_server(server):
    accs = load_accounts(server)
    total = len(accs)
    if total == 0:
        return {"server": server, "total": 0, "active": 0, "dead": 0, "removed": 0}
    active = 0
    dead_uids = []
    sem = asyncio.Semaphore(JWT_CONCURRENCY)
    connector = aiohttp.TCPConnector(limit=JWT_CONCURRENCY * 2, force_close=False)
    timeout = aiohttp.ClientTimeout(total=JWT_TIMEOUT)
    async with aiohttp.ClientSession(connector=connector, timeout=timeout) as session:
        async def one(a):
            async with sem:
                t = await get_valid_token_info(a['uid'], a['password'], server)
                return (a['uid'], bool(t and t.get("token")))
        results = await asyncio.gather(*[one(a) for a in accs], return_exceptions=True)
    for r in results:
        if isinstance(r, tuple):
            uid, ok = r
            if ok:
                active += 1
            else:
                dead_uids.append(uid)
    removed = remove_dead_accounts(server, dead_uids, reason="health_check") if dead_uids else 0
    return {
        "server": server,
        "total": total,
        "active": active,
        "dead": len(dead_uids),
        "removed": removed,
    }

# ============================================================
# SCHEDULER — refresh expired tokens
# ============================================================
def refresh_expired_tokens():
    grouped = load_accounts_by_file()
    if not grouped:
        return 0
    total_refreshed = 0
    for srv, accs in grouped.items():
        expired = [a for a in accs if not token_is_valid(a['uid'])]
        if not expired:
            continue
        valid = asyncio.run(prewarm_tokens(expired, server=srv, force=False, auto_delete=True))
        accs_now = load_accounts(srv)
        uids = [a['uid'] for a in accs_now if a['uid'] in token_cache]
        save_tokens_for_server(srv, uids)
        total_refreshed += len(valid)
    return total_refreshed

def scheduler_loop():
    loaded = load_all_tokens_from_files()
    if loaded == 0:
        try:
            refresh_expired_tokens()
        except Exception:
            pass
    while True:
        time.sleep(CHECK_INTERVAL_MIN * 60)
        try:
            refresh_expired_tokens()
        except Exception:
            pass

# ============================================================
# RESPONSE HELPERS
# ============================================================
def pretty(obj, status=200):
    text = json.dumps(
        obj,
        indent=4,
        ensure_ascii=False,
        sort_keys=False,
        separators=(",", ": ")
    )
    text = text.replace("\\/", "/")
    return Response(text, status=status, mimetype="application/json")

def resp_success(uid, nickname, region, given, after, before, request_id):
    return pretty({
        "status": True,
        "message": "LIKE SEND SUCCESSFUL",
        "requestId": request_id,
        "UID": uid,
        "PlayerNickname": nickname,
        "region": region,
        "LikesGiven": given,
        "LikesBefore": before,
        "LikesAfter": after,
        "tgUsername": tgUsername,
    }, 200)

def resp_failed(uid, nickname, region, request_id):
    return pretty({
        "status": False,
        "message": "LIKE SEND FAILED",
        "requestId": request_id,
        "UID": uid,
        "PlayerNickname": nickname,
        "region": region,
        "tgUsername": tgUsername,
    }, 200)

def resp_error(message, status=200):
    return pretty({
        "status": False,
        "message": message,
        "tgUsername": tgUsername,
    }, status)

def check_api_key():
    key = request.args.get("key") or request.headers.get("X-API-Key") or request.headers.get("key")
    if not key:
        return False, "MISSING API KEY"
    if key != LIKE_API_KEY:
        return False, "INVALID API KEY"
    return True, None

# ============================================================
# ROUTES — LIKE (region only)
# ============================================================
@app.route('/like', methods=['GET'])
def handle_requests():
    ok, key_err = check_api_key()
    if not ok:
        return resp_error(key_err, 401)

    uid = request.args.get("uid")
    region = request.args.get("region", "").strip().upper()

    if not uid:
        return resp_error("UID REQUIRED", 400)
    if not region:
        return resp_error("REGION REQUIRED", 400)
    if region not in VALID_SERVERS:
        return resp_error(f"INVALID REGION. USE: {VALID_SERVERS}", 400)

    accounts = load_accounts(region)
    if not accounts:
        return resp_error(f"NO VALID {region} ACCOUNTS", 200)

    encrypted_uid = enc(uid)
    result = asyncio.run(acquire_working_token(accounts, region))
    if not result:
        return resp_error("NO WORKING ACCOUNT FOUND FOR THIS REGION", 200)

    acc, token_info = result
    server_url = resolve_server_url(token_info, region)
    release_version = _extract_release_version(token_info)

    before = get_player_info(encrypted_uid, server_url, token_info["token"], release_version)
    if before is None:
        return resp_error("INVALID UID OR SERVER MISMATCH", 200)

    try:
        before_data = json.loads(MessageToJson(before))
        before_like = int(before_data['AccountInfo'].get('Likes', 0))
    except Exception:
        return resp_error("DATA PARSING FAILED", 200)

    like_url = f"{server_url.rstrip('/')}/LikeProfile"
    asyncio.run(send_all_likes(uid, region, like_url, release_version))

    after = get_player_info(encrypted_uid, server_url, token_info["token"], release_version)
    if after is None:
        return resp_error("LIKE SEND FAILED", 200)

    try:
        after_data = json.loads(MessageToJson(after))
        after_like = int(after_data['AccountInfo'].get('Likes', 0))
        player_id = int(after_data['AccountInfo']['UID'])
        player_name = str(after_data['AccountInfo']['PlayerNickname'])
        like_given = after_like - before_like
        if like_given > 0:
            request_id = generate_request_id()
            return resp_success(
                uid=player_id,
                nickname=player_name,
                region=region,
                given=like_given,
                after=after_like,
                before=before_like,
                request_id=request_id,
            )
        else:
            request_id = generate_request_id()
            return resp_failed(player_id, player_name, region, request_id)
    except Exception as e:
        return resp_error(str(e), 200)

# ============================================================
# HEALTH / CLEAN / DEAD-LOG
# ============================================================
@app.route('/health')
def es_health():
    ok, key_err = check_api_key()
    if not ok:
        return resp_error(key_err, 401)
    region = request.args.get("region", "BD").upper()
    if region not in VALID_SERVERS:
        return resp_error(f"INVALID REGION. SUPPORTED: {VALID_SERVERS}", 400)
    t0 = time.time()
    result = asyncio.run(health_check_server(region))
    duration = round(time.time() - t0, 2)
    accs = load_accounts(region)
    uids = [a['uid'] for a in accs if a['uid'] in token_cache]
    save_tokens_for_server(region, uids)
    return pretty({
        "status": True,
        "message": "HEALTH CHECK (AUTO-CLEAN ENABLED)",
        "tgUsername": tgUsername,
        "region": region,
        "TotalAccount": result["total"],
        "TotalActiveAccount": result["active"],
        "TotalDeadAccount": result["dead"],
        "AutoRemoved": result.get("removed", 0),
        "DurationSec": duration,
    }, 200)

@app.route('/clean')
def es_clean():
    ok, key_err = check_api_key()
    if not ok:
        return resp_error(key_err, 401)
    region = request.args.get("region", "BD").upper()
    if region not in VALID_SERVERS:
        return resp_error(f"INVALID REGION. SUPPORTED: {VALID_SERVERS}", 400)
    t0 = time.time()
    result = asyncio.run(health_check_server(region))
    duration = round(time.time() - t0, 2)
    accs = load_accounts(region)
    uids = [a['uid'] for a in accs if a['uid'] in token_cache]
    save_tokens_for_server(region, uids)
    return pretty({
        "status": True,
        "message": "AUTO-CLEAN COMPLETE",
        "tgUsername": tgUsername,
        "region": region,
        "ScannedAccount": result["total"],
        "ActiveAccount": result["active"],
        "DeadAccount": result["dead"],
        "RemovedFromFile": result.get("removed", 0),
        "DurationSec": duration,
    }, 200)

@app.route('/dead-log')
def es_dead_log():
    ok, key_err = check_api_key()
    if not ok:
        return resp_error(key_err, 401)
    with DEAD_LOCK:
        snapshot = {srv: sorted(list(uids)) for srv, uids in DEAD_ACCOUNT_LOG.items()}
    total = sum(len(v) for v in snapshot.values())
    return pretty({
        "status": True,
        "message": "DEAD ACCOUNT LOG",
        "tgUsername": tgUsername,
        "totalDeleted": total,
        "byServer": snapshot,
    }, 200)

# ============================================================
# ROOT
# ============================================================
@app.route('/', methods=['GET'])
def root():
    all_accounts = load_accounts_by_file()
    total_accounts = sum(len(accs) for accs in all_accounts.values())
    total_active_tokens = sum(1 for uid in token_cache if token_is_valid(uid))
    per_server = {}
    for srv in VALID_SERVERS:
        accs = all_accounts.get(srv, [])
        active_tok = sum(1 for a in accs if token_is_valid(a['uid']))
        per_server[srv] = {
            "accounts": len(accs),
            "activeTokens": active_tok,
        }
    return pretty({
        "status": True,
        "message": "ECHO STRICX 20 LIKE API",
        "tgUsername": tgUsername,
        "regions": VALID_SERVERS,
        "totalAccounts": total_accounts,
        "totalActiveTokens": total_active_tokens,
        "perRegion": per_server,
    }, 200)

# ============================================================
# MAIN
# ============================================================
if __name__ == '__main__':
    print("Server starting")
    print(f"tgUsername: {tgUsername}")
    print(f"Supported regions: {VALID_SERVERS}")
    print(f"Accounts dir: {ACCOUNTS_DIR}")
    print(f"Tokens dir: {TOKENS_DIR}")
    print(f"JWT API: {JWT_API_URLS}")
    print(f"Speed: JWT={JWT_CONCURRENCY}x, LIKE={LIKE_CONCURRENCY}x")
    print(f"Token check: every {CHECK_INTERVAL_MIN} min")
    print(f"🔪 Auto-delete dead accounts: ENABLED")
    print(f"🆔 Request ID: ONLY on SUCCESS/FAILED like responses")
    print(f"🌍 Regions: {VALID_SERVERS}")
    threading.Thread(target=scheduler_loop, daemon=True).start()
    app.run(host='0.0.0.0', port=5001, debug=True, use_reloader=False)