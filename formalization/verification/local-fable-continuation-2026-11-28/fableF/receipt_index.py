#!/usr/bin/env python3
"""Fable F scratch tool (read-only on the repo): index build-reports/*.json.
For every module row with returncode 0 record (source_sha256 -> earliest and latest receipt id).
Then compare with the current sha256 of each Paper16 module source on disk.
Output: receipt_index.json in this directory: module -> {current_sha, ok_receipts_for_current_sha (first,last,count), other_ok_shas, fail_receipts_for_current_sha}."""
import json, glob, os, hashlib, sys
ROOT = os.getcwd()
ok = {}    # module -> sha -> [receipt ids]
bad = {}
for p in sorted(glob.glob('build-reports/*.json')):
    rid = os.path.basename(p)[:-5]
    if rid == 'latest': continue
    try: d = json.load(open(p))
    except Exception as e: continue
    for r in d.get('modules', []):
        m = r.get('module'); sha = r.get('source_sha256'); rc = r.get('returncode')
        if not m or 'Paper16' not in m: continue
        tgt = ok if rc == 0 else bad
        tgt.setdefault(m, {}).setdefault(sha, []).append(rid)
out = {}
base = 'LogicLineages/NativeModule/PersistentMarking'
for fn in sorted(os.listdir(base)):
    if not fn.startswith('Paper16') or not fn.endswith('.lean'): continue
    m = 'LogicLineages.NativeModule.PersistentMarking.' + fn[:-5]
    cur = hashlib.sha256(open(os.path.join(base, fn), 'rb').read()).hexdigest()
    okc = ok.get(m, {}).get(cur, [])
    out[fn[:-5]] = {
        'sha': cur,
        'ok': [okc[0], okc[-1], len(okc)] if okc else None,
        'other_ok_shas': len([s for s in ok.get(m, {}) if s != cur]),
        'fail_cur': (bad.get(m, {}).get(cur, []) or [None])[-1],
    }
json.dump(out, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'receipt_index.json'), 'w'), indent=0)
n = len(out); c = sum(1 for v in out.values() if v['ok'])
print('modules', n, 'current-sha compiled rc0', c, 'not', n - c)
