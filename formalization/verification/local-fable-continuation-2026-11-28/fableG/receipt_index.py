#!/usr/bin/env python3
"""Fable G: index build-reports receipts -> module rows (read-only on build-reports).
Usage: receipt_index.py build   (writes receipt_index.json beside this script)
       receipt_index.py q SUBSTR [SUBSTR...]   (status of modules whose name contains SUBSTR)
A module is CONFIRMED when some receipt has its row at returncode 0 with source_sha256 equal to
the sha256 of the current source file."""
import json, sys, os, glob, hashlib
here = os.path.dirname(os.path.abspath(__file__))
root = os.path.abspath(os.path.join(here, '..', '..', '..'))
idx_path = os.path.join(here, 'receipt_index.json')
def build():
    idx = {}
    for f in sorted(glob.glob(os.path.join(root, 'build-reports', '*.json'))):
        rid = os.path.basename(f)[:-5]
        if rid == 'latest': continue
        try: r = json.load(open(f))
        except Exception as e: continue
        for row in r.get('modules', []):
            m = row.get('module', '')
            if 'Paper16' not in m: continue
            idx.setdefault(m, []).append([rid, row.get('returncode'), row.get('source_sha256')])
    json.dump(idx, open(idx_path, 'w'))
    print(len(idx), 'modules indexed')
def sha(m):
    p = os.path.join(root, m.replace('.', '/') + '.lean')
    if not os.path.exists(p): return None
    return hashlib.sha256(open(p, 'rb').read()).hexdigest()
def status(idx, m):
    cur = sha(m)
    rows = idx.get(m, [])
    ok = [r for r in rows if r[1] == 0 and r[2] == cur]
    okold = [r for r in rows if r[1] == 0 and r[2] != cur]
    bad = [r for r in rows if r[1] != 0 and r[2] == cur]
    if cur is None: return 'NOFILE', None
    if ok: return 'CONFIRMED', ok[0][0]
    if okold: return 'STALE(pass on other sha)', okold[-1][0]
    if bad: return 'FAILED(current sha)', bad[-1][0]
    return 'NORECEIPT', None
if __name__ == '__main__':
    if sys.argv[1] == 'build': build()
    else:
        idx = json.load(open(idx_path))
        pm = os.path.join(root, 'LogicLineages/NativeModule/PersistentMarking')
        names = sorted(f[:-5] for f in os.listdir(pm) if f.endswith('.lean'))
        for s in sys.argv[2:]:
            for n in names:
                if s in n:
                    m = 'LogicLineages.NativeModule.PersistentMarking.' + n
                    st, rid = status(idx, m)
                    print(f'{st:28s} {rid or "-":32s} {n.replace("Paper16AccessibilityMilestone","…")}')
