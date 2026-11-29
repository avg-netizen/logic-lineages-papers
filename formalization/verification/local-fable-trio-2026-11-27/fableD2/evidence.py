#!/usr/bin/env python3
"""Lane helper: write <KEY>-EVIDENCE.json from a passing receipt (read-only on everything else).
usage: evidence.py KEY RECEIPT_ID GATE_LOG "note" MODULE [MODULE...]"""
import hashlib, json, os, re, sys
key, rid, gatelog, note, mods = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4], sys.argv[5:]
root = os.path.abspath(os.path.join(os.path.dirname(__file__), '..', '..', '..'))
rec = json.load(open(os.path.join(root, 'build-reports', rid + '.json')))
rows = {m['module']: m for m in rec['modules']}
bad = [m['module'] for m in rec['modules'] if m.get('returncode', 1) != 0]
log = open(os.path.join(os.path.dirname(__file__), gatelog)).read()
out = {'key': key, 'receipt': rid, 'receipt_rows': len(rec['modules']), 'rows_nonzero_returncode': bad,
       'compiled_on': 'ThinkPad via verification/remote-thinkpad/tp.sh', 'gate_log': gatelog,
       'sorryAx_in_gate_log': 'sorryAx' in log, 'note': note, 'modules': []}
for m in mods:
    path = os.path.join(root, m.replace('.', '/') + '.lean')
    sha = hashlib.sha256(open(path, 'rb').read()).hexdigest()
    row = rows[m]
    ax = re.findall(r"'[^']*" + re.escape(m.split('.')[-1]) + r"\.[^']*' depends on axioms: \[[^\]]*\]", log)
    out['modules'].append({'module': m, 'source_sha256': sha,
                           'receipt_source_sha256': row.get('source_sha256'),
                           'hash_matches_receipt': sha == row.get('source_sha256'),
                           'returncode': row.get('returncode'), 'status': row.get('status', 'compiled'),
                           'print_axioms': [' '.join(a.split()) for a in ax]})
dest = os.path.join(os.path.dirname(__file__), key + '-EVIDENCE.json')
if os.path.exists(dest):
    sys.exit('refusing to overwrite ' + dest)
json.dump(out, open(dest, 'w'), indent=1)
print(dest, 'written;', 'all hashes match' if all(x['hash_matches_receipt'] for x in out['modules']) else 'HASH MISMATCH',
      '; nonzero rows:', len(bad))
