#!/usr/bin/env python3
"""Fable F scratch: look up modules in receipt_index.json. usage: rc.py REGEX [REGEX...]"""
import json, os, re, sys
idx = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'receipt_index.json')))
for pat in sys.argv[1:]:
    rx = re.compile(pat)
    for m, v in idx.items():
        s = m.replace('Paper16AccessibilityMilestone', '')
        if rx.search(s):
            if v['ok']: print('OK  ', s, v['ok'][1], 'n=%d' % v['ok'][2])
            else: print('NO  ', s, 'fail=%s' % v['fail_cur'], 'other_ok_shas=%d' % v['other_ok_shas'])
