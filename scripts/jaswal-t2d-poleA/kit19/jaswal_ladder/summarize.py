#!/usr/bin/env python3
"""summarize.py STATE.jsonl... : per-chart table (gen and build wall, peak RSS, B, tree boxes) from driver state."""
import json, sys
print('file\tchart\tB\tgen_s\tbuild_s\tpeakMB\tok\tboxes\tshape')
for p in sys.argv[1:]:
    g, b = {}, {}
    for l in open(p):
        try: r = json.loads(l)
        except Exception: continue
        if r.get('step') == 'gen' and r.get('status') == 'OK': g[(r['cid'], r.get('B'))] = r
        if r.get('step') == 'build': b[(r['cid'], r.get('B'))] = r
    for k, r in sorted(b.items(), key=lambda kv: kv[1]['ts']):
        q = g.get(k, {})
        print('%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s' % (p.split('/')[-2], k[0], k[1], q.get('wall'), r['wall'], r['peakMB'],
              r['ok'], (q.get('tree') or {}).get('boxes'), q.get('shape')))
