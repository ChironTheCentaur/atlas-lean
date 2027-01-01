"""Content keys of a piece's cells (T2f G4b): a cell's module depends only on (slice, triple type, cap data b w,
tight caps J, cell), so pieces that share a key share one built module `Slices/<S>/Shared/C<key>.lean`.
usage: share.py TABLE.json OUTDIR  -> OUTDIR/share.tsv (cid, key) and OUTDIR/lit/<key>.json (gen_cellfex --shared).
The key is the first 16 hex digits of sha256 of the canonical JSON of those five fields, so it is reproducible from
the deposit alone."""
import sys, os, json, hashlib
t = json.load(open(sys.argv[1])); out = sys.argv[2]
os.makedirs(os.path.join(out, 'lit'), exist_ok=True)
n = len(t['rows'])
with open(os.path.join(out, 'share.tsv'), 'w') as f:
    for qi, e in enumerate(t['entries']):
        J = [x for x in range(3) if n + x in (e['i'], e['j'], e['k'])]
        for ci, c in enumerate(e['cells']):
            lit = dict(slice=t['slice'], type=t['type'], caps=t['caps'], J=J, cell=c)
            k = hashlib.sha256(json.dumps(lit, sort_keys=True, separators=(',', ':')).encode()).hexdigest()[:16]
            p = os.path.join(out, 'lit', k + '.json')
            if not os.path.exists(p):
                json.dump(lit, open(p, 'w'), sort_keys=True)
            f.write('e%d_c%d\t%s\n' % (qi, ci, k))
