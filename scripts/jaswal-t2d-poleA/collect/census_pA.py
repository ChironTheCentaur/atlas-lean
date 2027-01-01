"""census_pA.py TABLES DONE : census of the pole-slice cells BY SET. TABLES holds A_<slice>_C000.lean / _C001.lean (the cell
tables the VM's prep generated); DONE holds done_A_<slice>_<T>.txt (finished cell ids, one a line). For each of the 30
(slice, row) pairs: {cell ids of the table} must equal {done ids}. Ids are formed as wire_cut.py forms them. Prints one line
per pair and a total; exit 0 iff all 30 are equal, 3 if cells are open, 1 if a done id is not in its table."""
import sys, os, re, glob
TD, DD = sys.argv[1], sys.argv[2]
def table_ids(path, T):
    s = open(path).read()
    cells = {n: re.findall(r'\w+', c) for n, c in re.findall(r'^def cells_(\w+) : List Cell :=\s*\[([^\]]*)\]', s, re.M)}
    body = s[s.index('\ndef tab '):]; body = body[:body.index('\n\n')]
    rows = re.findall(r'\(!\[[^\]]*\], ([^\n]*?), cells_(\w+)\)', body)
    assert len(rows) == body.count('cells_') == len(cells) and {n for _, n in rows} == set(cells), path
    return {'T%s_%s_c%s' % (T, n[1:], c.rsplit('_', 1)[1]) for _, n in rows for c in cells[n]}
pairs = sorted(re.match(r'A_(.+)_C(\d{3})\.lean$', os.path.basename(f)).groups() for f in glob.glob(TD + '/A_*_C0*.lean'))
tot_t = tot_d = 0; rc = 0
for s, T in pairs:
    t = table_ids('%s/A_%s_C%s.lean' % (TD, s, T), T)
    fn = '%s/done_A_%s_%s.txt' % (DD, s, T)
    d = set(open(fn).read().split()) if os.path.exists(fn) else set()
    extra, open_ = sorted(d - t), sorted(t - d)
    tot_t += len(t); tot_d += len(d & t)
    print('A_%s %s table %d done %d open %d extra %d%s' % (s, T, len(t), len(d & t), len(open_), len(extra),
          (' e.g. ' + ' '.join(open_[:3])) if open_ else ''))
    if extra: rc = 1; print('  NOT IN TABLE:', ' '.join(extra[:5]))
    elif open_ and rc == 0: rc = 3
print('pairs %d cells %d done %d open %d' % (len(pairs), tot_t, tot_d, tot_t - tot_d))
if len(pairs) != 30 and rc == 0: rc = 3; print('expected 30 (slice, row) pairs')
print('CENSUS', {0: 'PASS', 1: 'FAIL (unknown ids)', 3: 'OPEN'}[rc]); sys.exit(rc)
