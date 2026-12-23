"""report.py RUN [CENSUS_DIR]: what the c2624 PC run has covered, from its own records.

Per file: charts recorded, charts OK / GENFAIL / FAIL, boxes, pieces passed / failed, kernel seconds,
largest peak RSS, finished (END) or not. Coverage is checked as SETS, not sizes: for every finished file the
set of (index, boxes) pairs recorded by the run must equal the set in the census stats (BB7-T2f/census or the
T1a per-chart table is not used here: only the 23 T2f census files and any file the census finished carry a
per-index list; other files are reported as "no per-index census"). Every piece line must belong to a recorded
chart, and every OK chart must have exactly its number of passed pieces (keys carried in the data)."""
import sys, os, glob, collections
RUN = sys.argv[1]
CEN = sys.argv[2] if len(sys.argv) > 2 else os.path.join(os.path.dirname(os.path.abspath(__file__)), "census")
FIELD_BOXES = 3132977
tot = collections.Counter(); bad = []
print('| file | done | charts | OK | GENFAIL | FAIL | boxes | pieces ok/bad | kernel h | max RSS MB | census set |')
print('|---|---|---|---|---|---|---|---|---|---|---|')
for chp in sorted(glob.glob(os.path.join(RUN, 'res', '*.charts.tsv'))):
    ft = os.path.basename(chp)[:-len('.charts.tsv')]
    rows = [l.rstrip('\n').split('\t') for l in open(chp) if l.endswith('\n')]
    end = bool(rows) and rows[-1][0] == 'END'
    ch = {int(r[0]): r for r in rows if r[0] != 'END'}
    pcs = [l.rstrip('\n').split('\t') for l in open(os.path.join(RUN, 'res', ft + '.pieces.tsv'))
           if l.endswith('\n')] if os.path.exists(os.path.join(RUN, 'res', ft + '.pieces.tsv')) else []
    last = {}                                   # the last line per module name counts (a re-run replaces it)
    for r in pcs: last[r[0]] = r
    ok_by_chart = collections.Counter(); bad_by_chart = collections.Counter()
    ks = rss = 0
    for name, r in last.items():
        c = int(name.split('C')[-1].split('_')[0])
        if c not in ch: bad.append('%s: piece %s has no chart line' % (ft, name)); continue
        (ok_by_chart if r[3] == '0' else bad_by_chart)[c] += 1
        ks += float(r[4]); rss = max(rss, int(r[5]))
    st = collections.Counter(r[4][:4] for r in ch.values())
    for c, r in ch.items():
        if r[4] == 'OK' and ok_by_chart[c] != int(r[3]):
            bad.append('%s chart %d: %d pieces recorded OK, %s expected' % (ft, c, ok_by_chart[c], r[3]))
    boxes = sum(int(r[1]) for r in ch.values())
    cen = os.path.join(CEN, 'stats_%s.tsv' % ft); cs = 'no per-index census'
    if os.path.exists(cen):
        L = [l.rstrip('\n').split('\t') for l in open(cen)]
        complete = any(len(x) > 1 and x[1] == 'END' for x in L)
        want = {(int(x[1]), int(x[4])) for x in L if len(x) >= 7}
        have = {(c, int(r[1])) for c, r in ch.items()}
        if complete and end:
            cs = 'EQUAL' if want == have else 'DIFFER (%d only census, %d only run)' % (len(want - have), len(have - want))
            if want != have: bad.append('%s: chart set differs from census' % ft)
        else:
            cs = 'census has %d, run has %d, common prefix %s' % (len(want), len(have), 'EQUAL' if
                 {w for w in want if w[0] < len(have)} == {h for h in have if h[0] < len(want)} else 'DIFFER')
    print('| %s | %s | %d | %d | %d | %d | %d | %d/%d | %.2f | %d | %s |' % (
        ft, 'END' if end else '-', len(ch), st['OK'], st['GENF'], st['FAIL'], boxes,
        sum(ok_by_chart.values()), sum(bad_by_chart.values()), ks / 3600, rss, cs))
    tot['files_end'] += end; tot['charts'] += len(ch); tot['boxes'] += boxes; tot['ks'] += ks
    tot['ok'] += sum(ok_by_chart.values()); tot['badp'] += sum(bad_by_chart.values())
    tot['genfail'] += st['GENF']; tot['fail'] += st['FAIL']
print('\nfiles finished %d of 28; charts %d; boxes %d of the field\'s %d; pieces passed %d, failed %d; '
      'GENFAIL charts %d, FAIL charts %d; kernel %.2f h' % (tot['files_end'], tot['charts'], tot['boxes'],
      FIELD_BOXES, tot['ok'], tot['badp'], tot['genfail'], tot['fail'], tot['ks'] / 3600))
for b in bad: print('PROBLEM', b)
ok = tot['files_end'] == 28 and tot['badp'] == 0 and tot['genfail'] == 0 and tot['fail'] == 0 and not bad
print('VERDICT', 'COMPLETE' if ok else 'NOT COMPLETE')
