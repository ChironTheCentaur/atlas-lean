#!/usr/bin/env python3
"""Rebalance the tail of a frozen split: move the untouched units of slow DONORS to idle RECEIVERS.
A donor keeps every unit it has touched (dump, or a done/.big/.fail cell) and the first unit after its last
touched one (it may be in flight with a local dump). Moved units go round-robin to the receivers. Only donors
and receivers need restarting on the new file; every other index keeps exactly the same unit list.
usage: move_units.py SRC.json OUT.json DONOR,DONOR.. RECEIVER,RECEIVER..   (R2820_ROOT, R2820_CH as work.py)"""
import sys, os, json
GEN = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, GEN)
import ledger
src, out = sys.argv[1], sys.argv[2]
donors = [int(x) for x in sys.argv[3].split(',')]; recv = [int(x) for x in sys.argv[4].split(',')]
ROOT = os.environ['R2820_ROOT']; CH = int(os.environ.get('R2820_CH', '8')); ds = ledger.done_set()
S = json.load(open(src)); own = S['own']
order = list(own)  # insertion order = work.py's unit order
def cells(F, T, lo):
    cs = []
    for c in json.load(open('%s/cells/%s_L%s.json' % (GEN, F, T)))['charts']:
        cs += ['T%s_%s_%s_c%d' % (T, c['cid'][1:4], c['cid'].split('_')[1], k) for k in range(c['ncells'])]
    return cs[lo:lo + CH]
def touched(key):
    F, T, tag = key.split(':'); D = '%s/dump/%s/%s' % (ROOT, F, T); Sd = '%s/cells/%s/%s' % (ROOT, F, T)
    return os.path.exists('%s/%s.complete' % (D, tag)) or os.path.exists('%s/%s.tsv.gz' % (D, tag)) or any(
        ledger.is_done(F, T, c, ds) or os.path.exists('%s/%s.big' % (Sd, c)) or os.path.exists('%s/%s.fail' % (Sd, c))
        for c in cells(F, T, int(tag[1:])))
moved = []
for d in donors:
    mine = [k for k in order if own[k] == d]
    t = [touched(k) for k in mine]
    last = max([j for j, x in enumerate(t) if x], default=-1)
    moved += [k for j, k in enumerate(mine) if j > last + 1 and not t[j]]
for i, k in enumerate(moved):
    print('move', k, own[k], '->', recv[i % len(recv)]); own[k] = recv[i % len(recv)]
S['own'] = own; S['moved_from'] = src
json.dump(S, open(out + '.tmp', 'w'), indent=0); os.replace(out + '.tmp', out)
print('moved %d units -> %s' % (len(moved), out))
