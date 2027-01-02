#!/usr/bin/env python3
"""make_interim.py: write JaswalChecksInterim.lean (10 open fields) from WantedExt/...JaswalChecks.lean.
Drops the Ladder.CapstoneWired import and the ladder21/ladder22/c22/steps23 theorems, turns the file into a non-module
script (plain imports), renames the namespace, and appends the interim wiring with two #guard_msgs axiom pins.
  python3 -I scripts/jaswal_interim/make_interim.py          write the file
  python3 -I scripts/jaswal_interim/make_interim.py check    exit 1 if the tracked file differs from a fresh generation
"""
import re, sys, os
ROOT = os.path.abspath(os.path.dirname(os.path.abspath(__file__)) + '/../..')
SRC = ROOT + '/WantedExt/Geometry/SpherePackingDimensionFourJaswalChecks.lean'
OUT = ROOT + '/scripts/jaswal_interim/JaswalChecksInterim.lean'
TAIL = os.path.dirname(os.path.abspath(__file__)) + '/interim_tail.txt'
HDR = os.path.dirname(os.path.abspath(__file__)) + '/interim_head.txt'
def gen():
    src = open(SRC, encoding='utf-8').read()
    body = src[:src.index('/-- The open fields and the thirty discharged facts')]
    body = body.replace('\nmodule\n', '\n', 1)
    body = body.replace('public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.CapstoneWired\n', '')
    body = re.sub(r'^public import ', 'import ', body, flags=re.M)
    body = body.replace('@[expose] public section\n', '')
    for n in ['ladder21', 'ladder22', 'c22', 'steps23']:
        m = re.search(r'/-- \*\*`HYPOTHESES.md` row `[^`]*`, discharged.\*\*(?:(?!/--).)*?theorem ' + n + r' :[^\n]*\n[^\n]*\n\n', body, flags=re.S)
        assert m, n
        body = body.replace(m.group(0), '', 1)
    body = body.replace('namespace WantedExt.Geometry.SpherePackingDimensionFourJaswalChecks',
                        'namespace WantedExt.Geometry.SpherePackingDimensionFourJaswalChecksInterim')
    return open(HDR, encoding='utf-8').read() + body.split('-/', 1)[1].lstrip('\n') + open(TAIL, encoding='utf-8').read()
if __name__ == '__main__':
    g = gen()
    if sys.argv[1:] == ['check']:
        ok = open(OUT, encoding='utf-8').read() == g
        print('interim: ' + ('identical' if ok else 'DIFFERS from a fresh generation')); sys.exit(0 if ok else 1)
    open(OUT, 'w', encoding='utf-8').write(g)
