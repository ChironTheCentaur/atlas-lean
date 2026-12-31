#!/usr/bin/env python3
"""Planted controls for uv2_charts.py: each corrupts one input of a bent row and must make the planner FAIL.
usage: python3 -I plants.py ROW.json WORKDIR   (prints 'red NAME' or 'GREEN(bad) NAME' per plant; exit 1 if any green)
  one-cap     the second cap set to the first (the bend dropped: one affine cap over the whole box)
  cap2-up     the second cap's constant raised by 1/100 (a larger cosine range)
  L-down      the bound lowered by 1 % of |L|"""
import sys, os, json, subprocess
from fractions import Fraction as F
src, wd = sys.argv[1:3]; os.makedirs(wd, exist_ok=True)
here = os.path.dirname(os.path.abspath(__file__))
J0 = json.load(open(src))
def s(x): x = F(x); return x.numerator if x.denominator == 1 else '%d/%d' % (x.numerator, x.denominator)
plants = {
    'one-cap': lambda J: J.update(c0b=J['c0'], w1b=J['w1'], w2b=J['w2']),
    'cap2-up': lambda J: J.update(c0b=s(F(J['c0b']) + F(1, 100))),
    'L-down': lambda J: J.update(L=s(F(J['L']) - abs(F(J['L'])) / 100)),
}
bad = 0
for nm, f in plants.items():
    J = dict(J0); f(J); J['name'] = J0['name'] + '_' + nm.replace('-', '_')
    p = os.path.join(wd, J['name'] + '.json'); json.dump(J, open(p, 'w'))
    out = subprocess.run([sys.executable, '-I', os.path.join(here, 'uv2_charts.py'), p, os.path.join(wd, J['name'] + '.lean'),
                          '--round', '64', '--fmax', '9', '--grid', '1000000'], capture_output=True, text=True).stdout
    if 'UV2_FAIL' in out and 'UV2_OK' not in out: print('red', nm)
    else: print('GREEN(bad)', nm, out.strip()[:200]); bad = 1
sys.exit(bad)
