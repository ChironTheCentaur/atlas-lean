#!/usr/bin/env python3
"""Statement pin for the mixedA/mixedB wiring. Compares, at HEAD vs #1012's head e01ffe0a3d:
JaswalHypotheses byte-identical; JaswalOpen equal after deleting exactly the mixedA + mixedB field blocks;
CheckDefs.lean (MixedACheck/MixedBCheck) identical to HEAD, e01ffe0a3d and #857's head. Control: the same
JaswalOpen comparison WITHOUT the deletion must differ (else the check could not see a change)."""
import subprocess, re, sys
ROOT = sys.argv[1] if len(sys.argv) > 1 else '.'
def show(rev, p): return subprocess.run(['git','-C',ROOT,'show',f'{rev}:{p}'],capture_output=True,text=True,check=True).stdout
J='WantedExt/Geometry/SpherePackingDimensionFourJaswal.lean'
C='MathlibExt/Geometry/SpherePackingDimensionFour/Reduction/CheckDefs.lean'
OLD='e01ffe0a3db6f54d6be6dbc42118487c487c6a9c'; PR857='7281f1026b1b218e73c486c063bac03783391be8'
def struct(s, name):
    m=re.search(r'^structure '+name+r' .*?(?=^end Hypotheses|^/--|^structure |^def |^theorem )', s, re.S|re.M); assert m, name; return m.group(0)
new, old = show('HEAD',J), show(OLD,J)
ok=True
h_ok = struct(new,'JaswalHypotheses')==struct(old,'JaswalHypotheses'); print('JaswalHypotheses byte-identical:',h_ok); ok&=h_ok
blk=("  /-- `HYPOTHESES.md` row `reduction.mixedA`, restated verbatim (`MixedACheck`). -/\n  mixedA : D4Packing.Reduction.MixedACheck\n"
     "  /-- `HYPOTHESES.md` row `reduction.mixedB`, restated verbatim (`MixedBCheck`). -/\n  mixedB : D4Packing.Reduction.MixedBCheck\n")
oo=struct(old,'JaswalOpen'); no=struct(new,'JaswalOpen')
o_ok = oo.count(blk)==1 and oo.replace(blk,'')==no; print('JaswalOpen = old minus mixedA/mixedB blocks:',o_ok); ok&=o_ok
ctl = oo!=no; print('control (no deletion) differs:',ctl); ok&=ctl
c_ok = show('HEAD',C)==show(OLD,C)==show(PR857,C); print('CheckDefs identical at HEAD, #1012, #857:',c_ok); ok&=c_ok
print('PIN', 'PASS' if ok else 'FAIL'); sys.exit(0 if ok else 1)
