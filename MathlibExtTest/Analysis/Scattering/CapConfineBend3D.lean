module

import MathlibExt.Analysis.Scattering.CapConfineBend3D

/-!
# Tests for `CapConfineBend3D`: axiom guards

The four results are checked against the standard axioms. A non-vacuity instance of
`bend_floor_small` (a concrete metric meeting `hconv`, `hΓ` and the floor) is NOT yet here: it needs
the flat metric's `chr = 0` and `hessG` of the norm, owed with the nForm wiring.
-/

open MathlibExt.Analysis.Scattering.CapConfineBend3D

/--
info: 'MathlibExt.Analysis.Scattering.CapConfineBend3D.gammaV_expand' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms gammaV_expand

/--
info: 'MathlibExt.Analysis.Scattering.CapConfineBend3D.hessG_X_expand' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hessG_X_expand

/--
info: 'MathlibExt.Analysis.Scattering.CapConfineBend3D.bend_floor_small' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bend_floor_small

/--
info: 'MathlibExt.Analysis.Scattering.CapConfineBend3D.hasDerivAt_X'_geod' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hasDerivAt_X'_geod
