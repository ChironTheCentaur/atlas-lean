/-
Copyright (c) 2027 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
import MathlibExt.Analysis.Scattering.CapCoverGeom3D

/-!
# Tests for `CapCoverGeom3D`: axiom guards

Non-vacuity of `capGeom_pieceOf` (a chart meeting all of its hypotheses at every admissible level)
comes with the cap-cover assembly (`CapSplit.caps`), which instantiates it at every cap.
-/

namespace MathlibExtTest.CapCoverGeom3D

open MathlibExt.Analysis.Scattering.CapCoverGeom3D

/--
info: 'MathlibExt.Analysis.Scattering.CapCoverGeom3D.capGeom_pieceOf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms capGeom_pieceOf

/--
info: 'MathlibExt.Analysis.Scattering.CapCoverGeom3D.suppOf_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms suppOf_subset

/--
info: 'MathlibExt.Analysis.Scattering.CapCoverGeom3D.pieceOf_subset_suppOf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pieceOf_subset_suppOf

end MathlibExtTest.CapCoverGeom3D
