/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.VecThinCapAssembly3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.VecThinCapAssembly3D`

Axiom guards. The assembly takes the pieces as hypotheses, so its axioms are the standard ones
whatever the pieces' proofs use; the pieces' own guards live with their proofs.
-/

open MathlibExt.Analysis.Scattering.VecThinCapAssembly3D

/--
info: 'MathlibExt.Analysis.Scattering.VecThinCapAssembly3D.curvedVectorRigidity_of_pieces' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms curvedVectorRigidity_of_pieces
/--
info: 'MathlibExt.Analysis.Scattering.VecThinCapAssembly3D.exists_weightBoundedOnChords' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_weightBoundedOnChords
/--
info: 'MathlibExt.Analysis.Scattering.VecThinCapAssembly3D.metricWeight_ne_zero_of_normL' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms metricWeight_ne_zero_of_normL
/--
info: 'MathlibExt.Analysis.Scattering.VecThinCapAssembly3D.capDepth_center_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms capDepth_center_pos
