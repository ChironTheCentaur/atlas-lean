/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.W12FrameInstance3D

open MathlibExt.Analysis.Scattering.W12FrameInstance3D

/--
info: 'MathlibExt.Analysis.Scattering.W12FrameInstance3D.exists_pieceData' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_pieceData

/--
info: 'MathlibExt.Analysis.Scattering.W12FrameInstance3D.rank_le_of_tailPackage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rank_le_of_tailPackage

/--
info: 'MathlibExt.Analysis.Scattering.W12FrameInstance3D.trNormQT_le_of_packages' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms trNormQT_le_of_packages
