/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.W12FTKernel3D

open MathlibExt.Analysis.Scattering.W12FTKernel3D
/--
info: 'MathlibExt.Analysis.Scattering.W12FTKernel3D.pairFT_weakGrad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pairFT_weakGrad

/--
info: 'MathlibExt.Analysis.Scattering.W12FTKernel3D.hasWeakGrad_rReal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasWeakGrad_rReal

/--
info: 'MathlibExt.Analysis.Scattering.W12FTKernel3D.symbol_mol_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms symbol_mol_eq

/--
info: 'MathlibExt.Analysis.Scattering.W12FTKernel3D.freeKerQ_mol_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms freeKerQ_mol_eq

/--
info: 'MathlibExt.Analysis.Scattering.W12FTKernel3D.kerQT_eq_fSym' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms kerQT_eq_fSym

