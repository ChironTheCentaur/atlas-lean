/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.W12FreeKernelSymbol3D

open MathlibExt.Analysis.Scattering.W12FreeKernelSymbol3D

/--
info: 'MathlibExt.Analysis.Scattering.W12FreeKernelSymbol3D.freeKerQ_symbol' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms freeKerQ_symbol

/--
info: 'MathlibExt.Analysis.Scattering.W12FreeKernelSymbol3D.sum_modeA_mul_modeB' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_modeA_mul_modeB

/--
info: 'MathlibExt.Analysis.Scattering.W12FreeKernelSymbol3D.sum_mode_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_mode_sq

/--
info: 'MathlibExt.Analysis.Scattering.W12FreeKernelSymbol3D.sum_habZeta_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_habZeta_sq

/--
info: 'MathlibExt.Analysis.Scattering.W12FreeKernelSymbol3D.modeB_add_modeA' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms modeB_add_modeA
