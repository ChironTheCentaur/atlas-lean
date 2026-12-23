/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.QuaternionicDiracCalderon3D

open MathlibExt.Analysis.Scattering.QuaternionicDiracCalderon3D

/--
info: 'MathlibExt.Analysis.Scattering.QuaternionicDiracCalderon3D.pd_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pd_add

/--
info: 'MathlibExt.Analysis.Scattering.QuaternionicDiracCalderon3D.pd_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pd_sub

/--
info: 'MathlibExt.Analysis.Scattering.QuaternionicDiracCalderon3D.pd_const' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pd_const

/--
info: 'MathlibExt.Analysis.Scattering.QuaternionicDiracCalderon3D.pd_const_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pd_const_mul

/--
info: 'MathlibExt.Analysis.Scattering.QuaternionicDiracCalderon3D.pd_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pd_mul

/--
info: 'MathlibExt.Analysis.Scattering.QuaternionicDiracCalderon3D.pd_smul_const' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pd_smul_const

/--
info: 'MathlibExt.Analysis.Scattering.QuaternionicDiracCalderon3D.pd_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pd_sum

/--
info: 'MathlibExt.Analysis.Scattering.QuaternionicDiracCalderon3D.contDiff_pd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_pd

/--
info: 'MathlibExt.Analysis.Scattering.QuaternionicDiracCalderon3D.pd_pd_comm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pd_pd_comm

/--
info: 'MathlibExt.Analysis.Scattering.QuaternionicDiracCalderon3D.clifford_double_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms clifford_double_sum

/--
info: 'MathlibExt.Analysis.Scattering.QuaternionicDiracCalderon3D.vecQ_anticomm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms vecQ_anticomm

/--
info: 'MathlibExt.Analysis.Scattering.QuaternionicDiracCalderon3D.vecQ_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms vecQ_sq

/--
info: 'MathlibExt.Analysis.Scattering.QuaternionicDiracCalderon3D.weyl_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms weyl_one

/--
info: 'MathlibExt.Analysis.Scattering.QuaternionicDiracCalderon3D.weyl_unit_diag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms weyl_unit_diag

/--
info: 'MathlibExt.Analysis.Scattering.QuaternionicDiracCalderon3D.differentiable_pd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms differentiable_pd

/--
info: 'MathlibExt.Analysis.Scattering.QuaternionicDiracCalderon3D.differentiable_dirac' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms differentiable_dirac

/--
info: 'MathlibExt.Analysis.Scattering.QuaternionicDiracCalderon3D.dirac_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dirac_add

/--
info: 'MathlibExt.Analysis.Scattering.QuaternionicDiracCalderon3D.dirac_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dirac_sub

/--
info: 'MathlibExt.Analysis.Scattering.QuaternionicDiracCalderon3D.dirac_const_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dirac_const_mul

/--
info: 'MathlibExt.Analysis.Scattering.QuaternionicDiracCalderon3D.dirac_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dirac_mul

/--
info: 'MathlibExt.Analysis.Scattering.QuaternionicDiracCalderon3D.dirac_dirac' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dirac_dirac

/--
info: 'MathlibExt.Analysis.Scattering.QuaternionicDiracCalderon3D.dplus_dminus' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dplus_dminus

/--
info: 'MathlibExt.Analysis.Scattering.QuaternionicDiracCalderon3D.dminus_dplus' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dminus_dplus

/--
info: 'MathlibExt.Analysis.Scattering.QuaternionicDiracCalderon3D.qUnits_clifford' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms qUnits_clifford

/--
info: 'MathlibExt.Analysis.Scattering.QuaternionicDiracCalderon3D.pd_coord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pd_coord

/--
info: 'MathlibExt.Analysis.Scattering.QuaternionicDiracCalderon3D.pd_aEx' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pd_aEx

/--
info: 'MathlibExt.Analysis.Scattering.QuaternionicDiracCalderon3D.contDiff_aEx' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_aEx

/--
info: 'MathlibExt.Analysis.Scattering.QuaternionicDiracCalderon3D.lap_const' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lap_const

/--
info: 'MathlibExt.Analysis.Scattering.QuaternionicDiracCalderon3D.not_scalar_potential' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms not_scalar_potential

/--
info: 'MathlibExt.Analysis.Scattering.QuaternionicDiracCalderon3D.pd_vecQ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pd_vecQ

/--
info: 'MathlibExt.Analysis.Scattering.QuaternionicDiracCalderon3D.sum_e_mul_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_e_mul_smul

/--
info: 'MathlibExt.Analysis.Scattering.QuaternionicDiracCalderon3D.sum_e_vecQ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_e_vecQ

/--
info: 'MathlibExt.Analysis.Scattering.QuaternionicDiracCalderon3D.dplus_phiCond' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dplus_phiCond

/--
info: 'MathlibExt.Analysis.Scattering.QuaternionicDiracCalderon3D.dplus_phiCond_eq_zero_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dplus_phiCond_eq_zero_iff

/--
info: 'MathlibExt.Analysis.Scattering.QuaternionicDiracCalderon3D.aCond_expSq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms aCond_expSq

/--
info: 'MathlibExt.Analysis.Scattering.QuaternionicDiracCalderon3D.weakDirac_mul_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms weakDirac_mul_eq

/--
info: 'MathlibExt.Analysis.Scattering.QuaternionicDiracCalderon3D.weakCond_iff_weakDirac' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms weakCond_iff_weakDirac

/--
info: 'MathlibExt.Analysis.Scattering.QuaternionicDiracCalderon3D.zetaHat_anticomm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms zetaHat_anticomm

/--
info: 'MathlibExt.Analysis.Scattering.QuaternionicDiracCalderon3D.zetaHat_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms zetaHat_sq

/--
info: 'MathlibExt.Analysis.Scattering.QuaternionicDiracCalderon3D.phaseCLM_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms phaseCLM_apply

/--
info: 'MathlibExt.Analysis.Scattering.QuaternionicDiracCalderon3D.hasFDerivAt_ePhase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasFDerivAt_ePhase

/--
info: 'MathlibExt.Analysis.Scattering.QuaternionicDiracCalderon3D.pd_ePhase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pd_ePhase

/--
info: 'MathlibExt.Analysis.Scattering.QuaternionicDiracCalderon3D.dirac_ePhase_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dirac_ePhase_smul

/--
info: 'MathlibExt.Analysis.Scattering.QuaternionicDiracCalderon3D.dplus_cgo' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dplus_cgo

/--
info: 'MathlibExt.Analysis.Scattering.QuaternionicDiracCalderon3D.dplus_cgo_eq_zero_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dplus_cgo_eq_zero_iff

/--
info: 'MathlibExt.Analysis.Scattering.QuaternionicDiracCalderon3D.dirac_zetaHat_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dirac_zetaHat_sq

/--
info: 'MathlibExt.Analysis.Scattering.QuaternionicDiracCalderon3D.pauliUnits_clifford' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pauliUnits_clifford

/--
info: 'MathlibExt.Analysis.Scattering.QuaternionicDiracCalderon3D.pauli_zetaHat_sq_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pauli_zetaHat_sq_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.QuaternionicDiracCalderon3D.pauli_zetaHat_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pauli_zetaHat_ne_zero
