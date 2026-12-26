/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.HelmholtzWeakBoxData3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.HelmholtzWeakBoxData3D`

Axiom hygiene checks: every theorem depends only on the standard axioms.
-/

namespace MathlibExtTest.Analysis.Scattering.HelmholtzWeakBoxData3D

open MathlibExt.Analysis.Scattering.HelmholtzWeakBoxData3D

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzWeakBoxData3D.isFiniteMeasure_boxMeasure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isFiniteMeasure_boxMeasure

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzWeakBoxData3D.integrableOn_mul_of_memLp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrableOn_mul_of_memLp

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzWeakBoxData3D.memLp_mul_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_mul_bounded

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzWeakBoxData3D.memLp_of_contDiff_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_of_contDiff_one

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzWeakBoxData3D.memLp_fderiv_of_contDiff_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_fderiv_of_contDiff_one

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzWeakBoxData3D.eq_zero_of_tsupport_subset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_zero_of_tsupport_subset

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzWeakBoxData3D.fderiv_eq_zero_of_tsupport_subset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fderiv_eq_zero_of_tsupport_subset

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzWeakBoxData3D.IsBoxTest.memLp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IsBoxTest.memLp

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzWeakBoxData3D.IsBoxTest.memLp_fderiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IsBoxTest.memLp_fderiv

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzWeakBoxData3D.tendsto_setIntegral_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_setIntegral_mul

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzWeakBoxData3D.memLp_potential_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_potential_mul

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzWeakBoxData3D.boxFormRaw_eq_zero_of_isBoxH10' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms boxFormRaw_eq_zero_of_isBoxH10

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzWeakBoxData3D.boxForm_sub_boxForm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms boxForm_sub_boxForm

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzWeakBoxData3D.boxFormRaw_sub_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms boxFormRaw_sub_left

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzWeakBoxData3D.boxFormRaw_comm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms boxFormRaw_comm

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzWeakBoxData3D.alessandrini_box_of_dataDist' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms alessandrini_box_of_dataDist

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzWeakBoxData3D.isBoxH10_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isBoxH10_zero

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzWeakBoxData3D.hasBoxDataDistLe_self' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasBoxDataDistLe_self

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzWeakBoxData3D.HasBoxDataDistLe.mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms HasBoxDataDistLe.mono

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzWeakBoxData3D.IsBoxH10.sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IsBoxH10.sub

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzWeakBoxData3D.integrable_mul_of_vanish' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_mul_of_vanish

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzWeakBoxData3D.IsBoxTest.eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IsBoxTest.eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzWeakBoxData3D.IsBoxTest.fderiv_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IsBoxTest.fderiv_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzWeakBoxData3D.IsBoxTest.setIntegral_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IsBoxTest.setIntegral_mul

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzWeakBoxData3D.IsBoxTest.setIntegral_mul_fderiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IsBoxTest.setIntegral_mul_fderiv

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzWeakBoxData3D.boxFormRaw_sub_left'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms boxFormRaw_sub_left'

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzWeakBoxData3D.partner_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms partner_unique

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzWeakBoxData3D.memLp_cgoWaveR_box' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_cgoWaveR_box

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzWeakBoxData3D.boxBounded_cgoPotential' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms boxBounded_cgoPotential

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzWeakBoxData3D.isBoxWeakSol_cgoWaveR' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isBoxWeakSol_cgoWaveR

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzWeakBoxData3D.cgo_alessandrini_box_of_dataDist' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cgo_alessandrini_box_of_dataDist

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzWeakBoxData3D.cgo_alessandrini_hyps_consistent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cgo_alessandrini_hyps_consistent

end MathlibExtTest.Analysis.Scattering.HelmholtzWeakBoxData3D
