/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.HelmholtzWeakDomData3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.HelmholtzWeakDomData3D`

Axiom hygiene checks: every theorem depends only on the standard axioms.
-/

namespace MathlibExtTest.Analysis.Scattering.HelmholtzWeakDomData3D

open MathlibExt.Analysis.Scattering.HelmholtzWeakDomData3D

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzWeakDomData3D.dom_integrableOn_mul_of_memLp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dom_integrableOn_mul_of_memLp

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzWeakDomData3D.dom_memLp_mul_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dom_memLp_mul_bounded

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzWeakDomData3D.dom_memLp_of_contDiff_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dom_memLp_of_contDiff_one

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzWeakDomData3D.dom_memLp_fderiv_of_contDiff_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dom_memLp_fderiv_of_contDiff_one

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzWeakDomData3D.dom_eq_zero_of_tsupport_subset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dom_eq_zero_of_tsupport_subset

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzWeakDomData3D.dom_fderiv_eq_zero_of_tsupport_subset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dom_fderiv_eq_zero_of_tsupport_subset

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzWeakDomData3D.IsDomTest.memLp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IsDomTest.memLp

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzWeakDomData3D.IsDomTest.memLp_fderiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IsDomTest.memLp_fderiv

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzWeakDomData3D.dom_tendsto_setIntegral_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dom_tendsto_setIntegral_mul

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzWeakDomData3D.dom_memLp_potential_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dom_memLp_potential_mul

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzWeakDomData3D.domFormRaw_eq_zero_of_isDomH10' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms domFormRaw_eq_zero_of_isDomH10

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzWeakDomData3D.domForm_sub_domForm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms domForm_sub_domForm

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzWeakDomData3D.domFormRaw_sub_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms domFormRaw_sub_left

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzWeakDomData3D.domFormRaw_comm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms domFormRaw_comm

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzWeakDomData3D.alessandrini_dom_of_dataDist' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms alessandrini_dom_of_dataDist

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzWeakDomData3D.isDomH10_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isDomH10_zero

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzWeakDomData3D.hasDomDataDistLe_self' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDomDataDistLe_self

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzWeakDomData3D.HasDomDataDistLe.mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms HasDomDataDistLe.mono

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzWeakDomData3D.IsDomH10.sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IsDomH10.sub

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzWeakDomData3D.dom_integrable_mul_of_vanish' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dom_integrable_mul_of_vanish

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzWeakDomData3D.IsDomTest.eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IsDomTest.eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzWeakDomData3D.IsDomTest.fderiv_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IsDomTest.fderiv_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzWeakDomData3D.IsDomTest.setIntegral_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IsDomTest.setIntegral_mul

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzWeakDomData3D.IsDomTest.setIntegral_mul_fderiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IsDomTest.setIntegral_mul_fderiv

end MathlibExtTest.Analysis.Scattering.HelmholtzWeakDomData3D
