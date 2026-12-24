/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawTwoSepInputs
public import Mathlib

/-!
# Tests for `Scaling.LawTwoSepInputs`

Axiom audit of every theorem of the file (standard axioms only).
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawTwoSepInputs

open StatMech.Ising.Scaling.Law.TwoSep

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.summable_term_of_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms summable_term_of_tendsto

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.summable_term_edgeLim_qiuKernelU' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms summable_term_edgeLim_qiuKernelU

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.dyadicStep_of_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms dyadicStep_of_le

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.dyadicStep_of_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms dyadicStep_of_ge

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.contDiff_dyadicStep' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms contDiff_dyadicStep

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.contDiff_dyadicBump' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms contDiff_dyadicBump

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.dyadicBump_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms dyadicBump_nonneg

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.dyadicBump_eq_zero_of_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms dyadicBump_eq_zero_of_le

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.dyadicBump_eq_zero_of_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms dyadicBump_eq_zero_of_ge

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.support_dyadicBump_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms support_dyadicBump_subset

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.hasSum_dyadicBump' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms hasSum_dyadicBump

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.contDiff_dyadicBumpC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms contDiff_dyadicBumpC

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.tsupport_dyadicBumpC_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms tsupport_dyadicBumpC_subset

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.exists_bound_iteratedFDeriv_dyadicBumpC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms exists_bound_iteratedFDeriv_dyadicBumpC

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.gaussNorm_mul_gaussLog' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms gaussNorm_mul_gaussLog

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.qgProfile_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms qgProfile_eq

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.evenQ_eq_integral_profile' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms evenQ_eq_integral_profile

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.integrableOn_gaussianPDFReal_log_div' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms integrableOn_gaussianPDFReal_log_div

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.integrableOn_qgProfile' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms integrableOn_qgProfile

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.support_dyadicBump_mul_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms support_dyadicBump_mul_subset

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.continuous_dyadicBump_mul_qgProfile' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms continuous_dyadicBump_mul_qgProfile

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.twoSepIdentity_evenQ_of_blocks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms twoSepIdentity_evenQ_of_blocks

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.twoSepIdentity_evenQ_of_blocks_sep' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms twoSepIdentity_evenQ_of_blocks_sep

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawTwoSepInputs
