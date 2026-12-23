/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.DomainRellich3D

/-!
# Axiom Verification for `DomainRellich3D` and `CompactOfHilbertBasisTail` (`AH94-WP`, Rellich)
-/

set_option autoImplicit false

namespace MathlibExtTest.Analysis.Scattering.DomainRellich3D

open MathlibExt.Analysis.Scattering.DomainRellich3D
open MathlibExt.Analysis.InnerProductSpace.CompactOfHilbertBasisTail

/-- info: 'MathlibExt.Analysis.Scattering.DomainRellich3D.isCompactOperator_h10DomVal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms isCompactOperator_h10DomVal

/-- info: 'MathlibExt.Analysis.Scattering.DomainRellich3D.isCompactOperator_h10BoxVal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms isCompactOperator_h10BoxVal

/-- info: 'MathlibExt.Analysis.Scattering.DomainRellich3D.zeroExtVal_h1ValLpDom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms zeroExtVal_h1ValLpDom

/-- info: 'MathlibExt.Analysis.Scattering.DomainRellich3D.coeff_partial_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms coeff_partial_eq

/-- info: 'MathlibExt.Analysis.Scattering.DomainRellich3D.integral_boxMode_mul_grad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms integral_boxMode_mul_grad

/-- info: 'MathlibExt.Analysis.Scattering.DomainRellich3D.box_ibp_complex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms box_ibp_complex

/-- info: 'MathlibExt.Analysis.Scattering.DomainRellich3D.inner_mFourierBasis_boxToTorus' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms inner_mFourierBasis_boxToTorus

/-- info: 'MathlibExt.Analysis.Scattering.DomainRellich3D.boxMode_torusToBox' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms boxMode_torusToBox

/-- info: 'MathlibExt.Analysis.Scattering.DomainRellich3D.norm_boxToTorusLp_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms norm_boxToTorusLp_sq

/-- info: 'MathlibExt.Analysis.Scattering.DomainRellich3D.norm_le_boxToTorus' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms norm_le_boxToTorus

/-- info: 'MathlibExt.Analysis.Scattering.DomainRellich3D.isCompactOperator_of_comp_boundedBelow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms isCompactOperator_of_comp_boundedBelow

/-- info: 'MathlibExt.Analysis.Scattering.DomainRellich3D.sum_norm_partialLp_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms sum_norm_partialLp_sq_le

/-- info: 'MathlibExt.Analysis.InnerProductSpace.CompactOfHilbertBasisTail.isCompactOperator_of_hilbertBasis_tail' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms isCompactOperator_of_hilbertBasis_tail

/-- info: 'MathlibExt.Analysis.InnerProductSpace.CompactOfHilbertBasisTail.norm_sub_basisProj_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms norm_sub_basisProj_sq_le

/-- info: 'MathlibExt.Analysis.InnerProductSpace.CompactOfHilbertBasisTail.isCompactOperator_basisProj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms isCompactOperator_basisProj

/-- info: 'MathlibExt.Analysis.InnerProductSpace.CompactOfHilbertBasisTail.norm_sq_eq_tsum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms norm_sq_eq_tsum

end MathlibExtTest.Analysis.Scattering.DomainRellich3D
