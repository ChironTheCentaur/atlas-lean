/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.NormalTangentialFreeze3D

/-!
# Tests for `NormalTangentialFreeze3D` (W6c-3: freezing error for `v_T`, `u_TT`)
-/

namespace MathlibExtTest.Analysis.Scattering.NormalTangentialFreeze3D

open MathlibExt.Analysis.Scattering.NormalTangentialFreeze3D
open MathlibExt.Analysis.Scattering.FrozenHodgeGrad3D (E3)
open MathlibExt.Analysis.Scattering.NormalGaugeSpaces3D (symXiF)
open MathlibExt.Analysis.Scattering.NegSobMultiplier3D (conv)
open MeasureTheory

/-- Zero coefficients are small at every `F`. -/
example (F : ℝ) : SmallCoeffs F 0 0 := by
  simp [SmallCoeffs, cM]

/-- With zero deviations `absorb_bound` is the frozen W6c-1 estimate in `H⁻¹` (`β = 0`). -/
example {V R : E3 → ℂ} (hV : Measurable V) (hR : Measurable R)
    (hfin : nrm 1 (-1) (xiV 1 V) ≠ ⊤)
    (heq : ∀ᵐ ν, ((1 / 2 : ℂ) * symXiF 1 ν + 0) * V ν =
      R ν - conv 0 V ν - (1 / 2 : ℂ) * conv 0 (xiV 1 V) ν) :
    nrm 1 (-1) (xiV 1 V) ≤ 96 * nrm 1 (-1) R :=
  absorb_bound (kT := 0) (kx := 0) le_rfl (by simp) measurable_zero measurable_zero hV hR
    (by simp [SmallCoeffs, cM]) hfin heq

/-- Leibniz in `D₀` for the zero kernel. -/
example {U : E3 → ℂ} {ν : E3} :
    (MathlibExt.Analysis.Scattering.NormalTangentialCoiso3D.aSym ν : ℂ) * conv 0 U ν =
      conv 0 (dV U) ν + conv (dV 0) U ν :=
  conv_leibniz (by simp) (by simp [dV])

/--
info: 'MathlibExt.Analysis.Scattering.NormalTangentialFreeze3D.absorb_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms absorb_bound

/--
info: 'MathlibExt.Analysis.Scattering.NormalTangentialFreeze3D.absorb_bound'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms absorb_bound'

/--
info: 'MathlibExt.Analysis.Scattering.NormalTangentialFreeze3D.conv_leibniz' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms conv_leibniz

/--
info: 'MathlibExt.Analysis.Scattering.NormalTangentialFreeze3D.absorb_bound_D0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms absorb_bound_D0

/--
info: 'MathlibExt.Analysis.Scattering.NormalTangentialFreeze3D.uTT_true_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms uTT_true_bound

/--
info: 'MathlibExt.Analysis.Scattering.NormalTangentialFreeze3D.uTT_true_bound_of_absorb' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms uTT_true_bound_of_absorb

/--
info: 'MathlibExt.Analysis.Scattering.NormalTangentialFreeze3D.absorb_step_needs_finite' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms absorb_step_needs_finite

/--
info: 'MathlibExt.Analysis.Scattering.NormalTangentialFreeze3D.absorb_step_needs_small' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms absorb_step_needs_small

/--
info: 'MathlibExt.Analysis.Scattering.NormalTangentialFreeze3D.vT_fails_beta_half' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms vT_fails_beta_half

/--
info: 'MathlibExt.Analysis.Scattering.NormalTangentialFreeze3D.symTT_needs_sqrt2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms symTT_needs_sqrt2

/--
info: 'MathlibExt.Analysis.Scattering.NormalTangentialFreeze3D.integrable_conv_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms integrable_conv_ae

/--
info: 'MathlibExt.Analysis.Scattering.NormalTangentialFreeze3D.absorb_bound_D0'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms absorb_bound_D0'

end MathlibExtTest.Analysis.Scattering.NormalTangentialFreeze3D
