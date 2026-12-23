/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.IntegralGeometry.InteriorRecoveryKnownSubregion2D

/-! Tests: interior tomography with a known subregion. -/

set_option autoImplicit false

namespace MathlibExtTest.Analysis.IntegralGeometry.InteriorRecoveryKnownSubregion2D

open MathlibExt.Analysis.RadonTransformWanted.Analysis.RadonTransform
open MathlibExt.Analysis.IntegralGeometry.HelgasonSupport2D
open MathlibExt.Analysis.IntegralGeometry.InteriorRecoveryKnownSubregion2D
open scoped ContDiff

/-- Unit disc about the origin, known on the disc of radius `1/10` about `(1/2, 0)`. -/
example {f g : ℝ × ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (hdata : ∀ p θ : ℝ, (∃ t : ℝ, nsq (line p θ t - 0) < 1 ^ 2) →
      radon f (p, θ) = radon g (p, θ))
    (hknown : ∀ x ∈ {x : ℝ × ℝ | nsq (x - (1 / 2, 0)) < (1 / 10) ^ 2}, f x = g x)
    (x : ℝ × ℝ) (hx : nsq (x - 0) < 1 ^ 2) : f x = g x := by
  refine interior_recovery_known_subregion hf hfc hg hgc 0 one_pos
    (isOpen_lt (by unfold nsq; fun_prop) continuous_const) ⟨(1 / 2, 0), by simp [nsq]⟩
    (fun y hy => ?_) hdata hknown x hx
  simp only [Set.mem_ofPred_eq, nsq, Prod.fst_sub, Prod.snd_sub, sub_zero] at hy ⊢
  nlinarith [sq_nonneg (y.1 - 1 / 2), sq_nonneg y.2]

/--
info: 'MathlibExt.Analysis.IntegralGeometry.InteriorRecoveryKnownSubregion2D.interior_recovery_known_subregion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms interior_recovery_known_subregion

/--
info: 'MathlibExt.Analysis.IntegralGeometry.InteriorRecoveryKnownSubregion2D.eq_zero_of_radon_eq_zero_of_eqOn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_zero_of_radon_eq_zero_of_eqOn

/--
info: 'MathlibExt.Analysis.IntegralGeometry.InteriorRecoveryKnownSubregion2D.analyticAt_line' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms analyticAt_line

/--
info: 'MathlibExt.Analysis.IntegralGeometry.InteriorRecoveryKnownSubregion2D.eval_eq_of_disc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eval_eq_of_disc

/--
info: 'MathlibExt.Analysis.IntegralGeometry.InteriorRecoveryKnownSubregion2D.eval_zero_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eval_zero_eq

/--
info: 'MathlibExt.Analysis.IntegralGeometry.InteriorRecoveryKnownSubregion2D.integral_Ioi_mul_fourier1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_Ioi_mul_fourier1

end MathlibExtTest.Analysis.IntegralGeometry.InteriorRecoveryKnownSubregion2D
