/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.HerglotzBenndorfTravelTime

set_option autoImplicit false

open Set Real MathlibExt.Analysis.Scattering.HerglotzWaveguideRayData
  MathlibExt.Analysis.Scattering.HerglotzBenndorfTravelTime

/-! Test twin of `HerglotzBenndorfTravelTime`: the statements re-applied, their axioms, and
controls. -/

example {n₁ n₂ : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hn₁ : ContinuousOn n₁ (Icc 0 R)) (hn₂ : ContinuousOn n₂ (Icc 0 R))
    (hm₁ : StrictMonoOn (rho n₁) (Icc 0 R)) (hm₂ : StrictMonoOn (rho n₂) (Icc 0 R))
    (hRR : rho n₁ R = rho n₂ R)
    (hdata : ∀ p ∈ Ioo 0 (rho n₁ R), rayTime n₁ R p = rayTime n₂ R p) :
    EqOn n₁ n₂ (Icc 0 R) :=
  rayTime_determines_index hR hn₁ hn₂ hm₁ hm₂ hRR hdata

/-- Control: the time split has a `+`, so `T = τ - pΔΘ` fails wherever `pΔΘ ≠ 0`. -/
example {n : ℝ → ℝ} {R q : ℝ} (hR : 0 ≤ R) (hn : ContinuousOn n (Icc 0 R))
    (hm : StrictMonoOn (rho n) (Icc 0 R)) (hq : 0 < q) (hfin : timeL n R q ≠ ⊤)
    (hA : rayAngle n R q ≠ 0) :
    rayTime n R q ≠ delayTime n R q - q * rayAngle n R q := by
  rw [rayTime_eq_delay_add hR hn hm hq hfin]
  intro h
  have : q * rayAngle n R q = 0 := by linarith
  exact hA ((mul_eq_zero.1 this).resolve_left hq.ne')

/-- Control: the waveguide shows the condition is needed for the times too. -/
example : ¬ ∀ n₁ n₂ : ℝ → ℝ, ContinuousOn n₁ (Icc 0 3) → ContinuousOn n₂ (Icc 0 3) →
    rho n₁ 3 = rho n₂ 3 → (∀ p ∈ Ioo 0 (rho n₁ 3), rayTime n₁ 3 p = rayTime n₂ 3 p) →
    EqOn n₁ n₂ (Icc 0 3) :=
  herglotz_condition_needed_for_rayTime

/--
info: 'MathlibExt.Analysis.Scattering.HerglotzBenndorfTravelTime.delay_tonelli' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms delay_tonelli

/--
info: 'MathlibExt.Analysis.Scattering.HerglotzBenndorfTravelTime.rayTime_eq_delay_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rayTime_eq_delay_add

/--
info: 'MathlibExt.Analysis.Scattering.HerglotzBenndorfTravelTime.rayTime_determines_index' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rayTime_determines_index

/--
info: 'MathlibExt.Analysis.Scattering.HerglotzBenndorfTravelTime.herglotz_condition_needed_for_rayTime' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms herglotz_condition_needed_for_rayTime

/-- Control: Benndorf's squeeze is not vacuous in the wrong direction: with `p₂ < p₁` and a
strict angle gap, the upper bound `p₁ (ΔΘ₂ - ΔΘ₁)` is not below the lower one. -/
example {n : ℝ → ℝ} {R p₁ p₂ : ℝ} (hR : 0 < R) (hn : ContinuousOn n (Icc 0 R))
    (hm : StrictMonoOn (rho n) (Icc 0 R)) (hanti : AntitoneOn (rayAngle n R) (Ioo 0 (rho n R)))
    (hp₂ : 0 < p₂) (h21 : p₂ < p₁) (hp₁ : p₁ < rho n R)
    (hf₁ : timeL n R p₁ ≠ ⊤) (hf₂ : timeL n R p₂ ≠ ⊤) :
    p₂ * (rayAngle n R p₂ - rayAngle n R p₁) ≤ p₁ * (rayAngle n R p₂ - rayAngle n R p₁) :=
  (benndorf_law hR hn hm hanti hp₂ h21 hp₁ hf₁ hf₂).1.trans
    (benndorf_law hR hn hm hanti hp₂ h21 hp₁ hf₁ hf₂).2

/--
info: 'MathlibExt.Analysis.Scattering.HerglotzBenndorfTravelTime.delayTime_eq_integral_rayAngle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms delayTime_eq_integral_rayAngle

/--
info: 'MathlibExt.Analysis.Scattering.HerglotzBenndorfTravelTime.benndorf_law' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms benndorf_law

/--
info: 'MathlibExt.Analysis.Scattering.HerglotzBenndorfTravelTime.tendsto_rayTime_div_rayAngle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_rayTime_div_rayAngle
