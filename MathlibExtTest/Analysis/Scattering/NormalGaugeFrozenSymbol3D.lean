/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.NormalGaugeFrozenSymbolNu3D

/-!
# Tests for `NormalGaugeFrozenSymbol3D` and `NormalGaugeFrozenSymbolNu3D` (W6d′)

* Axiom guards for every main theorem (standard axioms only).
* A concrete instance: isotropic bend `κ ≡ 1`, weight `w ≡ 1`, on the `ξ` axis `η = 0`
  with the input that kills the old `2 × 2` rows.
* The planted-red control `old_two_by_two_bound_false` instantiated at `F = κ₀ = 1`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.NormalGaugeFrozenSymbol3D

open Real
open MathlibExt.Analysis.Scattering.ScatteringTensorSymbol3D
open MathlibExt.Analysis.Scattering.ScatteringTensorFrozenKernel3D
open MathlibExt.Analysis.Scattering.NormalGaugeFrozenSymbol3D
open MathlibExt.Analysis.Scattering.NormalGaugeFrozenSymbolNu3D

/-! ## Axiom guards

Each main theorem is restated as a short alias `t_<n>` (axioms are inherited), so the
guarded messages fit in 100 columns. -/

alias t0_lb_axis := normalGauge_frozen_symbol_lower_bound_axis

/--
info: 'MathlibExtTest.Analysis.Scattering.NormalGaugeFrozenSymbol3D.t0_lb_axis'
 depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms t0_lb_axis

alias t1_lb := normalGauge_frozen_symbol_lower_bound

/--
info: 'MathlibExtTest.Analysis.Scattering.NormalGaugeFrozenSymbol3D.t1_lb'
 depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms t1_lb

alias t2_lb_chi := normalGauge_frozen_symbol_lower_bound_chi

/--
info: 'MathlibExtTest.Analysis.Scattering.NormalGaugeFrozenSymbol3D.t2_lb_chi'
 depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms t2_lb_chi

alias t3_old_two_by_two_bound_false := old_two_by_two_bound_false

/--
info: 'MathlibExtTest.Analysis.Scattering.NormalGaugeFrozenSymbol3D.t3_old_two_by_two_bound_false'
 depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms t3_old_two_by_two_bound_false

alias t4_ngFrozenConst_pos := ngFrozenConst_pos

/--
info: 'MathlibExtTest.Analysis.Scattering.NormalGaugeFrozenSymbol3D.t4_ngFrozenConst_pos'
 depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms t4_ngFrozenConst_pos

alias t5_rayEval_normalGaugeTestVec := rayEval_normalGaugeTestVec

/--
info: 'MathlibExtTest.Analysis.Scattering.NormalGaugeFrozenSymbol3D.t5_rayEval_normalGaugeTestVec'
 depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms t5_rayEval_normalGaugeTestVec

alias t6_quad_ge_explicit := normalGauge_tangential_quad_ge_explicit

/--
info: 'MathlibExtTest.Analysis.Scattering.NormalGaugeFrozenSymbol3D.t6_quad_ge_explicit'
 depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms t6_quad_ge_explicit

alias t7_rotU_rotU_neg := rotU_rotU_neg

/--
info: 'MathlibExtTest.Analysis.Scattering.NormalGaugeFrozenSymbol3D.t7_rotU_rotU_neg'
 depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms t7_rotU_rotU_neg

alias t8_lb_nu := normalGauge_frozen_symbol_lower_bound_nu

/--
info: 'MathlibExtTest.Analysis.Scattering.NormalGaugeFrozenSymbol3D.t8_lb_nu'
 depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms t8_lb_nu

alias t9_lb_nu_chi := normalGauge_frozen_symbol_lower_bound_nu_chi

/--
info: 'MathlibExtTest.Analysis.Scattering.NormalGaugeFrozenSymbol3D.t9_lb_nu_chi'
 depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms t9_lb_nu_chi

alias t10_xWeightSq_eq_sum_xWt := xWeightSq_eq_sum_xWt

/--
info: 'MathlibExtTest.Analysis.Scattering.NormalGaugeFrozenSymbol3D.t10_xWeightSq_eq_sum_xWt'
 depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms t10_xWeightSq_eq_sum_xWt

/-! ## Concrete instance -/

lemma bend_one (θ : ℝ) : bendForm 1 1 0 (Real.cos θ) (Real.sin θ) = 1 := by
  unfold bendForm; have := Real.cos_sq_add_sin_sq θ; linarith

/-- On the `ξ` axis the six-row bound still controls the `η⊥` column that the old two rows
miss: `c² ρ ≤ |z|² ‖a_N u‖²` with `u = normalGaugeVec 0 0 1`. -/
example (ξ : ℝ) :
    ngFrozenConst 1 1 1 1 ^ 2 * xWeightSq 1 ξ 0 0 0 1 ≤
      (‖zParam 1 ξ‖ ^ 2 + 0 ^ 2) *
        normSq6 (scatNormalOpSym 1 1 1 0 ξ 0 0 (fun _ => 1) (normalGaugeVec 0 0 1)) :=
  normalGauge_frozen_symbol_lower_bound_axis one_pos one_pos one_pos 1 1 0 ξ 0 (fun _ => 1)
    (fun θ => by rw [bend_one]; exact ⟨le_rfl, le_rfl⟩) continuous_const
    (fun _ _ _ => le_rfl) le_rfl 0 0 1

/-- The weight is positive for this input, so the bound is not vacuous. -/
example (ξ : ℝ) : 0 < ngFrozenConst 1 1 1 1 ^ 2 * xWeightSq 1 ξ 0 0 0 1 := by
  have hc := ngFrozenConst_pos (F := 1) (κ_min := 1) (κ_max := 1) one_pos
  have hz : 0 < ‖zParam 1 ξ‖ := norm_zParam_pos one_pos ξ
  unfold xWeightSq; dsimp only
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    add_zero, norm_one, one_pow, mul_one, zero_add]
  have : ‖zParam 1 ξ‖ ^ 2 / ‖zParam 1 ξ‖ ^ 2 = 1 := div_self (by positivity)
  rw [this]; positivity

/-! ## Planted-red control: the old 2 × 2 normalisation -/

example (w : ℝ → ℝ) (W : ℝ → ℝ → ℝ) :
    ¬ ∃ c > 0, ∀ ξ e : ℝ, ∀ u₂₂ u₅ : ℂ,
      c * (‖u₂₂‖ ^ 2 + ‖u₅‖ ^ 2) ≤ W ξ e *
        (‖scatNormalOpSym 1 1 1 0 ξ e 0 w (normalGaugeVec 0 u₂₂ u₅) 2‖ ^ 2 +
          ‖scatNormalOpSym 1 1 1 0 ξ e 0 w (normalGaugeVec 0 u₂₂ u₅) 4‖ ^ 2) :=
  old_two_by_two_bound_false one_pos one_pos w W

end MathlibExtTest.Analysis.Scattering.NormalGaugeFrozenSymbol3D
