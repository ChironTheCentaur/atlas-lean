/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib
public import MathlibExt.GameTheory.MFGUniqueness.ProductKernel

/-!
# Bounds for the half-space boundary kernel away from its face

With `u = τ^{-1/2}`, the one-dimensional profiles satisfy `|Γ₁|, |∂Γ₁|, |∂²Γ₁| ≤ C (1 + u)³`
(`heat1_bound`, ...), while the boundary profile `k(-a, τ)` and its first two `a`-derivatives decay
faster than any power of `u` once `δ ≤ |a| ≤ A` (`bdryKr_bound`, ...): the Gaussian factor
`e^{-a²u²/4}` kills every `u^m`. Hence every product `∏ⱼ fⱼ(zⱼ, τ)` in which `fᵢ` is one of
`k(-·), ∂k(-·), ∂²k(-·)` and the other `fⱼ` are `Γ₁, ∂Γ₁, ∂²Γ₁` is bounded uniformly in `τ > 0`
and in `zⱼ` (`j ≠ i`) as long as `δ ≤ |zᵢ| ≤ A` (`kerFam_prod_bound`). These products are exactly
the kernel `Kᵢ`, its space derivatives up to order two and the summands of its time derivative
(see `ProductKernel.lean`), so they dominate the integrands when the boundary potential is
differentiated under the integral sign (rung V3b, part 2).
-/

@[expose] public section

open Real Set Filter Topology MeasureTheory Finset
open scoped Nat
open MathlibExt.Probability.FokkerPlanck

namespace MathlibExt.GameTheory.MFGUniqueness

variable {d : ℕ}

/-- `v^l e^{-v²/4}` is bounded on `v ≥ 0`. -/
theorem pow_mul_exp_neg_sq_le (l : ℕ) {v : ℝ} (hv : 0 ≤ v) :
    v ^ l * exp (-v ^ 2 / 4) ≤ 1 + 4 ^ l * l ! := by
  have he : 0 < exp (-v ^ 2 / 4) := exp_pos _
  have h1 : exp (-v ^ 2 / 4) ≤ 1 := exp_le_one_iff.mpr (by nlinarith [sq_nonneg v])
  have hfac : (0 : ℝ) < l ! := by exact_mod_cast Nat.factorial_pos l
  -- `(v²)^l ≤ 4^l l! e^{v²/4}`
  have h2 : (v ^ 2) ^ l * exp (-v ^ 2 / 4) ≤ 4 ^ l * l ! := by
    have := pow_div_factorial_le_exp (v ^ 2 / 4) (by positivity) l
    rw [div_pow, div_div, div_le_iff₀ (by positivity)] at this
    have hx : exp (v ^ 2 / 4) * exp (-v ^ 2 / 4) = 1 := by
      rw [← exp_add]; ring_nf; exact exp_zero
    calc (v ^ 2) ^ l * exp (-v ^ 2 / 4)
        ≤ exp (v ^ 2 / 4) * (4 ^ l * l !) * exp (-v ^ 2 / 4) := by gcongr
      _ = 4 ^ l * l ! := by rw [mul_comm (exp _), mul_assoc, hx, mul_one]
  have h3 : v ^ l ≤ 1 + (v ^ 2) ^ l := by
    rcases le_or_gt v 1 with h | h
    · have := pow_le_one₀ hv h (n := l)
      have : 0 ≤ (v ^ 2) ^ l := by positivity
      linarith
    · have : v ^ l ≤ (v ^ 2) ^ l := by
        rw [← pow_mul]; exact pow_le_pow_right₀ h.le (by omega)
      linarith
  calc v ^ l * exp (-v ^ 2 / 4) ≤ (1 + (v ^ 2) ^ l) * exp (-v ^ 2 / 4) := by gcongr
    _ = exp (-v ^ 2 / 4) + (v ^ 2) ^ l * exp (-v ^ 2 / 4) := by ring
    _ ≤ 1 + 4 ^ l * l ! := by linarith

/-- On `δ ≤ |a| ≤ A`: `|a|^k u^l e^{-(au)²/4} ≤ C` uniformly in `u ≥ 0`. -/
theorem gauss_poly_bound (k l : ℕ) {δ A : ℝ} (hδ : 0 < δ) :
    ∃ C, ∀ a u : ℝ, 0 ≤ u → δ ≤ |a| → |a| ≤ A →
      |a| ^ k * u ^ l * exp (-(a * u) ^ 2 / 4) ≤ C := by
  refine ⟨A ^ k * (δ ^ l)⁻¹ * (1 + 4 ^ l * l !), fun a u hu ha hA => ?_⟩
  have hapos : 0 < |a| := hδ.trans_le ha
  have hv : 0 ≤ |a| * u := by positivity
  have key := pow_mul_exp_neg_sq_le l hv
  have hsq : (|a| * u) ^ 2 = (a * u) ^ 2 := by rw [mul_pow, sq_abs, mul_pow]
  rw [hsq] at key
  have hul : u ^ l = (|a| * u) ^ l / |a| ^ l := by
    rw [mul_pow]; field_simp
  have hak : |a| ^ k ≤ A ^ k := pow_le_pow_left₀ (abs_nonneg a) hA k
  have hdl : (|a| ^ l)⁻¹ ≤ (δ ^ l)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_left₀ hδ.le ha l)
  have hE : 0 ≤ exp (-(a * u) ^ 2 / 4) := (exp_pos _).le
  calc |a| ^ k * u ^ l * exp (-(a * u) ^ 2 / 4)
      = |a| ^ k * (|a| ^ l)⁻¹ * ((|a| * u) ^ l * exp (-(a * u) ^ 2 / 4)) := by
        rw [hul]; ring
    _ ≤ A ^ k * (δ ^ l)⁻¹ * (1 + 4 ^ l * l !) := by
        have h0 : 0 ≤ (|a| * u) ^ l * exp (-(a * u) ^ 2 / 4) := by positivity
        have h1 : 0 ≤ (|a| ^ l)⁻¹ := by positivity
        have hA0 : 0 ≤ A := (abs_nonneg a).trans hA
        gcongr

/-- `Γ₁` in the variable `u = τ^{-1/2}`. -/
theorem heat1_eq_u (a : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    heat1 a τ = (2 * √π)⁻¹ * (√τ)⁻¹ * exp (-(a * (√τ)⁻¹) ^ 2 / 4) := by
  unfold heat1
  congr 2
  have h := Real.sq_sqrt hτ.le
  have hs : √τ ≠ 0 := (Real.sqrt_pos.mpr hτ).ne'
  field_simp
  rw [h]

lemma tau_inv_eq_u (τ : ℝ) (hτ : 0 < τ) : τ⁻¹ = (√τ)⁻¹ ^ 2 := by
  rw [inv_pow, Real.sq_sqrt hτ.le]

/-- Generic bound for the one-dimensional Gaussian profiles: `|a|^k u^l e^{-(au)²/4} ≤ C` for
`l ≥ k`, uniformly in `a` (the case `δ = 0`). -/
theorem gauss_poly_bound_all (k : ℕ) :
    ∀ a u : ℝ, 0 ≤ u → |a| ^ k * u ^ k * exp (-(a * u) ^ 2 / 4) ≤ 1 + 4 ^ k * k ! := by
  intro a u hu
  have hv : 0 ≤ |a| * u := by positivity
  have key := pow_mul_exp_neg_sq_le k hv
  rw [show (|a| * u) ^ 2 = (a * u) ^ 2 by rw [mul_pow, sq_abs, mul_pow], mul_pow] at key
  exact key

lemma one_add_pow_le (m : ℕ) {u : ℝ} (hu : 0 ≤ u) : (1 + u) ^ m ≤ 2 ^ m * (1 + u ^ m) := by
  rcases le_or_gt u 1 with h | h
  · calc (1 + u) ^ m ≤ 2 ^ m := pow_le_pow_left₀ (by linarith) (by linarith) m
      _ ≤ 2 ^ m * (1 + u ^ m) := by
        have : 0 ≤ u ^ m := by positivity
        nlinarith [pow_pos (show (0 : ℝ) < 2 by norm_num) m]
  · calc (1 + u) ^ m ≤ (2 * u) ^ m := pow_le_pow_left₀ (by linarith) (by linarith) m
      _ = 2 ^ m * u ^ m := mul_pow _ _ _
      _ ≤ 2 ^ m * (1 + u ^ m) := by
        have : (0 : ℝ) ≤ 2 ^ m := by positivity
        nlinarith

/-- Monomials times `(1 + u)^m` stay bounded on `δ ≤ |a| ≤ A`. -/
theorem gauss_mono_bound (k l m : ℕ) {δ A : ℝ} (hδ : 0 < δ) :
    ∃ C, ∀ a u : ℝ, 0 ≤ u → δ ≤ |a| → |a| ≤ A →
      |a| ^ k * u ^ l * exp (-(a * u) ^ 2 / 4) * (1 + u) ^ m ≤ C := by
  obtain ⟨C1, h1⟩ := gauss_poly_bound k l (A := A) hδ
  obtain ⟨C2, h2⟩ := gauss_poly_bound k (l + m) (A := A) hδ
  refine ⟨2 ^ m * (C1 + C2), fun a u hu ha hA => ?_⟩
  have hX : 0 ≤ |a| ^ k * u ^ l * exp (-(a * u) ^ 2 / 4) := by positivity
  calc |a| ^ k * u ^ l * exp (-(a * u) ^ 2 / 4) * (1 + u) ^ m
      ≤ |a| ^ k * u ^ l * exp (-(a * u) ^ 2 / 4) * (2 ^ m * (1 + u ^ m)) := by
        gcongr; exact one_add_pow_le m hu
    _ = 2 ^ m * (|a| ^ k * u ^ l * exp (-(a * u) ^ 2 / 4) +
          |a| ^ k * u ^ (l + m) * exp (-(a * u) ^ 2 / 4)) := by ring
    _ ≤ 2 ^ m * (C1 + C2) := by
        gcongr
        · exact h1 a u hu ha hA
        · exact h2 a u hu ha hA

/-! ### The one-dimensional profiles -/

/-- `|Γ₁|, |∂Γ₁|, |∂²Γ₁| ≤ C (1 + τ^{-1/2})³`. -/
theorem heat1_family_bound :
    ∃ C, ∀ a τ : ℝ, 0 < τ →
      |heat1 a τ| ≤ C * (1 + (√τ)⁻¹) ^ 3 ∧ |heat1' a τ| ≤ C * (1 + (√τ)⁻¹) ^ 3 ∧
      |heat1'' a τ| ≤ C * (1 + (√τ)⁻¹) ^ 3 := by
  set c : ℝ := (2 * √π)⁻¹ with hc
  have hc0 : 0 ≤ c := by positivity
  refine ⟨40 * c, fun a τ hτ => ?_⟩
  set u := (√τ)⁻¹ with hu
  have hu0 : 0 ≤ u := by positivity
  set e := exp (-(a * u) ^ 2 / 4) with he
  have he0 : 0 ≤ e := (exp_pos _).le
  have he1 : e ≤ 1 := exp_le_one_iff.mpr (by nlinarith [sq_nonneg (a * u)])
  have hτu : τ⁻¹ = u ^ 2 := tau_inv_eq_u τ hτ
  have hH : heat1 a τ = c * u * e := heat1_eq_u a hτ
  have B1 : |a| * u * e ≤ 5 := by
    have := gauss_poly_bound_all 1 a u hu0; norm_num at this; simpa [he] using this
  have B2 : (a * u) ^ 2 * e ≤ 33 := by
    have := gauss_poly_bound_all 2 a u hu0; norm_num at this
    rw [← he] at this; rw [mul_pow]; exact this
  have hpow : ∀ n ≤ 3, u ^ n ≤ (1 + u) ^ 3 := by
    intro n hn
    calc u ^ n ≤ (1 + u) ^ n := pow_le_pow_left₀ hu0 (by linarith) n
      _ ≤ (1 + u) ^ 3 := pow_le_pow_right₀ (by linarith) hn
  have hP : 0 ≤ (1 + u) ^ 3 := by positivity
  have h1 := hpow 1 (by norm_num); rw [pow_one] at h1
  have h2 := hpow 2 (by norm_num)
  have h3 := hpow 3 le_rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hH, abs_of_nonneg (by positivity)]
    have : c * u * e ≤ c * (1 + u) ^ 3 := by
      calc c * u * e ≤ c * u * 1 := by gcongr
        _ ≤ c * (1 + u) ^ 3 := by rw [mul_one]; gcongr
    nlinarith
  · have : heat1' a τ = -(c / 2) * u ^ 2 * (a * u * e) := by
      unfold heat1'; rw [hH, div_eq_mul_inv a, mul_inv, hτu]; ring
    have habs : |heat1' a τ| = c / 2 * u ^ 2 * (|a| * u * e) := by
      rw [this, abs_mul, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ c / 2),
        abs_of_nonneg (by positivity : 0 ≤ u ^ 2), abs_of_nonneg he0, abs_of_nonneg hu0]
    rw [habs]
    have hX : 0 ≤ |a| * u * e := by positivity
    calc c / 2 * u ^ 2 * (|a| * u * e) ≤ c / 2 * (1 + u) ^ 3 * 5 := by gcongr
      _ ≤ 40 * c * (1 + u) ^ 3 := by nlinarith
  · have : heat1'' a τ = c * u ^ 3 * ((a * u) ^ 2 * e / 4 - e / 2) := by
      unfold heat1''; rw [hH]
      have h := hτu
      rw [show (2 * τ)⁻¹ = τ⁻¹ / 2 by rw [mul_inv]; ring,
        show a ^ 2 / (4 * τ ^ 2) = a ^ 2 * (τ⁻¹) ^ 2 / 4 by rw [inv_pow]; ring, h]
      ring
    rw [this, abs_mul, abs_of_nonneg (by positivity : 0 ≤ c * u ^ 3)]
    have hq : |(a * u) ^ 2 * e / 4 - e / 2| ≤ 9 := by
      have : 0 ≤ (a * u) ^ 2 * e := by positivity
      rw [abs_le]; constructor <;> nlinarith
    calc c * u ^ 3 * |(a * u) ^ 2 * e / 4 - e / 2| ≤ c * (1 + u) ^ 3 * 9 := by
          gcongr
      _ ≤ 40 * c * (1 + u) ^ 3 := by nlinarith

/-! ### The boundary profile away from the face -/

lemma heat1_neg_eq_u (a : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    heat1 (-a) τ = (2 * √π)⁻¹ * (√τ)⁻¹ * exp (-(a * (√τ)⁻¹) ^ 2 / 4) := by
  rw [heat1_eq_u (-a) hτ, neg_mul, neg_sq]

/-- The boundary profile and its first two derivatives, times any power `(1 + τ^{-1/2})^m`, are
bounded on `δ ≤ |a| ≤ A`, uniformly in `τ > 0`. -/
theorem bdryKr_family_bound (m : ℕ) {δ A : ℝ} (hδ : 0 < δ) :
    ∃ C, ∀ a τ : ℝ, 0 < τ → δ ≤ |a| → |a| ≤ A →
      |bdryKr a τ| * (1 + (√τ)⁻¹) ^ m ≤ C ∧ |bdryKr' a τ| * (1 + (√τ)⁻¹) ^ m ≤ C ∧
      |bdryKr'' a τ| * (1 + (√τ)⁻¹) ^ m ≤ C := by
  obtain ⟨C13, h13⟩ := gauss_mono_bound 1 3 m (A := A) hδ
  obtain ⟨C03, h03⟩ := gauss_mono_bound 0 3 m (A := A) hδ
  obtain ⟨C25, h25⟩ := gauss_mono_bound 2 5 m (A := A) hδ
  obtain ⟨C37, h37⟩ := gauss_mono_bound 3 7 m (A := A) hδ
  obtain ⟨C15, h15⟩ := gauss_mono_bound 1 5 m (A := A) hδ
  set c : ℝ := (2 * √π)⁻¹ with hc
  have hc0 : 0 ≤ c := by positivity
  refine ⟨c * (C13 + (C03 + C25 / 2) + (C37 / 4 + 3 / 2 * C15)), fun a τ hτ ha hA => ?_⟩
  set u := (√τ)⁻¹ with hu
  have hu0 : 0 ≤ u := by positivity
  set e := exp (-(a * u) ^ 2 / 4) with he
  have he0 : 0 ≤ e := (exp_pos _).le
  have hτu : τ⁻¹ = u ^ 2 := tau_inv_eq_u τ hτ
  have hH : heat1 (-a) τ = c * u * e := heat1_neg_eq_u a hτ
  have hP : 0 ≤ (1 + u) ^ m := by positivity
  have m13 := h13 a u hu0 ha hA
  have m03 := h03 a u hu0 ha hA
  have m25 := h25 a u hu0 ha hA
  have m37 := h37 a u hu0 ha hA
  have m15 := h15 a u hu0 ha hA
  rw [← he] at m13 m03 m25 m37 m15
  simp only [pow_zero, one_mul] at m03
  have n13 : 0 ≤ |a| ^ 1 * u ^ 3 * e * (1 + u) ^ m := by positivity
  have n03 : 0 ≤ u ^ 3 * e * (1 + u) ^ m := by positivity
  have n25 : 0 ≤ |a| ^ 2 * u ^ 5 * e * (1 + u) ^ m := by positivity
  have n37 : 0 ≤ |a| ^ 3 * u ^ 7 * e * (1 + u) ^ m := by positivity
  have n15 : 0 ≤ |a| ^ 1 * u ^ 5 * e * (1 + u) ^ m := by positivity
  have hcC13 : c * (|a| ^ 1 * u ^ 3 * e * (1 + u) ^ m) ≤ c * C13 := by gcongr
  have hcC03 : c * (u ^ 3 * e * (1 + u) ^ m) ≤ c * C03 := by gcongr
  have hcC25 : c * (|a| ^ 2 * u ^ 5 * e * (1 + u) ^ m) ≤ c * C25 := by gcongr
  have hcC37 : c * (|a| ^ 3 * u ^ 7 * e * (1 + u) ^ m) ≤ c * C37 := by gcongr
  have hcC15 : c * (|a| ^ 1 * u ^ 5 * e * (1 + u) ^ m) ≤ c * C15 := by gcongr
  have cC13 : 0 ≤ c * C13 := le_trans (by positivity) hcC13
  have cC03 : 0 ≤ c * C03 := le_trans (by positivity) hcC03
  have cC25 : 0 ≤ c * C25 := le_trans (by positivity) hcC25
  have cC37 : 0 ≤ c * C37 := le_trans (by positivity) hcC37
  have cC15 : 0 ≤ c * C15 := le_trans (by positivity) hcC15
  refine ⟨?_, ?_, ?_⟩
  · have : bdryKr a τ = -(c * (a * u ^ 3 * e)) := by
      unfold bdryKr bdryK; rw [hH, hτu]; ring
    rw [this, abs_neg, abs_mul, abs_of_nonneg hc0, abs_mul, abs_mul, abs_of_nonneg he0,
      abs_of_nonneg (by positivity : 0 ≤ u ^ 3)]
    have : c * (|a| * u ^ 3 * e) * (1 + u) ^ m = c * (|a| ^ 1 * u ^ 3 * e * (1 + u) ^ m) := by ring
    rw [this]; nlinarith
  · have : bdryKr' a τ = -(c * (u ^ 3 * e) - c * (a ^ 2 * u ^ 5 * e) / 2) := by
      unfold bdryKr'; rw [hH, show (-a) ^ 2 / (2 * τ) = a ^ 2 * τ⁻¹ / 2 by ring, hτu]
      ring
    rw [this, abs_neg]
    have h1 : |c * (u ^ 3 * e) - c * (a ^ 2 * u ^ 5 * e) / 2| ≤
        c * (u ^ 3 * e) + c * (|a| ^ 2 * u ^ 5 * e) / 2 := by
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (by positivity), abs_div, abs_mul, abs_of_nonneg hc0, abs_mul, abs_mul,
        abs_of_nonneg he0, abs_of_nonneg (by positivity : 0 ≤ u ^ 5), abs_pow, abs_two]
    calc |c * (u ^ 3 * e) - c * (a ^ 2 * u ^ 5 * e) / 2| * (1 + u) ^ m
        ≤ (c * (u ^ 3 * e) + c * (|a| ^ 2 * u ^ 5 * e) / 2) * (1 + u) ^ m := by gcongr
      _ = c * (u ^ 3 * e * (1 + u) ^ m) + c * (|a| ^ 2 * u ^ 5 * e * (1 + u) ^ m) / 2 := by ring
      _ ≤ _ := by nlinarith
  · have : bdryKr'' a τ = -(c * (a ^ 3 * u ^ 7 * e) / 4 - 3 / 2 * (c * (a * u ^ 5 * e))) := by
      unfold bdryKr''
      rw [hH, show (τ ^ 2)⁻¹ = τ⁻¹ ^ 2 by rw [inv_pow], show (2 * τ)⁻¹ = τ⁻¹ / 2 by rw [mul_inv]; ring,
        show (-a) ^ 2 / (4 * τ ^ 2) = a ^ 2 * τ⁻¹ ^ 2 / 4 by ring, hτu]
      ring
    rw [this, abs_neg]
    have h1 : |c * (a ^ 3 * u ^ 7 * e) / 4 - 3 / 2 * (c * (a * u ^ 5 * e))| ≤
        c * (|a| ^ 3 * u ^ 7 * e) / 4 + 3 / 2 * (c * (|a| ^ 1 * u ^ 5 * e)) := by
      refine (abs_sub _ _).trans ?_
      rw [abs_div, abs_mul, abs_of_nonneg hc0, abs_mul, abs_mul, abs_of_nonneg he0,
        abs_of_nonneg (by positivity : 0 ≤ u ^ 7), abs_pow, abs_of_pos (by norm_num : (0:ℝ) < 4),
        abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 3 / 2), abs_mul, abs_of_nonneg hc0, abs_mul,
        abs_mul, abs_of_nonneg he0, abs_of_nonneg (by positivity : 0 ≤ u ^ 5), pow_one]
    calc |c * (a ^ 3 * u ^ 7 * e) / 4 - 3 / 2 * (c * (a * u ^ 5 * e))| * (1 + u) ^ m
        ≤ (c * (|a| ^ 3 * u ^ 7 * e) / 4 + 3 / 2 * (c * (|a| ^ 1 * u ^ 5 * e))) * (1 + u) ^ m := by
          gcongr
      _ = c * (|a| ^ 3 * u ^ 7 * e * (1 + u) ^ m) / 4 +
          3 / 2 * (c * (|a| ^ 1 * u ^ 5 * e * (1 + u) ^ m)) := by ring
      _ ≤ _ := by nlinarith

/-! ### Products -/

/-- The three profile families of `Kᵢ`: the profiles, their first and their second derivatives. -/
noncomputable def kerFam (i : Fin d) : Fin 3 → Fin d → ℝ → ℝ → ℝ
  | 0 => kerProf i
  | 1 => kerProf' i
  | 2 => kerProf'' i

/-- **Uniform kernel bound.** Every product `∏ⱼ fⱼ(zⱼ, τ)` with `fⱼ` taken from the profile families
of `Kᵢ` (so `Kᵢ` itself, its space derivatives up to order two and the summands of its time
derivative) is bounded uniformly in `τ > 0` and in the coordinates `zⱼ`, `j ≠ i`, as long as
`δ ≤ |zᵢ| ≤ A`. -/
theorem kerFam_prod_bound (i : Fin d) {δ A : ℝ} (hδ : 0 < δ) :
    ∃ C, ∀ (σ : Fin d → Fin 3) (z : Fin d → ℝ) (τ : ℝ), 0 < τ → δ ≤ |z i| → |z i| ≤ A →
      |∏ j, kerFam i (σ j) j (z j) τ| ≤ C := by
  classical
  obtain ⟨Ch, hCh⟩ := heat1_family_bound
  obtain ⟨Cb, hCb⟩ := bdryKr_family_bound (3 * (d - 1)) (A := A) hδ
  refine ⟨|Ch| ^ (d - 1) * Cb, fun σ z τ hτ hz hzA => ?_⟩
  set u := (√τ)⁻¹
  have hu0 : 0 ≤ u := by positivity
  -- the factor `i`
  have hi : |kerFam i (σ i) i (z i) τ| * (1 + u) ^ (3 * (d - 1)) ≤ Cb := by
    obtain ⟨b0, b1, b2⟩ := hCb (z i) τ hτ hz hzA
    match h : σ i with
    | 0 => simpa [kerFam, kerProf] using b0
    | 1 => simpa [kerFam, kerProf'] using b1
    | 2 => simpa [kerFam, kerProf''] using b2
  -- the other factors
  have hj : ∀ j ∈ univ.erase i, |kerFam i (σ j) j (z j) τ| ≤ |Ch| * (1 + u) ^ 3 := by
    intro j hj
    have hji := Finset.ne_of_mem_erase hj
    obtain ⟨b0, b1, b2⟩ := hCh (z j) τ hτ
    have hle : Ch * (1 + u) ^ 3 ≤ |Ch| * (1 + u) ^ 3 := by
      gcongr; exact le_abs_self Ch
    match h : σ j with
    | 0 => simpa [kerFam, kerProf, Function.update_of_ne hji] using b0.trans hle
    | 1 => simpa [kerFam, kerProf', Function.update_of_ne hji] using b1.trans hle
    | 2 => simpa [kerFam, kerProf'', Function.update_of_ne hji] using b2.trans hle
  have hprod : ∏ j ∈ univ.erase i, |kerFam i (σ j) j (z j) τ| ≤
      (|Ch| * (1 + u) ^ 3) ^ (d - 1) := by
    calc ∏ j ∈ univ.erase i, |kerFam i (σ j) j (z j) τ|
        ≤ ∏ j ∈ univ.erase i, |Ch| * (1 + u) ^ 3 :=
          Finset.prod_le_prod₀ (fun j _ => abs_nonneg _) hj
      _ = (|Ch| * (1 + u) ^ 3) ^ (d - 1) := by
          rw [Finset.prod_const, Finset.card_erase_of_mem (mem_univ i), Finset.card_univ,
            Fintype.card_fin]
  rw [← Finset.mul_prod_erase univ _ (mem_univ i), abs_mul, Finset.abs_prod]
  have hF : 0 ≤ |kerFam i (σ i) i (z i) τ| := abs_nonneg _
  calc |kerFam i (σ i) i (z i) τ| * ∏ j ∈ univ.erase i, |kerFam i (σ j) j (z j) τ|
      ≤ |kerFam i (σ i) i (z i) τ| * (|Ch| * (1 + u) ^ 3) ^ (d - 1) := by gcongr
    _ = |Ch| ^ (d - 1) * (|kerFam i (σ i) i (z i) τ| * (1 + u) ^ (3 * (d - 1))) := by
        rw [mul_pow, ← pow_mul]; ring
    _ ≤ |Ch| ^ (d - 1) * Cb := by gcongr

/-! ### Derivatives of the kernel as profile products -/

lemma kerFam_space (i : Fin d) (n : Fin 3) (hn : n ≠ 2) (j : Fin d) (a τ : ℝ) :
    HasDerivAt (fun a => kerFam i n j a τ) (kerFam i (n + 1) j a τ) a := by
  fin_cases n
  · exact kerProf_space i j a τ
  · exact kerProf'_space i j a τ
  · exact absurd rfl hn

/-- A partial derivative of a profile product (shifted by `y`) moves the differentiated factor one
step up its family. -/
theorem pderiv_kerFam_prod (i : Fin d) (σ : Fin d → Fin 3) (hσ : ∀ j, σ j ≠ 2) (y : Fin d → ℝ)
    (τ : ℝ) (k : Fin d) :
    pderiv k (fun x => ∏ j, kerFam i (σ j) j (x j - y j) τ) =
      fun x => ∏ j, kerFam i (Function.update σ k (σ k + 1) j) j (x j - y j) τ := by
  classical
  have hG : ∀ j a, HasDerivAt (fun a => kerFam i (σ j) j (a - y j) τ)
      (kerFam i (σ j + 1) j (a - y j) τ) a :=
    fun j a => (kerFam_space i (σ j) (hσ j) j (a - y j) τ).comp_sub_const a (y j)
  rw [pderiv_prod (fun j a => kerFam i (σ j) j (a - y j) τ)
    (fun j a => kerFam i (σ j + 1) j (a - y j) τ) hG k]
  funext x
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hjk : j = k
  · subst hjk; simp
  · simp [Function.update_of_ne hjk]

/-- `Kᵢ(x - y, τ)` as a profile product. -/
lemma kerD_eq_kerFam (i : Fin d) (x y : Fin d → ℝ) (τ : ℝ) :
    kerD i (x - y) τ = ∏ j, kerFam i ((fun _ => (0 : Fin 3)) j) j (x j - y j) τ := by
  simp [kerD, kerFam]

/-- The time derivative of `Kᵢ(z, ·)` at `τ > 0` as a sum of profile products. -/
theorem hasDerivAt_kerD_time (i : Fin d) (z : Fin d → ℝ) {τ : ℝ} (hτ : 0 < τ) :
    HasDerivAt (fun τ => kerD i z τ)
      (∑ k, ∏ j, kerFam i (Function.update (fun _ => (0 : Fin 3)) k 2 j) j (z j) τ) τ := by
  classical
  have h := HasDerivAt.fun_finsetProd (u := univ) (x := τ) (f := fun j τ => kerProf i j (z j) τ)
    (f' := fun j => kerProf'' i j (z j) τ) fun j _ => kerProf_time i j (z j) hτ
  refine h.congr_deriv ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_prod_erase univ _ (mem_univ k), smul_eq_mul, mul_comm]
  congr 1
  · simp [kerFam]
  · refine Finset.prod_congr rfl fun j hj => ?_
    simp [kerFam, Function.update_of_ne (Finset.ne_of_mem_erase hj)]

end MathlibExt.GameTheory.MFGUniqueness
