/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The exponent choice of the q step (magnetic Theorem A), as a statement about real numbers

Frozen statement `ms9/qexp/STATEMENT_DRAFT.md` (frozen by the q-step owner, 2026-12-26 11:09Z), from
`ms9/Q_EXPONENTS.md` (rows 1a–8, threshold `λ₀ = T⁻¹`) and the fixes of `ms9/REVIEW_Q_EXPONENTS.md`.

With `L = T^{1/γ₂}/κ` (so `T = (κL)^{γ₂}`, `δ = e^{-L}`) and the prefactor exponent `E = n(bq + εZ)`
(A2's export degree `n`), `qExponents_choice` picks `γ₂ ∈ (0,1)`, `εZ, bq > 0` and rates `cη,
cβ > 0`
with `3 bq < min (2cη) (cβ − 2bq)` (habQRate's hypothesis), such that for every `T ≥ 1`
* every row of the per-frame q bound, times `T^E`, sums to at most `C₀ T^{-cη}`, and
* every bad-frame mass sums to at most `C₀ T^{-cβ}`.

The choice (all explicit): `c' = min(cq, r, 1)/2`, `cη = c'/2`, `εZ = c'/(4(n+1))`,
`cβ = min(min 1 (r/4)) (min (cq/2) (min (2εZ) c₁))`, `bq = min(min (1/4) (cη/3)) (min (cβ/6) εZ)`,
`γ₂ = min (1/2) (q_min/3)` with `q_min` the least `L`-exponent of the rows. Then `E ≤ c'/2`,
every `L`-row has `T`-exponent `≤ 5/4 − 3 < −cη`, and the logarithms are absorbed by `log T ≤ T − 1`
and `log T ≤ T^ε/ε`.
-/

@[expose] public section

noncomputable section

open Real

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticQExponents3D

/-- `L^{-q} = κ^q T^{-q/γ}` for `L = T^{1/γ}/κ`. -/
lemma qL_rpow {T κ : ℝ} (hT : 0 ≤ T) (hκ : 0 < κ) (q γ : ℝ) :
    (T ^ (1 / γ) / κ) ^ (-q) = κ ^ q * T ^ (-(q / γ)) := by
  rw [div_rpow (rpow_nonneg hT _) hκ.le, ← rpow_mul hT, rpow_neg hκ.le]
  have e : 1 / γ * -q = -(q / γ) := by ring
  rw [e, div_inv_eq_mul, mul_comm]

/-- One `L`-row: `T^p L^{-q} ≤ κ^q T^{-c}` when `p − q/γ ≤ −c`. -/
lemma rowL {T κ p q γ c : ℝ} (hT : 1 ≤ T) (hκ : 0 < κ) (h : p - q / γ ≤ -c) :
    T ^ p * (T ^ (1 / γ) / κ) ^ (-q) ≤ κ ^ q * T ^ (-c) := by
  have hT0 : 0 < T := by linarith
  rw [qL_rpow hT0.le hκ, mul_left_comm, ← rpow_add hT0]
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hT (by linarith))
    (rpow_nonneg hκ.le _)

/-- One `T`-row: `T^E T^x ≤ T^{-c}` when `E + x ≤ −c`. -/
lemma rowT {T E x c : ℝ} (hT : 1 ≤ T) (h : E + x ≤ -c) : T ^ E * T ^ x ≤ T ^ (-c) := by
  rw [← rpow_add (by linarith)]
  exact rpow_le_rpow_of_exponent_le hT h

lemma rpow_le_of_le_neg {T x c : ℝ} (hT : 1 ≤ T) (h : c ≤ x) : T ^ (-x) ≤ T ^ (-c) :=
  rpow_le_rpow_of_exponent_le hT (by linarith)

/-- The data row: `T^E T^{N1} e^{-L + 4T} ≤ e^{κ(m+4)²/4} T^{-c}`, `m = E + N1 + c`, when
`T^{1/γ} ≥ T²` (`γ ≤ 1/2`). -/
lemma row_data {T κ γ E N1 c : ℝ} (hT : 1 ≤ T) (hκ : 0 < κ) (hγ : 0 < γ) (hγ2 : γ ≤ 1 / 2)
    (hm : 0 ≤ E + N1 + c) :
    T ^ E * (T ^ N1 * exp (-(T ^ (1 / γ) / κ) + 4 * T)) ≤
      exp (κ * (E + N1 + c + 4) ^ 2 / 4) * T ^ (-c) := by
  have hT0 : 0 < T := by linarith
  set m := E + N1 + c with hmd
  have h1 : T ^ E * T ^ N1 = T ^ m * T ^ (-c) := by
    rw [← rpow_add hT0, ← rpow_add hT0, hmd]; ring_nf
  have h2 : T ^ m ≤ exp (m * T) := by
    rw [rpow_def_of_pos hT0]
    apply exp_le_exp.mpr
    have := log_le_sub_one_of_pos hT0
    have hl : 0 ≤ log T := log_nonneg hT
    nlinarith
  have h3 : T ^ (2 : ℝ) ≤ T ^ (1 / γ) := by
    apply rpow_le_rpow_of_exponent_le hT
    rw [le_div_iff₀ hγ]; linarith
  have h4 : T ^ (2 : ℝ) = T ^ 2 := by norm_cast
  have h5 : -(T ^ (1 / γ) / κ) ≤ -(T ^ 2 / κ) := by
    rw [neg_le_neg_iff, ← h4]
    exact div_le_div_of_nonneg_right h3 hκ.le
  have h6 : m * T + (-(T ^ (1 / γ) / κ) + 4 * T) ≤ κ * (m + 4) ^ 2 / 4 := by
    have e : (m + 4) * T - T ^ 2 / κ = κ * (m + 4) ^ 2 / 4 - (T - κ * (m + 4) / 2) ^ 2 / κ := by
      field_simp; ring
    have : 0 ≤ (T - κ * (m + 4) / 2) ^ 2 / κ := by positivity
    nlinarith
  calc T ^ E * (T ^ N1 * exp (-(T ^ (1 / γ) / κ) + 4 * T))
      = T ^ m * exp (-(T ^ (1 / γ) / κ) + 4 * T) * T ^ (-c) := by rw [← mul_assoc, h1]; ring
    _ ≤ exp (m * T) * exp (-(T ^ (1 / γ) / κ) + 4 * T) * T ^ (-c) := by gcongr
    _ = exp (m * T + (-(T ^ (1 / γ) / κ) + 4 * T)) * T ^ (-c) := by rw [← exp_add]
    _ ≤ exp (κ * (m + 4) ^ 2 / 4) * T ^ (-c) :=
        mul_le_mul_of_nonneg_right (exp_le_exp.mpr h6) (rpow_nonneg hT0.le _)

/-- `(1 + log T)^{1/3} ≤ T^{1/3}` for `T ≥ 1`. -/
lemma one_add_log_rpow_le {T : ℝ} (hT : 1 ≤ T) :
    (1 + log T) ^ (1 / 3 : ℝ) ≤ T ^ (1 / 3 : ℝ) := by
  have hT0 : 0 < T := by linarith
  have := log_le_sub_one_of_pos hT0
  exact rpow_le_rpow (by linarith [log_nonneg hT]) (by linarith) (by norm_num)

/-- `(1 + log T)^{1/3} ≤ (1 + 1/ε)^{1/3} T^{ε/3}` for `T ≥ 1`, `ε > 0`. -/
lemma one_add_log_rpow_le' {T ε : ℝ} (hT : 1 ≤ T) (hε : 0 < ε) :
    (1 + log T) ^ (1 / 3 : ℝ) ≤ (1 + 1 / ε) ^ (1 / 3 : ℝ) * T ^ (ε / 3) := by
  have hT0 : 0 < T := by linarith
  have h1 := log_le_rpow_div hT0.le hε
  have h2 : 1 ≤ T ^ ε := one_le_rpow hT hε.le
  have h3 : 1 + log T ≤ (1 + 1 / ε) * T ^ ε := by
    have : T ^ ε / ε = 1 / ε * T ^ ε := by ring
    nlinarith [one_div_pos.mpr hε]
  calc (1 + log T) ^ (1 / 3 : ℝ) ≤ ((1 + 1 / ε) * T ^ ε) ^ (1 / 3 : ℝ) :=
        rpow_le_rpow (by linarith [log_nonneg hT]) h3 (by norm_num)
    _ = (1 + 1 / ε) ^ (1 / 3 : ℝ) * T ^ (ε / 3) := by
        rw [mul_rpow (by positivity) (rpow_nonneg hT0.le _), ← rpow_mul hT0.le]
        ring_nf

/-- **The exponent choice of the q step** (frozen statement, `ms9/qexp/STATEMENT_DRAFT.md`). -/
theorem qExponents_choice (a θ θ' u₁ u₂ r cq c₁ N1 κ : ℝ) (n : ℕ) (ha : 0 < a) (hθ : 0 < θ)
    (hθ' : 0 < θ') (hu₁ : 0 < u₁) (hu₂ : 0 < u₂) (hr : 0 < r) (hr1 : r < 1) (hcq : 0 < cq)
    (hc₁ : 0 < c₁) (hN1 : 0 ≤ N1) (hκ : 0 < κ) :
    ∃ γ₂ εZ bq cη cβ C₀ : ℝ, 0 < γ₂ ∧ γ₂ < 1 ∧ 0 < εZ ∧ 0 < bq ∧ 0 < cη ∧ 0 < cβ ∧ 0 ≤ C₀ ∧
      3 * bq < min (2 * cη) (cβ - 2 * bq) ∧
      ∀ T : ℝ, 1 ≤ T →
        let L := T ^ (1 / γ₂) / κ
        let E := (n : ℝ) * (bq + εZ)
        T ^ E * (T ^ bq * L ^ (-(2 * a / 3)) + T ^ (1 / 2 : ℝ) * L ^ (-(a / 2)) + T * L ^ (-a)
          + T ^ (1 / 2 : ℝ) * L ^ (-(a * θ)) + T ^ (1 - r) * L ^ (-(a * θ * u₁)) + L ^ (-(a * θ))
          + T ^ (1 / 2 : ℝ) * (L ^ (-(a * θ * u₂)) + T ^ (-r) * L ^ (-(a * θ')) + T ^ (-1 : ℝ))
          + T ^ (-(cq / 2)) + T ^ (-(r / 2))
          + T ^ N1 * Real.exp (-L + 4 * T)) ≤ C₀ * T ^ (-cη) ∧
        T * L ^ (-a) + (1 + Real.log T) ^ (1 / 3 : ℝ) * T ^ (1 - r) * L ^ (-(a * θ'))
          + T ^ (-(cq / 2)) + (1 + Real.log T) ^ (1 / 3 : ℝ) * T ^ (-(r / 2))
          + T ^ (-(2 * εZ)) + T ^ (-c₁) ≤ C₀ * T ^ (-cβ) := by
  -- the rates
  set c' := min (min cq r) 1 / 2 with hc'
  have hc'0 : 0 < c' := by rw [hc']; positivity
  have hc'q : c' ≤ cq / 2 := by
    rw [hc']; have := min_le_left (min cq r) 1; have := min_le_left cq r; linarith
  have hc'r : c' ≤ r / 2 := by
    rw [hc']; have := min_le_left (min cq r) 1; have := min_le_right cq r; linarith
  have hc'1 : c' ≤ 1 / 2 := by rw [hc']; have := min_le_right (min cq r) 1; linarith
  set cη := c' / 2 with hcη
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  set εZ := c' / (4 * ((n : ℝ) + 1)) with hεZ
  have hεZ0 : 0 < εZ := by positivity
  set cβ := min (min 1 (r / 4)) (min (cq / 2) (min (2 * εZ) c₁)) with hcβ
  have hcβ0 : 0 < cβ := by rw [hcβ]; positivity
  have hcβ1 : cβ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hcβr : cβ ≤ r / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hcβq : cβ ≤ cq / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hcβZ : cβ ≤ 2 * εZ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hcβc : cβ ≤ c₁ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  set bq := min (min (1 / 4) (cη / 3)) (min (cβ / 6) εZ) with hbq
  have hbq0 : 0 < bq := by rw [hbq]; positivity
  have hbq4 : bq ≤ 1 / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hbqη : bq ≤ cη / 3 := (min_le_left _ _).trans (min_le_right _ _)
  have hbqβ : bq ≤ cβ / 6 := (min_le_right _ _).trans (min_le_left _ _)
  have hbqZ : bq ≤ εZ := (min_le_right _ _).trans (min_le_right _ _)
  set E := (n : ℝ) * (bq + εZ) with hE
  have hE0 : 0 ≤ E := by rw [hE]; positivity
  have hEc : E ≤ c' / 2 := by
    have h1 : E ≤ (n : ℝ) * (2 * εZ) := by rw [hE]; gcongr; linarith
    have h2 : (n : ℝ) * (2 * εZ) = c' / 2 * ((n : ℝ) / ((n : ℝ) + 1)) := by
      rw [hεZ]; field_simp; ring
    have h3 : (n : ℝ) / ((n : ℝ) + 1) ≤ 1 := by rw [div_le_one hn1]; linarith
    have h4 : c' / 2 * ((n : ℝ) / ((n : ℝ) + 1)) ≤ c' / 2 * 1 :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    linarith
  -- the L-exponents
  set qm := min (min (min (2 * a / 3) (a / 2)) (min a (a * θ)))
    (min (min (a * θ * u₁) (a * θ * u₂)) (a * θ')) with hqm
  have hqm0 : 0 < qm := by rw [hqm]; positivity
  set γ₂ := min (1 / 2) (qm / 3) with hγ₂
  have hγ0 : 0 < γ₂ := by rw [hγ₂]; positivity
  have hγh : γ₂ ≤ 1 / 2 := min_le_left _ _
  have hγq : γ₂ ≤ qm / 3 := min_le_right _ _
  have hq3 : ∀ q, qm ≤ q → 3 ≤ q / γ₂ := fun q hq => by
    rw [le_div_iff₀ hγ0]; linarith
  have q1 : 3 ≤ (2 * a / 3) / γ₂ := hq3 _ <|
    (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have q2 : 3 ≤ (a / 2) / γ₂ := hq3 _ <|
    (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have q3 : 3 ≤ a / γ₂ := hq3 _ <|
    (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have q4 : 3 ≤ (a * θ) / γ₂ := hq3 _ <|
    (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have q5 : 3 ≤ (a * θ * u₁) / γ₂ := hq3 _ <|
    (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have q6 : 3 ≤ (a * θ * u₂) / γ₂ := hq3 _ <|
    (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have q7 : 3 ≤ (a * θ') / γ₂ := hq3 _ <|
    (min_le_right _ _).trans (min_le_right _ _)
  -- the constants
  set Cd := exp (κ * (E + N1 + cη + 4) ^ 2 / 4) with hCd
  set ε := 3 * r / 4 with hε
  have hε0 : 0 < ε := by rw [hε]; positivity
  set Cl := (1 + 1 / ε) ^ (1 / 3 : ℝ) with hCl
  have hCl0 : 0 ≤ Cl := by rw [hCl]; positivity
  set C₀ := κ ^ (2 * a / 3) + κ ^ (a / 2) + κ ^ a + κ ^ (a * θ) + κ ^ (a * θ * u₁) + κ ^ (a * θ)
    + κ ^ (a * θ * u₂) + κ ^ (a * θ') + 1 + 1 + 1 + Cd + Cl + 1 + 1 + 1 with hC₀
  have hk : ∀ x : ℝ, 0 ≤ κ ^ x := fun x => rpow_nonneg hκ.le x
  have hCd0 : 0 ≤ Cd := (exp_pos _).le
  refine ⟨γ₂, εZ, bq, cη, cβ, C₀, hγ0, by linarith, hεZ0, hbq0, by positivity, hcβ0,
    by rw [hC₀]; positivity, lt_min (by linarith) (by linarith), fun T hT => ?_⟩
  have hT0 : 0 < T := by linarith
  have hTc : ∀ x : ℝ, 0 ≤ T ^ x := fun x => rpow_nonneg hT0.le x
  intro L E'
  have hE' : E' = E := rfl
  rw [hE']
  -- combine T^E with T^p
  have comb : ∀ p X : ℝ, T ^ E * (T ^ p * X) = T ^ (E + p) * X := fun p X => by
    rw [← mul_assoc, ← rpow_add hT0]
  have hηT : ∀ x, x ≤ -cη → T ^ x ≤ T ^ (-cη) := fun x hx => rpow_le_rpow_of_exponent_le hT hx
  -- the η rows
  have r1 : T ^ E * (T ^ bq * L ^ (-(2 * a / 3))) ≤ κ ^ (2 * a / 3) * T ^ (-cη) := by
    rw [comb]; exact rowL hT hκ (by linarith)
  have r2 : T ^ E * (T ^ (1 / 2 : ℝ) * L ^ (-(a / 2))) ≤ κ ^ (a / 2) * T ^ (-cη) := by
    rw [comb]; exact rowL hT hκ (by linarith)
  have r3 : T ^ E * (T * L ^ (-a)) ≤ κ ^ a * T ^ (-cη) := by
    have : T * L ^ (-a) = T ^ (1 : ℝ) * L ^ (-a) := by rw [rpow_one]
    rw [this, comb]; exact rowL hT hκ (by linarith)
  have r4 : T ^ E * (T ^ (1 / 2 : ℝ) * L ^ (-(a * θ))) ≤ κ ^ (a * θ) * T ^ (-cη) := by
    rw [comb]; exact rowL hT hκ (by linarith)
  have r5 : T ^ E * (T ^ (1 - r) * L ^ (-(a * θ * u₁))) ≤ κ ^ (a * θ * u₁) * T ^ (-cη) := by
    rw [comb]; exact rowL hT hκ (by linarith)
  have r6 : T ^ E * L ^ (-(a * θ)) ≤ κ ^ (a * θ) * T ^ (-cη) := by
    have : T ^ E * L ^ (-(a * θ)) = T ^ (E + 0) * L ^ (-(a * θ)) := by rw [add_zero]
    rw [this]; exact rowL hT hκ (by linarith)
  have r7 : T ^ E * (T ^ (1 / 2 : ℝ) * L ^ (-(a * θ * u₂))) ≤ κ ^ (a * θ * u₂) * T ^ (-cη) := by
    rw [comb]; exact rowL hT hκ (by linarith)
  have r8 : T ^ E * (T ^ (1 / 2 : ℝ) * T ^ (-r) * L ^ (-(a * θ'))) ≤
      κ ^ (a * θ') * T ^ (-cη) := by
    rw [← rpow_add hT0, comb]; exact rowL hT hκ (by linarith)
  have r9 : T ^ E * (T ^ (1 / 2 : ℝ) * T ^ (-1 : ℝ)) ≤ T ^ (-cη) := by
    rw [← rpow_add hT0]; exact rowT hT (by linarith)
  have r10 : T ^ E * T ^ (-(cq / 2)) ≤ T ^ (-cη) := rowT hT (by linarith)
  have r11 : T ^ E * T ^ (-(r / 2)) ≤ T ^ (-cη) := rowT hT (by linarith)
  have r12 : T ^ E * (T ^ N1 * exp (-L + 4 * T)) ≤ Cd * T ^ (-cη) :=
    row_data hT hκ hγ0 hγh (by positivity)
  have hη : T ^ E * (T ^ bq * L ^ (-(2 * a / 3)) + T ^ (1 / 2 : ℝ) * L ^ (-(a / 2)) + T * L ^ (-a)
      + T ^ (1 / 2 : ℝ) * L ^ (-(a * θ)) + T ^ (1 - r) * L ^ (-(a * θ * u₁)) + L ^ (-(a * θ))
      + T ^ (1 / 2 : ℝ) * (L ^ (-(a * θ * u₂)) + T ^ (-r) * L ^ (-(a * θ')) + T ^ (-1 : ℝ))
      + T ^ (-(cq / 2)) + T ^ (-(r / 2)) + T ^ N1 * Real.exp (-L + 4 * T)) =
      T ^ E * (T ^ bq * L ^ (-(2 * a / 3))) + T ^ E * (T ^ (1 / 2 : ℝ) * L ^ (-(a / 2)))
      + T ^ E * (T * L ^ (-a)) + T ^ E * (T ^ (1 / 2 : ℝ) * L ^ (-(a * θ)))
      + T ^ E * (T ^ (1 - r) * L ^ (-(a * θ * u₁))) + T ^ E * L ^ (-(a * θ))
      + T ^ E * (T ^ (1 / 2 : ℝ) * L ^ (-(a * θ * u₂)))
      + T ^ E * (T ^ (1 / 2 : ℝ) * T ^ (-r) * L ^ (-(a * θ')))
      + T ^ E * (T ^ (1 / 2 : ℝ) * T ^ (-1 : ℝ)) + T ^ E * T ^ (-(cq / 2))
      + T ^ E * T ^ (-(r / 2)) + T ^ E * (T ^ N1 * exp (-L + 4 * T)) := by ring
  have hTη := hTc (-cη)
  have hTβ := hTc (-cβ)
  refine ⟨?_, ?_⟩
  · rw [hη, hC₀]
    simp only [add_mul, one_mul]
    linarith [r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, mul_nonneg hCl0 hTη]
  · -- the bad-frame masses
    have hβT : ∀ x, cβ ≤ x → T ^ (-x) ≤ T ^ (-cβ) := fun x hx => rpow_le_of_le_neg hT hx
    have m1 : T * L ^ (-a) ≤ κ ^ a * T ^ (-cβ) := by
      have : T * L ^ (-a) = T ^ (1 : ℝ) * L ^ (-a) := by rw [rpow_one]
      rw [this]; exact rowL hT hκ (by linarith)
    have m2 : (1 + Real.log T) ^ (1 / 3 : ℝ) * T ^ (1 - r) * L ^ (-(a * θ')) ≤
        κ ^ (a * θ') * T ^ (-cβ) := by
      have hLn : 0 ≤ L ^ (-(a * θ')) := rpow_nonneg (by positivity) _
      calc (1 + Real.log T) ^ (1 / 3 : ℝ) * T ^ (1 - r) * L ^ (-(a * θ'))
          ≤ T ^ (1 / 3 : ℝ) * T ^ (1 - r) * L ^ (-(a * θ')) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (one_add_log_rpow_le hT) (hTc _)) hLn
        _ = T ^ (1 / 3 + (1 - r)) * L ^ (-(a * θ')) := by rw [← rpow_add hT0]
        _ ≤ κ ^ (a * θ') * T ^ (-cβ) := rowL hT hκ (by linarith)
    have m3 : T ^ (-(cq / 2)) ≤ T ^ (-cβ) := hβT _ hcβq
    have m4 : (1 + Real.log T) ^ (1 / 3 : ℝ) * T ^ (-(r / 2)) ≤ Cl * T ^ (-cβ) := by
      calc (1 + Real.log T) ^ (1 / 3 : ℝ) * T ^ (-(r / 2))
          ≤ Cl * T ^ (ε / 3) * T ^ (-(r / 2)) :=
            mul_le_mul_of_nonneg_right (one_add_log_rpow_le' hT hε0) (hTc _)
        _ = Cl * T ^ (ε / 3 + -(r / 2)) := by rw [mul_assoc, ← rpow_add hT0]
        _ ≤ Cl * T ^ (-cβ) :=
            mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hT (by rw [hε]; linarith)) hCl0
    have m5 : T ^ (-(2 * εZ)) ≤ T ^ (-cβ) := hβT _ hcβZ
    have m6 : T ^ (-c₁) ≤ T ^ (-cβ) := hβT _ hcβc
    rw [hC₀]
    simp only [add_mul, one_mul]
    linarith [m1, m2, m3, m4, m5, m6, hTβ, mul_nonneg hCd0 hTβ, mul_nonneg (hk (2 * a / 3)) hTβ,
      mul_nonneg (hk (a / 2)) hTβ, mul_nonneg (hk (a * θ)) hTβ, mul_nonneg (hk (a * θ * u₁)) hTβ,
      mul_nonneg (hk (a * θ * u₂)) hTβ]

end MathlibExt.Analysis.Scattering.UnboundedMagneticQExponents3D
