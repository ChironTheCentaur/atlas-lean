/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# The Gouy–Chapman solution of the planar Poisson–Boltzmann equation

This module formalizes the planar Poisson–Boltzmann boundary-value problem on `[0, ∞)` and its
Gouy–Chapman solution (Gouy 1910, Chapman 1913; Tokmakoff, Section 6.7):

* `bjerrum`, `debye`, `reducedCharge`, `chargeRatio`, `gcProfile`, `IsDecayingPBSolution`.
* `reducedCharge_eq_div_sqrt`, `reducedCharge_mul_chargeRatio`, `g_eq_corrected_of_neg`,
  `g_eq_printed_of_pos`, `profile_eq_zero_of_uncharged`.
* `potential_g_charge_bridge`, `surface_potential_identities`, `reduced_equation_iff_debye`.
* `existsUnique_potential` and `existsUnique_charge`: existence and uniqueness of decaying
  solutions of `Φ'' = sinh Φ` on `[0, ∞)` via the first integral `(Φ')² - 2 cosh Φ = -2`,
  monotonicity of `Φ · Φ'`, and exact integration of `X ↦ e^X tanh(Φ(X)/4)`.

## References

* G. Gouy, *Sur la constitution de la charge électrique à la surface d'un électrolyte*, Journal
  de Physique Théorique et Appliquée 9 (1910), 457–468.
* D. L. Chapman, *A contribution to the theory of electrocapillarity*, Philosophical Magazine 25
  (1913), 475–481.
* Andrei Tokmakoff, *Concepts in Biophysical Chemistry*, Chemistry LibreTexts (2021), §6.7.
-/

namespace WantedExt.Biology.Biophysics.GouyChapmanWanted

open Filter Topology Set

@[expose] public section

/-- The **Bjerrum length** `ℓ_B = e² / (4π ε k_B T)` (supplied SI convention). -/
noncomputable def bjerrum (e ε kB T : ℝ) : ℝ :=
  e ^ 2 / (4 * Real.pi * ε * kB * T)

/-- The **Debye length** `λ_D = √(ε k_B T / (2 e² C₀))` of a `1:1` electrolyte. -/
noncomputable def debye (e ε kB T C₀ : ℝ) : ℝ :=
  Real.sqrt (ε * kB * T / (2 * e ^ 2 * C₀))

/-- The reduced surface charge `h = 4π ℓ_B σ λ_D / e`. -/
noncomputable def reducedCharge (e ε kB T C₀ σ : ℝ) : ℝ :=
  4 * Real.pi * bjerrum e ε kB T * σ * debye e ε kB T C₀ / e

/-- `a = x₀ / λ_D` with `x₀ = e / (2π ℓ_B σ)`. -/
noncomputable def chargeRatio (e ε kB T C₀ σ : ℝ) : ℝ :=
  e / (2 * Real.pi * bjerrum e ε kB T * σ) / debye e ε kB T C₀

/-- The **Gouy–Chapman profile** `Φ(X) = 2 ln((1 + g e^{-X}) / (1 - g e^{-X}))`. -/
noncomputable def gcProfile (g X : ℝ) : ℝ :=
  2 * Real.log ((1 + g * Real.exp (-X)) / (1 - g * Real.exp (-X)))

/-- `Φ` solves the reduced planar Poisson–Boltzmann equation `Φ_XX = sinh Φ` on `[0, ∞)` with
derivative `Φ'` (both derivatives taken within `[0, ∞)`) and decays: `Φ(X) → 0` as `X → ∞`. -/
def IsDecayingPBSolution (Φ Φ' : ℝ → ℝ) : Prop :=
  (∀ X, 0 ≤ X → HasDerivWithinAt Φ (Φ' X) (Ici 0) X ∧
      HasDerivWithinAt Φ' (Real.sinh (Φ X)) (Ici 0) X) ∧
    Tendsto Φ atTop (𝓝 0)

end

/-- **Reduced charge in SI parameters.** For positive `e`, `ε`, `kB`, `T` and `C₀`, substitution
of the Bjerrum and Debye lengths gives `h = σ / √(2 ε kB T C₀)`, independent of `e`. -/
public theorem reducedCharge_eq_div_sqrt (e ε kB T C₀ σ : ℝ) (he : 0 < e) (hε : 0 < ε)
    (hkB : 0 < kB) (hT : 0 < T) (hC : 0 < C₀) :
    reducedCharge e ε kB T C₀ σ = σ / Real.sqrt (2 * (ε * kB * T) * C₀) := by
  have hroot : 0 < Real.sqrt (2 * (ε * kB * T) * C₀) := by positivity
  have hDebye : debye e ε kB T C₀ = ε * kB * T / (e * Real.sqrt (2 * (ε * kB * T) * C₀)) := by
    unfold debye
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).2
    rw [div_pow, mul_pow e, Real.sq_sqrt (by positivity)]
    field_simp
  rw [reducedCharge, hDebye, bjerrum]
  field_simp

/-- **Reciprocity of reduced charge and charge ratio.** For positive `e`, `ε`, `kB`, `T` and `C₀`
and nonzero `σ`, the reduced charge `h` and the signed ratio `a = x₀ / λ_D` satisfy `h * a = 2`. -/
public theorem reducedCharge_mul_chargeRatio (e ε kB T C₀ σ : ℝ) (he : 0 < e) (hε : 0 < ε)
    (hkB : 0 < kB) (hT : 0 < T) (hC : 0 < C₀) (hσ : σ ≠ 0) :
    reducedCharge e ε kB T C₀ σ * chargeRatio e ε kB T C₀ σ = 2 := by
  have hB : 0 < bjerrum e ε kB T := by unfold bjerrum; positivity
  have hD : 0 < debye e ε kB T C₀ := by unfold debye; positivity
  unfold reducedCharge chargeRatio
  field_simp
  ring

/-- **The corrected branch for negative charge** (Tokmakoff, Section 6.7, corrected): for
`e, ε, k_B, T, C₀ > 0` and `σ < 0`, with `h` and `a = x₀ / λ_D < 0` as above, the printed value
`-a + √(1 + a²)` exceeds `1`, while `h / (2 + √(4 + h²)) = -a - √(1 + a²)`, which lies in
`(-1, 0)`.

Source: Tokmakoff, Section 6.7. -/
public theorem g_eq_corrected_of_neg (e ε kB T C₀ σ : ℝ) (he : 0 < e) (hε : 0 < ε)
    (hkB : 0 < kB) (hT : 0 < T) (hC : 0 < C₀) (hσ : σ < 0) :
    1 < -chargeRatio e ε kB T C₀ σ + Real.sqrt (1 + chargeRatio e ε kB T C₀ σ ^ 2) ∧
      reducedCharge e ε kB T C₀ σ / (2 + Real.sqrt (4 + reducedCharge e ε kB T C₀ σ ^ 2)) =
        -chargeRatio e ε kB T C₀ σ - Real.sqrt (1 + chargeRatio e ε kB T C₀ σ ^ 2) ∧
      -chargeRatio e ε kB T C₀ σ - Real.sqrt (1 + chargeRatio e ε kB T C₀ σ ^ 2) ∈ Ioo (-1) 0 := by
  set h := reducedCharge e ε kB T C₀ σ
  set a := chargeRatio e ε kB T C₀ σ
  have hha : h * a = 2 := reducedCharge_mul_chargeRatio e ε kB T C₀ σ he hε hkB hT hC hσ.ne
  have hh : h < 0 := by
    rw [show h = σ / Real.sqrt (2 * (ε * kB * T) * C₀) from
      reducedCharge_eq_div_sqrt e ε kB T C₀ σ he hε hkB hT hC]
    exact div_neg_of_neg_of_pos hσ (by positivity)
  have ha : a < 0 := neg_of_mul_pos_right (hha.symm ▸ (by norm_num : (0 : ℝ) < 2)) hh.le
  have h_eq : h = 2 / a := (eq_div_iff ha.ne).2 hha
  set s := Real.sqrt (1 + a ^ 2)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = 1 + a ^ 2 := Real.sq_sqrt (by positivity)
  have hs_one : 1 ≤ s := Real.one_le_sqrt.2 (by linarith [sq_nonneg a])
  have ha_lt : -a < s := Real.lt_sqrt_of_sq_lt (by nlinarith)
  have hs_lt : s < 1 - a := (Real.sqrt_lt' (by linarith)).2 (by nlinarith)
  have hs_eq : Real.sqrt (4 + h ^ 2) = -(2 * s / a) := by
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (neg_nonneg.mpr
      (div_nonpos_of_nonneg_of_nonpos (by positivity) ha.le))).2
    rw [h_eq, neg_sq, div_pow, div_pow, mul_pow, hs_sq]
    field_simp [ha.ne]
    ring
  refine ⟨by linarith, ?_, ⟨by linarith, by linarith⟩⟩
  apply (div_eq_iff (by positivity)).2
  rw [hs_eq, h_eq]
  field_simp [ha.ne]
  nlinarith [hs_sq]

/-- **The printed branch for positive charge** (Tokmakoff, Section 6.7): for `e, ε, k_B, T, C₀ > 0`
and `σ > 0`, with `h = 4π ℓ_B σ λ_D / e` and `a = x₀ / λ_D > 0`,
`h / (2 + √(4 + h²)) = -a + √(1 + a²)`, and this value lies in `(0, 1)`.

Source: Tokmakoff, Section 6.7. -/
public theorem g_eq_printed_of_pos (e ε kB T C₀ σ : ℝ) (he : 0 < e) (hε : 0 < ε)
    (hkB : 0 < kB) (hT : 0 < T) (hC : 0 < C₀) (hσ : 0 < σ) :
    reducedCharge e ε kB T C₀ σ / (2 + Real.sqrt (4 + reducedCharge e ε kB T C₀ σ ^ 2)) =
        -chargeRatio e ε kB T C₀ σ + Real.sqrt (1 + chargeRatio e ε kB T C₀ σ ^ 2) ∧
      -chargeRatio e ε kB T C₀ σ + Real.sqrt (1 + chargeRatio e ε kB T C₀ σ ^ 2) ∈ Ioo 0 1 := by
  set h := reducedCharge e ε kB T C₀ σ
  set a := chargeRatio e ε kB T C₀ σ
  have hha : h * a = 2 := reducedCharge_mul_chargeRatio e ε kB T C₀ σ he hε hkB hT hC hσ.ne'
  have hh : 0 < h := by
    rw [show h = σ / Real.sqrt (2 * (ε * kB * T) * C₀) from
      reducedCharge_eq_div_sqrt e ε kB T C₀ σ he hε hkB hT hC]
    exact div_pos hσ (by positivity)
  have ha : 0 < a := pos_of_mul_pos_right (hha.symm ▸ (by norm_num : (0 : ℝ) < 2)) hh.le
  have h_eq : h = 2 / a := (eq_div_iff ha.ne').2 hha
  set s := Real.sqrt (1 + a ^ 2)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = 1 + a ^ 2 := Real.sq_sqrt (by positivity)
  have ha_lt : a < s := Real.lt_sqrt_of_sq_lt (by nlinarith)
  have hs_lt : s < 1 + a := (Real.sqrt_lt' (by linarith)).2 (by nlinarith)
  have hs_eq : Real.sqrt (4 + h ^ 2) = 2 * s / a := by
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).2
    rw [h_eq, div_pow, div_pow, mul_pow, hs_sq]
    field_simp [ha.ne']
    ring
  refine ⟨?_, ⟨by linarith, by linarith⟩⟩
  apply (div_eq_iff (by positivity)).2
  rw [hs_eq, h_eq]
  field_simp [ha.ne']
  nlinarith [hs_sq]

/-- **The uncharged surface** (Tokmakoff, Section 6.7): for any `e, ε, k_B, T, C₀` and `σ = 0`,
`h = 0`, hence `g = h / (2 + √(4 + h²)) = 0` and the profile `gcProfile 0` vanishes identically.

Source: Tokmakoff, Section 6.7. -/
public theorem profile_eq_zero_of_uncharged (e ε kB T C₀ : ℝ) :
    reducedCharge e ε kB T C₀ 0 = 0 ∧
      reducedCharge e ε kB T C₀ 0 / (2 + Real.sqrt (4 + reducedCharge e ε kB T C₀ 0 ^ 2)) = 0 ∧
      ∀ X, gcProfile 0 X = 0 := by
  have h0 : reducedCharge e ε kB T C₀ 0 = 0 := by simp [reducedCharge]
  refine ⟨h0, by simp [h0], fun X => by simp [gcProfile]⟩

section Helpers

private lemma tanh_mem_Ioo (x : ℝ) : Real.tanh x ∈ Ioo (-1) 1 := by
  have hc : 0 < Real.cosh x := Real.cosh_pos x
  have hsum : Real.cosh x + Real.sinh x = Real.exp x := by
    rw [Real.cosh_eq, Real.sinh_eq]; ring
  have hdiff : Real.cosh x - Real.sinh x = Real.exp (-x) := by
    rw [Real.cosh_eq, Real.sinh_eq]; ring
  have h1 : 0 < Real.cosh x + Real.sinh x := hsum ▸ Real.exp_pos x
  have h2 : 0 < Real.cosh x - Real.sinh x := hdiff ▸ Real.exp_pos (-x)
  rw [Real.tanh_eq_sinh_div_cosh, mem_Ioo, lt_div_iff₀ hc, div_lt_iff₀ hc]
  constructor <;> linarith

private lemma one_add_tanh_div_one_sub_tanh (x : ℝ) :
    (1 + Real.tanh x) / (1 - Real.tanh x) = Real.exp (2 * x) := by
  have hc : 0 < Real.cosh x := Real.cosh_pos x
  have hsum : Real.cosh x + Real.sinh x = Real.exp x := by
    rw [Real.cosh_eq, Real.sinh_eq]; ring
  have hdiff : Real.cosh x - Real.sinh x = Real.exp (-x) := by
    rw [Real.cosh_eq, Real.sinh_eq]; ring
  have hdiff_ne : Real.cosh x - Real.sinh x ≠ 0 := (hdiff ▸ Real.exp_pos (-x)).ne'
  rw [Real.tanh_eq_sinh_div_cosh]
  have hnum : 1 + Real.sinh x / Real.cosh x = (Real.cosh x + Real.sinh x) / Real.cosh x := by
    field_simp [hc.ne']
  have hden : 1 - Real.sinh x / Real.cosh x = (Real.cosh x - Real.sinh x) / Real.cosh x := by
    field_simp [hc.ne']
  rw [hnum, hden, div_div_div_cancel_right₀ hc.ne', hsum, hdiff, ← Real.exp_sub]
  congr 1
  ring

private lemma one_sub_tanh_div_one_add_tanh (x : ℝ) :
    (1 - Real.tanh x) / (1 + Real.tanh x) = Real.exp (-(2 * x)) := by
  have h := one_add_tanh_div_one_sub_tanh x
  rw [← inv_div, h, ← Real.exp_neg]

private lemma tanh_half_log {u : ℝ} (hu : 0 < u) :
    Real.tanh (Real.log u / 2) = (u - 1) / (u + 1) := by
  have hs : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
  have hexp : Real.exp (Real.log u / 2) = Real.sqrt u := by
    symm
    apply (Real.sqrt_eq_iff_eq_sq hu.le (Real.exp_pos _).le).mpr
    rw [← Real.exp_nat_mul]
    have : (2 : ℕ) * (Real.log u / 2) = Real.log u := by push_cast; ring
    rw [this, Real.exp_log hu]
  have hexp_neg : Real.exp (-(Real.log u / 2)) = (Real.sqrt u)⁻¹ := by
    rw [Real.exp_neg, hexp]
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, hexp, hexp_neg]
  have hsq : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu.le
  field_simp [hs.ne', (show (0 : ℝ) < u + 1 by linarith).ne']
  nlinarith [hsq]

private lemma charge_to_g_mem_Ioo (h : ℝ) :
    h / (2 + Real.sqrt (4 + h ^ 2)) ∈ Ioo (-1) 1 := by
  have hs_pos : 0 < Real.sqrt (4 + h ^ 2) := by positivity
  have hs_sq : Real.sqrt (4 + h ^ 2) ^ 2 = 4 + h ^ 2 := Real.sq_sqrt (by positivity)
  have hden : 0 < 2 + Real.sqrt (4 + h ^ 2) := by linarith
  have hlt1 : h < 2 + Real.sqrt (4 + h ^ 2) := by nlinarith [hs_sq]
  have hlt2 : -(2 + Real.sqrt (4 + h ^ 2)) < h := by nlinarith [hs_sq]
  rw [mem_Ioo, lt_div_iff₀ hden, div_lt_iff₀ hden]
  constructor <;> linarith

private lemma charge_of_g_of_charge (h : ℝ) :
    let g := h / (2 + Real.sqrt (4 + h ^ 2))
    4 * g / (1 - g ^ 2) = h := by
  intro g
  set s := Real.sqrt (4 + h ^ 2)
  have hs : 0 < s := by positivity
  have hs_sq : s ^ 2 = 4 + h ^ 2 := Real.sq_sqrt (by positivity)
  have hden1 : 2 + s ≠ 0 := by linarith
  have hg : g ∈ Ioo (-1) 1 := charge_to_g_mem_Ioo h
  have hden2 : 1 - g ^ 2 ≠ 0 := by nlinarith [hg.1, hg.2]
  rw [div_eq_iff hden2]
  have hg_eq : g = h / (2 + s) := rfl
  rw [hg_eq]
  field_simp [hden1]
  calc
    4 * h * (2 + s) = h * (4 + 4 * s + (4 + h ^ 2) - h ^ 2) := by ring
    _ = h * (4 + 4 * s + s ^ 2 - h ^ 2) := by rw [← hs_sq]
    _ = h * ((2 + s) ^ 2 - h ^ 2) := by ring

private lemma g_of_charge_of_g {g : ℝ} (hg : g ∈ Ioo (-1) 1) :
    let h := 4 * g / (1 - g ^ 2)
    h / (2 + Real.sqrt (4 + h ^ 2)) = g := by
  intro h
  have hden : 0 < 1 - g ^ 2 := by nlinarith [hg.1, hg.2]
  have hsqrt : Real.sqrt (4 + h ^ 2) = 2 * (1 + g ^ 2) / (1 - g ^ 2) := by
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).2
    dsimp [h]
    field_simp [hden.ne']
    ring
  rw [hsqrt]
  dsimp [h]
  field_simp [hden.ne']
  ring

private lemma charge_of_tanh (Φ₀ : ℝ) :
    4 * Real.tanh (Φ₀ / 4) / (1 - Real.tanh (Φ₀ / 4) ^ 2) = 2 * Real.sinh (Φ₀ / 2) := by
  have hc : 0 < Real.cosh (Φ₀ / 4) := Real.cosh_pos _
  have hcs : Real.cosh (Φ₀ / 4) ^ 2 - Real.sinh (Φ₀ / 4) ^ 2 = 1 :=
    Real.cosh_sq_sub_sinh_sq (Φ₀ / 4)
  have hden : 1 - Real.tanh (Φ₀ / 4) ^ 2 = 1 / Real.cosh (Φ₀ / 4) ^ 2 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp [hc.ne']
    linarith
  have hsinh2 : Real.sinh (Φ₀ / 2) = 2 * Real.sinh (Φ₀ / 4) * Real.cosh (Φ₀ / 4) := by
    have h1 : Φ₀ / 2 = Φ₀ / 4 + Φ₀ / 4 := by ring
    rw [h1, Real.sinh_add]
    ring
  rw [hden, Real.tanh_eq_sinh_div_cosh, hsinh2]
  field_simp [hc.ne']
  ring

private lemma hasDerivAt_tanh (x : ℝ) :
    HasDerivAt Real.tanh (1 / Real.cosh x ^ 2) x := by
  have hc : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have hfun : Real.tanh = fun y => Real.sinh y / Real.cosh y :=
    funext Real.tanh_eq_sinh_div_cosh
  rw [hfun]
  have hd := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) hc
  have heq : (Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x) / Real.cosh x ^ 2 =
      1 / Real.cosh x ^ 2 := by
    have hcs := Real.cosh_sq_sub_sinh_sq x
    congr 1
    nlinarith
  rwa [heq] at hd

private lemma isConst_of_hasDerivWithinAt_zero_Ici {f : ℝ → ℝ} {a : ℝ}
    (hf : ∀ x, a ≤ x → HasDerivWithinAt f 0 (Ici a) x) :
    ∀ x, a ≤ x → f x = f a := by
  intro x hx
  refine (convex_Ici a).is_const_of_fderivWithin_eq_zero
    (fun y hy => (hf y hy).differentiableWithinAt) ?_ hx (le_refl a)
  intro y hy
  rw [(hf y hy).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ici a y hy)]
  simp

private lemma false_of_hasDerivWithinAt_sq_ge_tendsto_zero {f f' : ℝ → ℝ} {X₀ c : ℝ}
    (hc : 0 < c)
    (hf : ∀ X, X₀ ≤ X → HasDerivWithinAt f (f' X) (Ici X₀) X)
    (hf'_cont : ContinuousOn f' (Ici X₀))
    (hge : ∀ X, X₀ ≤ X → c ^ 2 ≤ f' X ^ 2)
    (hlim : Tendsto f atTop (𝓝 0)) : False := by
  -- Helper assuming `0 < f' X₀`.
  have hpos_case : ∀ (g g' : ℝ → ℝ),
      (∀ X, X₀ ≤ X → HasDerivWithinAt g (g' X) (Ici X₀) X) →
      ContinuousOn g' (Ici X₀) →
      (∀ X, X₀ ≤ X → c ^ 2 ≤ g' X ^ 2) →
      Tendsto g atTop (𝓝 0) →
      0 < g' X₀ → False := by
    intro g g' hg hg'_cont hgge hglim hg0
    have hge_c : ∀ X, X₀ ≤ X → c ≤ g' X := by
      intro X hX
      by_contra hlt
      push Not at hlt
      have hle_neg : g' X ≤ -c := by nlinarith [hgge X hX]
      have h0_mem : (0 : ℝ) ∈ Icc (g' X) (g' X₀) := ⟨by linarith, hg0.le⟩
      have hcont_sub : ContinuousOn g' (Icc X₀ X) :=
        hg'_cont.mono fun t ht => ht.1
      obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc' hX hcont_sub h0_mem
      have hsq := hgge t ht.1
      rw [hgt] at hsq
      nlinarith
    have hg_cont : ContinuousOn g (Ici X₀) :=
      fun X hX => (hg X hX).continuousWithinAt
    have hg_diff : DifferentiableOn ℝ g (interior (Ici X₀)) := by
      intro X hX
      have hmem : X ∈ Ici X₀ := interior_subset hX
      exact ((hg X hmem).mono interior_subset).differentiableWithinAt
    have hg_deriv_ge : ∀ X ∈ interior (Ici X₀), c ≤ deriv g X := by
      intro X hX
      have hmem : X ∈ Ici X₀ := interior_subset hX
      have hd : HasDerivAt g (g' X) X :=
        (hg X hmem).hasDerivAt (mem_interior_iff_mem_nhds.mp hX)
      rw [hd.deriv]
      exact hge_c X hmem
    have hgrow : ∀ X, X₀ ≤ X → c * (X - X₀) ≤ g X - g X₀ := fun X hX =>
      (convex_Ici X₀).mul_sub_le_image_sub_of_le_deriv hg_cont hg_diff hg_deriv_ge
        X₀ (le_refl X₀) X hX hX
    have hev : ∀ᶠ X in atTop, g X < 1 :=
      hglim.eventually (gt_mem_nhds one_pos)
    rw [Filter.eventually_atTop] at hev
    obtain ⟨M, hM⟩ := hev
    let X₁ : ℝ := max (max M X₀) (X₀ + (1 - g X₀) / c + 1)
    have hX₁_M : M ≤ X₁ := le_trans (le_max_left _ _) (le_max_left _ _)
    have hX₁_0 : X₀ ≤ X₁ := le_trans (le_max_right _ _) (le_max_left _ _)
    have hX₁_big : X₀ + (1 - g X₀) / c + 1 ≤ X₁ := le_max_right _ _
    have h1 : g X₁ < 1 := hM X₁ hX₁_M
    have h2 : c * (X₁ - X₀) ≤ g X₁ - g X₀ := hgrow X₁ hX₁_0
    have h3 : 1 - g X₀ + c ≤ c * (X₁ - X₀) := by
      have hdiff : (1 - g X₀) / c + 1 ≤ X₁ - X₀ := by linarith
      have hmul : c * ((1 - g X₀) / c + 1) ≤ c * (X₁ - X₀) :=
        mul_le_mul_of_nonneg_left hdiff hc.le
      have hsimp : c * ((1 - g X₀) / c + 1) = 1 - g X₀ + c := by field_simp [hc.ne']
      linarith
    linarith
  have hne : f' X₀ ≠ 0 := by
    intro h0
    have := hge X₀ (le_refl X₀)
    rw [h0] at this
    nlinarith
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · exact hpos_case (fun X => -f X) (fun X => -f' X)
      (fun X hX => (hf X hX).neg) hf'_cont.neg
      (fun X hX => by simpa using hge X hX)
      (by simpa using hlim.neg) (by linarith)
  · exact hpos_case f f' hf hf'_cont hge hlim hpos

private lemma gcProfile_isDecayingPBSolution {g : ℝ} (hg : g ∈ Ioo (-1) 1) :
    let Φ' (X : ℝ) : ℝ := -4 * g * Real.exp (-X) / (1 - (g * Real.exp (-X)) ^ 2)
    IsDecayingPBSolution (gcProfile g) Φ' ∧ -Φ' 0 = 4 * g / (1 - g ^ 2) := by
  intro Φ'
  have hu_bound : ∀ X, 0 ≤ X → g * Real.exp (-X) ∈ Ioo (-1) 1 := by
    intro X hX
    have hexp_pos : 0 < Real.exp (-X) := Real.exp_pos (-X)
    have hexp_le : Real.exp (-X) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    constructor <;> nlinarith [hg.1, hg.2]
  have hderiv : ∀ X, 0 ≤ X →
      HasDerivWithinAt (gcProfile g) (Φ' X) (Ici 0) X ∧
        HasDerivWithinAt Φ' (Real.sinh (gcProfile g X)) (Ici 0) X := by
    intro X hX
    set u : ℝ := g * Real.exp (-X)
    have hu : u ∈ Ioo (-1) 1 := hu_bound X hX
    have h1p : 0 < 1 + u := by linarith [hu.1]
    have h1m : 0 < 1 - u := by linarith [hu.2]
    have h1u2 : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
    have hd_u : HasDerivAt (fun t => g * Real.exp (-t)) (-u) X := by
      have h1 : HasDerivAt (fun t : ℝ => -t) (-1) X := (hasDerivAt_id X).neg
      have h2 : HasDerivAt (fun t => Real.exp (-t)) (Real.exp (-X) * (-1)) X :=
        h1.exp
      have h3 : HasDerivAt (fun t => g * Real.exp (-t)) (g * (Real.exp (-X) * (-1))) X :=
        h2.const_mul g
      have heq : g * (Real.exp (-X) * (-1)) = -u := by dsimp [u]; ring
      rwa [heq] at h3
    have hd_num : HasDerivAt (fun t => 1 + g * Real.exp (-t)) (-u) X := by
      simpa using hd_u.const_add 1
    have hd_den : HasDerivAt (fun t => 1 - g * Real.exp (-t)) u X := by
      simpa using hd_u.const_sub 1
    have hd_quot : HasDerivAt (fun t => (1 + g * Real.exp (-t)) / (1 - g * Real.exp (-t)))
        ((-u * (1 - u) - (1 + u) * u) / (1 - u) ^ 2) X :=
      hd_num.div hd_den h1m.ne'
    have hquot_ne : (1 + u) / (1 - u) ≠ 0 := (div_pos h1p h1m).ne'
    have hd_log : HasDerivAt (gcProfile g) (Φ' X) X := by
      have h1 := (hd_quot.log hquot_ne).const_mul 2
      have heq : 2 * (((-u * (1 - u) - (1 + u) * u) / (1 - u) ^ 2) / ((1 + u) / (1 - u))) =
          Φ' X := by
        dsimp [Φ', u]
        field_simp [h1p.ne', h1m.ne', h1u2.ne']
        ring
      rwa [heq] at h1
    have hd_Phi' : HasDerivAt Φ' (Real.sinh (gcProfile g X)) X := by
      have hd_num' : HasDerivAt (fun t => -4 * g * Real.exp (-t)) (4 * u) X := by
        have h1 : HasDerivAt (fun t => (-4 : ℝ) * (g * Real.exp (-t))) ((-4) * (-u)) X :=
          hd_u.const_mul (-4)
        have hfun : (fun t => (-4 : ℝ) * (g * Real.exp (-t))) =
            (fun t => -4 * g * Real.exp (-t)) := by funext t; ring
        have hval : (-4 : ℝ) * (-u) = 4 * u := by ring
        rw [hfun, hval] at h1
        exact h1
      have hd_u2 : HasDerivAt (fun t => (g * Real.exp (-t)) ^ 2) (-2 * u ^ 2) X := by
        have h1 := hd_u.mul hd_u
        have hfun : ((fun t => g * Real.exp (-t)) * fun t => g * Real.exp (-t)) =
            fun t => (g * Real.exp (-t)) ^ 2 := by funext t; exact (sq _).symm
        have hval : (-u) * (g * Real.exp (-X)) + (g * Real.exp (-X)) * (-u) = -2 * u ^ 2 := by
          dsimp [u]; ring
        rw [hfun, hval] at h1
        exact h1
      have hd_den' : HasDerivAt (fun t => 1 - (g * Real.exp (-t)) ^ 2) (2 * u ^ 2) X := by
        simpa using hd_u2.const_sub 1
      have h1 := hd_num'.div hd_den' h1u2.ne'
      have hsinh : Real.sinh (gcProfile g X) = 4 * u * (1 + u ^ 2) / (1 - u ^ 2) ^ 2 := by
        have hexp1 : Real.exp (gcProfile g X) = ((1 + u) / (1 - u)) ^ 2 := by
          unfold gcProfile
          rw [mul_comm, Real.exp_mul, Real.exp_log (div_pos h1p h1m), Real.rpow_two]
        have hexp2 : Real.exp (-gcProfile g X) = ((1 - u) / (1 + u)) ^ 2 := by
          rw [Real.exp_neg, hexp1, ← inv_pow, inv_div]
        rw [Real.sinh_eq, hexp1, hexp2]
        field_simp [h1p.ne', h1m.ne', h1u2.ne']
        ring
      have hval : (4 * u * (1 - u ^ 2) - -4 * g * Real.exp (-X) * (2 * u ^ 2)) /
          (1 - u ^ 2) ^ 2 = Real.sinh (gcProfile g X) := by
        rw [hsinh]
        dsimp [u]
        field_simp [h1u2.ne']
        ring
      rwa [hval] at h1
    exact ⟨hd_log.hasDerivWithinAt, hd_Phi'.hasDerivWithinAt⟩
  have hlim : Tendsto (gcProfile g) atTop (𝓝 0) := by
    have hu_lim : Tendsto (fun X : ℝ => g * Real.exp (-X)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun X : ℝ => Real.exp (-X)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
      simpa using h1.const_mul g
    have hq_lim : Tendsto (fun X : ℝ => (1 + g * Real.exp (-X)) / (1 - g * Real.exp (-X)))
        atTop (𝓝 1) := by
      have hnum : Tendsto (fun X : ℝ => 1 + g * Real.exp (-X)) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add hu_lim
      have hden : Tendsto (fun X : ℝ => 1 - g * Real.exp (-X)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub hu_lim
      have hdiv := hnum.div hden (by norm_num)
      have hval : (1 + (0 : ℝ)) / (1 - 0) = 1 := by norm_num
      rw [hval] at hdiv
      exact hdiv
    have hlog_lim : Tendsto (fun X : ℝ => Real.log ((1 + g * Real.exp (-X)) /
        (1 - g * Real.exp (-X)))) atTop (𝓝 (Real.log 1)) :=
      (Real.continuousAt_log one_ne_zero).tendsto.comp hq_lim
    have h2 := hlog_lim.const_mul 2
    have hval : (2 : ℝ) * Real.log 1 = 0 := by simp
    rw [hval] at h2
    exact h2
  refine ⟨⟨hderiv, hlim⟩, ?_⟩
  dsimp [Φ']
  simp
  ring

private lemma isDecayingPBSolution_eq_gcProfile {Φ Φ' : ℝ → ℝ}
    (hsol : IsDecayingPBSolution Φ Φ') :
    (∀ X, 0 ≤ X → Φ' X = -2 * Real.sinh (Φ X / 2)) ∧
      (∀ X, 0 ≤ X → Φ X = gcProfile (Real.tanh (Φ 0 / 4)) X) := by
  obtain ⟨hd, hlim⟩ := hsol
  -- Step 1: Conservation of energy `E(X) = (Φ'(X))² - 2 cosh(Φ(X)) = E(0)`.
  let E (X : ℝ) : ℝ := Φ' X ^ 2 - 2 * Real.cosh (Φ X)
  have hE_deriv : ∀ X, 0 ≤ X → HasDerivWithinAt E 0 (Ici 0) X := by
    intro X hX
    obtain ⟨hd1, hd2⟩ := hd X hX
    have hsq : HasDerivWithinAt (fun t => Φ' t ^ 2) (2 * Φ' X * Real.sinh (Φ X)) (Ici 0) X := by
      have h := hd2.mul hd2
      have hfun : (Φ' * Φ') = fun t => Φ' t ^ 2 := by funext t; exact (sq _).symm
      have hv : Real.sinh (Φ X) * Φ' X + Φ' X * Real.sinh (Φ X) = 2 * Φ' X * Real.sinh (Φ X) := by
        ring
      rw [hfun, hv] at h
      exact h
    have hcosh : HasDerivWithinAt (fun t => 2 * Real.cosh (Φ t))
        (2 * (Real.sinh (Φ X) * Φ' X)) (Ici 0) X :=
      ((Real.hasDerivAt_cosh (Φ X)).comp_hasDerivWithinAt X hd1).const_mul 2
    have hsub := hsq.sub hcosh
    have hzero : 2 * Φ' X * Real.sinh (Φ X) - 2 * (Real.sinh (Φ X) * Φ' X) = 0 := by ring
    rwa [hzero] at hsub
  have hE_const : ∀ X, 0 ≤ X → E X = E 0 := isConst_of_hasDerivWithinAt_zero_Ici hE_deriv
  -- Step 2: `E 0 = -2`, hence `(Φ' X)² = (2 sinh(Φ X / 2))²`.
  have hcosh_lim : Tendsto (fun X => 2 * Real.cosh (Φ X)) atTop (𝓝 2) := by
    have h1 := (Real.continuous_cosh.tendsto 0).comp hlim
    simpa [Real.cosh_zero] using h1.const_mul 2
  have hsq_lim : Tendsto (fun X => Φ' X ^ 2) atTop (𝓝 (E 0 + 2)) := by
    have h1 : Tendsto (fun X => E 0 + 2 * Real.cosh (Φ X)) atTop (𝓝 (E 0 + 2)) :=
      tendsto_const_nhds.add hcosh_lim
    refine h1.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun X hX => ?_)
    have hE := hE_const X hX
    dsimp [E] at hE
    linarith
  have hE0_ge : 0 ≤ E 0 + 2 := ge_of_tendsto hsq_lim (Eventually.of_forall fun X => sq_nonneg _)
  have hE0_eq : E 0 = -2 := by
    by_contra hne
    have hpos : 0 < E 0 + 2 := lt_of_le_of_ne hE0_ge (fun h => hne (by linarith))
    have hev : ∀ᶠ X in atTop, (E 0 + 2) / 2 ≤ Φ' X ^ 2 :=
      hsq_lim.eventually (le_mem_nhds (by linarith))
    rw [Filter.eventually_atTop] at hev
    obtain ⟨M, hM⟩ := hev
    let X₀ : ℝ := max M 0
    have hX₀_nonneg : 0 ≤ X₀ := le_max_right M 0
    let c : ℝ := Real.sqrt ((E 0 + 2) / 2)
    have hc : 0 < c := by positivity
    have hsub : Ici X₀ ⊆ Ici 0 := fun X hX => le_trans hX₀_nonneg hX
    exact false_of_hasDerivWithinAt_sq_ge_tendsto_zero hc
      (fun X hX => (hd X (hsub hX)).1.mono hsub)
      (fun X hX => ((hd X (hsub hX)).2.mono hsub).continuousWithinAt)
      (fun X hX => by
        rw [Real.sq_sqrt (by linarith)]
        exact hM X (le_trans (le_max_left M 0) hX))
      hlim
  have hPhi'_sq : ∀ X, 0 ≤ X → Φ' X ^ 2 = (2 * Real.sinh (Φ X / 2)) ^ 2 := by
    intro X hX
    have hE := hE_const X hX
    dsimp [E] at hE
    have hcosh2 : Real.cosh (Φ X) - 1 = 2 * Real.sinh (Φ X / 2) ^ 2 := by
      have h1 : Φ X = Φ X / 2 + Φ X / 2 := by ring
      conv_lhs => rw [h1, Real.cosh_add]
      have hcs := Real.cosh_sq_sub_sinh_sq (Φ X / 2)
      nlinarith
    nlinarith
  -- Step 3: `Φ · Φ'` is nondecreasing on `[0, ∞)` and tends to `0`, so `Φ X * Φ' X ≤ 0`.
  have hPhi'_lim : Tendsto Φ' atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hev : ∀ᶠ X in atTop, Φ' X ^ 2 < ε ^ 2 := by
      have h0 : Tendsto (fun X => Φ' X ^ 2) atTop (𝓝 0) := by
        simpa [hE0_eq] using hsq_lim
      exact h0.eventually (gt_mem_nhds (sq_pos_of_pos hε))
    rw [Filter.eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    refine ⟨N, fun X hX => ?_⟩
    rw [Real.dist_eq, sub_zero]
    have hsq := hN X hX
    rw [abs_lt]
    constructor <;> nlinarith
  have hprod_mono : MonotoneOn (fun X => Φ X * Φ' X) (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (f' := fun X => Φ' X * Φ' X + Φ X * Real.sinh (Φ X)) ?_ ?_ ?_
    · intro X hX
      exact ((hd X hX).1.continuousWithinAt).mul ((hd X hX).2.continuousWithinAt)
    · intro X hX
      have hmem : X ∈ Ici (0 : ℝ) := interior_subset hX
      exact ((hd X hmem).1.mono interior_subset).mul ((hd X hmem).2.mono interior_subset)
    · intro X hX
      have hsinh_nonneg : 0 ≤ Φ X * Real.sinh (Φ X) := by
        rcases le_or_gt 0 (Φ X) with h | h
        · exact mul_nonneg h (Real.sinh_nonneg_iff.mpr h)
        · have hs : Real.sinh (Φ X) < 0 := by
            have := Real.sinh_pos_iff.mpr (neg_pos.mpr h)
            rw [Real.sinh_neg] at this
            linarith
          exact mul_nonneg_of_nonpos_of_nonpos h.le hs.le
      nlinarith [sq_nonneg (Φ' X)]
  have hprod_nonpos : ∀ X, 0 ≤ X → Φ X * Φ' X ≤ 0 := by
    intro X hX
    have hprod_lim : Tendsto (fun t => Φ t * Φ' t) atTop (𝓝 0) := by
      simpa using hlim.mul hPhi'_lim
    exact ge_of_tendsto hprod_lim ((eventually_ge_atTop X).mono fun t ht =>
      hprod_mono hX (le_trans hX ht) ht)
  have hPhi'_eq : ∀ X, 0 ≤ X → Φ' X = -2 * Real.sinh (Φ X / 2) := by
    intro X hX
    have hsq := hPhi'_sq X hX
    have hle := hprod_nonpos X hX
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
    · by_cases h0 : Φ X = 0
      · rw [h0] at hpos ⊢
        simp [hpos]
      · exfalso
        have hmul_pos : 0 < Φ X * Real.sinh (Φ X / 2) := by
          rcases lt_or_gt_of_ne h0 with hlt | hgt
          · have hs : Real.sinh (Φ X / 2) < 0 := by
              have := Real.sinh_pos_iff.mpr (by linarith : 0 < -(Φ X / 2))
              rw [Real.sinh_neg] at this
              linarith
            exact mul_pos_of_neg_of_neg hlt hs
          · exact mul_pos hgt (Real.sinh_pos_iff.mpr (by linarith))
        rw [hpos] at hle
        nlinarith
    · linarith
  -- Step 4: `F(X) = exp X * tanh(Φ X / 4)` has derivative `0` on `[0, ∞)`.
  let F (X : ℝ) : ℝ := Real.exp X * Real.tanh (Φ X / 4)
  have hF_deriv : ∀ X, 0 ≤ X → HasDerivWithinAt F 0 (Ici 0) X := by
    intro X hX
    have hd_Phi4 : HasDerivWithinAt (fun t => Φ t / 4) (Φ' X / 4) (Ici 0) X :=
      (hd X hX).1.div_const 4
    have hd_tanh : HasDerivWithinAt (fun t => Real.tanh (Φ t / 4))
        (1 / Real.cosh (Φ X / 4) ^ 2 * (Φ' X / 4)) (Ici 0) X := by
      simpa [Function.comp_def] using
        (hasDerivAt_tanh (Φ X / 4)).comp_hasDerivWithinAt X hd_Phi4
    have hd_exp : HasDerivWithinAt Real.exp (Real.exp X) (Ici 0) X :=
      (Real.hasDerivAt_exp X).hasDerivWithinAt
    have hmul := hd_exp.mul hd_tanh
    have hzero : Real.exp X * Real.tanh (Φ X / 4) +
        Real.exp X * (1 / Real.cosh (Φ X / 4) ^ 2 * (Φ' X / 4)) = 0 := by
      have hc : (Real.cosh (Φ X / 4)) ≠ 0 := (Real.cosh_pos _).ne'
      have hsinh2 : Real.sinh (Φ X / 2) = 2 * Real.sinh (Φ X / 4) * Real.cosh (Φ X / 4) := by
        have h1 : Φ X / 2 = Φ X / 4 + Φ X / 4 := by ring
        rw [h1, Real.sinh_add]
        ring
      rw [hPhi'_eq X hX, hsinh2, Real.tanh_eq_sinh_div_cosh]
      field_simp [hc]
      ring
    rwa [hzero] at hmul
  have hF_const : ∀ X, 0 ≤ X → F X = F 0 := isConst_of_hasDerivWithinAt_zero_Ici hF_deriv
  refine ⟨hPhi'_eq, fun X hX => ?_⟩
  have hF := hF_const X hX
  dsimp [F] at hF
  rw [Real.exp_zero, one_mul] at hF
  have htanh : Real.tanh (Φ X / 4) = Real.tanh (Φ 0 / 4) * Real.exp (-X) := by
    rw [← hF, Real.exp_neg]
    have hexp : Real.exp X ≠ 0 := (Real.exp_pos X).ne'
    field_simp [hexp]
  unfold gcProfile
  rw [← htanh, one_add_tanh_div_one_sub_tanh, Real.log_exp]
  ring

end Helpers

/-- **The potential–`g`–charge bridge** (Tokmakoff, Section 6.7, made two-sided): `Φ₀ ↦ tanh(Φ₀/4)`
maps `ℝ` into `(-1, 1)` with two-sided inverse `g ↦ 2 ln((1 + g)/(1 - g))` (`= 4 artanh g`);
`g ↦ 4g/(1 - g²)` maps `(-1, 1)` onto `ℝ` with two-sided inverse `h ↦ h/(2 + √(4 + h²))`, which
maps `ℝ` into `(-1, 1)`; and `4 tanh(Φ₀/4)/(1 - tanh²(Φ₀/4)) = 2 sinh(Φ₀/2)` for every real `Φ₀`.

Source: Tokmakoff, Section 6.7. -/
public theorem potential_g_charge_bridge :
    (∀ Φ₀ : ℝ, Real.tanh (Φ₀ / 4) ∈ Ioo (-1) 1 ∧
        2 * Real.log ((1 + Real.tanh (Φ₀ / 4)) / (1 - Real.tanh (Φ₀ / 4))) = Φ₀) ∧
      (∀ g ∈ Ioo (-1 : ℝ) 1, Real.tanh (2 * Real.log ((1 + g) / (1 - g)) / 4) = g) ∧
      (∀ h : ℝ, h / (2 + Real.sqrt (4 + h ^ 2)) ∈ Ioo (-1) 1 ∧
        4 * (h / (2 + Real.sqrt (4 + h ^ 2))) / (1 - (h / (2 + Real.sqrt (4 + h ^ 2))) ^ 2) = h) ∧
      (∀ g ∈ Ioo (-1 : ℝ) 1, 4 * g / (1 - g ^ 2) / (2 + Real.sqrt (4 + (4 * g / (1 - g ^ 2)) ^ 2))
        = g) ∧
      ∀ Φ₀ : ℝ, 4 * Real.tanh (Φ₀ / 4) / (1 - Real.tanh (Φ₀ / 4) ^ 2) = 2 * Real.sinh (Φ₀ / 2) := by
  refine ⟨fun Φ₀ => ⟨tanh_mem_Ioo _, ?_⟩, fun g hg => ?_,
    fun h => ⟨charge_to_g_mem_Ioo h, charge_of_g_of_charge h⟩,
    fun g hg => g_of_charge_of_g hg, charge_of_tanh⟩
  · rw [one_add_tanh_div_one_sub_tanh, Real.log_exp]
    ring
  · have hu : 0 < (1 + g) / (1 - g) := div_pos (by linarith [hg.1]) (by linarith [hg.2])
    have harg : 2 * Real.log ((1 + g) / (1 - g)) / 4 = Real.log ((1 + g) / (1 - g)) / 2 := by ring
    rw [harg, tanh_half_log hu]
    have h1m : 1 - g ≠ 0 := by linarith [hg.2]
    field_simp [h1m]
    ring

/-- **Surface-potential identities** (Tokmakoff, Section 6.7, corrected reading): for every real
`Φ₀` and `g = tanh(Φ₀/4)`, `exp(-Φ₀/2) = (1 - g)/(1 + g)`; and for every `g > 0`,
`(1 - g)/(1 + g) = -tanh(ln g / 2)`. (The printed chain equals `exp(-Φ₀/2)`, not `g`.)

Source: Tokmakoff, Section 6.7. -/
public theorem surface_potential_identities :
    (∀ Φ₀ : ℝ, Real.exp (-Φ₀ / 2) = (1 - Real.tanh (Φ₀ / 4)) / (1 + Real.tanh (Φ₀ / 4))) ∧
      ∀ g : ℝ, 0 < g → (1 - g) / (1 + g) = -Real.tanh (Real.log g / 2) := by
  refine ⟨fun Φ₀ => ?_, fun g hg => ?_⟩
  · rw [one_sub_tanh_div_one_add_tanh]
    congr 1
    ring
  · rw [tanh_half_log hg]
    ring

/-- **Reduction to the dimensionless equation** (Tokmakoff, Section 6.7): for `e, ε, k_B, T, C₀ > 0`
and `λ = λ_D`, if on `[0, ∞)` `ψ` has within-derivative `ψ'` and `ψ'` has within-derivative
`(2 e C₀ / ε) sinh(e ψ(x) / (k_B T))`, then on `[0, ∞)` the rescaled potential
`Φ(X) = e ψ(λ X) / (k_B T)` has within-derivative `Φ'(X) = e λ ψ'(λ X) / (k_B T)` and `Φ'` has
within-derivative `sinh Φ(X)`; conversely, if for some `λ > 0` such a `ψ` with `ψ(x₁) ≠ 0` at
some `x₁ ≥ 0` makes `Φ'` have within-derivative `sinh Φ` on `[0, ∞)`, then `λ = λ_D`.

Source: Tokmakoff, Section 6.7. -/
public theorem reduced_equation_iff_debye (e ε kB T C₀ : ℝ) (he : 0 < e) (hε : 0 < ε)
    (hkB : 0 < kB) (hT : 0 < T) (hC : 0 < C₀) (ψ ψ' : ℝ → ℝ)
    (hψ : ∀ x, 0 ≤ x → HasDerivWithinAt ψ (ψ' x) (Ici 0) x ∧
      HasDerivWithinAt ψ' (2 * e * C₀ / ε * Real.sinh (e * ψ x / (kB * T))) (Ici 0) x) :
    (∀ X, 0 ≤ X →
      HasDerivWithinAt (fun X => e * ψ (debye e ε kB T C₀ * X) / (kB * T))
        (e * debye e ε kB T C₀ * ψ' (debye e ε kB T C₀ * X) / (kB * T)) (Ici 0) X ∧
      HasDerivWithinAt (fun X => e * debye e ε kB T C₀ * ψ' (debye e ε kB T C₀ * X) / (kB * T))
        (Real.sinh (e * ψ (debye e ε kB T C₀ * X) / (kB * T))) (Ici 0) X) ∧
      ∀ lam : ℝ, 0 < lam → (∃ x₁, 0 ≤ x₁ ∧ ψ x₁ ≠ 0) →
        (∀ X, 0 ≤ X → HasDerivWithinAt (fun X => e * lam * ψ' (lam * X) / (kB * T))
          (Real.sinh (e * ψ (lam * X) / (kB * T))) (Ici 0) X) →
        lam = debye e ε kB T C₀ := by
  have hD_pos : 0 < debye e ε kB T C₀ := by unfold debye; positivity
  have hD_sq : debye e ε kB T C₀ ^ 2 = ε * kB * T / (2 * e ^ 2 * C₀) := by
    unfold debye
    exact Real.sq_sqrt (by positivity)
  have hchain : ∀ (lam : ℝ), 0 < lam → ∀ X, 0 ≤ X →
      HasDerivWithinAt (fun t => e * ψ (lam * t) / (kB * T))
        (e * lam * ψ' (lam * X) / (kB * T)) (Ici 0) X ∧
      HasDerivWithinAt (fun t => e * lam * ψ' (lam * t) / (kB * T))
        (2 * e ^ 2 * C₀ * lam ^ 2 / (ε * kB * T) * Real.sinh (e * ψ (lam * X) / (kB * T)))
        (Ici 0) X := by
    intro lam hlam X hX
    have hmaps : MapsTo (fun t => lam * t) (Ici 0) (Ici 0) :=
      fun t ht => mul_nonneg hlam.le ht
    have hscale : HasDerivWithinAt (fun t => lam * t) lam (Ici 0) X := by
      simpa using (hasDerivWithinAt_id X (Ici 0)).const_mul lam
    obtain ⟨hd1, hd2⟩ := hψ (lam * X) (mul_nonneg hlam.le hX)
    have h1 := ((hd1.comp X hscale hmaps).const_mul e).div_const (kB * T)
    have h1_val : e * (ψ' (lam * X) * lam) / (kB * T) = e * lam * ψ' (lam * X) / (kB * T) := by
      ring
    have h2 := ((hd2.comp X hscale hmaps).const_mul (e * lam)).div_const (kB * T)
    have h2_val : e * lam * (2 * e * C₀ / ε * Real.sinh (e * ψ (lam * X) / (kB * T)) * lam) /
        (kB * T) =
        2 * e ^ 2 * C₀ * lam ^ 2 / (ε * kB * T) * Real.sinh (e * ψ (lam * X) / (kB * T)) := by
      field_simp [hε.ne', hkB.ne', hT.ne']
    rw [h1_val] at h1
    rw [h2_val] at h2
    exact ⟨h1, h2⟩
  constructor
  · intro X hX
    obtain ⟨h1, h2⟩ := hchain (debye e ε kB T C₀) hD_pos X hX
    have hcoeff : 2 * e ^ 2 * C₀ * debye e ε kB T C₀ ^ 2 / (ε * kB * T) = 1 := by
      rw [hD_sq]
      field_simp [he.ne', hε.ne', hkB.ne', hT.ne', hC.ne']
    rw [hcoeff, one_mul] at h2
    exact ⟨h1, h2⟩
  · intro lam hlam ⟨x₁, hx₁, hψ₁⟩ hode
    let X₁ : ℝ := x₁ / lam
    have hX₁ : 0 ≤ X₁ := div_nonneg hx₁ hlam.le
    have hmulX₁ : lam * X₁ = x₁ := mul_div_cancel₀ x₁ hlam.ne'
    have h1 := (hchain lam hlam X₁ hX₁).2
    have h2 := hode X₁ hX₁
    have heq : 2 * e ^ 2 * C₀ * lam ^ 2 / (ε * kB * T) * Real.sinh (e * ψ (lam * X₁) / (kB * T)) =
        Real.sinh (e * ψ (lam * X₁) / (kB * T)) :=
      (h1.derivWithin (uniqueDiffOn_Ici 0 X₁ hX₁)).symm.trans
        (h2.derivWithin (uniqueDiffOn_Ici 0 X₁ hX₁))
    rw [hmulX₁] at heq
    have harg_ne : e * ψ x₁ / (kB * T) ≠ 0 := by
      have hnum : e * ψ x₁ ≠ 0 := mul_ne_zero he.ne' hψ₁
      exact div_ne_zero hnum (mul_pos hkB hT).ne'
    have hsinh_ne : Real.sinh (e * ψ x₁ / (kB * T)) ≠ 0 := Real.sinh_ne_zero.mpr harg_ne
    have hcoeff_one : 2 * e ^ 2 * C₀ * lam ^ 2 / (ε * kB * T) = 1 := by
      apply mul_right_cancel₀ hsinh_ne
      simpa using heq
    have hlam_sq : lam ^ 2 = debye e ε kB T C₀ ^ 2 := by
      rw [hD_sq]
      have hden1 : ε * kB * T ≠ 0 := by positivity
      have hden2 : 2 * e ^ 2 * C₀ ≠ 0 := by positivity
      have hmul := (div_eq_iff hden1).mp hcoeff_one
      rw [one_mul] at hmul
      exact (eq_div_iff hden2).mpr (by linarith)
    nlinarith

/-- **Prescribed surface potential** (Gouy 1910, Chapman 1913; Tokmakoff, Section 6.7): for every
real `Φ₀`, with `g = tanh(Φ₀ / 4)`, the profile `gcProfile g` (with its derivative) is a decaying
solution of `Φ_XX = sinh Φ` on `[0, ∞)` with `Φ(0) = Φ₀`, and every decaying solution `Φ` with
`Φ(0) = Φ₀` (and any derivative `Φ'`) equals `gcProfile g` on `[0, ∞)`.

Source: Tokmakoff, Section 6.7, after Gouy (1910) and Chapman (1913). -/
public theorem existsUnique_potential (Φ₀ : ℝ) :
    (∃ Φ' : ℝ → ℝ, IsDecayingPBSolution (gcProfile (Real.tanh (Φ₀ / 4))) Φ') ∧
      gcProfile (Real.tanh (Φ₀ / 4)) 0 = Φ₀ ∧
      ∀ Φ Φ' : ℝ → ℝ, IsDecayingPBSolution Φ Φ' → Φ 0 = Φ₀ →
        ∀ X, 0 ≤ X → Φ X = gcProfile (Real.tanh (Φ₀ / 4)) X := by
  have hsol := gcProfile_isDecayingPBSolution (tanh_mem_Ioo (Φ₀ / 4))
  refine ⟨⟨_, hsol.1⟩, ?_, fun Φ Φ' hΦ hΦ0 X hX => ?_⟩
  · unfold gcProfile
    simp only [neg_zero, Real.exp_zero, mul_one]
    exact (potential_g_charge_bridge.1 Φ₀).2
  · rw [(isDecayingPBSolution_eq_gcProfile hΦ).2 X hX, hΦ0]

/-- **Prescribed surface charge** (labelled extension of Tokmakoff, Section 6.7): for every real
`h`, with `g = h / (2 + √(4 + h²))`, the profile `gcProfile g` has a derivative `Φ'` making it a
decaying solution of `Φ_XX = sinh Φ` on `[0, ∞)` with `-Φ'(0) = h`, and every decaying solution
`Φ` with derivative `Φ'` and `-Φ'(0) = h` equals `gcProfile g` on `[0, ∞)`.

Source: Tokmakoff, Section 6.7, after Gouy (1910) and Chapman (1913). -/
public theorem existsUnique_charge (h : ℝ) :
    (∃ Φ' : ℝ → ℝ, IsDecayingPBSolution (gcProfile (h / (2 + Real.sqrt (4 + h ^ 2)))) Φ' ∧
        -Φ' 0 = h) ∧
      ∀ Φ Φ' : ℝ → ℝ, IsDecayingPBSolution Φ Φ' → -Φ' 0 = h →
        ∀ X, 0 ≤ X → Φ X = gcProfile (h / (2 + Real.sqrt (4 + h ^ 2))) X := by
  have hg := charge_to_g_mem_Ioo h
  have hsol := gcProfile_isDecayingPBSolution hg
  refine ⟨⟨_, hsol.1, by rw [hsol.2, charge_of_g_of_charge h]⟩, fun Φ Φ' hΦ hch X hX => ?_⟩
  obtain ⟨hderiv0, heq⟩ := isDecayingPBSolution_eq_gcProfile hΦ
  have hsinh0 : 2 * Real.sinh (Φ 0 / 2) = h := by
    have h0 := hderiv0 0 (le_refl 0)
    linarith
  have htanh_eq : Real.tanh (Φ 0 / 4) = h / (2 + Real.sqrt (4 + h ^ 2)) := by
    have hbr := charge_of_tanh (Φ 0)
    rw [hsinh0] at hbr
    have hinv := g_of_charge_of_g (tanh_mem_Ioo (Φ 0 / 4))
    dsimp only at hinv
    rw [hbr] at hinv
    exact hinv.symm
  rw [heq X hX, htanh_eq]

end WantedExt.Biology.Biophysics.GouyChapmanWanted
