/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.W12StabLogRate3D
public import MathlibExt.Analysis.Scattering.W12StabExample3D

/-!
# The logarithmic rate applied to a rough pair (SB6f)

`stability_w12_log_rate` (`W12StabLogRate3D`) asks, besides `γ_j ∈ W^{1,2}` with
`c ≤ γ_j ≤ C` and `γ_j = 1` off `B_R`, for an `L²` translation modulus of order `s > 0` on
`a_j = ∇ log √γ_j`: `‖a_j(· − z) − a_j‖₂ ≤ M ‖z‖^s`. This file shows that these hypotheses hold
together on a rough, non-Lipschitz pair, by applying the theorem to `γ₁ = 1` and
`γ₂ = β = 1 + ψ ‖x‖^{1/2}/4` (`betaW`, the AH97b rough background, `RoughJumpWitness3D`), with
`s = 1/2`.

`β` is Hölder of order `1/2` and not Lipschitz (`not_lipschitz_betaW`), and `∇ log β ~ ‖x‖^{-1/2}`
at the origin, so `∇ log β ∉ H¹`: the modulus of order `1/2` is a real condition here, not a
consequence of smoothness.

## Route to the modulus (`exists_modulus_half`)

For a field `h` with support in `B̄_1`, `‖h x‖ ≤ C ‖x‖^{-1/2}`, and the weighted Lipschitz bound
`‖h x − h y‖ ≤ C ‖x − y‖ ‖x‖^{-3/2}` when `‖x‖ < 2`, `‖x − y‖ ≤ ‖x‖/2`, one has, for
`0 < r = ‖z‖ ≤ 1`, pointwise `‖h(x − z) − h x‖² ≤ 6 C² r (w(x − z) + w(x))` with the integrable
weight `w = 1_{B_3} ‖·‖^{-2}`:
* near the origin (`‖x‖ < 2r`) use `‖h‖² ≤ C² ‖·‖^{-1} ≤ 3r C² ‖·‖^{-2}`;
* away from it, the Lipschitz bound gives `C² r² ‖x‖^{-3} ≤ (C² r/2) ‖x‖^{-2}`.
Integrating gives `≤ 12 C² ‖w‖₁ r`. For `r > 1` the trivial bound `2‖h‖₂` suffices.

The two pointwise bounds for `a = (2β)⁻¹ ∇β` come from the explicit form of `∇β` (`dphiW`),
Lipschitz bounds for the bump `ψ` and its gradient (compact support), and the scalar estimate
`|p⁻³ − q⁻³| q² ≤ 8 r p⁻³` for `p = √‖x‖`, `q = √‖y‖` (`scalar_facts`).

## Main results

* `exists_modulus_half`: the abstract modulus lemma above.
* `habA_betaW_modulus`: `a = habA betaW dphiW` has a modulus of order `1/2`.
* `stability_w12_log_rate_betaW`: `stability_w12_log_rate` with `γ₁ = 1`, `γ₂ = β`, `s = 1/2`,
  on the box of side `6`: there are `C₀, δ₀ > 0` with
  `e^{-K} ‖a₁ − a₂‖₂² ≤ C₀ (log 1/δ)^{-1/4608}` whenever the weak DtN maps are `δ`-close,
  `0 < δ ≤ δ₀`. No hypothesis is left on the pair.
* `integral_dA_betaW_pos`: the left side is not zero (`a₁ − a₂ ≠ 0` on `B_{1/2} \ {0}`).
* `not_hasWeakDtNDistLe_betaW`: hence the data of `1` and `β` are not `δ`-close for `δ` small:
  the conclusion has content.

The class is `W^{1,2}` with an order-`s` `L²` translation modulus on `∇ log γ`
(roughly `log γ ∈ B^{1+s}_{2,∞}`), not bare `W^{1,2}`; the constants `C₀, δ₀` are existential;
the data live on a cube containing `supp(γ − 1)`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.W12StabLogRateExample3D

open MeasureTheory Filter Set Metric Topology
open scoped ENNReal
open MathlibExt.Analysis.Scattering.HabermanLogRatioTest3D
open MathlibExt.Analysis.Scattering.W12LogRatioTest3D
open MathlibExt.Analysis.Scattering.RoughJumpWitness3D
open MathlibExt.Analysis.Scattering.W12StabEnergy3D
open MathlibExt.Analysis.Scattering.W12StabFinal3D
open MathlibExt.Analysis.Scattering.W12StabDataError3D
open MathlibExt.Analysis.Scattering.W12StabCutExplicit3D
open MathlibExt.Analysis.Scattering.W12StabLogRate3D
open MathlibExt.Analysis.Scattering.W12StabExample3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! ## The weight `1_{B_3} ‖x‖^{-2}` -/

/-- The weight `w(x) = 1_{B_3}(x) ‖x‖^{-2}`. -/
def wB3 (x : R3) : ℝ := (ball (0 : R3) 3).indicator (fun y => ‖y‖ ^ (-2 : ℝ)) x

theorem wB3_nonneg (x : R3) : 0 ≤ wB3 x :=
  indicator_nonneg (fun y _ => by positivity) x

theorem wB3_of_lt {x : R3} (hx : ‖x‖ < 3) : wB3 x = ‖x‖ ^ (-2 : ℝ) :=
  indicator_of_mem (mem_ball_zero_iff.mpr hx) _

theorem measurable_wB3 : Measurable wB3 :=
  (measurable_norm.pow_const _).indicator measurableSet_ball

/-- `‖x‖^{-2}` is integrable on `B_3 ⊂ ℝ³`. -/
theorem integrable_wB3 : Integrable wB3 volume := by
  unfold wB3
  rw [integrable_indicator_iff measurableSet_ball]
  refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := 2) (by norm_num) (by norm_num)
    (Eventually.of_forall fun x => ?_) (measurable_norm.pow_const _).aestronglyMeasurable
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), one_mul]

/-! ## Real-power bookkeeping -/

theorem sq_mul_rpow_neg_half (C : ℝ) {n : ℝ} (hn : 0 ≤ n) :
    (C * n ^ (-1 / 2 : ℝ)) ^ 2 = C ^ 2 * n ^ (-1 : ℝ) := by
  rw [mul_pow, ← Real.rpow_natCast (n ^ (-1 / 2 : ℝ)), ← Real.rpow_mul hn]; norm_num

theorem sq_mul_rpow_neg_three_half (C r : ℝ) {n : ℝ} (hn : 0 ≤ n) :
    (C * r * n ^ (-3 / 2 : ℝ)) ^ 2 = C ^ 2 * r ^ 2 * n ^ (-3 : ℝ) := by
  rw [mul_pow, mul_pow, ← Real.rpow_natCast (n ^ (-3 / 2 : ℝ)), ← Real.rpow_mul hn]; norm_num

theorem rpow_neg_one_le {n r : ℝ} (hn : 0 ≤ n) (hnr : n ≤ r) :
    n ^ (-1 : ℝ) ≤ r * n ^ (-2 : ℝ) := by
  rcases hn.eq_or_lt with h0 | hn
  · rw [← h0, Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num), mul_zero]
  have he : n ^ (-1 : ℝ) = n ^ (-2 : ℝ) * n := by
    rw [← Real.rpow_add_one hn.ne']; norm_num
  rw [he]
  nlinarith [Real.rpow_nonneg hn.le (-2 : ℝ)]

theorem rpow_neg_half_eq {n : ℝ} (hn : 0 ≤ n) : n ^ (-1 / 2 : ℝ) = (√n)⁻¹ := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hn]; norm_num

theorem rpow_neg_three_half_eq {n : ℝ} (hn : 0 ≤ n) : n ^ (-3 / 2 : ℝ) = (√n ^ 3)⁻¹ := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hn, ← Real.rpow_neg hn]; norm_num

/-! ## The abstract modulus lemma -/

section Modulus

variable {h : R3 → R3} {C₁ C₂ : ℝ}

/-- The pointwise bound behind the modulus, for `0 < ‖z‖ ≤ 1`. -/
theorem pointwise_mod (hS : ∀ x, 1 ≤ ‖x‖ → h x = 0)
    (hB : ∀ x, ‖h x‖ ≤ C₁ * ‖x‖ ^ (-1 / 2 : ℝ))
    (hP : ∀ x y, ‖x‖ < 2 → ‖x - y‖ ≤ ‖x‖ / 2 →
      ‖h x - h y‖ ≤ C₂ * ‖x - y‖ * ‖x‖ ^ (-3 / 2 : ℝ))
    {z : R3} (hz0 : 0 < ‖z‖) (hz1 : ‖z‖ ≤ 1) (x : R3) :
    ‖h (x - z) - h x‖ ^ 2 ≤ 6 * (C₁ ^ 2 + C₂ ^ 2) * ‖z‖ * (wB3 (x - z) + wB3 x) := by
  have hw1 := wB3_nonneg (x - z)
  have hw2 := wB3_nonneg x
  have hC₁ := sq_nonneg C₁
  have hC₂ := sq_nonneg C₂
  have hxz : ‖x - z‖ ≤ ‖x‖ + ‖z‖ := norm_sub_le _ _
  have hxz' : ‖x‖ - ‖z‖ ≤ ‖x - z‖ := by have := norm_sub_norm_le x z; linarith
  have hsq : ∀ y, ‖h y‖ ^ 2 ≤ C₁ ^ 2 * ‖y‖ ^ (-1 : ℝ) := fun y => by
    rw [← sq_mul_rpow_neg_half _ (norm_nonneg y)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hB y) 2
  have hA : 0 ≤ C₁ ^ 2 * ‖z‖ * wB3 (x - z) := by positivity
  have hA' : 0 ≤ C₁ ^ 2 * ‖z‖ * wB3 x := by positivity
  have hA'' : 0 ≤ C₂ ^ 2 * ‖z‖ * wB3 (x - z) := by positivity
  have hA''' : 0 ≤ C₂ ^ 2 * ‖z‖ * wB3 x := by positivity
  by_cases hnear : ‖x‖ < 2 * ‖z‖
  · have h1 : ‖x - z‖ ^ (-1 : ℝ) ≤ 3 * ‖z‖ * wB3 (x - z) := by
      rw [wB3_of_lt (by linarith)]; exact rpow_neg_one_le (norm_nonneg _) (by linarith)
    have h2 : ‖x‖ ^ (-1 : ℝ) ≤ 2 * ‖z‖ * wB3 x := by
      rw [wB3_of_lt (by linarith)]; exact rpow_neg_one_le (norm_nonneg _) (by linarith)
    have h1' := (hsq (x - z)).trans (mul_le_mul_of_nonneg_left h1 hC₁)
    have h2' := (hsq x).trans (mul_le_mul_of_nonneg_left h2 hC₁)
    have := sq_norm_sub_le (h (x - z)) (h x)
    nlinarith
  push Not at hnear
  by_cases hfar : 2 ≤ ‖x‖
  · rw [hS x (by linarith), hS (x - z) (by linarith), sub_self, norm_zero,
      zero_pow two_ne_zero]
    exact mul_nonneg (by positivity) (add_nonneg hw1 hw2)
  push Not at hfar
  have hn : 0 < ‖x‖ := by linarith
  have hP' := hP x (x - z) hfar (by rw [sub_sub_cancel]; linarith)
  rw [sub_sub_cancel] at hP'
  have hsq' : ‖h (x - z) - h x‖ ^ 2 ≤ C₂ ^ 2 * ‖z‖ ^ 2 * ‖x‖ ^ (-3 : ℝ) := by
    rw [norm_sub_rev, ← sq_mul_rpow_neg_three_half _ _ (norm_nonneg x)]
    exact pow_le_pow_left₀ (norm_nonneg _) hP' 2
  have h3 : ‖x‖ ^ (-3 : ℝ) ≤ (2 * ‖z‖)⁻¹ * ‖x‖ ^ (-2 : ℝ) := by
    rw [show (-3 : ℝ) = -2 + -1 by norm_num, Real.rpow_add hn, Real.rpow_neg_one, mul_comm]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) hnear) (by positivity)
  have hw : ‖x‖ ^ (-2 : ℝ) = wB3 x := (wB3_of_lt (by linarith)).symm
  have h4 : C₂ ^ 2 * ‖z‖ ^ 2 * ((2 * ‖z‖)⁻¹ * ‖x‖ ^ (-2 : ℝ)) = C₂ ^ 2 * ‖z‖ / 2 * wB3 x := by
    rw [hw]; field_simp
  have h5 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ C₂ ^ 2 * ‖z‖ ^ 2)
  rw [h4] at h5
  nlinarith

/-- **An `L²` translation modulus of order `1/2`** for a field with support in `B̄_1`,
`‖h x‖ ≤ C₁ ‖x‖^{-1/2}` and `‖h x − h y‖ ≤ C₂ ‖x − y‖ ‖x‖^{-3/2}` (`‖x‖ < 2`,
`‖x − y‖ ≤ ‖x‖/2`). -/
theorem exists_modulus_half (hm : Measurable h) (hL2 : MemLp h 2 volume)
    (hS : ∀ x, 1 ≤ ‖x‖ → h x = 0)
    (hB : ∀ x, ‖h x‖ ≤ C₁ * ‖x‖ ^ (-1 / 2 : ℝ))
    (hP : ∀ x y, ‖x‖ < 2 → ‖x - y‖ ≤ ‖x‖ / 2 →
      ‖h x - h y‖ ≤ C₂ * ‖x - y‖ * ‖x‖ ^ (-3 / 2 : ℝ)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : R3, ∫⁻ x, ENNReal.ofReal (‖h (x - z) - h x‖ ^ 2) ≤
      ENNReal.ofReal ((M * ‖z‖ ^ (1 / 2 : ℝ)) ^ 2) := by
  set I := ∫ x, wB3 x with hI
  have hI0 : 0 ≤ I := integral_nonneg wB3_nonneg
  have hIl : ∫⁻ x, ENNReal.ofReal (wB3 x) = ENNReal.ofReal I :=
    (ofReal_integral_eq_lintegral_ofReal integrable_wB3 (Eventually.of_forall wB3_nonneg)).symm
  set A := ∫ y, ‖h y‖ ^ 2 with hA
  set K := 12 * (C₁ ^ 2 + C₂ ^ 2) * I with hK
  have hK0 : 0 ≤ K := by positivity
  set M := max (√K) (2 * √A) with hM
  refine ⟨M, le_max_of_le_right (by positivity), fun z => ?_⟩
  have hsqr : (M * ‖z‖ ^ (1 / 2 : ℝ)) ^ 2 = M ^ 2 * ‖z‖ := by
    rw [mul_pow, ← Real.sqrt_eq_rpow, Real.sq_sqrt (norm_nonneg _)]
  rcases (norm_nonneg z).eq_or_lt with hz | hz
  · have hz0 : z = 0 := norm_eq_zero.mp hz.symm
    subst hz0
    simp
  have hmw : Measurable fun x => ENNReal.ofReal (wB3 x) := measurable_wB3.ennreal_ofReal
  have hmw' : Measurable fun x => ENNReal.ofReal (wB3 (x - z)) :=
    hmw.comp (measurable_id.sub_const z)
  rcases le_or_gt ‖z‖ 1 with hz1 | hz1
  · set c := 6 * (C₁ ^ 2 + C₂ ^ 2) * ‖z‖ with hc
    have hc0 : 0 ≤ c := by positivity
    calc ∫⁻ x, ENNReal.ofReal (‖h (x - z) - h x‖ ^ 2)
        ≤ ∫⁻ x, (ENNReal.ofReal c * ENNReal.ofReal (wB3 (x - z)) +
            ENNReal.ofReal c * ENNReal.ofReal (wB3 x)) := by
          refine lintegral_mono fun x => ?_
          have hw1 := wB3_nonneg (x - z)
          have hw2 := wB3_nonneg x
          rw [← ENNReal.ofReal_mul hc0, ← ENNReal.ofReal_mul hc0,
            ← ENNReal.ofReal_add (by positivity) (by positivity), ← mul_add]
          exact ENNReal.ofReal_le_ofReal (pointwise_mod hS hB hP hz hz1 x)
      _ = ENNReal.ofReal c * ENNReal.ofReal I + ENNReal.ofReal c * ENNReal.ofReal I := by
          rw [lintegral_add_left (hmw'.const_mul _), lintegral_const_mul _ hmw',
            lintegral_const_mul _ hmw,
            lintegral_sub_right_eq_self (fun x => ENNReal.ofReal (wB3 x)) z, hIl]
      _ = ENNReal.ofReal (K * ‖z‖) := by
          rw [← ENNReal.ofReal_mul hc0, ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          rw [hc, hK]; ring
      _ ≤ ENNReal.ofReal ((M * ‖z‖ ^ (1 / 2 : ℝ)) ^ 2) := by
          rw [hsqr]
          apply ENNReal.ofReal_le_ofReal
          have : K ≤ M ^ 2 := by
            calc K = √K ^ 2 := (Real.sq_sqrt hK0).symm
              _ ≤ M ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_left _ _) 2
          exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
  · refine (lintegral_translate_sub_le hm hL2 z).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hsqr]
    calc (2 * √A) ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (by positivity) (le_max_right _ _) 2
      _ ≤ M ^ 2 * ‖z‖ := le_mul_of_one_le_right (by positivity) hz1.le

end Modulus

/-! ## Scalar facts for `p = √‖x‖`, `q = √‖y‖`, `r = ‖x − y‖` -/

theorem abs_cube_sub_le {p q r : ℝ} (hp : 0 < p) (hq : 0 < q) (hd : |q ^ 2 - p ^ 2| ≤ r)
    (hpq : p ≤ 2 * q) : |q ^ 3 - p ^ 3| ≤ 8 * r * q := by
  have hd' := abs_le.mp hd
  rcases le_total p q with h | h
  · have hn : 0 ≤ q ^ 3 - p ^ 3 := by nlinarith [pow_le_pow_left₀ hp.le h 3]
    rw [abs_of_nonneg hn]
    have h1 : (q - p) * q ≤ r := by nlinarith [mul_nonneg (sub_nonneg.2 h) hp.le]
    have h2 : q ^ 3 - p ^ 3 ≤ 3 * q * ((q - p) * q) := by
      nlinarith [mul_nonneg (sq_nonneg (q - p)) (by positivity : 0 ≤ 2 * q + p)]
    nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 3 * q),
      mul_nonneg (by linarith [(abs_nonneg _).trans hd] : 0 ≤ r) hq.le]
  · have hn : q ^ 3 - p ^ 3 ≤ 0 := by nlinarith [pow_le_pow_left₀ hq.le h 3]
    rw [abs_of_nonpos hn]
    have h1 : (p - q) * p ≤ r := by nlinarith [mul_nonneg (sub_nonneg.2 h) hq.le]
    have h2 : p ^ 3 - q ^ 3 ≤ 3 * p * ((p - q) * p) := by
      nlinarith [mul_nonneg (sq_nonneg (p - q)) (by positivity : 0 ≤ 2 * p + q)]
    have hr0 : 0 ≤ r := (abs_nonneg _).trans hd
    nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 3 * p),
      mul_le_mul_of_nonneg_left hpq (by positivity : 0 ≤ 3 * r)]

theorem scalar_facts {p q r : ℝ} (hp : 0 < p) (hq : 0 < q) (hp2 : p ^ 2 < 2)
    (hd : |q ^ 2 - p ^ 2| ≤ r) (hr : r ≤ p ^ 2 / 2) :
    p < 2 ∧ q < 2 ∧ r / p ≤ 2 * (r / p ^ 3) ∧ r ≤ 4 * (r / p ^ 3) ∧
      r / p ^ 2 ≤ 2 * (r / p ^ 3) ∧ |p - q| ≤ r / p ∧ q⁻¹ ≤ 2 * p⁻¹ ∧
      |(p ^ 3)⁻¹ - (q ^ 3)⁻¹| * q ^ 2 ≤ 8 * (r / p ^ 3) := by
  have hr0 : 0 ≤ r := (abs_nonneg _).trans hd
  have hd' := abs_le.mp hd
  have hqlo : p ^ 2 ≤ 2 * q ^ 2 := by linarith [hd'.1]
  have hqhi : q ^ 2 ≤ 3 := by nlinarith [hd'.2]
  have hp2' : p < 2 := by nlinarith
  have hq2 : q < 2 := by nlinarith
  have hpq2 : p ≤ 2 * q := by nlinarith
  have hp3 : 0 < p ^ 3 := by positivity
  have hp3' : p ^ 3 ≤ 4 := by nlinarith
  refine ⟨hp2', hq2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mul_div_assoc', div_le_div_iff₀ hp hp3]
    nlinarith [mul_nonneg (mul_nonneg hr0 hp.le) (by linarith : (0 : ℝ) ≤ 2 - p ^ 2)]
  · rw [mul_div_assoc', le_div_iff₀ hp3]
    nlinarith [mul_nonneg hr0 (by linarith : (0 : ℝ) ≤ 4 - p ^ 3)]
  · rw [mul_div_assoc', div_le_div_iff₀ (by positivity) hp3]
    nlinarith [mul_nonneg (mul_nonneg hr0 (sq_nonneg p)) (by linarith : (0 : ℝ) ≤ 2 - p)]
  · rw [le_div_iff₀ hp]
    calc |p - q| * p ≤ |p - q| * (p + q) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      _ = |q ^ 2 - p ^ 2| := by
          rw [← abs_of_pos (show 0 < p + q by linarith), ← abs_mul, abs_sub_comm (q ^ 2)]
          congr 1; ring
      _ ≤ r := hd
  · rw [← one_div, ← one_div, mul_one_div, div_le_div_iff₀ hq hp]; linarith
  · have hq3 : 0 < q ^ 3 := by positivity
    rw [inv_sub_inv hp3.ne' hq3.ne', abs_div, abs_of_pos (by positivity : 0 < p ^ 3 * q ^ 3)]
    have key := abs_cube_sub_le hp hq hd hpq2
    calc |q ^ 3 - p ^ 3| / (p ^ 3 * q ^ 3) * q ^ 2 ≤ 8 * r * q / (p ^ 3 * q ^ 3) * q ^ 2 := by
          gcongr
      _ = 8 * (r / p ^ 3) := by field_simp

/-- The scalar facts at two points `x, y` with `0 < ‖x‖ < 2`, `‖x − y‖ ≤ ‖x‖/2`. -/
theorem local_facts {x y : R3} (hx0 : 0 < ‖x‖) (hx2 : ‖x‖ < 2) (hxy : ‖x - y‖ ≤ ‖x‖ / 2) :
    0 < √‖x‖ ∧ 0 < √‖y‖ ∧ √‖x‖ ^ 2 = ‖x‖ ∧ √‖y‖ ^ 2 = ‖y‖ ∧
      √‖x‖ < 2 ∧ √‖y‖ < 2 ∧ ‖x - y‖ / √‖x‖ ≤ 2 * (‖x - y‖ / √‖x‖ ^ 3) ∧
      ‖x - y‖ ≤ 4 * (‖x - y‖ / √‖x‖ ^ 3) ∧
      ‖x - y‖ / √‖x‖ ^ 2 ≤ 2 * (‖x - y‖ / √‖x‖ ^ 3) ∧
      |√‖x‖ - √‖y‖| ≤ ‖x - y‖ / √‖x‖ ∧ (√‖y‖)⁻¹ ≤ 2 * (√‖x‖)⁻¹ ∧
      |(√‖x‖ ^ 3)⁻¹ - (√‖y‖ ^ 3)⁻¹| * ‖y‖ ≤ 8 * (‖x - y‖ / √‖x‖ ^ 3) := by
  have hp2 : √‖x‖ ^ 2 = ‖x‖ := Real.sq_sqrt (norm_nonneg _)
  have hq2 : √‖y‖ ^ 2 = ‖y‖ := Real.sq_sqrt (norm_nonneg _)
  have hy0 : 0 < ‖y‖ := by have := norm_sub_norm_le x y; linarith
  have hp : 0 < √‖x‖ := Real.sqrt_pos.mpr hx0
  have hq : 0 < √‖y‖ := Real.sqrt_pos.mpr hy0
  have hd : |√‖y‖ ^ 2 - √‖x‖ ^ 2| ≤ ‖x - y‖ := by
    rw [hp2, hq2]; exact (abs_norm_sub_norm_le y x).trans (norm_sub_rev y x).le
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ :=
    scalar_facts hp hq (by rw [hp2]; exact hx2) hd (by rw [hp2]; exact hxy)
  rw [hq2] at f8
  exact ⟨hp, hq, hp2, hq2, f1, f2, f3, f4, f5, f6, f7, f8⟩

/-! ## Pieces of `∇β` -/

theorem norm_smul_sub_smul_le (a b : ℝ) (u v : R3) :
    ‖a • u - b • v‖ ≤ |a| * ‖u - v‖ + |a - b| * ‖v‖ := by
  have e : a • u - b • v = a • (u - v) + (a - b) • v := by
    rw [smul_sub, sub_smul]; abel
  rw [e]
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]

theorem abs_mul_sub_mul_le (a b u v : ℝ) :
    |a * u - b * v| ≤ |a| * |u - v| + |a - b| * |v| := by
  have e : a * u - b * v = a * (u - v) + (a - b) * v := by ring
  rw [e, ← abs_mul, ← abs_mul]
  exact abs_add_le _ _

theorem exists_lipschitz_psiW : ∃ L : ℝ, 0 ≤ L ∧ ∀ x y : R3, |psiW x - psiW y| ≤ L * ‖x - y‖ := by
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport psiW.hasCompactSupport
    (psiW.contDiff (n := 1)) (by simp)
  refine ⟨K, K.2, fun x y => ?_⟩
  have := hK.dist_le_mul x y
  rwa [Real.dist_eq, dist_eq_norm] at this

theorem exists_lipschitz_gradient_psiW :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x y : R3, ‖gradient psiW x - gradient psiW y‖ ≤ L * ‖x - y‖ := by
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport
    (psiW.hasCompactSupport.fderiv (𝕜 := ℝ))
    ((psiW.contDiff (n := 2)).fderiv_right (m := 1) (by norm_num)) (by simp)
  refine ⟨K, K.2, fun x y => ?_⟩
  have := hK.dist_le_mul x y
  rw [dist_eq_norm, dist_eq_norm] at this
  have e : gradient psiW x - gradient psiW y =
      (InnerProductSpace.toDual ℝ R3).symm (fderiv ℝ psiW x - fderiv ℝ psiW y) :=
    (map_sub _ _ _).symm
  rw [e, LinearIsometryEquiv.norm_map]
  exact this

/-- `k(x) = ‖x‖^{-3/2} x`. -/
def kW (x : R3) : R3 := ‖x‖ ^ (-3 / 2 : ℝ) • x

theorem norm_kW (x : R3) : ‖kW x‖ = (√‖x‖)⁻¹ := by
  rw [kW, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    rpow_neg_three_half_eq (norm_nonneg x)]
  have hp2 : √‖x‖ ^ 2 = ‖x‖ := Real.sq_sqrt (norm_nonneg _)
  rcases eq_or_ne (√‖x‖) 0 with h | h
  · rw [h]; simp
  · nth_rewrite 2 [← hp2]
    field_simp

theorem dphiW_eq (x : R3) :
    dphiW x = (1 / 4 : ℝ) • (√‖x‖ • gradient psiW x + (psiW x * (1 / 2)) • kW x) := by
  rw [dphiW, kW, Real.sqrt_eq_rpow, smul_smul]

/-- **The weighted Lipschitz bound for `∇β`.** -/
theorem exists_hP_dphiW : ∃ K : ℝ, 0 ≤ K ∧ ∀ x y : R3, ‖x‖ < 2 → ‖x - y‖ ≤ ‖x‖ / 2 →
    ‖dphiW x - dphiW y‖ ≤ K * ‖x - y‖ * ‖x‖ ^ (-3 / 2 : ℝ) := by
  obtain ⟨G, hG⟩ := exists_bound_gradient_psiW
  obtain ⟨Lψ, hLψ0, hLψ⟩ := exists_lipschitz_psiW
  obtain ⟨Lg, hLg0, hLg⟩ := exists_lipschitz_gradient_psiW
  have hG0 : 0 ≤ G := (norm_nonneg _).trans (hG 0)
  refine ⟨(1 / 4) * (2 * G + 8 * Lg + 9 / 2 + 2 * Lψ), by positivity, fun x y hx2 hxy => ?_⟩
  rcases (norm_nonneg x).eq_or_lt with h0 | hx0
  · have hy : x - y = 0 :=
      norm_eq_zero.mp (le_antisymm (by rw [← h0] at hxy; linarith) (norm_nonneg _))
    obtain rfl := sub_eq_zero.mp hy
    simp
  have hsplit : dphiW x - dphiW y = (1 / 4 : ℝ) •
      ((√‖x‖ • gradient psiW x - √‖y‖ • gradient psiW y) +
        ((psiW x * (1 / 2)) • kW x - (psiW y * (1 / 2)) • kW y)) := by
    rw [dphiW_eq, dphiW_eq, ← smul_sub]; congr 1; abel
  have ex : kW x = (√‖x‖ ^ 3)⁻¹ • x := by rw [kW, rpow_neg_three_half_eq (norm_nonneg x)]
  have ey : kW y = (√‖y‖ ^ 3)⁻¹ • y := by rw [kW, rpow_neg_three_half_eq (norm_nonneg y)]
  have hky : ‖kW y‖ = (√‖y‖)⁻¹ := norm_kW y
  rw [hsplit, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4),
    rpow_neg_three_half_eq (norm_nonneg x)]
  obtain ⟨hp, hq, hp2, hq2, hpl, hql, B1, B2, B3, B4, B5, B6⟩ := local_facts hx0 hx2 hxy
  set p := √‖x‖ with hpdef
  set q := √‖y‖ with hqdef
  set r := ‖x - y‖ with hrdef
  set w := r / p ^ 3 with hw
  have hr0 : 0 ≤ r := norm_nonneg _
  have hU : ‖p • gradient psiW x - q • gradient psiW y‖ ≤ (2 * G + 8 * Lg) * w := by
    refine (norm_smul_sub_smul_le _ _ _ _).trans ?_
    rw [abs_of_pos hp]
    have h1 : p * ‖gradient psiW x - gradient psiW y‖ ≤ 2 * (Lg * r) :=
      mul_le_mul hpl.le (hLg x y) (norm_nonneg _) (by norm_num)
    have h2 : |p - q| * ‖gradient psiW y‖ ≤ (r / p) * G :=
      mul_le_mul B4 (hG y) (norm_nonneg _) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left B2 hLg0, mul_le_mul_of_nonneg_left B1 hG0]
  have hK : ‖kW x - kW y‖ ≤ 9 * w := by
    rw [ex, ey]
    refine (norm_smul_sub_smul_le _ _ _ _).trans ?_
    rw [abs_of_pos (by positivity)]
    have : (p ^ 3)⁻¹ * r = w := by rw [hw, div_eq_inv_mul]
    linarith
  have hV : ‖(psiW x * (1 / 2)) • kW x - (psiW y * (1 / 2)) • kW y‖ ≤ (9 / 2 + 2 * Lψ) * w := by
    refine (norm_smul_sub_smul_le _ _ _ _).trans ?_
    have e1 : |psiW x * (1 / 2)| ≤ 1 / 2 := by
      rw [abs_of_nonneg (by have := psiW_nonneg x; positivity)]
      linarith [psiW_le_one x]
    have e2 : |psiW x * (1 / 2) - psiW y * (1 / 2)| ≤ Lψ * r / 2 := by
      rw [← sub_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith [hLψ x y]
    have e3 : ‖kW y‖ ≤ 2 * p⁻¹ := hky.le.trans B5
    have e4 : Lψ * r / 2 * (2 * p⁻¹) = Lψ * (r / p) := by ring
    calc |psiW x * (1 / 2)| * ‖kW x - kW y‖ + |psiW x * (1 / 2) - psiW y * (1 / 2)| * ‖kW y‖
        ≤ 1 / 2 * (9 * w) + Lψ * r / 2 * (2 * p⁻¹) :=
          add_le_add (mul_le_mul e1 hK (norm_nonneg _) (by norm_num))
            (mul_le_mul e2 e3 (norm_nonneg _) (by positivity))
      _ ≤ (9 / 2 + 2 * Lψ) * w := by
          rw [e4]; nlinarith [mul_le_mul_of_nonneg_left B1 hLψ0]
  have hw' : (1 / 4) * (2 * G + 8 * Lg + 9 / 2 + 2 * Lψ) * r * (p ^ 3)⁻¹ =
      (1 / 4) * (2 * G + 8 * Lg + 9 / 2 + 2 * Lψ) * w := by
    rw [hw, div_eq_mul_inv]; ring
  rw [hw']
  have := norm_add_le (p • gradient psiW x - q • gradient psiW y)
    ((psiW x * (1 / 2)) • kW x - (psiW y * (1 / 2)) • kW y)
  nlinarith

/-! ## The field `a = (2β)⁻¹ ∇β` -/

theorem abs_inv_sub_inv_le {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) : |a⁻¹ - b⁻¹| ≤ |a - b| := by
  rw [inv_sub_inv (by linarith) (by linarith), abs_div, abs_of_pos (by nlinarith : 0 < a * b),
    div_le_iff₀ (by nlinarith), abs_sub_comm]
  nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ a * b by nlinarith) (abs_nonneg (a - b))]

theorem habA_betaW_eq (x : R3) : habA betaW dphiW x = (2 * betaW x)⁻¹ • dphiW x := rfl

theorem one_le_betaW (x : R3) : 1 ≤ betaW x := by
  have := phiW_nonneg x; unfold betaW; linarith

/-- **The pointwise bounds for `a = habA betaW dphiW`.** -/
theorem exists_bounds_habA_betaW : ∃ C₁ C₂ : ℝ,
    (∀ x, ‖habA betaW dphiW x‖ ≤ C₁ * ‖x‖ ^ (-1 / 2 : ℝ)) ∧
    (∀ x y, ‖x‖ < 2 → ‖x - y‖ ≤ ‖x‖ / 2 →
      ‖habA betaW dphiW x - habA betaW dphiW y‖ ≤ C₂ * ‖x - y‖ * ‖x‖ ^ (-3 / 2 : ℝ)) := by
  obtain ⟨G, hG⟩ := exists_bound_gradient_psiW
  have hG0 : 0 ≤ G := (norm_nonneg _).trans (hG 0)
  obtain ⟨Lψ, hLψ0, hLψ⟩ := exists_lipschitz_psiW
  obtain ⟨Kg, hKg0, hKg⟩ := exists_hP_dphiW
  set CG := (1 / 4) * (G + 1 / 2) with hCG
  have hCG0 : 0 ≤ CG := by positivity
  have hfa : ∀ x, |(2 * betaW x)⁻¹| ≤ 1 / 2 := fun x => by
    have := one_le_betaW x
    rw [abs_of_pos (by positivity)]
    rw [inv_le_comm₀ (by positivity) (by norm_num)]; norm_num; linarith
  refine ⟨1 / 2 * CG, Kg / 2 + CG * (2 + 4 * Lψ), fun x => ?_, fun x y hx2 hxy => ?_⟩
  · rw [habA_betaW_eq, norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul (hfa x) (norm_dphiW_le hG x) (norm_nonneg _) (by norm_num)
  rcases (norm_nonneg x).eq_or_lt with h0 | hx0
  · have hy : x - y = 0 :=
      norm_eq_zero.mp (le_antisymm (by rw [← h0] at hxy; linarith) (norm_nonneg _))
    obtain rfl := sub_eq_zero.mp hy
    simp
  have hgy : ‖dphiW y‖ ≤ CG * (√‖y‖)⁻¹ := by
    rw [← rpow_neg_half_eq (norm_nonneg y)]; exact norm_dphiW_le hG y
  have hgxy := hKg x y hx2 hxy
  have hphi : ∀ u : R3, betaW u = 1 + psiW u * √‖u‖ / 4 := fun u => by
    rw [betaW, phiW, Real.sqrt_eq_rpow]
  rw [habA_betaW_eq, habA_betaW_eq, rpow_neg_three_half_eq (norm_nonneg x)]
  rw [rpow_neg_three_half_eq (norm_nonneg x)] at hgxy
  refine (norm_smul_sub_smul_le _ _ _ _).trans ?_
  have hf : |(2 * betaW x)⁻¹ - (2 * betaW y)⁻¹| ≤ |psiW x * √‖x‖ - psiW y * √‖y‖| / 2 := by
    refine (abs_inv_sub_inv_le (by linarith [one_le_betaW x]) (by linarith [one_le_betaW y])).trans
      (le_of_eq ?_)
    rw [hphi x, hphi y]
    rw [show 2 * (1 + psiW x * √‖x‖ / 4) - 2 * (1 + psiW y * √‖y‖ / 4) =
      (psiW x * √‖x‖ - psiW y * √‖y‖) / 2 by ring, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hψ := abs_mul_sub_mul_le (psiW x) (psiW y) (√‖x‖) (√‖y‖)
  obtain ⟨hp, hq, hp2, hq2, hpl, hql, B1, B2, B3, B4, B5, B6⟩ := local_facts hx0 hx2 hxy
  set p := √‖x‖ with hpdef
  set q := √‖y‖ with hqdef
  set r := ‖x - y‖ with hrdef
  set w := r / p ^ 3 with hw
  have hr0 : 0 ≤ r := norm_nonneg _
  have hψx : |psiW x| ≤ 1 := by rw [abs_of_nonneg (psiW_nonneg x)]; exact psiW_le_one x
  have hψ' : |psiW x * p - psiW y * q| ≤ r / p + 2 * Lψ * r := by
    rw [abs_of_pos hq] at hψ
    have t1 : |psiW x| * |p - q| ≤ r / p := by
      calc |psiW x| * |p - q| ≤ 1 * (r / p) :=
            mul_le_mul hψx B4 (abs_nonneg _) (by norm_num)
        _ = r / p := one_mul _
    have t2 : |psiW x - psiW y| * q ≤ (Lψ * r) * 2 :=
      mul_le_mul (hLψ x y) hql.le hq.le (by positivity)
    linarith
  have hgy' : ‖dphiW y‖ ≤ CG * (2 * p⁻¹) := hgy.trans (mul_le_mul_of_nonneg_left B5 hCG0)
  have hf' : |(2 * betaW x)⁻¹ - (2 * betaW y)⁻¹| ≤ (r / p + 2 * Lψ * r) / 2 :=
    hf.trans (by linarith)
  have hprod : |(2 * betaW x)⁻¹ - (2 * betaW y)⁻¹| * ‖dphiW y‖ ≤
      (r / p + 2 * Lψ * r) / 2 * (CG * (2 * p⁻¹)) :=
    mul_le_mul hf' hgy' (norm_nonneg _) (by positivity)
  have e : (r / p + 2 * Lψ * r) / 2 * (CG * (2 * p⁻¹)) = CG * (r / p ^ 2 + 2 * Lψ * (r / p)) := by
    field_simp
  rw [e] at hprod
  have hfirst : |(2 * betaW x)⁻¹| * ‖dphiW x - dphiW y‖ ≤ 1 / 2 * (Kg * r * (p ^ 3)⁻¹) :=
    mul_le_mul (hfa x) hgxy (norm_nonneg _) (by norm_num)
  have hw' : Kg * r * (p ^ 3)⁻¹ = Kg * w := by rw [hw, div_eq_mul_inv, mul_assoc]
  have hw'' : (Kg / 2 + CG * (2 + 4 * Lψ)) * r * (p ^ 3)⁻¹ = (Kg / 2 + CG * (2 + 4 * Lψ)) * w := by
    rw [hw, div_eq_mul_inv]; ring
  rw [hw'] at hfirst
  rw [hw'']
  have t3 := mul_le_mul_of_nonneg_left B3 hCG0
  have t4 := mul_le_mul_of_nonneg_left B1 (by positivity : 0 ≤ CG * (2 * Lψ))
  nlinarith

/-- **`∇ log √β` has an `L²` translation modulus of order `1/2`.** -/
theorem habA_betaW_modulus : ∃ M : ℝ, 0 ≤ M ∧ ∀ z : R3,
    ∫⁻ x, ENNReal.ofReal (‖habA betaW dphiW (x - z) - habA betaW dphiW x‖ ^ 2) ≤
      ENNReal.ofReal ((M * ‖z‖ ^ (1 / 2 : ℝ)) ^ 2) := by
  obtain ⟨C₁, C₂, hB, hP⟩ := exists_bounds_habA_betaW
  exact exists_modulus_half betaW_habConductivityW12.measurable_habA
    betaW_habConductivityW12.memLp_habA_two
    (fun x hx => by rw [habA_betaW_eq, dphiW_eq_zero hx, smul_zero]) hB hP

/-! ## The instance -/

/-- `γ₁ = 1` in the class with the same constants `c = 1`, `C = 5/4`, `R = 1` as `β`. -/
theorem one_habConductivityW12' :
    HabConductivityW12 (fun _ => (1 : ℝ)) (fun _ => (0 : R3)) 1 (5 / 4) 1 :=
  { one_habConductivityW12 with upper := fun _ => by norm_num }

theorem habA_one (x : R3) : habA (fun _ => (1 : ℝ)) (fun _ => (0 : R3)) x = 0 := by
  simp [habA]

/-- **SB6f: `stability_w12_log_rate` on the rough pair `γ₁ = 1`, `γ₂ = β`, with `s = 1/2`.**
Every hypothesis on the pair is discharged (`habA_betaW_modulus` for the order-`1/2` modulus);
what remains is the data hypothesis. Box side `L = 6 = 2(R + 2)`. -/
theorem stability_w12_log_rate_betaW :
    ∃ C₀ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      HasWeakDtNDistLe (by norm_num : (0 : ℝ) < 6)
        (lt_min one_habConductivityW12'.pos betaW_habConductivityW12.pos)
        (isMeasurableAnisoElliptic_habW12 one_habConductivityW12' 6 (min_le_left 1 1)
          (le_max_left (5 / 4) (5 / 4)))
        (isMeasurableAnisoElliptic_habW12 betaW_habConductivityW12 6 (min_le_right 1 1)
          (le_max_right (5 / 4) (5 / 4))) δ →
      Real.exp (-energyK 1 (5 / 4) 1 (5 / 4)) *
          ∫ x, ‖dA (fun _ => (1 : ℝ)) (fun _ => (0 : R3)) betaW dphiW x‖ ^ 2 ≤
        C₀ * Real.log (1 / δ) ^ (-rateTheta (1 / 2)) := by
  obtain ⟨M, hM0, hMod⟩ := habA_betaW_modulus
  have hA0 : 0 ≤ ∫ y, ‖habA betaW dphiW y‖ ^ 2 := integral_nonneg fun _ => by positivity
  obtain ⟨C₀, δ₀, hδ₀, H⟩ := stability_w12_log_rate (c := 1) (C := 5 / 4) (R := 1)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hM0 hA0 (by norm_num : (0 : ℝ) < 6)
    (by norm_num)
  refine ⟨C₀, δ₀, hδ₀, fun δ hδ hδδ₀ hdata => ?_⟩
  refine H _ _ _ _ one_habConductivityW12' betaW_habConductivityW12 ?_ le_rfl ?_ hMod δ hδ hδδ₀
    hdata
  · simp only [habA_one, norm_zero]
    simpa using hA0
  · intro z
    simp only [habA_one, sub_self, norm_zero]
    simp

/-! ## The conclusion has content -/

theorem gradient_psiW_eq_zero_of_lt {x : R3} (hx : ‖x‖ < 1 / 2) : gradient psiW x = 0 := by
  have hev : (psiW : R3 → ℝ) =ᶠ[𝓝 x] fun _ => 1 := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hx)] with y hy
    exact psiW_eq_one (mem_ball_zero_iff.mp hy).le
  simp [gradient, hev.fderiv_eq]

theorem dphiW_ne_zero {x : R3} (hx0 : x ≠ 0) (hx : ‖x‖ < 1 / 2) : dphiW x ≠ 0 := by
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  rw [dphiW, gradient_psiW_eq_zero_of_lt hx, psiW_eq_one hx.le, smul_zero, zero_add]
  refine smul_ne_zero (by norm_num) (smul_ne_zero ?_ hx0)
  have : 0 < ‖x‖ ^ (-3 / 2 : ℝ) := Real.rpow_pos_of_pos hn _
  positivity

/-- **The left side is not zero**: `a₁ − a₂ = −(2β)⁻¹ ∇β ≠ 0` on `B_{1/2} \ {0}`. -/
theorem integral_dA_betaW_pos :
    0 < ∫ x, ‖dA (fun _ => (1 : ℝ)) (fun _ => (0 : R3)) betaW dphiW x‖ ^ 2 := by
  have hint : Integrable (fun x => ‖dA (fun _ => (1 : ℝ)) (fun _ => (0 : R3)) betaW dphiW x‖ ^ 2)
      volume := by
    have h := betaW_habConductivityW12.integrable_norm_habA_sq
    refine h.congr (Eventually.of_forall fun x => ?_)
    simp [dA, habA_one, norm_neg]
  rw [integral_pos_iff_support_of_nonneg (fun _ => by positivity) hint]
  have hsub : ball (0 : R3) (1 / 2) \ {0} ⊆
      Function.support fun x => ‖dA (fun _ => (1 : ℝ)) (fun _ => (0 : R3)) betaW dphiW x‖ ^ 2 := by
    intro x ⟨hxb, hx0⟩
    rw [mem_ball_zero_iff] at hxb
    have hx0' : x ≠ 0 := hx0
    rw [Function.mem_support]
    have hb : 0 < 2 * betaW x := by have := one_le_betaW x; linarith
    have : dA (fun _ => (1 : ℝ)) (fun _ => (0 : R3)) betaW dphiW x ≠ 0 := by
      rw [dA, habA_one, zero_sub, neg_ne_zero, habA_betaW_eq]
      exact smul_ne_zero (inv_ne_zero hb.ne') (dphiW_ne_zero hx0' hxb)
    positivity
  refine (lt_of_lt_of_le ?_ (measure_mono hsub))
  rw [measure_sdiff_null (measure_singleton 0)]
  exact measure_ball_pos volume 0 (by norm_num)

/-- **The data of `1` and `β` are not `δ`-close for small `δ`**: the contrapositive of
`stability_w12_log_rate_betaW` with `integral_dA_betaW_pos`, since `(log 1/δ)^{-θ} → 0`. -/
theorem not_hasWeakDtNDistLe_betaW :
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₁ →
      ¬ HasWeakDtNDistLe (by norm_num : (0 : ℝ) < 6)
        (lt_min one_habConductivityW12'.pos betaW_habConductivityW12.pos)
        (isMeasurableAnisoElliptic_habW12 one_habConductivityW12' 6 (min_le_left 1 1)
          (le_max_left (5 / 4) (5 / 4)))
        (isMeasurableAnisoElliptic_habW12 betaW_habConductivityW12 6 (min_le_right 1 1)
          (le_max_right (5 / 4) (5 / 4))) δ := by
  obtain ⟨C₀, δ₀, hδ₀, H⟩ := stability_w12_log_rate_betaW
  set E := Real.exp (-energyK 1 (5 / 4) 1 (5 / 4)) *
    ∫ x, ‖dA (fun _ => (1 : ℝ)) (fun _ => (0 : R3)) betaW dphiW x‖ ^ 2 with hE
  have hE0 : 0 < E := mul_pos (Real.exp_pos _) integral_dA_betaW_pos
  have hθ : 0 < rateTheta (1 / 2) := by unfold rateTheta; norm_num
  -- `C₀ (log 1/δ)^{-θ} → 0` as `δ → 0⁺`
  have hlim : Tendsto (fun δ : ℝ => C₀ * Real.log (1 / δ) ^ (-rateTheta (1 / 2)))
      (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun δ : ℝ => Real.log (1 / δ)) (𝓝[>] 0) atTop := by
      exact (Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero).congr fun δ => by
        simp [Function.comp, one_div]
    have h2 := (tendsto_rpow_neg_atTop hθ).comp h1
    simpa using h2.const_mul C₀
  have hev := (hlim.eventually (gt_mem_nhds hE0))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨ε, hε, hεev⟩ := hev
  refine ⟨min δ₀ (ε / 2), lt_min hδ₀ (by positivity), fun δ hδ hδ₁ hdata => ?_⟩
  have hlt : C₀ * Real.log (1 / δ) ^ (-rateTheta (1 / 2)) < E := by
    refine hεev ?_ hδ
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ]
    linarith [min_le_right δ₀ (ε / 2)]
  exact absurd (H δ hδ (hδ₁.trans (min_le_left _ _)) hdata) (not_le.mpr hlt)

end MathlibExt.Analysis.Scattering.W12StabLogRateExample3D
