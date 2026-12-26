/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CaroRogersProp24R3

/-!
# Krupchyk–Uhlmann bounded magnetic Calderón in 3D: the Carleman estimate (rung M2)

Krupchyk–Uhlmann (arXiv:1206.4727, Comm. Math. Phys. 327 (2014)) build complex geometric optics
solutions for `L_{A,q} = ∑ⱼ (Dⱼ + Aⱼ)² + q` with `A ∈ L^∞` from a Carleman estimate with a gain
of two derivatives (their Prop. 2.2), which absorbs the first-order term `A · D` with merely
bounded `A`. This file proves the estimate in the Bourgain-space form of Haberman–Tataru /
Caro–Rogers, by extending the `ℝ³` Caro–Rogers chain (modules `CaroRogers*3D`,
`CaroRogersProp24R3`, from atlas-lean PR #1031) from the conductivity perturbation
`crQForm` (real, continuous, symmetric first-order field) to **arbitrary bounded complex
first-order and zeroth-order coefficients**, with a zeroth-order coefficient allowed to grow
linearly in the frequency `s = |Re ζ|`. Conjugating `L_{A,q}` by `e^{-x·ζ}` produces exactly such
a term, `2i (A · ζ)`, of size `s`. This is published mathematics; the file is a formalization.

## The perturbation class

For `d, d' : Fin 3 → ℝ³ → ℂ` and `c : ℝ³ → ℂ`, the sesquilinear form
`magQ d d' c u v = ∫ (∑ⱼ dⱼ ∂ⱼu v̄ + ∑ⱼ d'ⱼ u ∂ⱼv̄ + c u v̄)`. No measurability or continuity is
assumed (the proof only uses pointwise bounds and pointwise identities of the integrand).

## Main results

* `norm_magQ_le`: `|magQ| ≤ (9B + C₀/τ) M^{-1/2} ‖u‖_{Y^{1/2}} ‖v‖_{Y^{1/2}}` (Lemma 2.1 analogue).
* `magDens_crT`: rotation + modulation carry `magQ` to `magQ` with rotated drifts and the extra
  zeroth-order term `i s (d̃₁ - d̃'₁)`.
* `magCarlemanTarget` (**the Carleman estimate**): for `R > 0`, `B, C₀, C₁ ≥ 0` there are
  `C, S` with: for every CGO vector `ζ` of size `s ≥ S`, all `d, d', c` with `|dⱼ|, |d'ⱼ| ≤ B`,
  `|c| ≤ C₀ + C₁ s`, every `u ∈ 𝓢(ℝ³)` supported in `‖x‖ ≤ R` and every `N` with
  `|⟨L_ζ u, v⟩ + magQ d d' c u v| ≤ N ‖v‖_{X^{1/2}_ζ}` for all `v ∈ 𝓢`, `‖u‖_{X^{1/2}_ζ} ≤ C N`.
* `kuCarleman`: the instance for the conjugated magnetic Schrödinger operator,
  `d = -iA`, `d' = iA`, `c = A·A + q + 2i A·ζ`, `|Aⱼ| ≤ a`, `|q| ≤ Q₀`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.BoundedMagneticCalderonCarleman3D

open MeasureTheory Real SchwartzMap FourierTransform LineDeriv ComplexConjugate
open scoped SchwartzMap InnerProductSpace
open MathlibExt.Analysis.Scattering.CaroRogersFourierMultiplier3D
open MathlibExt.Analysis.Scattering.CaroRogersProp24R3Contract
open MathlibExt.Analysis.Scattering.CaroRogersQFormBound3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! ## Section 1: the perturbation form and its `Y^{1/2}` bound -/

/-- The integrand `∑ⱼ dⱼ ∂ⱼu v̄ + ∑ⱼ d'ⱼ u ∂ⱼv̄ + c u v̄`. -/
def magDens (d d' : Fin 3 → R3 → ℂ) (c : R3 → ℂ) (u v : 𝓢(R3, ℂ)) (x : R3) : ℂ :=
  (∑ j, d j x * ∂_{ej j} u x * conj (v x)) + (∑ j, d' j x * u x * conj (∂_{ej j} v x)) +
    c x * u x * conj (v x)

/-- The perturbation form `magQ d d' c u v = ∫ magDens d d' c u v`. -/
def magQ (d d' : Fin 3 → R3 → ℂ) (c : R3 → ℂ) (u v : 𝓢(R3, ℂ)) : ℂ :=
  ∫ x, magDens d d' c u v x

section Bound

variable {d d' : Fin 3 → R3 → ℂ} {c : R3 → ℂ} {B C₀ : ℝ}

/-- The pointwise majorant of the integrand. -/
def magMaj (B C₀ : ℝ) (u v : 𝓢(R3, ℂ)) (x : R3) : ℝ :=
  B * ∑ j, (‖∂_{ej j} u x‖ * ‖v x‖ + ‖u x‖ * ‖∂_{ej j} v x‖) + C₀ * (‖u x‖ * ‖v x‖)

theorem norm_magDens_le (hd : ∀ j x, ‖d j x‖ ≤ B) (hd' : ∀ j x, ‖d' j x‖ ≤ B)
    (hc : ∀ x, ‖c x‖ ≤ C₀) (u v : 𝓢(R3, ℂ)) (x : R3) :
    ‖magDens d d' c u v x‖ ≤ magMaj B C₀ u v x := by
  have hB : 0 ≤ B := le_trans (norm_nonneg _) (hd 0 0)
  unfold magDens magMaj
  refine (norm_add_le _ _).trans ?_
  refine add_le_add ((norm_add_le _ _).trans ?_) ?_
  · rw [Finset.mul_sum]
    refine (add_le_add (norm_sum_le _ _) (norm_sum_le _ _)).trans ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]
    have h1 := mul_le_mul_of_nonneg_right (hd j x)
      (mul_nonneg (norm_nonneg (∂_{ej j} u x)) (norm_nonneg (v x)))
    have h2 := mul_le_mul_of_nonneg_right (hd' j x)
      (mul_nonneg (norm_nonneg (u x)) (norm_nonneg (∂_{ej j} v x)))
    nlinarith
  · rw [norm_mul, norm_mul, Complex.norm_conj, mul_assoc]
    exact mul_le_mul_of_nonneg_right (hc x) (by positivity)

theorem integrable_magMaj (B C₀ : ℝ) (u v : 𝓢(R3, ℂ)) : Integrable (magMaj B C₀ u v) := by
  unfold magMaj
  refine Integrable.add (Integrable.const_mul ?_ _) ((integrable_norm_mul_norm u v).const_mul _)
  exact integrable_finsetSum _ fun j _ ↦
    (integrable_norm_mul_norm _ _).add (integrable_norm_mul_norm _ _)

theorem integral_magMaj_le (hB : 0 ≤ B) (hC : 0 ≤ C₀) (u v : 𝓢(R3, ℂ)) :
    ∫ x, magMaj B C₀ u v x ≤
      B * ∑ j, (‖(∂_{ej j} u).toLp 2‖ * ‖v.toLp 2‖ + ‖u.toLp 2‖ * ‖(∂_{ej j} v).toLp 2‖) +
        C₀ * (‖u.toLp 2‖ * ‖v.toLp 2‖) := by
  unfold magMaj
  have hs : ∀ j : Fin 3, Integrable fun x ↦
      ‖∂_{ej j} u x‖ * ‖v x‖ + ‖u x‖ * ‖∂_{ej j} v x‖ := fun j ↦
    (integrable_norm_mul_norm _ _).add (integrable_norm_mul_norm _ _)
  rw [integral_add ((integrable_finsetSum _ fun j _ ↦ hs j).const_mul _)
      ((integrable_norm_mul_norm u v).const_mul _), integral_const_mul, integral_const_mul,
    integral_finsetSum _ fun j _ ↦ hs j]
  refine add_le_add (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) hB)
    (mul_le_mul_of_nonneg_left (integral_norm_mul_norm_le u v) hC)
  rw [integral_add (integrable_norm_mul_norm _ _) (integrable_norm_mul_norm _ _)]
  exact add_le_add (integral_norm_mul_norm_le _ _) (integral_norm_mul_norm_le _ _)

/-- `L²` form of the bound. -/
theorem norm_magQ_le_L2 (hd : ∀ j x, ‖d j x‖ ≤ B) (hd' : ∀ j x, ‖d' j x‖ ≤ B)
    (hc : ∀ x, ‖c x‖ ≤ C₀) (u v : 𝓢(R3, ℂ)) :
    ‖magQ d d' c u v‖ ≤
      B * ∑ j, (‖(∂_{ej j} u).toLp 2‖ * ‖v.toLp 2‖ + ‖u.toLp 2‖ * ‖(∂_{ej j} v).toLp 2‖) +
        C₀ * (‖u.toLp 2‖ * ‖v.toLp 2‖) := by
  have hB : 0 ≤ B := le_trans (norm_nonneg _) (hd 0 0)
  have hC : 0 ≤ C₀ := le_trans (norm_nonneg _) (hc 0)
  exact (norm_integral_le_of_norm_le (integrable_magMaj B C₀ u v)
    (Filter.Eventually.of_forall (norm_magDens_le hd hd' hc u v))).trans
    (integral_magMaj_le hB hC u v)

variable {M τ : ℝ}

/-- **Lemma 2.1 analogue**: `|magQ d d' c u v| ≤ (9B + C₀/τ) M^{-1/2} ‖u‖_{Y^{1/2}} ‖v‖_{Y^{1/2}}`
for `1 ≤ M ≤ τ`, `|dⱼ|, |d'ⱼ| ≤ B`, `|c| ≤ C₀`. -/
theorem norm_magQ_le (hM : 1 ≤ M) (hMτ : M ≤ τ) (hd : ∀ j x, ‖d j x‖ ≤ B)
    (hd' : ∀ j x, ‖d' j x‖ ≤ B) (hc : ∀ x, ‖c x‖ ≤ C₀) (u v : 𝓢(R3, ℂ)) :
    ‖magQ d d' c u v‖ ≤
      (9 * B + C₀ / τ) / Real.sqrt M * crY M τ (1 / 2) u * crY M τ (1 / 2) v := by
  have hB : 0 ≤ B := le_trans (norm_nonneg _) (hd 0 0)
  have hC : 0 ≤ C₀ := le_trans (norm_nonneg _) (hc 0)
  have hM0 : 0 < M := by linarith
  have hτ : 0 < τ := by linarith
  set α := Real.sqrt (2 * τ / Real.sqrt M)
  set β := Real.sqrt (1 / (Real.sqrt M * τ))
  set Yu := crY M τ (1 / 2) u
  set Yv := crY M τ (1 / 2) v
  have hYu : 0 ≤ Yu := crY_nonneg _ _
  have hYv : 0 ≤ Yv := crY_nonneg _ _
  have hα : 0 ≤ α := Real.sqrt_nonneg _
  have hβ : 0 ≤ β := Real.sqrt_nonneg _
  have hsM := Real.sqrt_pos.mpr hM0
  have hsM2 : Real.sqrt M ^ 2 = M := Real.sq_sqrt hM0.le
  have hβ2 : β ^ 2 = 1 / (Real.sqrt M * τ) := Real.sq_sqrt (by positivity)
  have hαβ : α * β ≤ (3 / 2) / Real.sqrt M := by
    have e : (α * β) ^ 2 = 2 / M := by
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      field_simp
      rw [hsM2]
    have : (α * β) ^ 2 ≤ ((3 / 2) / Real.sqrt M) ^ 2 := by
      rw [e, div_pow, hsM2]
      exact div_le_div_of_nonneg_right (by norm_num) hM0.le
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).1 this
  have hu0 := norm_toL2_le_beta_crY hM0 hτ u
  have hv0 := norm_toL2_le_beta_crY hM0 hτ v
  have hu1 := fun j ↦ norm_lineDeriv_toL2_le_crY hM0 hMτ j u
  have hv1 := fun j ↦ norm_lineDeriv_toL2_le_crY hM0 hMτ j v
  have hYY : 0 ≤ Yu * Yv := by positivity
  have hj : ∀ j : Fin 3, ‖(∂_{ej j} u).toLp 2‖ * ‖v.toLp 2‖ + ‖u.toLp 2‖ * ‖(∂_{ej j} v).toLp 2‖
      ≤ 3 / Real.sqrt M * (Yu * Yv) := fun j ↦ by
    have p1 : ‖(∂_{ej j} u).toLp 2‖ * ‖v.toLp 2‖ ≤ (α * Yu) * (β * Yv) :=
      mul_le_mul (hu1 j) hv0 (norm_nonneg _) (by positivity)
    have p2 : ‖u.toLp 2‖ * ‖(∂_{ej j} v).toLp 2‖ ≤ (β * Yu) * (α * Yv) :=
      mul_le_mul hu0 (hv1 j) (norm_nonneg _) (by positivity)
    have := mul_le_mul_of_nonneg_right hαβ hYY
    have e : α * Yu * (β * Yv) + β * Yu * (α * Yv) = 2 * (α * β * (Yu * Yv)) := by ring
    have e2 : 3 / Real.sqrt M * (Yu * Yv) = 2 * ((3 / 2) / Real.sqrt M * (Yu * Yv)) := by ring
    linarith
  have h0 : ‖u.toLp 2‖ * ‖v.toLp 2‖ ≤ β ^ 2 * (Yu * Yv) := by
    have := mul_le_mul hu0 hv0 (norm_nonneg _) (by positivity)
    nlinarith
  refine (norm_magQ_le_L2 hd hd' hc u v).trans ?_
  rw [Fin.sum_univ_three]
  have k1 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (hj 0) (hj 1)) (hj 2)) hB
  have k2 := mul_le_mul_of_nonneg_left h0 hC
  rw [hβ2] at k2
  have e : (9 * B + C₀ / τ) / Real.sqrt M * Yu * Yv =
      B * (3 / Real.sqrt M * (Yu * Yv) + 3 / Real.sqrt M * (Yu * Yv) +
        3 / Real.sqrt M * (Yu * Yv)) + C₀ * (1 / (Real.sqrt M * τ) * (Yu * Yv)) := by
    field_simp
    ring
  rw [e]
  linarith

end Bound

/-! ## Section 2: undoing the convex weight -/

section Conj

open MathlibExt.Analysis.Scattering.CaroRogersMultiplierCommutator3D
open MathlibExt.Analysis.Scattering.CaroRogersCutoffCommutator3D
open MathlibExt.Analysis.Scattering.CaroRogersTheorem2_3D
open MathlibExt.Analysis.Scattering.CaroRogersLemma23_3D
open MathlibExt.Analysis.Scattering.CaroRogersLinearWeight3D

/-- Multiplying `u` by a real function `g(x₂)` moves across `magQ` up to the zeroth-order term
`(d₂ - d'₂) g'(x₂) u v̄`. -/
theorem magDens_mulChi (d d' : Fin 3 → R3 → ℂ) (c : R3 → ℂ) {g : 𝓢(ℝ, ℂ)}
    (hg : ∀ y, conj (g y) = g y) (hg' : ∀ y, conj (dχ g y) = dχ g y) (u v : 𝓢(R3, ℂ)) (x : R3) :
    magDens d d' c (mulChi g u) v x = magDens d d' c u (mulChi g v) x +
      (d 2 x - d' 2 x) * dχ g (x 2) * u x * conj (v x) := by
  unfold magDens
  simp only [lineDerivOp_mulChi, add_apply, smul_apply, mulChi_apply, smul_eq_mul, map_add,
    map_mul, hg, hg', Complex.conj_ofReal, Fin.sum_univ_three]
  simp [ej]
  ring

/-- `|g'_M(y) h_M(y)| ≤ 2MR` for the convex weight `g_M = e^{My²/2}χ_{2R}` and its inverse
`h_M = e^{-My²/2}χ_R`. -/
theorem norm_dχ_gPlus_mul_gMinus_le {M R : ℝ} (hM : 0 ≤ M) (hR : 0 < R) (y : ℝ) :
    ‖dχ (gPlus M R hR) y * gMinus M R hR y‖ ≤ 2 * M * R := by
  by_cases hy : |y| < 2 * R
  · rw [gPlus, dχ_gaussCut (by linarith) hy, gMinus, gaussCut_apply, gaussCutR,
      ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs]
    have hb0 : 0 ≤ crBump R hR y := (crBump R hR).nonneg
    have hb1 : crBump R hR y ≤ 1 := (crBump R hR).le_one
    have e : M * y * Real.exp (M * y ^ 2 / 2) * (Real.exp (-M * y ^ 2 / 2) * crBump R hR y) =
        M * y * crBump R hR y := by
      have : Real.exp (M * y ^ 2 / 2) * Real.exp (-M * y ^ 2 / 2) = 1 := by
        rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
      calc _ = M * y * crBump R hR y * (Real.exp (M * y ^ 2 / 2) * Real.exp (-M * y ^ 2 / 2)) := by
            ring
        _ = _ := by rw [this, mul_one]
    rw [e, abs_mul, abs_mul, abs_of_nonneg hM, abs_of_nonneg hb0]
    have h1 : M * |y| * crBump R hR y ≤ M * |y| :=
      mul_le_of_le_one_right (by positivity) hb1
    have h2 : M * |y| ≤ M * (2 * R) := mul_le_mul_of_nonneg_left hy.le hM
    linarith
  · replace hy := not_lt.mp hy
    have h0 : gMinus M R hR y = 0 := by
      rw [gMinus, gaussCut_apply, gaussCutR,
        (crBump R hR).zero_of_le_dist (by simpa [Real.dist_eq, crBump] using hy)]
      simp
    rw [h0, mul_zero, norm_zero]
    positivity

variable {M τ R B C₀ : ℝ}

/-- **Theorem 2 with a magnetic perturbation, dual form**: if
`|⟨P_φ w, v⟩ + magQ d d' c w v| ≤ N ‖v‖_{Y^{1/2}}` for all `v`, then `‖w‖_{Y^{1/2}} ≤ 2 C(R) N`,
once `M ≥ M₀(R)` and `2 C(R) (9B + C₀/τ) M^{-1/2} ≤ 1`. -/
theorem magY_half_le_of_pair (hR : 1 ≤ R) (hM : thm2M0 R (by linarith) ≤ M)
    (hMabs : 2 * thm2C R (by linarith) * ((9 * B + C₀ / τ) / Real.sqrt M) ≤ 1)
    (hτ : 8 * M * R < τ) {d d' : Fin 3 → R3 → ℂ} {c : R3 → ℂ} (hd : ∀ j x, ‖d j x‖ ≤ B)
    (hd' : ∀ j x, ‖d' j x‖ ≤ B) (hc : ∀ x, ‖c x‖ ≤ C₀)
    (w : 𝓢(R3, ℂ)) (hw : ∀ x : R3, R < |x 2| → w x = 0) (N : ℝ)
    (hN : ∀ v, ‖crPair (crPPhi τ M w) v + magQ d d' c w v‖ ≤ N * crY M τ (1 / 2) v) :
    crY M τ (1 / 2) w ≤ 2 * thm2C R (by linarith) * N := by
  have hR0 : 0 < R := by linarith
  have hM1 : 1 ≤ M := (le_max_left _ _).trans hM
  have hM0 : 0 < M := by linarith
  have hMR : M ≤ M * R := le_mul_of_one_le_right hM0.le hR
  have hτ0 : 0 < τ := by nlinarith
  have hMτ : M ≤ τ := by linarith
  have hN0 : 0 ≤ N := nonneg_of_forall_le hM0 hτ0 hN
  have hB : 0 ≤ B := le_trans (norm_nonneg _) (hd 0 0)
  have hC : 0 ≤ C₀ := le_trans (norm_nonneg _) (hc 0)
  set C2 := thm2C R hR0 with hC2
  have hC20 : 0 ≤ C2 := by rw [hC2, thm2C]; positivity
  set ε := (9 * B + C₀ / τ) / Real.sqrt M with hε
  have hε0 : 0 ≤ ε := by positivity
  set G := crPPhi τ M w with hG
  set v0 := crMD M τ (-1) G with hv0
  set X := crY M τ (-(1 / 2)) G with hX
  have hYv0 : crY M τ (1 / 2) v0 = X := crY_half_crMD_neg_one hM0 hτ0 G
  have hq := norm_magQ_le hM1 hMτ hd hd' hc w v0
  have hX2 : X ^ 2 ≤ (N + ε * crY M τ (1 / 2) w) * X := by
    rw [hX, crY_neg_half_sq_eq hM0 hτ0, ← hv0]
    have t := norm_sub_le (crPair G v0 + magQ d d' c w v0) (magQ d d' c w v0)
    rw [add_sub_cancel_right] at t
    have h1 := hN v0
    rw [hYv0] at h1 hq
    have e : (N + ε * crY M τ (1 / 2) w) * X = N * X + ε * crY M τ (1 / 2) w * X := by ring
    linarith
  have hYw0 := crY_nonneg (M := M) (τ := τ) (1 / 2) w
  have hB0 : 0 ≤ N + ε * crY M τ (1 / 2) w := by positivity
  have hXle := le_of_sq_le_mul (crY_nonneg _ _) hB0 hX2
  have hT := crY_half_le_crPPhi hR hM hτ w hw
  rw [← hC2, ← hG, ← hX] at hT
  have h3 := mul_le_mul_of_nonneg_left hXle hC20
  have h4 : C2 * (ε * crY M τ (1 / 2) w) ≤ crY M τ (1 / 2) w / 2 := by
    have := mul_le_mul_of_nonneg_right hMabs (crY_nonneg (M := M) (τ := τ) (1 / 2) w)
    nlinarith
  nlinarith

/-- **The linear-weight estimate with a magnetic perturbation**: if
`|⟨P_τ u, v⟩ + magQ d d' c u v| ≤ N ‖v‖_{Y^{1/2}}` for all `v`, and `u` is supported in
`{|x₂| ≤ R}`, then `‖u‖_{Y^{1/2}} ≤ K'(h_M) 2C(R) K'(g_M) N`, once
`2 C(R) (9B + (C₀ + 4MRB)/τ) M^{-1/2} ≤ 1`. -/
theorem magY_half_le_linear (hR : 1 ≤ R) (hM : thm2M0 R (by linarith) ≤ M)
    (hMabs : 2 * thm2C R (by linarith) *
      ((9 * B + (C₀ + 4 * M * R * B) / τ) / Real.sqrt M) ≤ 1)
    (hτ : 8 * M * R < τ) {d d' : Fin 3 → R3 → ℂ} {c : R3 → ℂ} (hd : ∀ j x, ‖d j x‖ ≤ B)
    (hd' : ∀ j x, ‖d' j x‖ ≤ B) (hc : ∀ x, ‖c x‖ ≤ C₀)
    (u : 𝓢(R3, ℂ)) (hu : ∀ x : R3, R < |x 2| → u x = 0) (N : ℝ)
    (hN : ∀ v, ‖crPair (crPTau τ u) v + magQ d d' c u v‖ ≤ N * crY M τ (1 / 2) v) :
    crY M τ (1 / 2) u ≤ mulK (gMinus M R (by linarith)) *
      (2 * thm2C R (by linarith) * (mulK (gPlus M R (by linarith)) * N)) := by
  have hR0 : 0 < R := by linarith
  have hM1 : 1 ≤ M := (le_max_left _ _).trans hM
  have hM0 : 0 < M := by linarith
  have hMR : M ≤ M * R := le_mul_of_one_le_right hM0.le hR
  have hτ0 : 0 < τ := by nlinarith
  have hMτ : M ≤ τ := by linarith
  have hN0 : 0 ≤ N := nonneg_of_forall_le hM0 hτ0 hN
  have hB : 0 ≤ B := le_trans (norm_nonneg _) (hd 0 0)
  set g := gPlus M R hR0 with hg
  set h := gMinus M R hR0 with hh
  have hgr : ∀ y, conj (g y) = g y := conj_gaussCut _ _ _
  have hgr' : ∀ y, conj (dχ g y) = dχ g y := conj_dχ_gaussCut _ _ _
  set w := mulChi g u with hw
  have hws : ∀ x : R3, R < |x 2| → w x = 0 := fun x hx ↦ by
    rw [hw, mulChi_apply, hu x hx, mul_zero]
  have hu' : u = mulChi h w := (mulChi_gMinus_gPlus hR0 hu).symm
  -- the corrected zeroth-order coefficient
  set c' : R3 → ℂ := fun x ↦ c x - (d 2 x - d' 2 x) * (dχ g (x 2) * h (x 2)) with hc'
  have hc'b : ∀ x, ‖c' x‖ ≤ C₀ + 4 * M * R * B := fun x ↦ by
    have h1 : ‖d 2 x - d' 2 x‖ ≤ 2 * B := (norm_sub_le _ _).trans (by linarith [hd 2 x, hd' 2 x])
    have h2 := norm_dχ_gPlus_mul_gMinus_le hM0.le hR0 (x 2)
    have h3 : ‖(d 2 x - d' 2 x) * (dχ g (x 2) * h (x 2))‖ ≤ 2 * B * (2 * M * R) := by
      rw [norm_mul]; exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    refine (norm_sub_le _ _).trans ?_
    linarith [hc x]
  have hpt : ∀ v x, magDens d d' c' w v x = magDens d d' c u (mulChi g v) x := fun v x ↦ by
    have e1 := magDens_mulChi d d' c hgr hgr' u v x
    rw [← hw] at e1
    have e2 : u x = h (x 2) * w x := by
      conv_lhs => rw [hu']
      rw [mulChi_apply]
    have e3 : magDens d d' c' w v x = magDens d d' c w v x -
        (d 2 x - d' 2 x) * (dχ g (x 2) * h (x 2)) * w x * conj (v x) := by
      simp only [magDens, hc']; ring
    rw [e3, e1, e2]; ring
  have hNw : ∀ v, ‖crPair (crPPhi τ M w) v + magQ d d' c' w v‖ ≤
      (mulK g * N) * crY M τ (1 / 2) v := fun v ↦ by
    have hQ : magQ d d' c' w v = magQ d d' c u (mulChi g v) := by
      unfold magQ; congr 1; funext x; exact hpt v x
    rw [hQ, hw, crPPhi_gPlus hR0 hu, crPair_mulChi_real hgr]
    refine (hN (mulChi g v)).trans ?_
    have := mul_le_mul_of_nonneg_left (crY_half_mulChi_le hM1 hMτ g v) hN0
    linarith
  have hYw := magY_half_le_of_pair hR hM hMabs hτ hd hd' hc'b w hws (mulK g * N) hNw
  calc crY M τ (1 / 2) u = crY M τ (1 / 2) (mulChi h w) := by rw [← hu']
    _ ≤ mulK h * crY M τ (1 / 2) w := crY_half_mulChi_le hM1 hMτ h w
    _ ≤ mulK h * (2 * thm2C R hR0 * (mulK g * N)) :=
        mul_le_mul_of_nonneg_left hYw (mulK_nonneg h)

end Conj

/-! ## Section 3: rotation and modulation -/

section Rotation

open MathlibExt.Analysis.Scattering.CaroRogersNormalForm3D

variable (bs : OrthonormalBasis (Fin 3) ℝ R3) (s : ℝ)

/-- The rotated drift `d̃ⱼ(x) = ∑ᵢ dᵢ(Q⁻¹x) (Q eᵢ)ⱼ`, `Q = bs.repr`. -/
def rotD (d : Fin 3 → R3 → ℂ) (j : Fin 3) (x : R3) : ℂ :=
  ∑ i, d i (bs.repr.symm x) * ((bs.repr (ej i) j : ℝ) : ℂ)

/-- The rotated zeroth-order coefficient, with the modulation term `i s (d̃₁ - d̃'₁)`. -/
def rotC (d d' : Fin 3 → R3 → ℂ) (c : R3 → ℂ) (x : R3) : ℂ :=
  c (bs.repr.symm x) + (s : ℂ) * Complex.I * (rotD bs d 1 x - rotD bs d' 1 x)

/-- Directional derivatives in the old frame through the new one:
`∂_{eᵢ} w = ∑ⱼ (Q eᵢ)ⱼ ∂_{Q⁻¹eⱼ} w`. -/
theorem lineDeriv_ej_eq_sum (w : 𝓢(R3, ℂ)) (i : Fin 3) (y : R3) :
    ∂_{ej i} w y = ∑ j, ((bs.repr (ej i) j : ℝ) : ℂ) * ∂_{bs.repr.symm (ej j)} w y := by
  have hb : ∀ j, bs.repr.symm (ej j) = bs j := fun j ↦ bs.repr_symm_single j
  simp_rw [hb, lineDerivOp_apply_eq_fderiv]
  conv_lhs => rw [← bs.sum_repr (ej i)]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, Complex.real_smul]

theorem abs_repr_ej_le (i j : Fin 3) : |bs.repr (ej i) j| ≤ 1 := by
  refine (abs_apply_le_norm _ j).trans ?_
  rw [LinearIsometryEquiv.norm_map]; simp [ej]

theorem norm_rotD_le {d : Fin 3 → R3 → ℂ} {B : ℝ} (hd : ∀ j x, ‖d j x‖ ≤ B) (j : Fin 3)
    (x : R3) : ‖rotD bs d j x‖ ≤ 3 * B := by
  unfold rotD
  refine (norm_sum_le _ _).trans ?_
  have : ∀ i, ‖d i (bs.repr.symm x) * ((bs.repr (ej i) j : ℝ) : ℂ)‖ ≤ B := fun i ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hB : 0 ≤ B := le_trans (norm_nonneg _) (hd 0 0)
    calc _ ≤ B * 1 := mul_le_mul (hd i _) (abs_repr_ej_le bs i j) (abs_nonneg _) hB
      _ = B := mul_one B
  rw [Fin.sum_univ_three]
  linarith [this 0, this 1, this 2]

theorem norm_rotC_le {d d' : Fin 3 → R3 → ℂ} {c : R3 → ℂ} {B C : ℝ} (hs : 0 ≤ s)
    (hd : ∀ j x, ‖d j x‖ ≤ B) (hd' : ∀ j x, ‖d' j x‖ ≤ B) (hc : ∀ x, ‖c x‖ ≤ C) (x : R3) :
    ‖rotC bs s d d' c x‖ ≤ C + 6 * B * s := by
  unfold rotC
  refine (norm_add_le _ _).trans ?_
  have h1 : ‖rotD bs d 1 x - rotD bs d' 1 x‖ ≤ 6 * B :=
    (norm_sub_le _ _).trans (by linarith [norm_rotD_le bs hd 1 x, norm_rotD_le bs hd' 1 x])
  have h2 : ‖(s : ℂ) * Complex.I * (rotD bs d 1 x - rotD bs d' 1 x)‖ ≤ s * (6 * B) := by
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hs]
    exact mul_le_mul_of_nonneg_left h1 hs
  linarith [hc (bs.repr.symm x)]

/-- **The perturbation is carried by `T u = e^{-isx₁} u(Q⁻¹ ·)`**, pointwise. -/
theorem magDens_crT (d d' : Fin 3 → R3 → ℂ) (c : R3 → ℂ) (u v : 𝓢(R3, ℂ)) (x : R3) :
    magDens (rotD bs d) (rotD bs d') (rotC bs s d d' c) (crT bs s u) (crT bs s v) x =
      magDens d d' c u v (bs.repr.symm x) := by
  set y := bs.repr.symm x
  set χ := modChi s x with hχdef
  have hχ : χ * conj χ = 1 := modChi_mul_conj s x
  have hT : ∀ (w : 𝓢(R3, ℂ)) (j : Fin 3), ∂_{ej j} (crT bs s w) x =
      χ * ((((-(s * (ej j : R3) 1)) : ℝ) : ℂ) * Complex.I) * w y +
        χ * ∂_{bs.repr.symm (ej j)} w y := fun w j ↦ lineDeriv_crT bs s w (ej j) x
  have hdu := fun (w : 𝓢(R3, ℂ)) (i : Fin 3) ↦ lineDeriv_ej_eq_sum bs w i y
  have key : magDens (rotD bs d) (rotD bs d') (rotC bs s d d' c) (crT bs s u) (crT bs s v) x =
      (χ * conj χ) * magDens d d' c u v y := by
    unfold magDens rotC rotD
    simp only [hT, crT_apply, hdu, ← hχdef, Fin.sum_univ_three, map_add, map_mul,
      Complex.conj_ofReal, Complex.conj_I]
    simp only [ej, PiLp.single_apply]
    simp
    ring
  rw [key, hχ, one_mul]

theorem magQ_crT (d d' : Fin 3 → R3 → ℂ) (c : R3 → ℂ) (u v : 𝓢(R3, ℂ)) :
    magQ d d' c u v =
      magQ (rotD bs d) (rotD bs d') (rotC bs s d d' c) (crT bs s u) (crT bs s v) := by
  unfold magQ
  rw [← integral_comp_crRepr_symm_complex bs (magDens d d' c u v)]
  congr 1; funext x
  exact (magDens_crT bs s d d' c u v x).symm

end Rotation

/-! ## Section 4: assembly -/

section Assembly

open MathlibExt.Analysis.Scattering.CaroRogersTheorem2_3D
open MathlibExt.Analysis.Scattering.CaroRogersLemma23_3D
open MathlibExt.Analysis.Scattering.CaroRogersLinearWeight3D
open MathlibExt.Analysis.Scattering.CaroRogersProp24R3
open MathlibExt.Analysis.Scattering.CaroRogersNormalForm3D

variable {R B C₀ C₁ : ℝ}

/-- **Linear-weight estimate with a magnetic perturbation, existential form**: for `R ≥ 1`,
`B, C₀, C₁ ≥ 0` there are `M ≥ 1`, `C ≥ 0`, `S ≥ max M 1` such that for `τ ≥ S`, `|dⱼ|, |d'ⱼ| ≤ B`,
`|c| ≤ C₀ + C₁ τ`, `u` supported in `{|x₂| ≤ R}` and `N` with
`|⟨P_τ u, v⟩ + magQ d d' c u v| ≤ N ‖v‖_{Y^{1/2}_{M,τ}}` for all `v`,
`‖u‖_{Y^{1/2}_{M,τ}} ≤ C N`. -/
theorem exists_magLinear_est (hR : 1 ≤ R) (hB : 0 ≤ B) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) :
    ∃ M C S : ℝ, 1 ≤ M ∧ 0 ≤ C ∧ M ≤ S ∧ 1 ≤ S ∧ ∀ τ : ℝ, S ≤ τ →
      ∀ d d' : Fin 3 → R3 → ℂ, ∀ c : R3 → ℂ, (∀ j x, ‖d j x‖ ≤ B) → (∀ j x, ‖d' j x‖ ≤ B) →
      (∀ x, ‖c x‖ ≤ C₀ + C₁ * τ) →
      ∀ u : 𝓢(R3, ℂ), (∀ x : R3, R < |x 2| → u x = 0) →
      ∀ N : ℝ, (∀ v, ‖crPair (crPTau τ u) v + magQ d d' c u v‖ ≤ N * crY M τ (1 / 2) v) →
        crY M τ (1 / 2) u ≤ C * N := by
  have hR0 : 0 < R := by linarith
  set C2 := thm2C R hR0 with hC2
  have hC20 : 0 ≤ C2 := by rw [hC2, thm2C]; positivity
  set K := 10 * B + C₀ + C₁ with hK
  have hK0 : 0 ≤ K := by positivity
  set M := max (thm2M0 R hR0) ((2 * C2 * K) ^ 2) with hMdef
  have hM : thm2M0 R hR0 ≤ M := le_max_left _ _
  have hM1 : 1 ≤ M := (le_max_left _ _).trans hM
  have hM0 : 0 < M := by linarith
  have hMR : M ≤ M * R := le_mul_of_one_le_right hM0.le hR
  have hK1 := mulK_nonneg (gMinus M R hR0)
  have hK2 := mulK_nonneg (gPlus M R hR0)
  have hC0 : 0 ≤ mulK (gMinus M R hR0) * (2 * C2 * mulK (gPlus M R hR0)) := by positivity
  refine ⟨M, mulK (gMinus M R hR0) * (2 * C2 * mulK (gPlus M R hR0)), 8 * M * R + 1,
    hM1, hC0, by linarith, by nlinarith, fun τ hτ d d' c hd hd' hc u hu N hN ↦ ?_⟩
  have hτ1 : 1 ≤ τ := by nlinarith
  have hτ0 : 0 < τ := by linarith
  have hMabs : 2 * C2 * ((9 * B + (C₀ + C₁ * τ + 4 * M * R * B) / τ) / Real.sqrt M) ≤ 1 := by
    have hsp : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM0
    have hs : 2 * C2 * K ≤ Real.sqrt M := Real.le_sqrt_of_sq_le (le_max_right _ _)
    have hfrac : (C₀ + C₁ * τ + 4 * M * R * B) / τ ≤ C₀ + C₁ + B := by
      rw [div_le_iff₀ hτ0]
      have h1 : C₀ ≤ C₀ * τ := le_mul_of_one_le_right hC₀ hτ1
      have h2 : 4 * M * R * B ≤ B * τ := by nlinarith
      nlinarith
    have hnum : 9 * B + (C₀ + C₁ * τ + 4 * M * R * B) / τ ≤ K := by rw [hK]; linarith
    have := mul_le_mul_of_nonneg_left hnum (by positivity : (0 : ℝ) ≤ 2 * C2)
    rw [show 2 * C2 * ((9 * B + (C₀ + C₁ * τ + 4 * M * R * B) / τ) / Real.sqrt M) =
      (2 * C2 * (9 * B + (C₀ + C₁ * τ + 4 * M * R * B) / τ)) / Real.sqrt M by ring,
      div_le_one hsp]
    linarith
  have := magY_half_le_linear hR hM hMabs (by linarith) hd hd' hc u hu N hN
  calc crY M τ (1 / 2) u ≤ _ := this
    _ = _ := by ring

/-- **The magnetic Carleman estimate with constants `C`, `S`** (support radius `R`, drift bound
`B`, zeroth-order bound `C₀ + C₁ s`): for every CGO vector `ζ` of size `s ≥ S`, all coefficient
fields `d, d', c` with `|dⱼ|, |d'ⱼ| ≤ B` and `|c| ≤ C₀ + C₁ s`, every `u ∈ 𝓢(ℝ³)` supported in
`{‖x‖ ≤ R}` and every `N` with `|⟨L_ζ u, v⟩ + magQ d d' c u v| ≤ N ‖v‖_{X^{1/2}_ζ}` for all
`v ∈ 𝓢`, `‖u‖_{X^{1/2}_ζ} ≤ C N`. -/
def HasMagCarlemanEst (R B C₀ C₁ C S : ℝ) : Prop :=
  0 ≤ C ∧ ∀ (ζ : Fin 3 → ℂ) (s : ℝ), S ≤ s → IsCRZeta ζ s →
    ∀ (d d' : Fin 3 → R3 → ℂ) (c : R3 → ℂ), (∀ j x, ‖d j x‖ ≤ B) → (∀ j x, ‖d' j x‖ ≤ B) →
    (∀ x, ‖c x‖ ≤ C₀ + C₁ * s) →
    ∀ u : 𝓢(R3, ℂ), (∀ x : R3, R < ‖x‖ → u x = 0) →
    ∀ N : ℝ, (∀ v : 𝓢(R3, ℂ),
        ‖crPair (crZetaOp ζ u) v + magQ d d' c u v‖ ≤ N * crX ζ s (1 / 2) v) →
      crX ζ s (1 / 2) u ≤ C * N

/-- The target: constants depending only on `R`, `B`, `C₀`, `C₁`. -/
def MagCarlemanTarget : Prop :=
  ∀ R B C₀ C₁ : ℝ, 0 < R → 0 ≤ B → 0 ≤ C₀ → 0 ≤ C₁ → ∃ C S : ℝ, HasMagCarlemanEst R B C₀ C₁ C S

/-- **The magnetic Carleman estimate on `ℝ³`** (rung M2): `MagCarlemanTarget` holds. -/
theorem magCarlemanTarget : MagCarlemanTarget := by
  intro R B C₀ C₁ hR hB hC₀ hC₁
  set R' := max R 1 with hR'
  have hR'1 : 1 ≤ R' := le_max_right _ _
  obtain ⟨M, C, S, hM1, hC, hMS, hS1, hest⟩ :=
    exists_magLinear_est hR'1 (by positivity : 0 ≤ 3 * B) hC₀ (by positivity : 0 ≤ C₁ + 6 * B)
  have hM0 : 0 < M := by linarith
  set k := Real.sqrt (Real.sqrt M) with hk
  have hk0 : 0 ≤ k := Real.sqrt_nonneg _
  refine ⟨2 * k * (C * (2 * k)), S, by positivity, ?_⟩
  intro ζ s hs hζ d d' c hd hd' hc u hu N hN
  have hs0 : 0 < s := hζ.1
  obtain ⟨bs, hb1, hb2⟩ := exists_crBasis hζ
  set T := crT bs s with hT
  have hTX : ∀ w, crX ζ s (1 / 2) w = CaroRogersProp24R3.crX0 s (1 / 2) (T w) := fun w ↦
    crX_eq_crX0 bs hζ hb1 hb2 _ w
  have hpair : ∀ w v, crPair (crZetaOp ζ w) v + magQ d d' c w v =
      crPair (crPTau s (T w)) (T v) +
        magQ (rotD bs d) (rotD bs d') (rotC bs s d d' c) (T w) (T v) := fun w v ↦ by
    rw [crPair_crZetaOp_eq bs hζ hb1 hb2, magQ_crT bs s]
  -- `N ≥ 0`, tested on a preimage of `testBump`
  have hN0 : 0 ≤ N := by
    obtain ⟨v0, hv0⟩ := crT_surjective bs s testBump
    have h1 := hN v0
    have hp : 0 < crX ζ s (1 / 2) v0 := by
      rw [hTX, hT, hv0]
      have h2 := crY_half_le_crX0 hM1 hs0 testBump
      have h3 := crY_half_testBump_pos hM0 hs0 (M := M)
      have h4 : 0 < k * CaroRogersProp24R3.crX0 s (1 / 2) testBump := lt_of_lt_of_le h3 h2
      rcases (mul_pos_iff.mp h4) with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · linarith
    by_contra hneg
    nlinarith [norm_nonneg (crPair (crZetaOp ζ u) v0 + magQ d d' c u v0)]
  have hNt : ∀ w, ‖crPair (crPTau s (T u)) w +
      magQ (rotD bs d) (rotD bs d') (rotC bs s d d' c) (T u) w‖ ≤
        (N * (2 * k)) * crY M s (1 / 2) w := fun w ↦ by
    obtain ⟨v, rfl⟩ := crT_surjective bs s w
    rw [← hpair]
    refine (hN v).trans ?_
    rw [hTX, mul_assoc]
    exact mul_le_mul_of_nonneg_left (crX0_half_le hM1 hs0 (T v)) hN0
  have hsupp : ∀ x : R3, R' < |x 2| → T u x = 0 := fun x hx ↦
    crT_support bs s hu x (lt_of_le_of_lt (le_max_left _ _) hx)
  have hrc : ∀ x, ‖rotC bs s d d' c x‖ ≤ C₀ + (C₁ + 6 * B) * s := fun x ↦ by
    have := norm_rotC_le bs s hs0.le hd hd' (fun x ↦ hc x) x
    linarith
  have hY := hest s hs (rotD bs d) (rotD bs d') (rotC bs s d d' c)
    (norm_rotD_le bs hd) (norm_rotD_le bs hd') hrc (T u) hsupp (N * (2 * k)) hNt
  rw [hTX]
  calc CaroRogersProp24R3.crX0 s (1 / 2) (T u) ≤ 2 * k * crY M s (1 / 2) (T u) :=
        crX0_half_le hM1 hs0 (T u)
    _ ≤ 2 * k * (C * (N * (2 * k))) := mul_le_mul_of_nonneg_left hY (by positivity)
    _ = 2 * k * (C * (2 * k)) * N := by ring

end Assembly

/-! ## Section 5: the conjugated magnetic Schrödinger operator -/

section KU

open MathlibExt.Analysis.Scattering.CaroRogersNormalForm3D

/-- Drift of the transport part `-i A·∇u` of `L_{A,q}` (tested against `v̄`). -/
def kuDrift (A : Fin 3 → R3 → ℂ) (j : Fin 3) (x : R3) : ℂ := -Complex.I * A j x

/-- Drift of the divergence part `-i ∇·(A u)` after integration by parts, `+i ∫ A u ∇v̄`. -/
def kuDrift' (A : Fin 3 → R3 → ℂ) (j : Fin 3) (x : R3) : ℂ := Complex.I * A j x

/-- Zeroth-order coefficient of `e^{x·ζ} L_{A,q} e^{-x·ζ}`: `A·A + q + 2i A·ζ`. -/
def kuZero (A : Fin 3 → R3 → ℂ) (q : R3 → ℂ) (ζ : Fin 3 → ℂ) (x : R3) : ℂ :=
  (∑ j, A j x ^ 2) + q x + 2 * Complex.I * ∑ j, A j x * ζ j

theorem norm_zeta_le {ζ : Fin 3 → ℂ} {s : ℝ} (hζ : IsCRZeta ζ s) (j : Fin 3) :
    ‖ζ j‖ ≤ 2 * s := by
  obtain ⟨hs, hre, him, -⟩ := hζ
  have hr : |(ζ j).re| ≤ s := by
    have : (ζ j).re ^ 2 ≤ s ^ 2 := by
      rw [← hre]
      exact Finset.single_le_sum (f := fun i ↦ (ζ i).re ^ 2) (fun i _ ↦ sq_nonneg _)
        (Finset.mem_univ j)
    exact (sq_le_sq₀ (abs_nonneg _) hs.le).1 (by rwa [sq_abs])
  have hi : |(ζ j).im| ≤ s := by
    have : (ζ j).im ^ 2 ≤ s ^ 2 := by
      rw [← him]
      exact Finset.single_le_sum (f := fun i ↦ (ζ i).im ^ 2) (fun i _ ↦ sq_nonneg _)
        (Finset.mem_univ j)
    exact (sq_le_sq₀ (abs_nonneg _) hs.le).1 (by rwa [sq_abs])
  calc ‖ζ j‖ ≤ |(ζ j).re| + |(ζ j).im| := Complex.norm_le_abs_re_add_abs_im _
    _ ≤ 2 * s := by linarith

/-- **Carleman estimate for the conjugated magnetic Schrödinger operator** (KU Prop. 2.2, in
Caro–Rogers `X^{±1/2}_ζ` form): for `R > 0`, `a, Q₀ ≥ 0` there are `C ≥ 0`, `S` such that for
every CGO vector `ζ` of size `s ≥ S`, all complex `A` with `|Aⱼ| ≤ a` and `q` with `|q| ≤ Q₀`
(no regularity), every `u ∈ 𝓢(ℝ³)` supported in `{‖x‖ ≤ R}` and every `N` with
`|⟨L_ζ u, v⟩ + magQ (-iA) (iA) (A·A + q + 2i A·ζ) u v| ≤ N ‖v‖_{X^{1/2}_ζ}` for all `v ∈ 𝓢`,
`‖u‖_{X^{1/2}_ζ} ≤ C N`. The left side is the weak form of `⟨e^{x·ζ} L_{A,q} (e^{-x·ζ} u), v⟩`
(`L_ζ = e^{x·ζ}(-Δ)e^{-x·ζ}` when `ζ·ζ = 0`, the divergence term `-i∇·(A u)` integrated by
parts); that identification is used, not proved, here. -/
theorem kuCarleman (R a Q₀ : ℝ) (hR : 0 < R) (ha : 0 ≤ a) (hQ : 0 ≤ Q₀) :
    ∃ C S : ℝ, 0 ≤ C ∧ ∀ (ζ : Fin 3 → ℂ) (s : ℝ), S ≤ s → IsCRZeta ζ s →
      ∀ (A : Fin 3 → R3 → ℂ) (q : R3 → ℂ), (∀ j x, ‖A j x‖ ≤ a) → (∀ x, ‖q x‖ ≤ Q₀) →
      ∀ u : 𝓢(R3, ℂ), (∀ x : R3, R < ‖x‖ → u x = 0) →
      ∀ N : ℝ, (∀ v : 𝓢(R3, ℂ), ‖crPair (crZetaOp ζ u) v +
          magQ (kuDrift A) (kuDrift' A) (kuZero A q ζ) u v‖ ≤ N * crX ζ s (1 / 2) v) →
        crX ζ s (1 / 2) u ≤ C * N := by
  obtain ⟨C, S, hC, hest⟩ := magCarlemanTarget R a (3 * a ^ 2 + Q₀) (12 * a) hR ha
    (by positivity) (by positivity)
  refine ⟨C, S, hC, fun ζ s hs hζ A q hA hq u hu N hN ↦ ?_⟩
  have hs0 : 0 < s := hζ.1
  have hd : ∀ j x, ‖kuDrift A j x‖ ≤ a := fun j x ↦ by
    rw [kuDrift, norm_mul, norm_neg, Complex.norm_I, one_mul]; exact hA j x
  have hd' : ∀ j x, ‖kuDrift' A j x‖ ≤ a := fun j x ↦ by
    rw [kuDrift', norm_mul, Complex.norm_I, one_mul]; exact hA j x
  have hc : ∀ x, ‖kuZero A q ζ x‖ ≤ 3 * a ^ 2 + Q₀ + 12 * a * s := fun x ↦ by
    have h1 : ∀ j, ‖A j x ^ 2‖ ≤ a ^ 2 := fun j ↦ by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hA j x) 2
    have h2 : ∀ j, ‖A j x * ζ j‖ ≤ a * (2 * s) := fun j ↦ by
      rw [norm_mul]; exact mul_le_mul (hA j x) (norm_zeta_le hζ j) (norm_nonneg _) ha
    have s1 : ‖∑ j, A j x ^ 2‖ ≤ 3 * a ^ 2 := by
      refine (norm_sum_le _ _).trans ?_
      rw [Fin.sum_univ_three]; linarith [h1 0, h1 1, h1 2]
    have s2 : ‖∑ j, A j x * ζ j‖ ≤ 3 * (a * (2 * s)) := by
      refine (norm_sum_le _ _).trans ?_
      rw [Fin.sum_univ_three]; linarith [h2 0, h2 1, h2 2]
    have s3 : ‖2 * Complex.I * ∑ j, A j x * ζ j‖ ≤ 2 * (3 * (a * (2 * s))) := by
      rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat]
      exact mul_le_mul_of_nonneg_left s2 (by norm_num)
    unfold kuZero
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add (norm_add_le _ _) s3).trans ?_
    linarith [hq x]
  exact hest ζ s hs hζ _ _ _ hd hd' hc u hu N hN

end KU

end MathlibExt.Analysis.Scattering.BoundedMagneticCalderonCarleman3D
