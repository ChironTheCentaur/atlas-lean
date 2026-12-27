/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CaroRogersLemma23_3D
public import MathlibExt.Analysis.Scattering.CaroRogersProp24R3Contract

/-!
# Caro–Rogers: the linear-weight estimate with potential on `𝓢(ℝ³)` (AH78, rung 5b)

From Theorem 2 (`CaroRogersTheorem2_3D`), Lemma 2.3 (`CaroRogersLemma23_3D`) and Lemma 2.1 (the
bound `|⟨q u, v⟩| ≤ 9(A + A²) M^{-1/2} ‖u‖_{Y^{1/2}} ‖v‖_{Y^{1/2}}`, carried as the named hypothesis
`CRLemma21` until `CaroRogersQFormBound3D` lands):

* `crY_half_le_of_pair`: Theorem 2 with the weak first-order potential, in dual form, absorbed
  for `√M ≥ 18 C(R) (A + A²)`.
* `crPPhi_gPlus`: `e^{φ}(-Δ)e^{-φ}(g_M u) = g_M P_τ u` for `g_M = e^{M x₂²/2} χ_{2R}` and `u`
  supported in `{|x₂| ≤ R}`; with Lemma 2.3 for `g_M` and `h_M = e^{-M x₂²/2} χ_R` this removes
  the convex part of the weight.
* `exists_linear_est`: the linear-weight estimate `‖u‖_{Y^{1/2}} ≤ C N` whenever
  `|⟨P_τ u, v⟩ + ⟨q u, v⟩| ≤ N ‖v‖_{Y^{1/2}}` for all `v`, at a fixed `M = M(R, A)`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.CaroRogersLinearWeight3D

open MeasureTheory Real SchwartzMap FourierTransform LineDeriv Laplacian ComplexConjugate
open scoped SchwartzMap ContDiff
open MathlibExt.Analysis.Scattering.CaroRogersFourierMultiplier3D
open MathlibExt.Analysis.Scattering.CaroRogersMultiplierCommutator3D
open MathlibExt.Analysis.Scattering.CaroRogersCarlemanY1Schwartz3D
open MathlibExt.Analysis.Scattering.CaroRogersPhiCommutator3D
open MathlibExt.Analysis.Scattering.CaroRogersCutoffCommutator3D
open MathlibExt.Analysis.Scattering.CaroRogersTheorem2_3D
open MathlibExt.Analysis.Scattering.CaroRogersLemma23_3D
open MathlibExt.Analysis.Scattering.CaroRogersProp24R3Contract

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! ## Section 1: Gaussian cutoffs `e^{c y²/2} χ_ρ(y)` -/

section Gauss

/-- The real function `e^{c y²/2} b_ρ(y)` (`b_ρ = 1` on `[-ρ, ρ]`, `0` off `(-2ρ, 2ρ)`). -/
def gaussCutR (c ρ : ℝ) (hρ : 0 < ρ) (y : ℝ) : ℝ := Real.exp (c * y ^ 2 / 2) * crBump ρ hρ y

theorem hasCompactSupport_gaussCutR (c ρ : ℝ) (hρ : 0 < ρ) :
    HasCompactSupport (gaussCutR c ρ hρ) :=
  (crBump ρ hρ).hasCompactSupport.mul_left

theorem contDiff_gaussCutR (c ρ : ℝ) (hρ : 0 < ρ) : ContDiff ℝ ∞ (gaussCutR c ρ hρ) := by
  unfold gaussCutR
  exact (Real.contDiff_exp.comp (by fun_prop)).mul (crBump ρ hρ).contDiff

/-- The Gaussian cutoff as a Schwartz function `ℝ → ℂ`. -/
def gaussCut (c ρ : ℝ) (hρ : 0 < ρ) : 𝓢(ℝ, ℂ) :=
  ((hasCompactSupport_gaussCutR c ρ hρ).comp_left (g := Complex.ofRealCLM)
    (map_zero _)).toSchwartzMap (Complex.ofRealCLM.contDiff.comp (contDiff_gaussCutR c ρ hρ))

theorem gaussCut_apply (c ρ : ℝ) (hρ : 0 < ρ) (y : ℝ) :
    gaussCut c ρ hρ y = ((gaussCutR c ρ hρ y : ℝ) : ℂ) := rfl

theorem gaussCutR_of_le {c ρ : ℝ} (hρ : 0 < ρ) {y : ℝ} (hy : |y| ≤ ρ) :
    gaussCutR c ρ hρ y = Real.exp (c * y ^ 2 / 2) := by
  rw [gaussCutR, (crBump ρ hρ).one_of_mem_closedBall (by
    simpa [Metric.mem_closedBall, Real.dist_eq, crBump] using hy), mul_one]

theorem gaussCut_of_le {c ρ : ℝ} (hρ : 0 < ρ) {y : ℝ} (hy : |y| ≤ ρ) :
    gaussCut c ρ hρ y = ((Real.exp (c * y ^ 2 / 2) : ℝ) : ℂ) := by
  rw [gaussCut_apply, gaussCutR_of_le hρ hy]

theorem conj_gaussCut (c ρ : ℝ) (hρ : 0 < ρ) (y : ℝ) :
    conj (gaussCut c ρ hρ y) = gaussCut c ρ hρ y := by
  rw [gaussCut_apply, Complex.conj_ofReal]

theorem gaussCut_eventuallyEq {c ρ : ℝ} (hρ : 0 < ρ) {y : ℝ} (hy : |y| < ρ) :
    (gaussCut c ρ hρ : ℝ → ℂ) =ᶠ[nhds y] fun z ↦ ((Real.exp (c * z ^ 2 / 2) : ℝ) : ℂ) := by
  have hopen : IsOpen {z : ℝ | |z| < ρ} := isOpen_lt continuous_abs continuous_const
  exact Filter.eventually_of_mem (hopen.mem_nhds hy) fun z hz ↦ gaussCut_of_le hρ (le_of_lt hz)

theorem hasDerivAt_gauss (c y : ℝ) :
    HasDerivAt (fun z : ℝ ↦ ((Real.exp (c * z ^ 2 / 2) : ℝ) : ℂ))
      (((c * y * Real.exp (c * y ^ 2 / 2)) : ℝ) : ℂ) y := by
  have h : HasDerivAt (fun z : ℝ ↦ Real.exp (c * z ^ 2 / 2))
      (c * y * Real.exp (c * y ^ 2 / 2)) y := by
    have h1 := (((hasDerivAt_pow 2 y).const_mul c).div_const 2).exp
    convert h1 using 1; push_cast; ring
  exact h.ofReal_comp

theorem hasDerivAt_dgauss (c y : ℝ) :
    HasDerivAt (fun z : ℝ ↦ (((c * z * Real.exp (c * z ^ 2 / 2)) : ℝ) : ℂ))
      ((((c + c ^ 2 * y ^ 2) * Real.exp (c * y ^ 2 / 2)) : ℝ) : ℂ) y := by
  have h : HasDerivAt (fun z : ℝ ↦ c * z * Real.exp (c * z ^ 2 / 2))
      ((c + c ^ 2 * y ^ 2) * Real.exp (c * y ^ 2 / 2)) y := by
    have h1 := (((hasDerivAt_pow 2 y).const_mul c).div_const 2).exp
    have h2 := ((hasDerivAt_id y).const_mul c).mul h1
    convert h2 using 1
    · funext z; simp
    · simp only [id]; push_cast; ring
  exact h.ofReal_comp

theorem dχ_gaussCut {c ρ : ℝ} (hρ : 0 < ρ) {y : ℝ} (hy : |y| < ρ) :
    dχ (gaussCut c ρ hρ) y = (((c * y * Real.exp (c * y ^ 2 / 2)) : ℝ) : ℂ) := by
  rw [dχ, derivCLM_apply, (gaussCut_eventuallyEq hρ hy).deriv_eq]
  exact (hasDerivAt_gauss c y).deriv

theorem ddχ_gaussCut {c ρ : ℝ} (hρ : 0 < ρ) {y : ℝ} (hy : |y| < ρ) :
    dχ (dχ (gaussCut c ρ hρ)) y = ((((c + c ^ 2 * y ^ 2) * Real.exp (c * y ^ 2 / 2)) : ℝ) : ℂ) := by
  have hopen : IsOpen {z : ℝ | |z| < ρ} := isOpen_lt continuous_abs continuous_const
  have hev : (dχ (gaussCut c ρ hρ) : ℝ → ℂ) =ᶠ[nhds y]
      fun z ↦ (((c * z * Real.exp (c * z ^ 2 / 2)) : ℝ) : ℂ) :=
    Filter.eventually_of_mem (hopen.mem_nhds hy) fun z hz ↦ dχ_gaussCut hρ hz
  rw [show dχ (dχ (gaussCut c ρ hρ)) y = deriv (dχ (gaussCut c ρ hρ)) y from
    derivCLM_apply _ _ _, hev.deriv_eq]
  exact (hasDerivAt_dgauss c y).deriv

end Gauss

/-! ## Section 2: undoing the convex weight pointwise -/

section Conj

variable {M τ R : ℝ}

theorem laplacian_eq_zero_of_support {w : 𝓢(R3, ℂ)} (hw : ∀ x : R3, R < |x 2| → w x = 0)
    (x : R3) (hx : R < |x 2|) : Δ w x = 0 := by
  rw [laplacian_eq_sum (EuclideanSpace.basisFun (Fin 3) ℝ), sum_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  exact lineDerivOp_eq_zero_of_support
    (fun y hy ↦ lineDerivOp_eq_zero_of_support hw _ y hy) _ x hx

theorem crPTau_eq_zero_of_support {w : 𝓢(R3, ℂ)} (hw : ∀ x : R3, R < |x 2| → w x = 0)
    (x : R3) (hx : R < |x 2|) : crPTau τ w x = 0 := by
  simp only [crPTau, add_apply, sub_apply, neg_apply, smul_apply,
    laplacian_eq_zero_of_support hw x hx, lineDerivOp_eq_zero_of_support hw _ x hx, hw x hx]
  simp

theorem crPPhi_eq_zero_of_support {w : 𝓢(R3, ℂ)} (hw : ∀ x : R3, R < |x 2| → w x = 0)
    (x : R3) (hx : R < |x 2|) : crPPhi τ M w x = 0 := by
  simp only [crPPhi, add_apply, sub_apply, smul_apply, mulX2_apply,
    crPTau_eq_zero_of_support hw x hx, lineDerivOp_eq_zero_of_support hw _ x hx, hw x hx]
  simp

/-- The convex-weight multiplier `g_M = e^{M y²/2} χ_{2R}`. -/
def gPlus (M R : ℝ) (hR : 0 < R) : 𝓢(ℝ, ℂ) := gaussCut M (2 * R) (by linarith)

/-- Its inverse on `[-R, R]`, `h_M = e^{-M y²/2} χ_R`. -/
def gMinus (M R : ℝ) (hR : 0 < R) : 𝓢(ℝ, ℂ) := gaussCut (-M) R hR

/-- **`e^{φ}(-Δ)e^{-φ}(g_M u) = g_M e^{τx₂}(-Δ)e^{-τx₂} u`** for `u` supported in the slab. -/
theorem crPPhi_gPlus (hR : 0 < R) {u : 𝓢(R3, ℂ)} (hu : ∀ x : R3, R < |x 2| → u x = 0) :
    crPPhi τ M (mulChi (gPlus M R hR) u) = mulChi (gPlus M R hR) (crPTau τ u) := by
  ext x
  by_cases hx : |x 2| ≤ R
  · have h2 : |x 2| < 2 * R := by linarith
    rw [crPPhi_mulChi]
    simp only [crPPhi, add_apply, sub_apply, smul_apply, mulChi_apply, mulX2_apply, smul_eq_mul]
    rw [gPlus, dχ_gaussCut _ h2, ddχ_gaussCut _ h2, gaussCut_of_le _ h2.le]
    push_cast
    ring
  · have hx' : R < |x 2| := lt_of_not_ge hx
    have hw : ∀ y : R3, R < |y 2| → mulChi (gPlus M R hR) u y = 0 := fun y hy ↦ by
      rw [mulChi_apply, hu y hy, mul_zero]
    rw [crPPhi_eq_zero_of_support hw x hx', mulChi_apply, crPTau_eq_zero_of_support hu x hx',
      mul_zero]

/-- `h_M (g_M u) = u` for `u` supported in the slab. -/
theorem mulChi_gMinus_gPlus (hR : 0 < R) {u : 𝓢(R3, ℂ)} (hu : ∀ x : R3, R < |x 2| → u x = 0) :
    mulChi (gMinus M R hR) (mulChi (gPlus M R hR) u) = u := by
  ext x
  rw [mulChi_apply, mulChi_apply]
  by_cases hx : |x 2| ≤ R
  · rw [gMinus, gPlus, gaussCut_of_le _ hx, gaussCut_of_le _ (by linarith : |x 2| ≤ 2 * R),
      ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
    rw [show -M * x 2 ^ 2 / 2 + M * x 2 ^ 2 / 2 = 0 by ring, Real.exp_zero]
    simp
  · rw [hu x (lt_of_not_ge hx), mul_zero, mul_zero]

end Conj

/-! ## Section 3: pairings -/

section Pair

theorem crPair_mulChi_real {g : 𝓢(ℝ, ℂ)} (hg : ∀ y, conj (g y) = g y) (f v : 𝓢(R3, ℂ)) :
    crPair (mulChi g f) v = crPair f (mulChi g v) := by
  unfold crPair
  congr 1; funext x
  rw [mulChi_apply, mulChi_apply, map_mul, hg]; ring

theorem conj_dχ_gaussCut (c ρ : ℝ) (hρ : 0 < ρ) (y : ℝ) :
    conj (dχ (gaussCut c ρ hρ) y) = dχ (gaussCut c ρ hρ) y := by
  have hd : HasDerivAt (fun z ↦ ((gaussCutR c ρ hρ z : ℝ) : ℂ))
      ((deriv (gaussCutR c ρ hρ) y : ℝ) : ℂ) y :=
    (((contDiff_gaussCutR c ρ hρ).differentiable (by simp)) y).hasDerivAt.ofReal_comp
  rw [dχ, derivCLM_apply, show (gaussCut c ρ hρ : ℝ → ℂ) = fun z ↦ ((gaussCutR c ρ hρ z : ℝ) : ℂ)
    from rfl, hd.deriv, Complex.conj_ofReal]

/-- The weak potential pairing moves a real multiplier of `x₂` from `u` to `v`. -/
theorem crQForm_mulChi_real (a : R3 → Fin 3 → ℝ) {g : 𝓢(ℝ, ℂ)} (hg : ∀ y, conj (g y) = g y)
    (hg' : ∀ y, conj (dχ g y) = dχ g y) (u v : 𝓢(R3, ℂ)) :
    crQForm a (mulChi g u) v = crQForm a u (mulChi g v) := by
  unfold crQForm
  congr 1
  · congr 1; funext x
    rw [mulChi_apply, mulChi_apply, map_mul, hg]; ring
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1; funext x
    simp only [lineDerivOp_mulChi, add_apply, smul_apply, mulChi_apply, smul_eq_mul, map_add,
      map_mul, hg, hg', Complex.conj_ofReal]
    ring

theorem crPair_eq_inner (f v : 𝓢(R3, ℂ)) : crPair f v = inner ℂ (v.toLp 2) (f.toLp 2) := by
  rw [inner_toL2_toL2_eq _ _ volume]
  unfold crPair
  simp

variable {M τ : ℝ}

/-- `‖g‖²_{Y^{-1/2}} = |⟨g, m(D)^{-1} g⟩|`. -/
theorem crY_neg_half_sq_eq (hM : 0 < M) (hτ : 0 < τ) (g : 𝓢(R3, ℂ)) :
    crY M τ (-(1 / 2)) g ^ 2 = ‖crPair g (crMD M τ (-1) g)‖ := by
  rw [crPair_eq_inner, show crMD M τ (-1) g = crMD M τ (-(1 / 2)) (crMD M τ (-(1 / 2)) g) by
    rw [crMD_crMD hM hτ]; norm_num, inner_crMD_left hM hτ, inner_self_eq_norm_sq_to_K]
  rw [crY]
  simp

theorem crY_half_crMD_neg_one (hM : 0 < M) (hτ : 0 < τ) (g : 𝓢(R3, ℂ)) :
    crY M τ (1 / 2) (crMD M τ (-1) g) = crY M τ (-(1 / 2)) g := by
  rw [crY_crMD hM hτ]; norm_num

/-- A fixed nonzero Schwartz function. -/
def testBump : 𝓢(R3, ℂ) :=
  ((ContDiffBump.mk (c := (0 : R3)) 1 2 one_pos one_lt_two).hasCompactSupport.comp_left
    (g := Complex.ofRealCLM) (map_zero _)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp
      (ContDiffBump.mk (c := (0 : R3)) 1 2 one_pos one_lt_two).contDiff)

theorem testBump_zero : testBump 0 = 1 := by
  change ((ContDiffBump.mk (c := (0 : R3)) 1 2 one_pos one_lt_two (0 : R3) : ℝ) : ℂ) = 1
  rw [ContDiffBump.one_of_mem_closedBall _ (by simp)]; simp

theorem crY_half_testBump_pos (hM : 0 < M) (hτ : 0 < τ) : 0 < crY M τ (1 / 2) testBump := by
  rcases (crY_nonneg (M := M) (τ := τ) (1 / 2) testBump).lt_or_eq with h | h
  · exact h
  exfalso
  have h1 := norm_toL2_le_crY_half hM hτ testBump
  rw [← h, mul_zero] at h1
  have h2 : testBump.toLp 2 = (0 : 𝓢(R3, ℂ)).toLp 2 := by
    rw [norm_le_zero_iff.mp h1]; exact (map_zero (toLpCLM ℂ ℂ 2 volume : 𝓢(R3, ℂ) →L[ℂ] _)).symm
  have h3 := injective_toLp (E := R3) (F := ℂ) 2 volume h2
  have := congrArg (fun f : 𝓢(R3, ℂ) ↦ f 0) h3
  simp [testBump_zero] at this

/-- A bound `‖F(v)‖ ≤ N ‖v‖_{Y^{1/2}}` for every `v` forces `N ≥ 0`. -/
theorem nonneg_of_forall_le (hM : 0 < M) (hτ : 0 < τ) {N : ℝ} {F : 𝓢(R3, ℂ) → ℂ}
    (h : ∀ v, ‖F v‖ ≤ N * crY M τ (1 / 2) v) : 0 ≤ N := by
  by_contra hN
  have := h testBump
  have hp := crY_half_testBump_pos hM hτ
  nlinarith [norm_nonneg (F testBump)]

end Pair

/-! ## Section 4: the estimates -/

section Est

/-- **Caro–Rogers Lemma 2.1** in `Y`-form, the statement proved in `CaroRogersQFormBound3D`
(`norm_crQForm_le`); carried here as a named hypothesis. -/
def CRLemma21 : Prop :=
  ∀ M τ A : ℝ, 1 ≤ M → M ≤ τ → 0 ≤ A → ∀ a : R3 → Fin 3 → ℝ, Continuous a →
    (∀ x j, |a x j| ≤ A) → ∀ u v : 𝓢(R3, ℂ),
      ‖crQForm a u v‖ ≤ 9 * (A + A ^ 2) / Real.sqrt M * crY M τ (1 / 2) u * crY M τ (1 / 2) v

theorem le_of_sq_le_mul {X B : ℝ} (hX : 0 ≤ X) (hB : 0 ≤ B) (h : X ^ 2 ≤ B * X) : X ≤ B := by
  rcases hX.lt_or_eq with h0 | h0
  · exact le_of_mul_le_mul_right (by nlinarith) h0
  · rw [← h0]; exact hB

variable {M τ R A : ℝ}

/-- **Theorem 2 with a first-order potential, dual form**: if
`|⟨P_φ w, v⟩ + ⟨q w, v⟩| ≤ N ‖v‖_{Y^{1/2}}` for all `v`, then `‖w‖_{Y^{1/2}} ≤ 2 C(R) N`,
once `M ≥ M₀(R)` and `2 C(R) · 9(A + A²)/√M ≤ 1`. -/
theorem crY_half_le_of_pair (hL : CRLemma21) (hR : 1 ≤ R) (hA : 0 ≤ A)
    (hM : thm2M0 R (by linarith) ≤ M)
    (hMabs : 2 * thm2C R (by linarith) * (9 * (A + A ^ 2) / Real.sqrt M) ≤ 1)
    (hτ : 8 * M * R < τ) (a : R3 → Fin 3 → ℝ) (ha : Continuous a) (haA : ∀ x j, |a x j| ≤ A)
    (w : 𝓢(R3, ℂ)) (hw : ∀ x : R3, R < |x 2| → w x = 0) (N : ℝ)
    (hN : ∀ v, ‖crPair (crPPhi τ M w) v + crQForm a w v‖ ≤ N * crY M τ (1 / 2) v) :
    crY M τ (1 / 2) w ≤ 2 * thm2C R (by linarith) * N := by
  have hR0 : 0 < R := by linarith
  have hM1 : 1 ≤ M := (le_max_left _ _).trans hM
  have hM0 : 0 < M := by linarith
  have hMR : M ≤ M * R := le_mul_of_one_le_right hM0.le hR
  have hτ0 : 0 < τ := by nlinarith
  have hMτ : M ≤ τ := by linarith
  have hN0 : 0 ≤ N := nonneg_of_forall_le hM0 hτ0 hN
  set C2 := thm2C R hR0 with hC2
  have hC20 : 0 ≤ C2 := by rw [hC2, thm2C]; positivity
  set ε := 9 * (A + A ^ 2) / Real.sqrt M with hε
  have hε0 : 0 ≤ ε := by positivity
  set G := crPPhi τ M w with hG
  set v0 := crMD M τ (-1) G with hv0
  set X := crY M τ (-(1 / 2)) G with hX
  have hYv0 : crY M τ (1 / 2) v0 = X := crY_half_crMD_neg_one hM0 hτ0 G
  have hq := hL M τ A hM1 hMτ hA a ha haA w v0
  have hX2 : X ^ 2 ≤ (N + ε * crY M τ (1 / 2) w) * X := by
    rw [hX, crY_neg_half_sq_eq hM0 hτ0, ← hv0]
    have t := norm_sub_le (crPair G v0 + crQForm a w v0) (crQForm a w v0)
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

/-- **The linear-weight estimate with potential** (`φ = τ x₂` after undoing `e^{M x₂²/2}`):
if `|⟨P_τ u, v⟩ + ⟨q u, v⟩| ≤ N ‖v‖_{Y^{1/2}}` for all `v`, and `u` is supported in
`{|x₂| ≤ R}`, then `‖u‖_{Y^{1/2}} ≤ K'(h_M) 2C(R) K'(g_M) N`. -/
theorem crY_half_le_linear (hL : CRLemma21) (hR : 1 ≤ R) (hA : 0 ≤ A)
    (hM : thm2M0 R (by linarith) ≤ M)
    (hMabs : 2 * thm2C R (by linarith) * (9 * (A + A ^ 2) / Real.sqrt M) ≤ 1)
    (hτ : 8 * M * R < τ) (a : R3 → Fin 3 → ℝ) (ha : Continuous a) (haA : ∀ x j, |a x j| ≤ A)
    (u : 𝓢(R3, ℂ)) (hu : ∀ x : R3, R < |x 2| → u x = 0) (N : ℝ)
    (hN : ∀ v, ‖crPair (crPTau τ u) v + crQForm a u v‖ ≤ N * crY M τ (1 / 2) v) :
    crY M τ (1 / 2) u ≤ mulK (gMinus M R (by linarith)) *
      (2 * thm2C R (by linarith) * (mulK (gPlus M R (by linarith)) * N)) := by
  have hR0 : 0 < R := by linarith
  have hM1 : 1 ≤ M := (le_max_left _ _).trans hM
  have hM0 : 0 < M := by linarith
  have hMR : M ≤ M * R := le_mul_of_one_le_right hM0.le hR
  have hτ0 : 0 < τ := by nlinarith
  have hMτ : M ≤ τ := by linarith
  have hN0 : 0 ≤ N := nonneg_of_forall_le hM0 hτ0 hN
  set g := gPlus M R hR0 with hg
  set h := gMinus M R hR0 with hh
  have hgr : ∀ y, conj (g y) = g y := conj_gaussCut _ _ _
  have hgr' : ∀ y, conj (dχ g y) = dχ g y := conj_dχ_gaussCut _ _ _
  set w := mulChi g u with hw
  have hws : ∀ x : R3, R < |x 2| → w x = 0 := fun x hx ↦ by
    rw [hw, mulChi_apply, hu x hx, mul_zero]
  have hNw : ∀ v, ‖crPair (crPPhi τ M w) v + crQForm a w v‖ ≤
      (mulK g * N) * crY M τ (1 / 2) v := fun v ↦ by
    rw [hw, crPPhi_gPlus hR0 hu, crPair_mulChi_real hgr, crQForm_mulChi_real a hgr hgr']
    refine (hN (mulChi g v)).trans ?_
    have := mul_le_mul_of_nonneg_left (crY_half_mulChi_le hM1 hMτ g v) hN0
    linarith
  have hYw := crY_half_le_of_pair hL hR hA hM hMabs hτ a ha haA w hws (mulK g * N) hNw
  have hu' : u = mulChi h w := (mulChi_gMinus_gPlus hR0 hu).symm
  calc crY M τ (1 / 2) u = crY M τ (1 / 2) (mulChi h w) := by rw [← hu']
    _ ≤ mulK h * crY M τ (1 / 2) w := crY_half_mulChi_le hM1 hMτ h w
    _ ≤ mulK h * (2 * thm2C R hR0 * (mulK g * N)) :=
        mul_le_mul_of_nonneg_left hYw (mulK_nonneg h)

/-- The fixed convex parameter `M(R, A) = max M₀(R) (18 C(R) (A + A²))²`. -/
def linM (R A : ℝ) (hR : 0 < R) : ℝ := max (thm2M0 R hR) ((18 * thm2C R hR * (A + A ^ 2)) ^ 2)

/-- **Linear-weight estimate with potential, existential form**: for `R ≥ 1`, `A ≥ 0` there are
`M ≥ 1`, `C ≥ 0`, `S ≥ M` such that for `τ ≥ S`, continuous `a` with `|aⱼ| ≤ A`, `u` supported
in `{|x₂| ≤ R}` and `N` with `|⟨P_τ u, v⟩ + ⟨q u, v⟩| ≤ N ‖v‖_{Y^{1/2}_{M,τ}}` for all `v`,
`‖u‖_{Y^{1/2}_{M,τ}} ≤ C N`. -/
theorem exists_linear_est (hL : CRLemma21) (hR : 1 ≤ R) (hA : 0 ≤ A) :
    ∃ M C S : ℝ, 1 ≤ M ∧ 0 ≤ C ∧ M ≤ S ∧ ∀ τ : ℝ, S ≤ τ →
      ∀ a : R3 → Fin 3 → ℝ, Continuous a → (∀ x j, |a x j| ≤ A) →
      ∀ u : 𝓢(R3, ℂ), (∀ x : R3, R < |x 2| → u x = 0) →
      ∀ N : ℝ, (∀ v, ‖crPair (crPTau τ u) v + crQForm a u v‖ ≤ N * crY M τ (1 / 2) v) →
        crY M τ (1 / 2) u ≤ C * N := by
  have hR0 : 0 < R := by linarith
  set M := linM R A hR0 with hMdef
  have hM : thm2M0 R hR0 ≤ M := le_max_left _ _
  have hM1 : 1 ≤ M := (le_max_left _ _).trans hM
  have hM0 : 0 < M := by linarith
  have hC20 : 0 ≤ thm2C R hR0 := by rw [thm2C]; positivity
  have hAA : 0 ≤ A + A ^ 2 := by positivity
  have hMabs : 2 * thm2C R hR0 * (9 * (A + A ^ 2) / Real.sqrt M) ≤ 1 := by
    have hs : 18 * thm2C R hR0 * (A + A ^ 2) ≤ Real.sqrt M :=
      Real.le_sqrt_of_sq_le (le_max_right _ _)
    have hsp : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM0
    rw [show 2 * thm2C R hR0 * (9 * (A + A ^ 2) / Real.sqrt M) =
      (18 * thm2C R hR0 * (A + A ^ 2)) / Real.sqrt M by ring, div_le_one hsp]
    exact hs
  have hMR : M ≤ M * R := le_mul_of_one_le_right hM0.le hR
  have hK1 := mulK_nonneg (gMinus M R hR0)
  have hK2 := mulK_nonneg (gPlus M R hR0)
  have hC0 : 0 ≤ mulK (gMinus M R hR0) * (2 * thm2C R hR0 * mulK (gPlus M R hR0)) := by positivity
  refine ⟨M, mulK (gMinus M R hR0) * (2 * thm2C R hR0 * mulK (gPlus M R hR0)), 8 * M * R + 1,
    hM1, hC0, by linarith, fun τ hτ a ha haA u hu N hN ↦ ?_⟩
  have := crY_half_le_linear hL hR hA hM hMabs (by linarith) a ha haA u hu N hN
  calc crY M τ (1 / 2) u ≤ _ := this
    _ = _ := by ring

end Est

end MathlibExt.Analysis.Scattering.CaroRogersLinearWeight3D
