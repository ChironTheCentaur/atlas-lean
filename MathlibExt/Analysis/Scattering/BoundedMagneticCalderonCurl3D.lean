/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.BoundedMagneticCalderonProp33Smooth3D
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-!
# Krupchyk–Uhlmann bounded magnetic Calderón in 3D: equal curls (rung M4d)

Krupchyk–Uhlmann (arXiv:1206.4727, Comm. Math. Phys. 327 (2014)), end of §3: from
`∫ ζ₀·(A₁ - A₂) e^{ix·ξ} = 0` for every admissible `ζ₀ ⊥ ξ` (rung M4c) it follows that
`curl A₁ = curl A₂` as distributions. This is published mathematics; the file is a formalization.

Route: for `ξ ≠ 0` and real `v ⊥ ξ`, the vectors `γ₁ = v/|v|`, `γ₂ = (ξ × v)/|ξ × v|` give
`ζ± = γ₁ ± iγ₂` with `IsCRZeta ζ± 1` and `ξ ⊥ Re ζ±, Im ζ±`; adding the two M4c identities gives
`v·Ŵ(ξ) = 0`. With `v = ξⱼeₖ - ξₖeⱼ` this is `ξⱼŴₖ = ξₖŴⱼ`. A test function is the Fourier
transform of the Schwartz function `ψ = 𝓕⁻ φ`, so `∂ⱼφ = 𝓕(-2πi xⱼ ψ)`, and moving `𝓕` onto
`Wₖ` turns `∫ Wₖ ∂ⱼφ - Wⱼ ∂ₖφ` into `∫ (-2πi)(ξⱼ𝓕Wₖ - ξₖ𝓕Wⱼ) ψ = 0`.

## Main results

* `isCRZeta_frame`: the frame `ζ± = γ₁ ± iγ₂` built from `v ⊥ ξ`.
* `sum_mul_fourierW_eq_zero`: `v·Ŵ(ξ) = 0` for every real `v ⊥ ξ`.
* `fourierW_cross`: `ξⱼŴₖ(ξ) = ξₖŴⱼ(ξ)`.
* `curlEqDistr_of_fourier`: an integrable `W` whose Fourier transform is parallel to `ξ`
  everywhere has `∫ Wₖ ∂ⱼφ = ∫ Wⱼ ∂ₖφ` for every test function `φ`.
* `curlEqDistr_of_data` (headline): under the hypotheses of rung M4b, `CurlEqDistr A₁ A₂`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.BoundedMagneticCalderonCurl3D

open MeasureTheory Metric Real Filter Topology Set
open MathlibExt.Analysis.Scattering.CaroRogersProp24R3Contract
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonProp33Smooth3D

section Frame

/-- The cross product `ξ × v` in coordinates. -/
def cr (ξ v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![ξ 1 * v 2 - ξ 2 * v 1, ξ 2 * v 0 - ξ 0 * v 2, ξ 0 * v 1 - ξ 1 * v 0]

theorem sum_cr_sq (ξ v : Fin 3 → ℝ) :
    ∑ j, cr ξ v j ^ 2 = (∑ j, ξ j ^ 2) * (∑ j, v j ^ 2) - (∑ j, ξ j * v j) ^ 2 := by
  simp only [Fin.sum_univ_three, cr, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

theorem sum_mul_cr_left (ξ v : Fin 3 → ℝ) : ∑ j, ξ j * cr ξ v j = 0 := by
  simp only [Fin.sum_univ_three, cr, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

theorem sum_mul_cr_right (ξ v : Fin 3 → ℝ) : ∑ j, v j * cr ξ v j = 0 := by
  simp only [Fin.sum_univ_three, cr, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- The frame `ζ = γ₁ + i σ γ₂` (`σ = ±1`) with `γ₁ = v/|v|`, `γ₂ = (ξ × v)/|ξ × v|`. -/
def frame (ξ v : Fin 3 → ℝ) (σ : ℝ) : Fin 3 → ℂ := fun j ↦
  ⟨(∑ i, v i ^ 2) ^ (-(1 / 2 : ℝ)) * v j,
    σ * ((∑ i, cr ξ v i ^ 2) ^ (-(1 / 2 : ℝ)) * cr ξ v j)⟩

theorem rpow_neg_half_sq {a : ℝ} (ha : 0 < a) : ((a ^ (-(1 / 2 : ℝ))) ^ 2) * a = 1 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]
  norm_num
  rw [Real.rpow_neg_one]
  exact inv_mul_cancel₀ ha.ne'

theorem isCRZeta_frame {ξ v : Fin 3 → ℝ} (hξ : 0 < ∑ j, ξ j ^ 2) (hv : 0 < ∑ j, v j ^ 2)
    (hξv : ∑ j, ξ j * v j = 0) {σ : ℝ} (hσ : σ ^ 2 = 1) :
    IsCRZeta (frame ξ v σ) 1 ∧ ∑ j, ξ j * (frame ξ v σ j).re = 0 ∧
      ∑ j, ξ j * (frame ξ v σ j).im = 0 := by
  have hb : 0 < ∑ j, cr ξ v j ^ 2 := by
    rw [sum_cr_sq, hξv]; nlinarith
  set c := (∑ i, v i ^ 2) ^ (-(1 / 2 : ℝ))
  set d := (∑ i, cr ξ v i ^ 2) ^ (-(1 / 2 : ℝ))
  have hc := rpow_neg_half_sq hv
  have hd := rpow_neg_half_sq hb
  simp only [frame]
  refine ⟨⟨one_pos, ?_, ?_, ?_⟩, ?_, ?_⟩
  · calc ∑ j, (c * v j) ^ 2 = c ^ 2 * ∑ j, v j ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = 1 ^ 2 := by rw [hc]; norm_num
  · calc ∑ j, (σ * (d * cr ξ v j)) ^ 2 = σ ^ 2 * (d ^ 2 * ∑ j, cr ξ v j ^ 2) := by
          rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = 1 ^ 2 := by rw [hd, hσ]; norm_num
  · calc ∑ j, c * v j * (σ * (d * cr ξ v j)) = c * σ * d * ∑ j, v j * cr ξ v j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = 0 := by rw [sum_mul_cr_right]; ring
  · calc ∑ j, ξ j * (c * v j) = c * ∑ j, ξ j * v j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = 0 := by rw [hξv]; ring
  · calc ∑ j, ξ j * (σ * (d * cr ξ v j)) = σ * d * ∑ j, ξ j * cr ξ v j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = 0 := by rw [sum_mul_cr_left]; ring

theorem frame_add (ξ v : Fin 3 → ℝ) (j : Fin 3) :
    frame ξ v 1 j + frame ξ v (-1) j =
      (2 * (∑ i, v i ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ) * (v j : ℂ) := by
  apply Complex.ext
  · simp [frame]; ring
  · simp [frame]

end Frame

section Fourier3

/-- `Ŵⱼ(ξ) = ∫ Wⱼ e^{ix·ξ}`, the transform in the convention of rung M4c. -/
def fW (W : Fin 3 → R3 → ℂ) (j : Fin 3) (ξ : R3) : ℂ :=
  ∫ x, W j x * Complex.exp (Complex.I * ∑ i, (ξ i : ℂ) * (x i : ℂ))

theorem continuous_expPhase (ξ : R3) :
    Continuous fun x : R3 ↦ Complex.exp (Complex.I * ∑ i, (ξ i : ℂ) * (x i : ℂ)) :=
  Complex.continuous_exp.comp (continuous_const.mul
    (continuous_finsetSum _ fun j _ ↦ Complex.continuous_ofReal.comp (by fun_prop)
      |>.mul (Complex.continuous_ofReal.comp (by fun_prop))))

theorem integrable_mul_expPhase {f : R3 → ℂ} (hf : Integrable f volume) (ξ : R3) :
    Integrable (fun x ↦ f x * Complex.exp (Complex.I * ∑ i, (ξ i : ℂ) * (x i : ℂ))) volume := by
  have := hf.bdd_mul (continuous_expPhase ξ).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ (norm_exp_I_mul_sum ξ x).le)
  simpa [mul_comm] using this

/-- The M4c integral is linear in `ζ₀`. -/
theorem integral_sum_mul_expPhase {W : Fin 3 → R3 → ℂ} (hW : ∀ j, Integrable (W j) volume)
    (ζ : Fin 3 → ℂ) (ξ : R3) :
    ∫ x, (∑ j, ζ j * W j x) * Complex.exp (Complex.I * ∑ i, (ξ i : ℂ) * (x i : ℂ)) =
      ∑ j, ζ j * fW W j ξ := by
  have h : ∀ x, (∑ j, ζ j * W j x) * Complex.exp (Complex.I * ∑ i, (ξ i : ℂ) * (x i : ℂ)) =
      ∑ j, ζ j * (W j x * Complex.exp (Complex.I * ∑ i, (ξ i : ℂ) * (x i : ℂ))) := fun x ↦ by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [h]
  rw [integral_finsetSum _ fun j _ ↦ (integrable_mul_expPhase (hW j) ξ).const_mul _]
  exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _

/-- If `∫ ζ·W e^{ix·ξ} = 0` for every admissible `ζ` with `ξ ⊥ Re ζ, Im ζ`, then `v·Ŵ(ξ) = 0`
for every real `v ⊥ ξ`. -/
theorem sum_mul_fW_eq_zero {W : Fin 3 → R3 → ℂ} {ξ : R3}
    (hzero : ∀ ζ : Fin 3 → ℂ, IsCRZeta ζ 1 → ∑ j, ξ j * (ζ j).re = 0 →
      ∑ j, ξ j * (ζ j).im = 0 → ∑ j, ζ j * fW W j ξ = 0)
    (hξ : 0 < ∑ j, ξ j ^ 2) {v : Fin 3 → ℝ} (hξv : ∑ j, ξ j * v j = 0) :
    ∑ j, (v j : ℂ) * fW W j ξ = 0 := by
  rcases (Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ sq_nonneg (v j)).lt_or_eq with hv | hv
  · have h1 := isCRZeta_frame (ξ := fun j ↦ ξ j) hξ hv hξv (σ := 1) (by norm_num)
    have h2 := isCRZeta_frame (ξ := fun j ↦ ξ j) hξ hv hξv (σ := -1) (by norm_num)
    have e1 := hzero _ h1.1 h1.2.1 h1.2.2
    have e2 := hzero _ h2.1 h2.2.1 h2.2.2
    have hsum : ∑ j, (frame (fun j ↦ ξ j) v 1 j + frame (fun j ↦ ξ j) v (-1) j) * fW W j ξ = 0 := by
      simp_rw [add_mul]; rw [Finset.sum_add_distrib, e1, e2, add_zero]
    simp_rw [frame_add, mul_assoc] at hsum
    rw [← Finset.mul_sum] at hsum
    have hc : (2 * (∑ i, v i ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ) ≠ 0 := by positivity
    exact (mul_eq_zero.1 hsum).resolve_left (by exact_mod_cast hc)
  · have : ∀ j, v j = 0 := fun j ↦ by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun j (_ : j ∈ Finset.univ) ↦
        sq_nonneg (v j)).1 hv.symm j (Finset.mem_univ _)
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    simp [this]

/-- `ξⱼŴₖ(ξ) = ξₖŴⱼ(ξ)`. -/
theorem fW_cross {W : Fin 3 → R3 → ℂ} {ξ : R3}
    (hzero : ∀ ζ : Fin 3 → ℂ, IsCRZeta ζ 1 → ∑ j, ξ j * (ζ j).re = 0 →
      ∑ j, ξ j * (ζ j).im = 0 → ∑ j, ζ j * fW W j ξ = 0) (j k : Fin 3) :
    (ξ j : ℂ) * fW W k ξ = (ξ k : ℂ) * fW W j ξ := by
  rcases (Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ sq_nonneg (ξ j)).lt_or_eq with hξ | hξ
  · set v : Fin 3 → ℝ := fun i ↦ (if i = k then ξ j else 0) - (if i = j then ξ k else 0) with hvdef
    have hξv : ∑ i, ξ i * v i = 0 := by
      have key : ∀ i, ξ i * v i =
          (if i = k then ξ k * ξ j else 0) - (if i = j then ξ j * ξ k else 0) := by
        intro i; simp only [hvdef]; split_ifs <;> simp_all
      simp_rw [key]; rw [Finset.sum_sub_distrib]; simp [Finset.sum_ite_eq', mul_comm]
    have h := sum_mul_fW_eq_zero hzero hξ hξv
    have key : ∀ i, ((v i : ℝ) : ℂ) * fW W i ξ =
        (if i = k then (ξ j : ℂ) * fW W k ξ else 0) -
          (if i = j then (ξ k : ℂ) * fW W j ξ else 0) := by
      intro i; simp only [hvdef]; split_ifs <;> simp_all
    simp_rw [key] at h
    rw [Finset.sum_sub_distrib] at h
    simpa [Finset.sum_ite_eq', sub_eq_zero] using h
  · have : ∀ i, ξ i = 0 := fun i ↦ by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun j (_ : j ∈ Finset.univ) ↦
        sq_nonneg (ξ j)).1 hξ.symm i (Finset.mem_univ _)
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    simp [this]

end Fourier3

section Distr

open SchwartzMap FourierTransform LineDeriv

/-- `-2πi yⱼ ψ(y)` as a Schwartz function, evaluated. -/
theorem gj_apply (ψ : 𝓢(R3, ℂ)) (j : Fin 3) (y : R3) :
    ((-(2 * π * Complex.I)) • smulLeftCLM ℂ (inner ℝ · (EuclideanSpace.single j (1:ℝ))) ψ) y
      = -(2 * π * Complex.I) * (y j * ψ y) := by
  have : (inner ℝ · (EuclideanSpace.single j (1:ℝ)) : R3 → ℝ).HasTemperateGrowth := by fun_prop
  rw [smul_apply, smulLeftCLM_apply_apply this]
  simp [EuclideanSpace.inner_single_right]

/-- Mathlib's `𝓕` (kernel `e^{-2πi⟨x,ξ⟩}`) is `Ŵ` at `-2πξ`. -/
theorem fourier_eq_fW (W : Fin 3 → R3 → ℂ) (i : Fin 3) (ξ : R3) :
    𝓕 (W i) ξ = fW W i ((-2 * π) • ξ) := by
  rw [Real.fourier_eq']
  simp only [fW]
  congr 1; ext x
  rw [smul_eq_mul, mul_comm]; congr 2
  simp only [neg_mul, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_ofNat, neg_smul,
    PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_neg_distrib, mul_neg, neg_inj,
    PiLp.inner_apply, Complex.ofReal_sum, Finset.mul_sum, RCLike.inner_apply, conj_trivial]
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring

/-- `∫ W 𝓕g = ∫ 𝓕W g` for integrable `W` and Schwartz `g`. -/
theorem integral_mul_fourier_schwartz {W : R3 → ℂ} (hW : Integrable W) (g : 𝓢(R3, ℂ)) :
    ∫ x, W x * 𝓕 g x = ∫ ξ, 𝓕 W ξ * g ξ := by
  have := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ R3) (μ := volume)
    (ν := volume) Real.continuous_fourierChar continuous_inner hW g.integrable
  simp only [flip_innerₗ, smul_eq_mul] at this
  rw [fourier_coe]; exact this.symm

/-- An integrable `W` with `ξⱼŴₖ = ξₖŴⱼ` everywhere has equal distributional cross
derivatives: `∫ Wₖ ∂ⱼφ = ∫ Wⱼ ∂ₖφ`. -/
theorem curlEqDistr_of_fourier {W : Fin 3 → R3 → ℂ} (hW : ∀ j, Integrable (W j) volume)
    (hcross : ∀ (η : R3) (j k : Fin 3), (η j : ℂ) * fW W k η = (η k : ℂ) * fW W j η)
    {φ : R3 → ℂ} (hφ : IsTest φ) (j k : Fin 3) :
    ∫ x, W k x * pd j φ x = ∫ x, W j x * pd k φ x := by
  set Φ : 𝓢(R3, ℂ) := hφ.2.toSchwartzMap hφ.1 with hΦ
  set ψ : 𝓢(R3, ℂ) := 𝓕⁻ Φ with hψ
  set g : Fin 3 → 𝓢(R3, ℂ) := fun i ↦
    (-(2 * π * Complex.I)) • smulLeftCLM ℂ (inner ℝ · (EuclideanSpace.single i (1:ℝ))) ψ with hg
  have hpd : ∀ i x, pd i φ x = 𝓕 (g i) x := by
    intro i x
    have h1 : pd i φ x = (∂_{EuclideanSpace.single i (1:ℝ)} Φ) x := by
      rw [lineDerivOp_apply_eq_fderiv]; rfl
    rw [h1, show Φ = 𝓕 ψ from (fourier_fourierInv_eq Φ).symm, lineDerivOp_fourier_eq]
  have hside : ∀ a b, ∫ x, W a x * pd b φ x =
      ∫ ξ, fW W a ((-2 * π) • ξ) * (-(2 * π * Complex.I) * (ξ b * ψ ξ)) := by
    intro a b
    simp_rw [hpd]
    rw [integral_mul_fourier_schwartz (hW a)]
    simp_rw [fourier_eq_fW, hg, gj_apply]
  rw [hside, hside]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
  have h := hcross ((-2 * π) • ξ) j k
  simp only [PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul] at h
  have hπ : ((-2 * π : ℝ) : ℂ) ≠ 0 := by
    have : (-2 * π : ℝ) ≠ 0 := by nlinarith [pi_pos]
    exact_mod_cast this
  have h' : (ξ j : ℂ) * fW W k ((-2 * π) • ξ) = (ξ k : ℂ) * fW W j ((-2 * π) • ξ) := by
    apply mul_left_cancel₀ hπ; rw [← mul_assoc, ← mul_assoc]; exact_mod_cast h
  change fW W k _ * _ = fW W j _ * _
  linear_combination (-(2 * π * Complex.I) * ψ ξ) * h'

end Distr

section Headline

/-- **Krupchyk–Uhlmann (2014), end of §3, `n = 3`.** Under the hypotheses of rung M4b
(bounded potentials supported in `closedBall 0 R`, everywhere bounds `a`, `Q₀`, and the data of
`(A₁, q₁)` contained in those of `(A₂, q₂)`), `curl A₁ = curl A₂` as distributions. -/
theorem curlEqDistr_of_data {R R' a Q₀ : ℝ} (hR : 0 < R) (hRR' : R < R') (ha : 0 ≤ a)
    (hQ : 0 ≤ Q₀) {A₁ A₂ : Fin 3 → R3 → ℂ} {q₁ q₂ : R3 → ℂ}
    (hA₁ : ∀ j, IsBddMagPot R (A₁ j)) (hA₂ : ∀ j, IsBddMagPot R (A₂ j))
    (hq₁ : IsBddMagPot R q₁) (hq₂ : IsBddMagPot R q₂)
    (hA₁a : ∀ j x, ‖A₁ j x‖ ≤ a) (hA₂a : ∀ j x, ‖A₂ j x‖ ≤ a)
    (hq₁a : ∀ x, ‖q₁ x‖ ≤ Q₀) (hq₂a : ∀ x, ‖q₂ x‖ ≤ Q₀)
    (hdata : ExteriorMagDataSubset R R' A₁ q₁ A₂ q₂) :
    CurlEqDistr A₁ A₂ := by
  set W : Fin 3 → R3 → ℂ := fun j x ↦ A₁ j x - A₂ j x with hWdef
  have hW : ∀ j, Integrable (W j) volume := fun j ↦
    (integrable_of_isBddMagPot (hA₁ j)).sub (integrable_of_isBddMagPot (hA₂ j))
  have hcross : ∀ (η : R3) (j k : Fin 3), (η j : ℂ) * fW W k η = (η k : ℂ) * fW W j η := by
    intro η
    refine fW_cross fun ζ hζ hr hi ↦ ?_
    rw [← integral_sum_mul_expPhase hW]
    exact integral_zeta_W_exp_eq_zero hR hRR' ha hQ hA₁ hA₂ hq₁ hq₂ hA₁a hA₂a hq₁a hq₂a hdata
      hζ hr hi
  intro φ hφ j k
  exact curlEqDistr_of_fourier hW hcross hφ j k

end Headline

end MathlibExt.Analysis.Scattering.BoundedMagneticCalderonCurl3D
