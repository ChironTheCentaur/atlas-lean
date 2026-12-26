/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticPhaseBernstein3D
public import MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPhase3D

/-!
# MS3d-P1: frames, planes and the sup bound of the Cauchy-transform phase

* `frameZ U = U e₁ + i U e₂` for `U ∈ O(3)` is `IsUnitCR` (`isUnitCR_frameZ`);
* for `IsUnitCR ζ₀`, `planeMap ζ₀` is a linear isometry `ℂ →ₗᵢ[ℝ] R3` (`planeIso`);
* `enorm_cauchyPhase_le_slobNorm`: `‖cauchyPhase ζ₀ g x‖ₑ ≤ C · slobNorm σ g` for `σ > 1/3`,
  uniformly in `ζ₀` (hence in the frame `U`) and `x`, for continuous `g` vanishing off a ball.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D

open MeasureTheory Set
open scoped ENNReal LineDeriv SchwartzMap
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPhase3D

/-- `u + i v` as a vector in `ℂ³`. -/
def frameZ' (u v : R3) : Fin 3 → ℂ := fun j => ⟨u j, v j⟩

/-- `U e₁ + i U e₂`, the complex direction `Ue` of the frame `U`. -/
def frameZ (U : R3 ≃ₗᵢ[ℝ] R3) : Fin 3 → ℂ :=
  frameZ' (U (EuclideanSpace.single 0 1)) (U (EuclideanSpace.single 1 1))

theorem isUnitCR_frameZ' {u v : R3} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : inner ℝ u v = 0) :
    IsUnitCR (frameZ' u v) := by
  refine ⟨?_, ?_, ?_⟩
  · have h : ‖u‖ ^ 2 = 1 := by rw [hu]; norm_num
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)] at h
    simpa [frameZ'] using h
  · have h : ‖v‖ ^ 2 = 1 := by rw [hv]; norm_num
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)] at h
    simpa [frameZ'] using h
  · have := huv
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial] at this
    simpa [frameZ', mul_comm] using this

theorem isUnitCR_frameZ (U : R3 ≃ₗᵢ[ℝ] R3) : IsUnitCR (frameZ U) := by
  refine isUnitCR_frameZ' (by simp) (by simp) ?_
  rw [LinearIsometryEquiv.inner_map_map]
  simp [EuclideanSpace.inner_single_left]

theorem norm_planeMap {ζ0 : Fin 3 → ℂ} (hζ : IsUnitCR ζ0) (w : ℂ) :
    ‖planeMap ζ0 w‖ = ‖w‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), planeMap_apply, norm_add_sq_real,
    norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right, inner_reVec_imVec hζ,
    norm_reVec hζ, norm_imVec hζ, Complex.sq_norm, Complex.normSq_apply]
  simp only [Real.norm_eq_abs, mul_one, mul_zero, add_zero]
  rw [sq_abs, sq_abs]; ring

/-- `planeMap ζ₀` as a linear isometry. -/
def planeIso {ζ0 : Fin 3 → ℂ} (hζ : IsUnitCR ζ0) : ℂ →ₗᵢ[ℝ] R3 where
  toLinearMap := (planeL ζ0).toLinearMap
  norm_map' := norm_planeMap hζ

theorem planeIso_apply {ζ0 : Fin 3 → ℂ} (hζ : IsUnitCR ζ0) (w : ℂ) :
    planeIso hζ w = planeMap ζ0 w := rfl

/-- **Phase sup bound, uniform in the frame.** -/
theorem enorm_cauchyPhase_le_slobNorm {σ : ℝ} (hσ : 1 / 3 < σ) (ρ : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ ζ0 : Fin 3 → ℂ, IsUnitCR ζ0 → ∀ g : R3 → ℂ, Continuous g →
      (∀ z, ρ < ‖z‖ → g z = 0) → ∀ x : R3, ‖cauchyPhase ζ0 g x‖ₑ ≤ C * slobNorm σ g := by
  obtain ⟨C, hC, hb⟩ := enorm_cauchy_plane_le_slobNorm hσ ρ
  refine ⟨C, hC, fun ζ0 hζ g hg hgρ x => ?_⟩
  rw [cauchyPhase_eq, eNorm_mul]
  have h2 : ‖(((2 * Real.pi)⁻¹ : ℝ) : ℂ)‖ₑ ≤ 1 := by
    rw [← ofReal_norm, ENNReal.ofReal_le_one, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (by linarith [Real.two_le_pi])
  calc _ ≤ 1 * ‖∫ w : ℂ, w⁻¹ * g (x - planeMap ζ0 w)‖ₑ := mul_le_mul' h2 le_rfl
    _ = ‖∫ w : ℂ, w⁻¹ * g (x - planeIso hζ w)‖ₑ := by rw [one_mul]; rfl
    _ ≤ _ := hb g hg hgρ (planeIso hζ) x

/-! ## P2: smoothness of the low-pass piece and the Haberman phase -/

theorem differentiable_convK_dil (κ : 𝓢(R3, ℂ)) {N : ℝ} (hN : 0 < N) {f : R3 → ℂ}
    (hf : Integrable f) : Differentiable ℝ (convK (dil N κ) f) := fun a => by
  have hκ1 : ContDiff ℝ 1 (κ : R3 → ℂ) := κ.smooth 1
  have hB1 : ∀ x, ‖fderiv ℝ (κ : R3 → ℂ) x‖ ≤
      SchwartzMap.seminorm ℝ 0 0 (SchwartzMap.fderivCLM ℝ R3 ℂ κ) := fun x => by
    rw [← SchwartzMap.fderivCLM_apply ℝ]; exact SchwartzMap.norm_le_seminorm ℝ _ x
  exact (hasFDerivAt_convK (contDiff_dil hκ1 N) (norm_dil_le hN (fun x => κ.norm_le_seminorm ℝ x))
    (norm_fderiv_dil_le κ.differentiable hN hB1) hf a).differentiableAt

/-- `dil N κ ∗ f` is smooth for a Schwartz `κ` and `f ∈ L¹`. -/
theorem contDiff_convK_dil {N : ℝ} (hN : 0 < N) {f : R3 → ℂ} (hf : Integrable f)
    (κ : 𝓢(R3, ℂ)) : ContDiff ℝ (⊤ : ℕ∞) (convK (dil N κ) f) := by
  have key : ∀ n : ℕ, ∀ κ : 𝓢(R3, ℂ), ContDiff ℝ n (convK (dil N κ) f) := by
    intro n
    induction n with
    | zero => intro κ; exact contDiff_zero.2 (differentiable_convK_dil κ hN hf).continuous
    | succ n ih =>
      intro κ
      have : ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 := by push_cast; rfl
      rw [this, contDiff_succ_iff_fderiv_apply]
      refine ⟨differentiable_convK_dil κ hN hf, fun h => absurd h (by simp), fun y => ?_⟩
      have heq : (fun x => fderiv ℝ (convK (dil N κ) f) x y) =
          fun x => (N : ℂ) * convK (dil N ⇑(∂_{y} κ : 𝓢(R3, ℂ))) f x :=
        funext fun x => fderiv_convK_dil_apply κ hN hf x y
      rw [heq]
      exact contDiff_const.mul (ih _)
  exact contDiff_infty.2 fun n => key n κ

/-- The source of the Haberman phase: `χ · (Ue)·(dil N κ ∗ A)`. -/
def habSrc (κ : 𝓢(R3, ℂ)) (χ : R3 → ℂ) (N : ℝ) (U : R3 ≃ₗᵢ[ℝ] R3) (A : Fin 3 → R3 → ℂ)
    (x : R3) : ℂ :=
  χ x * ∑ j, frameZ U j * convK (dil N κ) (A j) x

/-- The Haberman phase `φ = ∂̄_{Ue}⁻¹ (χ Ue·A_{≤N})`. -/
def habPhase (κ : 𝓢(R3, ℂ)) (χ : R3 → ℂ) (N : ℝ) (U : R3 ≃ₗᵢ[ℝ] R3) (A : Fin 3 → R3 → ℂ) :
    R3 → ℂ :=
  cauchyPhase (frameZ U) (habSrc κ χ N U A)

theorem contDiff_habSrc (κ : 𝓢(R3, ℂ)) {χ : R3 → ℂ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) {N : ℝ}
    (hN : 0 < N) (U : R3 ≃ₗᵢ[ℝ] R3) {A : Fin 3 → R3 → ℂ} (hA : ∀ j, Integrable (A j)) :
    ContDiff ℝ (⊤ : ℕ∞) (habSrc κ χ N U A) := by
  unfold habSrc
  exact hχ.mul (ContDiff.sum fun j _ =>
    contDiff_const.mul (contDiff_convK_dil hN (hA j) κ))

theorem hasCompactSupport_habSrc (κ : 𝓢(R3, ℂ)) {χ : R3 → ℂ} (hχc : HasCompactSupport χ)
    (N : ℝ) (U : R3 ≃ₗᵢ[ℝ] R3) (A : Fin 3 → R3 → ℂ) : HasCompactSupport (habSrc κ χ N U A) :=
  hχc.mul_right

/-- **The `∂̄`-equation** `Ue·∇φ = χ Ue·A_{≤N}`. -/
theorem dbar_habPhase (κ : 𝓢(R3, ℂ)) {χ : R3 → ℂ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχc : HasCompactSupport χ) {N : ℝ} (hN : 0 < N) (U : R3 ≃ₗᵢ[ℝ] R3)
    {A : Fin 3 → R3 → ℂ} (hA : ∀ j, Integrable (A j)) (x : R3) :
    ∑ j, frameZ U j * pd j (habPhase κ χ N U A) x = habSrc κ χ N U A x :=
  dbar_cauchyPhase (isUnitCR_frameZ U) (contDiff_habSrc κ hχ hN U hA)
    (hasCompactSupport_habSrc κ hχc N U A) x

theorem contDiff_habPhase (κ : 𝓢(R3, ℂ)) {χ : R3 → ℂ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχc : HasCompactSupport χ) {N : ℝ} (hN : 0 < N) (U : R3 ≃ₗᵢ[ℝ] R3)
    {A : Fin 3 → R3 → ℂ} (hA : ∀ j, Integrable (A j)) :
    ContDiff ℝ (⊤ : ℕ∞) (habPhase κ χ N U A) :=
  contDiff_cauchyPhase (isUnitCR_frameZ U) (contDiff_habSrc κ hχ hN U hA)
    (hasCompactSupport_habSrc κ hχc N U A)

end MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
