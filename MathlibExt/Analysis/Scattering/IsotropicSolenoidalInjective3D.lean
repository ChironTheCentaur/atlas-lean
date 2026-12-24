/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.IsotropicBackgroundExample3D

/-!
# Symmetric solenoidal injectivity for isotropic backgrounds near the identity (`AH79B` rung 5)

`subCubeSymSolenoidalInjective_isotropic` (**capstone**): for `0 < L' < L` and `θ > 0` with
`θ L/2 < π` there is `ε > 0` such that symmetric solenoidal injectivity on `Q_{L'}` holds,
unconditionally, at every uniformly elliptic `A₀ = γ² · 1` with `γ > 0` of class `C²`,
`|γ - 1|, |∂ᵢγ| ≤ ε` on `Q̄_{L'}`, and `Δγ = γ Q` on `Q̄_L` for a lattice series `Q` of weighted
Wiener norm at most `ε`. It combines `subCubeSymSolenoidalInjective_of_near_one` with
`smallFourierDefect_isotropic`.

`subCube_kernel_isotropic`: for the same backgrounds, if `A₀` is also globally Lipschitz, an a.e.
symmetric `Z ∈ L²(Q_{L'})^{3×3}` has vanishing linearized data iff it is a weak gauge direction.

`exists_nonconstant_injective`: both conclusions hold at some nonconstant background.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ENNReal NNReal ContDiff Matrix Real

namespace MathlibExt.Analysis.Scattering.IsotropicSolenoidalInjective3D

/-- `ℝ³` as Euclidean space. -/
local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- The lattice `ℤ³`. -/
local notation "K3" => Fin 3 → ℤ

/-- The coordinate vector `eᵢ`. -/
local notation:max "𝐞(" i ")" => (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 3))

open MathlibExt.LinearAlgebra.Matrix.AdjugateLinearizedMetric3
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.LinearizedGaugeWeakSplit3D
open MathlibExt.Analysis.Scattering.InteriorGaugeKernelSubCube3D
open MathlibExt.Analysis.Scattering.ShrinkSmoothFourierGauge3D (closedCube3)
open MathlibExt.Analysis.Scattering.SubCubeSolenoidalInjectiveOne3D
open MathlibExt.Analysis.Scattering.SubCubeInjectiveNearOne3D
open MathlibExt.Analysis.Scattering.WienerCGO3D
open MathlibExt.Analysis.Scattering.IsotropicSmallDefect3D
open MathlibExt.Analysis.Scattering.IsotropicBackgroundExample3D

/-- A functional on `ℝ³` is bounded by its coordinates. -/
theorem norm_clm_le (T : R3 →L[ℝ] ℝ) {t : ℝ} (ht : 0 ≤ t) (h : ∀ i, |T 𝐞(i)| ≤ t) :
    ‖T‖ ≤ 3 * t := by
  refine T.opNorm_le_bound (by positivity) fun x => ?_
  have e : x = ∑ i : Fin 3, x i • 𝐞(i) := by
    ext j; fin_cases j <;> simp [Fin.sum_univ_three]
  have hx : ‖T x‖ ≤ ∑ i : Fin 3, ‖x i‖ * |T 𝐞(i)| := by
    conv_lhs => rw [e, map_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [map_smul, norm_smul, Real.norm_eq_abs (T _)]
  refine hx.trans ((Finset.sum_le_sum fun i _ => mul_le_mul (PiLp.norm_apply_le x i) (h i)
    (abs_nonneg _) (norm_nonneg _)).trans (le_of_eq ?_))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

/-- **Symmetric solenoidal injectivity for isotropic backgrounds near the identity.** The number
`ε` depends on `L', L, θ` only. -/
theorem subCubeSymSolenoidalInjective_isotropic {L' L θ : ℝ} (hL : 0 < L) (hL' : 0 < L')
    (hL'L : L' < L) (hθ : 0 < θ) (hθL : θ * (L / 2) < π) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {c C : ℝ} (hc : 0 < c) {γ : R3 → ℝ}, ContDiff ℝ 2 γ → (∀ x, 0 < γ x) →
      ∀ (hA : ∀ i j, ContDiff ℝ 1 fun x => ((γ x) ^ 2 • (1 : M3)) i j)
        (hE : IsAnisoElliptic c C fun x => (γ x) ^ 2 • (1 : M3)),
      (∀ x ∈ closedCube3 L', |γ x - 1| ≤ ε) →
      (∀ x ∈ closedCube3 L', ∀ i, |fderiv ℝ γ x 𝐞(i)| ≤ ε) →
      ∀ q : K3 → ℂ, wn q ≤ ENNReal.ofReal ε →
      (∀ x : R3, (∀ i, |x i| ≤ L / 2) →
        ((∑ i : Fin 3, fderiv ℝ (fun y => fderiv ℝ γ y 𝐞(i)) x 𝐞(i) : ℝ) : ℂ) =
          γ x * ser θ 0 q x) →
      SubCubeSymSolenoidalInjective L' hL hc hA hE := by
  obtain ⟨ε₁, hε₁, hnear⟩ := subCubeSymSolenoidalInjective_of_near_one hL'
  obtain ⟨ε₂, hε₂, hdef⟩ := smallFourierDefect_isotropic hL hL'L hθ hθL hε₁
  set ε : ℝ := min ε₂ (min (1 / 2) (ε₁ / 9)) with hεdef
  have hε : 0 < ε := lt_min hε₂ (lt_min (by norm_num) (by positivity))
  have h2 : ε ≤ ε₂ := min_le_left _ _
  have hh : ε ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have h9 : 9 * ε ≤ ε₁ := by
    have : ε ≤ ε₁ / 9 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  refine ⟨ε, hε, fun {c C} hc {γ} hγ hpos hA hE hγ1 hγ2 q hq hγq =>
    hnear hL hc hA hE (fun x hx i j => ?_) (fun x hx i j => ?_)
      (hdef hc hγ hpos hA hE (fun x hx => (hγ1 x hx).trans h2)
        (fun x hx i => (hγ2 x hx i).trans h2) q (hq.trans (ENNReal.ofReal_le_ofReal h2)) hγq)⟩
  · have h1 := abs_le.1 (hγ1 x hx)
    have hone : |(1 : M3) i j| ≤ 1 := by
      rw [Matrix.one_apply]; split_ifs <;> simp
    have e : ((γ x) ^ 2 • (1 : M3)) i j - (1 : M3) i j =
        (γ x - 1) * (γ x + 1) * (1 : M3) i j := by
      simp only [Matrix.smul_apply, smul_eq_mul]; ring
    have hp : |γ x + 1| ≤ 5 / 2 := by
      rw [abs_of_pos (by linarith [hpos x])]; linarith [h1.2]
    rw [e, abs_mul, abs_mul]
    calc |γ x - 1| * |γ x + 1| * |(1 : M3) i j| ≤ ε * (5 / 2) * 1 :=
          mul_le_mul (mul_le_mul (hγ1 x hx) hp (abs_nonneg _) hε.le) hone (abs_nonneg _)
            (by positivity)
      _ ≤ ε₁ := by linarith
  · have h1 := abs_le.1 (hγ1 x hx)
    have hone : |(1 : M3) i j| ≤ 1 := by
      rw [Matrix.one_apply]; split_ifs <;> simp
    have dγ := (hγ.differentiable (by norm_num)) x
    have hd : HasFDerivAt (fun z => ((γ z) ^ 2 • (1 : M3)) i j)
        ((1 : M3) i j • ((2 * γ x) • fderiv ℝ γ x)) x := by
      have h := ((hasDerivAt_pow 2 (γ x)).comp_hasFDerivAt x dγ.hasFDerivAt).mul_const
        ((1 : M3) i j)
      simpa [Function.comp_def, Matrix.smul_apply] using h
    rw [hd.fderiv, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (by linarith [hpos x] : 0 < 2 * γ x)]
    calc |(1 : M3) i j| * (2 * γ x * ‖fderiv ℝ γ x‖) ≤ 1 * (3 * (3 * ε)) :=
          mul_le_mul hone (mul_le_mul (by linarith [h1.2]) (norm_clm_le _ hε.le (hγ2 x hx))
            (norm_nonneg _) (by norm_num))
            (mul_nonneg (by linarith [hpos x]) (norm_nonneg _)) zero_le_one
      _ ≤ ε₁ := by linarith

/-- **The kernel for symmetric perturbations at isotropic backgrounds near the identity**: zero
linearized data iff a weak gauge direction. -/
theorem subCube_kernel_isotropic {L' L θ : ℝ} (hL : 0 < L) (hL' : 0 < L')
    (hL'L : L' < L) (hθ : 0 < θ) (hθL : θ * (L / 2) < π) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {c C : ℝ} (hc : 0 < c) {γ : R3 → ℝ}, ContDiff ℝ 2 γ → (∀ x, 0 < γ x) →
      ∀ (hA : ∀ i j, ContDiff ℝ 1 fun x => ((γ x) ^ 2 • (1 : M3)) i j)
        (hE : IsAnisoElliptic c C fun x => (γ x) ^ 2 • (1 : M3)) {KA : ℝ≥0},
      (∀ i j, LipschitzWith KA fun x => ((γ x) ^ 2 • (1 : M3)) i j) →
      (∀ x ∈ closedCube3 L', |γ x - 1| ≤ ε) →
      (∀ x ∈ closedCube3 L', ∀ i, |fderiv ℝ γ x 𝐞(i)| ≤ ε) →
      ∀ q : K3 → ℂ, wn q ≤ ENNReal.ofReal ε →
      (∀ x : R3, (∀ i, |x i| ≤ L / 2) →
        ((∑ i : Fin 3, fderiv ℝ (fun y => fderiv ℝ γ y 𝐞(i)) x 𝐞(i) : ℝ) : ℂ) =
          γ x * ser θ 0 q x) →
      ∀ Z : L2M L', (∀ᵐ x ∂(μBox3 L'), (ofE9 (Z x))ᵀ = ofE9 (Z x)) →
        ((∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h),
          ⟪Z, liftData L' hL hc hA hE hg hh⟫_ℝ = 0) ↔
          Z ∈ gaugeClosure L' fun x => (γ x) ^ 2 • (1 : M3)) := by
  obtain ⟨ε, hε, h⟩ := subCubeSymSolenoidalInjective_isotropic hL hL' hL'L hθ hθL
  exact ⟨ε, hε, fun hc _ hγ hpos hA hE _ hAL h1 h2 q hq hγq Z hZ =>
    subCube_kernel_eq_gaugeClosure hL hL'L hc hA hAL hE
      (h hc hγ hpos hA hE h1 h2 q hq hγq) Z hZ⟩

/-- **Injectivity and the kernel at a nonconstant background.** -/
theorem exists_nonconstant_injective {L' L : ℝ} (hL : 0 < L) (hL' : 0 < L') (hL'L : L' < L) :
    ∃ (γ : R3 → ℝ) (C : ℝ) (hA : ∀ i j, ContDiff ℝ 1 fun x => ((γ x) ^ 2 • (1 : M3)) i j)
      (hE : IsAnisoElliptic 1 C fun x => (γ x) ^ 2 • (1 : M3)),
      (∃ x ∈ closedCube3 L', ∃ y ∈ closedCube3 L', γ x ≠ γ y) ∧
      SubCubeSymSolenoidalInjective L' hL one_pos hA hE ∧
      ∀ Z : L2M L', (∀ᵐ x ∂(μBox3 L'), (ofE9 (Z x))ᵀ = ofE9 (Z x)) →
        ((∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h),
          ⟪Z, liftData L' hL one_pos hA hE hg hh⟫_ℝ = 0) ↔
          Z ∈ gaugeClosure L' fun x => (γ x) ^ 2 • (1 : M3)) := by
  have hθ : 0 < 1 / L := by positivity
  have hθL : 1 / L * (L / 2) < π := by
    have : 1 / L * (L / 2) = 1 / 2 := by field_simp
    rw [this]; linarith [Real.pi_gt_three]
  obtain ⟨ε, hε, h⟩ := subCubeSymSolenoidalInjective_isotropic hL hL' hL'L hθ hθL
  obtain ⟨γ, cγ, pγ, ⟨C, hE⟩, ⟨K, hK⟩, h1, h2, ⟨q, hq, hγq⟩, hne⟩ :=
    exists_nonconstant_background (θ := 1 / L) hL' hL'L hε
  have hA : ∀ i j, ContDiff ℝ 1 fun x => ((γ x) ^ 2 • (1 : M3)) i j := fun i j => by
    simp only [Matrix.smul_apply, smul_eq_mul]
    exact ((cγ.of_le (by norm_num)).pow 2).mul contDiff_const
  have hinj := h one_pos cγ pγ hA hE h1 h2 q hq hγq
  exact ⟨γ, C, hA, hE, hne, hinj, fun Z hZ =>
    subCube_kernel_eq_gaugeClosure hL hL'L one_pos hA hK hE hinj Z hZ⟩

end MathlibExt.Analysis.Scattering.IsotropicSolenoidalInjective3D
