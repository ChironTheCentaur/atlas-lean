/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.RungeDensity2D
public import MathlibExt.Analysis.Scattering.PassiveNonResonance2D
public import MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D

/-!
# Equal 2D plane-wave far fields determine a passive `C¹_c` contrast (DT link 5, T5b)

The 2D far-field theorem of diffraction tomography: for `k > 0` and complex contrasts
`η₁, η₂ ∈ C¹_c(D_ρ)` with `Im ηⱼ ≥ 0`, if the far fields of the plane-wave total fields agree,
`A₁(θ', θ) = A₂(θ', θ)` for all `θ, θ' ∈ S¹` at that single `k`, then `η₁ = η₂`.

## Route

1. Two-contrast identity (`RungeDensity2D.integral_sub_mul_totalField_eq_zero`):
   `∫_X (η₁ - η₂) u₁(·, θ) u₂(·, d) = 0` for all unit `θ, d`.
2. Dual Runge density (`RungeDensity2D.dualRunge2D`) twice, once per contrast, moves this
   orthogonality from plane-wave total fields to **all** `L²` distributional solutions of
   `(Δ + k²(1 + ηⱼ)) v = 0` on the disc `D_{ρ+1}`: the dual potential `w` vanishes off
   `closedBall 0 ρ` and solves `(Δ + k²(1 + η)) w = -g`, and the mollifier pairing
   (`integral_mul_eq_zero_of_veryWeak`, the argument of rung 4 with a general right-hand side)
   gives `∫ v g = 0`.
3. Bukhgeim's theorem (`bukhgeim_uniqueness`, rung 3b) for the cut-off potentials
   `χ k² (1 + ηⱼ) ∈ C¹_c(D_{ρ+3})`.

Forward invertibility `IsUnit (1 - V_k ηⱼ)` is discharged for passive contrasts by
`PassiveNonResonance2D.isUnit_one_sub_lsOp2D_of_passive` (rung R5e-4); the theorem is also stated
with invertibility as a hypothesis (`planeWave_farField_uniqueness2D_of_isUnit`), which covers
non-passive contrasts at non-resonant `k`.

The scattering layer lives on `ℝ² = EuclideanSpace ℝ (Fin 2)` and Bukhgeim's on `ℂ`; they are
joined by the linear isometry `ℂ ≃ ℝ²` of the basis `(1, i)` (`toR2`), which preserves Lebesgue
measure and the Laplacian (`laplacian_comp_linearIsometryEquiv`).

## Main results

* `integral_mul_eq_zero_of_veryWeak` (on `ℂ`): `w ∈ L²` vanishing off a compact `K ⊆ D_ρ` with
  `(Δ + q) w = -g` very weakly is orthogonal-making: `∫_{D_ρ} v g = 0` for every weak solution `v`
  of `(Δ + q) v = 0`.
* `laplacian_comp_linearIsometryEquiv`: `Δ (φ ∘ L) = (Δ φ) ∘ L`.
* `integral_mul_weakSol_eq_zero`: dual Runge on `ℂ`: orthogonality to all plane-wave total fields
  implies orthogonality to all weak solutions on `D_{ρ+1}`.
* **`planeWave_farField_uniqueness2D_of_isUnit`**, **`planeWave_farField_uniqueness2D`**.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped RealInnerProductSpace ENNReal NNReal
open MeasureTheory Filter Topology Set Laplacian
open MathlibExt.Analysis.Scattering.HankelGreen2D
open MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D
open MathlibExt.Analysis.Scattering.RungeDensity2D
open MathlibExt.Analysis.Scattering.BukhgeimCauchyTransform2D
open MathlibExt.Analysis.Scattering.BukhgeimUniqueness2D
open MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D

namespace MathlibExt.Analysis.Scattering.PlaneWaveFarFieldUniqueness2D

/-! ### The mollifier pairing with a general right-hand side (on `ℂ`) -/

section Pairing

variable {ρ : ℝ} {q u w G : ℂ → ℂ} {K : Set ℂ}

/-- One mollification scale: `∫ u (φ_ε ⋆ G) = -∫ u q (φ_ε ⋆ w)` when `Δ w = G` weakly in `D_ρ`,
`w, G` vanish off `K`, and `(Δ + q) u = 0` weakly. (Rung 4's `integral_mul_mollify_alessG_eq`
with `G` general.) -/
theorem integral_mul_mollify_weak_eq (hq : IsBddPot q) (hu : IsWeakSol ρ q u)
    (hw : MemLp w 2 (μD ρ)) (hw0 : ∀ z, z ∉ K → w z = 0) (hG0 : ∀ z, z ∉ K → G z = 0)
    (hW : ∀ ψ : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ disc ρ →
      ∫ z, w z * Δ ψ z ∂μD ρ = ∫ z, G z * ψ z ∂μD ρ)
    {ε : ℝ} (hε : 0 < ε) (hεK : Metric.cthickening (2 * ε) K ⊆ disc ρ) :
    ∫ x, u x * (∫ y, moll ε hε (x - y) * G y ∂μD ρ) ∂μD ρ =
      -∫ x, (u x * q x) * (∫ y, moll ε hε (x - y) * w y ∂μD ρ) ∂μD ρ := by
  set L := Δ (moll ε hε) with hLdef
  obtain ⟨CL, hCL⟩ := exists_bound_laplacian_moll hε
  obtain ⟨Cm, hCm⟩ := exists_bound_moll hε
  obtain ⟨C₂, hC₂⟩ := hq.bdd
  have hwi : Integrable w (μD ρ) := hw.integrable one_le_two
  have hu₂i : Integrable u (μD ρ) := hu.1.integrable one_le_two
  have hεs : ∀ a ∈ Metric.cthickening ε K, Metric.closedBall a ε ⊆ disc ρ := fun a ha =>
    ((Metric.closedBall_subset_cthickening ha ε).trans
      (Metric.cthickening_cthickening_subset hε.le hε.le K)).trans
      ((Metric.cthickening_mono (by linarith) K).trans hεK)
  have hKs : ∀ a ∈ K, Metric.closedBall a ε ⊆ disc ρ := fun a ha =>
    hεs a (Metric.self_subset_cthickening K ha)
  have hF : Integrable (Function.uncurry fun x y => L (x - y) * (u x * w y))
      ((μD ρ).prod (μD ρ)) :=
    (hu₂i.mul_prod hwi).bdd_mul
      ((continuous_laplacian_moll hε).comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable
      (Eventually.of_forall fun p => hCL _)
  have hx : ∀ x, ∫ y, L (x - y) * (u x * w y) ∂μD ρ =
      u x * ∫ y, moll ε hε (x - y) * G y ∂μD ρ := fun x => by
    have e : ∫ y, L (x - y) * (u x * w y) ∂μD ρ = u x * ∫ y, L (x - y) * w y ∂μD ρ := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun y => by ring)
    rw [e]
    congr 1
    by_cases hxK : x ∈ Metric.cthickening ε K
    · have hψ := isTest_moll_sub hε x (hεs x hxK)
      have hW' := hW (fun z => moll ε hε (z - x)) ((contDiff_moll_top hε).comp (contDiff_id.sub contDiff_const))
        hψ.hasCompactSupport hψ.tsupport_subset
      have e1 : ∀ y, Δ (fun z => moll ε hε (z - x)) y = L (x - y) := fun y => by
        rw [laplacian_comp_sub, ← laplacian_moll_neg hε, neg_sub]
      simp_rw [e1] at hW'
      rw [show (∫ y, L (x - y) * w y ∂μD ρ) = ∫ y, w y * L (x - y) ∂μD ρ from
        integral_congr_ae (Eventually.of_forall fun y => mul_comm _ _), hW']
      exact integral_congr_ae (Eventually.of_forall fun y => by
        simp only [moll_sub_comm hε x y]; ring)
    · have hfar : ∀ y ∈ K, ε < ‖x - y‖ := fun y hy => by
        by_contra h
        exact hxK (Metric.mem_cthickening_of_dist_le x y ε K hy (by rw [dist_eq_norm]; linarith))
      rw [integral_eq_zero_of_ae, integral_eq_zero_of_ae]
      all_goals
        refine Eventually.of_forall fun y => ?_
        by_cases hyK : y ∈ K
        · simp [hLdef, moll_eq_zero hε (hfar y hyK), laplacian_moll_eq_zero hε (hfar y hyK)]
        · simp [hG0 y hyK, hw0 y hyK]
  have hy : ∀ y, ∫ x, L (x - y) * (u x * w y) ∂μD ρ =
      -∫ x, moll ε hε (x - y) * ((u x * q x) * w y) ∂μD ρ := by
    intro y
    by_cases hyK : y ∈ K
    · have hψ := isTest_moll_sub hε y (hKs y hyK)
      have h0 := hu.2 _ hψ.contDiff hψ.hasCompactSupport hψ.tsupport_subset
      simp_rw [laplacian_comp_sub] at h0
      have i1 : Integrable (fun x => u x * L (x - y)) (μD ρ) :=
        integrable_mul_of_bound hu.1
          ((continuous_laplacian_moll hε).comp
            (continuous_id.sub continuous_const)).aestronglyMeasurable
          (fun x => hCL _)
      have i2 : Integrable (fun x => u x * (q x * moll ε hε (x - y))) (μD ρ) :=
        integrable_mul_of_bound hu.1
          (hq.measurable.aestronglyMeasurable.mul
            ((continuous_moll hε).comp (continuous_id.sub continuous_const)).aestronglyMeasurable)
          (C := C₂ * Cm) fun x => by
            rw [norm_mul]
            exact mul_le_mul (hC₂ x) (hCm _) (norm_nonneg _) ((norm_nonneg _).trans (hC₂ x))
      have hsplit : ∫ x, u x * L (x - y) ∂μD ρ =
          -∫ x, u x * (q x * moll ε hε (x - y)) ∂μD ρ := by
        rw [eq_neg_iff_add_eq_zero, ← integral_add i1 i2, ← h0]
        exact integral_congr_ae (Eventually.of_forall fun x => by ring)
      have ea : ∫ x, L (x - y) * (u x * w y) ∂μD ρ = w y * ∫ x, u x * L (x - y) ∂μD ρ := by
        rw [← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun x => by ring)
      have eb : ∫ x, moll ε hε (x - y) * ((u x * q x) * w y) ∂μD ρ =
          w y * ∫ x, u x * (q x * moll ε hε (x - y)) ∂μD ρ := by
        rw [← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun x => by ring)
      rw [ea, eb, hsplit, mul_neg]
    · simp [hw0 y hyK]
  have hF2 : Integrable (Function.uncurry fun x y => moll ε hε (x - y) * ((u x * q x) * w y))
      ((μD ρ).prod (μD ρ)) := by
    have hq' : Integrable (fun x => u x * q x) (μD ρ) :=
      integrable_mul_of_bound hu.1 hq.measurable.aestronglyMeasurable hC₂
    exact (hq'.mul_prod hwi).bdd_mul
      ((continuous_moll hε).comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable
      (Eventually.of_forall fun p => hCm _)
  have hsw1 := integral_integral_swap hF
  have hsw2 := integral_integral_swap hF2
  calc ∫ x, u x * (∫ y, moll ε hε (x - y) * G y ∂μD ρ) ∂μD ρ
      = ∫ x, ∫ y, L (x - y) * (u x * w y) ∂μD ρ ∂μD ρ :=
        integral_congr_ae (Eventually.of_forall fun x => (hx x).symm)
    _ = ∫ y, ∫ x, L (x - y) * (u x * w y) ∂μD ρ ∂μD ρ := hsw1
    _ = ∫ y, -∫ x, moll ε hε (x - y) * ((u x * q x) * w y) ∂μD ρ ∂μD ρ :=
        integral_congr_ae (Eventually.of_forall hy)
    _ = -∫ y, ∫ x, moll ε hε (x - y) * ((u x * q x) * w y) ∂μD ρ ∂μD ρ := integral_neg _
    _ = -∫ x, ∫ y, moll ε hε (x - y) * ((u x * q x) * w y) ∂μD ρ ∂μD ρ := by rw [hsw2]
    _ = -∫ x, (u x * q x) * (∫ y, moll ε hε (x - y) * w y ∂μD ρ) ∂μD ρ := by
        congr 1
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only
        rw [← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun y => by ring)

/-- Limit `ε → 0`: `∫ u G = -∫ u q w`. -/
theorem integral_mul_weak_eq (hq : IsBddPot q) (hu : IsWeakSol ρ q u)
    (hw : MemLp w 2 (μD ρ)) (hG : MemLp G 2 (μD ρ)) (hK : IsCompact K) (hKs : K ⊆ disc ρ)
    (hw0 : ∀ z, z ∉ K → w z = 0) (hG0 : ∀ z, z ∉ K → G z = 0)
    (hW : ∀ ψ : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ disc ρ →
      ∫ z, w z * Δ ψ z ∂μD ρ = ∫ z, G z * ψ z ∂μD ρ) :
    ∫ z, u z * G z ∂μD ρ = -∫ z, (u z * q z) * w z ∂μD ρ := by
  obtain ⟨δ, hδ, hδs⟩ := hK.exists_cthickening_subset_open Metric.isOpen_ball hKs
  set ε : ℕ → ℝ := fun n => δ / 2 * (1 / ((n : ℝ) + 1)) with hεdef
  have hε : ∀ n, 0 < ε n := fun n => by positivity
  have hlim : Tendsto ε atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (δ / 2)
    rw [mul_zero] at h
    exact h
  have hεK : ∀ n, Metric.cthickening (2 * ε n) K ⊆ disc ρ := fun n => by
    refine (Metric.cthickening_mono ?_ K).trans hδs
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have : 2 * ε n = δ * (1 / ((n : ℝ) + 1)) := by rw [hεdef]; ring
    rw [this]
    nlinarith
  obtain ⟨C₂, hC₂⟩ := hq.bdd
  have hq' : MemLp (fun x => u x * q x) 2 (μD ρ) :=
    memLp_mul_of_bound hu.1 hq.measurable.aestronglyMeasurable hC₂
  have hL := tendsto_integral_mul_mollifyD hu.1 hG hε hlim
  have hR := (tendsto_integral_mul_mollifyD hq' hw hε hlim).neg
  have hstep : ∀ n, _ = _ := fun n =>
    integral_mul_mollify_weak_eq hq hu hw hw0 hG0 hW (hε n) (hεK n)
  simp_rw [hstep] at hL
  exact tendsto_nhds_unique hL hR

/-- **Pairing with a very weak solution.** Let `q` be bounded measurable, `K ⊆ D_ρ` compact, and
`w, g ∈ L²(D_ρ)` vanish off `K` with `∫ w (Δψ + qψ) = -∫ g ψ` for every smooth `ψ` compactly
supported in `D_ρ`. Then `∫_{D_ρ} v g = 0` for every `L²` weak solution of `(Δ + q) v = 0`. -/
theorem integral_mul_eq_zero_of_veryWeak {g : ℂ → ℂ} (hq : IsBddPot q) (hu : IsWeakSol ρ q u)
    (hw : MemLp w 2 (μD ρ)) (hg : MemLp g 2 (μD ρ)) (hK : IsCompact K) (hKs : K ⊆ disc ρ)
    (hw0 : ∀ z, z ∉ K → w z = 0) (hg0 : ∀ z, z ∉ K → g z = 0)
    (hW : ∀ ψ : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ disc ρ →
      ∫ z, w z * (Δ ψ z + q z * ψ z) ∂μD ρ = -∫ z, g z * ψ z ∂μD ρ) :
    ∫ z, u z * g z ∂μD ρ = 0 := by
  obtain ⟨C₂, hC₂⟩ := hq.bdd
  have hqw : MemLp (fun z => w z * q z) 2 (μD ρ) :=
    memLp_mul_of_bound hw hq.measurable.aestronglyMeasurable hC₂
  set G : ℂ → ℂ := fun z => -g z - q z * w z with hGdef
  have hG : MemLp G 2 (μD ρ) := by
    have := hg.neg.sub hqw
    refine this.congr_norm ?_ (Eventually.of_forall fun z => ?_)
    · exact hg.aestronglyMeasurable.neg.sub (hq.measurable.aestronglyMeasurable.mul
        hw.aestronglyMeasurable)
    · simp only [hGdef, Pi.sub_apply, Pi.neg_apply, mul_comm (q z)]
  have hG0 : ∀ z, z ∉ K → G z = 0 := fun z hz => by simp [hGdef, hg0 z hz, hw0 z hz]
  have hW' : ∀ ψ : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ disc ρ →
      ∫ z, w z * Δ ψ z ∂μD ρ = ∫ z, G z * ψ z ∂μD ρ := by
    intro ψ hψ hψc hψs
    obtain ⟨Cψ, hCψ⟩ := hψ.continuous.bounded_above_of_compact_support hψc
    have hψm : AEStronglyMeasurable ψ (μD ρ) := hψ.continuous.aestronglyMeasurable
    have i1 : Integrable (fun z => w z * (Δ ψ z + q z * ψ z)) (μD ρ) := by
      obtain ⟨CΔ, hCΔ⟩ := (continuous_laplacian_of_contDiff hψ).bounded_above_of_compact_support
        (hψc.mono' ((subset_tsupport _).trans (tsupport_laplacian_subset ψ)))
      refine integrable_mul_of_bound hw ((continuous_laplacian_of_contDiff
        hψ).aestronglyMeasurable.add (hq.measurable.aestronglyMeasurable.mul hψm))
        (C := CΔ + C₂ * Cψ) fun z => ?_
      refine (norm_add_le _ _).trans (add_le_add (hCΔ z) ?_)
      rw [norm_mul]
      exact mul_le_mul (hC₂ z) (hCψ z) (norm_nonneg _) ((norm_nonneg _).trans (hC₂ z))
    have i2 : Integrable (fun z => (w z * q z) * ψ z) (μD ρ) :=
      integrable_mul_of_bound hqw hψm hCψ
    have i3 : Integrable (fun z => g z * ψ z) (μD ρ) := integrable_mul_of_bound hg hψm hCψ
    have h := hW ψ hψ hψc hψs
    calc ∫ z, w z * Δ ψ z ∂μD ρ
        = ∫ z, w z * (Δ ψ z + q z * ψ z) - (w z * q z) * ψ z ∂μD ρ :=
          integral_congr_ae (Eventually.of_forall fun z => by ring)
      _ = -∫ z, g z * ψ z ∂μD ρ - ∫ z, (w z * q z) * ψ z ∂μD ρ := by
          rw [integral_sub i1 i2, h]
      _ = ∫ z, G z * ψ z ∂μD ρ := by
          rw [← integral_neg]
          refine (integral_sub (f := fun z => -(g z * ψ z)) i3.neg i2).symm.trans ?_
          exact integral_congr_ae (Eventually.of_forall fun z => by simp only [hGdef]; ring)
  have h := integral_mul_weak_eq hq hu hw hG hK hKs hw0 hG0 hW'
  have i1 : Integrable (fun z => u z * g z) (μD ρ) := hu.1.integrable_mul hg
  have i2 : Integrable (fun z => (u z * q z) * w z) (μD ρ) :=
    (memLp_mul_of_bound hu.1 hq.measurable.aestronglyMeasurable hC₂).integrable_mul hw
  have e : ∫ z, u z * G z ∂μD ρ = -∫ z, u z * g z ∂μD ρ - ∫ z, (u z * q z) * w z ∂μD ρ := by
    rw [← integral_neg]
    refine Eq.trans ?_ (integral_sub (f := fun z => -(u z * g z)) i1.neg i2)
    exact integral_congr_ae (Eventually.of_forall fun z => by simp only [hGdef]; ring)
  rw [e] at h
  have : -∫ z, u z * g z ∂μD ρ = 0 := by linear_combination h
  exact neg_eq_zero.mp this

end Pairing

/-! ### `ℂ ≃ ℝ²` -/

section Bridge

/-- The linear isometry `ℂ ≃ ℝ²`, `x + iy ↦ (x, y)` (coordinates in the basis `(1, i)`). -/
def toR2 : ℂ ≃ₗᵢ[ℝ] R2 := Complex.orthonormalBasisOneI.repr

theorem measurePreserving_toR2 : MeasurePreserving toR2 := toR2.measurePreserving

theorem integral_comp_toR2 (f : R2 → ℂ) : ∫ z : ℂ, f (toR2 z) = ∫ x, f x :=
  measurePreserving_toR2.integral_comp toR2.toHomeomorph.measurableEmbedding f

theorem norm_toR2 (z : ℂ) : ‖toR2 z‖ = ‖z‖ := toR2.norm_map z

theorem norm_toR2_symm (x : R2) : ‖toR2.symm x‖ = ‖x‖ := toR2.symm.norm_map x

/-- **The Laplacian commutes with linear isometries:** `Δ (φ ∘ L) = (Δ φ) ∘ L`. -/
theorem laplacian_comp_linearIsometryEquiv {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (L : E ≃ₗᵢ[ℝ] F) (φ : F → ℂ) (x : E) :
    Δ (φ ∘ L) x = Δ φ (L x) := by
  set b := stdOrthonormalBasis ℝ E
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis (φ ∘ L) b,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis φ (b.map L)]
  simp only [OrthonormalBasis.map_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := L.toContinuousLinearEquiv.iteratedFDerivWithin_comp_right φ uniqueDiffOn_univ
    (mem_univ (L x)) 2
  simp only [iteratedFDerivWithin_univ, preimage_univ] at h
  have e : φ ∘ L = φ ∘ L.toContinuousLinearEquiv := rfl
  rw [e, h, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 1
  funext j
  fin_cases j <;> rfl

end Bridge

/-! ### Contrasts on `ℂ` as `L²` contrasts on `ℝ²` -/

section Contrast

variable {ρ : ℝ}

/-- The scatterer `closedBall 0 ρ ⊆ ℝ²`. -/
abbrev ballX (ρ : ℝ) : Set R2 := Metric.closedBall (0 : R2) ρ

theorem measurableSet_ballX (ρ : ℝ) : MeasurableSet (ballX ρ) := measurableSet_closedBall

theorem ballX_subset (ρ : ℝ) : ballX ρ ⊆ Metric.closedBall (0 : R2) ρ := subset_rfl

/-- A contrast `η : ℂ → ℂ` as an element of `L²(closedBall 0 ρ)` in `ℝ²` (zero if not square
integrable, which never happens for `C¹_c` contrasts). -/
@[irreducible] def contrastLp (ρ : ℝ) (η : ℂ → ℂ) : Lp ℂ 2 (volX (ballX ρ)) :=
  open Classical in if h : MemLp (η ∘ toR2.symm) 2 (volX (ballX ρ)) then h.toLp _ else 0

theorem isC1c_exists_bound {η : ℂ → ℂ} (h : IsC1c ρ η) : ∃ B, ∀ z, ‖η z‖ ≤ B :=
  h.contDiff.continuous.bounded_above_of_compact_support h.hasCompactSupport

theorem isC1c_memLp {η : ℂ → ℂ} (h : IsC1c ρ η) : MemLp (η ∘ toR2.symm) 2 (volX (ballX ρ)) := by
  have := isFiniteMeasure_volX (ballX_subset ρ)
  obtain ⟨B, hB⟩ := isC1c_exists_bound h
  exact MemLp.of_bound (h.contDiff.continuous.comp toR2.symm.continuous).aestronglyMeasurable B
    (Eventually.of_forall fun x => hB _)

theorem contrastLp_ae_eq {η : ℂ → ℂ} (h : IsC1c ρ η) :
    (contrastLp ρ η : R2 → ℂ) =ᵐ[volX (ballX ρ)] η ∘ toR2.symm := by
  rw [contrastLp]
  split_ifs with h'
  · exact MemLp.coeFn_toLp _
  · exact absurd (isC1c_memLp h) h'

theorem isC1c_eq_zero {η : ℂ → ℂ} (h : IsC1c ρ η) {z : ℂ} (hz : z ∉ disc ρ) : η z = 0 :=
  image_eq_zero_of_notMem_tsupport fun h' => hz (h.tsupport_subset h')

theorem isC1c_mono {η : ℂ → ℂ} (h : IsC1c ρ η) {ρ' : ℝ} (hρ : ρ ≤ ρ') : IsC1c ρ' η :=
  ⟨h.contDiff, h.hasCompactSupport, h.tsupport_subset.trans (Metric.ball_subset_ball hρ)⟩

theorem contrastLp_bdd {η : ℂ → ℂ} (h : IsC1c ρ η) {B : ℝ} (hB : ∀ z, ‖η z‖ ≤ B) :
    ∀ᵐ y ∂volX (ballX ρ), ‖(contrastLp ρ η : R2 → ℂ) y‖ ≤ B := by
  filter_upwards [contrastLp_ae_eq h] with y hy
  rw [hy]; exact hB _

theorem contrastLp_passive {η : ℂ → ℂ} (h : IsC1c ρ η) (hp : ∀ z, 0 ≤ (η z).im) :
    ∀ᵐ y ∂volX (ballX ρ), 0 ≤ ((contrastLp ρ η : R2 → ℂ) y).im := by
  filter_upwards [contrastLp_ae_eq h] with y hy
  rw [hy]; exact hp _

/-- On all of `ℝ²`, `1_X η_{L²} = η ∘ toR2⁻¹` a.e. (`η` vanishes off `D_ρ`). -/
theorem indicator_contrastLp_ae_eq {η : ℂ → ℂ} (h : IsC1c ρ η) :
    (ballX ρ).indicator (contrastLp ρ η : R2 → ℂ) =ᵐ[volume] η ∘ toR2.symm := by
  filter_upwards [(ae_restrict_iff' (measurableSet_ballX ρ)).1 (contrastLp_ae_eq h)] with x hx
  by_cases hxX : x ∈ ballX ρ
  · rw [Set.indicator_of_mem hxX, hx hxX]
  · rw [Set.indicator_of_notMem hxX, Function.comp_apply, isC1c_eq_zero h]
    intro hd
    apply hxX
    have : ‖toR2.symm x‖ < ρ := by simpa using hd
    rw [norm_toR2_symm] at this
    simpa using this.le

end Contrast

/-! ### Dual Runge on `ℂ`: from plane-wave total fields to all weak solutions -/

section Transfer

variable {k ρ : ℝ} (hk : 0 < k)

/-- Integrals of functions vanishing off `D_ρ` over `ℂ` and over `D_ρ` agree. -/
theorem integral_μD_eq_integral {f : ℂ → ℂ} (hf : ∀ z, z ∉ disc ρ → f z = 0) :
    ∫ z, f z ∂μD ρ = ∫ z, f z :=
  setIntegral_eq_integral_of_forall_compl_eq_zero hf

include hk in
/-- **Dual Runge density, `ℂ` form.** Let `η ∈ C¹_c(D_ρ)` with `1 - V_k η` invertible on
`L²(closedBall 0 ρ)`. If `g ∈ L²(closedBall 0 ρ)` is orthogonal to every plane-wave total field,
then `∫_X g v = 0` for every `L²` distributional solution `v` of `(Δ + k²(1 + η)) v = 0` on the
larger disc `D_{ρ+1}` (read in `ℝ²` through `toR2`). -/
theorem integral_mul_weakSol_eq_zero (hρ : 0 < ρ) {η : ℂ → ℂ} (hη : IsC1c ρ η)
    (hU : IsUnit (1 - lsOp2D hk (measurableSet_ballX ρ) (ballX_subset ρ) (contrastLp ρ η)))
    (g : Lp ℂ 2 (volX (ballX ρ)))
    (horth : ∀ d : R2, ‖d‖ = 1 → ∫ x in ballX ρ, g x * totalField2D hk (measurableSet_ballX ρ)
      (ballX_subset ρ) (contrastLp ρ η) (incidentPlaneWave2D (ballX_subset ρ) k d) x = 0)
    {v : ℂ → ℂ} (hv : IsWeakSol (ρ + 1) (helmholtzPot k η) v) :
    ∫ x in ballX ρ, g x * v (toR2.symm x) = 0 := by
  obtain ⟨B, hB⟩ := isC1c_exists_bound hη
  obtain ⟨w, hw2, hw0, hweak⟩ := dualRunge2D hk (measurableSet_ballX ρ) (ballX_subset ρ) hρ.le (contrastLp_bdd hη hB)
    hU g horth
  set K : Set ℂ := Metric.closedBall 0 ρ
  have hK : IsCompact K := isCompact_closedBall 0 ρ
  have hKs : K ⊆ disc (ρ + 1) := Metric.closedBall_subset_ball (by linarith)
  set gR : R2 → ℂ := (ballX ρ).indicator (g : R2 → ℂ)
  have hgR : MemLp gR 2 := (memLp_indicator_iff_restrict (measurableSet_ballX ρ).nullMeasurableSet).2 (Lp.memLp g)
  have hnotK : ∀ z, z ∉ K → toR2 z ∉ ballX ρ := fun z hz hzX => hz (by
    rw [ballX, Metric.mem_closedBall, dist_zero_right, norm_toR2] at hzX
    rwa [Metric.mem_closedBall, dist_zero_right])
  have hwC0 : ∀ z, z ∉ K → (w ∘ toR2) z = 0 := fun z hz => by
    refine hw0 _ ?_
    rw [norm_toR2]
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hz
    exact hz
  have hgC0 : ∀ z, z ∉ K → (gR ∘ toR2) z = 0 := fun z hz => by
    simp [gR, Set.indicator_of_notMem (hnotK z hz)]
  have hwC : MemLp (w ∘ toR2) 2 (μD (ρ + 1)) :=
    (hw2.comp_measurePreserving measurePreserving_toR2).restrict _
  have hgC : MemLp (gR ∘ toR2) 2 (μD (ρ + 1)) :=
    (hgR.comp_measurePreserving measurePreserving_toR2).restrict _
  have hηae : (fun z => (ballX ρ).indicator (contrastLp ρ η : R2 → ℂ) (toR2 z)) =ᵐ[volume] η := by
    have h := measurePreserving_toR2.quasiMeasurePreserving.ae_eq_comp
      (indicator_contrastLp_ae_eq hη)
    filter_upwards [h] with z hz
    simpa using hz
  have hW : ∀ ψ : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ disc (ρ + 1) →
      ∫ z, (w ∘ toR2) z * (Δ ψ z + helmholtzPot k η z * ψ z) ∂μD (ρ + 1) =
        -∫ z, (gR ∘ toR2) z * ψ z ∂μD (ρ + 1) := by
    intro ψ hψ hψc _
    set φ : R2 → ℂ := ψ ∘ toR2.symm
    have hφ : ContDiff ℝ (⊤ : ℕ∞) φ := hψ.comp toR2.symm.contDiff
    have hφc : HasCompactSupport φ := hψc.comp_homeomorph toR2.symm.toHomeomorph
    have h := hweak φ hφ hφc
    have hΔ : ∀ z, Δ φ (toR2 z) = Δ ψ z := fun z => by
      rw [laplacian_comp_linearIsometryEquiv toR2.symm ψ (toR2 z)]
      simp
    have hφz : ∀ z, φ (toR2 z) = ψ z := fun z => by simp [φ]
    rw [← integral_comp_toR2] at h
    rw [integral_μD_eq_integral fun z hz => by
          rw [hwC0 z fun h => hz (hKs h), zero_mul],
      integral_μD_eq_integral fun z hz => by
          rw [hgC0 z fun h => hz (hKs h), zero_mul]]
    have hR : ∫ x in ballX ρ, g x * φ x = ∫ z, (gR ∘ toR2) z * ψ z := by
      rw [← integral_indicator (measurableSet_ballX ρ), ← integral_comp_toR2]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      by_cases hz : toR2 z ∈ ballX ρ
      · simp [gR, Set.indicator_of_mem hz, hφz]
      · simp [gR, Set.indicator_of_notMem hz]
    rw [hR] at h
    rw [← h]
    refine integral_congr_ae ?_
    filter_upwards [hηae] with z hz
    simp only [Function.comp_apply, hΔ, hφz, hz, helmholtzPot]
  have h0 := integral_mul_eq_zero_of_veryWeak (isBddPot_helmholtzPot hη) hv hwC hgC hK hKs
    hwC0 hgC0 hW
  rw [integral_μD_eq_integral fun z hz => by
      rw [hgC0 z fun h => hz (hKs h), mul_zero]] at h0
  rw [← h0, ← integral_indicator (measurableSet_ballX ρ), ← integral_comp_toR2]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  by_cases hz : toR2 z ∈ ballX ρ
  · simp [gR, Set.indicator_of_mem hz, mul_comm]
  · simp [gR, Set.indicator_of_notMem hz]

end Transfer

end MathlibExt.Analysis.Scattering.PlaneWaveFarFieldUniqueness2D
