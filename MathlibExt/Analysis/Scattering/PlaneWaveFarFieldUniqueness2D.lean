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

end MathlibExt.Analysis.Scattering.PlaneWaveFarFieldUniqueness2D
