/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.DisjointUnknownLayerLogStability3D

/-! # D1 kill test: crossing a patch of the unit SPHERE (port of #1255's `crossing` from a box face). -/
set_option autoImplicit false
@[expose] public noncomputable section
namespace MathlibExt.Analysis.Scattering.DisjointPatchSphereCrossing3D
open MathlibExt.Analysis.Scattering.DisjointUnknownLayerLogStability3D

open MeasureTheory Set Metric Filter
open scoped Topology ContDiff RealInnerProductSpace
open _root_.InnerProductSpace Laplacian
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.NonVacuousPartialDataCalderon3D
open MathlibExt.Analysis.Scattering.PartialDataSingleFaceShellDtN3D
open MathlibExt.Analysis.Scattering.PartialDataSingleFaceStability3D
open MathlibExt.Analysis.Scattering.PartialDataSingleFaceToInterior3D
open MathlibExt.Analysis.Scattering.PartialDataSingleFaceLossAssembly3D
open MathlibExt.Analysis.Scattering.PartialDataSingleFaceFrontStart3D
open MathlibExt.Analysis.Scattering.SlabFaceAssembly3D
open MathlibExt.Analysis.Scattering.PartialDataSingleFaceWeylBall3D hiding contDiff_one_of_top
open MathlibExt.Analysis.Scattering.PartialDataSingleFaceLoss3D
open MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D
open MathlibExt.Analysis.Scattering.CalderonLiouvilleEIT
open MathlibExt.Analysis.Scattering.SlabFacePairing3D
open MathlibExt.Analysis.Scattering.SineSeriesHarmonicSlab3D
open MathlibExt.Analysis.Scattering.TinyDisjointPatchLogStability3D
open MathlibExt.Analysis.Scattering.AnyFaceTinyPatchLogStability3D
open MathlibExt.Analysis.Scattering.SupNormTinyPatchLogStability3D
open MathlibExt.Analysis.PDE.WeylLemmaBall
open MathlibExt.Analysis.Scattering.UnknownLayerTinyPatchLogStability3D
open MathlibExt.Analysis.Scattering.RoughCalderonUnrestricted3D hiding b3

/-! ## Small functionals are Laplacians of small functions -/


/-- The unit ball as a restricted measure. -/
abbrev μS : Measure R3 := volume.restrict (ball (0 : R3) 1)

/-- **Crossing a patch of the unit sphere.** `v ∈ L²(B)` with weak gradient `G` has zero trace on
`∂B ∩ B(p, s)` (`|p| = 1`), and its flux through that patch is small. Then `v` is small in a ball
inside `B`: extended by zero, `v` is harmonic plus an `η`-error in `B(p, s)`, and it vanishes
outside `B`, so the three-ball chain carries smallness from `(1+t)p` to `(1-t)p`. -/
theorem crossing_sphere {v : R3 → ℝ} {G : Fin 3 → R3 → ℝ} (hv2 : MemLp v 2 μS)
    (hG2 : ∀ j, MemLp (G j) 2 μS) {p : R3} (hp : ‖p‖ = 1) {s : ℝ} (hs : 0 < s)
    (hzt : ∀ φ : R3 → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ ball p s → ∀ j : Fin 3,
      ∫ x, (v x * gradVec φ x j + G j x * φ x) ∂μS = 0)
    {η V : ℝ} (hη : 0 ≤ η)
    (hD : ∀ φ : R3 → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ ball p s →
      |∫ x, ∑ j : Fin 3, G j x * gradVec φ x j ∂μS| ≤ η * Real.sqrt (∫ x, Δ φ x ^ 2))
    (hV : ∫ x, v x ^ 2 ∂μS ≤ V) {t ρ : ℝ} {N : ℕ} (hρ : 0 < ρ) (hρt : ρ < t)
    (hts : t + 4 * ρ ≤ s / 2) (hN : 2 * t ≤ N * ρ) (hN0 : 0 < N) :
    ∫ x in closedBall ((1 - t) • p) ρ, (ball (0 : R3) 1).indicator v x ^ 2 ≤
      2 * ((2 * η ^ 2) ^ (chainExponent ^ N) * (2 * V + 2 * η ^ 2) ^ (1 - chainExponent ^ N)) +
        2 * η ^ 2 := by
  have ht : 0 < t := hρ.trans hρt
  have hBm : MeasurableSet (ball (0 : R3) 1) := measurableSet_ball
  set w : R3 → ℝ := (ball (0 : R3) 1).indicator v with hw
  have hwL : MemLp w 2 volume := (memLp_indicator_iff_restrict hBm.nullMeasurableSet).2 hv2
  have hwV : ∫ x, w x ^ 2 ≤ V := by
    refine le_trans (le_of_eq ?_) hV
    rw [← integral_indicator hBm]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ ball (0 : R3) 1 <;> simp [hw, hx]
  have hwI : ∀ f : R3 → ℝ, ∫ x, w x * f x = ∫ x, v x * f x ∂μS := fun f => by
    rw [← integral_indicator hBm]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ ball (0 : R3) 1 <;> simp [hw, hx]
  have hΔL : ∀ {φ : R3 → ℝ}, ContDiff ℝ ∞ φ → tsupport φ ⊆ ball p s → MemLp (Δ φ) 2 volume :=
    fun hφ hs' => (continuous_laplacian hφ).memLp_of_hasCompactSupport
      (HasCompactSupport.intro (hasCompactSupport_of_ball hs')
        fun x hx => laplacian_eq_zero_of_notMem hx)
  have hii : ∀ {f φ : R3 → ℝ}, MemLp f 2 volume → ContDiff ℝ ∞ φ → tsupport φ ⊆ ball p s →
      Integrable fun x => f x * Δ φ x := fun hf hφ hs' => hf.integrable_mul (hΔL hφ hs')
  -- zero trace: `∫ w Δφ = -∫_B Σ Gⱼ ∂ⱼφ`
  have hflux : ∀ φ : R3 → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ ball p s →
      ∫ x, w x * Δ φ x = -∫ x, ∑ j : Fin 3, G j x * gradVec φ x j ∂μS := by
    intro φ hφ hs'
    have hc := hasCompactSupport_of_ball hs'
    have hcd := gradVec_contDiff hφ
    have hg1 : ∀ i : Fin 3, HasCompactSupport fun x => gradVec φ x i :=
      fun i => hasCompactSupport_fderiv_apply' hc _
    have hg2 : ∀ i : Fin 3, HasCompactSupport fun x => gradVec (fun z => gradVec φ z i) x i :=
      fun i => hasCompactSupport_fderiv_apply' (hg1 i) _
    have hsi : ∀ i : Fin 3, tsupport (fun x => gradVec φ x i) ⊆ ball p s := fun i =>
      ((closure_mono fun x hx => Function.mem_support.mpr fun h0 =>
        (Function.mem_support.mp hx) (by simp [gradVec, h0])).trans
        (tsupport_fderiv_subset ℝ)).trans hs'
    have hi1 : ∀ i : Fin 3, Integrable (fun x => G i x * gradVec φ x i) μS := fun i =>
      (hG2 i).integrable_mul (((hcd i).continuous.memLp_of_hasCompactSupport (p := 2) (hg1 i)).restrict (ball (0 : R3) 1))
    have hi2 : ∀ i : Fin 3, Integrable
        (fun x => v x * gradVec (fun z => gradVec φ z i) x i) μS := fun i =>
      hv2.integrable_mul (((gradVec_contDiff (hcd i) i).continuous.memLp_of_hasCompactSupport (p := 2)
        (hg2 i)).restrict (ball (0 : R3) 1))
    rw [hwI]
    have e2 : ∫ x, v x * Δ φ x ∂μS =
        ∫ x, ∑ i : Fin 3, v x * gradVec (fun z => gradVec φ z i) x i ∂μS :=
      integral_congr_ae (ae_of_all _ fun x => by
        simp only [laplacian_eq_sum_grad hφ, Finset.mul_sum])
    rw [e2, integral_finsetSum _ fun i _ => hi2 i, integral_finsetSum _ fun i _ => hi1 i,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := hzt _ (hcd i) (hsi i) i
    rw [integral_add (hi2 i) (hi1 i)] at h
    linarith
  -- the source of the flux functional
  obtain ⟨z, hz, hzη, hzD⟩ := exists_source (c := p) (r := s) hη (fun φ => -∫ x, w x * Δ φ x)
    (fun φ ψ hφ h1 hψ h2 => by
      have e : ∫ x, w x * Δ (φ + ψ) x = ∫ x, (w x * Δ φ x + w x * Δ ψ x) :=
        integral_congr_ae (ae_of_all _ fun x => by
          change w x * Δ (φ + ψ) x = _
          rw [(contDiff_two_of_top hφ).contDiffAt.laplacian_add
            (contDiff_two_of_top hψ).contDiffAt, mul_add])
      rw [e, integral_add (hii hwL hφ h1) (hii hwL hψ h2)]
      ring)
    (fun a φ hφ h1 => by
      have e : ∫ x, w x * Δ (a • φ) x = ∫ x, a * (w x * Δ φ x) :=
        integral_congr_ae (ae_of_all _ fun x => by
          change w x * Δ (a • φ) x = _
          rw [laplacian_smul a (contDiff_two_of_top hφ).contDiffAt, smul_eq_mul]; ring)
      rw [e, integral_const_mul]; ring)
    (fun φ hφ h1 => by
      have := hD φ hφ h1
      rwa [hflux φ hφ h1, neg_neg])
  -- the harmonic representative of `w + z`
  have huL : MemLp (fun x => w x + z x) 2 volume := hwL.add hz
  obtain ⟨U, hU, hUh, hUe⟩ := exists_smooth_harmonic_rep_ball_of_weak (u := fun x => w x + z x)
    hs (huL.locallyIntegrable one_le_two |>.integrableOn_isCompact
      (isCompact_closedBall p s) |>.mono_set ball_subset_closedBall) fun φ hφ h1 => by
      have e : ∫ x in ball p s, (w x + z x) * Δ φ x = ∫ x, (w x + z x) * Δ φ x :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
          rw [laplacian_eq_zero_of_notMem fun h => hx (h1 h), mul_zero]
      have h2 := hzD φ hφ h1
      rw [e]
      simp only [add_mul]
      rw [integral_add (hii hwL hφ h1) (hii hz hφ h1), h2]
      ring
  have hUw : ∀ᵐ x ∂(volume : Measure R3), x ∈ ball p (s / 2) → U x = w x + z x :=
    (ae_restrict_iff' measurableSet_ball).1 hUe
  have hw2 : Integrable fun x => w x ^ 2 := integrable_sq_of_memLp hwL
  have hz2 : Integrable fun x => z x ^ 2 := integrable_sq_of_memLp hz
  have hU2 : ∀ {A : Set R3}, MeasurableSet A → A ⊆ ball p (s / 2) →
      ∫ x in A, U x ^ 2 ≤ 2 * (∫ x in A, w x ^ 2) + 2 * η ^ 2 := by
    intro A hA hsub
    have h1 : ∫ x in A, U x ^ 2 ≤ ∫ x in A, (2 * w x ^ 2 + 2 * z x ^ 2) := by
      have e : ∫ x in A, U x ^ 2 = ∫ x in A, (w x + z x) ^ 2 := by
        refine setIntegral_congr_ae hA ?_
        filter_upwards [hUw] with x hx hxA
        rw [hx (hsub hxA)]
      rw [e]
      exact integral_mono (integrable_sq_of_memLp huL).integrableOn
        ((hw2.const_mul 2).add (hz2.const_mul 2)).integrableOn
        fun x => by change (w x + z x) ^ 2 ≤ _; nlinarith [sq_nonneg (w x - z x)]
    rw [integral_add (hw2.const_mul 2).integrableOn (hz2.const_mul 2).integrableOn,
      integral_const_mul, integral_const_mul] at h1
    have h2 : ∫ x in A, z x ^ 2 ≤ η ^ 2 :=
      (setIntegral_le_integral hz2 (ae_of_all _ fun x => sq_nonneg _)).trans hzη
    linarith
  -- geometry: the segment from `(1+t)p` to `(1-t)p` stays within `t` of `p`
  have hseg : ∀ x ∈ segment ℝ ((1 + t) • p) ((1 - t) • p), dist x p ≤ t := by
    have hc : Convex ℝ (closedBall p t) := convex_closedBall _ _
    have h1 : (1 + t) • p ∈ closedBall p t := by
      rw [mem_closedBall, dist_eq_norm, show (1 + t) • p - p = t • p by module, norm_smul,
        Real.norm_eq_abs, abs_of_pos ht, hp, mul_one]
    have h2 : (1 - t) • p ∈ closedBall p t := by
      rw [mem_closedBall, dist_eq_norm, show (1 - t) • p - p = (-t) • p by module, norm_smul,
        Real.norm_eq_abs, abs_neg, abs_of_pos ht, hp, mul_one]
    exact fun x hx => hc.segment_subset h1 h2 hx
  have hball : ∀ x ∈ segment ℝ ((1 + t) • p) ((1 - t) • p),
      ball x (4 * ρ) ⊆ ball p (s / 2) := fun x hx =>
    ball_subset_ball' (by linarith [hseg x hx])
  have hcball : ∀ x ∈ segment ℝ ((1 + t) • p) ((1 - t) • p), ∀ r < 4 * ρ,
      closedBall x r ⊆ ball p (s / 2) := fun x hx r hr =>
    (closedBall_subset_ball hr).trans (hball x hx)
  -- outside the unit ball `w = 0`
  have hout : ∫ x in closedBall ((1 + t) • p) ρ, w x ^ 2 = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
    have hxB : x ∉ ball (0 : R3) 1 := fun hxB => by
      rw [mem_ball, dist_zero_right] at hxB
      rw [mem_closedBall, dist_eq_norm] at hx
      have h1 : ‖(1 + t) • p‖ = 1 + t := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), hp, mul_one]
      have h2 := norm_sub_norm_le ((1 + t) • p) x
      rw [norm_sub_rev] at h2
      linarith
    simp [hw, hxB]
  have hx0 := left_mem_segment ℝ ((1 + t) • p) ((1 - t) • p)
  have hx1 := right_mem_segment ℝ ((1 + t) • p) ((1 - t) • p)
  have hV0 : 0 ≤ V := (integral_nonneg fun x => sq_nonneg _).trans hwV
  have hch := segment_chain (w := U) (F := segment ℝ ((1 + t) • p) ((1 - t) • p)) hN0 hρ
    (M := 2 * V + 2 * η ^ 2) (δ := 2 * η ^ 2) (by positivity) (by positivity)
    (fun x hx => ⟨U, hU, fun y hy => hUh y (hball x hx hy), ae_of_all _ fun _ => rfl⟩)
    (fun x hx => (hU2 measurableSet_closedBall (hcball x hx _ (by linarith))).trans (by
      have := (setIntegral_le_integral (s := closedBall x (3 * ρ)) hw2
        (ae_of_all _ fun x => sq_nonneg _)).trans hwV
      linarith)) subset_rfl (by
      rw [show (1 - t) • p - (1 + t) • p = (-(2 * t)) • p by module, norm_smul,
        Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity), hp, mul_one]
      linarith)
    ((hU2 measurableSet_closedBall (hcball _ hx0 _ (by linarith))).trans (by rw [hout]; simp))
  -- back to `w = U - z`
  have hback : ∫ x in closedBall ((1 - t) • p) ρ, w x ^ 2 ≤
      ∫ x in closedBall ((1 - t) • p) ρ, (2 * U x ^ 2 + 2 * z x ^ 2) := by
    refine setIntegral_mono_on_ae hw2.integrableOn
      (((integrableOn_sq_closedBall hU.continuous _ _).const_mul 2).add
        (hz2.const_mul 2).integrableOn) measurableSet_closedBall ?_
    filter_upwards [hUw] with x hx hxA
    have := hx (hcball _ hx1 ρ (by linarith) hxA)
    have e : w x = U x - z x := by linarith
    change w x ^ 2 ≤ 2 * U x ^ 2 + 2 * z x ^ 2
    rw [e]; nlinarith [sq_nonneg (U x + z x)]
  rw [integral_add ((integrableOn_sq_closedBall hU.continuous _ _).const_mul 2)
    (hz2.const_mul 2).integrableOn, integral_const_mul, integral_const_mul] at hback
  have h2 : ∫ x in closedBall ((1 - t) • p) ρ, z x ^ 2 ≤ η ^ 2 :=
    (setIntegral_le_integral hz2 (ae_of_all _ fun x => sq_nonneg _)).trans hzη
  linarith

#print axioms crossing_sphere

end MathlibExt.Analysis.Scattering.DisjointPatchSphereCrossing3D
