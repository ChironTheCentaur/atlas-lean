/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.WarpedCube3D

/-!
# Pulling a metric back by a diffeomorphism of the cube (BR2-global example, rung d)

For a smooth metric `g` (cometric `G`) and a smooth map `F : ℝ³ → ℝ³` with `DF(x)` invertible
everywhere, the pull-back `ĝ = F^*g`, `ĝ(x) = DF(x)ᵀ g(F x) DF(x)` (`pbMetric`), is again a smooth
metric, with cometric `Ĝ = ĝ⁻¹` (`pbCometric`, through `Ring.inverse`).

Standard Riemannian geometry, written for the non-vacuity example of
`BoundaryRigidityGlobal3D.exists_isometry_of_riemDist_eq`.
-/

set_option autoImplicit false

@[expose] public section

open Set Filter Topology Metric Function
open scoped RealInnerProductSpace

namespace MathlibExt.Analysis.Scattering.PullbackCube3D

open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
  MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
  MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
  MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
  MathlibExt.Analysis.Scattering.BoundaryRigidity3D
  MathlibExt.Analysis.Scattering.BncDistanceTransport3D

noncomputable section

local notation "E3" => Ed 3

/-! ## The adjoint as a continuous linear map -/

/-- `A ↦ Aᵀ` as a continuous `ℝ`-linear map. -/
def adjL : (E3 →L[ℝ] E3) →L[ℝ] (E3 →L[ℝ] E3) :=
  { toFun := fun A => ContinuousLinearMap.adjoint A
    map_add' := fun A B => by simp
    map_smul' := fun c A => by simp
    cont := ContinuousLinearMap.adjoint.continuous }

lemma adjL_apply (A : E3 →L[ℝ] E3) : adjL A = ContinuousLinearMap.adjoint A := rfl

/-! ## The pull-back metric -/

/-- `ĝ(x) = DF(x)ᵀ g(F x) DF(x)`. -/
def pbMetric (g : E3 → E3 →L[ℝ] E3) (F : E3 → E3) (x : E3) : E3 →L[ℝ] E3 :=
  (adjL (fderiv ℝ F x)).comp ((g (F x)).comp (fderiv ℝ F x))

lemma inner_pbMetric (g : E3 → E3 →L[ℝ] E3) (F : E3 → E3) (x u v : E3) :
    ⟪pbMetric g F x u, v⟫ = ⟪g (F x) (fderiv ℝ F x u), fderiv ℝ F x v⟫ := by
  simp [pbMetric, adjL_apply, ContinuousLinearMap.adjoint_inner_left]

variable {g : E3 → E3 →L[ℝ] E3} (hg : IsCometric g) {F : E3 → E3} (hF : ContDiff ℝ (⊤ : ℕ∞) F)
  (hDF : ∀ x, Injective (fderiv ℝ F x))

include hg hF hDF in
lemma isCometric_pbMetric : IsCometric (pbMetric g F) where
  smooth := by
    have hD : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ F) := hF.fderiv_right (by simp)
    exact (adjL.contDiff.comp hD).clm_comp ((hg.smooth.comp hF).clm_comp hD)
  symm x u w := by
    rw [inner_pbMetric, real_inner_comm (pbMetric g F x w) u, inner_pbMetric, hg.symm,
      real_inner_comm]
  pos x u hu := by
    rw [real_inner_comm, inner_pbMetric, real_inner_comm]
    exact hg.pos _ _ fun h => hu (hDF x (by rw [h, map_zero]))

/-! ## The inverse field -/

/-- The pointwise inverse `x ↦ m(x)⁻¹` of an operator field. -/
def invField (m : E3 → E3 →L[ℝ] E3) (x : E3) : E3 →L[ℝ] E3 := Ring.inverse (m x)

variable {m : E3 → E3 →L[ℝ] E3} (hm : IsCometric m)

include hm in
lemma isUnit_of_isCometric (x : E3) : IsUnit (m x) := by
  refine ⟨⟨cometricEquiv hm x, (cometricEquiv hm x).symm, ?_, ?_⟩, ?_⟩
  · ext u; simp
  · ext u; simp
  · simp [coe_cometricEquiv]

include hm in
lemma comp_invField (x : E3) : (m x).comp (invField m x) = ContinuousLinearMap.id ℝ E3 := by
  rw [invField]; exact Ring.mul_inverse_cancel _ (isUnit_of_isCometric hm x)

include hm in
lemma invField_comp (x : E3) : (invField m x).comp (m x) = ContinuousLinearMap.id ℝ E3 := by
  rw [invField]; exact Ring.inverse_mul_cancel _ (isUnit_of_isCometric hm x)

set_option synthInstance.maxHeartbeats 400000 in
-- `HasSummableGeomSeries (E3 →L[ℝ] E3)` needs more than the default instance budget here.
include hm in
lemma isCometric_invField : IsCometric (invField m) where
  smooth := by
    rw [contDiff_iff_contDiffAt]; intro x
    obtain ⟨u, hu⟩ := isUnit_of_isCometric hm x
    have h := contDiffAt_ringInverse ℝ (n := (⊤ : ℕ∞)) u
    rw [hu] at h
    exact h.comp x hm.smooth.contDiffAt
  symm x u w := by
    have h1 : ∀ v, m x (invField m x v) = v := fun v => by
      rw [← ContinuousLinearMap.comp_apply, comp_invField hm]; rfl
    calc ⟪invField m x u, w⟫ = ⟪invField m x u, m x (invField m x w)⟫ := by rw [h1]
      _ = ⟪m x (invField m x u), invField m x w⟫ := (hm.symm _ _ _).symm
      _ = ⟪u, invField m x w⟫ := by rw [h1]
  pos x u hu := by
    have h1 : ∀ v, m x (invField m x v) = v := fun v => by
      rw [← ContinuousLinearMap.comp_apply, comp_invField hm]; rfl
    have hne : invField m x u ≠ 0 := fun h => hu (by rw [← h1 u, h, map_zero])
    have := hm.pos x _ hne
    rw [h1, real_inner_comm] at this
    exact this

/-! ## A smooth bijection with invertible derivative has a smooth inverse -/

/-- An injective endomorphism of `ℝ³` as a continuous linear equivalence. -/
def equivOfInj (A : E3 →L[ℝ] E3) (hA : Injective A) : E3 ≃L[ℝ] E3 :=
  (LinearEquiv.ofBijective (A : E3 →ₗ[ℝ] E3)
    ⟨hA, LinearMap.injective_iff_surjective.1 hA⟩).toContinuousLinearEquiv

lemma coe_equivOfInj (A : E3 →L[ℝ] E3) (hA : Injective A) :
    (equivOfInj A hA : E3 →L[ℝ] E3) = A := by ext x; rfl

include hF hDF in
/-- **Smooth inverse.** If `F` is smooth with injective derivative everywhere and `Fi` is a
two-sided inverse, then `Fi` is smooth. -/
lemma contDiff_inverse {Fi : E3 → E3} (hFFi : ∀ y, F (Fi y) = y) (hFiF : ∀ x, Fi (F x) = x) :
    ContDiff ℝ (⊤ : ℕ∞) Fi := by
  rw [contDiff_iff_contDiffAt]; intro y
  set x := Fi y
  have hfa : ContDiffAt ℝ (⊤ : ℕ∞) F x := hF.contDiffAt
  have hf' : HasFDerivAt F ((equivOfInj _ (hDF x) : E3 ≃L[ℝ] E3) : E3 →L[ℝ] E3) x := by
    rw [coe_equivOfInj]; exact (hF.differentiable (by simp) x).hasFDerivAt
  have hloc := hfa.to_localInverse hf' (by simp)
  have hs := hfa.hasStrictFDerivAt hf' (by simp)
  have hev : Fi =ᶠ[𝓝 (F x)] hfa.localInverse hf' (by simp) := by
    filter_upwards [hs.eventually_right_inverse] with z hz
    change Fi z = hs.localInverse F _ x z
    conv_lhs => rw [← hz]
    exact hFiF _
  rw [show y = F x from (hFFi y).symm]
  exact hloc.congr_of_eventuallyEq hev

/-! ## Boundary distances of the pull-back -/

include hg hF in
/-- **The pull-back has the same boundary distances** when `F` maps the closed cube onto itself,
fixes its boundary and has a `C¹` left inverse. -/
theorem riemDist_pbMetric_eq {L : ℝ} {Fi : E3 → E3} (hFi : ContDiff ℝ 1 Fi)
    (hFiF : ∀ x, Fi (F x) = x) (hQ : F '' closure (openCube 3 L) = closure (openCube 3 L))
    (hbd : ∀ z ∈ frontier (openCube 3 L), F z = z) :
    ∀ p ∈ frontier (openCube 3 L), ∀ p' ∈ frontier (openCube 3 L),
      riemDist (closure (openCube 3 L)) (clmMetric (pbMetric g F)) p p' =
        riemDist (closure (openCube 3 L)) (clmMetric g) p p' := by
  intro p hp p' hp'
  have hcg : Continuous (clmMetric g) := continuous_clmMetric hg.smooth.continuous
  rw [riemDist_congr (B := pullbackMetric F (clmMetric g)) (fun x _ u => by
      rw [quadF_clmMetric, quadF_pullback_clmMetric, inner_pbMetric]),
    riemDist_pullback_image hcg (hF.of_le (by simp)) hFi.contDiffOn (subset_univ _)
      (fun x _ => hFiF x) (frontier_subset_closure hp) (frontier_subset_closure hp'),
    hQ, hbd p hp, hbd p' hp']

end

end MathlibExt.Analysis.Scattering.PullbackCube3D
