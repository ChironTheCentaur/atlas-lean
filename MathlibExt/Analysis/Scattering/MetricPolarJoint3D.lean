/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.MetricFirstVariationBall3D

/-!
# The polar radius is jointly smooth in base point and target (BR-STAB-3D, S3a-2, part 1)

For a metric `g = G⁻¹` simple on an open `U`, the polar radius `r_p(y) = d_g(p, y)`
(`metricPolarCalib`) is `C¹` in `y` for fixed `p` (`metricPolarCalib_hasFDeriv`). For the
quantitative lens step of boundary-rigidity stability we need a second-order bound for
`y ↦ d_{g₀}(p, y)` that is uniform in the base point `p`; by compactness this follows once
`(p, y) ↦ r_p(y)` is jointly `Cⁿ` on `{p ∈ U, y ∈ U \ {p}}`.

* `contDiffAt_metricExpJ`: `(p, ξ) ↦ exp_p(ξ)` is jointly `Cⁿ` off `ξ = 0`.
* `isOpen_metricPolarDomainJ`: the joint punctured domain `{(p, ξ) | p ∈ U, ξ ∈ D_p}` is open.
* `contDiffAt_metricPolarCalib_joint`: the inverse function theorem for `(p, ξ) ↦ (p, exp_p ξ)`
  (its derivative is block triangular with the onto `D exp_p(ξ)` on the diagonal) gives that
  `(p, y) ↦ r_p(y)` is `Cⁿ` near every `(p, exp_p ξ)`, `ξ ∈ D_p`.
* `contDiffOn_metricPolarCalib_joint`: hence `Cⁿ` on `{(p, y) | p ∈ U, y ∈ U, y ≠ p}`.

No novelty is claimed (inverse function theorem with parameters).
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D

open Real Metric Set Filter _root_.Topology Function
open scoped RealInnerProductSpace NNReal
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D

variable {d : ℕ}

section Joint

variable {G : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G) {R : ℝ} (hR : 0 < R)

/-- The joint polar exponential `(p, ξ) ↦ exp_p(ξ)`. -/
def metricExpJ (z : Ed d × Ed d) : Ed d := metricExp hG hR z.1 z.2

include hG in
lemma contDiff_inner_cometric_joint :
    ContDiff ℝ (⊤ : ℕ∞) (fun z : Ed d × Ed d => ⟪z.2, G z.1 z.2⟫) :=
  contDiff_snd.inner ℝ ((hG.smooth.comp contDiff_fst).clm_apply contDiff_snd)

include hG in
lemma contDiffAt_metricNorm_joint {z : Ed d × Ed d} (hz : z.2 ≠ 0) (n : ℕ) :
    ContDiffAt ℝ n (fun z : Ed d × Ed d => metricNorm G z.1 z.2) z :=
  ((contDiff_inner_cometric_joint hG).contDiffAt.of_le (by exact_mod_cast le_top)).sqrt
    (hG.pos z.1 z.2 hz).ne'

include hG in
lemma contDiffAt_metricDir_joint {z : Ed d × Ed d} (hz : z.2 ≠ 0) (n : ℕ) :
    ContDiffAt ℝ n (fun z : Ed d × Ed d => metricDir G z.1 z.2) z :=
  ((contDiffAt_metricNorm_joint hG hz n).inv (metricNorm_pos hG hz).ne').smul contDiffAt_snd

/-- `(p, ξ) ↦ exp_p(ξ)` is jointly `Cⁿ` away from `ξ = 0`. -/
lemma contDiffAt_metricExpJ {z : Ed d × Ed d} (hz : z.2 ≠ 0) (n : ℕ) :
    ContDiffAt ℝ n (metricExpJ hG hR) z := by
  have hin : ContDiffAt ℝ n
      (fun z : Ed d × Ed d => ((z.1, metricDir G z.1 z.2), metricNorm G z.1 z.2)) z :=
    (contDiffAt_fst.prodMk (contDiffAt_metricDir_joint hG hz n)).prodMk
      (contDiffAt_metricNorm_joint hG hz n)
  exact (contDiff_metricFlow_fst hG hR n).contDiffAt.comp z hin

/-- The joint punctured domain is open. -/
lemma isOpen_metricPolarDomainJ {U : Set (Ed d)} (hUo : IsOpen U) :
    IsOpen {z : Ed d × Ed d | z.1 ∈ U ∧ z.2 ∈ metricPolarDomain hG hR z.1 U} := by
  set X := {z : Ed d × Ed d // z.2 ≠ 0}
  set F : X × ℝ → Ed d := fun w =>
    (metricFlow hG hR (w.2 * metricNorm G w.1.1.1 w.1.1.2)
      (w.1.1.1, metricDir G w.1.1.1 w.1.1.2)).1
  have hdir : Continuous fun x : X => metricDir G x.1.1 x.1.2 :=
    continuous_iff_continuousAt.2 fun x =>
      (contDiffAt_metricDir_joint hG x.2 0).continuousAt.comp continuous_subtype_val.continuousAt
  have hrad : Continuous fun x : X => metricNorm G x.1.1 x.1.2 :=
    continuous_iff_continuousAt.2 fun x =>
      (contDiffAt_metricNorm_joint hG x.2 0).continuousAt.comp continuous_subtype_val.continuousAt
  have hF : Continuous F := by
    have hin : Continuous fun w : X × ℝ =>
        (((w.1.1.1, metricDir G w.1.1.1 w.1.1.2) : Phase d),
          w.2 * metricNorm G w.1.1.1 w.1.1.2) :=
      ((continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).prodMk
        (hdir.comp continuous_fst)).prodMk (continuous_snd.mul (hrad.comp continuous_fst))
    exact (contDiff_metricFlow_fst hG hR 0).continuous.comp hin
  have hA := isOpen_setOf_forall_Icc hF hUo 0 1
  have heq : {z : Ed d × Ed d | z.1 ∈ U ∧ z.2 ∈ metricPolarDomain hG hR z.1 U} =
      Subtype.val '' {x : X | ∀ l ∈ Icc (0 : ℝ) 1, F (x, l) ∈ U} := by
    ext z
    constructor
    · rintro ⟨hz1, hv, hs⟩
      refine ⟨⟨z, hv⟩, fun l hl => ?_, rfl⟩
      rcases hl.1.lt_or_eq with h | h
      · have := hs l ⟨h, hl.2⟩
        rwa [metricExp_smul hG hR _ _ h] at this
      · simp only [F, ← h, zero_mul, metricFlow_zero]; exact hz1
    · rintro ⟨x, hx, rfl⟩
      refine ⟨?_, x.2, fun s hs => ?_⟩
      · have := hx 0 ⟨le_rfl, zero_le_one⟩
        simpa [F, metricFlow_zero] using this
      · rw [metricExp_smul hG hR _ _ hs.1]
        exact hx s ⟨hs.1.le, hs.2⟩
  rw [heq]
  exact (isOpen_ne_fun continuous_snd continuous_const).isOpenMap_subtype_val _ hA

/-- `D_{(p,ξ)} exp` restricted to the `ξ` slot is `D exp_p(ξ)`. -/
lemma fderiv_metricExpJ_inr {p ξ : Ed d} (hξ : ξ ≠ 0) (b : Ed d) :
    fderiv ℝ (metricExpJ hG hR) (p, ξ) (0, b) = fderiv ℝ (metricExp hG hR p) ξ b := by
  have hJ : DifferentiableAt ℝ (metricExpJ hG hR) (p, ξ) :=
    (contDiffAt_metricExpJ hG hR (z := (p, ξ)) hξ 1).differentiableAt one_ne_zero
  have hi : HasFDerivAt (fun η : Ed d => ((p, η) : Ed d × Ed d))
      (ContinuousLinearMap.inr ℝ (Ed d) (Ed d)) ξ :=
    (hasFDerivAt_const p ξ).prodMk (hasFDerivAt_id ξ)
  have hc := hJ.hasFDerivAt.comp ξ hi
  have hfun : (metricExpJ hG hR ∘ fun η : Ed d => ((p, η) : Ed d × Ed d)) = metricExp hG hR p :=
    rfl
  rw [hfun] at hc
  rw [hc.fderiv]
  rfl

/-- **Joint smoothness of the polar radius.** If `g` is simple on `U`, `p ∈ U` and `ξ ∈ D_p`,
then `(p', y) ↦ r_{p'}(y)` is `Cⁿ` near `(p, exp_p ξ)`. -/
theorem contDiffAt_metricPolarCalib_joint {U : Set (Ed d)} (hU : IsMetricSimpleOn hG hR U)
    {p : Ed d} (hp : p ∈ U) {ξ : Ed d} (hξ : ξ ∈ metricPolarDomain hG hR p U) (n : ℕ)
    (hn : n ≠ 0) :
    ContDiffAt ℝ n (fun w : Ed d × Ed d => metricPolarCalib hG hR U w.1 w.2)
      (p, metricExp hG hR p ξ) := by
  set z₀ : Ed d × Ed d := (p, ξ)
  have hv : ξ ≠ 0 := hξ.1
  set Ψ : Ed d × Ed d → Ed d × Ed d := fun z => (z.1, metricExpJ hG hR z)
  have hJ := contDiffAt_metricExpJ hG hR (z := z₀) hv n
  have hΨ : ContDiffAt ℝ n Ψ z₀ := contDiffAt_fst.prodMk hJ
  have hn' : (n : WithTop ℕ∞) ≠ 0 := by exact_mod_cast hn
  set DJ := fderiv ℝ (metricExpJ hG hR) z₀
  set L : Ed d × Ed d →L[ℝ] Ed d × Ed d := (ContinuousLinearMap.fst ℝ (Ed d) (Ed d)).prod DJ
  have hsurj0 : Surjective (fderiv ℝ (metricExp hG hR p) ξ) := hU.surj p hp ξ hξ
  have hinj0 : Injective (fderiv ℝ (metricExp hG hR p) ξ) :=
    (LinearMap.injective_iff_surjective
      (f := ((fderiv ℝ (metricExp hG hR p) ξ : Ed d →L[ℝ] Ed d) : Ed d →ₗ[ℝ] Ed d))).2 hsurj0
  have hinj : Injective L := by
    intro a b hab
    have h1 : a.1 = b.1 := by have := congrArg Prod.fst hab; exact this
    have h2 : DJ a = DJ b := by have := congrArg Prod.snd hab; exact this
    have hsplit : ∀ c : Ed d × Ed d, c = (c.1, 0) + (0, c.2) := fun c => by simp
    have h3 : DJ (0, a.2) = DJ (0, b.2) := by
      have ea := hsplit a; have eb := hsplit b
      rw [ea, eb, map_add, map_add, h1] at h2
      exact add_left_cancel h2
    rw [fderiv_metricExpJ_inr hG hR hv, fderiv_metricExpJ_inr hG hR hv] at h3
    have h4 := hinj0 h3
    exact Prod.ext h1 h4
  have hsurj : Surjective L :=
    (LinearMap.injective_iff_surjective (f := (L : Ed d × Ed d →ₗ[ℝ] Ed d × Ed d))).1 hinj
  set e : (Ed d × Ed d) ≃L[ℝ] (Ed d × Ed d) :=
    (LinearEquiv.ofBijective (L : Ed d × Ed d →ₗ[ℝ] Ed d × Ed d) ⟨hinj, hsurj⟩).toContinuousLinearEquiv
  have he : (e : Ed d × Ed d →L[ℝ] Ed d × Ed d) = L := by ext <;> rfl
  have hΨd : HasFDerivAt Ψ (e : Ed d × Ed d →L[ℝ] Ed d × Ed d) z₀ := by
    rw [he]
    exact hasFDerivAt_fst.prodMk (hJ.differentiableAt hn').hasFDerivAt
  have hs := hΨ.hasStrictFDerivAt hΨd hn'
  set Li := hs.localInverse Ψ e z₀
  have hLc : ContDiffAt ℝ n Li (Ψ z₀) := hΨ.to_localInverse hΨd hn'
  have hLv : Li (Ψ z₀) = z₀ := hs.localInverse_apply_image
  have hΨz : Ψ z₀ = (p, metricExp hG hR p ξ) := rfl
  -- near `Ψ z₀`, the local inverse lands in the joint domain and inverts `Ψ`
  have hPD := isOpen_metricPolarDomainJ hG hR hU.isOpen
  have hz₀ : z₀ ∈ {z : Ed d × Ed d | z.1 ∈ U ∧ z.2 ∈ metricPolarDomain hG hR z.1 U} := ⟨hp, hξ⟩
  have hLcont : ContinuousAt Li (Ψ z₀) := hLc.continuousAt
  have hev1 : ∀ᶠ w in 𝓝 (Ψ z₀),
      Li w ∈ {z : Ed d × Ed d | z.1 ∈ U ∧ z.2 ∈ metricPolarDomain hG hR z.1 U} :=
    hLcont.preimage_mem_nhds (by rw [hLv]; exact hPD.mem_nhds hz₀)
  have hev2 : ∀ᶠ w in 𝓝 (Ψ z₀), Ψ (Li w) = w := hs.eventually_right_inverse
  have hNc : ContDiffAt ℝ n (fun z : Ed d × Ed d => metricNorm G z.1 z.2) (Li (Ψ z₀)) := by
    rw [hLv]; exact contDiffAt_metricNorm_joint hG (z := z₀) hv n
  have hcomp : ContDiffAt ℝ n ((fun z : Ed d × Ed d => metricNorm G z.1 z.2) ∘ Li) (Ψ z₀) :=
    hNc.comp _ hLc
  rw [← hΨz]
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [hev1, hev2] with w hw1 hw2
  have hfst : (Li w).1 = w.1 := by have := congrArg Prod.fst hw2; exact this
  have hsnd : metricExp hG hR (Li w).1 (Li w).2 = w.2 := by
    have := congrArg Prod.snd hw2; exact this
  rw [hfst] at hw1 hsnd
  have hbij := hU.bijOn w.1 hw1.1
  have hinv : invFunOn (metricExp hG hR w.1) (metricPolarDomain hG hR w.1 U) w.2 = (Li w).2 := by
    rw [← hsnd]; exact hbij.injOn.leftInvOn_invFunOn hw1.2
  simp only [comp_apply, metricPolarCalib, hinv, hfst]

/-- **The polar radius is jointly `Cⁿ` off the diagonal** of a simple region. -/
theorem contDiffOn_metricPolarCalib_joint {U : Set (Ed d)} (hU : IsMetricSimpleOn hG hR U)
    (n : ℕ) (hn : n ≠ 0) :
    ContDiffOn ℝ n (fun w : Ed d × Ed d => metricPolarCalib hG hR U w.1 w.2)
      {w : Ed d × Ed d | w.1 ∈ U ∧ w.2 ∈ U ∧ w.2 ≠ w.1} := by
  rintro ⟨p, y⟩ ⟨hp, hy, hne⟩
  obtain ⟨ξ, hξ, rfl⟩ := (hU.bijOn p hp).surjOn ⟨hy, hne⟩
  exact (contDiffAt_metricPolarCalib_joint hG hR hU hp hξ n hn).contDiffWithinAt

end Joint

end MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
