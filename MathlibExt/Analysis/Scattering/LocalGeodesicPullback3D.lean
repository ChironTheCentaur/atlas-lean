/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.NonlinearBoundaryRigiditySkeleton3D

/-!
# Geodesics push forward under a LOCAL change of coordinates (`BR-NL` piece `A1-W`, part W3a)

The geodesic equation `g(γ'', w) + K_g(γ, γ')(w) = 0`, with the Koszul form
`K_g(x, v)(w) = (∂_v g)(v, w) - ½ (∂_w g)(v, v)`, is invariant under a change of coordinates
`φ`: if `ζ` is a geodesic of `φ^* M` then `φ ∘ ζ` is a geodesic of `M`, with velocity `Dφ ζ'` and
acceleration `D²φ(ζ', ζ') + Dφ ζ''`. #1741 (`NonlinearLensInvariance3D.GeodesicOn.comp`) proves
this for a globally `C²` map `φ`, a globally differentiable `M` and `Dφ` onto everywhere. The
first gauge of `boundary_gauge` is defined only on a collar of `S_R`, so here everything is
asked only AT the points of the curve:

* `ode_comp_at`: the pointwise identity at one point `x`, from `φ` being `C²` at `x`, `M`
  differentiable at `φ x` with derivative field `DM`, the derivative field `DH` of `φ^* M` at `x`,
  `M (φ x)` symmetric and `Dφ x` onto.
* `IsUnitShellGeodesic3D.comp_local`: a unit shell geodesic of a metric `H` that agrees with
  `φ^* M` NEAR each point of the curve is carried by `φ` to a unit geodesic of `M`, in whatever
  shell `φ ∘ ζ` runs in.

The proof is #1741's (expand `∂(φ^* M)`, cancel the `D²φ` terms using the symmetry of `M` and of
`D²φ`), localized. Standard; e.g. do Carmo, *Riemannian Geometry*, Ch. 3. No novelty claimed.
-/

set_option autoImplicit false

@[expose] public section

open Set Metric Filter Topology
open scoped ContDiff

noncomputable section

namespace MathlibExt.Analysis.Scattering.LocalGeodesicPullback3D

open MathlibExt.Analysis.Scattering.NonlinearLayerStripping3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D

/-- The derivative of `y ↦ (φ^* M)(y)(a, b)` at `x`, for `φ` `C²` at `x` and `M` differentiable at
`φ x`. -/
theorem hasFDerivAt_pull_apply_at {φ : E3 → E3} {M : MetricField E3} {x : E3}
    (hφ : ContDiffAt ℝ 2 φ x) (hM : DifferentiableAt ℝ M (φ x)) (a b : E3) :
    HasFDerivAt (fun y => pull φ M y a b)
      ((((fderiv ℝ M (φ x)).flip (fderiv ℝ φ x a)).flip (fderiv ℝ φ x b)).comp (fderiv ℝ φ x)
        + ((M (φ x)).flip (fderiv ℝ φ x b)).comp ((fderiv ℝ (fderiv ℝ φ) x).flip a)
        + (M (φ x) (fderiv ℝ φ x a)).comp ((fderiv ℝ (fderiv ℝ φ) x).flip b)) x := by
  have h1 : HasFDerivAt φ (fderiv ℝ φ x) x := (hφ.differentiableAt (by norm_num)).hasFDerivAt
  have h2 : HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) x) x :=
    ((hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hMφ : HasFDerivAt (fun y => M (φ y)) ((fderiv ℝ M (φ x)).comp (fderiv ℝ φ x)) x :=
    hM.hasFDerivAt.comp x h1
  have ha : HasFDerivAt (fun y => fderiv ℝ φ y a) ((fderiv ℝ (fderiv ℝ φ) x).flip a) x :=
    h2.clm_apply (hasFDerivAt_const a x) |>.congr_fderiv (by ext; simp)
  have hb : HasFDerivAt (fun y => fderiv ℝ φ y b) ((fderiv ℝ (fderiv ℝ φ) x).flip b) x :=
    h2.clm_apply (hasFDerivAt_const b x) |>.congr_fderiv (by ext; simp)
  refine ((hMφ.clm_apply ha).clm_apply hb).congr_fderiv ?_
  ext d
  simp
  ring

/-- **The geodesic equation pushes forward, at one point.** -/
theorem ode_comp_at {φ : E3 → E3} {M : MetricField E3} {DM DH : E3 → E3 → E3 → E3 →L[ℝ] ℝ}
    {x v acc : E3} (hφ : ContDiffAt ℝ 2 φ x) (hMd : DifferentiableAt ℝ M (φ x))
    (hM : ∀ a b, HasFDerivAt (fun y => M y a b) (DM (φ x) a b) (φ x))
    (hH : ∀ a b, HasFDerivAt (fun y => pull φ M y a b) (DH x a b) x)
    (hsym : ∀ u w, M (φ x) u w = M (φ x) w u) (hsurj : ∀ w, ∃ u, fderiv ℝ φ x u = w)
    (ho : ∀ w, pull φ M x acc w + koszulForm DH x v w = 0) (w : E3) :
    M (φ x) (fderiv ℝ (fderiv ℝ φ) x v v + fderiv ℝ φ x acc) w
      + koszulForm DM (φ x) (fderiv ℝ φ x v) w = 0 := by
  have hs2 : ∀ p q, fderiv ℝ (fderiv ℝ φ) x p q = fderiv ℝ (fderiv ℝ φ) x q p :=
    fun p q => (hφ.isSymmSndFDerivAt (by simp)) p q
  have hDH : ∀ a b d, DH x a b d = DM (φ x) (fderiv ℝ φ x a) (fderiv ℝ φ x b) (fderiv ℝ φ x d)
      + M (φ x) (fderiv ℝ (fderiv ℝ φ) x d a) (fderiv ℝ φ x b)
      + M (φ x) (fderiv ℝ φ x a) (fderiv ℝ (fderiv ℝ φ) x d b) := by
    intro a b d
    have h1 := (hH a b).unique (hasFDerivAt_pull_apply_at hφ hMd a b)
    have hM' : ∀ a b, DM (φ x) a b = ((fderiv ℝ M (φ x)).flip a).flip b := fun a b =>
      (hM a b).unique ((hMd.hasFDerivAt.clm_apply (hasFDerivAt_const a _)).clm_apply
        (hasFDerivAt_const b _) |>.congr_fderiv (by ext; simp))
    rw [h1, hM']
    simp
  obtain ⟨u, rfl⟩ := hsurj w
  have h0 := ho u
  simp only [koszulForm, pull_apply, hDH] at h0
  simp only [koszulForm, map_add, _root_.add_apply]
  rw [hs2 u v, hsym (fderiv ℝ (fderiv ℝ φ) x v u)] at h0
  linear_combination h0

/-- **Unit shell geodesics push forward under a local change of coordinates.** `ζ` is a unit
geodesic of `H` in the shell `r₀ ≤ ‖z‖ ≤ R`; near each of its points `H = φ^* M`, `φ` is `C²`
with `Dφ` onto, and `M` is differentiable and symmetric with derivative field `DM`. Then `φ ∘ ζ`
is a unit geodesic of `M`, in any shell containing it. -/
theorem IsUnitShellGeodesic3D.comp_local {φ : E3 → E3} {M H : Form3D}
    {DM DH : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {ζ ζ' ζ'' : ℝ → E3} {r₀ R r₀' R' τ : ℝ}
    (h : IsUnitShellGeodesic3D H DH ζ ζ' ζ'' r₀ R τ)
    (hφ : ∀ t ∈ Icc (-τ) τ, ContDiffAt ℝ 2 φ (ζ t))
    (hMd : ∀ t ∈ Icc (-τ) τ, DifferentiableAt ℝ M (φ (ζ t)))
    (hM : ∀ t ∈ Icc (-τ) τ, ∀ a b, HasFDerivAt (fun y => M y a b) (DM (φ (ζ t)) a b) (φ (ζ t)))
    (hDH : ∀ t ∈ Icc (-τ) τ, ∀ a b, HasFDerivAt (fun y => H y a b) (DH (ζ t) a b) (ζ t))
    (hHeq : ∀ t ∈ Icc (-τ) τ, H =ᶠ[𝓝 (ζ t)] pull φ M)
    (hsym : ∀ x u w, M x u w = M x w u)
    (hsurj : ∀ t ∈ Icc (-τ) τ, ∀ w, ∃ u, fderiv ℝ φ (ζ t) u = w)
    (hshell : ∀ t ∈ Icc (-τ) τ, φ (ζ t) ∈ outerShell3D r₀' R') :
    IsUnitShellGeodesic3D M DM (φ ∘ ζ) (fun t => fderiv ℝ φ (ζ t) (ζ' t))
      (fun t => fderiv ℝ (fderiv ℝ φ) (ζ t) (ζ' t) (ζ' t) + fderiv ℝ φ (ζ t) (ζ'' t)) r₀' R' τ := by
  have hpt : ∀ t ∈ Icc (-τ) τ, H (ζ t) = pull φ M (ζ t) := fun t ht => (hHeq t ht).eq_of_nhds
  have hH : ∀ t ∈ Icc (-τ) τ, ∀ a b,
      HasFDerivAt (fun y => pull φ M y a b) (DH (ζ t) a b) (ζ t) := fun t ht a b =>
    (hDH t ht a b).congr_of_eventuallyEq
      (((hHeq t ht).mono fun y (hy : H y = pull φ M y) => by simp only [hy]) :
        (fun y => pull φ M y a b) =ᶠ[𝓝 (ζ t)] fun y => H y a b)
  refine ⟨h.hτ, hshell, fun t ht => ?_, fun t ht => ?_, fun t ht w => ?_, fun t ht => ?_⟩
  · exact ((hφ t ht).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivWithinAt t
      (h.hasDeriv_γ t ht)
  · have h2 : HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) (ζ t)) (ζ t) :=
      (((hφ t ht).fderiv_right (m := 1) (by norm_num)).differentiableAt
        (by norm_num)).hasFDerivAt
    exact (h2.comp_hasDerivWithinAt t (h.hasDeriv_γ t ht)).clm_apply (h.hasDeriv_γ' t ht)
  · refine ode_comp_at (hφ t ht) (hMd t ht) (hM t ht) (hH t ht) (hsym _) (hsurj t ht)
      (fun w => ?_) w
    rw [← hpt t ht]
    exact h.ode t ht w
  · have := h.unit t ht
    rw [hpt t ht, pull_apply] at this
    exact this

end MathlibExt.Analysis.Scattering.LocalGeodesicPullback3D
