/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.NonlinearBoundaryRigiditySkeleton3D

/-!
# Lens data survive a change of coordinates fixing the outer sphere (board job `BR-NL-4`)

The field `invariance` of the nonlinear boundary-rigidity skeleton
(`NonlinearBoundaryRigiditySkeleton3D`): if `ψ` is a smooth diffeomorphism fixing `‖z‖ ≥ r`
(a `LayerDiffeo`, `r ≤ R`) and `G` is a smooth symmetric metric field with the lens data of `g₁`
on the shell, then the pullback `ψ^* G` is again smooth, symmetric, and has the same lens data,
with its true derivative field.

## The geometry

* `GeodesicOn.comp`: if `ζ` is a unit geodesic of `φ^* M` then `φ ∘ ζ` is a unit geodesic of `M`,
  with velocity `Dφ ζ'` and acceleration `D²φ(ζ', ζ') + Dφ ζ''`. This is the coordinate
  invariance of the geodesic equation `g(γ'', w) + K_g(γ, γ')(w) = 0` with the Koszul form
  `K_g(x, v)(w) = (∂_v g)(w, v) - ½ (∂_w g)(v, v)`. The proof expands `∂(φ^* M)` (`pullDeriv_eq`)
  and cancels the second-derivative terms; it uses that `M` is SYMMETRIC and that `D²φ` is
  symmetric. For a non-symmetric form the equation is not invariant.
* `geodesicOn_symm_comp`: for `ψ` a `LayerDiffeo`, a geodesic `η` of `G` gives the geodesic
  `ψ⁻¹ ∘ η` of `ψ^* G` (apply `GeodesicOn.comp` to `φ = ψ⁻¹`, `M = ψ^* G`, as
  `(ψ⁻¹)^* ψ^* G = G`).
* `sameLensDataIn_pull`: the lens data transport. Near `S_R` the map `ψ⁻¹` is the identity with
  derivative the identity (`fderiv_eq_id_of_fix`), so endpoints and endpoint velocities on `S_R`
  are unchanged. The matching `G`-geodesics are asked to stay in `ρ ≤ ‖z‖ ≤ R`. The new ones stay
  there when `ψ` maps `‖z‖ < ρ` into itself; for `ρ ≤ 0` (geodesics in the closed ball) this
  holds for every `LayerDiffeo`. For `ρ = r₀` (geodesics kept in the shell, `SameShellLensData`)
  it is a real condition: a `LayerDiffeo` can move core points into the shell.

## Main results

* `contDiff_pull`: `ψ ∈ C^{n+1}`, `g ∈ C^n` ⇒ `ψ^* g ∈ C^n`.
* `hasDerivField_pullDeriv`: `pullDeriv ψ G` is the derivative field of `ψ^* G`.
* `GeodesicOn.comp`, `geodesicOn_symm_comp`.
* `sameLensDataIn_pull`, `sameShellLensData_pull`, `lens_invariance`: the field.

## References

Standard: invariance of geodesics under isometries / change of coordinates (e.g. do Carmo,
*Riemannian Geometry*, Ch. 3). The use in layer stripping is Stefanov–Uhlmann–Vasy, Ann. of Math.
194 (2021) 1–95. No novelty is claimed in the mathematics.
-/

set_option autoImplicit false

open Set Filter Topology
open scoped ContDiff

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.NonlinearLensInvariance3D

open MathlibExt.Analysis.Scattering.NonlinearLayerStripping3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.NonlinearBoundaryRigiditySkeleton3D

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `DG` is the derivative field of `G`: `DG x a b d = (∂_d G)(x)(a, b)` (the convention of
`koszulForm`). -/
def HasDerivField (G : MetricField E) (DG : E → E → E → E →L[ℝ] ℝ) : Prop :=
  ∀ x a b, HasFDerivAt (fun y => G y a b) (DG x a b) x

/-- The derivative field of a differentiable metric field. -/
def pullDeriv (G : MetricField E) : E → E → E → E →L[ℝ] ℝ :=
  fun x a b => ((fderiv ℝ G x).flip a).flip b

theorem hasDerivField_fderiv {G : MetricField E} (hG : Differentiable ℝ G) :
    HasDerivField G (pullDeriv G) := fun x a b =>
  ((hG x).hasFDerivAt.clm_apply (hasFDerivAt_const a x)).clm_apply (hasFDerivAt_const b x)
    |>.congr_fderiv (by ext; simp [pullDeriv])

/-- A symmetric metric field. -/
def IsSymmField (G : MetricField E) : Prop := ∀ x u w, G x u w = G x w u

theorem isSymmField_pull {ψ : E → E} {G : MetricField E} (hG : IsSymmField G) :
    IsSymmField (pull ψ G) := fun x u w => by simp only [pull_apply]; exact hG _ _ _

theorem pull_eq_comp (ψ : E → E) (g : MetricField E) (x : E) :
    pull ψ g x = ((ContinuousLinearMap.compL ℝ E E ℝ).flip (fderiv ℝ ψ x)).comp
      ((g (ψ x)).comp (fderiv ℝ ψ x)) := by
  ext u w; simp [pull]

/-- Pullback of a `C^n` metric field by a `C^{n+1}` map is `C^n`. -/
theorem contDiff_pull {ψ : E → E} {g : MetricField E} {n : WithTop ℕ∞}
    (hψ : ContDiff ℝ (n + 1) ψ) (hg : ContDiff ℝ n g) : ContDiff ℝ n (pull ψ g) := by
  have hD : ContDiff ℝ n (fderiv ℝ ψ) := hψ.fderiv_right le_rfl
  rw [show pull ψ g = fun x => ((ContinuousLinearMap.compL ℝ E E ℝ).flip (fderiv ℝ ψ x)).comp
      ((g (ψ x)).comp (fderiv ℝ ψ x)) from funext (pull_eq_comp ψ g)]
  exact ((ContinuousLinearMap.compL ℝ E E ℝ).flip.contDiff.comp hD).clm_comp
    ((hg.comp (hψ.of_le le_self_add)).clm_comp hD)

/-- The derivative of `y ↦ (φ^* M)(y)(a, b)`. -/
theorem hasFDerivAt_pull_apply {φ : E → E} {M : MetricField E} {x : E} (hφ : ContDiff ℝ 2 φ)
    (hM : DifferentiableAt ℝ M (φ x)) (a b : E) :
    HasFDerivAt (fun y => pull φ M y a b)
      ((((fderiv ℝ M (φ x)).flip (fderiv ℝ φ x a)).flip (fderiv ℝ φ x b)).comp (fderiv ℝ φ x)
        + ((M (φ x)).flip (fderiv ℝ φ x b)).comp ((fderiv ℝ (fderiv ℝ φ) x).flip a)
        + (M (φ x) (fderiv ℝ φ x a)).comp ((fderiv ℝ (fderiv ℝ φ) x).flip b)) x := by
  have h1 : HasFDerivAt φ (fderiv ℝ φ x) x :=
    (hφ.differentiable (by norm_num) x).hasFDerivAt
  have h2 : HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) x) x :=
    ((hφ.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x).hasFDerivAt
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

/-- **The derivative field of a pullback**:
`∂_d(φ^* M)(a, b) = (∂_{Dφ d} M)(Dφ a, Dφ b) + M(D²φ(d, a), Dφ b) + M(Dφ a, D²φ(d, b))`. -/
theorem pullDeriv_eq {φ : E → E} {M : MetricField E} {DM DH : E → E → E → E →L[ℝ] ℝ}
    (hφ : ContDiff ℝ 2 φ) (hMd : Differentiable ℝ M) (hM : HasDerivField M DM)
    (hH : HasDerivField (pull φ M) DH) (x a b d : E) :
    DH x a b d = DM (φ x) (fderiv ℝ φ x a) (fderiv ℝ φ x b) (fderiv ℝ φ x d)
      + M (φ x) (fderiv ℝ (fderiv ℝ φ) x d a) (fderiv ℝ φ x b)
      + M (φ x) (fderiv ℝ φ x a) (fderiv ℝ (fderiv ℝ φ) x d b) := by
  have h1 := (hH x a b).unique (hasFDerivAt_pull_apply hφ (hMd (φ x)) a b)
  have hM' : ∀ y a b, DM y a b = ((fderiv ℝ M y).flip a).flip b := fun y a b =>
    (hM y a b).unique (hasDerivField_fderiv hMd y a b)
  rw [h1, hM']
  simp

/-- A unit-speed geodesic of `(g, Dg)` on `[a, b]` (no constraint on where it runs). -/
structure GeodesicOn (g : MetricField E) (Dg : E → E → E → E →L[ℝ] ℝ) (γ γ' γ'' : ℝ → E)
    (a b : ℝ) : Prop where
  hasDeriv_γ : ∀ t ∈ Icc a b, HasDerivWithinAt γ (γ' t) (Icc a b) t
  hasDeriv_γ' : ∀ t ∈ Icc a b, HasDerivWithinAt γ' (γ'' t) (Icc a b) t
  ode : ∀ t ∈ Icc a b, ∀ w : E, g (γ t) (γ'' t) w + koszulForm Dg (γ t) (γ' t) w = 0
  unit : ∀ t ∈ Icc a b, g (γ t) (γ' t) (γ' t) = 1

/-- **Geodesics push forward.** If `ζ` is a unit geodesic of `φ^* M` (with its true derivative
field) and `Dφ` is onto at every point, then `φ ∘ ζ` is a unit geodesic of `M`, with velocity
`Dφ ζ'` and acceleration `D²φ(ζ', ζ') + Dφ ζ''`. `M` must be symmetric. -/
theorem GeodesicOn.comp {φ : E → E} {M : MetricField E} {DM DH : E → E → E → E →L[ℝ] ℝ}
    {ζ ζ' ζ'' : ℝ → E} {a b : ℝ}
    (hφ : ContDiff ℝ 2 φ) (hMd : Differentiable ℝ M) (hM : HasDerivField M DM)
    (hH : HasDerivField (pull φ M) DH) (hsym : IsSymmField M)
    (hsurj : ∀ x w, ∃ u, fderiv ℝ φ x u = w) (h : GeodesicOn (pull φ M) DH ζ ζ' ζ'' a b) :
    GeodesicOn M DM (φ ∘ ζ) (fun t => fderiv ℝ φ (ζ t) (ζ' t))
      (fun t => fderiv ℝ (fderiv ℝ φ) (ζ t) (ζ' t) (ζ' t) + fderiv ℝ φ (ζ t) (ζ'' t)) a b := by
  have h1 : ∀ x, HasFDerivAt φ (fderiv ℝ φ x) x := fun x =>
    (hφ.differentiable (by norm_num) x).hasFDerivAt
  have h2 : ∀ x, HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) x) x := fun x =>
    ((hφ.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x).hasFDerivAt
  have hs2 : ∀ x v w, fderiv ℝ (fderiv ℝ φ) x v w = fderiv ℝ (fderiv ℝ φ) x w v :=
    fun x v w => (hφ.contDiffAt.isSymmSndFDerivAt (by simp)) v w
  refine ⟨fun t ht => (h1 (ζ t)).comp_hasDerivWithinAt t (h.hasDeriv_γ t ht),
    fun t ht => ?_, fun t ht w => ?_, fun t ht => ?_⟩
  · exact ((h2 (ζ t)).comp_hasDerivWithinAt t (h.hasDeriv_γ t ht)).clm_apply
      (h.hasDeriv_γ' t ht)
  · obtain ⟨u, rfl⟩ := hsurj (ζ t) w
    have ho := h.ode t ht u
    simp only [koszulForm, pull, ContinuousLinearMap.bilinearComp_apply,
      pullDeriv_eq hφ hMd hM hH] at ho
    simp only [koszulForm, Function.comp_apply, map_add, _root_.add_apply]
    rw [hs2 (ζ t) u (ζ' t), hsym (φ (ζ t)) (fderiv ℝ (fderiv ℝ φ) (ζ t) (ζ' t) u)] at ho
    linear_combination ho
  · simpa [pull] using h.unit t ht

section LayerDiffeoLemmas

variable {n : WithTop ℕ∞} {r : ℝ}

theorem _root_.MathlibExt.Analysis.Scattering.NonlinearLayerStripping3D.LayerDiffeo.symm_fix
    (ψ : LayerDiffeo E n r) {z : E} (hz : r ≤ ‖z‖) :
    ψ.toHomeomorph.symm z = z := by
  conv_lhs => rw [← ψ.fix z hz]
  exact ψ.toHomeomorph.symm_apply_apply z

/-- `ψ⁻¹` maps the closed ball `‖z‖ ≤ R` into itself, `r ≤ R`. -/
theorem _root_.MathlibExt.Analysis.Scattering.NonlinearLayerStripping3D.LayerDiffeo.norm_symm_le
    (ψ : LayerDiffeo E n r) {R : ℝ} (hrR : r ≤ R) {z : E} (hz : ‖z‖ ≤ R) :
    ‖ψ.toHomeomorph.symm z‖ ≤ R := by
  by_contra h
  push Not at h
  have hfix := ψ.fix _ (hrR.trans h.le)
  rw [Homeomorph.apply_symm_apply] at hfix
  rw [← hfix] at h
  linarith

/-- `D(ψ⁻¹)` is onto: `D(ψ⁻¹)(x) (Dψ(ψ⁻¹ x) w) = w`. -/
theorem _root_.MathlibExt.Analysis.Scattering.NonlinearLayerStripping3D.LayerDiffeo.fderiv_symm_surj
    (ψ : LayerDiffeo E n r) (hn : 1 ≤ n) (x w : E) :
    ∃ u, fderiv ℝ ψ.toHomeomorph.symm x u = w := by
  have hn0 : n ≠ 0 := by rintro rfl; exact absurd hn (by decide)
  set y := ψ.toHomeomorph.symm x
  have hψ : HasFDerivAt ψ.toHomeomorph (fderiv ℝ ψ.toHomeomorph y) y :=
    (ψ.contDiff.differentiable hn0 y).hasFDerivAt
  have hs : HasFDerivAt ψ.toHomeomorph.symm (fderiv ℝ ψ.toHomeomorph.symm x) x :=
    (ψ.contDiff_symm.differentiable hn0 x).hasFDerivAt
  have hx : ψ.toHomeomorph y = x := ψ.toHomeomorph.apply_symm_apply x
  rw [← hx] at hs
  have hc := hs.comp y hψ
  have hid : HasFDerivAt (ψ.toHomeomorph.symm ∘ ψ.toHomeomorph) (ContinuousLinearMap.id ℝ E) y :=
    by
    have : ψ.toHomeomorph.symm ∘ ψ.toHomeomorph = id :=
      funext ψ.toHomeomorph.symm_apply_apply
    rw [this]; exact hasFDerivAt_id y
  refine ⟨fderiv ℝ ψ.toHomeomorph y w, ?_⟩
  have := congrArg (fun L => L w) (hc.unique hid)
  simpa [hx] using this

/-- `(ψ⁻¹)^* ψ^* G = G`. -/
theorem _root_.MathlibExt.Analysis.Scattering.NonlinearLayerStripping3D.LayerDiffeo.pull_symm_pull
    (ψ : LayerDiffeo E n r) (hn : 1 ≤ n) (G : MetricField E) :
    pull ψ.toHomeomorph.symm (pull ψ.toHomeomorph G) = G := by
  have hn0 : n ≠ 0 := by rintro rfl; exact absurd hn (by decide)
  rw [← NonlinearLayerStripping3D.pull_comp G (ψ.contDiff.differentiable hn0)
    (ψ.contDiff_symm.differentiable hn0)]
  have : (ψ.toHomeomorph : E → E) ∘ ψ.toHomeomorph.symm = id :=
    funext ψ.toHomeomorph.apply_symm_apply
  rw [this, pull_id]

end LayerDiffeoLemmas

/-- **Geodesics pull back by a `LayerDiffeo`.** If `η` is a unit geodesic of a `C¹` symmetric
metric field `G` (true derivative field `DG`) and `ψ` is a `C²` diffeomorphism, then `ψ⁻¹ ∘ η`
is a unit geodesic of `ψ^* G` with its true derivative field. -/
theorem geodesicOn_symm_comp {n : WithTop ℕ∞} {r : ℝ} (hn : 2 ≤ n) (ψ : LayerDiffeo E n r)
    {G : MetricField E} {DG : E → E → E → E →L[ℝ] ℝ} (hG : ContDiff ℝ 1 G)
    (hDG : HasDerivField G DG) (hsym : IsSymmField G) {η η' η'' : ℝ → E} {a b : ℝ}
    (h : GeodesicOn G DG η η' η'' a b) :
    GeodesicOn (pull ψ.toHomeomorph G) (pullDeriv (pull ψ.toHomeomorph G))
      (ψ.toHomeomorph.symm ∘ η) (fun t => fderiv ℝ ψ.toHomeomorph.symm (η t) (η' t))
      (fun t => fderiv ℝ (fderiv ℝ ψ.toHomeomorph.symm) (η t) (η' t) (η' t) +
        fderiv ℝ ψ.toHomeomorph.symm (η t) (η'' t)) a b := by
  have hn1 : (1 : WithTop ℕ∞) ≤ n := le_trans (by norm_num) hn
  have hHc : ContDiff ℝ 1 (pull ψ.toHomeomorph G) :=
    contDiff_pull ((ψ.contDiff.of_le hn).of_le (by norm_num)) hG
  have hHd : Differentiable ℝ (pull ψ.toHomeomorph G) := hHc.differentiable one_ne_zero
  have h' : GeodesicOn (pull ψ.toHomeomorph.symm (pull ψ.toHomeomorph G)) DG η η' η'' a b := by
    rw [ψ.pull_symm_pull hn1]; exact h
  have hDG' : HasDerivField (pull ψ.toHomeomorph.symm (pull ψ.toHomeomorph G)) DG := by
    rw [ψ.pull_symm_pull hn1]; exact hDG
  exact h'.comp (ψ.contDiff_symm.of_le hn) hHd (hasDerivField_fderiv hHd) hDG'
    (isSymmField_pull hsym) (ψ.fderiv_symm_surj hn1)

end General

/-! ## Lens data on the outer shell -/

/-- Euclidean three-space. -/
local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-- **Lens data of `g₁`-chords, matched by `G`-geodesics in `ρ ≤ ‖z‖ ≤ R`.** Every unit
`g₁`-geodesic on `[-T, T]` in the shell `r₀ ≤ ‖z‖ ≤ R` with both ends on `S_R` has a unit
`G`-geodesic in `ρ ≤ ‖z‖ ≤ R` with the same duration, endpoints and endpoint velocities.
`ρ = r₀` is `SameShellLensData` (`sameLensDataIn_self`); `ρ = 0` asks only that the `G`-geodesic
stays in the closed ball. -/
def SameLensDataIn (g₁ G : Form3D) (Dg₁ DG : 𝔼 → 𝔼 → 𝔼 → 𝔼 →L[ℝ] ℝ) (r₀ ρ R : ℝ) : Prop :=
  ∀ (γ γ' γ'' : ℝ → 𝔼) (T : ℝ), IsUnitShellGeodesic3D g₁ Dg₁ γ γ' γ'' r₀ R T →
    ‖γ (-T)‖ = R → ‖γ T‖ = R →
    ∃ η η' η'' : ℝ → 𝔼, IsUnitShellGeodesic3D G DG η η' η'' ρ R T ∧
      γ (-T) = η (-T) ∧ γ' (-T) = η' (-T) ∧ γ T = η T ∧ γ' T = η' T

theorem sameLensDataIn_self {g₁ G : Form3D} {Dg₁ DG : 𝔼 → 𝔼 → 𝔼 → 𝔼 →L[ℝ] ℝ} {r₀ R : ℝ} :
    SameLensDataIn g₁ G Dg₁ DG r₀ r₀ R ↔ SameShellLensData g₁ G Dg₁ DG r₀ R := Iff.rfl

/-- **Lens data survive a `LayerDiffeo` pullback.** `ψ` is `C²` (at least), fixes `‖z‖ ≥ r` with
`0 < r ≤ R`, and maps `‖z‖ < ρ` into itself (automatic for `ρ ≤ 0`). `G` is `C¹`, symmetric, with
derivative field `DG`. Then `ψ^* G`, with its true derivative field, has the same lens data. -/
theorem sameLensDataIn_pull {n : WithTop ℕ∞} {r r₀ ρ R : ℝ} (hn : 2 ≤ n) (hr : 0 < r)
    (hrR : r ≤ R) (ψ : LayerDiffeo 𝔼 n r) (hcore : ∀ z : 𝔼, ‖z‖ < ρ → ‖ψ.toHomeomorph z‖ < ρ)
    {g₁ G : Form3D} {Dg₁ DG : 𝔼 → 𝔼 → 𝔼 → 𝔼 →L[ℝ] ℝ} (hG : ContDiff ℝ 1 G)
    (hDG : HasDerivField G DG) (hsym : IsSymmField G) (hL : SameLensDataIn g₁ G Dg₁ DG r₀ ρ R) :
    SameLensDataIn g₁ (pull ψ.toHomeomorph G) Dg₁ (pullDeriv (pull ψ.toHomeomorph G)) r₀ ρ R := by
  intro γ γ' γ'' T hγ hm hp
  obtain ⟨η, η', η'', hη, e1, e2, e3, e4⟩ := hL γ γ' γ'' T hγ hm hp
  have hn1 : (1 : WithTop ℕ∞) ≤ n := le_trans (by norm_num) hn
  have hgeo : GeodesicOn G DG η η' η'' (-T) T :=
    ⟨hη.hasDeriv_γ, hη.hasDeriv_γ', hη.ode, hη.unit⟩
  have hz := geodesicOn_symm_comp hn ψ hG hDG hsym hgeo
  -- the endpoints lie on `S_R`, where `ψ⁻¹` and `D(ψ⁻¹)` are the identity
  have hsymm_cd : ContDiff ℝ n ψ.toHomeomorph.symm := ψ.contDiff_symm
  have hfixs : ∀ z : 𝔼, r ≤ ‖z‖ → ψ.toHomeomorph.symm z = z := fun z hz => ψ.symm_fix hz
  have hend : ∀ s : ℝ, ‖η s‖ = R →
      ψ.toHomeomorph.symm (η s) = η s ∧ fderiv ℝ ψ.toHomeomorph.symm (η s) (η' s) = η' s := by
    intro s hs
    have hrs : r ≤ ‖η s‖ := hs ▸ hrR
    refine ⟨hfixs _ hrs, ?_⟩
    rw [fderiv_eq_id_of_fix hn1 hsymm_cd hr hfixs hrs]
    rfl
  have hRm : ‖η (-T)‖ = R := e1 ▸ hm
  have hRp : ‖η T‖ = R := e3 ▸ hp
  refine ⟨_, _, _, ⟨hη.hτ, fun t ht => ?_, hz.hasDeriv_γ, hz.hasDeriv_γ', hz.ode, hz.unit⟩,
    ?_, ?_, ?_, ?_⟩
  · -- the new geodesic stays in `ρ ≤ ‖z‖ ≤ R`
    have hin := hη.in_shell t ht
    refine ⟨?_, ψ.norm_symm_le hrR hin.2⟩
    by_contra hlt
    push Not at hlt
    have := hcore _ hlt
    rw [Function.comp_apply, Homeomorph.apply_symm_apply] at this
    exact absurd hin.1 (not_le.2 this)
  · simp [(hend _ hRm).1, e1]
  · simp [(hend _ hRm).2, e2]
  · simp [(hend _ hRp).1, e3]
  · simp [(hend _ hRp).2, e4]

/-- The `SameShellLensData` form (`G`-geodesics kept in the shell): needs `ψ` to map the core
`‖z‖ < r₀` into itself. Without that hypothesis the statement is false (paper argument, review of
#1732, not formalized here): with `g₁ = G` Euclidean, let `ψ` move a core point `p` to a point `q`
of the shell; a straight shell chord `ℓ` through `q` has, by ODE uniqueness, only `ψ⁻¹ ∘ ℓ` as a
`ψ^* G`-geodesic with its entry data, and that curve passes through `p`. -/
theorem sameShellLensData_pull {n : WithTop ℕ∞} {r r₀ R : ℝ} (hn : 2 ≤ n) (hr : 0 < r)
    (hrR : r ≤ R) (ψ : LayerDiffeo 𝔼 n r) (hcore : ∀ z : 𝔼, ‖z‖ < r₀ → ‖ψ.toHomeomorph z‖ < r₀)
    {g₁ G : Form3D} {Dg₁ DG : 𝔼 → 𝔼 → 𝔼 → 𝔼 →L[ℝ] ℝ} (hG : ContDiff ℝ 1 G)
    (hDG : HasDerivField G DG) (hsym : IsSymmField G) (hL : SameShellLensData g₁ G Dg₁ DG r₀ R) :
    SameShellLensData g₁ (pull ψ.toHomeomorph G) Dg₁ (pullDeriv (pull ψ.toHomeomorph G)) r₀ R :=
  sameLensDataIn_pull hn hr hrR ψ hcore hG hDG hsym hL

/-- **The field `invariance` (lens part), smooth version, geodesics in the closed ball.**
For `ψ : LayerDiffeo 𝔼 ∞ r`, `0 < r ≤ R`, and `G` smooth, symmetric, with derivative field `DG`
and the lens data of `g₁` matched by `G`-geodesics in the closed ball: `ψ^* G` is smooth,
symmetric, and has the same lens data with its true derivative field. -/
theorem lens_invariance {r r₀ R : ℝ} (hr : 0 < r) (hrR : r ≤ R) (ψ : LayerDiffeo 𝔼 ∞ r)
    {g₁ G : Form3D} {Dg₁ DG : 𝔼 → 𝔼 → 𝔼 → 𝔼 →L[ℝ] ℝ} (hG : ContDiff ℝ ∞ G)
    (hDG : HasDerivField G DG) (hsym : IsSymmField G) (hL : SameLensDataIn g₁ G Dg₁ DG r₀ 0 R) :
    ContDiff ℝ ∞ (pull ψ.toHomeomorph G) ∧ IsSymmField (pull ψ.toHomeomorph G) ∧
      ∃ DG' : 𝔼 → 𝔼 → 𝔼 → 𝔼 →L[ℝ] ℝ, HasDerivField (pull ψ.toHomeomorph G) DG' ∧
        SameLensDataIn g₁ (pull ψ.toHomeomorph G) Dg₁ DG' r₀ 0 R := by
  have hψ : ContDiff ℝ (∞ + 1) ψ.toHomeomorph := by simpa using ψ.contDiff
  have hs : ContDiff ℝ ∞ (pull ψ.toHomeomorph G) := contDiff_pull hψ hG
  have hG1 : ContDiff ℝ 1 G := hG.of_le (WithTop.coe_le_coe.2 le_top)
  refine ⟨hs, isSymmField_pull hsym, _, hasDerivField_fderiv
    (hs.differentiable (by simp)), sameLensDataIn_pull (WithTop.coe_le_coe.2 le_top) hr hrR ψ
    (fun z hz => absurd hz (not_lt.2 (norm_nonneg z))) hG1 hDG hsym hL⟩

/-- **The skeleton's field `invariance`, verbatim** (`NonlinearRigidityInputs.invariance` of
`NonlinearBoundaryRigiditySkeleton3D`, #1722 @ d99102f29). -/
theorem invariance_field {g₁ : Form3D} {Dg₁ : DForm3D} {r₀ R : ℝ} (hr₀ : 0 ≤ r₀) :
    ∀ r ∈ Ioc r₀ R, ∀ ψ : LayerDiffeo 𝔼 ∞ r, ∀ G : Form3D, ∀ DG : DForm3D,
    ContDiff ℝ ∞ G → IsSymmForm G → IsDerivField G DG → SameBallLensData g₁ G Dg₁ DG r₀ R →
    ContDiff ℝ ∞ (pull ψ.toHomeomorph G) ∧ ∃ DG' : DForm3D,
      IsDerivField (pull ψ.toHomeomorph G) DG' ∧
        SameBallLensData g₁ (pull ψ.toHomeomorph G) Dg₁ DG' r₀ R := by
  intro r hr ψ G DG hG hsym hDG hL
  obtain ⟨hs, -, DG', hD', hL'⟩ :=
    lens_invariance (hr₀.trans_lt hr.1) hr.2 ψ hG hDG hsym hL
  exact ⟨hs, DG', hD', hL'⟩

end MathlibExt.Analysis.Scattering.NonlinearLensInvariance3D
