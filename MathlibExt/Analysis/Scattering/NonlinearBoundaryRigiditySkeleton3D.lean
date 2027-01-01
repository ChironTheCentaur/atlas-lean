/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.NonlinearLayerStripping3D
public import MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
public import MathlibExt.Analysis.Scattering.ConformalOuterShellLinearPeeling3D
public import MathlibExt.Analysis.Scattering.LevelNormalField3D

/-!
# Skeleton of nonlinear lens rigidity on a strictly convex outer shell (`BR-NL` end theorem)

The end theorem of the `BR-NL` line: two smooth metrics on `ℝ³` with the same lens relation on
the shell chords (travel data) are isometric on the outer shell `r₀ ≤ ‖z‖ ≤ R` by a
diffeomorphism fixing `S_R` POINTWISE (first gauge `ψ₀` from boundary determination, then layer
maps fixing `‖z‖ ≥ r`). Here it is PROVED FROM ONE STRUCTURE `NonlinearRigidityInputs`, whose
fields are the pieces that are not yet in the library. Each field names its owner. As a piece
lands, its field is replaced by a theorem and this file must still compile; deleting any field
use breaks the proof (gate control).

## The route (Stefanov–Uhlmann–Vasy 2021, Ann. of Math. 194, §5; JAMS 29 (2016) §6)

Starting at `r = R`, with `G` the metric carried forward (`G = Ψ^* g₂`, equal to `g₁` on
`r ≤ ‖z‖ ≤ R`):
1. `gauge` (BR-NL-2, proved: `NonlinearGaugeField3D.gauge_field`): a smooth `ψ` fixing
   `‖z‖ ≥ r` puts `ψ^* G` in the `g₁`-NORMAL gauge on `r - c/2 ≤ ‖z‖ ≤ r` (field
   `normalField g₁ r` of the unit `g₁`-normal geodesics from `S_r`, review J2).
2. `collar_lens` (RULINGS 7, 12): the carried metric of the level map has lens data on the
   chords of a collar `max r₀ (r - c) ≤ ‖z‖ ≤ R` (this replaced the old `invariance` step).
3. `identity` (BR-NL-1): the exact Stefanov–Uhlmann identity on every `g₁`-chord of the collar
   `r - c ≤ ‖z‖ ≤ R`; it is a phase-space identity in `h = G - g₁` AND `Dh`.
4. `weighted_injectivity`: the refined normal-gauge local estimate of SUV 2021 for the operator of
   step 3 (weight `DΦ₂` depending on `G`) gives `G = g₁` on a layer of uniform depth `δ`.
5. `NonlinearLayerStripping3D.layer_stripping_loop` (BR-NL-3, proved) composes the steps.
The data enter once, through `boundary_gauge`: the same lens relation gives the first gauge `ψ₀`
(fixing `S_R` pointwise only) and an admissible `G₀`; the end map is `ψ₀ ∘ Ψ`.

## What is NOT here, and is not implied

`weighted_injectivity` is NOT the tensor line's step (`TensorLayerStripping3D` / 5d): that is for
the unweighted transform of a tensor on the solenoidal side, while step 4 is for an operator on
`(h, Dh)` with a `G`-dependent weight, in the normal gauge. It is a separate piece. No field is
claimed true for any metric here.
-/

set_option autoImplicit false

open Set
open scoped ContDiff

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.NonlinearBoundaryRigiditySkeleton3D

open MathlibExt.Analysis.Scattering.NonlinearLayerStripping3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.ConformalOuterShellLinearPeeling3D (ConformalChordFlow)
open MathlibExt.Analysis.Scattering.LevelNormalField3D (normalField)

/-- Euclidean three-space. -/
local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-- Derivative fields of metrics, as in `SameShellLensData`. -/
abbrev DForm3D := 𝔼 → 𝔼 → 𝔼 → 𝔼 →L[ℝ] ℝ

/-- Equal boundary distances on the sphere `S_R` (curves in the closed ball). NOT the hypothesis
of the end theorem: distances determine the metric only near `S_R` (W0_NORMS.md §4); kept for the
collar corollary. -/
def EqualBoundaryDistances (g₁ g₂ : Form3D) (R : ℝ) : Prop :=
  ∀ x y : 𝔼, ‖x‖ = R → ‖y‖ = R → riemBdryDist g₁ R x y = riemBdryDist g₂ R x y

/-- The Euclidean tangential part of `v` at a point `z` of a sphere centred at `0`. NOT used by
the data: comparing it is not invariant under maps fixing `S_R` pointwise (test `shear_control`). -/
def tang (z v : 𝔼) : 𝔼 := v - (inner ℝ v z / ‖z‖ ^ 2) • z

/-- `g₁` at `(z, v)` and `g₂` at `(z', v')` define the same covector on the tangent plane of the
sphere at `z`: `g₁ z v w = g₂ z' v' w` for every `w ⊥ z`. -/
def SameTangentialCovector (g₁ g₂ : Form3D) (z v z' v' : 𝔼) : Prop :=
  ∀ w : 𝔼, inner ℝ w z = 0 → g₁ z v w = g₂ z' v' w

/-- **The data (Sky's choice 2026-12-31: travel data, whole shell).** The lens relation of `g₂`
agrees with that of `g₁` on the shell chords: for every unit `g₁`-geodesic of the shell
`r₀ ≤ ‖z‖ ≤ R` running for time `2T` between two points of `S_R`, there is a unit `g₂`-geodesic
of the closed ball with the same entry point and the same TANGENTIAL COVECTOR at entry, exiting at
the same point with the same tangential covector, after the same time. Covectors on `T S_R`, as in
Stefanov–Uhlmann–Vasy (lens data on `B*∂M`): invariant under maps fixing `S_R` pointwise, which
Euclidean tangential parts are not (thread A1, PLAN_A1.md §1a; test `shear_control`). With
`BoundaryStrictlyConvex g₂` the inward unit vector with a given covector is unique (§1c), so no
root clause is needed. The `g₂` geodesic may leave the shell (it stays in the ball). -/
def SameLensRelation (g₁ g₂ : Form3D) (Dg₁ Dg₂ : DForm3D) (r₀ R : ℝ) : Prop :=
  ∀ (γ γ' γ'' : ℝ → 𝔼) (T : ℝ), IsUnitShellGeodesic3D g₁ Dg₁ γ γ' γ'' r₀ R T →
    ‖γ (-T)‖ = R → ‖γ T‖ = R →
    ∃ η η' η'' : ℝ → 𝔼, IsUnitShellGeodesic3D g₂ Dg₂ η η' η'' 0 R T ∧
      γ (-T) = η (-T) ∧ SameTangentialCovector g₁ g₂ (γ (-T)) (γ' (-T)) (η (-T)) (η' (-T)) ∧
      γ T = η T ∧ SameTangentialCovector g₁ g₂ (γ T) (γ' T) (η T) (η' T)

/-- `G` is in the `g₁`-normal gauge on the layer `r - c/2 ≤ ‖z‖ ≤ r`: `(G - g₁)(N, ·) = 0`
for the normal field `N` (BR-NL-2's output (c)). -/
def NormalGauged (g₁ G : Form3D) (N : 𝔼 → 𝔼) (r c : ℝ) : Prop :=
  ∀ z ∈ outerShell3D (r - c / 2) r, ∀ w : 𝔼, (G z - g₁ z) (N z) w = 0

/-- `DG` is the true derivative field of `G`: `DG x a b` is the derivative at `x` of
`y ↦ G y a b`. Without this tie the lens data are vacuous: `DG` is free data in
`IsUnitShellGeodesic3D`, and a fake `DG` makes every `g₁`-chord a unit `G`-geodesic. -/
def IsDerivField (G : Form3D) (DG : DForm3D) : Prop :=
  ∀ x a b : 𝔼, HasFDerivAt (fun y => G y a b) (DG x a b) x

/-- `G` is symmetric at every point (needed: the geodesic equation of a non-symmetric form is not
invariant under a change of coordinates). -/
def IsSymmForm (G : Form3D) : Prop := ∀ x a b : 𝔼, G x a b = G x b a

/-- Full lens data in the BALL for the `g₁` shell chords: for every unit `g₁`-geodesic of the
shell `r₀ ≤ ‖z‖ ≤ R` between two points of `S_R`, a unit `G`-geodesic of the closed ball
`‖z‖ ≤ R` (not necessarily of the shell: a layer map may move core points into the shell) with
the same endpoints, the same EUCLIDEAN end velocities and the same time. Stronger than the
lens relation of Stefanov–Uhlmann–Vasy (defined modulo maps fixing `∂M` pointwise); it is
stated AFTER the first gauge `ψ₀`, which is where it can hold. -/
def SameBallLensData (g₁ G : Form3D) (Dg₁ DG : DForm3D) (r₀ R : ℝ) : Prop :=
  ∀ (γ γ' γ'' : ℝ → 𝔼) (T : ℝ), IsUnitShellGeodesic3D g₁ Dg₁ γ γ' γ'' r₀ R T →
    ‖γ (-T)‖ = R → ‖γ T‖ = R →
    ∃ η η' η'' : ℝ → 𝔼, IsUnitShellGeodesic3D G DG η η' η'' 0 R T ∧
      γ (-T) = η (-T) ∧ γ' (-T) = η' (-T) ∧ γ T = η T ∧ γ' T = η' T

/-- The admissible class carried through the loop: smooth, symmetric, class bounds, EQUAL TO
`g₁` OUTSIDE the ball (so all jets agree at `S_R` from outside), and full lens data in the ball
for its true derivative field. -/
def Admissible (g₁ : Form3D) (Dg₁ : DForm3D) (r₀ R : ℝ) (Bounds : Form3D → Prop) :
    Set Form3D :=
  {G | ContDiff ℝ ∞ G ∧ IsSymmForm G ∧ Bounds G ∧ (∀ z : 𝔼, R ≤ ‖z‖ → G z = g₁ z) ∧
    ∃ DG : DForm3D, IsDerivField G DG ∧ SameBallLensData g₁ G Dg₁ DG r₀ R}

/-- `g` is a Riemannian metric on the closed ball `‖z‖ ≤ R`: symmetric and positive definite
there. (Without it the convexity condition can hold vacuously where `g` degenerates.) -/
def IsMetricOnBall (g : Form3D) (R : ℝ) : Prop :=
  IsSymmForm g ∧ ∀ z : 𝔼, ‖z‖ ≤ R → ∀ v : 𝔼, v ≠ 0 → 0 < g z v v

/-- **`S_R` is strictly convex for `g`** (Stefanov–Uhlmann–Vasy assume it "with respect to each
of the two metrics"; here it is a hypothesis on `g₂`). At every `z ∈ S_R` and unit tangent `v`,
every geodesic acceleration `a` (`g z a w + K_g(z, v) w = 0` for all `w`, the geodesic equation of
`IsUnitShellGeodesic3D`) gives `½ d²/dt² ‖η‖² = ‖v‖² + ⟪z, a⟫ > 0`: tangent geodesics leave the
ball to second order. The Euclidean metric satisfies it (test control `euclid_convex`). -/
def BoundaryStrictlyConvex (g : Form3D) (Dg : DForm3D) (R : ℝ) : Prop :=
  ∀ z v a : 𝔼, ‖z‖ = R → inner ℝ z v = 0 → g z v v = 1 →
    (∀ w, g z a w + koszulForm Dg z v w = 0) → 0 < ‖v‖ ^ 2 + inner ℝ z a

/-- `DG` is the true derivative field of `G` at the points of `s` (the carried metric of variant B
is smooth only near the shell, see `carried`). -/
def IsDerivFieldOn (G : Form3D) (DG : DForm3D) (s : Set 𝔼) : Prop :=
  ∀ x ∈ s, ∀ a b : 𝔼, HasFDerivAt (fun y => G y a b) (DG x a b) x

/-- Lens data on a COLLAR (RULING 12, rung `L-B5`): for every unit `g₁`-geodesic of `a ≤ ‖z‖ ≤ R`
between two points of `S_R`, a unit `G`-geodesic of the shell `σ ≤ ‖z‖ ≤ R` (where the carried
metric is defined) with the same ends, the same Euclidean end velocities and the same time. -/
def CollarLensData (g₁ G : Form3D) (Dg₁ DG : DForm3D) (a σ R : ℝ) : Prop :=
  ∀ (γ γ' γ'' : ℝ → 𝔼) (T : ℝ), IsUnitShellGeodesic3D g₁ Dg₁ γ γ' γ'' a R T →
    ‖γ (-T)‖ = R → ‖γ T‖ = R →
    ∃ η η' η'' : ℝ → 𝔼, IsUnitShellGeodesic3D G DG η η' η'' σ R T ∧
      γ (-T) = η (-T) ∧ γ' (-T) = η' (-T) ∧ γ T = η T ∧ γ' T = η' T

/-- **Foliation convexity** of the known metric (RULING 7): every sphere `S_τ`, `τ ∈ [r₀, R]`,
`τ > 0`, is strictly convex for `g` with ONE margin `κ > 0`, in the form of
`BoundaryStrictlyConvex`: `½ d²/dt² ‖η‖² = ‖v‖² + ⟪z, a⟫ ≥ κ` for unit tangent geodesics. -/
def FoliationConvex (g : Form3D) (Dg : DForm3D) (r₀ R : ℝ) : Prop :=
  ∃ κ : ℝ, 0 < κ ∧ ∀ τ ∈ Icc r₀ R, 0 < τ → ∀ z v a : 𝔼, ‖z‖ = τ → inner ℝ z v = 0 →
    g z v v = 1 → (∀ w, g z a w + koszulForm Dg z v w = 0) → κ ≤ ‖v‖ ^ 2 + inner ℝ z a

/-- The hypotheses of the end theorem, for ONE pair `(g₁, g₂)` (RULING 6). -/
structure PairHyp (g₁ : Form3D) (Dg₁ : DForm3D) (g₂ : Form3D) (Dg₂ : DForm3D) (r₀ R : ℝ) :
    Prop where
  /-- RULING 29: the inner radius is positive (the whole shell; the origin is out of scope). -/
  pos : 0 < r₀
  /-- RULING 36: a true shell. At `r₀ = R` the lens data are vacuous and `boundary_gauge` is false
  (`g₂ = 2 g₁`, test file `no_goodFirstGauge_double`). -/
  lt : r₀ < R
  smooth₁ : ContDiff ℝ ∞ g₁
  metric₁ : IsMetricOnBall g₁ R
  convex₁ : BoundaryStrictlyConvex g₁ Dg₁ R
  deriv₁ : IsDerivField g₁ Dg₁
  /-- RULING 7: every level sphere is strictly convex for the known metric. -/
  foliation₁ : FoliationConvex g₁ Dg₁ r₀ R
  smooth₂ : ContDiff ℝ ∞ g₂
  metric₂ : IsMetricOnBall g₂ R
  convex₂ : BoundaryStrictlyConvex g₂ Dg₂ R
  deriv₂ : IsDerivField g₂ Dg₂
  /-- The data: travel data on the shell chords (covector form). -/
  lens : SameLensRelation g₁ g₂ Dg₁ Dg₂ r₀ R

theorem PairHyp.nonneg {g₁ g₂ : Form3D} {Dg₁ Dg₂ : DForm3D} {r₀ R : ℝ}
    (H : PairHyp g₁ Dg₁ g₂ Dg₂ r₀ R) : 0 ≤ r₀ := H.pos.le

theorem PairHyp.le {g₁ g₂ : Form3D} {Dg₁ Dg₂ : DForm3D} {r₀ R : ℝ}
    (H : PairHyp g₁ Dg₁ g₂ Dg₂ r₀ R) : r₀ ≤ R := by linarith [H.lt]

/-- **A level map of variant B (RULING 12):** an EMBEDDING of an open neighbourhood of the closed
shell `σ ≤ ‖z‖ ≤ R` (smooth, injective, with injective derivative) mapping its ball side into the
closed ball. Not a diffeomorphism of the ball: extending a collar embedding to the inner ball is
isotopy-extension topology, and the end theorem only concerns the shell. -/
structure ShellEmbedding (σ R : ℝ) where
  /-- The map. -/
  toFun : 𝔼 → 𝔼
  /-- An open set containing the closed shell, where the map is an embedding. -/
  source : Set 𝔼
  isOpen_source : IsOpen source
  shell_subset : outerShell3D σ R ⊆ source
  contDiffOn : ContDiffOn ℝ ∞ toFun source
  injOn : InjOn toFun source
  fderiv_injective : ∀ z ∈ source, Function.Injective (fderiv ℝ toFun z)
  mapsTo_ball : ∀ z ∈ source, ‖z‖ ≤ R → ‖toFun z‖ ≤ R

namespace ShellEmbedding

variable {σ R : ℝ}

theorem differentiableAt (Ψ : ShellEmbedding σ R) {z : 𝔼} (hz : z ∈ Ψ.source) :
    DifferentiableAt ℝ Ψ.toFun z :=
  (Ψ.contDiffOn.contDiffAt (Ψ.isOpen_source.mem_nhds hz)).differentiableAt (by simp)

/-- The identity (only used as a default value). -/
def id (σ R : ℝ) : ShellEmbedding σ R where
  toFun := fun z => z
  source := univ
  isOpen_source := isOpen_univ
  shell_subset := subset_univ _
  contDiffOn := contDiffOn_id
  injOn := injOn_id _
  fderiv_injective := fun _ _ => by
    rw [show (fun z : 𝔼 => z) = _root_.id from rfl, fderiv_id]; exact fun _ _ h => h
  mapsTo_ball := fun _ _ h => h

/-- The same map, seen at a higher level `σ ≤ σ'`. -/
def mono (Ψ : ShellEmbedding σ R) {σ' : ℝ} (h : σ ≤ σ') : ShellEmbedding σ' R where
  toFun := Ψ.toFun
  source := Ψ.source
  isOpen_source := Ψ.isOpen_source
  shell_subset := fun _ hz => Ψ.shell_subset ⟨h.trans hz.1, hz.2⟩
  contDiffOn := Ψ.contDiffOn
  injOn := Ψ.injOn
  fderiv_injective := Ψ.fderiv_injective
  mapsTo_ball := Ψ.mapsTo_ball

/-- A layer map `ψ` fixing `‖z‖ ≥ τ` has injective derivative everywhere. -/
theorem _root_.MathlibExt.Analysis.Scattering.NonlinearLayerStripping3D.LayerDiffeo.fderiv_injective
    {τ : ℝ} (ψ : LayerDiffeo 𝔼 ∞ τ) (z : 𝔼) :
    Function.Injective (fderiv ℝ ψ.toHomeomorph z) := by
  have hn : (1 : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤)
  have h1 : DifferentiableAt ℝ ψ.toHomeomorph z := ψ.differentiable hn z
  have h2 : DifferentiableAt ℝ ψ.toHomeomorph.symm (ψ.toHomeomorph z) :=
    (ψ.contDiff_symm.differentiable (by simp)) _
  have hc := fderiv_comp z h2 h1
  have hid : (ψ.toHomeomorph.symm ∘ ψ.toHomeomorph) = _root_.id :=
    funext fun x => ψ.toHomeomorph.symm_apply_apply x
  rw [hid, fderiv_id] at hc
  intro u v huv
  have hu := congrArg (fun L : 𝔼 →L[ℝ] 𝔼 => L u) hc
  have hv := congrArg (fun L : 𝔼 →L[ℝ] 𝔼 => L v) hc
  simp only [ContinuousLinearMap.id_apply, ContinuousLinearMap.coe_comp,
    Function.comp_apply] at hu hv
  rw [hu, hv, huv]

/-- First the layer map `ψ` (fixing `‖z‖ ≥ τ`), then the level map `Ψ`; a level map at any
`σ` whose shell `ψ` maps into the source of `Ψ`. -/
def comp {τ : ℝ} (Ψ : ShellEmbedding τ R) (ψ : LayerDiffeo 𝔼 ∞ τ) (hτR : τ ≤ R) {σ' : ℝ}
    (h : ∀ z ∈ outerShell3D σ' R, ψ.toHomeomorph z ∈ Ψ.source) : ShellEmbedding σ' R where
  toFun := Ψ.toFun ∘ ψ.toHomeomorph
  source := ψ.toHomeomorph ⁻¹' Ψ.source
  isOpen_source := Ψ.isOpen_source.preimage ψ.toHomeomorph.continuous
  shell_subset := h
  contDiffOn := Ψ.contDiffOn.comp ψ.contDiff.contDiffOn fun _ hz => hz
  injOn := fun _ hx _ hy hxy => ψ.toHomeomorph.injective (Ψ.injOn hx hy hxy)
  fderiv_injective := fun z hz => by
    have hn : (1 : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤)
    rw [fderiv_comp z (Ψ.differentiableAt hz) (ψ.differentiable hn z),
      ContinuousLinearMap.coe_comp]
    exact (Ψ.fderiv_injective _ hz).comp (ψ.fderiv_injective z)
  mapsTo_ball := fun z hz hzR => by
    refine Ψ.mapsTo_ball _ hz ?_
    rcases le_or_gt τ ‖z‖ with h' | h'
    · rw [ψ.fix z h']; exact hzR
    · exact ((ψ.norm_le_iff z).2 h'.le).trans hτR

/-- On `‖z‖ ≥ τ` (ball side) the composite has the value and the derivative of `Ψ`. -/
theorem comp_eq {τ : ℝ} (hτ : 0 < τ) (Ψ : ShellEmbedding τ R) (ψ : LayerDiffeo 𝔼 ∞ τ)
    (hτR : τ ≤ R) {σ' : ℝ} (h : ∀ z ∈ outerShell3D σ' R, ψ.toHomeomorph z ∈ Ψ.source) {z : 𝔼}
    (hz : τ ≤ ‖z‖) (hzR : ‖z‖ ≤ R) :
    (Ψ.comp ψ hτR h).toFun z = Ψ.toFun z ∧
      fderiv ℝ (Ψ.comp ψ hτR h).toFun z = fderiv ℝ Ψ.toFun z := by
  have hn : (1 : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤)
  have hfix := ψ.fix z hz
  have hd := fderiv_eq_id_of_fix hn ψ.contDiff hτ ψ.fix hz
  have hzs : ψ.toHomeomorph z ∈ Ψ.source := by rw [hfix]; exact Ψ.shell_subset ⟨hz, hzR⟩
  refine ⟨by simp [comp, hfix], ?_⟩
  change fderiv ℝ (Ψ.toFun ∘ ψ.toHomeomorph) z = _
  rw [fderiv_comp z (Ψ.differentiableAt hzs) (ψ.differentiable hn z), hd, hfix]
  rfl

end ShellEmbedding

open Classical in
/-- **The carried metric** of a level map (RULINGS 11-12): `Ψ^* g₂` on the ball side of the
source of `Ψ`, `g₁` elsewhere. Glued, not the plain pullback: `Ψ^* g₂ ≠ g₁` outside the ball. -/
def carried (g₁ g₂ : Form3D) {σ R : ℝ} (Ψ : ShellEmbedding σ R) : Form3D :=
  fun z => if z ∈ Ψ.source ∧ ‖z‖ ≤ R then pull Ψ.toFun g₂ z else g₁ z

/-- Outside the ball the carried metric is `g₁` (not `Ψ^* g₂`, which differs from `g₁` there). -/
theorem carried_eq_of_lt {g₁ g₂ : Form3D} {σ R : ℝ} (Ψ : ShellEmbedding σ R) {z : 𝔼}
    (hz : R < ‖z‖) : carried g₁ g₂ Ψ z = g₁ z := by
  simp [carried, not_le.2 hz]

/-- On the ball side of the source the carried metric is `Ψ^* g₂`. -/
theorem carried_eq_pull {g₁ g₂ : Form3D} {σ R : ℝ} (Ψ : ShellEmbedding σ R) {z : 𝔼}
    (hz : z ∈ Ψ.source) (hzR : ‖z‖ ≤ R) : carried g₁ g₂ Ψ z = pull Ψ.toFun g₂ z := by
  simp [carried, hz, hzR]

/-- The first gauge from boundary determination is usable (RULING 34: a COLLAR map, an embedding
`ψ₀ : ShellEmbedding R R` of a neighbourhood of `S_R`, no ball extension): `ψ₀` fixes `S_R`
pointwise, the carried metric (`ψ₀^* g₂` on the ball side of the source, `g₁` elsewhere) is smooth
on an open `V ⊇ S_R` (the shape of `IsLevelMap`'s third clause), and `ψ₀^* g₂ = g₁` on `S_R`. -/
def GoodFirstGauge (g₁ g₂ : Form3D) {R : ℝ} (ψ₀ : ShellEmbedding R R) : Prop :=
  (∀ z : 𝔼, ‖z‖ = R → ψ₀.toFun z = z) ∧
    (∃ V : Set 𝔼, IsOpen V ∧ Metric.sphere (0 : 𝔼) R ⊆ V ∧ ContDiffOn ℝ ∞ (carried g₁ g₂ ψ₀) V) ∧
    ∀ z : 𝔼, ‖z‖ = R → pull ψ₀.toFun g₂ z = g₁ z

/-- `Ψ` is a level map AT LEVEL `τ` for the first gauge `ψ₀`: same value and derivative as `ψ₀`
on `S_R` (RULING 8: layer maps fix `‖z‖ ≥ τ`, so this is kept for free), `Ψ^* g₂ = g₁` on the
shell `τ ≤ ‖z‖ ≤ R`, and the carried metric is smooth on a neighbourhood of `S_R` (REVIEW_1749
B1: the 1-jet of `Ψ` on `S_R` does not make the glue smooth at `S_R`; kept by `comp` and `mono`). -/
def IsLevelMap (g₁ g₂ : Form3D) {R σ : ℝ} (ψ₀ : ShellEmbedding R R) (τ : ℝ)
    (Ψ : ShellEmbedding σ R) : Prop :=
  (∀ z : 𝔼, ‖z‖ = R → Ψ.toFun z = ψ₀.toFun z ∧ fderiv ℝ Ψ.toFun z = fderiv ℝ ψ₀.toFun z) ∧
    (∀ z ∈ outerShell3D τ R, pull Ψ.toFun g₂ z = g₁ z) ∧
    ∃ V : Set 𝔼, IsOpen V ∧ Metric.sphere (0 : 𝔼) R ⊆ V ∧ ContDiffOn ℝ ∞ (carried g₁ g₂ Ψ) V

/-- **BR-NL-1's chord identity** (REVIEW_1749 J1: a definition, no longer a free field): the
conclusion of `nonlinear_chord_identity_near` (#1721, `MetricChordFlowOfMetric3D`) for the pair
`(g₁, G)`. There is a flow package for the pair on the shell `σ ≤ ‖z‖ ≤ R` such that on every
unit `g₁`-chord of `a ≤ ‖z‖ ≤ R` with both ends on `S_R` the integrand `suIntegrand F γ γ' T`
of #1721 (`NonlinearPseudoLin3D`, written out here because #1721 is not on this branch)
integrates to zero. At `a = σ` this is #1721's conclusion verbatim, with `r₀ := σ`.
The package also has SPEED MARGINS (REVIEW_1787_SECOND W2, REVIEW_1787_W2MARGIN M2): every `v`
with `g₁ x v v ≤ 4` on the shell has `‖v‖ ≤ F.V`, and so has every `w` at a shell point whose
`G`-speed is at most that of a `g₁`-unit vector, on the shell widened to `R + ρ₀` (what
conservation of `G`-speed along the flow needs, W3); so the accelerations are the true ones along the trajectories the weight `DΦ₂` follows. And (P1) both
accelerations are the true `g₁`-spray just past `S_R`, on `R < ‖x‖ ≤ R + ρ₀`, where `G = g₁`.
(W4, REVIEW_1787_SECOND) The weight is SMOOTH: `(p, τ) ↦ F.DΦ₂ p τ` is `C^∞` (every finite order)
on all launch data and all times `τ ≥ 0`, `τ = 0` included. Both routes of `weighted_injectivity`
need this regularity (SUV's weighted X-ray step, and C^k bounds of the weight); it is route-free. -/
def ChordIdentity (g₁ : Form3D) (Dg₁ : DForm3D) (G : Form3D) (DG : DForm3D) (σ a R : ℝ) :
    Prop :=
  ∃ F : ConformalChordFlow g₁ G Dg₁ DG σ R,
    (∀ x ∈ outerShell3D σ R, ∀ v : 𝔼, g₁ x v v ≤ 4 → ‖v‖ ≤ F.V) ∧
    (∃ ρ₀ > 0,
      (∀ x ∈ outerShell3D σ R, ∀ y ∈ outerShell3D σ (R + ρ₀), ∀ v w : 𝔼, g₁ x v v = 1 →
        G y w w ≤ G x v v → ‖w‖ ≤ F.V) ∧
      ∀ x ∈ outerShell3D σ (R + ρ₀), R < ‖x‖ → ∀ v : 𝔼, ‖v‖ ≤ F.V → ∀ w : 𝔼,
        g₁ x (F.a₁ x v) w + koszulForm Dg₁ x v w = 0 ∧
          g₁ x (F.a₂ x v) w + koszulForm Dg₁ x v w = 0) ∧
    ContDiffOn ℝ ∞ (fun q : (𝔼 × 𝔼) × ℝ => F.DΦ₂ q.1 q.2) (univ ×ˢ Ici 0) ∧
    ∀ (γ γ' γ'' : ℝ → 𝔼) (T : ℝ), IsUnitShellGeodesic3D g₁ Dg₁ γ γ' γ'' a R T →
      ‖γ (-T)‖ = R → ‖γ T‖ = R →
      ∫ s in (0 : ℝ)..2 * T, F.DΦ₂ (γ (s - T), γ' (s - T)) (2 * T - s)
        (0, F.a₂ (γ (s - T)) (γ' (s - T)) - F.a₁ (γ (s - T)) (γ' (s - T))) = 0

/-- **A level map keeps the open ball side strictly inside** (RULING 27's fourth clause, derived
rather than assumed): a point of the source with `‖z‖ < R` is mapped to `‖Ψ z‖ < R`. If
`‖Ψ z‖ = R`, then `w = Ψ z ∈ S_R` has `Ψ w = ψ₀ w = w = Ψ z` (`ψ₀` fixes `S_R`), so `z = w` by
injectivity on the source, contradicting `‖z‖ < R`. -/
theorem IsLevelMap.norm_lt {g₁ g₂ : Form3D} {R σ τ : ℝ} {ψ₀ : ShellEmbedding R R}
    (hψ₀ : ∀ y : 𝔼, ‖y‖ = R → ψ₀.toFun y = y)
    {Ψ : ShellEmbedding σ R} (hL : IsLevelMap g₁ g₂ ψ₀ τ Ψ) (hσR : σ ≤ R) {z : 𝔼}
    (hz : z ∈ Ψ.source) (hzR : ‖z‖ < R) : ‖Ψ.toFun z‖ < R := by
  refine lt_of_le_of_ne (Ψ.mapsTo_ball z hz hzR.le) fun hw => ?_
  have hws : Ψ.toFun z ∈ Ψ.source := Ψ.shell_subset ⟨by rw [hw]; exact hσR, hw.le⟩
  have hfix : Ψ.toFun (Ψ.toFun z) = Ψ.toFun z := by
    rw [(hL.1 _ hw).1, hψ₀ _ hw]
  have := Ψ.injOn hws hz hfix
  rw [this] at hw
  exact hzR.ne hw

/-- The pieces of the end theorem that are not yet in the library, for ONE pair `(g₁, g₂)`
(RULING 6) on the shell `r₀ ≤ ‖z‖ ≤ R`, loop of variant B (RULINGS 7, 8, 12). Every constant
(collar widths, depths) is chosen per field call, after `g₂` and after the level map: nothing is
uniform over the loop. -/
structure NonlinearRigidityInputs (g₁ : Form3D) (Dg₁ : DForm3D) (g₂ : Form3D) (Dg₂ : DForm3D)
    (r₀ R : ℝ) where
  /-- (A) FIRST GAUGE = boundary determination from lens data (A1, A1b jets, A1c glue). -/
  boundary_gauge : PairHyp g₁ Dg₁ g₂ Dg₂ r₀ R →
    ∃ ψ₀ : ShellEmbedding R R, GoodFirstGauge g₁ g₂ ψ₀
  /-- (B) GAUGE, BR-NL-2 part 3 per pair (RULING 11: round spheres, `#1733`): at a level `τ`, a
  layer map `ψ` fixing `‖z‖ ≥ τ`, mapping the collar into the source of `Ψ`, putting the carried
  metric of `Ψ ∘ ψ` in the `g₁`-normal gauge on `τ - c/2 ≤ ‖z‖ ≤ τ`. -/
  gauge : PairHyp g₁ Dg₁ g₂ Dg₂ r₀ R → ∀ ψ₀ : ShellEmbedding R R, GoodFirstGauge g₁ g₂ ψ₀ →
    ∀ τ (hτ : τ ∈ Ioc r₀ R) (Ψ : ShellEmbedding τ R), IsLevelMap g₁ g₂ ψ₀ τ Ψ →
    ∃ c > 0, ∃ ψ : LayerDiffeo 𝔼 ∞ τ,
      ∃ h : (∀ z ∈ outerShell3D (τ - c) R, ψ.toHomeomorph z ∈ Ψ.source),
        NormalGauged g₁ (carried g₁ g₂ (Ψ.comp ψ hτ.2 h)) (normalField g₁ τ) τ c
  /-- (L5) COLLAR LENS DATA (`L-B5`, RULING 12): a level map at `τ` defined on a neighbourhood of
  `[σ, R]`, `σ < τ`, has lens data for its carried metric on the chords of a collar
  `[max r₀ (τ - c), R]` with `σ ≤ τ - c` (the matched `g₂`-geodesic is `Ψ ∘ θ`). MISSING. -/
  collar_lens : PairHyp g₁ Dg₁ g₂ Dg₂ r₀ R → ∀ ψ₀ : ShellEmbedding R R, GoodFirstGauge g₁ g₂ ψ₀ →
    ∀ τ ∈ Ioc r₀ R, ∀ σ < τ, ∀ Ψ : ShellEmbedding σ R, IsLevelMap g₁ g₂ ψ₀ τ Ψ →
    ∃ c > 0, σ ≤ τ - c ∧ ∃ DG : DForm3D, IsDerivFieldOn (carried g₁ g₂ Ψ) DG (outerShell3D σ R) ∧
      CollarLensData g₁ (carried g₁ g₂ Ψ) Dg₁ DG (max r₀ (τ - c)) σ R
  /-- (C) IDENTITY, BR-NL-1 shell version, on the chords of `[a, R]`. MISSING (R2 wiring). -/
  identity : PairHyp g₁ Dg₁ g₂ Dg₂ r₀ R → ∀ ψ₀ : ShellEmbedding R R, GoodFirstGauge g₁ g₂ ψ₀ →
    ∀ τ ∈ Ioc r₀ R, ∀ σ a : ℝ, σ ≤ a → ∀ Ψ : ShellEmbedding σ R, IsLevelMap g₁ g₂ ψ₀ τ Ψ →
    ∀ DG : DForm3D, IsDerivFieldOn (carried g₁ g₂ Ψ) DG (outerShell3D σ R) →
    CollarLensData g₁ (carried g₁ g₂ Ψ) Dg₁ DG a σ R →
      ChordIdentity g₁ Dg₁ (carried g₁ g₂ Ψ) DG σ a R
  /-- (W) WEIGHTED NORMAL-GAUGE LOCAL INJECTIVITY (SUV 2021 Thm 6.2 + 6.4 + §7.3), per metric:
  the depth `δ` depends on the carried metric. MISSING, large. -/
  weighted_injectivity : PairHyp g₁ Dg₁ g₂ Dg₂ r₀ R → ∀ ψ₀ : ShellEmbedding R R,
    GoodFirstGauge g₁ g₂ ψ₀ → ∀ τ ∈ Ioc r₀ R, ∀ c > 0, ∀ σ a : ℝ, σ ≤ a → a < τ →
    ∀ Ψ : ShellEmbedding σ R, IsLevelMap g₁ g₂ ψ₀ τ Ψ →
    ∀ DG : DForm3D, IsDerivFieldOn (carried g₁ g₂ Ψ) DG (outerShell3D σ R) →
    NormalGauged g₁ (carried g₁ g₂ Ψ) (normalField g₁ τ) τ c →
    ChordIdentity g₁ Dg₁ (carried g₁ g₂ Ψ) DG σ a R →
    ∃ δ > 0, ∀ z ∈ outerShell3D (max a (τ - δ)) τ, carried g₁ g₂ Ψ z = g₁ z
  /-- (G1) UNIQUENESS (`L-B2`, RULING 8): two level maps at `τ` agree, with their derivatives,
  on the shell `[τ, R]`. MISSING. -/
  uniqueness : PairHyp g₁ Dg₁ g₂ Dg₂ r₀ R → ∀ ψ₀ : ShellEmbedding R R, GoodFirstGauge g₁ g₂ ψ₀ →
    ∀ τ ∈ Icc r₀ R, ∀ Ψ Ψ' : ShellEmbedding τ R, IsLevelMap g₁ g₂ ψ₀ τ Ψ →
    IsLevelMap g₁ g₂ ψ₀ τ Ψ' → ∀ z ∈ outerShell3D τ R,
      Ψ.toFun z = Ψ'.toFun z ∧ fderiv ℝ Ψ.toFun z = fderiv ℝ Ψ'.toFun z
  /-- (G2′) CLOSEDNESS + INJECTIVITY (`L-B1` jets + `L-B3`): a coherent family of level maps at
  every level of `(τ, R]` gives a level map at `τ` (injective there by foliation convexity of
  `S_τ`). MISSING. -/
  closed_limit : PairHyp g₁ Dg₁ g₂ Dg₂ r₀ R → ∀ ψ₀ : ShellEmbedding R R,
    GoodFirstGauge g₁ g₂ ψ₀ → ∀ τ ∈ Ico r₀ R, ∀ Φ : (σ : ℝ) → ShellEmbedding σ R,
    (∀ σ ∈ Ioc τ R, IsLevelMap g₁ g₂ ψ₀ σ (Φ σ)) →
    (∀ σ ∈ Ioc τ R, ∀ σ' ∈ Ioc τ R, σ ≤ σ' → ∀ z ∈ outerShell3D σ' R,
      (Φ σ).toFun z = (Φ σ').toFun z ∧ fderiv ℝ (Φ σ).toFun z = fderiv ℝ (Φ σ').toFun z) →
    ∃ Ψ : ShellEmbedding τ R, IsLevelMap g₁ g₂ ψ₀ τ Ψ

/-- The pullback of a metric smooth on `V` by a smooth map sending `W` into `V` is smooth on `W`. -/
theorem contDiffOn_pull {ψ : 𝔼 → 𝔼} (hψ : ContDiff ℝ ∞ ψ) {G : Form3D} {V W : Set 𝔼}
    (hG : ContDiffOn ℝ ∞ G V) (hW : MapsTo ψ W V) : ContDiffOn ℝ ∞ (pull ψ G) W := by
  have hD : ContDiff ℝ ∞ (fderiv ℝ ψ) := hψ.fderiv_right (by simp)
  have h1 : ContDiffOn ℝ ∞ (fun z => (G (ψ z)).comp (fderiv ℝ ψ z)) W :=
    (hG.comp hψ.contDiffOn hW).clm_comp hD.contDiffOn
  have L1 : ContDiff ℝ ∞ (ContinuousLinearMap.flipₗᵢ ℝ 𝔼 𝔼 ℝ) := LinearIsometryEquiv.contDiff _
  have h2 : ContDiffOn ℝ ∞ (fun z => ((G (ψ z)).comp (fderiv ℝ ψ z)).flip) W :=
    (L1.comp_contDiffOn h1).congr fun z _ => rfl
  have h3 : ContDiffOn ℝ ∞ (fun z => ((G (ψ z)).comp (fderiv ℝ ψ z)).flip.comp (fderiv ℝ ψ z)) W :=
    h2.clm_comp hD.contDiffOn
  exact (L1.comp_contDiffOn h3).congr fun z _ => rfl

/-- Near `‖z‖ ≥ τ` side, the carried metric of `Ψ ∘ ψ` is the pullback by `ψ` of that of `Ψ`. -/
theorem carried_comp_eq {g₁ g₂ : Form3D} {R τ : ℝ} (hτ : 0 < τ) (Ψ : ShellEmbedding τ R)
    (ψ : LayerDiffeo 𝔼 ∞ τ) (hτR : τ ≤ R) {σ' : ℝ}
    (h : ∀ z ∈ outerShell3D σ' R, ψ.toHomeomorph z ∈ Ψ.source) {z : 𝔼}
    (hz : ψ.toHomeomorph z ∈ Ψ.source) :
    carried g₁ g₂ (Ψ.comp ψ hτR h) z = pull ψ.toHomeomorph (carried g₁ g₂ Ψ) z := by
  have hn : (1 : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤)
  rcases le_or_gt ‖z‖ R with hzR | hzR
  · have hψR : ‖ψ.toHomeomorph z‖ ≤ R := by
      rcases le_or_gt τ ‖z‖ with h' | h'
      · rw [ψ.fix z h']; exact hzR
      · exact ((ψ.norm_le_iff z).2 h'.le).trans hτR
    have hc : z ∈ (Ψ.comp ψ hτR h).source := hz
    rw [carried_eq_pull _ hc hzR]
    ext u w
    simp only [pull_apply, carried, hz, hψR, and_self, ↓reduceIte]
    change g₂ ((Ψ.toFun ∘ ψ.toHomeomorph) z) (fderiv ℝ (Ψ.toFun ∘ ψ.toHomeomorph) z u)
      (fderiv ℝ (Ψ.toFun ∘ ψ.toHomeomorph) z w) = _
    rw [fderiv_comp z (Ψ.differentiableAt hz) (ψ.differentiable hn z)]
    rfl
  · have hfix := ψ.fix z (hτR.trans hzR.le)
    have hd := fderiv_eq_id_of_fix hn ψ.contDiff hτ ψ.fix (hτR.trans hzR.le)
    rw [carried_eq_of_lt _ hzR]
    ext u w
    simp only [pull_apply, hfix, hd, ContinuousLinearMap.id_apply, carried_eq_of_lt _ hzR]

/-- A composite with a layer map is still a level map at `τ`. -/
theorem isLevelMap_comp {g₁ g₂ : Form3D} {R τ : ℝ} {ψ₀ : ShellEmbedding R R} (hτ : 0 < τ)
    (Ψ : ShellEmbedding τ R) (hΨ : IsLevelMap g₁ g₂ ψ₀ τ Ψ) (ψ : LayerDiffeo 𝔼 ∞ τ)
    (hτR : τ ≤ R) {σ' : ℝ} (h : ∀ z ∈ outerShell3D σ' R, ψ.toHomeomorph z ∈ Ψ.source) :
    IsLevelMap g₁ g₂ ψ₀ τ (Ψ.comp ψ hτR h) := by
  refine ⟨fun z hz => ?_, fun z hz => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := Ψ.comp_eq hτ ψ hτR h (hz ▸ hτR) hz.le
    rw [h1, h2]; exact hΨ.1 z hz
  · obtain ⟨h1, h2⟩ := Ψ.comp_eq hτ ψ hτR h hz.1 hz.2
    rw [← hΨ.2.1 z hz]
    ext u w
    simp only [pull_apply, h1, h2]
  · obtain ⟨V, hV, hSV, hGV⟩ := hΨ.2.2
    refine ⟨ψ.toHomeomorph ⁻¹' (V ∩ Ψ.source),
      (hV.inter Ψ.isOpen_source).preimage ψ.toHomeomorph.continuous, fun z hz => ?_, ?_⟩
    · have hzR : ‖z‖ = R := by simpa using hz
      simp only [mem_preimage, ψ.fix z (hzR ▸ hτR)]
      exact ⟨hSV hz, Ψ.shell_subset ⟨hzR ▸ hτR, hzR.le⟩⟩
    · exact (contDiffOn_pull ψ.contDiff (hGV.mono inter_subset_left) fun z hz => hz).congr
        fun z hz => carried_comp_eq hτ Ψ ψ hτR h hz.2

/-- **Nonlinear lens rigidity of the outer shell, from the named inputs (variant B loop).** For one
pair of smooth metrics `g₁, g₂` on the closed ball with `S_R` strictly convex for both, every level
sphere strictly convex for `g₁`, and the same lens relation on the shell chords (travel data):
there is an EMBEDDING `Ψ` of a neighbourhood of the shell `r₀ ≤ ‖z‖ ≤ R` (ball side into the
ball) fixing `S_R` POINTWISE with `Ψ^* g₂ = g₁` on the shell. Nothing is assumed in the core and
`Ψ` is not claimed to extend to the inner ball (RULING 12). -/
theorem nonlinear_outer_shell_rigidity_of_inputs {g₁ g₂ : Form3D} {Dg₁ Dg₂ : DForm3D} {r₀ R : ℝ}
    (I : NonlinearRigidityInputs g₁ Dg₁ g₂ Dg₂ r₀ R) (H : PairHyp g₁ Dg₁ g₂ Dg₂ r₀ R) :
    ∃ Ψ : ShellEmbedding r₀ R, (∀ z : 𝔼, ‖z‖ = R → Ψ.toFun z = z) ∧
      ∀ z ∈ outerShell3D r₀ R, ∀ u w : 𝔼,
        g₂ (Ψ.toFun z) (fderiv ℝ Ψ.toFun z u) (fderiv ℝ Ψ.toFun z w) = g₁ z u w := by
  classical
  obtain ⟨ψ₀, hψ₀⟩ := I.boundary_gauge H
  set T : Set ℝ := {τ | τ ∈ Icc r₀ R ∧ ∃ Ψ : ShellEmbedding τ R, IsLevelMap g₁ g₂ ψ₀ τ Ψ}
    with hT
  have hR : R ∈ T := by
    exact ⟨⟨H.le, le_rfl⟩, ψ₀, fun _ _ => ⟨rfl, rfl⟩,
      fun z hz => hψ₀.2.2 z (le_antisymm hz.2 hz.1), hψ₀.2.1⟩
  have hopen : ∀ τ ∈ T, r₀ < τ → ∃ δ > 0, ∀ σ ∈ Icc (τ - δ) τ, r₀ ≤ σ → σ ∈ T := by
    rintro τ ⟨hτI, Ψ, hΨ⟩ hr₀τ
    have hτ : τ ∈ Ioc r₀ R := ⟨hr₀τ, hτI.2⟩
    have hτ0 : 0 < τ := H.nonneg.trans_lt hr₀τ
    obtain ⟨c, hc, ψ, h, hNG⟩ := I.gauge H ψ₀ hψ₀ τ hτ Ψ hΨ
    set Ψ' := Ψ.comp ψ hτ.2 h with hΨ'def
    have hΨ' : IsLevelMap g₁ g₂ ψ₀ τ Ψ' := isLevelMap_comp hτ0 Ψ hΨ ψ hτ.2 h
    obtain ⟨c₂, hc₂, hσc₂, DG, hDG, hlens⟩ :=
      I.collar_lens H ψ₀ hψ₀ τ hτ (τ - c) (by linarith) Ψ' hΨ'
    set a := max r₀ (τ - c₂) with ha
    have hσa : τ - c ≤ a := hσc₂.trans (le_max_right _ _)
    have haτ : a < τ := max_lt hr₀τ (by linarith)
    have hCI := I.identity H ψ₀ hψ₀ τ hτ (τ - c) a hσa Ψ' hΨ' DG hDG hlens
    obtain ⟨δ, hδ, hagree⟩ :=
      I.weighted_injectivity H ψ₀ hψ₀ τ hτ c hc (τ - c) a hσa haτ Ψ' hΨ' DG hDG hNG hCI
    refine ⟨min δ c₂, lt_min hδ hc₂, fun σ hσ hr₀σ => ?_⟩
    have hσδ : τ - δ ≤ σ := le_trans (by linarith [min_le_left δ c₂]) hσ.1
    have hσc₂' : τ - c₂ ≤ σ := le_trans (by linarith [min_le_right δ c₂]) hσ.1
    have hcσ : τ - c ≤ σ := (hσc₂.trans (by linarith)).trans hσc₂'
    refine ⟨⟨hr₀σ, hσ.2.trans hτI.2⟩, Ψ'.mono hcσ, hΨ'.1, fun z hz => ?_, hΨ'.2.2⟩
    rcases le_or_gt τ ‖z‖ with hzτ | hzτ
    · exact hΨ'.2.1 z ⟨hzτ, hz.2⟩
    · have hzs : z ∈ Ψ'.source := Ψ'.shell_subset ⟨hcσ.trans hz.1, hz.2⟩
      have hm : max a (τ - δ) ≤ ‖z‖ :=
        max_le (max_le hr₀σ hσc₂' |>.trans hz.1) (hσδ.trans hz.1)
      change pull Ψ'.toFun g₂ z = g₁ z
      rw [← carried_eq_pull Ψ' hzs hz.2]
      exact hagree z ⟨hm, hzτ.le⟩
  have hclosed : ∀ τ ∈ Icc r₀ R, (∀ σ ∈ Ioc τ R, σ ∈ T) → τ ∈ T := by
    intro τ hτI hall
    rcases hτI.2.lt_or_eq with hτR | hτR
    swap
    · rw [hτR]; exact hR
    let Φ : (σ : ℝ) → ShellEmbedding σ R := fun σ =>
      if hσ : σ ∈ T then Classical.choose hσ.2 else ShellEmbedding.id σ R
    have hΦ : ∀ σ ∈ Ioc τ R, IsLevelMap g₁ g₂ ψ₀ σ (Φ σ) := fun σ hσ => by
      have hσT := hall σ hσ
      simp only [Φ, hσT, ↓reduceDIte]
      exact Classical.choose_spec hσT.2
    have hcoh : ∀ σ ∈ Ioc τ R, ∀ σ' ∈ Ioc τ R, σ ≤ σ' → ∀ z ∈ outerShell3D σ' R,
        (Φ σ).toFun z = (Φ σ').toFun z ∧
          fderiv ℝ (Φ σ).toFun z = fderiv ℝ (Φ σ').toFun z := by
      intro σ hσ σ' hσ' hσσ' z hz
      have hm : IsLevelMap g₁ g₂ ψ₀ σ' ((Φ σ).mono hσσ') :=
        ⟨(hΦ σ hσ).1, fun y hy => (hΦ σ hσ).2.1 y ⟨hσσ'.trans hy.1, hy.2⟩, (hΦ σ hσ).2.2⟩
      exact I.uniqueness H ψ₀ hψ₀ σ' ⟨(hτI.1.trans hσ.1.le).trans hσσ', hσ'.2⟩ _ _ hm
        (hΦ σ' hσ') z hz
    obtain ⟨Ψ, hΨ⟩ := I.closed_limit H ψ₀ hψ₀ τ ⟨hτI.1, hτR⟩ Φ hΦ hcoh
    exact ⟨hτI, Ψ, hΨ⟩
  have hr₀T : r₀ ∈ T := continuation_of_open_below H.le hR hopen hclosed ⟨le_rfl, H.le⟩
  obtain ⟨-, Ψ, hΨ⟩ := hr₀T
  refine ⟨Ψ, fun z hz => by rw [(hΨ.1 z hz).1, hψ₀.1 z hz], fun z hz u w => ?_⟩
  have := congrArg (fun F : 𝔼 →L[ℝ] 𝔼 →L[ℝ] ℝ => F u w) (hΨ.2.1 z hz)
  simpa only [pull_apply] using this

end MathlibExt.Analysis.Scattering.NonlinearBoundaryRigiditySkeleton3D
