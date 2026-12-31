/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.NonlinearLayerStripping3D
public import MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D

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
1. `gauge` (BR-NL-2): a smooth `ψ` fixing `‖z‖ ≥ r` puts `ψ^* G` in the `g₁`-NORMAL gauge on
   `r - c/2 ≤ ‖z‖ ≤ r` (normal field `N₁ r` of the inward `g₁`-normal geodesics from `S_r`).
2. `invariance`: `ψ^* G` is still admissible (same lens data as `g₁`, smooth, class bounds).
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

/-- The pieces of the end theorem that are not yet in the library, for a fixed known metric `g₁`
on the shell `r₀ ≤ ‖z‖ ≤ R`. -/
structure NonlinearRigidityInputs (g₁ : Form3D) (Dg₁ : DForm3D) (r₀ R : ℝ) where
  /-- Class bounds used by the local estimate (`C^k` bounds, coercivity, convexity margins).
  Must be invariant under pullback by smooth diffeomorphisms fixing `‖z‖ ≥ r`, see
  `invariance`, and must imply what `gauge` needs: `G` symmetric and coercive on an open set
  containing a closed annulus around each `S_r`. OWNER: weighted_injectivity's thread. -/
  Bounds : Form3D → Prop
  /-- The inward `g₁`-normal field from `S_r` (BR-NL-2's `N1`). -/
  N₁ : ℝ → 𝔼 → 𝔼
  /-- BR-NL-1's chord identity (`nonlinear_chord_identity`) for `G` on every unit `g₁`-chord of
  `r' ≤ ‖z‖ ≤ R` with endpoints on `S_R`, with `G`'s derivative field `DG`. -/
  ChordIdentity : Form3D → DForm3D → ℝ → Prop
  /-- Collar width of the gauge and of the identity. -/
  c : ℝ
  /-- Uniform step depth. -/
  δ : ℝ
  c_pos : 0 < c
  δ_pos : 0 < δ
  /-- The layer gained stays inside the gauged collar `[r - c/2, r]`. -/
  δ_le : δ ≤ c / 2
  /-- `Dg₁` is the true derivative field of `g₁`. -/
  Dg₁_deriv : IsDerivField g₁ Dg₁
  /-- (A) FIRST GAUGE = boundary determination from lens data (Stefanov–Uhlmann 2009,
  Lassas–Sharafutdinov–Uhlmann 2003 for distances): the same lens relation for a smooth `g₂` with
  `S_R` strictly convex gives `ψ₀` fixing `S_R` POINTWISE (boundary normal coordinates of `g₂` after
  those of `g₁`) and a smooth `G₀` equal to `ψ₀^* g₂` in the closed ball and to `g₁` outside
  (smooth by equal `∞`-jets), admissible: its geodesics are `ψ₀⁻¹` of `g₂`'s, so tangential data
  become full Euclidean velocities (`SameBallLensData`).
  MISSING (A1 + its lens part). -/
  boundary_gauge : ContDiff ℝ ∞ g₁ → IsMetricOnBall g₁ R → BoundaryStrictlyConvex g₁ Dg₁ R →
    ∀ g₂ : Form3D, ∀ Dg₂ : DForm3D, ContDiff ℝ ∞ g₂ → IsMetricOnBall g₂ R →
    BoundaryStrictlyConvex g₂ Dg₂ R → IsDerivField g₂ Dg₂ → SameLensRelation g₁ g₂ Dg₁ Dg₂ r₀ R →
    ∃ ψ₀ : SphereGauge 𝔼 ∞ R, ∃ G₀ : Form3D,
      (∀ z : 𝔼, ‖z‖ ≤ R → G₀ z = pull ψ₀.toFun g₂ z) ∧ G₀ ∈ Admissible g₁ Dg₁ r₀ R Bounds
  /-- (B) GAUGE, BR-NL-2 version A, smooth. `G = g₁` on ALL of `‖z‖ ≥ r` (not only on `S_r`),
  so the normal-gauge map glues to the identity smoothly. -/
  gauge : ∀ r ∈ Ioc r₀ R, ∀ G ∈ Admissible g₁ Dg₁ r₀ R Bounds,
    (∀ z : 𝔼, r ≤ ‖z‖ → G z = g₁ z) →
    ∃ ψ : LayerDiffeo 𝔼 ∞ r, NormalGauged g₁ (pull ψ.toHomeomorph G) (N₁ r) r c
  /-- (L) INVARIANCE of smoothness and lens data (BR-NL-4, thread "Prove travel data survives
  coordinate changes"): for `ψ` fixing `‖z‖ ≥ r`, `η` is a unit `(G, DG)` geodesic iff `ψ⁻¹ ∘ η` is
  a unit geodesic of `ψ^* G` with its TRUE derivative field. Convention: `DG x a b d` is the
  derivative of `y ↦ G y a b` at `x` in direction `d`. MISSING. -/
  invariance : ∀ r ∈ Ioc r₀ R, ∀ ψ : LayerDiffeo 𝔼 ∞ r, ∀ G : Form3D, ∀ DG : DForm3D,
    ContDiff ℝ ∞ G → IsSymmForm G → IsDerivField G DG → SameBallLensData g₁ G Dg₁ DG r₀ R →
    ContDiff ℝ ∞ (pull ψ.toHomeomorph G) ∧ ∃ DG' : DForm3D,
      IsDerivField (pull ψ.toHomeomorph G) DG' ∧
        SameBallLensData g₁ (pull ψ.toHomeomorph G) Dg₁ DG' r₀ R
  /-- (L2) INVARIANCE of the class bounds (plan L2: bounds of the canonical normal-gauge
  representative). Separate from (L); owner: weighted_injectivity's design. MISSING. -/
  bounds_invariance : ∀ r ∈ Ioc r₀ R, ∀ ψ : LayerDiffeo 𝔼 ∞ r,
    ∀ G ∈ Admissible g₁ Dg₁ r₀ R Bounds, Bounds (pull ψ.toHomeomorph G)
  /-- (C) IDENTITY, BR-NL-1 (+ its R2: the flow package from smooth metrics), on the chords of
  `max r₀ (r - c) ≤ ‖z‖ ≤ R` (no chord enters the core). -/
  identity : ∀ r ∈ Ioc r₀ R, ∀ G : Form3D, ∀ DG : DForm3D, ContDiff ℝ ∞ G → IsSymmForm G →
    Bounds G → IsDerivField G DG → SameBallLensData g₁ G Dg₁ DG r₀ R →
    ChordIdentity G DG (max r₀ (r - c))
  /-- (W) WEIGHTED NORMAL-GAUGE LOCAL INJECTIVITY (SUV 2021 Thm 6.2 + Thm 6.4 + §7.3; norms in
  `br-nl/w0/W0_NORMS.md`). MISSING, large. -/
  weighted_injectivity : ∀ r ∈ Ioc r₀ R, ∀ G : Form3D, ∀ DG : DForm3D, ContDiff ℝ ∞ G →
    IsSymmForm G → Bounds G → IsDerivField G DG → (∀ z : 𝔼, r ≤ ‖z‖ → G z = g₁ z) →
    NormalGauged g₁ G (N₁ r) r c → ChordIdentity G DG (max r₀ (r - c)) →
    ∀ z ∈ outerShell3D (max r₀ (r - δ)) r, G z = g₁ z

/-- **Nonlinear lens rigidity of the outer shell, from the named inputs.** Smooth `g₁, g₂`, both
metrics on the closed ball (`IsMetricOnBall`) with `S_R` strictly convex for both, with the same
lens relation on the shell chords
(`SameLensRelation`, travel data): there is a smooth map `Ψ`,
injective near the closed ball, mapping it onto itself and fixing the sphere `S_R`
POINTWISE, with `Ψ^* g₂ = g₁` on the shell `r₀ ≤ ‖z‖ ≤ R`. `Ψ` is NOT the identity outside the
ball and need not have derivative `id` on `S_R` (with that requirement the statement is false for
every `g₁`: REVIEW_1722.md, controls in the test file). Nothing is assumed in the core. -/
theorem nonlinear_outer_shell_rigidity_of_inputs {g₁ g₂ : Form3D} {Dg₁ : DForm3D} {r₀ R : ℝ}
    (I : NonlinearRigidityInputs g₁ Dg₁ r₀ R) (hr₀ : 0 ≤ r₀) (hrR : r₀ ≤ R)
    (hg₁ : ContDiff ℝ ∞ g₁) (hmet₁ : IsMetricOnBall g₁ R) (hconv₁ : BoundaryStrictlyConvex g₁ Dg₁ R)
    {Dg₂ : DForm3D} (hg₂ : ContDiff ℝ ∞ g₂) (hmet : IsMetricOnBall g₂ R)
    (hconv : BoundaryStrictlyConvex g₂ Dg₂ R) (hDg₂ : IsDerivField g₂ Dg₂)
    (hlens : SameLensRelation g₁ g₂ Dg₁ Dg₂ r₀ R) :
    ∃ Ψ : SphereGauge 𝔼 ∞ R, ∀ z ∈ outerShell3D r₀ R, ∀ u w : 𝔼,
      g₂ (Ψ.toFun z) (fderiv ℝ Ψ.toFun z u) (fderiv ℝ Ψ.toFun z w) = g₁ z u w := by
  have hn : (1 : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤)
  obtain ⟨ψ₀, G₀, hG₀in, hG₀⟩ := I.boundary_gauge hg₁ hmet₁ hconv₁ g₂ Dg₂ hg₂ hmet hconv hDg₂ hlens
  have hbdry : ∀ z : 𝔼, ‖z‖ = R → G₀ z = g₁ z := fun z hz => hG₀.2.2.2.1 z hz.ge
  obtain ⟨Ψ, -, hΨ⟩ := layer_stripping_loop (𝒢 := Admissible g₁ Dg₁ r₀ R I.Bounds) hn hr₀ hrR
    I.δ_pos hG₀ hbdry fun r hr G hG hGr => by
      have hr0 : 0 < r := hr₀.trans_lt hr.1
      have hout : ∀ z : 𝔼, r ≤ ‖z‖ → G z = g₁ z := fun z hz => by
        rcases le_or_gt ‖z‖ R with h | h
        · exact hGr z ⟨hz, h⟩
        · exact hG.2.2.2.1 z h.le
      obtain ⟨ψ, hψ⟩ := I.gauge r hr G hG hout
      obtain ⟨hGs, hGsym, -, -, DG₀, hDG₀, hl₀⟩ := id hG
      obtain ⟨hs, DG, hDG, hl⟩ := I.invariance r hr ψ G DG₀ hGs hGsym hDG₀ hl₀
      have hsym : IsSymmForm (pull ψ.toHomeomorph G) := fun x a b => by
        simp only [pull_apply]; exact hGsym _ _ _
      have hb := I.bounds_invariance r hr ψ G hG
      have hagree : ∀ z : 𝔼, r ≤ ‖z‖ → pull ψ.toHomeomorph G z = g₁ z := fun z hz => by
        rw [LayerDiffeo.pull_eq hn hr0 ψ G hz]; exact hout z hz
      have hP : pull ψ.toHomeomorph G ∈ Admissible g₁ Dg₁ r₀ R I.Bounds :=
        ⟨hs, hsym, hb, fun z hz => hagree z (hr.2.trans hz), DG, hDG, hl⟩
      exact ⟨ψ, hP, I.weighted_injectivity r hr _ DG hs hsym hb hDG hagree hψ
        (I.identity r hr _ DG hs hsym hb hDG hl)⟩
  refine ⟨ψ₀.compLayer Ψ, fun z hz u w => ?_⟩
  have hzR : ‖z‖ ≤ R := hz.2
  have hΨz : ‖Ψ.toHomeomorph z‖ ≤ R := (Ψ.norm_le_iff z).2 hzR
  have h1 := SphereGauge.pull_compLayer hn ψ₀ Ψ g₂ hzR
  have h2 : pull Ψ.toHomeomorph (pull ψ₀.toFun g₂) z = pull Ψ.toHomeomorph G₀ z := by
    change (pull ψ₀.toFun g₂ (Ψ.toHomeomorph z)).bilinearComp _ _ =
      (G₀ (Ψ.toHomeomorph z)).bilinearComp _ _
    rw [hG₀in _ hΨz]
  rw [← pull_apply, h1, h2, hΨ z hz]

end MathlibExt.Analysis.Scattering.NonlinearBoundaryRigiditySkeleton3D
