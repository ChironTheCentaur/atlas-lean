/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.NonlinearLayerStripping3D
public import MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D

/-!
# Skeleton of nonlinear boundary rigidity on a strictly convex outer shell (`BR-NL` end theorem)

The end theorem of the `BR-NL` line: two smooth metrics on `ℝ³` with the same boundary distances
on the sphere `S_R` are isometric on the outer shell `r₀ ≤ ‖z‖ ≤ R` by a diffeomorphism fixing
`‖z‖ ≥ R`. Here it is PROVED FROM ONE STRUCTURE `NonlinearRigidityInputs`, whose fields are the
pieces that are not yet in the library. Each field names its owner. As a piece lands, its field
is replaced by a theorem and this file must still compile; deleting any field use breaks the
proof (gate control).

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
The data enter once, through `dist_to_lens`: equal boundary distances give admissibility.

## What is NOT here, and is not implied

`weighted_injectivity` is NOT the tensor line's step (`TensorLayerStripping3D` / 5d): that is for
the unweighted transform of a tensor on the solenoidal side, while step 4 is for an operator on
`(h, Dh)` with a `G`-dependent weight, in the normal gauge. It is a separate piece. No field is
claimed true for any metric here.
-/

set_option autoImplicit false

open Set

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

/-- Equal boundary distances on the sphere `S_R` (curves in the closed ball). -/
def EqualBoundaryDistances (g₁ g₂ : Form3D) (R : ℝ) : Prop :=
  ∀ x y : 𝔼, ‖x‖ = R → ‖y‖ = R → riemBdryDist g₁ R x y = riemBdryDist g₂ R x y

/-- `G` is in the `g₁`-normal gauge on the layer `r - c/2 ≤ ‖z‖ ≤ r`: `(G - g₁)(N, ·) = 0`
for the normal field `N` (BR-NL-2's output (c)). -/
def NormalGauged (g₁ G : Form3D) (N : 𝔼 → 𝔼) (r c : ℝ) : Prop :=
  ∀ z ∈ outerShell3D (r - c / 2) r, ∀ w : 𝔼, (G z - g₁ z) (N z) w = 0

/-- The pieces of the end theorem that are not yet in the library, for a fixed known metric `g₁`
on the shell `r₀ ≤ ‖z‖ ≤ R`. -/
structure NonlinearRigidityInputs (g₁ : Form3D) (Dg₁ : DForm3D) (r₀ R : ℝ) where
  /-- Class bounds used by the local estimate (`C^k` bounds, coercivity, convexity margins).
  Must be invariant under pullback by smooth diffeomorphisms fixing `‖z‖ ≥ r`, see
  `invariance`. OWNER: weighted_injectivity's thread. -/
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
  /-- (A) DATA. Equal boundary distances for a smooth `g₂` give lens data of shell chords,
  agreement on `S_R` and the class bounds. MISSING (owner: none yet). -/
  dist_to_lens : ∀ g₂ : Form3D, ContDiff ℝ ⊤ g₂ → EqualBoundaryDistances g₁ g₂ R →
    (∃ Dg₂ : DForm3D, SameShellLensData g₁ g₂ Dg₁ Dg₂ r₀ R) ∧ Bounds g₂ ∧
      ∀ z : 𝔼, ‖z‖ = R → g₂ z = g₁ z
  /-- (B) GAUGE, BR-NL-2 version A, smooth. -/
  gauge : ∀ r ∈ Ioc r₀ R, ∀ G : Form3D, ContDiff ℝ ⊤ G → Bounds G →
    (∀ z ∈ outerShell3D r R, G z = g₁ z) →
    ∃ ψ : LayerDiffeo 𝔼 ⊤ r, NormalGauged g₁ (pull ψ.toHomeomorph G) (N₁ r) r c
  /-- (L) INVARIANCE. Lens data, smoothness and bounds survive a smooth diffeomorphism fixing
  `‖z‖ ≥ r`. MISSING (lens part: geodesics push forward; owner: none yet). -/
  invariance : ∀ r ∈ Ioc r₀ R, ∀ ψ : LayerDiffeo 𝔼 ⊤ r, ∀ G : Form3D, ContDiff ℝ ⊤ G →
    Bounds G → (∃ DG : DForm3D, SameShellLensData g₁ G Dg₁ DG r₀ R) →
    ContDiff ℝ ⊤ (pull ψ.toHomeomorph G) ∧ Bounds (pull ψ.toHomeomorph G) ∧
      ∃ DG : DForm3D, SameShellLensData g₁ (pull ψ.toHomeomorph G) Dg₁ DG r₀ R
  /-- (C) IDENTITY, BR-NL-1 (+ its R2: the flow package from smooth metrics). -/
  identity : ∀ r ∈ Ioc r₀ R, ∀ G : Form3D, ∀ DG : DForm3D, ContDiff ℝ ⊤ G → Bounds G →
    SameShellLensData g₁ G Dg₁ DG r₀ R → ChordIdentity G DG (r - c)
  /-- (W) WEIGHTED NORMAL-GAUGE LOCAL INJECTIVITY (SUV 2021 refined estimate). MISSING, large. -/
  weighted_injectivity : ∀ r ∈ Ioc r₀ R, ∀ G : Form3D, ∀ DG : DForm3D, ContDiff ℝ ⊤ G →
    Bounds G → (∀ z ∈ outerShell3D r R, G z = g₁ z) → NormalGauged g₁ G (N₁ r) r c →
    ChordIdentity G DG (r - c) → ∀ z ∈ outerShell3D (max r₀ (r - δ)) r, G z = g₁ z

/-- The admissible class carried through the loop. -/
def Admissible (g₁ : Form3D) (Dg₁ : DForm3D) (r₀ R : ℝ) (Bounds : Form3D → Prop) :
    Set Form3D :=
  {G | ContDiff ℝ ⊤ G ∧ Bounds G ∧ ∃ DG : DForm3D, SameShellLensData g₁ G Dg₁ DG r₀ R}

/-- **Nonlinear boundary rigidity of the outer shell, from the named inputs.** Smooth `g₁, g₂`
with equal boundary distances on `S_R`: there is a smooth diffeomorphism `Ψ` of `ℝ³`, fixing
`‖z‖ ≥ R`, with `Ψ^* g₂ = g₁` on the shell `r₀ ≤ ‖z‖ ≤ R` (equivalently `g₂ = (Ψ⁻¹)^* g₁` on
`Ψ(shell)`). Nothing is assumed in the core `‖z‖ < r₀`. -/
theorem nonlinear_outer_shell_rigidity_of_inputs {g₁ g₂ : Form3D} {Dg₁ : DForm3D} {r₀ R : ℝ}
    (I : NonlinearRigidityInputs g₁ Dg₁ r₀ R) (hr₀ : 0 ≤ r₀) (hrR : r₀ ≤ R)
    (hg₂ : ContDiff ℝ ⊤ g₂) (hdist : EqualBoundaryDistances g₁ g₂ R) :
    ∃ Ψ : LayerDiffeo 𝔼 ⊤ R, ∀ z ∈ outerShell3D r₀ R, ∀ u w : 𝔼,
      g₂ (Ψ.toHomeomorph z) (fderiv ℝ Ψ.toHomeomorph z u) (fderiv ℝ Ψ.toHomeomorph z w) =
        g₁ z u w := by
  have hn : (1 : WithTop ℕ∞) ≤ ⊤ := le_top
  obtain ⟨hlens, hB, hbdry⟩ := I.dist_to_lens g₂ hg₂ hdist
  obtain ⟨Ψ, -, hΨ⟩ := layer_stripping_loop (𝒢 := Admissible g₁ Dg₁ r₀ R I.Bounds) hn hr₀ hrR
    I.δ_pos ⟨hg₂, hB, hlens⟩ hbdry fun r hr G hG hGr => by
      obtain ⟨hGs, hGB, hGl⟩ := hG
      obtain ⟨ψ, hψ⟩ := I.gauge r hr G hGs hGB hGr
      obtain ⟨hs, hb, DG, hl⟩ := I.invariance r hr ψ G hGs hGB hGl
      have hr0 : 0 < r := hr₀.trans_lt hr.1
      have hagree : ∀ z ∈ outerShell3D r R, pull ψ.toHomeomorph G z = g₁ z := fun z hz => by
        rw [LayerDiffeo.pull_eq hn hr0 ψ G hz.1]; exact hGr z hz
      exact ⟨ψ, ⟨hs, hb, DG, hl⟩, I.weighted_injectivity r hr _ DG hs hb hagree hψ
        (I.identity r hr _ DG hs hb hl)⟩
  exact ⟨Ψ, fun z hz u w => by
    have h := hΨ z hz
    rw [← pull_apply, h]⟩

end MathlibExt.Analysis.Scattering.NonlinearBoundaryRigiditySkeleton3D
