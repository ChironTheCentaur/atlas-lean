/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.NonlinearBoundaryRigiditySkeleton3D

/-!
# Boundary determination from lens data on a strictly convex sphere (`BR-NL` piece `A1`)

Statements (no proofs yet) of the pieces that fill the field `boundary_gauge` of
`NonlinearBoundaryRigiditySkeleton3D.NonlinearRigidityInputs`. The mathematics is
Stefanov–Uhlmann (lens data, 2009) and Lassas–Sharafutdinov–Uhlmann (distances, 2003), as used by
Stefanov–Uhlmann–Vasy, Ann. of Math. 194 (2021). Nothing here is new mathematics.

## The data must compare tangential COVECTORS

`SameLensRelation` of the skeleton compares the EUCLIDEAN tangential parts `tang` of the end
velocities. That is not invariant under maps fixing `S_R` pointwise: for `g₂ = (φ⁻¹)^* g₁` with
`Dφ p̂ = p̂ - W` (`W` tangential) the only matching `g₂`-chord is `φ ∘ γ`, whose Euclidean
tangential part is `t - s W ≠ t`. So the skeleton's hypothesis fails for gauge-equivalent pairs
(br-nl/a1/PLAN_A1.md §1a). `SameLensCovector` compares `g(η, η', ·)` on `T S_R` instead, which is
Stefanov–Uhlmann–Vasy's lens relation (on `B^* ∂M`) and the convention of
`general_metric_equal_bdryDist_implies_equal_tangential_covector_3D`. With it the inward root is
unique (`general_metric_boundary_normal_equal_initial_velocity_3D`), so the data need not name it.

## Pieces (rungs; br-nl/a1/PLAN_A1.md §3)

* `ShortChords` (A1a-2): short `g₁`-chords leave every point of `S_R` near every unit tangent.
* `TangentialFromLensStatement` (A1a-1): lens data + short chords ⇒ `g₂ = g₁` on `T S_R`.
* `NormalGaugeMapStatement` (A1a-3): `ψ₀ = E₂ ∘ E₁⁻¹` is a `SphereGauge` putting `ψ₀^* g₂` in the
  `g₁`-normal gauge near `S_R`, equal to `g₁` on `S_R`.
* `JetsFromLensStatement` (A1b): in that gauge all one-sided derivatives at `S_R` agree.
* `JetGlueStatement` (A1c-1): matching jets glue to a smooth map.
* `BoundaryGaugeCovectorStatement` (target): the field `boundary_gauge`, with `SameLensCovector`
  and a coercivity hypothesis on `g₂` (without one there is no normal exponential map of `g₂`).
-/

set_option autoImplicit false

open Set
open scoped ContDiff

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.LensBoundaryDetermination3D

open MathlibExt.Analysis.Scattering.NonlinearLayerStripping3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.NonlinearBoundaryRigiditySkeleton3D

/-- Euclidean three-space. -/
local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-- **Lens relation, covector form.** For every unit `g₁`-geodesic of the shell `r₀ ≤ ‖z‖ ≤ R`
between two points of `S_R` there is a unit `g₂`-geodesic of the closed ball with the same end
points, the same time `2T`, and the same tangential covectors `g(·, ·, w)`, `w ∈ T S_R`, at both
ends. Invariant under maps fixing `S_R` pointwise (they fix `T S_R` vectors). -/
def SameLensCovector (g₁ g₂ : Form3D) (Dg₁ Dg₂ : DForm3D) (r₀ R : ℝ) : Prop :=
  ∀ (γ γ' γ'' : ℝ → 𝔼) (T : ℝ), IsUnitShellGeodesic3D g₁ Dg₁ γ γ' γ'' r₀ R T →
    ‖γ (-T)‖ = R → ‖γ T‖ = R →
    ∃ η η' η'' : ℝ → 𝔼, IsUnitShellGeodesic3D g₂ Dg₂ η η' η'' 0 R T ∧
      γ (-T) = η (-T) ∧ γ T = η T ∧
      (∀ w : 𝔼, inner ℝ w (γ (-T)) = 0 → g₁ (γ (-T)) (γ' (-T)) w = g₂ (η (-T)) (η' (-T)) w) ∧
      (∀ w : 𝔼, inner ℝ w (γ T) = 0 → g₁ (γ T) (γ' T) w = g₂ (η T) (η' T) w)

/-- `g` is symmetric and coercive with constant `c₀ > 0` on the closed ball `‖z‖ ≤ R`. -/
def CoerciveOnBall (g : Form3D) (c₀ R : ℝ) : Prop :=
  0 < c₀ ∧ ∀ z : 𝔼, ‖z‖ ≤ R → ∀ v : 𝔼, c₀ * ‖v‖ ^ 2 ≤ g z v v

/-- `|Dg| ≤ M` on the closed ball (`Dg x a b d` = derivative of `g · a b` at `x` along `d`). -/
def DerivBoundOnBall (Dg : DForm3D) (M R : ℝ) : Prop :=
  ∀ z : 𝔼, ‖z‖ ≤ R → ∀ a b d : 𝔼, |Dg z a b d| ≤ M * ‖a‖ * ‖b‖ * ‖d‖

/-- **(A1a-2) Short chords.** From every point `z` of `S_R` and every `g₁`-unit tangent `u` there
are unit `g₁`-chords of the shell, with both ends on `S_R`, starting arbitrarily close to `z`, with
initial velocity arbitrarily close to `u`, and arbitrarily short. A property of the fixed `g₁`;
to be proved from `BoundaryStrictlyConvex g₁` (rung A1a-2). -/
def ShortChords (g₁ : Form3D) (Dg₁ : DForm3D) (r₀ R : ℝ) : Prop :=
  ∀ z u : 𝔼, ‖z‖ = R → inner ℝ u z = 0 → g₁ z u u = 1 → ∀ ε : ℝ, 0 < ε →
    ∃ (γ γ' γ'' : ℝ → 𝔼) (T : ℝ), IsUnitShellGeodesic3D g₁ Dg₁ γ γ' γ'' r₀ R T ∧
      ‖γ (-T)‖ = R ∧ ‖γ T‖ = R ∧ ‖γ (-T) - z‖ < ε ∧ ‖γ' (-T) - u‖ < ε ∧ T < ε

/-- **(A1a-1) Tangential boundary metric from lens data.** Continuous coercive `g₁, g₂` on the
closed ball with `|Dg₂|` bounded, the same covector lens relation, and short `g₁`-chords: then
`g₂ = g₁` on `T S_R × T S_R`. Route: `η(±T) = γ(±T)` and bounded accelerations give
`‖η'(-T) - γ'(-T)‖ ≤ C T`; pass to the limit in the covector identity. -/
def TangentialFromLensStatement (g₁ : Form3D) (Dg₁ : DForm3D) (r₀ R : ℝ) : Prop :=
  ∀ (g₂ : Form3D) (Dg₂ : DForm3D) (c₀ M : ℝ),
    ContinuousOn g₁ (Metric.closedBall 0 R) → ContinuousOn g₂ (Metric.closedBall 0 R) →
    CoerciveOnBall g₁ c₀ R → CoerciveOnBall g₂ c₀ R → DerivBoundOnBall Dg₂ M R →
    ShortChords g₁ Dg₁ r₀ R → SameLensCovector g₁ g₂ Dg₁ Dg₂ r₀ R →
    ∀ z : 𝔼, ‖z‖ = R → ∀ u w : 𝔼, inner ℝ u z = 0 → inner ℝ w z = 0 → g₂ z u w = g₁ z u w

/-- **(A1a-3) The first gauge.** For smooth coercive `g₂` with `g₂ = g₁` on `T S_R`, the map
`ψ₀ = E₂ ∘ E₁⁻¹` of normal exponential maps from `S_R` is a `SphereGauge`, `ψ₀^* g₂ = g₁` on `S_R`
(full tensors), and `ψ₀^* g₂` is in the `g₁`-normal gauge on the collar `R - c ≤ ‖z‖ ≤ R` for the
inward `g₁`-normal field `N₁` (`NormalGauged` with `c/2 ↦ c`, i.e. width `2c` in its convention). -/
def NormalGaugeMapStatement (g₁ : Form3D) (N₁ : 𝔼 → 𝔼) (R c : ℝ) : Prop :=
  ∀ (g₂ : Form3D) (c₀ : ℝ), ContDiff ℝ ∞ g₂ → IsSymmForm g₂ → CoerciveOnBall g₂ c₀ R →
    (∀ z : 𝔼, ‖z‖ = R → ∀ u w : 𝔼, inner ℝ u z = 0 → inner ℝ w z = 0 → g₂ z u w = g₁ z u w) →
    ∃ ψ₀ : SphereGauge 𝔼 ∞ R, (∀ z : 𝔼, ‖z‖ = R → pull ψ₀.toFun g₂ z = g₁ z) ∧
      NormalGauged g₁ (pull ψ₀.toFun g₂) N₁ R (2 * c)

/-- **(A1b) All normal jets from lens data.** `G` smooth on an open set `U` containing the closed
ball, in the `g₁`-normal gauge near `S_R`, equal to `g₁` on `S_R`, with the same covector lens
relation as `g₁` (for its derivative field): then every derivative of `G` at `S_R` equals that of
`g₁` (determined by the values in the ball, `S_R` being in the closure of the open ball). -/
def JetsFromLensStatement (g₁ : Form3D) (Dg₁ : DForm3D) (N₁ : 𝔼 → 𝔼) (r₀ R c : ℝ) : Prop :=
  ∀ (G : Form3D) (DG : DForm3D) (c₀ : ℝ) (U : Set 𝔼), IsOpen U → Metric.closedBall 0 R ⊆ U →
    ContDiffOn ℝ ∞ G U → IsSymmForm G → CoerciveOnBall G c₀ R →
    (∀ x ∈ U, ∀ a b : 𝔼, HasFDerivAt (fun y => G y a b) (DG x a b) x) →
    NormalGauged g₁ G N₁ R (2 * c) → (∀ z : 𝔼, ‖z‖ = R → G z = g₁ z) →
    SameLensCovector g₁ G Dg₁ DG r₀ R →
    ∀ k : ℕ, ∀ z : 𝔼, ‖z‖ = R → iteratedFDeriv ℝ k G z = iteratedFDeriv ℝ k g₁ z

/-- **(A1c-1) Jet glue** (ball case of the helper thread's `FlatGlue`). A map smooth on an open set
containing the closed ball and a smooth map on the whole space with the same derivatives of every
order on `S_R` glue to a smooth map. Generic. -/
def JetGlueStatement (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] (R : ℝ) : Prop :=
  ∀ (f h : 𝔼 → F) (U : Set 𝔼), IsOpen U → Metric.closedBall 0 R ⊆ U → ContDiffOn ℝ ∞ f U →
    ContDiff ℝ ∞ h →
    (∀ k : ℕ, ∀ z : 𝔼, ‖z‖ = R → iteratedFDeriv ℝ k f z = iteratedFDeriv ℝ k h z) →
    ContDiff ℝ ∞ (fun z => if ‖z‖ ≤ R then f z else h z)

/-- **Target: the field `boundary_gauge`, covector form.** Same shape as the skeleton's field, with
`SameLensCovector` for `SameLensRelation` and the added `CoerciveOnBall g₂`. -/
def BoundaryGaugeCovectorStatement (g₁ : Form3D) (Dg₁ : DForm3D) (r₀ R : ℝ)
    (Bounds : Form3D → Prop) : Prop :=
  ∀ (g₂ : Form3D) (Dg₂ : DForm3D) (c₀ : ℝ), ContDiff ℝ ∞ g₂ → CoerciveOnBall g₂ c₀ R →
    BoundaryStrictlyConvex g₂ Dg₂ R → IsDerivField g₂ Dg₂ → SameLensCovector g₁ g₂ Dg₁ Dg₂ r₀ R →
    ∃ ψ₀ : SphereGauge 𝔼 ∞ R, ∃ G₀ : Form3D,
      (∀ z : 𝔼, ‖z‖ ≤ R → G₀ z = pull ψ₀.toFun g₂ z) ∧ G₀ ∈ Admissible g₁ Dg₁ r₀ R Bounds

/-- Non-vacuity of the data: every metric has its own lens relation (`η = γ`). -/
theorem sameLensCovector_refl {g : Form3D} {Dg : DForm3D} {r₀ R : ℝ} (hr₀ : 0 ≤ r₀) :
    SameLensCovector g g Dg Dg r₀ R := by
  intro γ γ' γ'' T hγ _ _
  refine ⟨γ, γ', γ'', ?_, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  exact { hτ := hγ.hτ
          in_shell := fun t ht => ⟨hr₀.trans (hγ.in_shell t ht).1, (hγ.in_shell t ht).2⟩
          hasDeriv_γ := hγ.hasDeriv_γ
          hasDeriv_γ' := hγ.hasDeriv_γ'
          ode := hγ.ode
          unit := hγ.unit }

end MathlibExt.Analysis.Scattering.LensBoundaryDetermination3D
