/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.NonlinearGaugeField3D
public import MathlibExt.Analysis.Scattering.NonlinearGaugeUniqueness3D
public import MathlibExt.Analysis.Scattering.LensCutoffMetric3D
public import MathlibExt.Analysis.Scattering.LimitLevelJetData3D

/-!
# Nonlinear lens rigidity: the proved skeleton fields wired in

`NonlinearRigidityInputs` (the skeleton of `NonlinearBoundaryRigiditySkeleton3D`) has seven fields.
Four are now theorems:

* `boundary_gauge` = `LensCutoffMetric3D.boundary_gauge_of_pairHyp` (A1, #1775),
* `gauge` = `NonlinearGaugeField3D.gauge_field` (BR-NL-2 G4, #1777),
* `uniqueness` = `NonlinearGaugeUniqueness3D.uniqueness_field` (L-B2, #1732),
* `closed_limit` = `LimitLevelJetData3D.closed_limit_field` (L-B3c, #1770).

`NonlinearRigidityRest` carries the three that are still open, `collar_lens`, `identity` and
`weighted_injectivity`, with the skeleton's statements verbatim (gate text check), and
`nonlinear_outer_shell_rigidity_of_rest` is the end theorem from those three alone.

No novelty is claimed.
-/

set_option autoImplicit false

open Set
open scoped ContDiff

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.NonlinearRigidityWiring3D

open MathlibExt.Analysis.Scattering.NonlinearLayerStripping3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D (Form3D)
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D (outerShell3D)
open MathlibExt.Analysis.Scattering.LevelNormalField3D (normalField)
open MathlibExt.Analysis.Scattering.NonlinearBoundaryRigiditySkeleton3D

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-- The fields of `NonlinearRigidityInputs` that are still open (statements verbatim). -/
structure NonlinearRigidityRest (g₁ : Form3D) (Dg₁ : DForm3D) (g₂ : Form3D) (Dg₂ : DForm3D)
    (r₀ R : ℝ) where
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

variable {g₁ g₂ : Form3D} {Dg₁ Dg₂ : DForm3D} {r₀ R : ℝ}

/-- The full inputs, from the three open fields and the four proved ones. -/
theorem NonlinearRigidityRest.toInputs (I : NonlinearRigidityRest g₁ Dg₁ g₂ Dg₂ r₀ R) :
    NonlinearRigidityInputs g₁ Dg₁ g₂ Dg₂ r₀ R where
  boundary_gauge := LensCutoffMetric3D.boundary_gauge_of_pairHyp
  gauge := NonlinearGaugeField3D.gauge_field
  collar_lens := I.collar_lens
  identity := I.identity
  weighted_injectivity := I.weighted_injectivity
  uniqueness := NonlinearGaugeUniqueness3D.uniqueness_field
  closed_limit := LimitLevelJetData3D.closed_limit_field

/-- **Nonlinear lens rigidity of the outer shell, from the three open inputs.** The conclusion of
`nonlinear_outer_shell_rigidity_of_inputs`, verbatim. -/
theorem nonlinear_outer_shell_rigidity_of_rest
    (I : NonlinearRigidityRest g₁ Dg₁ g₂ Dg₂ r₀ R) (H : PairHyp g₁ Dg₁ g₂ Dg₂ r₀ R) :
    ∃ Ψ : ShellEmbedding r₀ R, (∀ z : 𝔼, ‖z‖ = R → Ψ.toFun z = z) ∧
      ∀ z ∈ outerShell3D r₀ R, ∀ u w : 𝔼,
        g₂ (Ψ.toFun z) (fderiv ℝ Ψ.toFun z u) (fderiv ℝ Ψ.toFun z w) = g₁ z u w :=
  nonlinear_outer_shell_rigidity_of_inputs I.toInputs H

end MathlibExt.Analysis.Scattering.NonlinearRigidityWiring3D
