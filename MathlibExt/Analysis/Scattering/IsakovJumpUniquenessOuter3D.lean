/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.IsakovJumpUniqueness3D
public import MathlibExt.Analysis.Scattering.RungeOuterSupport3D

/-!
# Isakov's jump-inclusion uniqueness in 3D with the Runge step discharged (AH86)

`IsakovJumpUniqueness3D.isakov_jump_uniqueness_3D_H1` takes the Runge step as the named hypothesis
`RungeOuterApprox`. Here it is discharged by `RungeOuterSupport3D.runge_density` (thread "Prove
localized potentials for inclusion detection", atlas-lean PR #1004): it holds for every open
preconnected `V` that reaches outside the closed cube and on which the conductivity is `1`.

* `rungeOuterApprox_of_outer`: the discharge.
* `isakov_jump_uniqueness_3D_H1_outer`: the uniqueness theorem with the Runge hypotheses replaced
  by the topological conditions on `V` (open, preconnected, reaching outside `closedBox3 L`).
  The natural choice of `V` is the outer component of `Ω \ (D̄₁ ∪ D̄₂)` together with the
  exterior of the closed cube, when that union is connected.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.IsakovJumpUniqueness3D

open MeasureTheory Filter Metric Set
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D
open MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D
open MathlibExt.Analysis.Scattering.RungeOuterSupport3D (runge_density)
open MathlibExt.Analysis.Scattering.IsakovJumpInterfaceLinfCalderon3D (IsCorkscrewAt)
open MathlibExt.Analysis.Scattering.IsakovTopology3D (outerComp)

/-- **Discharge of the Runge hypothesis** by `runge_density`. -/
theorem rungeOuterApprox_of_outer {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {A : AnisoMatR 3} (hE : IsMeasurableAnisoElliptic L c_min C_max A) {V : Set R3}
    (hV : IsOpen V) (hVc : IsPreconnected V) (hVout : (V \ closedBox3 L).Nonempty)
    (hAV : ∀ᵐ x ∂(μBox3 L), x ∈ V → A x = 1) : RungeOuterApprox hL hc_min hE V :=
  fun _ hvt hv _ hε => runge_density hL hc_min hE hV hVc hVout hAV hvt hv hε

/-- An isotropic conductivity equal to `1` off `D`, with `V` disjoint from `D`, is the identity
tensor on `V`. -/
theorem isoMat3_eq_one_on {L : ℝ} {γ : R3 → ℝ} {D V : Set R3} (hone : ∀ x, x ∉ D → γ x = 1)
    (hVD : Disjoint V D) : ∀ᵐ x ∂(μBox3 L), x ∈ V → isoMat3 γ x = 1 :=
  Eventually.of_forall fun x hx => by
    rw [show isoMat3 γ x = γ x • (1 : Matrix (Fin 3) (Fin 3) ℝ) from rfl,
      hone x (Set.disjoint_left.mp hVD hx), one_smul]

/-- **Isakov's uniqueness theorem for inclusions with a jump (3D, weak `H¹` DtN).** As
`isakov_jump_uniqueness_3D_H1`, with the Runge step proved: `V` is open, preconnected, reaches
outside the closed cube, contains the outer component of `Ω \ (D̄₁ ∪ D̄₂)` through `p`, and avoids
`D₁ ∪ D₂`. Equal weak DtN maps force `D₁ = D₂`. -/
theorem isakov_jump_uniqueness_3D_H1_outer {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {γ₁ γ₂ : R3 → ℝ} (hm₁ : Measurable γ₁) (hm₂ : Measurable γ₂)
    (hb₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) (hb₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hE₁ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 γ₁))
    (hE₂ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 γ₂))
    {Ω D₁ D₂ V : Set R3} {p : R3} (hΩ : IsOpen Ω) (hΩbox : Ω ⊆ boxSetND b3 L)
    (hD₁Ω : D₁ ⊆ Ω) (hD₂Ω : D₂ ⊆ Ω) (hD₁m : MeasurableSet D₁) (hD₂m : MeasurableSet D₂)
    (hreg₁ : interior (closure D₁) = D₁) (hreg₂ : interior (closure D₂) = D₂)
    (hconn₁ : IsPreconnected (Ω \ closure D₁)) (hconn₂ : IsPreconnected (Ω \ closure D₂))
    (hp : p ∈ Ω \ (closure D₁ ∪ closure D₂))
    (hone₁ : ∀ x, x ∉ D₁ → γ₁ x = 1) (hone₂ : ∀ x, x ∉ D₂ → γ₂ x = 1)
    (hjump₁ : ∀ x₀ ∈ frontier D₁, ∃ r > 0, ∃ δ > 0, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ x ∈ D₁ ∩ ball x₀ r, δ ≤ σ * (γ₁ x - 1))
    (hjump₂ : ∀ x₀ ∈ frontier D₂, ∃ r > 0, ∃ δ > 0, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ x ∈ D₂ ∩ ball x₀ r, δ ≤ σ * (γ₂ x - 1))
    (hcork₁ : ∀ x₀ ∈ frontier D₁, ∃ κ r₀ : ℝ, κ ≤ 1 ∧ IsCorkscrewAt D₁ x₀ κ r₀)
    (hcork₂ : ∀ x₀ ∈ frontier D₂, ∃ κ r₀ : ℝ, κ ≤ 1 ∧ IsCorkscrewAt D₂ x₀ κ r₀)
    (hV : IsOpen V) (hVc : IsPreconnected V) (hVout : (V \ closedBox3 L).Nonempty)
    (hGV : outerComp Ω D₁ D₂ p ⊆ V) (hVD : Disjoint V (D₁ ∪ D₂))
    (hdtn : HasEqualWeakH1MeasurableAnisoDtN hL hc_min hE₁ hE₂) : D₁ = D₂ :=
  isakov_jump_uniqueness_3D_H1 hL hc_min hm₁ hm₂ hb₁ hb₂ hE₁ hE₂ hΩ hΩbox hD₁Ω hD₂Ω hD₁m hD₂m
    hreg₁ hreg₂ hconn₁ hconn₂ hp hone₁ hone₂ hjump₁ hjump₂ hcork₁ hcork₂ hGV hVD
    (rungeOuterApprox_of_outer hL hc_min hE₁ hV hVc hVout
      (isoMat3_eq_one_on hone₁ (hVD.mono_right subset_union_left)))
    (rungeOuterApprox_of_outer hL hc_min hE₂ hV hVc hVout
      (isoMat3_eq_one_on hone₂ (hVD.mono_right subset_union_right)))
    hdtn

end MathlibExt.Analysis.Scattering.IsakovJumpUniqueness3D
