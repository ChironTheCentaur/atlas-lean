/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.NearConstantGaugeFix3D
public import MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D

/-!
# `log_stability_fix_uncond` is not vacuous and needs its change of coordinates

The gauged bump of `NearConstantGaugedExample3D` (`gauge_needed` at exponent `θ = 1/90`) meets every
hypothesis of `NearConstantGaugeFix3D.log_stability_fix_uncond`, with gap `0 < ε < 1`, while
`C ε^{1/90} + C δ²/log(1/ε)⁵ < ∫ |P|²`. So the theorem's bound holds for the boundary-fixing gauge
`D` it returns and fails for `D = id`: every such `D` fixes each point with some `|x_j| ≥ L/2` and
moves some other point.
-/

@[expose] public section

open MeasureTheory

namespace MathlibExt.Analysis.Scattering.NearConstantGaugeFixNeeded3D

open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.NearConstantSmallNorm3D
open MathlibExt.Analysis.Scattering.NearConstantDtNGap3D
open MathlibExt.Analysis.Scattering.CubeDiffeoPush3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D hiding closedBox3
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D (b3)
open MathlibExt.Analysis.Scattering.NearConstantCorrector3D
open MathlibExt.Analysis.Scattering.NearConstantPushGap3D
open MathlibExt.Analysis.Scattering.NearConstantLogStability3D
open MathlibExt.Analysis.Scattering.NearConstantGaugedExample3D
open MathlibExt.Analysis.Scattering.NearConstantGaugeFix3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- **`log_stability_fix_uncond` needs its change of coordinates.** For the constants `δ₁, C` it
provides, the gauged bump meets every hypothesis with gap `0 < ε < 1`; the bound fails for `D = id`
and holds for the returned `D`, which fixes every point with some `|x_j| ≥ L/2` and moves some
point. -/
theorem log_stability_fix_needs_gauge {L : ℝ} (hL : 0 < L) :
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∃ C : ℝ, 0 < C ∧
      ∃ (δ ε : ℝ) (P : R3 → Matrix (Fin 3) (Fin 3) ℝ)
        (hPc : ∀ i j, Continuous fun x => (1 + P x) i j)
        (hE : IsAnisoElliptic (1 / 2) 2 fun x => 1 + P x),
        0 < δ ∧ δ ≤ δ₁ ∧ MSmall 18 δ P ∧ (∀ x, x ∉ boxSetND b3 L → P x = 0) ∧ 0 < ε ∧ ε < 1 ∧
        GapLe hL (by norm_num : (0 : ℝ) < 1 / 2) hPc continuous_one_entries hE
          isAnisoElliptic_one' ε ∧
        ¬ (∫ y, frobSq ((fun x => 1 + P x) y - 1) ≤
            C * ε ^ ((1 : ℝ) / 90) + C * δ ^ 2 / Real.log ε⁻¹ ^ 5) ∧
        ∃ D : CubeDiffeo (L + 1), (∀ x : R3, (∃ j, L / 2 ≤ |x j|) → D.F x = x) ∧
          (∫ y, frobSq (D.push (fun x => 1 + P x) y - 1) ≤
            C * ε ^ ((1 : ℝ) / 90) + C * δ ^ 2 / Real.log ε⁻¹ ^ 5) ∧
          ∃ x, D.F x ≠ x := by
  obtain ⟨δ₁, hδ₁, C, hC, hthm⟩ := log_stability_fix_uncond hL
  obtain ⟨δ, ε, P, hPc, hE, hδ, hδδ₁, hsm, hsupp, hε0, hε1, hgap, hlt⟩ :=
    gauge_needed hL hδ₁ C ((1 : ℝ) / 90) (by norm_num)
  have hfail : ¬ (∫ y, frobSq ((fun x => 1 + P x) y - 1) ≤
      C * ε ^ ((1 : ℝ) / 90) + C * δ ^ 2 / Real.log ε⁻¹ ^ 5) := by
    simp only [add_sub_cancel_left]; exact not_le.2 hlt
  obtain ⟨D, hD, -, hb⟩ := hthm δ ε P hPc continuous_one_entries hE isAnisoElliptic_one' hδδ₁ hsm
    hsupp hε0.le hgap
  have hb' := hb hε1
  refine ⟨δ₁, hδ₁, C, hC, δ, ε, P, hPc, hE, hδ, hδδ₁, hsm, hsupp, hε0, hε1, hgap, hfail, D, hD,
    hb', ?_⟩
  by_contra hfix
  have hfix' : ∀ x, D.F x = x := fun x => by
    by_contra h; exact hfix ⟨x, h⟩
  rw [push_of_fix D hfix'] at hb'
  exact hfail hb'

end MathlibExt.Analysis.Scattering.NearConstantGaugeFixNeeded3D
