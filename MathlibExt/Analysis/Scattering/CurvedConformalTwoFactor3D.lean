/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CurvedConformalWitness3D

/-!
# Two conformal factors on a curved background (`BR-13c-EXT`)

`two_factor_rigidity`: if `e^{2f₁} g₁` and `e^{2f₂} g₁` (`f₁, f₂ ∈ C⁴`) agree outside `B_R` and have
the same lens data on `S_R`, and the first satisfies the collar bounds and the convexity condition
up to `R' > R`, then `f₁ = f₂` on the closed shell `r₀ ≤ ‖z‖ ≤ R`. No smallness of `f₂ − f₁`;
`f₁` is not free, since the convexity condition on `e^{2f₁} g₁` bounds `|∇f₁| R'`.

The proof is a change of background: `g₁' := e^{2f₁} g₁` and `f := f₂ − f₁`, so that
`e^{2f} g₁' = e^{2f₂} g₁`, and then the `C⁴` form of the curved rigidity
(`CurvedConformalWitness3D.rigidity_C4_of_statement` with `VecThinCapWire3D.curvedVectorRigidity`).
## References

No mathematical novelty is claimed: this is the change of background in the conformal class, as in
Stefanov–Uhlmann–Vasy's global lens rigidity in a conformal class (2016), here applied to
`VecThinCapWire3D.curvedVectorRigidity`; see the references there.

* P. Stefanov, G. Uhlmann, A. Vasy, *Boundary rigidity with partial data*, J. Amer. Math. Soc.
  29 (2016), 299–332.
-/

@[expose] public section

open Set Metric
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D hiding E3
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.GeodesicFlowC2Dependence3D
open MathlibExt.Analysis.Scattering.ConformalOuterShellLayerPeeling3D
open MathlibExt.Analysis.Scattering.ThinCapDefs3D
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D

namespace MathlibExt.Analysis.Scattering.CurvedConformalTwoFactor3D

/-- `e^{2(f₂ − f₁)} e^{2f₁} g = e^{2f₂} g`. -/
theorem conformalChange_sub (f₁ f₂ : E3 → ℝ) (g : Form3D) :
    conformalChange (fun z => f₂ z - f₁ z) (conformalChange f₁ g) = conformalChange f₂ g := by
  funext z
  simp only [conformalChange, smul_smul, ← Real.exp_add]
  congr 2
  ring

set_option maxSynthPendingDepth 3 in
/-- A conformal change by a `Cⁿ` factor of a `Cⁿ` form is `Cⁿ`. -/
theorem contDiff_conformalChange {n : WithTop ℕ∞} {f : E3 → ℝ} {g : Form3D} (hf : ContDiff ℝ n f)
    (hg : ContDiff ℝ n g) : ContDiff ℝ n (conformalChange f g) := by
  unfold conformalChange
  exact (Real.contDiff_exp.comp (contDiff_const.mul hf)).smul hg

/-- A `C³` symmetric form with a uniform lower bound is a `SmoothMetric`. -/
theorem smoothMetric_conformalChange {f : E3 → ℝ} {g : Form3D} {c₀ : ℝ} (hsm : SmoothMetric g)
    (hf : ContDiff ℝ 3 f) (hc₀ : 0 < c₀) (hlow : ∀ x w, c₀ * ‖w‖ ^ 2 ≤ conformalChange f g x w w) :
    SmoothMetric (conformalChange f g) where
  smooth := contDiff_conformalChange hf hsm.smooth
  symm x u w := by simp only [conformalChange, smul_apply, hsm.symm x u w]
  coercive x := ⟨c₀, hc₀, fun u => by rw [mul_assoc, ← sq]; exact hlow x u⟩

/-- **Two conformal factors on a curved background.** `f₁ = f₂` on the closed shell. The
convexity condition `hconv` is on `e^{2f₁} g₁`, so it bounds `∇f₁`; there is no smallness of
`f₂ − f₁`. -/
theorem two_factor_rigidity {f₁ f₂ : E3 → ℝ} {g₁ : Form3D} {r₀ R R' c₀ C M : ℝ}
    (hsm : SmoothMetric g₁) (h4g : ContDiff ℝ 4 g₁) (hf₁ : ContDiff ℝ 4 f₁)
    (hf₂ : ContDiff ℝ 4 f₂) (hlow : ∀ x w, c₀ * ‖w‖ ^ 2 ≤ conformalChange f₁ g₁ x w w)
    (hr₀ : 0 < r₀) (hrR : r₀ < R) (hRR' : R < R') (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M)
    (hb1 : CollarMetricBounds (conformalChange f₁ g₁) (metricDeriv (conformalChange f₁ g₁))
      r₀ R' c₀ C M)
    (hconv : 3 / (2 * c₀) * M * R' < 1) (hout : ∀ z, R ≤ ‖z‖ → f₁ z = f₂ z)
    (hdata : SameShellLensData (conformalChange f₁ g₁) (conformalChange f₂ g₁)
      (metricDeriv (conformalChange f₁ g₁)) (metricDeriv (conformalChange f₂ g₁)) r₀ R) :
    ∀ z ∈ outerShell3D r₀ R, f₁ z = f₂ z := by
  have hsm' := smoothMetric_conformalChange hsm (hf₁.of_le (by norm_num)) hc₀ hlow
  have h4' := contDiff_conformalChange hf₁ h4g
  rw [← conformalChange_sub f₁ f₂ g₁] at hdata
  intro z hz
  have := CurvedConformalWitness3D.rigidity_C4_of_statement
    VecThinCapWire3D.curvedVectorRigidity hsm' h4' hlow hr₀ hrR hRR' hc₀ hC hM hb1 hconv
    (hf₂.sub hf₁) (fun z hz => by rw [hout z hz, sub_self]) hdata z hz
  linarith

end MathlibExt.Analysis.Scattering.CurvedConformalTwoFactor3D
