/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ThinCapA2Proof3D
public import MathlibExt.Analysis.Scattering.ThinCapCoercivity3D
public import MathlibExt.Analysis.Scattering.ThinCapCurvedKernel3D

/-!
# Injectivity of the X-ray transform of a curved shell, from the thin-cap pieces (`BR-13`)

The pieces `A1` to `A7` of `ThinCapDefs3D` put together. `A1`, `A2`, `A3` and the assembly of `A6`
are proved in their modules. What is left enters here as hypotheses:

* `A4Statement`, the bound of the difference of the curved and the flat cap kernel;
* `A5ChartStatement`, `A5GeodesicStatement`, the coordinates at a boundary point;
* the step from `A5` and `A6` to `A7Statement`, the cover of the shell.

## Main results

* `a6_of_a4`: coercivity on thin caps from the bound of the difference kernel alone;
* `a7_of_pieces`: injectivity on the shell from the three open pieces;
* `shell_injective_of_pieces`: the same, with the conclusion written out for one metric.

The conclusion is a uniqueness statement for continuous functions. No stability is claimed.
-/

@[expose] public section

open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D hiding E3
open MathlibExt.Analysis.Scattering.OuterShellLocalToGlobalLayerPeeling3D
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.UVLensCapArtificialBoundary3D
open MathlibExt.Analysis.Scattering.GeodesicFlowC2Dependence3D
open MathlibExt.Analysis.Scattering.ThinCapDefs3D
open MathlibExt.Analysis.Scattering.ThinCapA2Proof3D
open MathlibExt.Analysis.Scattering.ThinCapCoercivity3D
open MathlibExt.Analysis.Scattering.ThinCapCurvedKernel3D

namespace MathlibExt.Analysis.Scattering.ThinCapShellInjectivity3D

/-- **Coercivity on thin caps needs only the bound of the difference kernel** (`A4`). -/
theorem a6_of_a4 (h4 : A4Statement) : A6Statement := lensCapCoercivity_of_pieces (a3 a2) h4

/-- **Injectivity on a curved shell from the open pieces** `A4`, `A5` and the cover. -/
theorem a7_of_pieces (h4 : A4Statement) (h5 : A5ChartStatement) (h5g : A5GeodesicStatement)
    (h7 : A5ChartStatement → A5GeodesicStatement → A6Statement → A7Statement) : A7Statement :=
  h7 h5 h5g (a6_of_a4 h4)

/-- `a7_of_pieces` for one metric: a `C³` metric on `ℝ³` whose spheres `|x| = r`, `r₀ < r ≤ R`, are
strictly convex by the condition `3/(2c₀) M R < 1` has an injective X-ray transform on the shell
`r₀ ≤ |x| ≤ R`, among continuous functions. -/
theorem shell_injective_of_pieces (h4 : A4Statement) (h5 : A5ChartStatement)
    (h5g : A5GeodesicStatement)
    (h7 : A5ChartStatement → A5GeodesicStatement → A6Statement → A7Statement)
    {G : Form3D} {r₀ R c₀ C M : ℝ} (hG : SmoothMetric G) (hr₀ : 0 < r₀) (hR : r₀ < R) (hc₀ : 0 < c₀)
    (hC : 0 < C) (hM : 0 ≤ M) (hb : CollarMetricBounds G (metricDeriv G) r₀ R c₀ C M)
    (hconv : 3 / (2 * c₀) * M * R < 1) {f₁ f₂ : E3 → ℝ} (h₁ : ContinuousOn f₁ (outerShell3D r₀ R))
    (h₂ : ContinuousOn f₂ (outerShell3D r₀ R))
    (hf : ShellXRayVanishes G (metricDeriv G) r₀ R fun x => f₁ x - f₂ x) :
    Set.EqOn f₁ f₂ (outerShell3D r₀ R) := fun z hz =>
  sub_eq_zero.1 <| a7_of_pieces h4 h5 h5g h7 G r₀ R c₀ C M hG hr₀ hR hc₀ hC hM hb hconv
    (fun x => f₁ x - f₂ x) (h₁.sub h₂) hf z hz

end MathlibExt.Analysis.Scattering.ThinCapShellInjectivity3D
