/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ThinCapA2Proof3D
public import MathlibExt.Analysis.Scattering.ThinCapChart3D
public import MathlibExt.Analysis.Scattering.ThinCapCoercivity3D
public import MathlibExt.Analysis.Scattering.ThinCapCurvedKernel3D
public import MathlibExt.Analysis.Scattering.ThinCapDifferenceKernel3D
public import MathlibExt.Analysis.Scattering.ThinCapTransferCover3D

/-!
# Injectivity of the X-ray transform of a curved shell, from the thin-cap pieces (`BR-13`)

The pieces `A1` to `A7` of `ThinCapDefs3D` put together. Each of them is proved in its own module,
so the results here have no hypothesis besides those on the metric and the functions.

## Main results

* `a6_proved`: coercivity on thin caps;
* `a7_proved`: injectivity on the shell;
* `shell_injective`: the same for one metric, with the conclusion written out for two functions.

`a6_of_a4`, `a7_of_a4` and `shell_injective_of_a4` keep the bound `A4Statement` of the difference
of the curved and the flat cap kernel as a hypothesis.

## What is assumed of the metric

The metric is `C³`, symmetric and positive on all of `ℝ³` (`SmoothMetric`), and the convexity
condition `3/(2c₀) M R < 1` holds with the bounds of the metric on the shell. The geodesic equation
is written with the form `koszulForm`, which gives the geodesics of the metric only if the metric
is symmetric. Symmetry is assumed at every point (`SmoothMetric.symm`), so also wherever the
geodesics run.

The conclusion is a uniqueness statement for continuous functions. No stability is claimed. The
data are the integrals over the geodesics that stay in the shell and have both ends on `|x| = R`.

## References

No mathematical novelty is claimed. The strategy is that of Uhlmann and Vasy: local injectivity
near a strictly convex boundary point, then a global result by layer stripping along a foliation
by strictly convex hypersurfaces. Those papers work with smooth metrics and assume the convex
foliation geometrically. Here the class of metrics is wider in regularity (`C³`) and
narrower in geometry: the foliation is by the spheres `|x| = const`, and its convexity comes from
the explicit gradient smallness `3/(2c₀) M R < 1` instead. The data are also only the chords in
the shell.

* G. Uhlmann, A. Vasy, *The inverse problem for the local geodesic ray transform*, Invent. Math.
  205 (2016), 83-120, doi:10.1007/s00222-015-0631-7, arXiv:1210.2084.
* P. Stefanov, G. Uhlmann, A. Vasy, *Boundary rigidity with partial data*, J. Amer. Math. Soc. 29
  (2016), 299-332, doi:10.1090/jams/846, arXiv:1306.2995 (the global step under a convex
  foliation, there for lens data of a conformal factor).
* A. Vasy, *A semiclassical approach to geometric X-ray transforms in the presence of convexity*,
  arXiv:2012.14307.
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
open MathlibExt.Analysis.Scattering.ThinCapChart3D
open MathlibExt.Analysis.Scattering.ThinCapCoercivity3D
open MathlibExt.Analysis.Scattering.ThinCapCurvedKernel3D
open MathlibExt.Analysis.Scattering.ThinCapDifferenceKernel3D
open MathlibExt.Analysis.Scattering.ThinCapTransferCover3D

namespace MathlibExt.Analysis.Scattering.ThinCapShellInjectivity3D

/-- **Coercivity on thin caps needs only the bound of the difference kernel** (`A4`). -/
theorem a6_of_a4 (h4 : A4Statement) : A6Statement := lensCapCoercivity_of_pieces (a3 a2) h4

/-- **Injectivity on a curved shell needs only the bound of the difference kernel** (`A4`). -/
theorem a7_of_a4 (h4 : A4Statement) : A7Statement := a7 a5_chart a5_geodesic (a6_of_a4 h4)

/-- `a7_of_a4` for one metric: a `C³` metric on `ℝ³` whose spheres `|x| = r`, `r₀ < r ≤ R`, are
strictly convex by the condition `3/(2c₀) M R < 1` has an injective X-ray transform on the shell
`r₀ ≤ |x| ≤ R`, among continuous functions. -/
theorem shell_injective_of_a4 (h4 : A4Statement)
    {G : Form3D} {r₀ R c₀ C M : ℝ} (hG : SmoothMetric G) (hr₀ : 0 < r₀) (hR : r₀ < R) (hc₀ : 0 < c₀)
    (hC : 0 < C) (hM : 0 ≤ M) (hb : CollarMetricBounds G (metricDeriv G) r₀ R c₀ C M)
    (hconv : 3 / (2 * c₀) * M * R < 1) {f₁ f₂ : E3 → ℝ} (h₁ : ContinuousOn f₁ (outerShell3D r₀ R))
    (h₂ : ContinuousOn f₂ (outerShell3D r₀ R))
    (hf : ShellXRayVanishes G (metricDeriv G) r₀ R fun x => f₁ x - f₂ x) :
    Set.EqOn f₁ f₂ (outerShell3D r₀ R) := fun z hz =>
  sub_eq_zero.1 <| a7_of_a4 h4 G r₀ R c₀ C M hG hr₀ hR hc₀ hC hM hb hconv
    (fun x => f₁ x - f₂ x) (h₁.sub h₂) hf z hz

/-- **Coercivity on thin caps** (`A6`). -/
theorem a6_proved : A6Statement := a6_of_a4 a4

/-- **Injectivity of the X-ray transform on a curved shell** (`A7`). -/
theorem a7_proved : A7Statement := a7_of_a4 a4

/-- **Injectivity of the X-ray transform on a curved shell, for one metric.** Let `G` be a `C³`
metric on `ℝ³`, symmetric and positive at every point (`hG`), with the bounds `c₀`, `C`, `M` on the
shell `r₀ ≤ |x| ≤ R` and with `3/(2c₀) M R < 1`, which makes the spheres `|x| = r`, `r₀ < r ≤ R`,
strictly convex. If two functions continuous on the shell have the same integral over every
geodesic of `G` that stays in the shell and has both ends on `|x| = R`, they agree on the shell.

Symmetry of `G` is needed for `koszulForm` to give the geodesics of `G`. It is part of `hG`, for
every point of `ℝ³`. -/
theorem shell_injective
    {G : Form3D} {r₀ R c₀ C M : ℝ} (hG : SmoothMetric G) (hr₀ : 0 < r₀) (hR : r₀ < R) (hc₀ : 0 < c₀)
    (hC : 0 < C) (hM : 0 ≤ M) (hb : CollarMetricBounds G (metricDeriv G) r₀ R c₀ C M)
    (hconv : 3 / (2 * c₀) * M * R < 1) {f₁ f₂ : E3 → ℝ} (h₁ : ContinuousOn f₁ (outerShell3D r₀ R))
    (h₂ : ContinuousOn f₂ (outerShell3D r₀ R))
    (hf : ShellXRayVanishes G (metricDeriv G) r₀ R fun x => f₁ x - f₂ x) :
    Set.EqOn f₁ f₂ (outerShell3D r₀ R) :=
  shell_injective_of_a4 a4 hG hr₀ hR hc₀ hC hM hb hconv h₁ h₂ hf

end MathlibExt.Analysis.Scattering.ThinCapShellInjectivity3D
