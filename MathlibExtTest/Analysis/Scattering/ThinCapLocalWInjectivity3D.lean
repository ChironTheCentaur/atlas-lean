/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.ThinCapLocalWInjectivity3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.ThinCapLocalWInjectivity3D`

Axiom guards on `localW` and `local_wchord_transfer`, and a check that `localW` at `N = 1`,
`W = id` (through `localW_id`) gives the conclusion of `local_injective` from its hypotheses.
-/

open MeasureTheory Set Metric Real
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D hiding E3
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.GeodesicFlowC2Dependence3D
open MathlibExt.Analysis.Scattering.ThinCapDefs3D
open MathlibExt.Analysis.Scattering.ThinCapLocalInjectivity3D
open MathlibExt.Analysis.Scattering.ThinCapLocalAttDefs3D
open MathlibExt.Analysis.Scattering.ThinCapLocalWInjectivity3D

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapLocalWInjectivity3D.localW' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms localW

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapLocalWInjectivity3D.local_wchord_transfer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms local_wchord_transfer

/-- `localW` at the identity weight is unweighted local injectivity. -/
example {G : Form3D} {r₀ R c₀ C M ε : ℝ} {p : E3}
    (hG : SmoothMetric G) (hr₀ : 0 < r₀) (hr₀R : r₀ < R) (hc₀ : 0 < c₀) (hC : 0 < C)
    (hM : 0 ≤ M) (hg : CollarMetricBounds G (metricDeriv G) r₀ R c₀ C M)
    (hconv : 3 / (2 * c₀) * M * R < 1) (hp : ‖p‖ = R) (hε : 0 < ε) {f : E3 → ℝ}
    (hfc : ContinuousOn f (outerShell3D r₀ R)) (hI : LocalShellXRayVanishes G r₀ R p ε f) :
    ∃ δ > 0, ∀ z ∈ ball p δ ∩ outerShell3D r₀ R, f z = 0 :=
  localW_id localW hG hr₀ hr₀R hc₀ hC hM hg hconv hp hε hfc hI
