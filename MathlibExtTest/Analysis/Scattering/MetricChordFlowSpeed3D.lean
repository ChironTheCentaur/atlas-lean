/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.MetricChordFlowSpeed3D

/-!
# Tests for `MetricChordFlowSpeed3D`

A negative control (the inverse relation removed: the same closing term fails) and the audit of
axioms.
-/

open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D (Form3D CollarMetricBounds)
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D (outerShell3D)
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D (E3)
open MathlibExt.Analysis.Scattering.SUVHamiltonianIdentity3D
open MathlibExt.Analysis.Scattering.MetricChordFlowSpeed3D

noncomputable section

namespace MathlibExtTest.Analysis.Scattering.MetricChordFlowSpeed3D

example {g₁ g₂ : Form3D} {Dg₁ Dg₂ : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {r₀ R c₀ C M c₀' C' M' : ℝ}
    {Gm₂ : CoMetric3D} (hc₀ : 0 < c₀) (hc₀' : 0 < c₀')
    (hg₁ : CollarMetricBounds g₁ Dg₁ r₀ R c₀ C M) (hg₂ : CollarMetricBounds g₂ Dg₂ r₀ R c₀' C' M')
    (hLM : ∀ x ξ, g₂ x (Gm₂ x ξ) = ξ) {x : E3} (hx : x ∈ outerShell3D r₀ R) {v : E3}
    (hv : g₁ x v v = 1) : ‖Gm₂ x (g₁ x v)‖ ≤ mixedV c₀ c₀' C := by
  fail_if_success
    (clear hLM
     exact speed_mixed hc₀ hc₀' hg₁ hg₂ (by assumption) hx hv)
  exact speed_mixed hc₀ hc₀' hg₁ hg₂ hLM hx hv

/--
info: 'MathlibExt.Analysis.Scattering.MetricChordFlowSpeed3D.suv_identity_u_of_metric' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms suv_identity_u_of_metric

/--
info: 'MathlibExt.Analysis.Scattering.MetricChordFlowSpeed3D.norm_mixed_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_mixed_le

end MathlibExtTest.Analysis.Scattering.MetricChordFlowSpeed3D

end
