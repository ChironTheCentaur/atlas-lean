/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.FibreSphericalHarmonicsSplit3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D

/-- The H3 statement, pinned. -/
example {μ : Ed 3 → ℝ} (hμ : ContDiff ℝ 2 μ) (Ω : Set (Ed 3)) : ModeSplitX μ fibreProj Ω :=
  modeSplitX_fibreProj hμ Ω

/-- The pointwise split of one mode, pinned. -/
example {μ : Ed 3 → ℝ} (hμ : ContDiff ℝ 2 μ) {u : Phase 3 → ℝ} (hu : ContDiff ℝ 2 u) {a : ℝ}
    (ha : 0 < a) (hz : ∀ x ξ, ‖ξ‖ < a → u (x, ξ) = 0) {k : ℕ} (hk : 1 ≤ k) (p : Phase 3) :
    geoX μ (fibreProj k u) p = modeXplus μ fibreProj k u p + modeXminus μ fibreProj k u p :=
  geoX_fibreProj_eq_add hμ hu ha hz hk p

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.modeSplitX_fibreProj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms modeSplitX_fibreProj

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.geoX_fibreProj_eq_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms geoX_fibreProj_eq_add

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.mode_inputs_fibreProj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mode_inputs_fibreProj

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.fibreProj_geoX_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fibreProj_geoX_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.fibreProj_zero_geoX_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fibreProj_zero_geoX_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.integral_sphere_ibp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_sphere_ibp

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.integral_geoX_sphere_core' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_geoX_sphere_core

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.eq_on_sphere_of_sphProjPoly' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_on_sphere_of_sphProjPoly
