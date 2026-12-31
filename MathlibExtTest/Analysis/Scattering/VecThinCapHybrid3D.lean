/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.VecThinCapHybrid3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.VecThinCapHybrid3D`

Axiom guards, and the instance check: for the identity chart, the hypothesis of `V5Statement` is
#1600's `VecLensCapCoercivity` at the same shell, so the Euclidean estimate at `r_c - δ` is an
instance of it.
-/

open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D (Form3D)
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.VecLensCapCarlemanInjectivity3D
open MathlibExt.Analysis.Scattering.VecThinCapHybrid3D

/-- An estimate of #1600's kind at the shell `r_c - δ` is `V5`'s hypothesis for the identity
chart. -/
example (G : Form3D) (DG : E3 → E3 → E3 → E3 →L[ℝ] ℝ) (DΦ₂ : Weight) (r_c δ R' ρ η : ℝ)
    (x₁ : E3) (h : VecLensCapCoercivity G DG DΦ₂ (r_c - δ) R' x₁ 1 ρ η) :
    HybridCoercivity G DG DΦ₂ (r_c - δ) R' (OpenPartialHomeomorph.refl E3) G x₁ ρ η :=
  (hybridCoercivity_refl_iff G DG DΦ₂ (r_c - δ) R' x₁ ρ η).2 h

/--
info: 'MathlibExt.Analysis.Scattering.VecThinCapHybrid3D.projPL_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms projPL_apply

/--
info: 'MathlibExt.Analysis.Scattering.VecThinCapHybrid3D.pullField_refl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pullField_refl

/--
info: 'MathlibExt.Analysis.Scattering.VecThinCapHybrid3D.chartLaunch_refl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms chartLaunch_refl

/--
info: 'MathlibExt.Analysis.Scattering.VecThinCapHybrid3D.hybridCapForm_refl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hybridCapForm_refl

/--
info: 'MathlibExt.Analysis.Scattering.VecThinCapHybrid3D.hybridCoercivity_refl_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hybridCoercivity_refl_iff

/--
info: 'MathlibExt.Analysis.Scattering.VecThinCapHybrid3D.a2Statement_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms a2Statement_iff
/--
info: 'MathlibExt.Analysis.Scattering.VecThinCapHybrid3D.chartChordMaps_refl_euclid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms chartChordMaps_refl_euclid
