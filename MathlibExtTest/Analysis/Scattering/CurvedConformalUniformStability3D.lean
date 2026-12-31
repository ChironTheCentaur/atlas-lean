/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.CurvedConformalUniformStability3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.CurvedConformalUniformStability3D`

Statement-stage tests (no proof of the stability yet):
* the `δ = 0` case of the closeness is `SameShellLensData`;
* the zero factor meets every hypothesis on `f` (the class is not empty);
* axiom guards for the proved lemmas.
-/

namespace MathlibExtTest.Analysis.Scattering.CurvedConformalUniformStability3D

open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D (Form3D)
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D (SameShellLensData)
open MathlibExt.Analysis.Scattering.GeodesicFlowC2Dependence3D (metricDeriv)
open MathlibExt.Analysis.Scattering.ConformalOuterShellLayerPeeling3D (conformalChange)
open MathlibExt.Analysis.Scattering.CurvedConformalWitness3D (conformalChange_zero)
open MathlibExt.Analysis.Scattering.CurvedConformalUniformStability3D

example (g₁ g₂ : Form3D) (D₁ D₂) (r₀ R : ℝ) :
    ShellLensDataClose g₁ g₂ D₁ D₂ r₀ R 0 ↔ SameShellLensData g₁ g₂ D₁ D₂ r₀ R :=
  shellLensDataClose_zero_iff g₁ g₂ D₁ D₂ r₀ R

/-- The zero factor meets every hypothesis on `f`, for any `δ ≥ 0`. -/
example (g₁ : Form3D) (r₀ R M_f δ : ℝ) (hM : 0 ≤ M_f) (hδ : 0 ≤ δ) :
    C5Bounded (fun _ => (0 : ℝ)) M_f ∧
      ShellLensDataClose g₁ (conformalChange (fun _ => (0 : ℝ)) g₁) (metricDeriv g₁)
        (metricDeriv (conformalChange (fun _ => (0 : ℝ)) g₁)) r₀ R δ := by
  refine ⟨c5Bounded_zero hM, ?_⟩
  rw [conformalChange_zero]
  exact shellLensDataClose_self _ _ _ _ hδ

/--
info: 'MathlibExt.Analysis.Scattering.CurvedConformalUniformStability3D.shellLensDataClose_zero_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms shellLensDataClose_zero_iff

/--
info: 'MathlibExt.Analysis.Scattering.CurvedConformalUniformStability3D.ShellLensDataClose.mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms ShellLensDataClose.mono

/--
info: 'MathlibExt.Analysis.Scattering.CurvedConformalUniformStability3D.shellLensDataClose_self' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms shellLensDataClose_self

/--
info: 'MathlibExt.Analysis.Scattering.CurvedConformalUniformStability3D.c5Bounded_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms c5Bounded_zero

end MathlibExtTest.Analysis.Scattering.CurvedConformalUniformStability3D
