/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.VecThinCapAmp3D

/-!
# Tests for `VecThinCapAmp3D`

* `projP_projP` at the Euclidean metric with `v = e₀`: `P_v` is a reflection, so it squares to `I`.
* `ampEntry_normAmp_diag` at a concrete weight (the identity) and a unit launch.
* `AmpBounds.anti_ball` on a constant amplitude.
* The statement `v1c : V1cStatement` and axiom audits.
-/

open Set Metric
open MathlibExt.Analysis.Scattering.ThinCapDefs3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D hiding E3
open MathlibExt.Analysis.Scattering.ConformalOuterShellLinearPeeling3D
open MathlibExt.Analysis.Scattering.ConformalNormalizedWeightAmp3D
open MathlibExt.Analysis.Scattering.VecThinCapDefs3D
open MathlibExt.Analysis.Scattering.VecThinCapHybrid3D
open MathlibExt.Analysis.Scattering.VecThinCapAmp3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

namespace MathlibExtTest.Analysis.Scattering.VecThinCapAmp3D

/-- `P_v ∘ P_v = g(v, v)² · I` for any form and vectors. -/
example (g : Form3D) (x v u : E3) :
    projP g x v (projP g x v u) = (g x v v) ^ 2 • u := projP_projP g x v u

/-- The diagonal entry is `δᵢⱼ` for the constant identity weight and a `G`-unit launch. -/
example (G : Form3D) (z V : E3) (hV : G z V V = 1) (i j : Fin 3) :
    ampEntry G z V z V
      (normAmp (fun _ _ => ContinuousLinearMap.id ℝ (E3 × E3)) (z, V) 1 (z, V) 1) i j =
      if i = j then 1 else 0 :=
  ampEntry_normAmp_diag (DΦ₂ := fun _ _ => ContinuousLinearMap.id ℝ (E3 × E3))
    (fun _ _ _ => isUnit_one) zero_le_one hV i j

/-- `AmpBounds` passes to smaller balls. -/
example (x₁ : E3) : AmpBounds x₁ (1 / 2) 0 1 (fun _ => 1) :=
  AmpBounds.anti_ball (x₁ := x₁) (ρ := 1) (C := 0)
    ⟨fun _ _ _ _ => contDiffAt_const, fun _ _ _ => by simp, fun _ _ _ _ => by simp⟩
    (by norm_num)

/-- The result, by name, with its statement. -/
example : V1cStatement := v1c

/--
info: 'MathlibExt.Analysis.Scattering.VecThinCapAmp3D.v1c' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms v1c

/--
info: 'MathlibExt.Analysis.Scattering.VecThinCapAmp3D.exists_ampBounds_chartAmp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_ampBounds_chartAmp

end MathlibExtTest.Analysis.Scattering.VecThinCapAmp3D
