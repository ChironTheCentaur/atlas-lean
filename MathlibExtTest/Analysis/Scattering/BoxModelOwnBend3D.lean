/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.BoxModelOwnBend3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.BoxModelOwnBend3D`
-/

namespace MathlibExtTest.BoxModelOwnBend3D

open MathlibExt.Analysis.Scattering.BoxModelOwnBend3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- Control: a map with zero second derivative at the diagonal has zero own bend. -/
example (a : ℝ) (z : E3) (θ : ℝ) :
    ownKappa a (fun p : E3 × E3 => p.2 - p.1) z θ = 0 := by
  have h : ∀ u v, bil (fun p : E3 × E3 => p.2 - p.1) z u v = 0 := by
    intro u v
    have hf : fderiv ℝ (fun p : E3 × E3 => p.2 - p.1) =
        fun _ => (ContinuousLinearMap.snd ℝ E3 E3 - ContinuousLinearMap.fst ℝ E3 E3) := by
      funext q
      exact ((ContinuousLinearMap.snd ℝ E3 E3 - ContinuousLinearMap.fst ℝ E3 E3).hasFDerivAt).fderiv
    rw [bil_apply, hf]; simp
  by_cases ha : a = 0
  · subst ha; simp [ownKappa, MathlibExt.Analysis.Scattering.LaunchKernelFrozen3D.kθ,
      MathlibExt.Analysis.Scattering.ScatteringTensorSymbol3D.bendForm, ownA₁, ownA₂, ownB]
  · rw [ownKappa_eq ha, h]; simp

/-- info:
'MathlibExt.Analysis.Scattering.BoxModelOwnBend3D.box_model_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms box_model_le

/-- info:
'MathlibExt.Analysis.Scattering.BoxModelOwnBend3D.box_model_fderiv_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms box_model_fderiv_le

/-- info:
'MathlibExt.Analysis.Scattering.BoxModelOwnBend3D.normalFn_ownKappa'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms normalFn_ownKappa

/-- info:
'MathlibExt.Analysis.Scattering.BoxModelOwnBend3D.ownKappa_pos'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ownKappa_pos

/-- info:
'MathlibExt.Analysis.Scattering.BoxModelOwnBend3D.contDiffAt_ownKappa'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms contDiffAt_ownKappa

end MathlibExtTest.BoxModelOwnBend3D
