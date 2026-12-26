/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.QuasiTensorPolar3D

/-!
# Tests for Lemmas E′ and P′ of the quasilinear tensor line (rung R3)

Axiom guards for the main results of `QuasiTensorPolar3D`.
-/

open Real
open MathlibExt.Analysis.Scattering.QuadGradForward3D
open MathlibExt.Analysis.Scattering.QuadGradStability3D
open MathlibExt.Analysis.Scattering.QuasiTensorStability3D
open MathlibExt.Analysis.Scattering.QuasiTensorForward3D

/--
info: 'MathlibExt.Analysis.Scattering.QuasiTensorForward3D.exists_isSmallSolT_C4_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_isSmallSolT_C4_bound

/--
info: 'MathlibExt.Analysis.Scattering.QuasiTensorForward3D.lemmaET' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms lemmaET

/--
info: 'MathlibExt.Analysis.Scattering.QuasiTensorForward3D.abs_pairingT_le_of_dataClose' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_pairingT_le_of_dataClose

/--
info: 'MathlibExt.Analysis.Scattering.QuasiTensorForward3D.lemmaPT' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms lemmaPT

/-- The trilinear form is the integral of `∇v₀ᵀ A₁ ∇(v₁v₂)`, split by the product rule. -/
example {N : ℕ} (P : TCoeff (N + 1)) (v₀ v₁ v₂ : R3 → ℝ) :
    tTrilin P v₀ v₁ v₂ = ∫ x in cubeQ, ∑ i, ((∑ j, v₁ x * P 0 i j x * pd j v₂ x) +
      ∑ j, v₂ x * P 0 i j x * pd j v₁ x) * pdW i v₀ x := rfl
