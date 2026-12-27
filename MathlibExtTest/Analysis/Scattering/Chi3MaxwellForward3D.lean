/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.Chi3MaxwellForward3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.Chi3MaxwellForward3D`

Axiom guards for the forward problem (rung R1 of the χ⁽³⁾ line), `rfl` twins of the tensor term,
and the final statement against the frozen `IsSmallSolT`.
-/

open Set Real
open MathlibExt.Analysis.Scattering.QuadGradForward3D
open MathlibExt.Analysis.Scattering.QuadGradStability3D
open MathlibExt.Analysis.Scattering.QuasiTensorForward3D
open MathlibExt.Analysis.Scattering.KerrMaxwellStability3D
open MathlibExt.Analysis.Scattering.KerrMaxwellForward3D
open MathlibExt.Analysis.Scattering.Chi3MaxwellStability3D
open MathlibExt.Analysis.Scattering.Chi3MaxwellForward3D

/--
info: 'MathlibExt.Analysis.Scattering.Chi3MaxwellForward3D.exists_fixedPoint_PhiC' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_fixedPoint_PhiC

/--
info: 'MathlibExt.Analysis.Scattering.Chi3MaxwellForward3D.chi3_eq_of_fixed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms chi3_eq_of_fixed

/--
info: 'MathlibExt.Analysis.Scattering.Chi3MaxwellForward3D.exists_isSmallSolC_of_rep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_isSmallSolC_of_rep

/--
info: 'MathlibExt.Analysis.Scattering.Chi3MaxwellForward3D.exists_cFwdData' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_cFwdData

/--
info: 'MathlibExt.Analysis.Scattering.Chi3MaxwellForward3D.exists_isSmallSolC_C4_radius' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_isSmallSolC_C4_radius

/--
info: 'MathlibExt.Analysis.Scattering.Chi3MaxwellForward3D.exists_isSmallSolC' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_isSmallSolC

example (U : VC) (j k m : Fin 3) : cubC U j k m = cvw2 (cvw2 (U j) (conjL (U k))) (U m) := rfl
example (d : CFwdData) (a : VC) (l : Fin 3) :
    FC d a l = ∑ j, ∑ k, ∑ m, cvw2 (d.xt l j k m) (cubC (UK d.base a) j k m) := rfl
example (d : CFwdData) (a : VC) : PhiC d a = -LinvV d.base (RV (FC d a)) := rfl

/-- The forward problem in the frozen statement's terms. -/
example {a : ℝ} (ha : 0 < a) (ha2 : a < π / 2) (M : ℝ) {k : ℝ} (hk : 0 < k)
    (hk2 : ∃ m : ℤ, k ^ 2 = m + 1 / 2) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ ∀ χ : Tens4, TClass a M χ → ∀ v : VF, IsMaxData k v →
      C4LeV v ρ₁ → ∃ u, IsSmallSolT χ k r₀ v u :=
  exists_isSmallSolC ha ha2 M hk hk2 hr₀
