/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.NormalTangentialCoiso3D

/-!
# Tests for `NormalTangentialCoiso3D` (W6c-1, W6c-2: `v_T` and the coisotropic bound)
-/

namespace MathlibExtTest.Analysis.Scattering.NormalTangentialCoiso3D

open MathlibExt.Analysis.Scattering.NormalTangentialCoiso3D
open MathlibExt.Analysis.Scattering.FrozenHodgeGrad3D (E3)
open MathlibExt.Analysis.Scattering.NormalGaugeSpaces3D (symXiF sobWt)

/-- `β = 0` is allowed (planner RULING 26): W6c-1 pointwise at `F = 1`. -/
example {ν : E3} {U VT : C2} {VN : ℂ}
    (h : ((1 / 2 : ℂ) * symXiF 1 ν + 0) • VT = -U - ((1 / 2 : ℂ) * VN) • etaVec ν) :
    sobWt 1 (-1) ν * ‖VT‖ ^ 2 + sobWt 1 (-1) ν * aSym ν ^ 2 * ‖VT‖ ^ 2 +
        sobWt 1 (-1) ν * aSym ν ^ 4 * ‖VT‖ ^ 2 ≤
      96 * ‖U‖ ^ 2 + 16 * ‖VN‖ ^ 2 + 8 * (aSym ν ^ 2 * ‖VN‖ ^ 2) :=
  vT_pointwise le_rfl (by simp) h

/-- The largest admissible `β`, `‖β‖ = F/4`, at `F = 4`. -/
example {ν : E3} {U VT : C2} {VN : ℂ}
    (h : ((1 / 2 : ℂ) * symXiF 4 ν + 1) • VT = -U - ((1 / 2 : ℂ) * VN) • etaVec ν) :
    MathlibExt.Analysis.Scattering.NormalGaugeSpaces3D.xiSq 4 ν * ‖VT‖ ^ 2 ≤
      32 * ‖U‖ ^ 2 + 8 * ‖etaVec ν‖ ^ 2 * ‖VN‖ ^ 2 :=
  xiSq_mul_vT_le (by norm_num) (by norm_num) h

/-- `sym(η ⊗ v)` has Frobenius norm at most `|η||v|` (equality for `η ∥ v`). -/
example (η v : C2) : ‖symTT η v‖ ≤ ‖η‖ * ‖v‖ := norm_symTT_le η v

/--
info: 'MathlibExt.Analysis.Scattering.NormalTangentialCoiso3D.vT_pointwise' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms vT_pointwise

/--
info: 'MathlibExt.Analysis.Scattering.NormalTangentialCoiso3D.vT_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms vT_bound

/--
info: 'MathlibExt.Analysis.Scattering.NormalTangentialCoiso3D.uTT_pointwise' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms uTT_pointwise

/--
info: 'MathlibExt.Analysis.Scattering.NormalTangentialCoiso3D.uTT_bound_of_vT' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms uTT_bound_of_vT

/--
info: 'MathlibExt.Analysis.Scattering.NormalTangentialCoiso3D.uTT_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms uTT_bound

/--
info: 'MathlibExt.Analysis.Scattering.NormalTangentialCoiso3D.vT_fails_F_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms vT_fails_F_zero

/--
info: 'MathlibExt.Analysis.Scattering.NormalTangentialCoiso3D.not_vT_bound_without_D0VN' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms not_vT_bound_without_D0VN

end MathlibExtTest.Analysis.Scattering.NormalTangentialCoiso3D
