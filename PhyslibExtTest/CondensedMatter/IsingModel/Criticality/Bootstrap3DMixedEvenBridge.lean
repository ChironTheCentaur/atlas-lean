/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DMixedEvenBridge
public import Mathlib

/-!
# Tests for `Criticality.Bootstrap3DMixedEvenBridge`

* The bridge at even spin, and a control: the four-term identity fails at `δ = 1` on a
  one-entry table, so it is specific to `δ = 0`.
* The even-level recursion at the stress tensor `(3, 2)` and the scalar unitarity bound
  `(1, 0)`, every even order; the large-`Δ` instance.
* `#print axioms` for all 54 declarations of the module.
* Controls: the resonances at `ℓ = 32` (level `12`) and `ℓ = 34` (level `10`) make
  `EqPivotsSymNe` false there, and the odd level-`1` pivot vanishes at the stress tensor.
-/

@[expose] public section

namespace PhyslibExtTest.Criticality.Bootstrap3DMixedEvenBridge

open StatMech.Ising.Criticality.Bootstrap3D

/-- The bridge: a spin-`2` equal-external block is a mixed block with `δ = 0`, same diagonal. -/
example {Δ : ℝ} (F : CasimirFormalBlock Δ 2) (k : ℕ) :
    (F.toMixedZero ⟨1, rfl⟩).rpCoeff k = F.levelSum k :=
  F.toMixedZero_rpCoeff _ k

example {Δ : ℝ} (F : CasimirFormalBlock Δ 4) :
    ∀ N M : ℤ, mixCasEqn Δ 4 0 F.a N M = 0 :=
  (F.toMixedZero ⟨2, rfl⟩).eqn

/-- **Control.** At `δ = 1` the four-term identity fails: on the table with a single `1` at
`(0, 0)`, the mixed equation at `(2, -2)` exceeds the four-term sum by `4 + 8Δ`. -/
example : mixCasEqn 1 0 1 (fun n m => if n = 0 ∧ m = 0 then 1 else 0) 2 (-2) ≠
    casEqn 1 0 (fun n m => if n = 0 ∧ m = 0 then 1 else 0) 2 (-2) +
      casEqn 1 0 (fun n m => if n = 0 ∧ m = 0 then 1 else 0) (2 - 1) (-2 - 1) +
      casEqn 1 0 (fun n m => if n = 0 ∧ m = 0 then 1 else 0) (2 - 1) (-2 + 1) +
      casEqn 1 0 (fun n m => if n = 0 ∧ m = 0 then 1 else 0) (2 - 2) (-2) := by
  have h := mixCasEqn_zero_eq_casEqn 1 0 (fun n m => if n = 0 ∧ m = 0 then (1 : ℝ) else 0) 2 (-2)
  rw [← h]
  simp only [mixCasEqn, mixTerm, mixCoef, mixMu, mixNu, casimir3d]
  norm_num

/-- The stress tensor: every even level is the recursion, at every order. -/
example (F : CasimirFormalBlock 3 2) (K : ℕ) {n : ℕ} (hn : n ≤ K) (hne : Even n) (m : ℤ) :
    F.a n m = F.a 0 (-2) * eqRec 3 2 n m := by
  simpa using F.a_eq_eqRec ⟨1, rfl⟩ (eqPivotsSymNe_stress K) hn hne m

/-- The stress tensor through the bridge: every even radial coefficient of the `ℤ₂`-even block. -/
example (F : CasimirFormalBlock 3 2) (k : ℕ) (hke : Even k) :
    (F.toMixedZero ⟨1, rfl⟩).rpCoeff k =
      (F.toMixedZero ⟨1, rfl⟩).a 0 (-(2 : ℕ)) * eqLevelSum 3 2 k :=
  F.toMixedZero_rpCoeff_eq ⟨1, rfl⟩ (eqPivotsSymNe_stress k) le_rfl hke

/-- The scalar unitarity bound `Δ = 1` and a spin-`30` current, all orders. -/
example (K : ℕ) : EqPivotsSymNe 1 0 K := by
  simpa using eqPivotsSymNe_unitarity (ℓ := 0) ⟨0, rfl⟩ (by norm_num) K

example (K : ℕ) : EqPivotsSymNe 31 30 K := by
  have h := eqPivotsSymNe_unitarity (ℓ := 30) ⟨15, rfl⟩ le_rfl K
  norm_num at h
  exact h

/-- Large `Δ`: spin `4` at `Δ = 6` (`> (20 + 2)/4`). -/
example (K : ℕ) : EqPivotsSymNe 6 4 K :=
  eqPivotsSymNe_of_large (by norm_num) K

/-- **Controls.** The unitarity statement cannot extend to `ℓ = 32` or `ℓ = 34`. -/
example : ¬ EqPivotsSymNe 33 32 12 :=
  fun h => (eqPivotsSymNe_iff 33 32 12).mp h eqResonantK_unitarity_32

example : ¬ EqPivotsSymNe 35 34 10 :=
  fun h => (eqPivotsSymNe_iff 35 34 10).mp h eqResonantK_unitarity_34

/-- **Control.** At the stress tensor the odd level-`1` pivot at `m = -1` vanishes, so the
recursion could not be run through odd levels. -/
example : eqPivotL 3 2 1 (-1) = 0 := by
  have h := eqPivotL_conserved 2
  norm_num at h
  exact h

/-! Axiom audit of every declaration of the module (std axioms expected). -/

#print axioms mixCasEqn_zero_eq_casEqn
#print axioms rpPref_zero_succ
#print axioms CasimirFormalBlock.toMixedZero
#print axioms CasimirFormalBlock.toMixedZero_a
#print axioms CasimirFormalBlock.toMixedZero_levelSum
#print axioms CasimirFormalBlock.toMixedZero_rpCoeff
#print axioms eqPivotL
#print axioms eqPivotR
#print axioms casTerm_pivotL
#print axioms casTerm_pivotR
#print axioms eqCasEqn_sub_mul
#print axioms casEqn_topL
#print axioms casEqn_topR
#print axioms eqSlot
#print axioms eqSlotR
#print axioms eqSet
#print axioms eqStepL
#print axioms eqStepR
#print axioms eqFillL
#print axioms eqFillR
#print axioms eqLevel
#print axioms eqTable
#print axioms eqRec
#print axioms eqLevelSum
#print axioms eqRes
#print axioms EqPivotsSymNe
#print axioms eqResonantK
#print axioms eqSupp
#print axioms EqInv
#print axioms eqInv_congr
#print axioms eqInv_set
#print axioms eqInv_low
#print axioms eqInv_valL
#print axioms eqInv_valR
#print axioms eqInv_zero
#print axioms eqInv_fillL
#print axioms eqInv_fillR
#print axioms eqInv_next
#print axioms eqInv_level0
#print axioms eqPivotL_ne_of
#print axioms eqPivotR_ne_of
#print axioms eqInv_level
#print axioms eqInv_table
#print axioms CasimirFormalBlock.a_eq_eqRec
#print axioms CasimirFormalBlock.levelSum_eq_eqLevelSum
#print axioms CasimirFormalBlock.toMixedZero_rpCoeff_eq
#print axioms eqPivotsSymNe_iff
#print axioms eqPivotsSymNe_of_large
#print axioms unitarity_res_core
#print axioms eqPivotsSymNe_unitarity
#print axioms eqPivotsSymNe_stress
#print axioms eqResonantK_unitarity_32
#print axioms eqResonantK_unitarity_34
#print axioms eqPivotL_conserved

end PhyslibExtTest.Criticality.Bootstrap3DMixedEvenBridge
