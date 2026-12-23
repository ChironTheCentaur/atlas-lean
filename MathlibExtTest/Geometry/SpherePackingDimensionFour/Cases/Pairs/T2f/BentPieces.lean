/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.BentPieces

/-! Tests of `MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.BentPieces`: the
number of floors' branches per tuple type is the deposit's (`mark_domains`: one for `00` and `000`,
two for `01`, `11`, `001`, `011`), the bent cap has two parts when `γ ≠ 0` and one when `γ = 0`
(`cap_parts`), and every theorem uses only the standard axioms. -/

open D4Packing.CasePairs.T2f

example (h : Fin 2 → ℝ) (ℓ0 ℓ : ℝ) : (markBranches ![0, 0] h ℓ0 ℓ).length = 1 := by
  simp [markBranches, List.finRange_succ]
example (h : Fin 2 → ℝ) (ℓ0 ℓ : ℝ) : (markBranches ![0, 1] h ℓ0 ℓ).length = 2 := by
  simp [markBranches, List.finRange_succ]
example (h : Fin 2 → ℝ) (ℓ0 ℓ : ℝ) : (markBranches ![1, 1] h ℓ0 ℓ).length = 2 := by
  simp [markBranches, List.finRange_succ]
example (h : Fin 2 → ℝ) (ℓ0 ℓ : ℝ) : (markBranches ![0, 0, 0] h ℓ0 ℓ).length = 1 := by
  simp [markBranches, List.finRange_succ]
example (h : Fin 2 → ℝ) (ℓ0 ℓ : ℝ) : (markBranches ![0, 0, 1] h ℓ0 ℓ).length = 2 := by
  simp [markBranches, List.finRange_succ]
example (h : Fin 2 → ℝ) (ℓ0 ℓ : ℝ) : (markBranches ![0, 1, 1] h ℓ0 ℓ).length = 2 := by
  simp [markBranches, List.finRange_succ]
example (h : Fin 2 → ℝ) (b w γ : Fin 2 → Fin 2 → ℝ) (r s : Fin 2) (hγ : γ r s ≠ 0) :
    (capParts h b w γ r s (0 : Fin 3) 1).length = 2 := by
  simp [capParts, hγ]
example (h : Fin 2 → ℝ) (b w γ : Fin 2 → Fin 2 → ℝ) (r s : Fin 2) (hγ : γ r s = 0) :
    (capParts h b w γ r s (0 : Fin 3) 1).length = 1 := by
  simp [capParts, hγ]

/--
info:
'D4Packing.CasePairs.T2f.exists_branch'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.CasePairs.T2f.exists_branch

/--
info:
'D4Packing.CasePairs.T2f.exists_capPart'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.CasePairs.T2f.exists_capPart

/--
info:
'D4Packing.CasePairs.T2f.floorOK_pair'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.CasePairs.T2f.floorOK_pair

/--
info:
'D4Packing.CasePairs.T2f.floorOK_triple'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.CasePairs.T2f.floorOK_triple

/--
info:
'D4Packing.CasePairs.T2f.bentPairBound_of_pieces'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.CasePairs.T2f.bentPairBound_of_pieces

/--
info:
'D4Packing.CasePairs.T2f.bentTripleBound_of_pieces'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.CasePairs.T2f.bentTripleBound_of_pieces

/--
info:
'D4Packing.CasePairs.T2f.domainsContain_bentD'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.CasePairs.T2f.domainsContain_bentD

/--
info:
'D4Packing.CasePairs.T2f.rowsBounded_bent'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.CasePairs.T2f.rowsBounded_bent

