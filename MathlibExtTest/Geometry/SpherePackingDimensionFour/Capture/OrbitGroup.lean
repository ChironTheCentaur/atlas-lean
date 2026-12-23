/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.OrbitGroup

@[expose] public section

/-!
# Tests for `Capture.OrbitGroup`

Axiom audit of `MathlibExt.Geometry.SpherePackingDimensionFour.Capture.OrbitGroup`: each proved
declaration uses only `propext`, `Classical.choice` and `Quot.sound`. Then two checks that the
entrywise comparisons of the tree and closure checks can fail, and the closure under a product of
generators.
-/

/--
info:
'D4Packing.Capture.Files.ball_four'
depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.ball_four

/--
info:
'D4Packing.Capture.Files.act_eq_of_agree'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.act_eq_of_agree

/--
info:
'D4Packing.Capture.Files.root_ok'
depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.root_ok

/--
info:
'D4Packing.Capture.Files.tree_ok0'
depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.tree_ok0

/--
info:
'D4Packing.Capture.Files.tree_ok1'
depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.tree_ok1

/--
info:
'D4Packing.Capture.Files.tree_ok2'
depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.tree_ok2

/--
info:
'D4Packing.Capture.Files.tree_ok3'
depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.tree_ok3

/--
info:
'D4Packing.Capture.Files.tree_ok'
depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.tree_ok

/--
info:
'D4Packing.Capture.Files.Yq_gsym'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.Yq_gsym

/--
info:
'D4Packing.Capture.Files.Yq_root0'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.Yq_root0

/--
info:
'D4Packing.Capture.Files.Yq_symF'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.Yq_symF

/--
info:
'D4Packing.Capture.Files.Yq_symW'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.Yq_symW

/--
info:
'D4Packing.Capture.Files.close1_ok0'
depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.close1_ok0

/--
info:
'D4Packing.Capture.Files.close1_ok1'
depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.close1_ok1

/--
info:
'D4Packing.Capture.Files.close1_ok2'
depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.close1_ok2

/--
info:
'D4Packing.Capture.Files.close1_ok3'
depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.close1_ok3

/--
info:
'D4Packing.Capture.Files.famPerm_gen1'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.famPerm_gen1

/--
info:
'D4Packing.Capture.Files.close2_ok0'
depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.close2_ok0

/--
info:
'D4Packing.Capture.Files.close2_ok1'
depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.close2_ok1

/--
info:
'D4Packing.Capture.Files.close2_ok2'
depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.close2_ok2

/--
info:
'D4Packing.Capture.Files.close2_ok3'
depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.close2_ok3

/--
info:
'D4Packing.Capture.Files.famPerm_gen2'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.famPerm_gen2

namespace MathlibExtTest.Geometry.SpherePackingDimensionFour.Capture.OrbitGroup

open D4Packing.Capture.Files D4Packing.Capture.OrbitSum

set_option maxRecDepth 100000

/-- The entrywise closure check can fail: `gen1 · element 5` is element `idx1 5 = 9`, not
element `idx2 5 = 10`. -/
example : ¬ ∀ c, (sig1.comp (famS 5)).p c = (famS (tget idx2T 5)).p c ∧
    (sig1.comp (famS 5)).neg c = (famS (tget idx2T 5)).neg c := by decide +kernel

/-- The tree check can fail: element `1` is not its parent's signed permutation unchanged. -/
example : ¬ ∀ c, (famS (tget parT 1)).p c = (famS 1).p c ∧
    (famS (tget parT 1)).neg c = (famS 1).neg c := by decide +kernel

/-- A product of generators permutes the family. -/
example : FamPerm famW (sig1.act ∘ sig2.act) := famPerm_gen1.comp famPerm_gen2

end MathlibExtTest.Geometry.SpherePackingDimensionFour.Capture.OrbitGroup
