/-
Copyright (c) 2026 Manvir Jaswal (the definitions, transcribed from the dimension-four package).
Released under Apache 2.0 license; see the NOTICE section of the tested module.
-/

module

import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.ClassACheck

open SpherePackingDimensionFour.Capture

-- The generated parameters of the first cell file are the package's `cell0`.
example : (cellPQ 0).toReal = cell0 := cellPQ_toReal 0

-- The partner form is admissible on the ladder rows with no further hypothesis.
example (j : Fin 24) : NameOK ladder2 (.defect j) :=
  nameOK_of_cap ladder2 (Or.inr (by simp)) _ (fun _ _ h => by cases h) (fun h => by cases h)

/--
info: 'SpherePackingDimensionFour.Capture.cellPQ_toReal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cellPQ_toReal

/--
info: 'SpherePackingDimensionFour.Capture.ladderQ_toReal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ladderQ_toReal

/--
info: 'SpherePackingDimensionFour.Capture.nameOK_of_cap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms nameOK_of_cap

/--
info: 'SpherePackingDimensionFour.Capture.capADataCheck_of_rat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms capADataCheck_of_rat
