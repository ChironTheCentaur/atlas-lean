/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.SymmetricEliminationBorder

/-!
# Bordered symmetric elimination: axiom guards

Every theorem of `SymmetricEliminationBorder` depends on the standard axioms only.
-/

@[expose] public section

namespace MathlibExtTest.LinearAlgebra.Matrix.SymmetricEliminationBorder

open MathlibExt.LinearAlgebra.Matrix.SymmetricEliminationInertia

/-! ## Axiom guards -/

/--
info: 'MathlibExt.LinearAlgebra.Matrix.SymmetricEliminationInertia.leadBlock_schurStep'
depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms leadBlock_schurStep

/--
info: 'MathlibExt.LinearAlgebra.Matrix.SymmetricEliminationInertia.schurStep_mul_tail'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms schurStep_mul_tail

/--
info: 'MathlibExt.LinearAlgebra.Matrix.SymmetricEliminationInertia.mul_eq_smul_one_comm'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mul_eq_smul_one_comm

/--
info: 'MathlibExt.LinearAlgebra.Matrix.SymmetricEliminationInertia.borderNum_schurStep'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borderNum_schurStep

/--
info: 'MathlibExt.LinearAlgebra.Matrix.SymmetricEliminationInertia.schurStep_symm'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms schurStep_symm

/--
info: 'MathlibExt.LinearAlgebra.Matrix.SymmetricEliminationInertia.ldlPivots_border'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ldlPivots_border

end MathlibExtTest.LinearAlgebra.Matrix.SymmetricEliminationBorder
