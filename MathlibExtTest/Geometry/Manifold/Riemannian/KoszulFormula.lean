/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Manifold.Riemannian.KoszulFormula

/-!
# Tests for the Koszul formula
-/

open MathlibExt.Geometry.KoszulFormulaWanted.Geometry.KoszulFormula

/--
info: 'MathlibExt.Geometry.KoszulFormulaWanted.Geometry.KoszulFormula.koszul_formula' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms koszul_formula
