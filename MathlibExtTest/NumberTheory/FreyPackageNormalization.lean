/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.FreyPackageNormalization

/-!
# Tests for `FreyPackage.exists_of_fermat_counterexample`
-/

namespace MathlibExtTest.NumberTheory.FreyPackageNormalization

/--
info: 'FreyPackage.exists_of_fermat_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FreyPackage.exists_of_fermat_counterexample

end MathlibExtTest.NumberTheory.FreyPackageNormalization
