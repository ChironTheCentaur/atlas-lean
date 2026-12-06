/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.EntrywiseExpPSD

/-!
# Tests for entrywise exponential of a PSD matrix
-/

namespace MathlibExtTest.LinearAlgebra.EntrywiseExpPSD

/--
info: 'MathlibExt.LinearAlgebra.EntrywiseExpPSDWanted.LinearAlgebra.posSemidef_map_exp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.LinearAlgebra.EntrywiseExpPSDWanted.LinearAlgebra.posSemidef_map_exp

end MathlibExtTest.LinearAlgebra.EntrywiseExpPSD
