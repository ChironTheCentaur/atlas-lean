/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2bb1bbbbCore

/-!
# Mixed Isolated Block Chunk 2 for `[0.5170, 0.5184] x [1.1976563, 1.2000000]` (`P46-C2b-7`)

Iso cells `(0, 2)..(0, 2)` for `botB2bb1bbbb` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem botB2bb1bbbb_iso_0_2 :
    botB2bb1bbbb_isoCellOk 0 2 = true := by decide +kernel

end Bootstrap3D
end Criticality
end Ising
end StatMech
