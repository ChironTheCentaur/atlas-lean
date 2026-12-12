/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiA12bbCore

/-!
# Mixed Isolated Block Chunk 1 for `[0.5145, 0.5170] x [1.0375, 1.0500]` (`P46-C2b-7`)

Iso cells `(0, 1)..(0, 1)` for `lm6HiA12bb` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem lm6HiA12bb_iso_0_1 :
    lm6HiA12bb_isoCellOk 0 1 = true := by decide +kernel

end Bootstrap3D
end Criticality
end Ising
end StatMech
