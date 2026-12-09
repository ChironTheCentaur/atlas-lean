/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiA00Core

/-!
# Mixed Isolated Block Chunk 12 for `[0.5060, 0.5090] x [0.9000, 0.9625]` (`P46-C2b-7`)

Iso cells `(3, 0)..(3, 0)` for `lm3HiA00` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem lm3HiA00_iso_3_0 :
    lm3HiA00_isoCellOk 3 0 = true := by decide +kernel

end Bootstrap3D
end Criticality
end Ising
end StatMech
