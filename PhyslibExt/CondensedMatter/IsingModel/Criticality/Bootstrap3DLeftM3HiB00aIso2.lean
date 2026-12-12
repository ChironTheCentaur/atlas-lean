/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiB00aCore

/-!
# Mixed Isolated Block Chunk 2 for `[0.5060, 0.5090] x [1.0250, 1.0562]` (`P46-C2b-7`)

Iso cells `(1, 0)..(1, 0)` for `lm3HiB00a` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem lm3HiB00a_iso_1_0 :
    lm3HiB00a_isoCellOk 1 0 = true := by decide +kernel

end Bootstrap3D
end Criticality
end Ising
end StatMech
