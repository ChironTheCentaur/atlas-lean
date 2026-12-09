/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiB00Core

/-!
# Mixed Isolated Block Chunk 16 for `[0.5120, 0.5145] x [1.05000, 1.08750]` (`P46-C2b-7`)

Iso cells `(2, 0)..(2, 0)` for `lm6HiB00` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem lm6HiB00_iso_2_0 :
    lm6HiB00_isoCellOk 2 0 = true := by decide +kernel

end Bootstrap3D
end Criticality
end Ising
end StatMech
