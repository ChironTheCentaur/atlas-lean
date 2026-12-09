/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiB03bbaCore

/-!
# Mixed Isolated Block Chunk 29 for `[0.5120, 0.5132] x [1.190625, 1.200000]` (`P46-C2b-7`)

Iso cells `(3, 5)..(3, 5)` for `lm6HiB03bba` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem lm6HiB03bba_iso_3_5 :
    lm6HiB03bba_isoCellOk 3 5 = true := by decide +kernel

end Bootstrap3D
end Criticality
end Ising
end StatMech
