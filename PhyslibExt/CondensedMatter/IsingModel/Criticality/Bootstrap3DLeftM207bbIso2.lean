/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM207bbCore

/-!
# Mixed Isolated Block Chunk 2 for `[0.5030, 0.5045] x [1.186875, 1.1900]` (`P46-C2b-7`)

Iso cells `(1, 0)..(1, 0)` for `lm207bb` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem lm207bb_iso_1_0 :
    lm207bb_isoCellOk 1 0 = true := by decide +kernel

end Bootstrap3D
end Criticality
end Ising
end StatMech
