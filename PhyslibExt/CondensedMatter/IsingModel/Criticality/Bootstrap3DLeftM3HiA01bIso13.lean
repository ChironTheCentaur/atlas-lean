/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiA01bCore

/-!
# Mixed Isolated Block Chunk 13 for `[0.5060, 0.5090] x [0.99375, 1.0250]` (`P46-C2b-7`)

Iso cells `(3, 1)..(3, 1)` for `lm3HiA01b` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem lm3HiA01b_iso_3_1 :
    lm3HiA01b_isoCellOk 3 1 = true := by decide +kernel

end Bootstrap3D
end Criticality
end Ising
end StatMech
