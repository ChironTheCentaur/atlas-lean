/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2ba1bbaCore

/-!
# Mixed Isolated Block Chunk 11 for `[0.5170, 0.5184] x [1.115625, 1.120313]` (`P46-C2b-7`)

Iso cells `(2, 3)..(2, 3)` for `botB2ba1bba` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem botB2ba1bba_iso_2_3 :
    botB2ba1bba_isoCellOk 2 3 = true := by decide +kernel

end Bootstrap3D
end Criticality
end Ising
end StatMech
