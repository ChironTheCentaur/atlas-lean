/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi12bCore

/-!
# Mixed Isolated Block Chunk 22 for `[0.5030, 0.5060] x [1.0225, 1.0450]` (`P46-C2b-7`)

Iso cells `(2, 6)..(2, 6)` for `lm1Hi12b` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem lm1Hi12b_iso_2_6 :
    lm1Hi12b_isoCellOk 2 6 = true := by decide +kernel

end Bootstrap3D
end Criticality
end Ising
end StatMech
