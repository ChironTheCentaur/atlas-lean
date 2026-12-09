/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi13abCore

/-!
# Mixed Isolated Block Chunk 0 for `[0.5030, 0.5045] x [1.05625, 1.0900]` (`P46-C2b-7`)

Iso cells `(0, 0)..(0, 0)` for `lm1Hi13ab` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem lm1Hi13ab_iso_0_0 :
    lm1Hi13ab_isoCellOk 0 0 = true := by decide +kernel

end Bootstrap3D
end Criticality
end Ising
end StatMech
