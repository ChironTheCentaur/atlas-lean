/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi13aaaCore

/-!
# Mixed Isolated Block Chunk 11 for `[0.5030, 0.5045] x [1.0450, 1.0562]` (`P46-C2b-7`)

Iso cells `(2, 3)..(2, 3)` for `lm1Hi13aaa` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem lm1Hi13aaa_iso_2_3 :
    lm1Hi13aaa_isoCellOk 2 3 = true := by decide +kernel

end Bootstrap3D
end Criticality
end Ising
end StatMech
