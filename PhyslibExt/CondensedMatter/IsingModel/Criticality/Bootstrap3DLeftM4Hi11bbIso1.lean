/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM4Hi11bbCore

/-!
# Mixed Iso Chunk 1 for `[0.5085,0.509]x[1.268125,1.27]` (`P46-C2b-7`)

Iso cells `(0, 1)..(0, 1)` for `m4hi_11bb` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem m4hi_11bb_iso_0_1 :
    m4hi_11bb_isoCellOk 0 1 = true := by decide +kernel

end Bootstrap3D
end Criticality
end Ising
end StatMech
