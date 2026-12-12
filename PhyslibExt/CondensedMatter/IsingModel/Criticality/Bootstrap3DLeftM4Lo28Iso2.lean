/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM4Lo28Core

/-!
# Mixed Iso Chunk 2 for `[0.508,0.509]x[1.15,1.1575]` (`P46-C2b-7`)

Iso cells `(1, 0)..(1, 0)` for `m4lo_28` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem m4lo_28_iso_1_0 :
    m4lo_28_isoCellOk 1 0 = true := by decide +kernel

end Bootstrap3D
end Criticality
end Ising
end StatMech
