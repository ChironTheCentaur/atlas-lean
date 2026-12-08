/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi01bbaCore

/-!
# Mixed Isolated Block Chunk 2 for `[0.5000, 0.5030] x [0.9875, 0.9938]` (`P46-C2b-7`)

Iso cells `(1, 0)..(1, 0)` for `lm1Hi01bba` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem lm1Hi01bba_iso_1_0 :
    lm1Hi01bba_isoCellOk 1 0 = true := by decide +kernel

end Bootstrap3D
end Criticality
end Ising
end StatMech
