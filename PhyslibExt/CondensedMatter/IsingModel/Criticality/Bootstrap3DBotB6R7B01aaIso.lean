/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R7B01aaCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R7B01aaIso0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R7B01aaIso1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R7B01aaIso2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R7B01aaIso3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R7B01aaIso4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R7B01aaIso5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R7B01aaIso6

/-!
# Mixed Iso (Final) for `[0.5177,0.517787]x[1.399915,1.39998]` (`P46-C2b-7`)

Iso cells `(1, 3)..(1, 3)` for `b6r7b_01aa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r7b_01aa_iso_1_3 :
    b6r7b_01aa_isoCellOk 1 3 = true := by decide +kernel

theorem b6r7b_01aa_iso_ok :
    checkIsoQuad2HalfPoleSchurSubGrid s35_scale 11 35 s35_sqrt2I s35_roots
      b6r7b_01aa_m11 b6r7b_01aa_m12 b6r7b_01aa_m22
      b6r7b_01aa_pPos b6r7b_01aa_pNeg
      207080 207115 559966 559992 400000 48 1 24 48 2 4
      false true = true := by
  refine checkIsoQuad2HalfPoleSchurSubGrid_of_cells (by decide) (by decide)
    fun i hi j hj => ?_
  match i with
  | 0 =>
    match j with
    | 0 => exact b6r7b_01aa_iso_0_0
    | 1 => exact b6r7b_01aa_iso_0_1
    | 2 => exact b6r7b_01aa_iso_0_2
    | 3 => exact b6r7b_01aa_iso_0_3
    | _ + 4 => omega
  | 1 =>
    match j with
    | 0 => exact b6r7b_01aa_iso_1_0
    | 1 => exact b6r7b_01aa_iso_1_1
    | 2 => exact b6r7b_01aa_iso_1_2
    | 3 => exact b6r7b_01aa_iso_1_3
    | _ + 4 => omega
  | _ + 2 => omega


end Bootstrap3D
end Criticality
end Ising
end StatMech
