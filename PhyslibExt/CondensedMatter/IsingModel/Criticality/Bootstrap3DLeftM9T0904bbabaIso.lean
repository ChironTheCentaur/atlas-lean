/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0904bbabaCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0904bbabaIso0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0904bbabaIso1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0904bbabaIso2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0904bbabaIso3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0904bbabaIso4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0904bbabaIso5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0904bbabaIso6
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0904bbabaIso7
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0904bbabaIso8
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0904bbabaIso9
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0904bbabaIso10
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0904bbabaIso11
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0904bbabaIso12
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0904bbabaIso13
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0904bbabaIso14

/-!
# Mixed Iso (Final) for `[0.516875,0.517]x[1.4,1.400125]` (`P46-C2b-7`)

Iso cells `(1, 7)..(1, 7)` for `m9t09_04bbaba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t09_04bbaba_iso_1_7 :
    m9t09_04bbaba_isoCellOk 1 7 = true := by decide +kernel

theorem m9t09_04bbaba_iso_ok :
    checkIsoQuad2HalfPoleSchurSubGrid s35_scale 11 35 s35_sqrt2I s35_roots
      m9t09_04bbaba_m11 m9t09_04bbaba_m12 m9t09_04bbaba_m22
      m9t09_04bbaba_pPos m9t09_04bbaba_pNeg
      4135 4136 11200 11201 8000 48 1 24 48 2 8
      false true = true := by
  refine checkIsoQuad2HalfPoleSchurSubGrid_of_cells (by decide) (by decide)
    fun i hi j hj => ?_
  match i with
  | 0 =>
    match j with
    | 0 => exact m9t09_04bbaba_iso_0_0
    | 1 => exact m9t09_04bbaba_iso_0_1
    | 2 => exact m9t09_04bbaba_iso_0_2
    | 3 => exact m9t09_04bbaba_iso_0_3
    | 4 => exact m9t09_04bbaba_iso_0_4
    | 5 => exact m9t09_04bbaba_iso_0_5
    | 6 => exact m9t09_04bbaba_iso_0_6
    | 7 => exact m9t09_04bbaba_iso_0_7
    | _ + 8 => omega
  | 1 =>
    match j with
    | 0 => exact m9t09_04bbaba_iso_1_0
    | 1 => exact m9t09_04bbaba_iso_1_1
    | 2 => exact m9t09_04bbaba_iso_1_2
    | 3 => exact m9t09_04bbaba_iso_1_3
    | 4 => exact m9t09_04bbaba_iso_1_4
    | 5 => exact m9t09_04bbaba_iso_1_5
    | 6 => exact m9t09_04bbaba_iso_1_6
    | 7 => exact m9t09_04bbaba_iso_1_7
    | _ + 8 => omega
  | _ + 2 => omega


end Bootstrap3D
end Criticality
end Ising
end StatMech
