/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A03bCore

/-!
# Mixed Odd Chunk 8 for `[0.517,0.5184]x[1.221,1.224]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [8..9]` for `b3a_03b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b3a_03b_od8_0 :
    b3a_03b_odBoxOk 8
      ⟨72, 73, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_03b_od8_1 :
    b3a_03b_odBoxOk 8
      ⟨73, 74, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_03b_od8_2 :
    b3a_03b_odBoxOk 8
      ⟨74, 75, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_03b_od8_3 :
    b3a_03b_odBoxOk 8
      ⟨75, 76, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_03b_od8_4 :
    b3a_03b_odBoxOk 8
      ⟨76, 77, 8, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od8_5 :
    b3a_03b_odBoxOk 8
      ⟨77, 78, 8, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od8_6 :
    b3a_03b_odBoxOk 8
      ⟨78, 79, 8, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od8_7 :
    b3a_03b_odBoxOk 8
      ⟨79, 80, 8, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od8_8 :
    b3a_03b_odBoxOk 8
      ⟨80, 81, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od8_9 :
    b3a_03b_odBoxOk 8
      ⟨81, 82, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od8_10 :
    b3a_03b_odBoxOk 8
      ⟨82, 83, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od8_11 :
    b3a_03b_odBoxOk 8
      ⟨83, 84, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od8_12 :
    b3a_03b_odBoxOk 8
      ⟨84, 85, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od8_13 :
    b3a_03b_odBoxOk 8
      ⟨85, 86, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od8_14 :
    b3a_03b_odBoxOk 8
      ⟨43, 44, 4, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od8_15 :
    b3a_03b_odBoxOk 8
      ⟨44, 45, 4, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od8_16 :
    b3a_03b_odBoxOk 8
      ⟨45, 46, 4, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od8_17 :
    b3a_03b_odBoxOk 8
      ⟨46, 47, 4, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od8_18 :
    b3a_03b_odBoxOk 8
      ⟨47, 48, 4, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od8_19 :
    b3a_03b_odBoxOk 8
      ⟨48, 49, 4, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od8_20 :
    b3a_03b_odBoxOk 8
      ⟨49, 50, 4, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od8_21 :
    b3a_03b_odBoxOk 8
      ⟨50, 51, 4, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od8_22 :
    b3a_03b_odBoxOk 8
      ⟨51, 53, 4, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od8_23 :
    b3a_03b_odBoxOk 8
      ⟨53, 55, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od8_24 :
    b3a_03b_odBoxOk 8
      ⟨55, 57, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od8_25 :
    b3a_03b_odBoxOk 8
      ⟨57, 59, 4, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od8_26 :
    b3a_03b_odBoxOk 8
      ⟨59, 61, 4, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od8_27 :
    b3a_03b_odBoxOk 8
      ⟨61, 63, 4, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od8_28 :
    b3a_03b_odBoxOk 8
      ⟨63, 65, 4, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od8_29 :
    b3a_03b_odBoxOk 8
      ⟨65, 67, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od8_30 :
    b3a_03b_odBoxOk 8
      ⟨67, 69, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od8_31 :
    b3a_03b_odBoxOk 8
      ⟨69, 73, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od8_32 :
    b3a_03b_odBoxOk 8
      ⟨73, 77, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od8_33 :
    b3a_03b_odBoxOk 8
      ⟨77, 81, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od8_34 :
    b3a_03b_odBoxOk 8
      ⟨81, 85, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od8_35 :
    b3a_03b_odBoxOk 8
      ⟨85, 89, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od8_36 :
    b3a_03b_odBoxOk 8
      ⟨89, 93, 4, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od8_37 :
    b3a_03b_odBoxOk 8
      ⟨93, 97, 4, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od8_38 :
    b3a_03b_odBoxOk 8
      ⟨97, 101, 4, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od8_39 :
    b3a_03b_odBoxOk 8
      ⟨101, 109, 4, 23, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od8_40 :
    b3a_03b_odBoxOk 8
      ⟨109, 117, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od8_41 :
    b3a_03b_odBoxOk 8
      ⟨117, 125, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od8_42 :
    b3a_03b_odBoxOk 8
      ⟨125, 133, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od8_43 :
    b3a_03b_odBoxOk 8
      ⟨133, 141, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od8_44 :
    b3a_03b_odBoxOk 8
      ⟨141, 149, 4, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od8_45 :
    b3a_03b_odBoxOk 8
      ⟨149, 157, 4, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od8_46 :
    b3a_03b_odBoxOk 8
      ⟨157, 165, 4, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od8_47 :
    b3a_03b_odBoxOk 8
      ⟨165, 173, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od8_48 :
    b3a_03b_odBoxOk 8
      ⟨173, 189, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od8_49 :
    b3a_03b_odBoxOk 8
      ⟨189, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem b3a_03b_od8_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_03b_pPos b3a_03b_pNeg b3a_03b_pPosCol b3a_03b_pNegCol
      2585 2592 6105 6120 5000 8
      48 1 9 1 b3a_03b_od8_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od8_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od8_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od8_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od8_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od8_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od8_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od8_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od8_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od8_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od8_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od8_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od8_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od8_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od8_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od8_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od8_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od8_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od8_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od8_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od8_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od8_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od8_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od8_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od8_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od8_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od8_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od8_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od8_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od8_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od8_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od8_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od8_49 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b3a_03b_od9_0 :
    b3a_03b_odBoxOk 9
      ⟨80, 81, 8, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_03b_od9_1 :
    b3a_03b_odBoxOk 9
      ⟨81, 82, 8, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_03b_od9_2 :
    b3a_03b_odBoxOk 9
      ⟨82, 83, 8, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_03b_od9_3 :
    b3a_03b_odBoxOk 9
      ⟨83, 84, 8, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_03b_od9_4 :
    b3a_03b_odBoxOk 9
      ⟨84, 85, 8, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od9_5 :
    b3a_03b_odBoxOk 9
      ⟨85, 86, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od9_6 :
    b3a_03b_odBoxOk 9
      ⟨86, 87, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od9_7 :
    b3a_03b_odBoxOk 9
      ⟨87, 88, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od9_8 :
    b3a_03b_odBoxOk 9
      ⟨88, 89, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od9_9 :
    b3a_03b_odBoxOk 9
      ⟨89, 91, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od9_10 :
    b3a_03b_odBoxOk 9
      ⟨91, 93, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od9_11 :
    b3a_03b_odBoxOk 9
      ⟨93, 95, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od9_12 :
    b3a_03b_odBoxOk 9
      ⟨95, 97, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od9_13 :
    b3a_03b_odBoxOk 9
      ⟨97, 99, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od9_14 :
    b3a_03b_odBoxOk 9
      ⟨99, 101, 8, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od9_15 :
    b3a_03b_odBoxOk 9
      ⟨101, 103, 8, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od9_16 :
    b3a_03b_odBoxOk 9
      ⟨103, 105, 8, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od9_17 :
    b3a_03b_odBoxOk 9
      ⟨105, 107, 8, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od9_18 :
    b3a_03b_odBoxOk 9
      ⟨107, 111, 8, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od9_19 :
    b3a_03b_odBoxOk 9
      ⟨111, 115, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od9_20 :
    b3a_03b_odBoxOk 9
      ⟨115, 119, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od9_21 :
    b3a_03b_odBoxOk 9
      ⟨119, 123, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od9_22 :
    b3a_03b_odBoxOk 9
      ⟨123, 127, 8, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od9_23 :
    b3a_03b_odBoxOk 9
      ⟨127, 131, 8, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od9_24 :
    b3a_03b_odBoxOk 9
      ⟨131, 135, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od9_25 :
    b3a_03b_odBoxOk 9
      ⟨135, 139, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od9_26 :
    b3a_03b_odBoxOk 9
      ⟨139, 143, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od9_27 :
    b3a_03b_odBoxOk 9
      ⟨143, 147, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od9_28 :
    b3a_03b_odBoxOk 9
      ⟨147, 151, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od9_29 :
    b3a_03b_odBoxOk 9
      ⟨151, 155, 8, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od9_30 :
    b3a_03b_odBoxOk 9
      ⟨155, 163, 8, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od9_31 :
    b3a_03b_odBoxOk 9
      ⟨163, 171, 8, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od9_32 :
    b3a_03b_odBoxOk 9
      ⟨171, 179, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od9_33 :
    b3a_03b_odBoxOk 9
      ⟨179, 187, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od9_34 :
    b3a_03b_odBoxOk 9
      ⟨187, 195, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od9_35 :
    b3a_03b_odBoxOk 9
      ⟨195, 203, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od9_36 :
    b3a_03b_odBoxOk 9
      ⟨203, 211, 8, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od9_37 :
    b3a_03b_odBoxOk 9
      ⟨211, 219, 8, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od9_38 :
    b3a_03b_odBoxOk 9
      ⟨219, 227, 8, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od9_39 :
    b3a_03b_odBoxOk 9
      ⟨227, 235, 8, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od9_40 :
    b3a_03b_odBoxOk 9
      ⟨235, 243, 8, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od9_41 :
    b3a_03b_odBoxOk 9
      ⟨243, 259, 8, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od9_42 :
    b3a_03b_odBoxOk 9
      ⟨259, 275, 8, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od9_43 :
    b3a_03b_odBoxOk 9
      ⟨275, 291, 8, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od9_44 :
    b3a_03b_odBoxOk 9
      ⟨291, 307, 8, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od9_45 :
    b3a_03b_odBoxOk 9
      ⟨307, 323, 8, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od9_46 :
    b3a_03b_odBoxOk 9
      ⟨323, 339, 8, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od9_47 :
    b3a_03b_odBoxOk 9
      ⟨339, 355, 8, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od9_48 :
    b3a_03b_odBoxOk 9
      ⟨710, 739, 16, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od9_49 :
    b3a_03b_odBoxOk 9
      ⟨739, 768, 16, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b3a_03b_od9_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_03b_pPos b3a_03b_pNeg b3a_03b_pPosCol b3a_03b_pNegCol
      2585 2592 6105 6120 5000 9
      48 1 10 1 b3a_03b_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od9_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od9_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od9_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od9_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od9_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od9_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od9_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od9_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od9_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od9_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od9_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od9_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od9_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od9_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od9_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od9_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od9_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od9_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od9_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od9_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od9_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od9_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od9_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od9_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od9_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od9_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od9_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od9_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od9_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od9_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od9_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od9_49 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
