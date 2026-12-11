/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5ART0500bbaCore

/-!
# Mixed Odd Chunk 11 for `[0.51805,0.5184]x[1.382792,1.383146]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [12..15]` for `b5art5_00bba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b5art5_00bba_od12_0 :
    b5art5_00bba_odBoxOk 12
      ⟨104, 105, 8, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od12_1 :
    b5art5_00bba_odBoxOk 12
      ⟨105, 106, 8, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od12_2 :
    b5art5_00bba_odBoxOk 12
      ⟨106, 107, 8, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od12_3 :
    b5art5_00bba_odBoxOk 12
      ⟨107, 108, 8, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od12_4 :
    b5art5_00bba_odBoxOk 12
      ⟨108, 109, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od12_5 :
    b5art5_00bba_odBoxOk 12
      ⟨109, 110, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od12_6 :
    b5art5_00bba_odBoxOk 12
      ⟨110, 111, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od12_7 :
    b5art5_00bba_odBoxOk 12
      ⟨111, 112, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od12_8 :
    b5art5_00bba_odBoxOk 12
      ⟨112, 113, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od12_9 :
    b5art5_00bba_odBoxOk 12
      ⟨113, 114, 8, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od12_10 :
    b5art5_00bba_odBoxOk 12
      ⟨57, 58, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od12_11 :
    b5art5_00bba_odBoxOk 12
      ⟨58, 59, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od12_12 :
    b5art5_00bba_odBoxOk 12
      ⟨59, 60, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od12_13 :
    b5art5_00bba_odBoxOk 12
      ⟨60, 61, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od12_14 :
    b5art5_00bba_odBoxOk 12
      ⟨61, 62, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od12_15 :
    b5art5_00bba_odBoxOk 12
      ⟨62, 63, 4, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od12_16 :
    b5art5_00bba_odBoxOk 12
      ⟨63, 64, 4, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od12_17 :
    b5art5_00bba_odBoxOk 12
      ⟨64, 65, 4, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od12_18 :
    b5art5_00bba_odBoxOk 12
      ⟨65, 66, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od12_19 :
    b5art5_00bba_odBoxOk 12
      ⟨66, 67, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od12_20 :
    b5art5_00bba_odBoxOk 12
      ⟨67, 68, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od12_21 :
    b5art5_00bba_odBoxOk 12
      ⟨68, 69, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od12_22 :
    b5art5_00bba_odBoxOk 12
      ⟨69, 70, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od12_23 :
    b5art5_00bba_odBoxOk 12
      ⟨70, 71, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od12_24 :
    b5art5_00bba_odBoxOk 12
      ⟨71, 73, 4, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od12_25 :
    b5art5_00bba_odBoxOk 12
      ⟨73, 75, 4, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od12_26 :
    b5art5_00bba_odBoxOk 12
      ⟨75, 77, 4, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od12_27 :
    b5art5_00bba_odBoxOk 12
      ⟨77, 79, 4, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od12_28 :
    b5art5_00bba_odBoxOk 12
      ⟨79, 81, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od12_29 :
    b5art5_00bba_odBoxOk 12
      ⟨81, 83, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od12_30 :
    b5art5_00bba_odBoxOk 12
      ⟨83, 85, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od12_31 :
    b5art5_00bba_odBoxOk 12
      ⟨85, 87, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od12_32 :
    b5art5_00bba_odBoxOk 12
      ⟨87, 89, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od12_33 :
    b5art5_00bba_odBoxOk 12
      ⟨89, 91, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od12_34 :
    b5art5_00bba_odBoxOk 12
      ⟨91, 93, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od12_35 :
    b5art5_00bba_odBoxOk 12
      ⟨93, 95, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od12_36 :
    b5art5_00bba_odBoxOk 12
      ⟨95, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od12_37 :
    b5art5_00bba_odBoxOk 12
      ⟨97, 99, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od12_38 :
    b5art5_00bba_odBoxOk 12
      ⟨99, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od12_39 :
    b5art5_00bba_odBoxOk 12
      ⟨101, 103, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od12_40 :
    b5art5_00bba_odBoxOk 12
      ⟨103, 105, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od12_41 :
    b5art5_00bba_odBoxOk 12
      ⟨105, 107, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od12_42 :
    b5art5_00bba_odBoxOk 12
      ⟨107, 109, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od12_43 :
    b5art5_00bba_odBoxOk 12
      ⟨109, 111, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od12_44 :
    b5art5_00bba_odBoxOk 12
      ⟨111, 113, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od12_45 :
    b5art5_00bba_odBoxOk 12
      ⟨113, 115, 4, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od12_46 :
    b5art5_00bba_odBoxOk 12
      ⟨115, 117, 4, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od12_47 :
    b5art5_00bba_odBoxOk 12
      ⟨117, 121, 4, 19, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od12_48 :
    b5art5_00bba_odBoxOk 12
      ⟨121, 125, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od12_49 :
    b5art5_00bba_odBoxOk 12
      ⟨125, 129, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od12_50 :
    b5art5_00bba_odBoxOk 12
      ⟨129, 133, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od12_51 :
    b5art5_00bba_odBoxOk 12
      ⟨133, 137, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od12_52 :
    b5art5_00bba_odBoxOk 12
      ⟨137, 141, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od12_53 :
    b5art5_00bba_odBoxOk 12
      ⟨141, 145, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od12_54 :
    b5art5_00bba_odBoxOk 12
      ⟨145, 149, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od12_55 :
    b5art5_00bba_odBoxOk 12
      ⟨149, 153, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od12_56 :
    b5art5_00bba_odBoxOk 12
      ⟨153, 157, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od12_57 :
    b5art5_00bba_odBoxOk 12
      ⟨157, 161, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od12_58 :
    b5art5_00bba_odBoxOk 12
      ⟨161, 165, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od12_59 :
    b5art5_00bba_odBoxOk 12
      ⟨165, 169, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od12_60 :
    b5art5_00bba_odBoxOk 12
      ⟨169, 173, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od12_61 :
    b5art5_00bba_odBoxOk 12
      ⟨173, 177, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od12_62 :
    b5art5_00bba_odBoxOk 12
      ⟨177, 181, 4, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od12_63 :
    b5art5_00bba_odBoxOk 12
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od12_64 :
    b5art5_00bba_odBoxOk 12
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b5art5_00bba_od12_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5art5_00bba_pPos b5art5_00bba_pNeg b5art5_00bba_pPosCol b5art5_00bba_pNegCol
      124332 124416 331870 331955 240000 12
      48 1 13 1 b5art5_00bba_od12_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od12_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od12_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od12_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od12_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od12_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od12_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od12_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od12_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od12_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od12_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od12_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od12_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od12_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od12_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od12_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od12_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od12_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od12_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od12_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od12_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od12_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od12_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od12_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od12_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od12_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od12_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od12_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od12_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od12_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od12_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od12_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od12_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od12_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od12_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od12_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od12_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od12_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od12_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od12_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od12_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od12_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od12_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od12_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od12_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od12_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od12_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od12_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od12_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od12_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od12_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od12_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od12_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od12_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od12_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od12_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od12_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od12_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od12_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od12_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od12_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od12_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od12_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od12_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od12_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od12_64 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b5art5_00bba_od13_0 :
    b5art5_00bba_odBoxOk 13
      ⟨56, 57, 4, 34, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od13_1 :
    b5art5_00bba_odBoxOk 13
      ⟨57, 58, 4, 34, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od13_2 :
    b5art5_00bba_odBoxOk 13
      ⟨58, 59, 4, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od13_3 :
    b5art5_00bba_odBoxOk 13
      ⟨59, 60, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od13_4 :
    b5art5_00bba_odBoxOk 13
      ⟨60, 61, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od13_5 :
    b5art5_00bba_odBoxOk 13
      ⟨61, 62, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od13_6 :
    b5art5_00bba_odBoxOk 13
      ⟨62, 63, 4, 33, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od13_7 :
    b5art5_00bba_odBoxOk 13
      ⟨63, 64, 4, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od13_8 :
    b5art5_00bba_odBoxOk 13
      ⟨64, 65, 4, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od13_9 :
    b5art5_00bba_odBoxOk 13
      ⟨65, 66, 4, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od13_10 :
    b5art5_00bba_odBoxOk 13
      ⟨33, 34, 2, 32, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od13_11 :
    b5art5_00bba_odBoxOk 13
      ⟨34, 35, 2, 31, 12, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od13_12 :
    b5art5_00bba_odBoxOk 13
      ⟨35, 36, 2, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od13_13 :
    b5art5_00bba_odBoxOk 13
      ⟨36, 37, 2, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od13_14 :
    b5art5_00bba_odBoxOk 13
      ⟨37, 38, 2, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od13_15 :
    b5art5_00bba_odBoxOk 13
      ⟨38, 39, 2, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od13_16 :
    b5art5_00bba_odBoxOk 13
      ⟨39, 40, 2, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od13_17 :
    b5art5_00bba_odBoxOk 13
      ⟨40, 41, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od13_18 :
    b5art5_00bba_odBoxOk 13
      ⟨41, 42, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od13_19 :
    b5art5_00bba_odBoxOk 13
      ⟨21, 22, 1, 27, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od13_20 :
    b5art5_00bba_odBoxOk 13
      ⟨22, 23, 1, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od13_21 :
    b5art5_00bba_odBoxOk 13
      ⟨23, 24, 1, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od13_22 :
    b5art5_00bba_odBoxOk 13
      ⟨24, 25, 1, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od13_23 :
    b5art5_00bba_odBoxOk 13
      ⟨25, 26, 1, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od13_24 :
    b5art5_00bba_odBoxOk 13
      ⟨26, 27, 1, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od13_25 :
    b5art5_00bba_odBoxOk 13
      ⟨27, 28, 1, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od13_26 :
    b5art5_00bba_odBoxOk 13
      ⟨28, 30, 1, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od13_27 :
    b5art5_00bba_odBoxOk 13
      ⟨30, 32, 1, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od13_28 :
    b5art5_00bba_odBoxOk 13
      ⟨32, 34, 1, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od13_29 :
    b5art5_00bba_odBoxOk 13
      ⟨34, 36, 1, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od13_30 :
    b5art5_00bba_odBoxOk 13
      ⟨36, 38, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od13_31 :
    b5art5_00bba_odBoxOk 13
      ⟨38, 40, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od13_32 :
    b5art5_00bba_odBoxOk 13
      ⟨40, 42, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od13_33 :
    b5art5_00bba_odBoxOk 13
      ⟨42, 46, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od13_34 :
    b5art5_00bba_odBoxOk 13
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b5art5_00bba_od13_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5art5_00bba_pPos b5art5_00bba_pNeg b5art5_00bba_pPosCol b5art5_00bba_pNegCol
      124332 124416 331870 331955 240000 13
      48 1 14 1 b5art5_00bba_od13_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od13_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od13_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od13_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od13_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od13_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od13_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od13_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od13_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od13_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od13_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od13_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od13_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od13_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od13_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od13_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od13_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od13_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od13_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od13_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od13_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od13_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od13_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od13_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od13_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od13_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od13_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od13_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od13_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od13_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od13_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od13_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od13_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od13_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od13_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od13_34 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b5art5_00bba_od14_0 :
    b5art5_00bba_odBoxOk 14
      ⟨120, 121, 8, 33, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od14_1 :
    b5art5_00bba_odBoxOk 14
      ⟨121, 122, 8, 33, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od14_2 :
    b5art5_00bba_odBoxOk 14
      ⟨122, 123, 8, 33, 6, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od14_3 :
    b5art5_00bba_odBoxOk 14
      ⟨123, 124, 8, 33, 6, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od14_4 :
    b5art5_00bba_odBoxOk 14
      ⟨62, 63, 4, 33, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od14_5 :
    b5art5_00bba_odBoxOk 14
      ⟨63, 64, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od14_6 :
    b5art5_00bba_odBoxOk 14
      ⟨64, 65, 4, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od14_7 :
    b5art5_00bba_odBoxOk 14
      ⟨65, 66, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od14_8 :
    b5art5_00bba_odBoxOk 14
      ⟨66, 67, 4, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od14_9 :
    b5art5_00bba_odBoxOk 14
      ⟨67, 68, 4, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od14_10 :
    b5art5_00bba_odBoxOk 14
      ⟨68, 69, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od14_11 :
    b5art5_00bba_odBoxOk 14
      ⟨69, 70, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od14_12 :
    b5art5_00bba_odBoxOk 14
      ⟨70, 71, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od14_13 :
    b5art5_00bba_odBoxOk 14
      ⟨71, 73, 4, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od14_14 :
    b5art5_00bba_odBoxOk 14
      ⟨73, 75, 4, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od14_15 :
    b5art5_00bba_odBoxOk 14
      ⟨75, 77, 4, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od14_16 :
    b5art5_00bba_odBoxOk 14
      ⟨77, 79, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od14_17 :
    b5art5_00bba_odBoxOk 14
      ⟨79, 81, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od14_18 :
    b5art5_00bba_odBoxOk 14
      ⟨81, 83, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od14_19 :
    b5art5_00bba_odBoxOk 14
      ⟨83, 85, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od14_20 :
    b5art5_00bba_odBoxOk 14
      ⟨85, 87, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od14_21 :
    b5art5_00bba_odBoxOk 14
      ⟨87, 89, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od14_22 :
    b5art5_00bba_odBoxOk 14
      ⟨89, 91, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od14_23 :
    b5art5_00bba_odBoxOk 14
      ⟨91, 93, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od14_24 :
    b5art5_00bba_odBoxOk 14
      ⟨93, 95, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od14_25 :
    b5art5_00bba_odBoxOk 14
      ⟨95, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od14_26 :
    b5art5_00bba_odBoxOk 14
      ⟨97, 99, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od14_27 :
    b5art5_00bba_odBoxOk 14
      ⟨99, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od14_28 :
    b5art5_00bba_odBoxOk 14
      ⟨101, 103, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od14_29 :
    b5art5_00bba_odBoxOk 14
      ⟨103, 105, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od14_30 :
    b5art5_00bba_odBoxOk 14
      ⟨105, 107, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od14_31 :
    b5art5_00bba_odBoxOk 14
      ⟨107, 109, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od14_32 :
    b5art5_00bba_odBoxOk 14
      ⟨109, 111, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od14_33 :
    b5art5_00bba_odBoxOk 14
      ⟨111, 113, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od14_34 :
    b5art5_00bba_odBoxOk 14
      ⟨113, 117, 4, 20, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od14_35 :
    b5art5_00bba_odBoxOk 14
      ⟨117, 121, 4, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od14_36 :
    b5art5_00bba_odBoxOk 14
      ⟨121, 125, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od14_37 :
    b5art5_00bba_odBoxOk 14
      ⟨125, 129, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od14_38 :
    b5art5_00bba_odBoxOk 14
      ⟨129, 133, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od14_39 :
    b5art5_00bba_odBoxOk 14
      ⟨133, 137, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od14_40 :
    b5art5_00bba_odBoxOk 14
      ⟨137, 141, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od14_41 :
    b5art5_00bba_odBoxOk 14
      ⟨141, 145, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od14_42 :
    b5art5_00bba_odBoxOk 14
      ⟨145, 149, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od14_43 :
    b5art5_00bba_odBoxOk 14
      ⟨149, 153, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od14_44 :
    b5art5_00bba_odBoxOk 14
      ⟨153, 157, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od14_45 :
    b5art5_00bba_odBoxOk 14
      ⟨157, 161, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od14_46 :
    b5art5_00bba_odBoxOk 14
      ⟨161, 165, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od14_47 :
    b5art5_00bba_odBoxOk 14
      ⟨165, 169, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od14_48 :
    b5art5_00bba_odBoxOk 14
      ⟨169, 173, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od14_49 :
    b5art5_00bba_odBoxOk 14
      ⟨173, 177, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od14_50 :
    b5art5_00bba_odBoxOk 14
      ⟨177, 181, 4, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od14_51 :
    b5art5_00bba_odBoxOk 14
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od14_52 :
    b5art5_00bba_odBoxOk 14
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b5art5_00bba_od14_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5art5_00bba_pPos b5art5_00bba_pNeg b5art5_00bba_pPosCol b5art5_00bba_pNegCol
      124332 124416 331870 331955 240000 14
      48 1 15 1 b5art5_00bba_od14_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od14_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od14_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od14_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od14_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od14_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od14_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od14_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od14_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od14_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od14_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od14_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od14_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od14_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od14_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od14_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od14_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od14_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od14_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od14_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od14_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od14_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od14_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od14_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od14_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od14_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od14_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od14_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od14_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od14_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od14_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od14_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od14_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od14_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od14_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od14_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od14_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od14_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od14_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od14_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od14_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od14_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od14_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od14_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od14_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od14_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od14_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od14_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od14_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od14_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od14_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od14_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od14_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od14_52 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b5art5_00bba_od15_0 :
    b5art5_00bba_odBoxOk 15
      ⟨64, 65, 4, 32, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od15_1 :
    b5art5_00bba_odBoxOk 15
      ⟨65, 66, 4, 32, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od15_2 :
    b5art5_00bba_odBoxOk 15
      ⟨66, 67, 4, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od15_3 :
    b5art5_00bba_odBoxOk 15
      ⟨67, 68, 4, 32, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od15_4 :
    b5art5_00bba_odBoxOk 15
      ⟨68, 69, 4, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od15_5 :
    b5art5_00bba_odBoxOk 15
      ⟨69, 70, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od15_6 :
    b5art5_00bba_odBoxOk 15
      ⟨70, 71, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od15_7 :
    b5art5_00bba_odBoxOk 15
      ⟨71, 73, 4, 31, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od15_8 :
    b5art5_00bba_odBoxOk 15
      ⟨73, 75, 4, 30, 10, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od15_9 :
    b5art5_00bba_odBoxOk 15
      ⟨75, 77, 4, 30, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od15_10 :
    b5art5_00bba_odBoxOk 15
      ⟨77, 79, 4, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od15_11 :
    b5art5_00bba_odBoxOk 15
      ⟨79, 81, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od15_12 :
    b5art5_00bba_odBoxOk 15
      ⟨81, 83, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od15_13 :
    b5art5_00bba_odBoxOk 15
      ⟨83, 85, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od15_14 :
    b5art5_00bba_odBoxOk 15
      ⟨85, 87, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od15_15 :
    b5art5_00bba_odBoxOk 15
      ⟨87, 89, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od15_16 :
    b5art5_00bba_odBoxOk 15
      ⟨89, 93, 4, 26, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od15_17 :
    b5art5_00bba_odBoxOk 15
      ⟨93, 97, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od15_18 :
    b5art5_00bba_odBoxOk 15
      ⟨97, 101, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od15_19 :
    b5art5_00bba_odBoxOk 15
      ⟨101, 105, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od15_20 :
    b5art5_00bba_odBoxOk 15
      ⟨105, 109, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od15_21 :
    b5art5_00bba_odBoxOk 15
      ⟨109, 113, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od15_22 :
    b5art5_00bba_odBoxOk 15
      ⟨113, 117, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od15_23 :
    b5art5_00bba_odBoxOk 15
      ⟨117, 125, 4, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od15_24 :
    b5art5_00bba_odBoxOk 15
      ⟨125, 133, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od15_25 :
    b5art5_00bba_odBoxOk 15
      ⟨133, 141, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od15_26 :
    b5art5_00bba_odBoxOk 15
      ⟨141, 149, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od15_27 :
    b5art5_00bba_odBoxOk 15
      ⟨149, 157, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od15_28 :
    b5art5_00bba_odBoxOk 15
      ⟨157, 165, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od15_29 :
    b5art5_00bba_odBoxOk 15
      ⟨165, 173, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od15_30 :
    b5art5_00bba_odBoxOk 15
      ⟨173, 189, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od15_31 :
    b5art5_00bba_odBoxOk 15
      ⟨189, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem b5art5_00bba_od15_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5art5_00bba_pPos b5art5_00bba_pNeg b5art5_00bba_pPosCol b5art5_00bba_pNegCol
      124332 124416 331870 331955 240000 15
      48 1 16 1 b5art5_00bba_od15_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od15_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od15_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od15_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od15_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od15_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od15_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od15_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od15_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od15_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od15_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od15_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od15_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od15_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od15_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od15_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od15_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od15_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od15_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od15_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od15_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od15_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od15_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od15_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od15_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od15_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od15_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od15_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od15_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od15_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od15_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od15_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od15_31 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
