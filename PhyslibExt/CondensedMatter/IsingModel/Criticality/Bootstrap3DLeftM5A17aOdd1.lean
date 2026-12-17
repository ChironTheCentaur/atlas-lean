/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5A17aCore

/-!
# Mixed Odd Chunk 1 for `[0.5105,0.512]x[1.23,1.235]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [1..1]` for `m5a_17a` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m5a_17a_od1_0 :
    m5a_17a_odBoxOk 1
      ⟨32, 33, 16, 38, 11, 4, true⟩ = true := by
  decide +kernel
private theorem m5a_17a_od1_1 :
    m5a_17a_odBoxOk 1
      ⟨33, 34, 16, 38, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_17a_od1_2 :
    m5a_17a_odBoxOk 1
      ⟨34, 35, 16, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_17a_od1_3 :
    m5a_17a_odBoxOk 1
      ⟨35, 36, 16, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_17a_od1_4 :
    m5a_17a_odBoxOk 1
      ⟨36, 37, 16, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_17a_od1_5 :
    m5a_17a_odBoxOk 1
      ⟨37, 39, 16, 38, 12, 4, true⟩ = true := by
  decide +kernel
private theorem m5a_17a_od1_6 :
    m5a_17a_odBoxOk 1
      ⟨39, 41, 16, 38, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_17a_od1_7 :
    m5a_17a_odBoxOk 1
      ⟨41, 42, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17a_od1_8 :
    m5a_17a_odBoxOk 1
      ⟨42, 43, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17a_od1_9 :
    m5a_17a_odBoxOk 1
      ⟨43, 44, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17a_od1_10 :
    m5a_17a_odBoxOk 1
      ⟨44, 45, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17a_od1_11 :
    m5a_17a_odBoxOk 1
      ⟨45, 47, 16, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17a_od1_12 :
    m5a_17a_odBoxOk 1
      ⟨47, 49, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17a_od1_13 :
    m5a_17a_odBoxOk 1
      ⟨49, 51, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17a_od1_14 :
    m5a_17a_odBoxOk 1
      ⟨51, 53, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17a_od1_15 :
    m5a_17a_odBoxOk 1
      ⟨53, 55, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17a_od1_16 :
    m5a_17a_odBoxOk 1
      ⟨55, 57, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17a_od1_17 :
    m5a_17a_odBoxOk 1
      ⟨57, 59, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17a_od1_18 :
    m5a_17a_odBoxOk 1
      ⟨59, 61, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17a_od1_19 :
    m5a_17a_odBoxOk 1
      ⟨61, 65, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17a_od1_20 :
    m5a_17a_odBoxOk 1
      ⟨65, 69, 16, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17a_od1_21 :
    m5a_17a_odBoxOk 1
      ⟨69, 73, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17a_od1_22 :
    m5a_17a_odBoxOk 1
      ⟨73, 77, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17a_od1_23 :
    m5a_17a_odBoxOk 1
      ⟨77, 81, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17a_od1_24 :
    m5a_17a_odBoxOk 1
      ⟨81, 85, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17a_od1_25 :
    m5a_17a_odBoxOk 1
      ⟨85, 89, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17a_od1_26 :
    m5a_17a_odBoxOk 1
      ⟨89, 93, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17a_od1_27 :
    m5a_17a_odBoxOk 1
      ⟨93, 97, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17a_od1_28 :
    m5a_17a_odBoxOk 1
      ⟨97, 101, 16, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17a_od1_29 :
    m5a_17a_odBoxOk 1
      ⟨101, 105, 16, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17a_od1_30 :
    m5a_17a_odBoxOk 1
      ⟨105, 109, 16, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17a_od1_31 :
    m5a_17a_odBoxOk 1
      ⟨109, 113, 16, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17a_od1_32 :
    m5a_17a_odBoxOk 1
      ⟨113, 117, 16, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17a_od1_33 :
    m5a_17a_odBoxOk 1
      ⟨117, 121, 16, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17a_od1_34 :
    m5a_17a_odBoxOk 1
      ⟨121, 125, 16, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17a_od1_35 :
    m5a_17a_odBoxOk 1
      ⟨125, 129, 16, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17a_od1_36 :
    m5a_17a_odBoxOk 1
      ⟨129, 133, 16, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17a_od1_37 :
    m5a_17a_odBoxOk 1
      ⟨133, 137, 16, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17a_od1_38 :
    m5a_17a_odBoxOk 1
      ⟨137, 141, 16, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17a_od1_39 :
    m5a_17a_odBoxOk 1
      ⟨141, 145, 16, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17a_od1_40 :
    m5a_17a_odBoxOk 1
      ⟨145, 149, 16, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17a_od1_41 :
    m5a_17a_odBoxOk 1
      ⟨149, 157, 16, 31, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17a_od1_42 :
    m5a_17a_odBoxOk 1
      ⟨157, 165, 16, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17a_od1_43 :
    m5a_17a_odBoxOk 1
      ⟨165, 173, 16, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17a_od1_44 :
    m5a_17a_odBoxOk 1
      ⟨173, 181, 16, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17a_od1_45 :
    m5a_17a_odBoxOk 1
      ⟨181, 189, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17a_od1_46 :
    m5a_17a_odBoxOk 1
      ⟨189, 205, 16, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17a_od1_47 :
    m5a_17a_odBoxOk 1
      ⟨205, 221, 16, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17a_od1_48 :
    m5a_17a_odBoxOk 1
      ⟨221, 237, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17a_od1_49 :
    m5a_17a_odBoxOk 1
      ⟨237, 253, 16, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17a_od1_50 :
    m5a_17a_odBoxOk 1
      ⟨253, 269, 16, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17a_od1_51 :
    m5a_17a_odBoxOk 1
      ⟨269, 285, 16, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17a_od1_52 :
    m5a_17a_odBoxOk 1
      ⟨285, 317, 16, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17a_od1_53 :
    m5a_17a_odBoxOk 1
      ⟨317, 349, 16, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17a_od1_54 :
    m5a_17a_odBoxOk 1
      ⟨349, 381, 16, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17a_od1_55 :
    m5a_17a_odBoxOk 1
      ⟨381, 413, 16, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17a_od1_56 :
    m5a_17a_odBoxOk 1
      ⟨413, 445, 16, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17a_od1_57 :
    m5a_17a_odBoxOk 1
      ⟨445, 477, 16, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17a_od1_58 :
    m5a_17a_odBoxOk 1
      ⟨477, 541, 16, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17a_od1_59 :
    m5a_17a_odBoxOk 1
      ⟨541, 605, 16, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17a_od1_60 :
    m5a_17a_odBoxOk 1
      ⟨605, 640, 16, 3, 2, 0, false⟩ = true := by
  decide +kernel
theorem m5a_17a_od1_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_17a_pPos m5a_17a_pNeg m5a_17a_pPosCol m5a_17a_pNegCol
      1021 1024 2460 2470 2000 1
      40 1 2 1 m5a_17a_od1_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17a_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17a_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17a_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17a_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17a_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17a_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17a_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17a_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17a_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17a_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17a_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17a_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17a_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17a_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17a_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17a_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17a_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17a_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17a_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17a_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17a_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17a_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17a_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17a_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17a_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17a_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17a_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17a_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17a_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17a_od1_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17a_od1_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17a_od1_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17a_od1_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17a_od1_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17a_od1_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17a_od1_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17a_od1_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17a_od1_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17a_od1_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17a_od1_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17a_od1_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17a_od1_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17a_od1_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17a_od1_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17a_od1_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17a_od1_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17a_od1_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17a_od1_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17a_od1_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17a_od1_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17a_od1_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17a_od1_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17a_od1_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17a_od1_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17a_od1_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17a_od1_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17a_od1_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17a_od1_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17a_od1_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17a_od1_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17a_od1_60 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
