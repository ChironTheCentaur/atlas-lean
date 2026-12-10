/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9AAA02Core

/-!
# Mixed Odd Chunk 11 for `[0.515,0.516]x[1.363125,1.364688]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [11..12]` for `m9aaa_02` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9aaa_02_od11_0 :
    m9aaa_02_odBoxOk 11
      ⟨96, 97, 8, 36, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od11_1 :
    m9aaa_02_odBoxOk 11
      ⟨97, 98, 8, 36, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od11_2 :
    m9aaa_02_odBoxOk 11
      ⟨98, 99, 8, 36, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od11_3 :
    m9aaa_02_odBoxOk 11
      ⟨99, 100, 8, 36, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od11_4 :
    m9aaa_02_odBoxOk 11
      ⟨100, 101, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od11_5 :
    m9aaa_02_odBoxOk 11
      ⟨101, 102, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od11_6 :
    m9aaa_02_odBoxOk 11
      ⟨102, 103, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od11_7 :
    m9aaa_02_odBoxOk 11
      ⟨103, 105, 8, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od11_8 :
    m9aaa_02_odBoxOk 11
      ⟨105, 107, 8, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od11_9 :
    m9aaa_02_odBoxOk 11
      ⟨107, 109, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od11_10 :
    m9aaa_02_odBoxOk 11
      ⟨109, 111, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od11_11 :
    m9aaa_02_odBoxOk 11
      ⟨111, 113, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od11_12 :
    m9aaa_02_odBoxOk 11
      ⟨113, 115, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od11_13 :
    m9aaa_02_odBoxOk 11
      ⟨115, 117, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od11_14 :
    m9aaa_02_odBoxOk 11
      ⟨117, 119, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od11_15 :
    m9aaa_02_odBoxOk 11
      ⟨119, 121, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od11_16 :
    m9aaa_02_odBoxOk 11
      ⟨121, 125, 8, 33, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od11_17 :
    m9aaa_02_odBoxOk 11
      ⟨125, 129, 8, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od11_18 :
    m9aaa_02_odBoxOk 11
      ⟨129, 133, 8, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od11_19 :
    m9aaa_02_odBoxOk 11
      ⟨133, 137, 8, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od11_20 :
    m9aaa_02_odBoxOk 11
      ⟨137, 141, 8, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od11_21 :
    m9aaa_02_odBoxOk 11
      ⟨141, 145, 8, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od11_22 :
    m9aaa_02_odBoxOk 11
      ⟨145, 149, 8, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od11_23 :
    m9aaa_02_odBoxOk 11
      ⟨149, 153, 8, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od11_24 :
    m9aaa_02_odBoxOk 11
      ⟨153, 157, 8, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od11_25 :
    m9aaa_02_odBoxOk 11
      ⟨157, 165, 8, 29, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od11_26 :
    m9aaa_02_odBoxOk 11
      ⟨165, 173, 8, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od11_27 :
    m9aaa_02_odBoxOk 11
      ⟨173, 181, 8, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od11_28 :
    m9aaa_02_odBoxOk 11
      ⟨181, 189, 8, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od11_29 :
    m9aaa_02_odBoxOk 11
      ⟨189, 197, 8, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od11_30 :
    m9aaa_02_odBoxOk 11
      ⟨197, 205, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od11_31 :
    m9aaa_02_odBoxOk 11
      ⟨205, 213, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od11_32 :
    m9aaa_02_odBoxOk 11
      ⟨213, 221, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od11_33 :
    m9aaa_02_odBoxOk 11
      ⟨221, 237, 8, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od11_34 :
    m9aaa_02_odBoxOk 11
      ⟨237, 253, 8, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od11_35 :
    m9aaa_02_odBoxOk 11
      ⟨253, 269, 8, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od11_36 :
    m9aaa_02_odBoxOk 11
      ⟨269, 285, 8, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od11_37 :
    m9aaa_02_odBoxOk 11
      ⟨285, 301, 8, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od11_38 :
    m9aaa_02_odBoxOk 11
      ⟨301, 317, 8, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od11_39 :
    m9aaa_02_odBoxOk 11
      ⟨317, 333, 8, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od11_40 :
    m9aaa_02_odBoxOk 11
      ⟨333, 365, 8, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od11_41 :
    m9aaa_02_odBoxOk 11
      ⟨365, 384, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m9aaa_02_od11_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_02_pPos m9aaa_02_pNeg m9aaa_02_pPosCol m9aaa_02_pNegCol
      8240 8256 21810 21835 16000 11
      48 1 12 1 m9aaa_02_od11_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od11_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od11_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od11_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od11_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od11_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od11_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od11_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od11_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od11_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od11_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od11_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od11_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od11_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od11_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od11_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od11_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od11_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od11_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od11_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od11_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od11_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od11_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od11_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od11_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od11_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od11_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od11_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od11_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od11_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od11_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od11_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od11_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od11_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od11_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od11_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od11_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od11_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od11_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od11_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od11_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od11_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od11_41 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9aaa_02_od12_0 :
    m9aaa_02_odBoxOk 12
      ⟨104, 105, 8, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od12_1 :
    m9aaa_02_odBoxOk 12
      ⟨105, 106, 8, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od12_2 :
    m9aaa_02_odBoxOk 12
      ⟨106, 107, 8, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od12_3 :
    m9aaa_02_odBoxOk 12
      ⟨107, 108, 8, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od12_4 :
    m9aaa_02_odBoxOk 12
      ⟨108, 109, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od12_5 :
    m9aaa_02_odBoxOk 12
      ⟨109, 110, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od12_6 :
    m9aaa_02_odBoxOk 12
      ⟨110, 111, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od12_7 :
    m9aaa_02_odBoxOk 12
      ⟨111, 112, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od12_8 :
    m9aaa_02_odBoxOk 12
      ⟨112, 113, 8, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od12_9 :
    m9aaa_02_odBoxOk 12
      ⟨113, 115, 8, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od12_10 :
    m9aaa_02_odBoxOk 12
      ⟨115, 117, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od12_11 :
    m9aaa_02_odBoxOk 12
      ⟨117, 119, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od12_12 :
    m9aaa_02_odBoxOk 12
      ⟨119, 121, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od12_13 :
    m9aaa_02_odBoxOk 12
      ⟨121, 123, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od12_14 :
    m9aaa_02_odBoxOk 12
      ⟨123, 125, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od12_15 :
    m9aaa_02_odBoxOk 12
      ⟨125, 127, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od12_16 :
    m9aaa_02_odBoxOk 12
      ⟨127, 129, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od12_17 :
    m9aaa_02_odBoxOk 12
      ⟨129, 131, 8, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od12_18 :
    m9aaa_02_odBoxOk 12
      ⟨131, 133, 8, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od12_19 :
    m9aaa_02_odBoxOk 12
      ⟨133, 135, 8, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od12_20 :
    m9aaa_02_odBoxOk 12
      ⟨135, 137, 8, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od12_21 :
    m9aaa_02_odBoxOk 12
      ⟨137, 141, 8, 31, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od12_22 :
    m9aaa_02_odBoxOk 12
      ⟨141, 145, 8, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od12_23 :
    m9aaa_02_odBoxOk 12
      ⟨145, 149, 8, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od12_24 :
    m9aaa_02_odBoxOk 12
      ⟨149, 153, 8, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od12_25 :
    m9aaa_02_odBoxOk 12
      ⟨153, 157, 8, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od12_26 :
    m9aaa_02_odBoxOk 12
      ⟨157, 161, 8, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od12_27 :
    m9aaa_02_odBoxOk 12
      ⟨161, 165, 8, 28, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od12_28 :
    m9aaa_02_odBoxOk 12
      ⟨165, 169, 8, 28, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od12_29 :
    m9aaa_02_odBoxOk 12
      ⟨169, 173, 8, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od12_30 :
    m9aaa_02_odBoxOk 12
      ⟨173, 177, 8, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od12_31 :
    m9aaa_02_odBoxOk 12
      ⟨177, 181, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od12_32 :
    m9aaa_02_odBoxOk 12
      ⟨181, 185, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od12_33 :
    m9aaa_02_odBoxOk 12
      ⟨185, 189, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od12_34 :
    m9aaa_02_odBoxOk 12
      ⟨189, 193, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od12_35 :
    m9aaa_02_odBoxOk 12
      ⟨193, 197, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od12_36 :
    m9aaa_02_odBoxOk 12
      ⟨197, 201, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od12_37 :
    m9aaa_02_odBoxOk 12
      ⟨201, 205, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od12_38 :
    m9aaa_02_odBoxOk 12
      ⟨205, 209, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od12_39 :
    m9aaa_02_odBoxOk 12
      ⟨209, 213, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od12_40 :
    m9aaa_02_odBoxOk 12
      ⟨213, 217, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od12_41 :
    m9aaa_02_odBoxOk 12
      ⟨217, 221, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od12_42 :
    m9aaa_02_odBoxOk 12
      ⟨221, 229, 8, 21, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od12_43 :
    m9aaa_02_odBoxOk 12
      ⟨229, 237, 8, 20, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od12_44 :
    m9aaa_02_odBoxOk 12
      ⟨237, 245, 8, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od12_45 :
    m9aaa_02_odBoxOk 12
      ⟨245, 253, 8, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od12_46 :
    m9aaa_02_odBoxOk 12
      ⟨253, 261, 8, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od12_47 :
    m9aaa_02_odBoxOk 12
      ⟨261, 269, 8, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od12_48 :
    m9aaa_02_odBoxOk 12
      ⟨269, 277, 8, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od12_49 :
    m9aaa_02_odBoxOk 12
      ⟨277, 285, 8, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od12_50 :
    m9aaa_02_odBoxOk 12
      ⟨285, 293, 8, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od12_51 :
    m9aaa_02_odBoxOk 12
      ⟨293, 301, 8, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od12_52 :
    m9aaa_02_odBoxOk 12
      ⟨301, 309, 8, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od12_53 :
    m9aaa_02_odBoxOk 12
      ⟨309, 317, 8, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od12_54 :
    m9aaa_02_odBoxOk 12
      ⟨317, 325, 8, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od12_55 :
    m9aaa_02_odBoxOk 12
      ⟨325, 333, 8, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od12_56 :
    m9aaa_02_odBoxOk 12
      ⟨333, 341, 8, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od12_57 :
    m9aaa_02_odBoxOk 12
      ⟨341, 349, 8, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od12_58 :
    m9aaa_02_odBoxOk 12
      ⟨349, 365, 8, 5, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od12_59 :
    m9aaa_02_odBoxOk 12
      ⟨730, 749, 16, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_02_od12_60 :
    m9aaa_02_odBoxOk 12
      ⟨749, 768, 16, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9aaa_02_od12_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_02_pPos m9aaa_02_pNeg m9aaa_02_pPosCol m9aaa_02_pNegCol
      8240 8256 21810 21835 16000 12
      48 1 13 1 m9aaa_02_od12_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od12_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od12_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od12_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od12_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od12_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od12_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od12_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od12_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od12_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od12_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od12_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od12_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od12_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od12_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od12_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od12_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od12_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od12_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od12_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od12_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od12_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od12_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od12_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od12_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od12_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od12_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od12_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od12_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od12_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od12_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od12_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od12_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od12_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od12_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od12_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od12_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od12_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od12_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od12_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od12_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od12_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od12_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od12_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od12_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od12_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od12_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od12_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od12_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od12_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od12_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od12_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od12_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od12_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od12_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od12_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od12_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od12_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od12_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od12_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od12_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_02_od12_60 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
