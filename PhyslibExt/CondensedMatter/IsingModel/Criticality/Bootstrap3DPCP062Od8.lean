/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP062Core

/-!
# Parent Odd Continuum Chunk 8 for `[517/1000,324/625]x[697/500,349/250]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp062_od8_s0_0 :
    pcp062_odBoxOk 8
      ⟨72, 73, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp062_od8_s0_1 :
    pcp062_odBoxOk 8
      ⟨73, 74, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp062_od8_s0_2 :
    pcp062_odBoxOk 8
      ⟨74, 75, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp062_od8_s0_3 :
    pcp062_odBoxOk 8
      ⟨75, 76, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp062_od8_s0_4 :
    pcp062_odBoxOk 8
      ⟨152, 153, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od8_s0_5 :
    pcp062_odBoxOk 8
      ⟨153, 154, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od8_s0_6 :
    pcp062_odBoxOk 8
      ⟨154, 155, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od8_s0_7 :
    pcp062_odBoxOk 8
      ⟨155, 156, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od8_s0_8 :
    pcp062_odBoxOk 8
      ⟨156, 157, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od8_s0_9 :
    pcp062_odBoxOk 8
      ⟨157, 158, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od8_s0_10 :
    pcp062_odBoxOk 8
      ⟨316, 317, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od8_s0_11 :
    pcp062_odBoxOk 8
      ⟨317, 318, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od8_s0_12 :
    pcp062_odBoxOk 8
      ⟨318, 319, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od8_s0_13 :
    pcp062_odBoxOk 8
      ⟨319, 320, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od8_s0_14 :
    pcp062_odBoxOk 8
      ⟨320, 321, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od8_s0_15 :
    pcp062_odBoxOk 8
      ⟨321, 322, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od8_s0_16 :
    pcp062_odBoxOk 8
      ⟨644, 645, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od8_s0_17 :
    pcp062_odBoxOk 8
      ⟨645, 646, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od8_s0_18 :
    pcp062_odBoxOk 8
      ⟨646, 647, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od8_s0_19 :
    pcp062_odBoxOk 8
      ⟨647, 648, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od8_s0_20 :
    pcp062_odBoxOk 8
      ⟨648, 649, 64, 38, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od8_s0_21 :
    pcp062_odBoxOk 8
      ⟨1298, 1299, 128, 38, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od8_s0_22 :
    pcp062_odBoxOk 8
      ⟨1299, 1300, 128, 38, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od8_s0_23 :
    pcp062_odBoxOk 8
      ⟨2600, 2601, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od8_s0_24 :
    pcp062_odBoxOk 8
      ⟨5202, 5203, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od8_s0_25 :
    pcp062_odBoxOk 8
      ⟨10406, 10407, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
def pcp062_od8_s0_boxes : List OddFastBox :=
  [⟨72, 73, 8, 39, 8, 1, true⟩, ⟨73, 74, 8, 39, 8, 1, true⟩, ⟨74, 75, 8, 39, 8, 1, true⟩,
   ⟨75, 76, 8, 39, 9, 1, true⟩, ⟨152, 153, 16, 39, 8, 1, false⟩, ⟨153, 154, 16, 39, 8, 1, false⟩,
   ⟨154, 155, 16, 39, 8, 1, false⟩, ⟨155, 156, 16, 39, 9, 1, false⟩,
   ⟨156, 157, 16, 39, 9, 1, false⟩, ⟨157, 158, 16, 39, 10, 1, false⟩,
   ⟨316, 317, 32, 39, 9, 1, false⟩, ⟨317, 318, 32, 39, 9, 1, false⟩,
   ⟨318, 319, 32, 39, 9, 1, false⟩, ⟨319, 320, 32, 39, 9, 1, false⟩,
   ⟨320, 321, 32, 38, 10, 1, false⟩, ⟨321, 322, 32, 38, 11, 1, false⟩,
   ⟨644, 645, 64, 38, 10, 1, false⟩, ⟨645, 646, 64, 38, 10, 1, false⟩,
   ⟨646, 647, 64, 38, 11, 1, false⟩, ⟨647, 648, 64, 38, 11, 1, false⟩,
   ⟨648, 649, 64, 38, 14, 1, false⟩, ⟨1298, 1299, 128, 38, 12, 1, false⟩,
   ⟨1299, 1300, 128, 38, 13, 1, false⟩, ⟨2600, 2601, 256, 44, 13, 1, false⟩,
   ⟨5202, 5203, 512, 44, 14, 1, false⟩, ⟨10406, 10407, 1024, 44, 15, 1, false⟩]
theorem pcp062_od8_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp062_pPos pcp062_pNeg pcp062_pPosCol pcp062_pNegCol
      2585 2592 6970 6980 5000 8 48 1 10407 1024 72 8 pcp062_od8_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s0_25 <|
  checkOddSegFast_nil (by decide)

theorem pcp062_od8_s0 :
    OnRect 2585 2592 6970 6980 5000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp062_alpha 48 1 8
        72 8 10407 1024) :=
  pcp062_oddSeg 8 72 8 (by decide) 10407 1024 (by decide)
    pcp062_od8_s0_boxes rfl pcp062_od8_s0_ok

theorem pcp062_od8_s1_0 :
    pcp062_odBoxOk 8
      ⟨10439, 10441, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od8_s1_1 :
    pcp062_odBoxOk 8
      ⟨10441, 10445, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od8_s1_2 :
    pcp062_odBoxOk 8
      ⟨10445, 10453, 1024, 38, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od8_s1_3 :
    pcp062_odBoxOk 8
      ⟨10453, 10461, 1024, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od8_s1_4 :
    pcp062_odBoxOk 8
      ⟨10461, 10477, 1024, 38, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od8_s1_5 :
    pcp062_odBoxOk 8
      ⟨10477, 10493, 1024, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od8_s1_6 :
    pcp062_odBoxOk 8
      ⟨10493, 10509, 1024, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od8_s1_7 :
    pcp062_odBoxOk 8
      ⟨10509, 10525, 1024, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od8_s1_8 :
    pcp062_odBoxOk 8
      ⟨10525, 10557, 1024, 38, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od8_s1_9 :
    pcp062_odBoxOk 8
      ⟨10557, 10589, 1024, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od8_s1_10 :
    pcp062_odBoxOk 8
      ⟨10589, 10621, 1024, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od8_s1_11 :
    pcp062_odBoxOk 8
      ⟨10621, 10653, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od8_s1_12 :
    pcp062_odBoxOk 8
      ⟨10653, 10685, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od8_s1_13 :
    pcp062_odBoxOk 8
      ⟨10685, 10717, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od8_s1_14 :
    pcp062_odBoxOk 8
      ⟨10717, 10781, 1024, 38, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od8_s1_15 :
    pcp062_odBoxOk 8
      ⟨10781, 10845, 1024, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od8_s1_16 :
    pcp062_odBoxOk 8
      ⟨10845, 10909, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od8_s1_17 :
    pcp062_odBoxOk 8
      ⟨10909, 10973, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od8_s1_18 :
    pcp062_odBoxOk 8
      ⟨10973, 11037, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od8_s1_19 :
    pcp062_odBoxOk 8
      ⟨11037, 11101, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od8_s1_20 :
    pcp062_odBoxOk 8
      ⟨11101, 11165, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od8_s1_21 :
    pcp062_odBoxOk 8
      ⟨11165, 11229, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od8_s1_22 :
    pcp062_odBoxOk 8
      ⟨11229, 11293, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od8_s1_23 :
    pcp062_odBoxOk 8
      ⟨11293, 11357, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od8_s1_24 :
    pcp062_odBoxOk 8
      ⟨11357, 11421, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od8_s1_25 :
    pcp062_odBoxOk 8
      ⟨11421, 11485, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od8_s1_26 :
    pcp062_odBoxOk 8
      ⟨11485, 11549, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od8_s1_27 :
    pcp062_odBoxOk 8
      ⟨11549, 11677, 1024, 37, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od8_s1_28 :
    pcp062_odBoxOk 8
      ⟨11677, 11805, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od8_s1_29 :
    pcp062_odBoxOk 8
      ⟨11805, 11933, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od8_s1_30 :
    pcp062_odBoxOk 8
      ⟨11933, 12061, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od8_s1_31 :
    pcp062_odBoxOk 8
      ⟨12061, 12189, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od8_s1_32 :
    pcp062_odBoxOk 8
      ⟨12189, 12317, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od8_s1_33 :
    pcp062_odBoxOk 8
      ⟨12317, 12445, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od8_s1_34 :
    pcp062_odBoxOk 8
      ⟨12445, 12573, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od8_s1_35 :
    pcp062_odBoxOk 8
      ⟨12573, 12701, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od8_s1_36 :
    pcp062_odBoxOk 8
      ⟨12701, 12829, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od8_s1_37 :
    pcp062_odBoxOk 8
      ⟨12829, 12957, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od8_s1_38 :
    pcp062_odBoxOk 8
      ⟨12957, 13085, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od8_s1_39 :
    pcp062_odBoxOk 8
      ⟨13085, 13213, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od8_s1_40 :
    pcp062_odBoxOk 8
      ⟨13213, 13341, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od8_s1_41 :
    pcp062_odBoxOk 8
      ⟨13341, 13469, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od8_s1_42 :
    pcp062_odBoxOk 8
      ⟨13469, 13597, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od8_s1_43 :
    pcp062_odBoxOk 8
      ⟨13597, 13725, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od8_s1_44 :
    pcp062_odBoxOk 8
      ⟨13725, 13853, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od8_s1_45 :
    pcp062_odBoxOk 8
      ⟨13853, 13981, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od8_s1_46 :
    pcp062_odBoxOk 8
      ⟨13981, 14109, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od8_s1_47 :
    pcp062_odBoxOk 8
      ⟨14109, 14237, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od8_s1_48 :
    pcp062_odBoxOk 8
      ⟨14237, 14365, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od8_s1_49 :
    pcp062_odBoxOk 8
      ⟨14365, 14621, 1024, 34, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od8_s1_50 :
    pcp062_odBoxOk 8
      ⟨14621, 14877, 1024, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od8_s1_51 :
    pcp062_odBoxOk 8
      ⟨14877, 15133, 1024, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od8_s1_52 :
    pcp062_odBoxOk 8
      ⟨15133, 15389, 1024, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od8_s1_53 :
    pcp062_odBoxOk 8
      ⟨15389, 15645, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od8_s1_54 :
    pcp062_odBoxOk 8
      ⟨15645, 15901, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od8_s1_55 :
    pcp062_odBoxOk 8
      ⟨15901, 16157, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od8_s1_56 :
    pcp062_odBoxOk 8
      ⟨16157, 16413, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od8_s1_57 :
    pcp062_odBoxOk 8
      ⟨16413, 16669, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od8_s1_58 :
    pcp062_odBoxOk 8
      ⟨16669, 16925, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od8_s1_59 :
    pcp062_odBoxOk 8
      ⟨16925, 17181, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od8_s1_60 :
    pcp062_odBoxOk 8
      ⟨17181, 17437, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od8_s1_61 :
    pcp062_odBoxOk 8
      ⟨17437, 17693, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od8_s1_62 :
    pcp062_odBoxOk 8
      ⟨17693, 18205, 1024, 31, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od8_s1_63 :
    pcp062_odBoxOk 8
      ⟨18205, 18717, 1024, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od8_s1_64 :
    pcp062_odBoxOk 8
      ⟨18717, 19229, 1024, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od8_s1_65 :
    pcp062_odBoxOk 8
      ⟨19229, 19741, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od8_s1_66 :
    pcp062_odBoxOk 8
      ⟨19741, 20253, 1024, 29, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od8_s1_67 :
    pcp062_odBoxOk 8
      ⟨20253, 20765, 1024, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od8_s1_68 :
    pcp062_odBoxOk 8
      ⟨20765, 21277, 1024, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od8_s1_69 :
    pcp062_odBoxOk 8
      ⟨21277, 21789, 1024, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od8_s1_70 :
    pcp062_odBoxOk 8
      ⟨21789, 22301, 1024, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od8_s1_71 :
    pcp062_odBoxOk 8
      ⟨22301, 22813, 1024, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od8_s1_72 :
    pcp062_odBoxOk 8
      ⟨22813, 23325, 1024, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od8_s1_73 :
    pcp062_odBoxOk 8
      ⟨23325, 23837, 1024, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od8_s1_74 :
    pcp062_odBoxOk 8
      ⟨23837, 24861, 1024, 25, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od8_s1_75 :
    pcp062_odBoxOk 8
      ⟨24861, 25885, 1024, 24, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od8_s1_76 :
    pcp062_odBoxOk 8
      ⟨25885, 26909, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od8_s1_77 :
    pcp062_odBoxOk 8
      ⟨26909, 27933, 1024, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od8_s1_78 :
    pcp062_odBoxOk 8
      ⟨27933, 28957, 1024, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od8_s1_79 :
    pcp062_odBoxOk 8
      ⟨28957, 29981, 1024, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od8_s1_80 :
    pcp062_odBoxOk 8
      ⟨29981, 31005, 1024, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od8_s1_81 :
    pcp062_odBoxOk 8
      ⟨31005, 32029, 1024, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od8_s1_82 :
    pcp062_odBoxOk 8
      ⟨32029, 33053, 1024, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od8_s1_83 :
    pcp062_odBoxOk 8
      ⟨33053, 34077, 1024, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od8_s1_84 :
    pcp062_odBoxOk 8
      ⟨34077, 35101, 1024, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od8_s1_85 :
    pcp062_odBoxOk 8
      ⟨35101, 36125, 1024, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od8_s1_86 :
    pcp062_odBoxOk 8
      ⟨36125, 37149, 1024, 13, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od8_s1_87 :
    pcp062_odBoxOk 8
      ⟨37149, 38173, 1024, 12, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od8_s1_88 :
    pcp062_odBoxOk 8
      ⟨38173, 40221, 1024, 11, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od8_s1_89 :
    pcp062_odBoxOk 8
      ⟨40221, 42269, 1024, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od8_s1_90 :
    pcp062_odBoxOk 8
      ⟨42269, 44317, 1024, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od8_s1_91 :
    pcp062_odBoxOk 8
      ⟨44317, 46365, 1024, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od8_s1_92 :
    pcp062_odBoxOk 8
      ⟨92730, 95517, 2048, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od8_s1_93 :
    pcp062_odBoxOk 8
      ⟨95517, 98304, 2048, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp062_od8_s1_boxes_c0 : List OddFastBox :=
  [⟨10439, 10441, 1024, 44, 13, 1, false⟩, ⟨10441, 10445, 1024, 44, 13, 1, false⟩,
   ⟨10445, 10453, 1024, 38, 13, 1, false⟩, ⟨10453, 10461, 1024, 38, 11, 1, false⟩,
   ⟨10461, 10477, 1024, 38, 13, 1, false⟩, ⟨10477, 10493, 1024, 38, 11, 1, false⟩,
   ⟨10493, 10509, 1024, 38, 11, 1, false⟩, ⟨10509, 10525, 1024, 38, 10, 1, false⟩,
   ⟨10525, 10557, 1024, 38, 12, 1, false⟩, ⟨10557, 10589, 1024, 38, 10, 1, false⟩,
   ⟨10589, 10621, 1024, 38, 10, 1, false⟩, ⟨10621, 10653, 1024, 38, 9, 1, false⟩,
   ⟨10653, 10685, 1024, 38, 9, 1, false⟩, ⟨10685, 10717, 1024, 38, 9, 1, false⟩,
   ⟨10717, 10781, 1024, 38, 13, 1, false⟩, ⟨10781, 10845, 1024, 38, 10, 1, false⟩,
   ⟨10845, 10909, 1024, 38, 9, 1, false⟩, ⟨10909, 10973, 1024, 38, 9, 1, false⟩,
   ⟨10973, 11037, 1024, 38, 8, 1, false⟩, ⟨11037, 11101, 1024, 38, 8, 1, false⟩,
   ⟨11101, 11165, 1024, 38, 8, 1, false⟩, ⟨11165, 11229, 1024, 38, 8, 1, false⟩,
   ⟨11229, 11293, 1024, 38, 7, 1, false⟩, ⟨11293, 11357, 1024, 37, 7, 1, false⟩,
   ⟨11357, 11421, 1024, 37, 7, 1, false⟩, ⟨11421, 11485, 1024, 37, 7, 1, false⟩,
   ⟨11485, 11549, 1024, 37, 7, 1, false⟩, ⟨11549, 11677, 1024, 37, 11, 1, false⟩,
   ⟨11677, 11805, 1024, 37, 9, 1, false⟩, ⟨11805, 11933, 1024, 37, 9, 1, false⟩,
   ⟨11933, 12061, 1024, 37, 8, 1, false⟩, ⟨12061, 12189, 1024, 37, 8, 1, false⟩,
   ⟨12189, 12317, 1024, 37, 8, 1, false⟩, ⟨12317, 12445, 1024, 36, 7, 1, false⟩,
   ⟨12445, 12573, 1024, 36, 7, 1, false⟩, ⟨12573, 12701, 1024, 36, 7, 1, false⟩,
   ⟨12701, 12829, 1024, 36, 7, 1, false⟩, ⟨12829, 12957, 1024, 36, 7, 1, false⟩,
   ⟨12957, 13085, 1024, 36, 7, 1, false⟩, ⟨13085, 13213, 1024, 36, 7, 1, false⟩,
   ⟨13213, 13341, 1024, 36, 7, 1, false⟩, ⟨13341, 13469, 1024, 35, 7, 1, false⟩,
   ⟨13469, 13597, 1024, 35, 7, 1, false⟩, ⟨13597, 13725, 1024, 35, 6, 1, false⟩,
   ⟨13725, 13853, 1024, 35, 6, 1, false⟩, ⟨13853, 13981, 1024, 35, 6, 1, false⟩,
   ⟨13981, 14109, 1024, 35, 6, 1, false⟩, ⟨14109, 14237, 1024, 35, 6, 1, false⟩,
   ⟨14237, 14365, 1024, 35, 6, 1, false⟩, ⟨14365, 14621, 1024, 34, 9, 1, false⟩,
   ⟨14621, 14877, 1024, 34, 7, 1, false⟩, ⟨14877, 15133, 1024, 34, 7, 1, false⟩,
   ⟨15133, 15389, 1024, 34, 7, 1, false⟩, ⟨15389, 15645, 1024, 33, 6, 1, false⟩,
   ⟨15645, 15901, 1024, 33, 6, 1, false⟩, ⟨15901, 16157, 1024, 33, 6, 1, false⟩,
   ⟨16157, 16413, 1024, 33, 5, 1, false⟩, ⟨16413, 16669, 1024, 32, 5, 1, false⟩,
   ⟨16669, 16925, 1024, 32, 5, 1, false⟩, ⟨16925, 17181, 1024, 32, 5, 1, false⟩]
def pcp062_od8_s1_boxes_c1 : List OddFastBox :=
  [⟨17181, 17437, 1024, 32, 5, 1, false⟩, ⟨17437, 17693, 1024, 31, 5, 1, false⟩,
   ⟨17693, 18205, 1024, 31, 7, 1, false⟩, ⟨18205, 18717, 1024, 31, 6, 1, false⟩,
   ⟨18717, 19229, 1024, 30, 6, 1, false⟩, ⟨19229, 19741, 1024, 30, 5, 1, false⟩,
   ⟨19741, 20253, 1024, 29, 6, 0, false⟩, ⟨20253, 20765, 1024, 29, 5, 0, false⟩,
   ⟨20765, 21277, 1024, 28, 5, 0, false⟩, ⟨21277, 21789, 1024, 28, 5, 0, false⟩,
   ⟨21789, 22301, 1024, 27, 5, 0, false⟩, ⟨22301, 22813, 1024, 27, 5, 0, false⟩,
   ⟨22813, 23325, 1024, 26, 5, 0, false⟩, ⟨23325, 23837, 1024, 26, 5, 0, false⟩,
   ⟨23837, 24861, 1024, 25, 7, 1, false⟩, ⟨24861, 25885, 1024, 24, 7, 0, false⟩,
   ⟨25885, 26909, 1024, 23, 5, 0, false⟩, ⟨26909, 27933, 1024, 22, 5, 0, false⟩,
   ⟨27933, 28957, 1024, 21, 5, 0, false⟩, ⟨28957, 29981, 1024, 20, 5, 0, false⟩,
   ⟨29981, 31005, 1024, 19, 5, 0, false⟩, ⟨31005, 32029, 1024, 18, 5, 0, false⟩,
   ⟨32029, 33053, 1024, 17, 5, 0, false⟩, ⟨33053, 34077, 1024, 16, 4, 0, false⟩,
   ⟨34077, 35101, 1024, 15, 4, 0, false⟩, ⟨35101, 36125, 1024, 14, 4, 0, false⟩,
   ⟨36125, 37149, 1024, 13, 4, 0, false⟩, ⟨37149, 38173, 1024, 12, 4, 0, false⟩,
   ⟨38173, 40221, 1024, 11, 7, 1, false⟩, ⟨40221, 42269, 1024, 9, 6, 0, false⟩,
   ⟨42269, 44317, 1024, 7, 5, 0, false⟩, ⟨44317, 46365, 1024, 5, 5, 0, false⟩,
   ⟨92730, 95517, 2048, 3, 3, 0, false⟩, ⟨95517, 98304, 2048, 2, 2, 0, false⟩]
def pcp062_od8_s1_boxes : List OddFastBox :=
  pcp062_od8_s1_boxes_c0 ++ pcp062_od8_s1_boxes_c1
private theorem pcp062_od8_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp062_pPos pcp062_pNeg pcp062_pPosCol pcp062_pNegCol
      2585 2592 6970 6980 5000 8 48 1 98304 2048
      17181 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp062_pPos pcp062_pNeg pcp062_pPosCol pcp062_pNegCol
      2585 2592 6970 6980 5000 8 48 1 98304 2048
      10439 1024 (pcp062_od8_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s1_59 <|
  hr
private theorem pcp062_od8_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp062_pPos pcp062_pNeg pcp062_pPosCol pcp062_pNegCol
      2585 2592 6970 6980 5000 8 48 1 98304 2048
      17181 1024 pcp062_od8_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od8_s1_93 <|
  checkOddSegFast_nil (by decide)
theorem pcp062_od8_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp062_pPos pcp062_pNeg pcp062_pPosCol pcp062_pNegCol
      2585 2592 6970 6980 5000 8 48 1 98304 2048
      10439 1024 pcp062_od8_s1_boxes = true :=
  pcp062_od8_s1_ok_s0 <|
  pcp062_od8_s1_ok_last

theorem pcp062_od8_s1 :
    OnRect 2585 2592 6970 6980 5000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp062_alpha 48 1 8
        10439 1024 98304 2048) :=
  pcp062_oddSeg 8 10439 1024 (by decide) 98304 2048 (by decide)
    pcp062_od8_s1_boxes rfl pcp062_od8_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
