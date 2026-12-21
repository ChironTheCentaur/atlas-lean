/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP006Core

/-!
# Parent Odd Continuum Chunk 8 for `[103/200,517/1000]x[139/100,557/400]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp006_od8_s0_0 :
    pcp006_odBoxOk 8
      ⟨72, 73, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp006_od8_s0_1 :
    pcp006_odBoxOk 8
      ⟨73, 74, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp006_od8_s0_2 :
    pcp006_odBoxOk 8
      ⟨74, 75, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp006_od8_s0_3 :
    pcp006_odBoxOk 8
      ⟨75, 76, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp006_od8_s0_4 :
    pcp006_odBoxOk 8
      ⟨152, 153, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od8_s0_5 :
    pcp006_odBoxOk 8
      ⟨153, 154, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od8_s0_6 :
    pcp006_odBoxOk 8
      ⟨154, 155, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od8_s0_7 :
    pcp006_odBoxOk 8
      ⟨155, 156, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od8_s0_8 :
    pcp006_odBoxOk 8
      ⟨156, 157, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od8_s0_9 :
    pcp006_odBoxOk 8
      ⟨157, 158, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od8_s0_10 :
    pcp006_odBoxOk 8
      ⟨316, 317, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od8_s0_11 :
    pcp006_odBoxOk 8
      ⟨317, 318, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od8_s0_12 :
    pcp006_odBoxOk 8
      ⟨318, 319, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od8_s0_13 :
    pcp006_odBoxOk 8
      ⟨319, 320, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od8_s0_14 :
    pcp006_odBoxOk 8
      ⟨320, 321, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od8_s0_15 :
    pcp006_odBoxOk 8
      ⟨321, 322, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od8_s0_16 :
    pcp006_odBoxOk 8
      ⟨644, 645, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od8_s0_17 :
    pcp006_odBoxOk 8
      ⟨645, 646, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od8_s0_18 :
    pcp006_odBoxOk 8
      ⟨646, 647, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od8_s0_19 :
    pcp006_odBoxOk 8
      ⟨647, 648, 64, 38, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od8_s0_20 :
    pcp006_odBoxOk 8
      ⟨1296, 1297, 128, 38, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od8_s0_21 :
    pcp006_odBoxOk 8
      ⟨1297, 1298, 128, 38, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od8_s0_22 :
    pcp006_odBoxOk 8
      ⟨2596, 2597, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od8_s0_23 :
    pcp006_odBoxOk 8
      ⟨10388, 10389, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
def pcp006_od8_s0_boxes : List OddFastBox :=
  [⟨72, 73, 8, 39, 8, 1, true⟩, ⟨73, 74, 8, 39, 8, 1, true⟩, ⟨74, 75, 8, 39, 8, 1, true⟩,
   ⟨75, 76, 8, 39, 9, 1, true⟩, ⟨152, 153, 16, 39, 8, 1, false⟩, ⟨153, 154, 16, 39, 8, 1, false⟩,
   ⟨154, 155, 16, 39, 8, 1, false⟩, ⟨155, 156, 16, 39, 9, 1, false⟩,
   ⟨156, 157, 16, 39, 9, 1, false⟩, ⟨157, 158, 16, 39, 10, 1, false⟩,
   ⟨316, 317, 32, 39, 9, 1, false⟩, ⟨317, 318, 32, 39, 9, 1, false⟩,
   ⟨318, 319, 32, 39, 9, 1, false⟩, ⟨319, 320, 32, 39, 10, 1, false⟩,
   ⟨320, 321, 32, 38, 10, 1, false⟩, ⟨321, 322, 32, 38, 11, 1, false⟩,
   ⟨644, 645, 64, 38, 10, 1, false⟩, ⟨645, 646, 64, 38, 11, 1, false⟩,
   ⟨646, 647, 64, 38, 11, 1, false⟩, ⟨647, 648, 64, 38, 13, 1, false⟩,
   ⟨1296, 1297, 128, 38, 12, 1, false⟩, ⟨1297, 1298, 128, 38, 13, 1, false⟩,
   ⟨2596, 2597, 256, 44, 15, 1, false⟩, ⟨10388, 10389, 1024, 44, 16, 1, false⟩]
theorem pcp006_od8_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp006_pPos pcp006_pNeg pcp006_pPosCol pcp006_pNegCol
      1030 1034 2780 2785 2000 8 48 1 10389 1024 72 8 pcp006_od8_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s0_23 <|
  checkOddSegFast_nil (by decide)

theorem pcp006_od8_s0 :
    OnRect 1030 1034 2780 2785 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp006_alpha 48 1 8
        72 8 10389 1024) :=
  pcp006_oddSeg 8 72 8 (by decide) 10389 1024 (by decide)
    pcp006_od8_s0_boxes rfl pcp006_od8_s0_ok

theorem pcp006_od8_s1_0 :
    pcp006_odBoxOk 8
      ⟨10437, 10439, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od8_s1_1 :
    pcp006_odBoxOk 8
      ⟨10439, 10443, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od8_s1_2 :
    pcp006_odBoxOk 8
      ⟨10443, 10451, 1024, 38, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od8_s1_3 :
    pcp006_odBoxOk 8
      ⟨10451, 10467, 1024, 38, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od8_s1_4 :
    pcp006_odBoxOk 8
      ⟨10467, 10483, 1024, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od8_s1_5 :
    pcp006_odBoxOk 8
      ⟨10483, 10499, 1024, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od8_s1_6 :
    pcp006_odBoxOk 8
      ⟨10499, 10515, 1024, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od8_s1_7 :
    pcp006_odBoxOk 8
      ⟨10515, 10547, 1024, 38, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od8_s1_8 :
    pcp006_odBoxOk 8
      ⟨10547, 10579, 1024, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od8_s1_9 :
    pcp006_odBoxOk 8
      ⟨10579, 10611, 1024, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od8_s1_10 :
    pcp006_odBoxOk 8
      ⟨10611, 10643, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od8_s1_11 :
    pcp006_odBoxOk 8
      ⟨10643, 10675, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od8_s1_12 :
    pcp006_odBoxOk 8
      ⟨10675, 10707, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od8_s1_13 :
    pcp006_odBoxOk 8
      ⟨10707, 10771, 1024, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od8_s1_14 :
    pcp006_odBoxOk 8
      ⟨10771, 10835, 1024, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od8_s1_15 :
    pcp006_odBoxOk 8
      ⟨10835, 10899, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od8_s1_16 :
    pcp006_odBoxOk 8
      ⟨10899, 10963, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od8_s1_17 :
    pcp006_odBoxOk 8
      ⟨10963, 11027, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od8_s1_18 :
    pcp006_odBoxOk 8
      ⟨11027, 11091, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od8_s1_19 :
    pcp006_odBoxOk 8
      ⟨11091, 11155, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od8_s1_20 :
    pcp006_odBoxOk 8
      ⟨11155, 11219, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od8_s1_21 :
    pcp006_odBoxOk 8
      ⟨11219, 11283, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od8_s1_22 :
    pcp006_odBoxOk 8
      ⟨11283, 11347, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od8_s1_23 :
    pcp006_odBoxOk 8
      ⟨11347, 11411, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od8_s1_24 :
    pcp006_odBoxOk 8
      ⟨11411, 11475, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od8_s1_25 :
    pcp006_odBoxOk 8
      ⟨11475, 11539, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od8_s1_26 :
    pcp006_odBoxOk 8
      ⟨11539, 11667, 1024, 37, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od8_s1_27 :
    pcp006_odBoxOk 8
      ⟨11667, 11795, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od8_s1_28 :
    pcp006_odBoxOk 8
      ⟨11795, 11923, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od8_s1_29 :
    pcp006_odBoxOk 8
      ⟨11923, 12051, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od8_s1_30 :
    pcp006_odBoxOk 8
      ⟨12051, 12179, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od8_s1_31 :
    pcp006_odBoxOk 8
      ⟨12179, 12307, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od8_s1_32 :
    pcp006_odBoxOk 8
      ⟨12307, 12435, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od8_s1_33 :
    pcp006_odBoxOk 8
      ⟨12435, 12563, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od8_s1_34 :
    pcp006_odBoxOk 8
      ⟨12563, 12691, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od8_s1_35 :
    pcp006_odBoxOk 8
      ⟨12691, 12819, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od8_s1_36 :
    pcp006_odBoxOk 8
      ⟨12819, 12947, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od8_s1_37 :
    pcp006_odBoxOk 8
      ⟨12947, 13075, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od8_s1_38 :
    pcp006_odBoxOk 8
      ⟨13075, 13203, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od8_s1_39 :
    pcp006_odBoxOk 8
      ⟨13203, 13331, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od8_s1_40 :
    pcp006_odBoxOk 8
      ⟨13331, 13459, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od8_s1_41 :
    pcp006_odBoxOk 8
      ⟨13459, 13587, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od8_s1_42 :
    pcp006_odBoxOk 8
      ⟨13587, 13715, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od8_s1_43 :
    pcp006_odBoxOk 8
      ⟨13715, 13843, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od8_s1_44 :
    pcp006_odBoxOk 8
      ⟨13843, 13971, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od8_s1_45 :
    pcp006_odBoxOk 8
      ⟨13971, 14099, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od8_s1_46 :
    pcp006_odBoxOk 8
      ⟨14099, 14227, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od8_s1_47 :
    pcp006_odBoxOk 8
      ⟨14227, 14483, 1024, 35, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od8_s1_48 :
    pcp006_odBoxOk 8
      ⟨14483, 14739, 1024, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od8_s1_49 :
    pcp006_odBoxOk 8
      ⟨14739, 14995, 1024, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od8_s1_50 :
    pcp006_odBoxOk 8
      ⟨14995, 15251, 1024, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od8_s1_51 :
    pcp006_odBoxOk 8
      ⟨15251, 15507, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od8_s1_52 :
    pcp006_odBoxOk 8
      ⟨15507, 15763, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od8_s1_53 :
    pcp006_odBoxOk 8
      ⟨15763, 16019, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od8_s1_54 :
    pcp006_odBoxOk 8
      ⟨16019, 16275, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od8_s1_55 :
    pcp006_odBoxOk 8
      ⟨16275, 16531, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od8_s1_56 :
    pcp006_odBoxOk 8
      ⟨16531, 16787, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od8_s1_57 :
    pcp006_odBoxOk 8
      ⟨16787, 17043, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od8_s1_58 :
    pcp006_odBoxOk 8
      ⟨17043, 17299, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od8_s1_59 :
    pcp006_odBoxOk 8
      ⟨17299, 17555, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od8_s1_60 :
    pcp006_odBoxOk 8
      ⟨17555, 18067, 1024, 31, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od8_s1_61 :
    pcp006_odBoxOk 8
      ⟨18067, 18579, 1024, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od8_s1_62 :
    pcp006_odBoxOk 8
      ⟨18579, 19091, 1024, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od8_s1_63 :
    pcp006_odBoxOk 8
      ⟨19091, 19603, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od8_s1_64 :
    pcp006_odBoxOk 8
      ⟨19603, 20115, 1024, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od8_s1_65 :
    pcp006_odBoxOk 8
      ⟨20115, 20627, 1024, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od8_s1_66 :
    pcp006_odBoxOk 8
      ⟨20627, 21139, 1024, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od8_s1_67 :
    pcp006_odBoxOk 8
      ⟨21139, 21651, 1024, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od8_s1_68 :
    pcp006_odBoxOk 8
      ⟨21651, 22163, 1024, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od8_s1_69 :
    pcp006_odBoxOk 8
      ⟨22163, 22675, 1024, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od8_s1_70 :
    pcp006_odBoxOk 8
      ⟨22675, 23187, 1024, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od8_s1_71 :
    pcp006_odBoxOk 8
      ⟨23187, 23699, 1024, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od8_s1_72 :
    pcp006_odBoxOk 8
      ⟨23699, 24211, 1024, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od8_s1_73 :
    pcp006_odBoxOk 8
      ⟨24211, 25235, 1024, 25, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od8_s1_74 :
    pcp006_odBoxOk 8
      ⟨25235, 26259, 1024, 24, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od8_s1_75 :
    pcp006_odBoxOk 8
      ⟨26259, 27283, 1024, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od8_s1_76 :
    pcp006_odBoxOk 8
      ⟨27283, 28307, 1024, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od8_s1_77 :
    pcp006_odBoxOk 8
      ⟨28307, 29331, 1024, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od8_s1_78 :
    pcp006_odBoxOk 8
      ⟨29331, 30355, 1024, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od8_s1_79 :
    pcp006_odBoxOk 8
      ⟨30355, 31379, 1024, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od8_s1_80 :
    pcp006_odBoxOk 8
      ⟨31379, 32403, 1024, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od8_s1_81 :
    pcp006_odBoxOk 8
      ⟨32403, 33427, 1024, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od8_s1_82 :
    pcp006_odBoxOk 8
      ⟨33427, 34451, 1024, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od8_s1_83 :
    pcp006_odBoxOk 8
      ⟨34451, 35475, 1024, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od8_s1_84 :
    pcp006_odBoxOk 8
      ⟨35475, 36499, 1024, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od8_s1_85 :
    pcp006_odBoxOk 8
      ⟨36499, 37523, 1024, 13, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od8_s1_86 :
    pcp006_odBoxOk 8
      ⟨37523, 38547, 1024, 12, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od8_s1_87 :
    pcp006_odBoxOk 8
      ⟨38547, 39571, 1024, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od8_s1_88 :
    pcp006_odBoxOk 8
      ⟨39571, 41619, 1024, 10, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od8_s1_89 :
    pcp006_odBoxOk 8
      ⟨41619, 43667, 1024, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od8_s1_90 :
    pcp006_odBoxOk 8
      ⟨43667, 45715, 1024, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od8_s1_91 :
    pcp006_odBoxOk 8
      ⟨91430, 94867, 2048, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od8_s1_92 :
    pcp006_odBoxOk 8
      ⟨94867, 98304, 2048, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp006_od8_s1_boxes_c0 : List OddFastBox :=
  [⟨10437, 10439, 1024, 44, 12, 1, false⟩, ⟨10439, 10443, 1024, 44, 12, 1, false⟩,
   ⟨10443, 10451, 1024, 38, 12, 1, false⟩, ⟨10451, 10467, 1024, 38, 13, 1, false⟩,
   ⟨10467, 10483, 1024, 38, 11, 1, false⟩, ⟨10483, 10499, 1024, 38, 11, 1, false⟩,
   ⟨10499, 10515, 1024, 38, 10, 1, false⟩, ⟨10515, 10547, 1024, 38, 12, 1, false⟩,
   ⟨10547, 10579, 1024, 38, 11, 1, false⟩, ⟨10579, 10611, 1024, 38, 10, 1, false⟩,
   ⟨10611, 10643, 1024, 38, 9, 1, false⟩, ⟨10643, 10675, 1024, 38, 9, 1, false⟩,
   ⟨10675, 10707, 1024, 38, 9, 1, false⟩, ⟨10707, 10771, 1024, 38, 11, 1, false⟩,
   ⟨10771, 10835, 1024, 38, 10, 1, false⟩, ⟨10835, 10899, 1024, 38, 9, 1, false⟩,
   ⟨10899, 10963, 1024, 38, 9, 1, false⟩, ⟨10963, 11027, 1024, 38, 8, 1, false⟩,
   ⟨11027, 11091, 1024, 38, 8, 1, false⟩, ⟨11091, 11155, 1024, 38, 8, 1, false⟩,
   ⟨11155, 11219, 1024, 38, 8, 1, false⟩, ⟨11219, 11283, 1024, 38, 8, 1, false⟩,
   ⟨11283, 11347, 1024, 37, 7, 1, false⟩, ⟨11347, 11411, 1024, 37, 7, 1, false⟩,
   ⟨11411, 11475, 1024, 37, 7, 1, false⟩, ⟨11475, 11539, 1024, 37, 7, 1, false⟩,
   ⟨11539, 11667, 1024, 37, 10, 1, false⟩, ⟨11667, 11795, 1024, 37, 9, 1, false⟩,
   ⟨11795, 11923, 1024, 37, 8, 1, false⟩, ⟨11923, 12051, 1024, 37, 8, 1, false⟩,
   ⟨12051, 12179, 1024, 37, 8, 1, false⟩, ⟨12179, 12307, 1024, 37, 8, 1, false⟩,
   ⟨12307, 12435, 1024, 36, 7, 1, false⟩, ⟨12435, 12563, 1024, 36, 7, 1, false⟩,
   ⟨12563, 12691, 1024, 36, 7, 1, false⟩, ⟨12691, 12819, 1024, 36, 7, 1, false⟩,
   ⟨12819, 12947, 1024, 36, 7, 1, false⟩, ⟨12947, 13075, 1024, 36, 7, 1, false⟩,
   ⟨13075, 13203, 1024, 36, 7, 1, false⟩, ⟨13203, 13331, 1024, 36, 7, 1, false⟩,
   ⟨13331, 13459, 1024, 35, 7, 1, false⟩, ⟨13459, 13587, 1024, 35, 7, 1, false⟩,
   ⟨13587, 13715, 1024, 35, 6, 1, false⟩, ⟨13715, 13843, 1024, 35, 6, 1, false⟩,
   ⟨13843, 13971, 1024, 35, 6, 1, false⟩, ⟨13971, 14099, 1024, 35, 6, 1, false⟩,
   ⟨14099, 14227, 1024, 35, 6, 1, false⟩, ⟨14227, 14483, 1024, 35, 9, 1, false⟩,
   ⟨14483, 14739, 1024, 34, 7, 1, false⟩, ⟨14739, 14995, 1024, 34, 7, 1, false⟩,
   ⟨14995, 15251, 1024, 34, 7, 1, false⟩, ⟨15251, 15507, 1024, 34, 6, 1, false⟩,
   ⟨15507, 15763, 1024, 33, 6, 1, false⟩, ⟨15763, 16019, 1024, 33, 6, 1, false⟩,
   ⟨16019, 16275, 1024, 33, 5, 1, false⟩, ⟨16275, 16531, 1024, 33, 5, 1, false⟩,
   ⟨16531, 16787, 1024, 32, 5, 1, false⟩, ⟨16787, 17043, 1024, 32, 5, 1, false⟩,
   ⟨17043, 17299, 1024, 32, 5, 1, false⟩, ⟨17299, 17555, 1024, 32, 5, 1, false⟩]
def pcp006_od8_s1_boxes_c1 : List OddFastBox :=
  [⟨17555, 18067, 1024, 31, 7, 1, false⟩, ⟨18067, 18579, 1024, 31, 6, 1, false⟩,
   ⟨18579, 19091, 1024, 30, 6, 1, false⟩, ⟨19091, 19603, 1024, 30, 5, 1, false⟩,
   ⟨19603, 20115, 1024, 29, 5, 1, false⟩, ⟨20115, 20627, 1024, 29, 5, 1, false⟩,
   ⟨20627, 21139, 1024, 28, 6, 0, false⟩, ⟨21139, 21651, 1024, 28, 5, 0, false⟩,
   ⟨21651, 22163, 1024, 27, 5, 0, false⟩, ⟨22163, 22675, 1024, 27, 5, 0, false⟩,
   ⟨22675, 23187, 1024, 26, 5, 0, false⟩, ⟨23187, 23699, 1024, 26, 5, 0, false⟩,
   ⟨23699, 24211, 1024, 25, 5, 0, false⟩, ⟨24211, 25235, 1024, 25, 7, 1, false⟩,
   ⟨25235, 26259, 1024, 24, 7, 0, false⟩, ⟨26259, 27283, 1024, 23, 6, 0, false⟩,
   ⟨27283, 28307, 1024, 22, 5, 0, false⟩, ⟨28307, 29331, 1024, 21, 5, 0, false⟩,
   ⟨29331, 30355, 1024, 20, 5, 0, false⟩, ⟨30355, 31379, 1024, 19, 5, 0, false⟩,
   ⟨31379, 32403, 1024, 18, 5, 0, false⟩, ⟨32403, 33427, 1024, 17, 5, 0, false⟩,
   ⟨33427, 34451, 1024, 16, 5, 0, false⟩, ⟨34451, 35475, 1024, 15, 4, 0, false⟩,
   ⟨35475, 36499, 1024, 14, 4, 0, false⟩, ⟨36499, 37523, 1024, 13, 4, 0, false⟩,
   ⟨37523, 38547, 1024, 12, 4, 0, false⟩, ⟨38547, 39571, 1024, 11, 4, 0, false⟩,
   ⟨39571, 41619, 1024, 10, 7, 0, false⟩, ⟨41619, 43667, 1024, 8, 5, 0, false⟩,
   ⟨43667, 45715, 1024, 6, 5, 0, false⟩, ⟨91430, 94867, 2048, 4, 3, 0, false⟩,
   ⟨94867, 98304, 2048, 2, 2, 0, false⟩]
def pcp006_od8_s1_boxes : List OddFastBox :=
  pcp006_od8_s1_boxes_c0 ++ pcp006_od8_s1_boxes_c1
private theorem pcp006_od8_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp006_pPos pcp006_pNeg pcp006_pPosCol pcp006_pNegCol
      1030 1034 2780 2785 2000 8 48 1 98304 2048
      17555 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp006_pPos pcp006_pNeg pcp006_pPosCol pcp006_pNegCol
      1030 1034 2780 2785 2000 8 48 1 98304 2048
      10437 1024 (pcp006_od8_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s1_59 <|
  hr
private theorem pcp006_od8_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp006_pPos pcp006_pNeg pcp006_pPosCol pcp006_pNegCol
      1030 1034 2780 2785 2000 8 48 1 98304 2048
      17555 1024 pcp006_od8_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od8_s1_92 <|
  checkOddSegFast_nil (by decide)
theorem pcp006_od8_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp006_pPos pcp006_pNeg pcp006_pPosCol pcp006_pNegCol
      1030 1034 2780 2785 2000 8 48 1 98304 2048
      10437 1024 pcp006_od8_s1_boxes = true :=
  pcp006_od8_s1_ok_s0 <|
  pcp006_od8_s1_ok_last

theorem pcp006_od8_s1 :
    OnRect 1030 1034 2780 2785 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp006_alpha 48 1 8
        10437 1024 98304 2048) :=
  pcp006_oddSeg 8 10437 1024 (by decide) 98304 2048 (by decide)
    pcp006_od8_s1_boxes rfl pcp006_od8_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
