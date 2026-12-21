/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP072Core

/-!
# Parent Odd Continuum Chunk 5 for `[517/1000,324/625]x[67/50,27/20]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp072_od5_s0_0 :
    pcp072_odBoxOk 5
      ⟨96, 97, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp072_od5_s0_1 :
    pcp072_odBoxOk 5
      ⟨97, 98, 16, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp072_od5_s0_2 :
    pcp072_odBoxOk 5
      ⟨196, 197, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp072_od5_s0_3 :
    pcp072_odBoxOk 5
      ⟨197, 198, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp072_od5_s0_4 :
    pcp072_odBoxOk 5
      ⟨198, 199, 32, 42, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp072_od5_s0_5 :
    pcp072_odBoxOk 5
      ⟨398, 399, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp072_od5_s0_6 :
    pcp072_odBoxOk 5
      ⟨798, 799, 128, 42, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp072_od5_s0_7 :
    pcp072_odBoxOk 5
      ⟨6392, 6393, 1024, 48, 14, 4, true⟩ = true := by
  decide +kernel
def pcp072_od5_s0_boxes : List OddFastBox :=
  [⟨96, 97, 16, 42, 10, 1, true⟩, ⟨97, 98, 16, 42, 12, 1, true⟩, ⟨196, 197, 32, 42, 10, 1, true⟩,
   ⟨197, 198, 32, 42, 11, 1, true⟩, ⟨198, 199, 32, 42, 13, 1, true⟩,
   ⟨398, 399, 64, 42, 13, 1, true⟩, ⟨798, 799, 128, 42, 14, 4, true⟩,
   ⟨6392, 6393, 1024, 48, 14, 4, true⟩]
theorem pcp072_od5_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp072_pPos pcp072_pNeg pcp072_pPosCol pcp072_pNegCol
      2585 2592 6700 6750 5000 5 48 1 6393 1024 96 16 pcp072_od5_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp072_od5_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od5_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od5_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od5_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od5_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od5_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od5_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od5_s0_7 <|
  checkOddSegFast_nil (by decide)

theorem pcp072_od5_s0 :
    OnRect 2585 2592 6700 6750 5000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp072_alpha 48 1 5
        96 16 6393 1024) :=
  pcp072_oddSeg 5 96 16 (by decide) 6393 1024 (by decide)
    pcp072_od5_s0_boxes rfl pcp072_od5_s0_ok

theorem pcp072_od5_s1_0 :
    pcp072_odBoxOk 5
      ⟨7817, 7819, 1024, 47, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od5_s1_1 :
    pcp072_odBoxOk 5
      ⟨7819, 7823, 1024, 47, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od5_s1_2 :
    pcp072_odBoxOk 5
      ⟨7823, 7831, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od5_s1_3 :
    pcp072_odBoxOk 5
      ⟨7831, 7847, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od5_s1_4 :
    pcp072_odBoxOk 5
      ⟨7847, 7863, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od5_s1_5 :
    pcp072_odBoxOk 5
      ⟨7863, 7895, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od5_s1_6 :
    pcp072_odBoxOk 5
      ⟨7895, 7927, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od5_s1_7 :
    pcp072_odBoxOk 5
      ⟨7927, 7959, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od5_s1_8 :
    pcp072_odBoxOk 5
      ⟨7959, 7991, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od5_s1_9 :
    pcp072_odBoxOk 5
      ⟨7991, 8023, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od5_s1_10 :
    pcp072_odBoxOk 5
      ⟨8023, 8055, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od5_s1_11 :
    pcp072_odBoxOk 5
      ⟨8055, 8087, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od5_s1_12 :
    pcp072_odBoxOk 5
      ⟨8087, 8151, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od5_s1_13 :
    pcp072_odBoxOk 5
      ⟨8151, 8215, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od5_s1_14 :
    pcp072_odBoxOk 5
      ⟨8215, 8279, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od5_s1_15 :
    pcp072_odBoxOk 5
      ⟨8279, 8343, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od5_s1_16 :
    pcp072_odBoxOk 5
      ⟨8343, 8407, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od5_s1_17 :
    pcp072_odBoxOk 5
      ⟨8407, 8471, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od5_s1_18 :
    pcp072_odBoxOk 5
      ⟨8471, 8535, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od5_s1_19 :
    pcp072_odBoxOk 5
      ⟨8535, 8599, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od5_s1_20 :
    pcp072_odBoxOk 5
      ⟨8599, 8663, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od5_s1_21 :
    pcp072_odBoxOk 5
      ⟨8663, 8727, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od5_s1_22 :
    pcp072_odBoxOk 5
      ⟨8727, 8791, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od5_s1_23 :
    pcp072_odBoxOk 5
      ⟨8791, 8855, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od5_s1_24 :
    pcp072_odBoxOk 5
      ⟨8855, 8983, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od5_s1_25 :
    pcp072_odBoxOk 5
      ⟨8983, 9111, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od5_s1_26 :
    pcp072_odBoxOk 5
      ⟨9111, 9239, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od5_s1_27 :
    pcp072_odBoxOk 5
      ⟨9239, 9367, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od5_s1_28 :
    pcp072_odBoxOk 5
      ⟨9367, 9495, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od5_s1_29 :
    pcp072_odBoxOk 5
      ⟨9495, 9623, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od5_s1_30 :
    pcp072_odBoxOk 5
      ⟨9623, 9751, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od5_s1_31 :
    pcp072_odBoxOk 5
      ⟨9751, 9879, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od5_s1_32 :
    pcp072_odBoxOk 5
      ⟨9879, 10007, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od5_s1_33 :
    pcp072_odBoxOk 5
      ⟨10007, 10135, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od5_s1_34 :
    pcp072_odBoxOk 5
      ⟨10135, 10263, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od5_s1_35 :
    pcp072_odBoxOk 5
      ⟨10263, 10391, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od5_s1_36 :
    pcp072_odBoxOk 5
      ⟨10391, 10519, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od5_s1_37 :
    pcp072_odBoxOk 5
      ⟨10519, 10647, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od5_s1_38 :
    pcp072_odBoxOk 5
      ⟨10647, 10775, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od5_s1_39 :
    pcp072_odBoxOk 5
      ⟨10775, 11031, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od5_s1_40 :
    pcp072_odBoxOk 5
      ⟨11031, 11287, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od5_s1_41 :
    pcp072_odBoxOk 5
      ⟨11287, 11543, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od5_s1_42 :
    pcp072_odBoxOk 5
      ⟨11543, 11799, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od5_s1_43 :
    pcp072_odBoxOk 5
      ⟨11799, 12055, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od5_s1_44 :
    pcp072_odBoxOk 5
      ⟨12055, 12311, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od5_s1_45 :
    pcp072_odBoxOk 5
      ⟨12311, 12567, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od5_s1_46 :
    pcp072_odBoxOk 5
      ⟨12567, 12823, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od5_s1_47 :
    pcp072_odBoxOk 5
      ⟨12823, 13079, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od5_s1_48 :
    pcp072_odBoxOk 5
      ⟨13079, 13335, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od5_s1_49 :
    pcp072_odBoxOk 5
      ⟨13335, 13591, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od5_s1_50 :
    pcp072_odBoxOk 5
      ⟨13591, 13847, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od5_s1_51 :
    pcp072_odBoxOk 5
      ⟨13847, 14103, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od5_s1_52 :
    pcp072_odBoxOk 5
      ⟨14103, 14615, 1024, 35, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od5_s1_53 :
    pcp072_odBoxOk 5
      ⟨14615, 15127, 1024, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od5_s1_54 :
    pcp072_odBoxOk 5
      ⟨15127, 15639, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od5_s1_55 :
    pcp072_odBoxOk 5
      ⟨15639, 16151, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od5_s1_56 :
    pcp072_odBoxOk 5
      ⟨16151, 16663, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od5_s1_57 :
    pcp072_odBoxOk 5
      ⟨16663, 17175, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od5_s1_58 :
    pcp072_odBoxOk 5
      ⟨17175, 17687, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od5_s1_59 :
    pcp072_odBoxOk 5
      ⟨17687, 18199, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od5_s1_60 :
    pcp072_odBoxOk 5
      ⟨18199, 18711, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od5_s1_61 :
    pcp072_odBoxOk 5
      ⟨18711, 19223, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od5_s1_62 :
    pcp072_odBoxOk 5
      ⟨19223, 20247, 1024, 30, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od5_s1_63 :
    pcp072_odBoxOk 5
      ⟨20247, 21271, 1024, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od5_s1_64 :
    pcp072_odBoxOk 5
      ⟨21271, 22295, 1024, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od5_s1_65 :
    pcp072_odBoxOk 5
      ⟨22295, 23319, 1024, 27, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp072_od5_s1_66 :
    pcp072_odBoxOk 5
      ⟨23319, 24343, 1024, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp072_od5_s1_67 :
    pcp072_odBoxOk 5
      ⟨24343, 25367, 1024, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp072_od5_s1_68 :
    pcp072_odBoxOk 5
      ⟨25367, 26391, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp072_od5_s1_69 :
    pcp072_odBoxOk 5
      ⟨26391, 27415, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp072_od5_s1_70 :
    pcp072_odBoxOk 5
      ⟨27415, 28439, 1024, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp072_od5_s1_71 :
    pcp072_odBoxOk 5
      ⟨28439, 30487, 1024, 21, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od5_s1_72 :
    pcp072_odBoxOk 5
      ⟨30487, 32535, 1024, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp072_od5_s1_73 :
    pcp072_odBoxOk 5
      ⟨32535, 34583, 1024, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp072_od5_s1_74 :
    pcp072_odBoxOk 5
      ⟨34583, 36631, 1024, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp072_od5_s1_75 :
    pcp072_odBoxOk 5
      ⟨36631, 38679, 1024, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp072_od5_s1_76 :
    pcp072_odBoxOk 5
      ⟨38679, 40727, 1024, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp072_od5_s1_77 :
    pcp072_odBoxOk 5
      ⟨40727, 42775, 1024, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp072_od5_s1_78 :
    pcp072_odBoxOk 5
      ⟨42775, 44823, 1024, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp072_od5_s1_79 :
    pcp072_odBoxOk 5
      ⟨44823, 46871, 1024, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp072_od5_s1_80 :
    pcp072_odBoxOk 5
      ⟨46871, 49152, 1024, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp072_od5_s1_boxes_c0 : List OddFastBox :=
  [⟨7817, 7819, 1024, 47, 13, 1, false⟩, ⟨7819, 7823, 1024, 47, 13, 1, false⟩,
   ⟨7823, 7831, 1024, 41, 12, 1, false⟩, ⟨7831, 7847, 1024, 41, 12, 1, false⟩,
   ⟨7847, 7863, 1024, 41, 12, 1, false⟩, ⟨7863, 7895, 1024, 41, 13, 1, false⟩,
   ⟨7895, 7927, 1024, 41, 11, 1, false⟩, ⟨7927, 7959, 1024, 41, 11, 1, false⟩,
   ⟨7959, 7991, 1024, 41, 10, 1, false⟩, ⟨7991, 8023, 1024, 41, 10, 1, false⟩,
   ⟨8023, 8055, 1024, 41, 10, 1, false⟩, ⟨8055, 8087, 1024, 41, 10, 1, false⟩,
   ⟨8087, 8151, 1024, 41, 11, 1, false⟩, ⟨8151, 8215, 1024, 41, 10, 1, false⟩,
   ⟨8215, 8279, 1024, 40, 10, 1, false⟩, ⟨8279, 8343, 1024, 40, 9, 1, false⟩,
   ⟨8343, 8407, 1024, 40, 9, 1, false⟩, ⟨8407, 8471, 1024, 40, 9, 1, false⟩,
   ⟨8471, 8535, 1024, 40, 8, 1, false⟩, ⟨8535, 8599, 1024, 40, 8, 1, false⟩,
   ⟨8599, 8663, 1024, 40, 8, 1, false⟩, ⟨8663, 8727, 1024, 40, 8, 1, false⟩,
   ⟨8727, 8791, 1024, 40, 8, 1, false⟩, ⟨8791, 8855, 1024, 40, 8, 1, false⟩,
   ⟨8855, 8983, 1024, 40, 10, 1, false⟩, ⟨8983, 9111, 1024, 40, 9, 1, false⟩,
   ⟨9111, 9239, 1024, 40, 8, 1, false⟩, ⟨9239, 9367, 1024, 39, 8, 1, false⟩,
   ⟨9367, 9495, 1024, 39, 8, 1, false⟩, ⟨9495, 9623, 1024, 39, 8, 1, false⟩,
   ⟨9623, 9751, 1024, 39, 8, 1, false⟩, ⟨9751, 9879, 1024, 39, 7, 1, false⟩,
   ⟨9879, 10007, 1024, 39, 7, 1, false⟩, ⟨10007, 10135, 1024, 39, 7, 1, false⟩,
   ⟨10135, 10263, 1024, 39, 7, 1, false⟩, ⟨10263, 10391, 1024, 38, 7, 1, false⟩,
   ⟨10391, 10519, 1024, 38, 7, 1, false⟩, ⟨10519, 10647, 1024, 38, 6, 1, false⟩,
   ⟨10647, 10775, 1024, 38, 6, 1, false⟩, ⟨10775, 11031, 1024, 38, 9, 1, false⟩,
   ⟨11031, 11287, 1024, 38, 8, 1, false⟩, ⟨11287, 11543, 1024, 37, 7, 1, false⟩,
   ⟨11543, 11799, 1024, 37, 7, 1, false⟩, ⟨11799, 12055, 1024, 37, 7, 1, false⟩,
   ⟨12055, 12311, 1024, 37, 6, 1, false⟩, ⟨12311, 12567, 1024, 36, 6, 1, false⟩,
   ⟨12567, 12823, 1024, 36, 6, 1, false⟩, ⟨12823, 13079, 1024, 36, 6, 1, false⟩,
   ⟨13079, 13335, 1024, 36, 6, 1, false⟩, ⟨13335, 13591, 1024, 35, 6, 1, false⟩,
   ⟨13591, 13847, 1024, 35, 6, 1, false⟩, ⟨13847, 14103, 1024, 35, 5, 1, false⟩,
   ⟨14103, 14615, 1024, 35, 8, 1, false⟩, ⟨14615, 15127, 1024, 34, 7, 1, false⟩,
   ⟨15127, 15639, 1024, 34, 6, 1, false⟩, ⟨15639, 16151, 1024, 33, 6, 1, false⟩,
   ⟨16151, 16663, 1024, 33, 6, 1, false⟩, ⟨16663, 17175, 1024, 32, 5, 1, false⟩,
   ⟨17175, 17687, 1024, 32, 5, 1, false⟩, ⟨17687, 18199, 1024, 31, 5, 1, false⟩]
def pcp072_od5_s1_boxes_c1 : List OddFastBox :=
  [⟨18199, 18711, 1024, 31, 5, 1, false⟩, ⟨18711, 19223, 1024, 30, 5, 1, false⟩,
   ⟨19223, 20247, 1024, 30, 7, 1, false⟩, ⟨20247, 21271, 1024, 29, 6, 1, false⟩,
   ⟨21271, 22295, 1024, 28, 6, 1, false⟩, ⟨22295, 23319, 1024, 27, 6, 0, false⟩,
   ⟨23319, 24343, 1024, 26, 6, 0, false⟩, ⟨24343, 25367, 1024, 25, 5, 0, false⟩,
   ⟨25367, 26391, 1024, 24, 5, 0, false⟩, ⟨26391, 27415, 1024, 23, 5, 0, false⟩,
   ⟨27415, 28439, 1024, 22, 4, 0, false⟩, ⟨28439, 30487, 1024, 21, 7, 1, false⟩,
   ⟨30487, 32535, 1024, 19, 6, 0, false⟩, ⟨32535, 34583, 1024, 17, 6, 0, false⟩,
   ⟨34583, 36631, 1024, 15, 5, 0, false⟩, ⟨36631, 38679, 1024, 13, 5, 0, false⟩,
   ⟨38679, 40727, 1024, 11, 5, 0, false⟩, ⟨40727, 42775, 1024, 9, 4, 0, false⟩,
   ⟨42775, 44823, 1024, 7, 4, 0, false⟩, ⟨44823, 46871, 1024, 5, 4, 0, false⟩,
   ⟨46871, 49152, 1024, 3, 3, 0, false⟩]
def pcp072_od5_s1_boxes : List OddFastBox :=
  pcp072_od5_s1_boxes_c0 ++ pcp072_od5_s1_boxes_c1
private theorem pcp072_od5_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp072_pPos pcp072_pNeg pcp072_pPosCol pcp072_pNegCol
      2585 2592 6700 6750 5000 5 48 1 49152 1024
      18199 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp072_pPos pcp072_pNeg pcp072_pPosCol pcp072_pNegCol
      2585 2592 6700 6750 5000 5 48 1 49152 1024
      7817 1024 (pcp072_od5_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp072_od5_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od5_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od5_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od5_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od5_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od5_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od5_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od5_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od5_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od5_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od5_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od5_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od5_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od5_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od5_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od5_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od5_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od5_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od5_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od5_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od5_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od5_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od5_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od5_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od5_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od5_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od5_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od5_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od5_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od5_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od5_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od5_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od5_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od5_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od5_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od5_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od5_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od5_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od5_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od5_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od5_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od5_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od5_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od5_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od5_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od5_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od5_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od5_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od5_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od5_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od5_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od5_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od5_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od5_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od5_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od5_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od5_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od5_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od5_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od5_s1_59 <|
  hr
private theorem pcp072_od5_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp072_pPos pcp072_pNeg pcp072_pPosCol pcp072_pNegCol
      2585 2592 6700 6750 5000 5 48 1 49152 1024
      18199 1024 pcp072_od5_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp072_od5_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od5_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od5_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od5_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od5_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od5_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od5_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od5_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od5_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od5_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od5_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od5_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od5_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od5_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od5_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od5_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od5_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od5_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od5_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od5_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od5_s1_80 <|
  checkOddSegFast_nil (by decide)
theorem pcp072_od5_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp072_pPos pcp072_pNeg pcp072_pPosCol pcp072_pNegCol
      2585 2592 6700 6750 5000 5 48 1 49152 1024
      7817 1024 pcp072_od5_s1_boxes = true :=
  pcp072_od5_s1_ok_s0 <|
  pcp072_od5_s1_ok_last

theorem pcp072_od5_s1 :
    OnRect 2585 2592 6700 6750 5000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp072_alpha 48 1 5
        7817 1024 49152 1024) :=
  pcp072_oddSeg 5 7817 1024 (by decide) 49152 1024 (by decide)
    pcp072_od5_s1_boxes rfl pcp072_od5_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
