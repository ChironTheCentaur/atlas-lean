/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP043Core

/-!
# Parent Odd Continuum Chunk 5 for `[103/200,517/1000]x[13/10,131/100]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp043_od5_s0_0 :
    pcp043_odBoxOk 5
      ⟨96, 97, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp043_od5_s0_1 :
    pcp043_odBoxOk 5
      ⟨97, 98, 16, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp043_od5_s0_2 :
    pcp043_odBoxOk 5
      ⟨196, 197, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp043_od5_s0_3 :
    pcp043_odBoxOk 5
      ⟨197, 198, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp043_od5_s0_4 :
    pcp043_odBoxOk 5
      ⟨198, 199, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp043_od5_s0_5 :
    pcp043_odBoxOk 5
      ⟨398, 399, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp043_od5_s0_6 :
    pcp043_odBoxOk 5
      ⟨399, 400, 64, 42, 15, 1, true⟩ = true := by
  decide +kernel
theorem pcp043_od5_s0_7 :
    pcp043_odBoxOk 5
      ⟨1600, 1601, 256, 48, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp043_od5_s0_8 :
    pcp043_odBoxOk 5
      ⟨6404, 6405, 1024, 48, 16, 4, true⟩ = true := by
  decide +kernel
def pcp043_od5_s0_boxes : List OddFastBox :=
  [⟨96, 97, 16, 42, 10, 1, true⟩, ⟨97, 98, 16, 42, 12, 1, true⟩, ⟨196, 197, 32, 42, 10, 1, true⟩,
   ⟨197, 198, 32, 42, 11, 1, true⟩, ⟨198, 199, 32, 42, 12, 1, true⟩,
   ⟨398, 399, 64, 42, 12, 1, true⟩, ⟨399, 400, 64, 42, 15, 1, true⟩,
   ⟨1600, 1601, 256, 48, 14, 4, true⟩, ⟨6404, 6405, 1024, 48, 16, 4, true⟩]
theorem pcp043_od5_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp043_pPos pcp043_pNeg pcp043_pPosCol pcp043_pNegCol
      515 517 1300 1310 1000 5 48 1 6405 1024 96 16 pcp043_od5_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp043_od5_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od5_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od5_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od5_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od5_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od5_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od5_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od5_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od5_s0_8 <|
  checkOddSegFast_nil (by decide)

theorem pcp043_od5_s0 :
    OnRect 515 517 1300 1310 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp043_alpha 48 1 5
        96 16 6405 1024) :=
  pcp043_oddSeg 5 96 16 (by decide) 6405 1024 (by decide)
    pcp043_od5_s0_boxes rfl pcp043_od5_s0_ok

theorem pcp043_od5_s1_0 :
    pcp043_odBoxOk 5
      ⟨7605, 7607, 1024, 47, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od5_s1_1 :
    pcp043_odBoxOk 5
      ⟨7607, 7611, 1024, 47, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od5_s1_2 :
    pcp043_odBoxOk 5
      ⟨7611, 7619, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od5_s1_3 :
    pcp043_odBoxOk 5
      ⟨7619, 7635, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od5_s1_4 :
    pcp043_odBoxOk 5
      ⟨7635, 7651, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od5_s1_5 :
    pcp043_odBoxOk 5
      ⟨7651, 7667, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od5_s1_6 :
    pcp043_odBoxOk 5
      ⟨7667, 7699, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od5_s1_7 :
    pcp043_odBoxOk 5
      ⟨7699, 7731, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od5_s1_8 :
    pcp043_odBoxOk 5
      ⟨7731, 7763, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od5_s1_9 :
    pcp043_odBoxOk 5
      ⟨7763, 7795, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od5_s1_10 :
    pcp043_odBoxOk 5
      ⟨7795, 7827, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od5_s1_11 :
    pcp043_odBoxOk 5
      ⟨7827, 7859, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od5_s1_12 :
    pcp043_odBoxOk 5
      ⟨7859, 7891, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od5_s1_13 :
    pcp043_odBoxOk 5
      ⟨7891, 7923, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od5_s1_14 :
    pcp043_odBoxOk 5
      ⟨7923, 7987, 1024, 41, 13, 2, false⟩ = true := by
  decide +kernel
theorem pcp043_od5_s1_15 :
    pcp043_odBoxOk 5
      ⟨7987, 8051, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od5_s1_16 :
    pcp043_odBoxOk 5
      ⟨8051, 8115, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od5_s1_17 :
    pcp043_odBoxOk 5
      ⟨8115, 8179, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od5_s1_18 :
    pcp043_odBoxOk 5
      ⟨8179, 8243, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od5_s1_19 :
    pcp043_odBoxOk 5
      ⟨8243, 8307, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od5_s1_20 :
    pcp043_odBoxOk 5
      ⟨8307, 8371, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od5_s1_21 :
    pcp043_odBoxOk 5
      ⟨8371, 8435, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od5_s1_22 :
    pcp043_odBoxOk 5
      ⟨8435, 8499, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od5_s1_23 :
    pcp043_odBoxOk 5
      ⟨8499, 8563, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od5_s1_24 :
    pcp043_odBoxOk 5
      ⟨8563, 8627, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od5_s1_25 :
    pcp043_odBoxOk 5
      ⟨8627, 8691, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od5_s1_26 :
    pcp043_odBoxOk 5
      ⟨8691, 8755, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od5_s1_27 :
    pcp043_odBoxOk 5
      ⟨8755, 8819, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od5_s1_28 :
    pcp043_odBoxOk 5
      ⟨8819, 8883, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od5_s1_29 :
    pcp043_odBoxOk 5
      ⟨8883, 9011, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od5_s1_30 :
    pcp043_odBoxOk 5
      ⟨9011, 9139, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od5_s1_31 :
    pcp043_odBoxOk 5
      ⟨9139, 9267, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od5_s1_32 :
    pcp043_odBoxOk 5
      ⟨9267, 9395, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od5_s1_33 :
    pcp043_odBoxOk 5
      ⟨9395, 9523, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od5_s1_34 :
    pcp043_odBoxOk 5
      ⟨9523, 9651, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od5_s1_35 :
    pcp043_odBoxOk 5
      ⟨9651, 9779, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od5_s1_36 :
    pcp043_odBoxOk 5
      ⟨9779, 9907, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od5_s1_37 :
    pcp043_odBoxOk 5
      ⟨9907, 10035, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od5_s1_38 :
    pcp043_odBoxOk 5
      ⟨10035, 10163, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od5_s1_39 :
    pcp043_odBoxOk 5
      ⟨10163, 10291, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od5_s1_40 :
    pcp043_odBoxOk 5
      ⟨10291, 10419, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od5_s1_41 :
    pcp043_odBoxOk 5
      ⟨10419, 10547, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od5_s1_42 :
    pcp043_odBoxOk 5
      ⟨10547, 10675, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od5_s1_43 :
    pcp043_odBoxOk 5
      ⟨10675, 10803, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od5_s1_44 :
    pcp043_odBoxOk 5
      ⟨10803, 10931, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od5_s1_45 :
    pcp043_odBoxOk 5
      ⟨10931, 11187, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od5_s1_46 :
    pcp043_odBoxOk 5
      ⟨11187, 11443, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od5_s1_47 :
    pcp043_odBoxOk 5
      ⟨11443, 11699, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od5_s1_48 :
    pcp043_odBoxOk 5
      ⟨11699, 11955, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od5_s1_49 :
    pcp043_odBoxOk 5
      ⟨11955, 12211, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od5_s1_50 :
    pcp043_odBoxOk 5
      ⟨12211, 12467, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od5_s1_51 :
    pcp043_odBoxOk 5
      ⟨12467, 12723, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od5_s1_52 :
    pcp043_odBoxOk 5
      ⟨12723, 12979, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od5_s1_53 :
    pcp043_odBoxOk 5
      ⟨12979, 13235, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od5_s1_54 :
    pcp043_odBoxOk 5
      ⟨13235, 13491, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od5_s1_55 :
    pcp043_odBoxOk 5
      ⟨13491, 13747, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od5_s1_56 :
    pcp043_odBoxOk 5
      ⟨13747, 14003, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od5_s1_57 :
    pcp043_odBoxOk 5
      ⟨14003, 14259, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od5_s1_58 :
    pcp043_odBoxOk 5
      ⟨14259, 14771, 1024, 35, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od5_s1_59 :
    pcp043_odBoxOk 5
      ⟨14771, 15283, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od5_s1_60 :
    pcp043_odBoxOk 5
      ⟨15283, 15795, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od5_s1_61 :
    pcp043_odBoxOk 5
      ⟨15795, 16307, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od5_s1_62 :
    pcp043_odBoxOk 5
      ⟨16307, 16819, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od5_s1_63 :
    pcp043_odBoxOk 5
      ⟨16819, 17331, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od5_s1_64 :
    pcp043_odBoxOk 5
      ⟨17331, 17843, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od5_s1_65 :
    pcp043_odBoxOk 5
      ⟨17843, 18355, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od5_s1_66 :
    pcp043_odBoxOk 5
      ⟨18355, 18867, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od5_s1_67 :
    pcp043_odBoxOk 5
      ⟨18867, 19379, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od5_s1_68 :
    pcp043_odBoxOk 5
      ⟨19379, 20403, 1024, 30, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od5_s1_69 :
    pcp043_odBoxOk 5
      ⟨20403, 21427, 1024, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od5_s1_70 :
    pcp043_odBoxOk 5
      ⟨21427, 22451, 1024, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od5_s1_71 :
    pcp043_odBoxOk 5
      ⟨22451, 23475, 1024, 27, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp043_od5_s1_72 :
    pcp043_odBoxOk 5
      ⟨23475, 24499, 1024, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp043_od5_s1_73 :
    pcp043_odBoxOk 5
      ⟨24499, 25523, 1024, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp043_od5_s1_74 :
    pcp043_odBoxOk 5
      ⟨25523, 26547, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp043_od5_s1_75 :
    pcp043_odBoxOk 5
      ⟨26547, 27571, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp043_od5_s1_76 :
    pcp043_odBoxOk 5
      ⟨27571, 28595, 1024, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp043_od5_s1_77 :
    pcp043_odBoxOk 5
      ⟨28595, 29619, 1024, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp043_od5_s1_78 :
    pcp043_odBoxOk 5
      ⟨29619, 31667, 1024, 20, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp043_od5_s1_79 :
    pcp043_odBoxOk 5
      ⟨31667, 33715, 1024, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp043_od5_s1_80 :
    pcp043_odBoxOk 5
      ⟨33715, 35763, 1024, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp043_od5_s1_81 :
    pcp043_odBoxOk 5
      ⟨35763, 37811, 1024, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp043_od5_s1_82 :
    pcp043_odBoxOk 5
      ⟨37811, 39859, 1024, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp043_od5_s1_83 :
    pcp043_odBoxOk 5
      ⟨39859, 41907, 1024, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp043_od5_s1_84 :
    pcp043_odBoxOk 5
      ⟨41907, 43955, 1024, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp043_od5_s1_85 :
    pcp043_odBoxOk 5
      ⟨43955, 46003, 1024, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp043_od5_s1_86 :
    pcp043_odBoxOk 5
      ⟨46003, 49152, 1024, 4, 4, 0, false⟩ = true := by
  decide +kernel
def pcp043_od5_s1_boxes_c0 : List OddFastBox :=
  [⟨7605, 7607, 1024, 47, 13, 1, false⟩, ⟨7607, 7611, 1024, 47, 13, 1, false⟩,
   ⟨7611, 7619, 1024, 41, 13, 1, false⟩, ⟨7619, 7635, 1024, 41, 13, 1, false⟩,
   ⟨7635, 7651, 1024, 41, 12, 1, false⟩, ⟨7651, 7667, 1024, 41, 11, 1, false⟩,
   ⟨7667, 7699, 1024, 41, 13, 1, false⟩, ⟨7699, 7731, 1024, 41, 11, 1, false⟩,
   ⟨7731, 7763, 1024, 41, 11, 1, false⟩, ⟨7763, 7795, 1024, 41, 10, 1, false⟩,
   ⟨7795, 7827, 1024, 41, 10, 1, false⟩, ⟨7827, 7859, 1024, 41, 10, 1, false⟩,
   ⟨7859, 7891, 1024, 41, 10, 1, false⟩, ⟨7891, 7923, 1024, 41, 10, 1, false⟩,
   ⟨7923, 7987, 1024, 41, 13, 2, false⟩, ⟨7987, 8051, 1024, 41, 11, 1, false⟩,
   ⟨8051, 8115, 1024, 41, 10, 1, false⟩, ⟨8115, 8179, 1024, 41, 10, 1, false⟩,
   ⟨8179, 8243, 1024, 41, 9, 1, false⟩, ⟨8243, 8307, 1024, 40, 9, 1, false⟩,
   ⟨8307, 8371, 1024, 40, 9, 1, false⟩, ⟨8371, 8435, 1024, 40, 9, 1, false⟩,
   ⟨8435, 8499, 1024, 40, 8, 1, false⟩, ⟨8499, 8563, 1024, 40, 8, 1, false⟩,
   ⟨8563, 8627, 1024, 40, 8, 1, false⟩, ⟨8627, 8691, 1024, 40, 8, 1, false⟩,
   ⟨8691, 8755, 1024, 40, 8, 1, false⟩, ⟨8755, 8819, 1024, 40, 8, 1, false⟩,
   ⟨8819, 8883, 1024, 40, 8, 1, false⟩, ⟨8883, 9011, 1024, 40, 10, 1, false⟩,
   ⟨9011, 9139, 1024, 40, 9, 1, false⟩, ⟨9139, 9267, 1024, 40, 9, 1, false⟩,
   ⟨9267, 9395, 1024, 39, 8, 1, false⟩, ⟨9395, 9523, 1024, 39, 8, 1, false⟩,
   ⟨9523, 9651, 1024, 39, 8, 1, false⟩, ⟨9651, 9779, 1024, 39, 8, 1, false⟩,
   ⟨9779, 9907, 1024, 39, 7, 1, false⟩, ⟨9907, 10035, 1024, 39, 7, 1, false⟩,
   ⟨10035, 10163, 1024, 39, 7, 1, false⟩, ⟨10163, 10291, 1024, 39, 7, 1, false⟩,
   ⟨10291, 10419, 1024, 38, 7, 1, false⟩, ⟨10419, 10547, 1024, 38, 7, 1, false⟩,
   ⟨10547, 10675, 1024, 38, 6, 1, false⟩, ⟨10675, 10803, 1024, 38, 6, 1, false⟩,
   ⟨10803, 10931, 1024, 38, 6, 1, false⟩, ⟨10931, 11187, 1024, 38, 9, 1, false⟩,
   ⟨11187, 11443, 1024, 38, 8, 1, false⟩, ⟨11443, 11699, 1024, 37, 7, 1, false⟩,
   ⟨11699, 11955, 1024, 37, 7, 1, false⟩, ⟨11955, 12211, 1024, 37, 6, 1, false⟩,
   ⟨12211, 12467, 1024, 37, 6, 1, false⟩, ⟨12467, 12723, 1024, 36, 6, 1, false⟩,
   ⟨12723, 12979, 1024, 36, 6, 1, false⟩, ⟨12979, 13235, 1024, 36, 6, 1, false⟩,
   ⟨13235, 13491, 1024, 36, 6, 1, false⟩, ⟨13491, 13747, 1024, 35, 6, 1, false⟩,
   ⟨13747, 14003, 1024, 35, 5, 1, false⟩, ⟨14003, 14259, 1024, 35, 5, 1, false⟩,
   ⟨14259, 14771, 1024, 35, 8, 1, false⟩, ⟨14771, 15283, 1024, 34, 6, 1, false⟩]
def pcp043_od5_s1_boxes_c1 : List OddFastBox :=
  [⟨15283, 15795, 1024, 34, 6, 1, false⟩, ⟨15795, 16307, 1024, 33, 6, 1, false⟩,
   ⟨16307, 16819, 1024, 33, 6, 1, false⟩, ⟨16819, 17331, 1024, 32, 5, 1, false⟩,
   ⟨17331, 17843, 1024, 32, 5, 1, false⟩, ⟨17843, 18355, 1024, 31, 5, 1, false⟩,
   ⟨18355, 18867, 1024, 31, 5, 1, false⟩, ⟨18867, 19379, 1024, 30, 5, 1, false⟩,
   ⟨19379, 20403, 1024, 30, 8, 1, false⟩, ⟨20403, 21427, 1024, 29, 6, 1, false⟩,
   ⟨21427, 22451, 1024, 28, 6, 1, false⟩, ⟨22451, 23475, 1024, 27, 6, 0, false⟩,
   ⟨23475, 24499, 1024, 26, 6, 0, false⟩, ⟨24499, 25523, 1024, 25, 5, 0, false⟩,
   ⟨25523, 26547, 1024, 24, 5, 0, false⟩, ⟨26547, 27571, 1024, 23, 5, 0, false⟩,
   ⟨27571, 28595, 1024, 22, 4, 0, false⟩, ⟨28595, 29619, 1024, 21, 4, 0, false⟩,
   ⟨29619, 31667, 1024, 20, 7, 1, false⟩, ⟨31667, 33715, 1024, 18, 6, 0, false⟩,
   ⟨33715, 35763, 1024, 16, 6, 0, false⟩, ⟨35763, 37811, 1024, 14, 5, 0, false⟩,
   ⟨37811, 39859, 1024, 12, 5, 0, false⟩, ⟨39859, 41907, 1024, 10, 5, 0, false⟩,
   ⟨41907, 43955, 1024, 8, 4, 0, false⟩, ⟨43955, 46003, 1024, 6, 4, 0, false⟩,
   ⟨46003, 49152, 1024, 4, 4, 0, false⟩]
def pcp043_od5_s1_boxes : List OddFastBox :=
  pcp043_od5_s1_boxes_c0 ++ pcp043_od5_s1_boxes_c1
private theorem pcp043_od5_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp043_pPos pcp043_pNeg pcp043_pPosCol pcp043_pNegCol
      515 517 1300 1310 1000 5 48 1 49152 1024
      15283 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp043_pPos pcp043_pNeg pcp043_pPosCol pcp043_pNegCol
      515 517 1300 1310 1000 5 48 1 49152 1024
      7605 1024 (pcp043_od5_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp043_od5_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od5_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od5_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od5_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od5_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od5_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od5_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od5_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od5_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od5_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od5_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od5_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od5_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od5_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od5_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od5_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od5_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od5_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od5_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od5_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od5_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od5_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od5_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od5_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od5_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od5_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od5_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od5_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od5_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od5_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od5_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od5_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od5_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od5_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od5_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od5_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od5_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od5_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od5_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od5_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od5_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od5_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od5_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od5_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od5_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od5_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od5_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od5_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od5_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od5_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od5_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od5_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od5_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od5_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od5_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od5_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od5_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od5_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od5_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od5_s1_59 <|
  hr
private theorem pcp043_od5_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp043_pPos pcp043_pNeg pcp043_pPosCol pcp043_pNegCol
      515 517 1300 1310 1000 5 48 1 49152 1024
      15283 1024 pcp043_od5_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp043_od5_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od5_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od5_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od5_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od5_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od5_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od5_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od5_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od5_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od5_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od5_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od5_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od5_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od5_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od5_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od5_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od5_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od5_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od5_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od5_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od5_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od5_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od5_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od5_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od5_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od5_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp043_od5_s1_86 <|
  checkOddSegFast_nil (by decide)
theorem pcp043_od5_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp043_pPos pcp043_pNeg pcp043_pPosCol pcp043_pNegCol
      515 517 1300 1310 1000 5 48 1 49152 1024
      7605 1024 pcp043_od5_s1_boxes = true :=
  pcp043_od5_s1_ok_s0 <|
  pcp043_od5_s1_ok_last

theorem pcp043_od5_s1 :
    OnRect 515 517 1300 1310 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp043_alpha 48 1 5
        7605 1024 49152 1024) :=
  pcp043_oddSeg 5 7605 1024 (by decide) 49152 1024 (by decide)
    pcp043_od5_s1_boxes rfl pcp043_od5_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
