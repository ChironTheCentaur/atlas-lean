/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP013Core

/-!
# Parent Odd Continuum Chunk 6 for `[103/200,517/1000]x[34/25,1093/800]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp013_od6_s0_0 :
    pcp013_odBoxOk 6
      ⟨112, 113, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp013_od6_s0_1 :
    pcp013_odBoxOk 6
      ⟨113, 114, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp013_od6_s0_2 :
    pcp013_odBoxOk 6
      ⟨114, 115, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp013_od6_s0_3 :
    pcp013_odBoxOk 6
      ⟨115, 116, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp013_od6_s0_4 :
    pcp013_odBoxOk 6
      ⟨116, 117, 16, 41, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp013_od6_s0_5 :
    pcp013_odBoxOk 6
      ⟨234, 235, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp013_od6_s0_6 :
    pcp013_odBoxOk 6
      ⟨235, 236, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp013_od6_s0_7 :
    pcp013_odBoxOk 6
      ⟨236, 237, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp013_od6_s0_8 :
    pcp013_odBoxOk 6
      ⟨237, 238, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp013_od6_s0_9 :
    pcp013_odBoxOk 6
      ⟨238, 239, 32, 41, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp013_od6_s0_10 :
    pcp013_odBoxOk 6
      ⟨478, 479, 64, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp013_od6_s0_11 :
    pcp013_odBoxOk 6
      ⟨479, 480, 64, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp013_od6_s0_12 :
    pcp013_odBoxOk 6
      ⟨480, 481, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s0_13 :
    pcp013_odBoxOk 6
      ⟨962, 963, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s0_14 :
    pcp013_odBoxOk 6
      ⟨1926, 1927, 256, 47, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s0_15 :
    pcp013_odBoxOk 6
      ⟨1927, 1928, 256, 47, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s0_16 :
    pcp013_odBoxOk 6
      ⟨7712, 7713, 1024, 47, 15, 1, false⟩ = true := by
  decide +kernel
def pcp013_od6_s0_boxes : List OddFastBox :=
  [⟨112, 113, 16, 41, 9, 1, true⟩, ⟨113, 114, 16, 41, 9, 1, true⟩,
   ⟨114, 115, 16, 41, 10, 1, true⟩, ⟨115, 116, 16, 41, 11, 1, true⟩,
   ⟨116, 117, 16, 41, 13, 1, true⟩, ⟨234, 235, 32, 41, 10, 1, true⟩,
   ⟨235, 236, 32, 41, 10, 1, true⟩, ⟨236, 237, 32, 41, 11, 1, true⟩,
   ⟨237, 238, 32, 41, 11, 1, true⟩, ⟨238, 239, 32, 41, 13, 1, true⟩,
   ⟨478, 479, 64, 41, 11, 1, true⟩, ⟨479, 480, 64, 41, 11, 1, true⟩,
   ⟨480, 481, 64, 41, 13, 1, false⟩, ⟨962, 963, 128, 41, 13, 1, false⟩,
   ⟨1926, 1927, 256, 47, 13, 1, false⟩, ⟨1927, 1928, 256, 47, 15, 1, false⟩,
   ⟨7712, 7713, 1024, 47, 15, 1, false⟩]
theorem pcp013_od6_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp013_pPos pcp013_pNeg pcp013_pPosCol pcp013_pNegCol
      2060 2068 5440 5465 4000 6 48 1 7713 1024 112 16 pcp013_od6_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s0_16 <|
  checkOddSegFast_nil (by decide)

theorem pcp013_od6_s0 :
    OnRect 2060 2068 5440 5465 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp013_alpha 48 1 6
        112 16 7713 1024) :=
  pcp013_oddSeg 6 112 16 (by decide) 7713 1024 (by decide)
    pcp013_od6_s0_boxes rfl pcp013_od6_s0_ok

theorem pcp013_od6_s1_0 :
    pcp013_odBoxOk 6
      ⟨7921, 7923, 1024, 47, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_1 :
    pcp013_odBoxOk 6
      ⟨7923, 7927, 1024, 47, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_2 :
    pcp013_odBoxOk 6
      ⟨7927, 7935, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_3 :
    pcp013_odBoxOk 6
      ⟨7935, 7951, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_4 :
    pcp013_odBoxOk 6
      ⟨7951, 7967, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_5 :
    pcp013_odBoxOk 6
      ⟨7967, 7983, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_6 :
    pcp013_odBoxOk 6
      ⟨7983, 7999, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_7 :
    pcp013_odBoxOk 6
      ⟨7999, 8031, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_8 :
    pcp013_odBoxOk 6
      ⟨8031, 8063, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_9 :
    pcp013_odBoxOk 6
      ⟨8063, 8095, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_10 :
    pcp013_odBoxOk 6
      ⟨8095, 8127, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_11 :
    pcp013_odBoxOk 6
      ⟨8127, 8159, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_12 :
    pcp013_odBoxOk 6
      ⟨8159, 8191, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_13 :
    pcp013_odBoxOk 6
      ⟨8191, 8223, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_14 :
    pcp013_odBoxOk 6
      ⟨8223, 8255, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_15 :
    pcp013_odBoxOk 6
      ⟨8255, 8319, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_16 :
    pcp013_odBoxOk 6
      ⟨8319, 8383, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_17 :
    pcp013_odBoxOk 6
      ⟨8383, 8447, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_18 :
    pcp013_odBoxOk 6
      ⟨8447, 8511, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_19 :
    pcp013_odBoxOk 6
      ⟨8511, 8575, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_20 :
    pcp013_odBoxOk 6
      ⟨8575, 8639, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_21 :
    pcp013_odBoxOk 6
      ⟨8639, 8703, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_22 :
    pcp013_odBoxOk 6
      ⟨8703, 8767, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_23 :
    pcp013_odBoxOk 6
      ⟨8767, 8831, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_24 :
    pcp013_odBoxOk 6
      ⟨8831, 8895, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_25 :
    pcp013_odBoxOk 6
      ⟨8895, 8959, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_26 :
    pcp013_odBoxOk 6
      ⟨8959, 9023, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_27 :
    pcp013_odBoxOk 6
      ⟨9023, 9087, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_28 :
    pcp013_odBoxOk 6
      ⟨9087, 9151, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_29 :
    pcp013_odBoxOk 6
      ⟨9151, 9215, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_30 :
    pcp013_odBoxOk 6
      ⟨9215, 9279, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_31 :
    pcp013_odBoxOk 6
      ⟨9279, 9343, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_32 :
    pcp013_odBoxOk 6
      ⟨9343, 9407, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_33 :
    pcp013_odBoxOk 6
      ⟨9407, 9471, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_34 :
    pcp013_odBoxOk 6
      ⟨9471, 9535, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_35 :
    pcp013_odBoxOk 6
      ⟨9535, 9599, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_36 :
    pcp013_odBoxOk 6
      ⟨9599, 9663, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_37 :
    pcp013_odBoxOk 6
      ⟨9663, 9727, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_38 :
    pcp013_odBoxOk 6
      ⟨9727, 9791, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_39 :
    pcp013_odBoxOk 6
      ⟨9791, 9855, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_40 :
    pcp013_odBoxOk 6
      ⟨9855, 9919, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_41 :
    pcp013_odBoxOk 6
      ⟨9919, 9983, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_42 :
    pcp013_odBoxOk 6
      ⟨9983, 10047, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_43 :
    pcp013_odBoxOk 6
      ⟨10047, 10111, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_44 :
    pcp013_odBoxOk 6
      ⟨10111, 10175, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_45 :
    pcp013_odBoxOk 6
      ⟨10175, 10239, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_46 :
    pcp013_odBoxOk 6
      ⟨10239, 10303, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_47 :
    pcp013_odBoxOk 6
      ⟨10303, 10367, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_48 :
    pcp013_odBoxOk 6
      ⟨10367, 10431, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_49 :
    pcp013_odBoxOk 6
      ⟨10431, 10495, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_50 :
    pcp013_odBoxOk 6
      ⟨10495, 10559, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_51 :
    pcp013_odBoxOk 6
      ⟨10559, 10623, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_52 :
    pcp013_odBoxOk 6
      ⟨10623, 10687, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_53 :
    pcp013_odBoxOk 6
      ⟨10687, 10751, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_54 :
    pcp013_odBoxOk 6
      ⟨10751, 10815, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_55 :
    pcp013_odBoxOk 6
      ⟨10815, 10879, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_56 :
    pcp013_odBoxOk 6
      ⟨10879, 10943, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_57 :
    pcp013_odBoxOk 6
      ⟨10943, 11007, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_58 :
    pcp013_odBoxOk 6
      ⟨11007, 11071, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_59 :
    pcp013_odBoxOk 6
      ⟨11071, 11135, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_60 :
    pcp013_odBoxOk 6
      ⟨11135, 11199, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_61 :
    pcp013_odBoxOk 6
      ⟨11199, 11263, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_62 :
    pcp013_odBoxOk 6
      ⟨11263, 11327, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_63 :
    pcp013_odBoxOk 6
      ⟨11327, 11391, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_64 :
    pcp013_odBoxOk 6
      ⟨11391, 11455, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_65 :
    pcp013_odBoxOk 6
      ⟨11455, 11519, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_66 :
    pcp013_odBoxOk 6
      ⟨11519, 11583, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_67 :
    pcp013_odBoxOk 6
      ⟨11583, 11647, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_68 :
    pcp013_odBoxOk 6
      ⟨11647, 11711, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_69 :
    pcp013_odBoxOk 6
      ⟨11711, 11775, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_70 :
    pcp013_odBoxOk 6
      ⟨11775, 11839, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_71 :
    pcp013_odBoxOk 6
      ⟨11839, 11903, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_72 :
    pcp013_odBoxOk 6
      ⟨11903, 11967, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_73 :
    pcp013_odBoxOk 6
      ⟨11967, 12031, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_74 :
    pcp013_odBoxOk 6
      ⟨12031, 12095, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_75 :
    pcp013_odBoxOk 6
      ⟨12095, 12159, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_76 :
    pcp013_odBoxOk 6
      ⟨12159, 12223, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_77 :
    pcp013_odBoxOk 6
      ⟨12223, 12287, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_78 :
    pcp013_odBoxOk 6
      ⟨12287, 12351, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_79 :
    pcp013_odBoxOk 6
      ⟨12351, 12415, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_80 :
    pcp013_odBoxOk 6
      ⟨12415, 12479, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_81 :
    pcp013_odBoxOk 6
      ⟨12479, 12543, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_82 :
    pcp013_odBoxOk 6
      ⟨12543, 12607, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_83 :
    pcp013_odBoxOk 6
      ⟨12607, 12671, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_84 :
    pcp013_odBoxOk 6
      ⟨12671, 12735, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_85 :
    pcp013_odBoxOk 6
      ⟨12735, 12799, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_86 :
    pcp013_odBoxOk 6
      ⟨12799, 12863, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_87 :
    pcp013_odBoxOk 6
      ⟨12863, 12927, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_88 :
    pcp013_odBoxOk 6
      ⟨12927, 13055, 1024, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_89 :
    pcp013_odBoxOk 6
      ⟨13055, 13183, 1024, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_90 :
    pcp013_odBoxOk 6
      ⟨13183, 13311, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_91 :
    pcp013_odBoxOk 6
      ⟨13311, 13439, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_92 :
    pcp013_odBoxOk 6
      ⟨13439, 13567, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_93 :
    pcp013_odBoxOk 6
      ⟨13567, 13695, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_94 :
    pcp013_odBoxOk 6
      ⟨13695, 13823, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_95 :
    pcp013_odBoxOk 6
      ⟨13823, 13951, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_96 :
    pcp013_odBoxOk 6
      ⟨13951, 14079, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_97 :
    pcp013_odBoxOk 6
      ⟨14079, 14207, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_98 :
    pcp013_odBoxOk 6
      ⟨14207, 14335, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_99 :
    pcp013_odBoxOk 6
      ⟨14335, 14463, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_100 :
    pcp013_odBoxOk 6
      ⟨14463, 14591, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_101 :
    pcp013_odBoxOk 6
      ⟨14591, 14719, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_102 :
    pcp013_odBoxOk 6
      ⟨14719, 14847, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_103 :
    pcp013_odBoxOk 6
      ⟨14847, 14975, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_104 :
    pcp013_odBoxOk 6
      ⟨14975, 15231, 1024, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_105 :
    pcp013_odBoxOk 6
      ⟨15231, 15487, 1024, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_106 :
    pcp013_odBoxOk 6
      ⟨15487, 15743, 1024, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_107 :
    pcp013_odBoxOk 6
      ⟨15743, 15999, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_108 :
    pcp013_odBoxOk 6
      ⟨15999, 16255, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_109 :
    pcp013_odBoxOk 6
      ⟨16255, 16511, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_110 :
    pcp013_odBoxOk 6
      ⟨16511, 16767, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_111 :
    pcp013_odBoxOk 6
      ⟨16767, 17023, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_112 :
    pcp013_odBoxOk 6
      ⟨17023, 17279, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_113 :
    pcp013_odBoxOk 6
      ⟨17279, 17535, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_114 :
    pcp013_odBoxOk 6
      ⟨17535, 17791, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_115 :
    pcp013_odBoxOk 6
      ⟨17791, 18047, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_116 :
    pcp013_odBoxOk 6
      ⟨18047, 18303, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_117 :
    pcp013_odBoxOk 6
      ⟨18303, 18559, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_118 :
    pcp013_odBoxOk 6
      ⟨18559, 18815, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_119 :
    pcp013_odBoxOk 6
      ⟨18815, 19327, 1024, 30, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_120 :
    pcp013_odBoxOk 6
      ⟨19327, 19839, 1024, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_121 :
    pcp013_odBoxOk 6
      ⟨19839, 20351, 1024, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_122 :
    pcp013_odBoxOk 6
      ⟨20351, 20863, 1024, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_123 :
    pcp013_odBoxOk 6
      ⟨20863, 21375, 1024, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_124 :
    pcp013_odBoxOk 6
      ⟨21375, 21887, 1024, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_125 :
    pcp013_odBoxOk 6
      ⟨21887, 22399, 1024, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_126 :
    pcp013_odBoxOk 6
      ⟨22399, 22911, 1024, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_127 :
    pcp013_odBoxOk 6
      ⟨22911, 23423, 1024, 26, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_128 :
    pcp013_odBoxOk 6
      ⟨23423, 23935, 1024, 26, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_129 :
    pcp013_odBoxOk 6
      ⟨23935, 24447, 1024, 25, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_130 :
    pcp013_odBoxOk 6
      ⟨24447, 24959, 1024, 25, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_131 :
    pcp013_odBoxOk 6
      ⟨24959, 25471, 1024, 24, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_132 :
    pcp013_odBoxOk 6
      ⟨25471, 25983, 1024, 24, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_133 :
    pcp013_odBoxOk 6
      ⟨25983, 26495, 1024, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_134 :
    pcp013_odBoxOk 6
      ⟨26495, 27519, 1024, 23, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_135 :
    pcp013_odBoxOk 6
      ⟨27519, 28543, 1024, 22, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_136 :
    pcp013_odBoxOk 6
      ⟨28543, 29567, 1024, 21, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_137 :
    pcp013_odBoxOk 6
      ⟨29567, 30591, 1024, 20, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_138 :
    pcp013_odBoxOk 6
      ⟨30591, 31615, 1024, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_139 :
    pcp013_odBoxOk 6
      ⟨31615, 32639, 1024, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_140 :
    pcp013_odBoxOk 6
      ⟨32639, 33663, 1024, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_141 :
    pcp013_odBoxOk 6
      ⟨33663, 34687, 1024, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_142 :
    pcp013_odBoxOk 6
      ⟨34687, 35711, 1024, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_143 :
    pcp013_odBoxOk 6
      ⟨35711, 36735, 1024, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_144 :
    pcp013_odBoxOk 6
      ⟨36735, 37759, 1024, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_145 :
    pcp013_odBoxOk 6
      ⟨37759, 38783, 1024, 12, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_146 :
    pcp013_odBoxOk 6
      ⟨38783, 39807, 1024, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_147 :
    pcp013_odBoxOk 6
      ⟨39807, 40831, 1024, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_148 :
    pcp013_odBoxOk 6
      ⟨40831, 41855, 1024, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_149 :
    pcp013_odBoxOk 6
      ⟨41855, 42879, 1024, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_150 :
    pcp013_odBoxOk 6
      ⟨42879, 44927, 1024, 7, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_151 :
    pcp013_odBoxOk 6
      ⟨44927, 46975, 1024, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od6_s1_152 :
    pcp013_odBoxOk 6
      ⟨46975, 49152, 1024, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp013_od6_s1_boxes_c0 : List OddFastBox :=
  [⟨7921, 7923, 1024, 47, 13, 1, false⟩, ⟨7923, 7927, 1024, 47, 13, 1, false⟩,
   ⟨7927, 7935, 1024, 41, 12, 1, false⟩, ⟨7935, 7951, 1024, 41, 13, 1, false⟩,
   ⟨7951, 7967, 1024, 41, 11, 1, false⟩, ⟨7967, 7983, 1024, 41, 11, 1, false⟩,
   ⟨7983, 7999, 1024, 41, 11, 1, false⟩, ⟨7999, 8031, 1024, 41, 12, 1, false⟩,
   ⟨8031, 8063, 1024, 41, 11, 1, false⟩, ⟨8063, 8095, 1024, 41, 10, 1, false⟩,
   ⟨8095, 8127, 1024, 41, 10, 1, false⟩, ⟨8127, 8159, 1024, 41, 9, 1, false⟩,
   ⟨8159, 8191, 1024, 41, 9, 1, false⟩, ⟨8191, 8223, 1024, 41, 9, 1, false⟩,
   ⟨8223, 8255, 1024, 40, 9, 1, false⟩, ⟨8255, 8319, 1024, 40, 12, 1, false⟩,
   ⟨8319, 8383, 1024, 40, 10, 1, false⟩, ⟨8383, 8447, 1024, 40, 9, 1, false⟩,
   ⟨8447, 8511, 1024, 40, 9, 1, false⟩, ⟨8511, 8575, 1024, 40, 9, 1, false⟩,
   ⟨8575, 8639, 1024, 40, 9, 1, false⟩, ⟨8639, 8703, 1024, 40, 8, 1, false⟩,
   ⟨8703, 8767, 1024, 40, 8, 1, false⟩, ⟨8767, 8831, 1024, 40, 8, 1, false⟩,
   ⟨8831, 8895, 1024, 40, 7, 1, false⟩, ⟨8895, 8959, 1024, 40, 7, 1, false⟩,
   ⟨8959, 9023, 1024, 40, 7, 1, false⟩, ⟨9023, 9087, 1024, 40, 7, 1, false⟩,
   ⟨9087, 9151, 1024, 40, 7, 1, false⟩, ⟨9151, 9215, 1024, 40, 7, 1, false⟩,
   ⟨9215, 9279, 1024, 40, 7, 1, false⟩, ⟨9279, 9343, 1024, 39, 7, 1, false⟩,
   ⟨9343, 9407, 1024, 39, 7, 1, false⟩, ⟨9407, 9471, 1024, 39, 7, 1, false⟩,
   ⟨9471, 9535, 1024, 39, 7, 1, false⟩, ⟨9535, 9599, 1024, 39, 7, 1, false⟩,
   ⟨9599, 9663, 1024, 39, 7, 1, false⟩, ⟨9663, 9727, 1024, 39, 7, 1, false⟩,
   ⟨9727, 9791, 1024, 39, 7, 1, false⟩, ⟨9791, 9855, 1024, 39, 7, 1, false⟩,
   ⟨9855, 9919, 1024, 39, 7, 1, false⟩, ⟨9919, 9983, 1024, 39, 7, 1, false⟩,
   ⟨9983, 10047, 1024, 39, 7, 1, false⟩, ⟨10047, 10111, 1024, 39, 7, 1, false⟩,
   ⟨10111, 10175, 1024, 39, 7, 1, false⟩, ⟨10175, 10239, 1024, 39, 7, 1, false⟩,
   ⟨10239, 10303, 1024, 39, 7, 1, false⟩, ⟨10303, 10367, 1024, 38, 7, 1, false⟩,
   ⟨10367, 10431, 1024, 38, 7, 1, false⟩, ⟨10431, 10495, 1024, 38, 7, 1, false⟩,
   ⟨10495, 10559, 1024, 38, 7, 1, false⟩, ⟨10559, 10623, 1024, 38, 7, 1, false⟩,
   ⟨10623, 10687, 1024, 38, 7, 1, false⟩, ⟨10687, 10751, 1024, 38, 7, 1, false⟩,
   ⟨10751, 10815, 1024, 38, 7, 1, false⟩, ⟨10815, 10879, 1024, 38, 7, 1, false⟩,
   ⟨10879, 10943, 1024, 38, 7, 1, false⟩, ⟨10943, 11007, 1024, 38, 7, 1, false⟩,
   ⟨11007, 11071, 1024, 38, 7, 1, false⟩, ⟨11071, 11135, 1024, 38, 7, 1, false⟩]
def pcp013_od6_s1_boxes_c1 : List OddFastBox :=
  [⟨11135, 11199, 1024, 38, 7, 1, false⟩, ⟨11199, 11263, 1024, 38, 7, 1, false⟩,
   ⟨11263, 11327, 1024, 38, 7, 1, false⟩, ⟨11327, 11391, 1024, 37, 7, 1, false⟩,
   ⟨11391, 11455, 1024, 37, 7, 1, false⟩, ⟨11455, 11519, 1024, 37, 7, 1, false⟩,
   ⟨11519, 11583, 1024, 37, 7, 1, false⟩, ⟨11583, 11647, 1024, 37, 7, 1, false⟩,
   ⟨11647, 11711, 1024, 37, 7, 1, false⟩, ⟨11711, 11775, 1024, 37, 7, 1, false⟩,
   ⟨11775, 11839, 1024, 37, 7, 1, false⟩, ⟨11839, 11903, 1024, 37, 7, 1, false⟩,
   ⟨11903, 11967, 1024, 37, 7, 1, false⟩, ⟨11967, 12031, 1024, 37, 7, 1, false⟩,
   ⟨12031, 12095, 1024, 37, 7, 1, false⟩, ⟨12095, 12159, 1024, 37, 7, 1, false⟩,
   ⟨12159, 12223, 1024, 37, 7, 1, false⟩, ⟨12223, 12287, 1024, 37, 7, 1, false⟩,
   ⟨12287, 12351, 1024, 37, 7, 1, false⟩, ⟨12351, 12415, 1024, 36, 7, 1, false⟩,
   ⟨12415, 12479, 1024, 36, 7, 1, false⟩, ⟨12479, 12543, 1024, 36, 7, 1, false⟩,
   ⟨12543, 12607, 1024, 36, 7, 1, false⟩, ⟨12607, 12671, 1024, 36, 7, 1, false⟩,
   ⟨12671, 12735, 1024, 36, 7, 1, false⟩, ⟨12735, 12799, 1024, 36, 7, 1, false⟩,
   ⟨12799, 12863, 1024, 36, 7, 1, false⟩, ⟨12863, 12927, 1024, 36, 7, 1, false⟩,
   ⟨12927, 13055, 1024, 36, 9, 1, false⟩, ⟨13055, 13183, 1024, 36, 8, 1, false⟩,
   ⟨13183, 13311, 1024, 36, 7, 1, false⟩, ⟨13311, 13439, 1024, 36, 7, 1, false⟩,
   ⟨13439, 13567, 1024, 35, 7, 1, false⟩, ⟨13567, 13695, 1024, 35, 7, 1, false⟩,
   ⟨13695, 13823, 1024, 35, 7, 1, false⟩, ⟨13823, 13951, 1024, 35, 7, 1, false⟩,
   ⟨13951, 14079, 1024, 35, 6, 1, false⟩, ⟨14079, 14207, 1024, 35, 6, 1, false⟩,
   ⟨14207, 14335, 1024, 35, 5, 1, false⟩, ⟨14335, 14463, 1024, 35, 5, 1, false⟩,
   ⟨14463, 14591, 1024, 34, 5, 1, false⟩, ⟨14591, 14719, 1024, 34, 5, 1, false⟩,
   ⟨14719, 14847, 1024, 34, 5, 1, false⟩, ⟨14847, 14975, 1024, 34, 5, 1, false⟩,
   ⟨14975, 15231, 1024, 34, 7, 1, false⟩, ⟨15231, 15487, 1024, 34, 7, 1, false⟩,
   ⟨15487, 15743, 1024, 33, 7, 1, false⟩, ⟨15743, 15999, 1024, 33, 6, 1, false⟩,
   ⟨15999, 16255, 1024, 33, 5, 1, false⟩, ⟨16255, 16511, 1024, 33, 5, 1, false⟩,
   ⟨16511, 16767, 1024, 32, 5, 1, false⟩, ⟨16767, 17023, 1024, 32, 5, 1, false⟩,
   ⟨17023, 17279, 1024, 32, 5, 1, false⟩, ⟨17279, 17535, 1024, 32, 5, 1, false⟩,
   ⟨17535, 17791, 1024, 31, 5, 1, false⟩, ⟨17791, 18047, 1024, 31, 5, 1, false⟩,
   ⟨18047, 18303, 1024, 31, 5, 1, false⟩, ⟨18303, 18559, 1024, 31, 5, 1, false⟩,
   ⟨18559, 18815, 1024, 30, 5, 1, false⟩, ⟨18815, 19327, 1024, 30, 7, 1, false⟩]
def pcp013_od6_s1_boxes_c2 : List OddFastBox :=
  [⟨19327, 19839, 1024, 30, 6, 1, false⟩, ⟨19839, 20351, 1024, 29, 5, 1, false⟩,
   ⟨20351, 20863, 1024, 29, 5, 1, false⟩, ⟨20863, 21375, 1024, 28, 5, 1, false⟩,
   ⟨21375, 21887, 1024, 28, 5, 1, false⟩, ⟨21887, 22399, 1024, 27, 5, 1, false⟩,
   ⟨22399, 22911, 1024, 27, 5, 1, false⟩, ⟨22911, 23423, 1024, 26, 5, 1, false⟩,
   ⟨23423, 23935, 1024, 26, 5, 1, false⟩, ⟨23935, 24447, 1024, 25, 5, 1, false⟩,
   ⟨24447, 24959, 1024, 25, 4, 1, false⟩, ⟨24959, 25471, 1024, 24, 4, 1, false⟩,
   ⟨25471, 25983, 1024, 24, 4, 1, false⟩, ⟨25983, 26495, 1024, 23, 6, 0, false⟩,
   ⟨26495, 27519, 1024, 23, 8, 1, false⟩, ⟨27519, 28543, 1024, 22, 6, 1, false⟩,
   ⟨28543, 29567, 1024, 21, 5, 1, false⟩, ⟨29567, 30591, 1024, 20, 5, 1, false⟩,
   ⟨30591, 31615, 1024, 19, 6, 0, false⟩, ⟨31615, 32639, 1024, 18, 5, 0, false⟩,
   ⟨32639, 33663, 1024, 17, 5, 0, false⟩, ⟨33663, 34687, 1024, 16, 5, 0, false⟩,
   ⟨34687, 35711, 1024, 15, 5, 0, false⟩, ⟨35711, 36735, 1024, 14, 5, 0, false⟩,
   ⟨36735, 37759, 1024, 13, 5, 0, false⟩, ⟨37759, 38783, 1024, 12, 4, 0, false⟩,
   ⟨38783, 39807, 1024, 11, 4, 0, false⟩, ⟨39807, 40831, 1024, 10, 4, 0, false⟩,
   ⟨40831, 41855, 1024, 9, 4, 0, false⟩, ⟨41855, 42879, 1024, 8, 4, 0, false⟩,
   ⟨42879, 44927, 1024, 7, 6, 1, false⟩, ⟨44927, 46975, 1024, 5, 5, 0, false⟩,
   ⟨46975, 49152, 1024, 3, 3, 0, false⟩]
def pcp013_od6_s1_boxes : List OddFastBox :=
  pcp013_od6_s1_boxes_c0 ++ pcp013_od6_s1_boxes_c1 ++ pcp013_od6_s1_boxes_c2
private theorem pcp013_od6_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp013_pPos pcp013_pNeg pcp013_pPosCol pcp013_pNegCol
      2060 2068 5440 5465 4000 6 48 1 49152 1024
      11135 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp013_pPos pcp013_pNeg pcp013_pPosCol pcp013_pNegCol
      2060 2068 5440 5465 4000 6 48 1 49152 1024
      7921 1024 (pcp013_od6_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_59 <|
  hr
private theorem pcp013_od6_s1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp013_pPos pcp013_pNeg pcp013_pPosCol pcp013_pNegCol
      2060 2068 5440 5465 4000 6 48 1 49152 1024
      19327 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp013_pPos pcp013_pNeg pcp013_pPosCol pcp013_pNegCol
      2060 2068 5440 5465 4000 6 48 1 49152 1024
      11135 1024 (pcp013_od6_s1_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_119 <|
  hr
private theorem pcp013_od6_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp013_pPos pcp013_pNeg pcp013_pPosCol pcp013_pNegCol
      2060 2068 5440 5465 4000 6 48 1 49152 1024
      19327 1024 pcp013_od6_s1_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_120 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_121 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_122 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_123 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_124 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_125 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_126 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_127 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_128 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_129 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_130 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_131 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_132 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_133 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_134 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_135 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_136 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_137 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_138 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_139 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_140 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_141 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_142 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_143 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_144 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_145 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_146 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_147 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_148 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_149 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_150 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_151 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od6_s1_152 <|
  checkOddSegFast_nil (by decide)
theorem pcp013_od6_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp013_pPos pcp013_pNeg pcp013_pPosCol pcp013_pNegCol
      2060 2068 5440 5465 4000 6 48 1 49152 1024
      7921 1024 pcp013_od6_s1_boxes = true :=
  pcp013_od6_s1_ok_s0 <|
  pcp013_od6_s1_ok_s1 <|
  pcp013_od6_s1_ok_last

theorem pcp013_od6_s1 :
    OnRect 2060 2068 5440 5465 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp013_alpha 48 1 6
        7921 1024 49152 1024) :=
  pcp013_oddSeg 6 7921 1024 (by decide) 49152 1024 (by decide)
    pcp013_od6_s1_boxes rfl pcp013_od6_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
