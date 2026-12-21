/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP020Core

/-!
# Parent Odd Continuum Chunk 5 for `[103/200,517/1000]x[127/100,32/25]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp020_od5_s0_0 :
    pcp020_odBoxOk 5
      ⟨96, 97, 16, 42, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp020_od5_s0_1 :
    pcp020_odBoxOk 5
      ⟨97, 98, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp020_od5_s0_2 :
    pcp020_odBoxOk 5
      ⟨98, 99, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp020_od5_s0_3 :
    pcp020_odBoxOk 5
      ⟨99, 100, 16, 42, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp020_od5_s0_4 :
    pcp020_odBoxOk 5
      ⟨200, 201, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp020_od5_s0_5 :
    pcp020_odBoxOk 5
      ⟨402, 403, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp020_od5_s0_6 :
    pcp020_odBoxOk 5
      ⟨403, 404, 64, 42, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp020_od5_s0_7 :
    pcp020_odBoxOk 5
      ⟨1616, 1617, 256, 48, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp020_od5_s0_8 :
    pcp020_odBoxOk 5
      ⟨6468, 6469, 1024, 48, 16, 5, true⟩ = true := by
  decide +kernel
def pcp020_od5_s0_boxes : List OddFastBox :=
  [⟨96, 97, 16, 42, 9, 1, true⟩, ⟨97, 98, 16, 42, 10, 1, true⟩, ⟨98, 99, 16, 42, 11, 1, true⟩,
   ⟨99, 100, 16, 42, 14, 4, true⟩, ⟨200, 201, 32, 42, 12, 1, true⟩,
   ⟨402, 403, 64, 42, 12, 1, true⟩, ⟨403, 404, 64, 42, 13, 4, true⟩,
   ⟨1616, 1617, 256, 48, 14, 4, true⟩, ⟨6468, 6469, 1024, 48, 16, 5, true⟩]
theorem pcp020_od5_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp020_pPos pcp020_pNeg pcp020_pPosCol pcp020_pNegCol
      515 517 1270 1280 1000 5 48 1 6469 1024 96 16 pcp020_od5_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s0_8 <|
  checkOddSegFast_nil (by decide)

theorem pcp020_od5_s0 :
    OnRect 515 517 1270 1280 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp020_alpha 48 1 5
        96 16 6469 1024) :=
  pcp020_oddSeg 5 96 16 (by decide) 6469 1024 (by decide)
    pcp020_od5_s0_boxes rfl pcp020_od5_s0_ok

theorem pcp020_od5_s1_0 :
    pcp020_odBoxOk 5
      ⟨6725, 6727, 1024, 48, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od5_s1_1 :
    pcp020_odBoxOk 5
      ⟨6727, 6731, 1024, 48, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od5_s1_2 :
    pcp020_odBoxOk 5
      ⟨6731, 6739, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od5_s1_3 :
    pcp020_odBoxOk 5
      ⟨6739, 6755, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od5_s1_4 :
    pcp020_odBoxOk 5
      ⟨6755, 6771, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od5_s1_5 :
    pcp020_odBoxOk 5
      ⟨6771, 6803, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od5_s1_6 :
    pcp020_odBoxOk 5
      ⟨6803, 6835, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od5_s1_7 :
    pcp020_odBoxOk 5
      ⟨6835, 6867, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od5_s1_8 :
    pcp020_odBoxOk 5
      ⟨6867, 6899, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od5_s1_9 :
    pcp020_odBoxOk 5
      ⟨6899, 6931, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od5_s1_10 :
    pcp020_odBoxOk 5
      ⟨6931, 6995, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od5_s1_11 :
    pcp020_odBoxOk 5
      ⟨6995, 7059, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od5_s1_12 :
    pcp020_odBoxOk 5
      ⟨7059, 7123, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od5_s1_13 :
    pcp020_odBoxOk 5
      ⟨7123, 7187, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od5_s1_14 :
    pcp020_odBoxOk 5
      ⟨7187, 7251, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od5_s1_15 :
    pcp020_odBoxOk 5
      ⟨7251, 7315, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od5_s1_16 :
    pcp020_odBoxOk 5
      ⟨7315, 7379, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od5_s1_17 :
    pcp020_odBoxOk 5
      ⟨7379, 7443, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od5_s1_18 :
    pcp020_odBoxOk 5
      ⟨7443, 7507, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od5_s1_19 :
    pcp020_odBoxOk 5
      ⟨7507, 7571, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od5_s1_20 :
    pcp020_odBoxOk 5
      ⟨7571, 7635, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od5_s1_21 :
    pcp020_odBoxOk 5
      ⟨7635, 7699, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od5_s1_22 :
    pcp020_odBoxOk 5
      ⟨7699, 7763, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od5_s1_23 :
    pcp020_odBoxOk 5
      ⟨7763, 7827, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od5_s1_24 :
    pcp020_odBoxOk 5
      ⟨7827, 7891, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od5_s1_25 :
    pcp020_odBoxOk 5
      ⟨7891, 7955, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od5_s1_26 :
    pcp020_odBoxOk 5
      ⟨7955, 8019, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od5_s1_27 :
    pcp020_odBoxOk 5
      ⟨8019, 8083, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od5_s1_28 :
    pcp020_odBoxOk 5
      ⟨8083, 8147, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od5_s1_29 :
    pcp020_odBoxOk 5
      ⟨8147, 8211, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od5_s1_30 :
    pcp020_odBoxOk 5
      ⟨8211, 8275, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od5_s1_31 :
    pcp020_odBoxOk 5
      ⟨8275, 8339, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od5_s1_32 :
    pcp020_odBoxOk 5
      ⟨8339, 8403, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od5_s1_33 :
    pcp020_odBoxOk 5
      ⟨8403, 8467, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od5_s1_34 :
    pcp020_odBoxOk 5
      ⟨8467, 8531, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od5_s1_35 :
    pcp020_odBoxOk 5
      ⟨8531, 8595, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od5_s1_36 :
    pcp020_odBoxOk 5
      ⟨8595, 8659, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od5_s1_37 :
    pcp020_odBoxOk 5
      ⟨8659, 8723, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od5_s1_38 :
    pcp020_odBoxOk 5
      ⟨8723, 8787, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od5_s1_39 :
    pcp020_odBoxOk 5
      ⟨8787, 8851, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od5_s1_40 :
    pcp020_odBoxOk 5
      ⟨8851, 8915, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od5_s1_41 :
    pcp020_odBoxOk 5
      ⟨8915, 8979, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od5_s1_42 :
    pcp020_odBoxOk 5
      ⟨8979, 9043, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od5_s1_43 :
    pcp020_odBoxOk 5
      ⟨9043, 9107, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od5_s1_44 :
    pcp020_odBoxOk 5
      ⟨9107, 9171, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od5_s1_45 :
    pcp020_odBoxOk 5
      ⟨9171, 9235, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od5_s1_46 :
    pcp020_odBoxOk 5
      ⟨9235, 9299, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od5_s1_47 :
    pcp020_odBoxOk 5
      ⟨9299, 9363, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od5_s1_48 :
    pcp020_odBoxOk 5
      ⟨9363, 9427, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od5_s1_49 :
    pcp020_odBoxOk 5
      ⟨9427, 9491, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od5_s1_50 :
    pcp020_odBoxOk 5
      ⟨9491, 9555, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od5_s1_51 :
    pcp020_odBoxOk 5
      ⟨9555, 9619, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od5_s1_52 :
    pcp020_odBoxOk 5
      ⟨9619, 9747, 1024, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od5_s1_53 :
    pcp020_odBoxOk 5
      ⟨9747, 9875, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od5_s1_54 :
    pcp020_odBoxOk 5
      ⟨9875, 10003, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od5_s1_55 :
    pcp020_odBoxOk 5
      ⟨10003, 10131, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od5_s1_56 :
    pcp020_odBoxOk 5
      ⟨10131, 10259, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od5_s1_57 :
    pcp020_odBoxOk 5
      ⟨10259, 10387, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od5_s1_58 :
    pcp020_odBoxOk 5
      ⟨10387, 10515, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od5_s1_59 :
    pcp020_odBoxOk 5
      ⟨10515, 10643, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od5_s1_60 :
    pcp020_odBoxOk 5
      ⟨10643, 10771, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od5_s1_61 :
    pcp020_odBoxOk 5
      ⟨10771, 10899, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od5_s1_62 :
    pcp020_odBoxOk 5
      ⟨10899, 11027, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od5_s1_63 :
    pcp020_odBoxOk 5
      ⟨11027, 11155, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od5_s1_64 :
    pcp020_odBoxOk 5
      ⟨11155, 11283, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od5_s1_65 :
    pcp020_odBoxOk 5
      ⟨11283, 11411, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od5_s1_66 :
    pcp020_odBoxOk 5
      ⟨11411, 11667, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od5_s1_67 :
    pcp020_odBoxOk 5
      ⟨11667, 11923, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od5_s1_68 :
    pcp020_odBoxOk 5
      ⟨11923, 12179, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od5_s1_69 :
    pcp020_odBoxOk 5
      ⟨12179, 12435, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od5_s1_70 :
    pcp020_odBoxOk 5
      ⟨12435, 12691, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od5_s1_71 :
    pcp020_odBoxOk 5
      ⟨12691, 12947, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od5_s1_72 :
    pcp020_odBoxOk 5
      ⟨12947, 13203, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od5_s1_73 :
    pcp020_odBoxOk 5
      ⟨13203, 13459, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od5_s1_74 :
    pcp020_odBoxOk 5
      ⟨13459, 13715, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od5_s1_75 :
    pcp020_odBoxOk 5
      ⟨13715, 13971, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od5_s1_76 :
    pcp020_odBoxOk 5
      ⟨13971, 14227, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od5_s1_77 :
    pcp020_odBoxOk 5
      ⟨14227, 14483, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od5_s1_78 :
    pcp020_odBoxOk 5
      ⟨14483, 14739, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od5_s1_79 :
    pcp020_odBoxOk 5
      ⟨14739, 15251, 1024, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od5_s1_80 :
    pcp020_odBoxOk 5
      ⟨15251, 15763, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od5_s1_81 :
    pcp020_odBoxOk 5
      ⟨15763, 16275, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od5_s1_82 :
    pcp020_odBoxOk 5
      ⟨16275, 16787, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od5_s1_83 :
    pcp020_odBoxOk 5
      ⟨16787, 17299, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od5_s1_84 :
    pcp020_odBoxOk 5
      ⟨17299, 17811, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od5_s1_85 :
    pcp020_odBoxOk 5
      ⟨17811, 18323, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od5_s1_86 :
    pcp020_odBoxOk 5
      ⟨18323, 18835, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od5_s1_87 :
    pcp020_odBoxOk 5
      ⟨18835, 19347, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od5_s1_88 :
    pcp020_odBoxOk 5
      ⟨19347, 19859, 1024, 30, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od5_s1_89 :
    pcp020_odBoxOk 5
      ⟨19859, 20371, 1024, 29, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od5_s1_90 :
    pcp020_odBoxOk 5
      ⟨20371, 20883, 1024, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od5_s1_91 :
    pcp020_odBoxOk 5
      ⟨20883, 21395, 1024, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od5_s1_92 :
    pcp020_odBoxOk 5
      ⟨21395, 22419, 1024, 28, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od5_s1_93 :
    pcp020_odBoxOk 5
      ⟨22419, 23443, 1024, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od5_s1_94 :
    pcp020_odBoxOk 5
      ⟨23443, 24467, 1024, 26, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od5_s1_95 :
    pcp020_odBoxOk 5
      ⟨24467, 25491, 1024, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od5_s1_96 :
    pcp020_odBoxOk 5
      ⟨25491, 26515, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od5_s1_97 :
    pcp020_odBoxOk 5
      ⟨26515, 27539, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od5_s1_98 :
    pcp020_odBoxOk 5
      ⟨27539, 28563, 1024, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od5_s1_99 :
    pcp020_odBoxOk 5
      ⟨28563, 29587, 1024, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od5_s1_100 :
    pcp020_odBoxOk 5
      ⟨29587, 30611, 1024, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od5_s1_101 :
    pcp020_odBoxOk 5
      ⟨30611, 31635, 1024, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od5_s1_102 :
    pcp020_odBoxOk 5
      ⟨31635, 32659, 1024, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od5_s1_103 :
    pcp020_odBoxOk 5
      ⟨32659, 33683, 1024, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od5_s1_104 :
    pcp020_odBoxOk 5
      ⟨33683, 34707, 1024, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od5_s1_105 :
    pcp020_odBoxOk 5
      ⟨34707, 35731, 1024, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od5_s1_106 :
    pcp020_odBoxOk 5
      ⟨35731, 37779, 1024, 14, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od5_s1_107 :
    pcp020_odBoxOk 5
      ⟨37779, 39827, 1024, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od5_s1_108 :
    pcp020_odBoxOk 5
      ⟨39827, 41875, 1024, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od5_s1_109 :
    pcp020_odBoxOk 5
      ⟨41875, 43923, 1024, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od5_s1_110 :
    pcp020_odBoxOk 5
      ⟨43923, 45971, 1024, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od5_s1_111 :
    pcp020_odBoxOk 5
      ⟨91942, 95123, 2048, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od5_s1_112 :
    pcp020_odBoxOk 5
      ⟨95123, 98304, 2048, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp020_od5_s1_boxes_c0 : List OddFastBox :=
  [⟨6725, 6727, 1024, 48, 13, 1, false⟩, ⟨6727, 6731, 1024, 48, 13, 1, false⟩,
   ⟨6731, 6739, 1024, 42, 12, 1, false⟩, ⟨6739, 6755, 1024, 42, 12, 1, false⟩,
   ⟨6755, 6771, 1024, 42, 12, 1, false⟩, ⟨6771, 6803, 1024, 42, 12, 1, false⟩,
   ⟨6803, 6835, 1024, 42, 11, 1, false⟩, ⟨6835, 6867, 1024, 42, 11, 1, false⟩,
   ⟨6867, 6899, 1024, 42, 10, 1, false⟩, ⟨6899, 6931, 1024, 42, 10, 1, false⟩,
   ⟨6931, 6995, 1024, 42, 15, 1, false⟩, ⟨6995, 7059, 1024, 42, 11, 1, false⟩,
   ⟨7059, 7123, 1024, 42, 10, 1, false⟩, ⟨7123, 7187, 1024, 42, 10, 1, false⟩,
   ⟨7187, 7251, 1024, 41, 9, 1, false⟩, ⟨7251, 7315, 1024, 41, 9, 1, false⟩,
   ⟨7315, 7379, 1024, 41, 9, 1, false⟩, ⟨7379, 7443, 1024, 41, 9, 1, false⟩,
   ⟨7443, 7507, 1024, 41, 9, 1, false⟩, ⟨7507, 7571, 1024, 41, 9, 1, false⟩,
   ⟨7571, 7635, 1024, 41, 9, 1, false⟩, ⟨7635, 7699, 1024, 41, 8, 1, false⟩,
   ⟨7699, 7763, 1024, 41, 8, 1, false⟩, ⟨7763, 7827, 1024, 41, 8, 1, false⟩,
   ⟨7827, 7891, 1024, 41, 8, 1, false⟩, ⟨7891, 7955, 1024, 41, 8, 1, false⟩,
   ⟨7955, 8019, 1024, 41, 8, 1, false⟩, ⟨8019, 8083, 1024, 41, 8, 1, false⟩,
   ⟨8083, 8147, 1024, 41, 8, 1, false⟩, ⟨8147, 8211, 1024, 41, 8, 1, false⟩,
   ⟨8211, 8275, 1024, 40, 8, 1, false⟩, ⟨8275, 8339, 1024, 40, 8, 1, false⟩,
   ⟨8339, 8403, 1024, 40, 8, 1, false⟩, ⟨8403, 8467, 1024, 40, 8, 1, false⟩,
   ⟨8467, 8531, 1024, 40, 8, 1, false⟩, ⟨8531, 8595, 1024, 40, 8, 1, false⟩,
   ⟨8595, 8659, 1024, 40, 8, 1, false⟩, ⟨8659, 8723, 1024, 40, 8, 1, false⟩,
   ⟨8723, 8787, 1024, 40, 8, 1, false⟩, ⟨8787, 8851, 1024, 40, 8, 1, false⟩,
   ⟨8851, 8915, 1024, 40, 8, 1, false⟩, ⟨8915, 8979, 1024, 40, 8, 1, false⟩,
   ⟨8979, 9043, 1024, 40, 8, 1, false⟩, ⟨9043, 9107, 1024, 40, 8, 1, false⟩,
   ⟨9107, 9171, 1024, 40, 8, 1, false⟩, ⟨9171, 9235, 1024, 40, 8, 1, false⟩,
   ⟨9235, 9299, 1024, 39, 8, 1, false⟩, ⟨9299, 9363, 1024, 39, 7, 1, false⟩,
   ⟨9363, 9427, 1024, 39, 7, 1, false⟩, ⟨9427, 9491, 1024, 39, 7, 1, false⟩,
   ⟨9491, 9555, 1024, 39, 7, 1, false⟩, ⟨9555, 9619, 1024, 39, 7, 1, false⟩,
   ⟨9619, 9747, 1024, 39, 10, 1, false⟩, ⟨9747, 9875, 1024, 39, 9, 1, false⟩,
   ⟨9875, 10003, 1024, 39, 8, 1, false⟩, ⟨10003, 10131, 1024, 39, 8, 1, false⟩,
   ⟨10131, 10259, 1024, 39, 7, 1, false⟩, ⟨10259, 10387, 1024, 38, 7, 1, false⟩,
   ⟨10387, 10515, 1024, 38, 7, 1, false⟩, ⟨10515, 10643, 1024, 38, 7, 1, false⟩]
def pcp020_od5_s1_boxes_c1 : List OddFastBox :=
  [⟨10643, 10771, 1024, 38, 7, 1, false⟩, ⟨10771, 10899, 1024, 38, 6, 1, false⟩,
   ⟨10899, 11027, 1024, 38, 6, 1, false⟩, ⟨11027, 11155, 1024, 38, 6, 1, false⟩,
   ⟨11155, 11283, 1024, 38, 6, 1, false⟩, ⟨11283, 11411, 1024, 37, 6, 1, false⟩,
   ⟨11411, 11667, 1024, 37, 9, 1, false⟩, ⟨11667, 11923, 1024, 37, 7, 1, false⟩,
   ⟨11923, 12179, 1024, 37, 7, 1, false⟩, ⟨12179, 12435, 1024, 37, 6, 1, false⟩,
   ⟨12435, 12691, 1024, 36, 6, 1, false⟩, ⟨12691, 12947, 1024, 36, 6, 1, false⟩,
   ⟨12947, 13203, 1024, 36, 5, 1, false⟩, ⟨13203, 13459, 1024, 36, 5, 1, false⟩,
   ⟨13459, 13715, 1024, 35, 5, 1, false⟩, ⟨13715, 13971, 1024, 35, 5, 1, false⟩,
   ⟨13971, 14227, 1024, 35, 5, 1, false⟩, ⟨14227, 14483, 1024, 35, 5, 1, false⟩,
   ⟨14483, 14739, 1024, 34, 5, 1, false⟩, ⟨14739, 15251, 1024, 34, 7, 1, false⟩,
   ⟨15251, 15763, 1024, 34, 6, 1, false⟩, ⟨15763, 16275, 1024, 33, 6, 1, false⟩,
   ⟨16275, 16787, 1024, 33, 5, 1, false⟩, ⟨16787, 17299, 1024, 32, 5, 1, false⟩,
   ⟨17299, 17811, 1024, 32, 5, 1, false⟩, ⟨17811, 18323, 1024, 31, 5, 1, false⟩,
   ⟨18323, 18835, 1024, 31, 5, 1, false⟩, ⟨18835, 19347, 1024, 30, 5, 1, false⟩,
   ⟨19347, 19859, 1024, 30, 4, 1, false⟩, ⟨19859, 20371, 1024, 29, 6, 0, false⟩,
   ⟨20371, 20883, 1024, 29, 5, 0, false⟩, ⟨20883, 21395, 1024, 28, 5, 0, false⟩,
   ⟨21395, 22419, 1024, 28, 7, 1, false⟩, ⟨22419, 23443, 1024, 27, 6, 1, false⟩,
   ⟨23443, 24467, 1024, 26, 5, 1, false⟩, ⟨24467, 25491, 1024, 25, 6, 0, false⟩,
   ⟨25491, 26515, 1024, 24, 5, 0, false⟩, ⟨26515, 27539, 1024, 23, 5, 0, false⟩,
   ⟨27539, 28563, 1024, 22, 5, 0, false⟩, ⟨28563, 29587, 1024, 21, 5, 0, false⟩,
   ⟨29587, 30611, 1024, 20, 4, 0, false⟩, ⟨30611, 31635, 1024, 19, 4, 0, false⟩,
   ⟨31635, 32659, 1024, 18, 4, 0, false⟩, ⟨32659, 33683, 1024, 17, 4, 0, false⟩,
   ⟨33683, 34707, 1024, 16, 4, 0, false⟩, ⟨34707, 35731, 1024, 15, 4, 0, false⟩,
   ⟨35731, 37779, 1024, 14, 6, 1, false⟩, ⟨37779, 39827, 1024, 12, 6, 0, false⟩,
   ⟨39827, 41875, 1024, 10, 5, 0, false⟩, ⟨41875, 43923, 1024, 8, 5, 0, false⟩,
   ⟨43923, 45971, 1024, 6, 5, 0, false⟩, ⟨91942, 95123, 2048, 4, 3, 0, false⟩,
   ⟨95123, 98304, 2048, 2, 2, 0, false⟩]
def pcp020_od5_s1_boxes : List OddFastBox :=
  pcp020_od5_s1_boxes_c0 ++ pcp020_od5_s1_boxes_c1
private theorem pcp020_od5_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp020_pPos pcp020_pNeg pcp020_pPosCol pcp020_pNegCol
      515 517 1270 1280 1000 5 48 1 98304 2048
      10643 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp020_pPos pcp020_pNeg pcp020_pPosCol pcp020_pNegCol
      515 517 1270 1280 1000 5 48 1 98304 2048
      6725 1024 (pcp020_od5_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s1_59 <|
  hr
private theorem pcp020_od5_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp020_pPos pcp020_pNeg pcp020_pPosCol pcp020_pNegCol
      515 517 1270 1280 1000 5 48 1 98304 2048
      10643 1024 pcp020_od5_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od5_s1_112 <|
  checkOddSegFast_nil (by decide)
theorem pcp020_od5_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp020_pPos pcp020_pNeg pcp020_pPosCol pcp020_pNegCol
      515 517 1270 1280 1000 5 48 1 98304 2048
      6725 1024 pcp020_od5_s1_boxes = true :=
  pcp020_od5_s1_ok_s0 <|
  pcp020_od5_s1_ok_last

theorem pcp020_od5_s1 :
    OnRect 515 517 1270 1280 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp020_alpha 48 1 5
        6725 1024 98304 2048) :=
  pcp020_oddSeg 5 6725 1024 (by decide) 98304 2048 (by decide)
    pcp020_od5_s1_boxes rfl pcp020_od5_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
