/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP095Core

/-!
# Parent Odd Continuum Chunk 3 for `[509/1000,1021/2000]x[517/400,13/10]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp095_od3_s0_0 :
    pcp095_odBoxOk 3
      ⟨64, 65, 16, 44, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp095_od3_s0_1 :
    pcp095_odBoxOk 3
      ⟨65, 66, 16, 44, 14, 5, true⟩ = true := by
  decide +kernel
theorem pcp095_od3_s0_2 :
    pcp095_odBoxOk 3
      ⟨132, 133, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp095_od3_s0_3 :
    pcp095_odBoxOk 3
      ⟨133, 134, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp095_od3_s0_4 :
    pcp095_odBoxOk 3
      ⟨134, 135, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp095_od3_s0_5 :
    pcp095_odBoxOk 3
      ⟨135, 136, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp095_od3_s0_6 :
    pcp095_odBoxOk 3
      ⟨136, 137, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp095_od3_s0_7 :
    pcp095_odBoxOk 3
      ⟨274, 275, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp095_od3_s0_8 :
    pcp095_odBoxOk 3
      ⟨275, 276, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp095_od3_s0_9 :
    pcp095_odBoxOk 3
      ⟨276, 277, 64, 44, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp095_od3_s0_10 :
    pcp095_odBoxOk 3
      ⟨554, 555, 128, 44, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp095_od3_s0_11 :
    pcp095_odBoxOk 3
      ⟨1110, 1111, 256, 50, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp095_od3_s0_12 :
    pcp095_odBoxOk 3
      ⟨2222, 2223, 512, 50, 17, 4, true⟩ = true := by
  decide +kernel
theorem pcp095_od3_s0_13 :
    pcp095_odBoxOk 3
      ⟨4446, 4447, 1024, 50, 17, 5, true⟩ = true := by
  decide +kernel
def pcp095_od3_s0_boxes : List OddFastBox :=
  [⟨64, 65, 16, 44, 14, 4, true⟩, ⟨65, 66, 16, 44, 14, 5, true⟩, ⟨132, 133, 32, 44, 12, 1, true⟩,
   ⟨133, 134, 32, 44, 12, 1, true⟩, ⟨134, 135, 32, 44, 12, 1, true⟩,
   ⟨135, 136, 32, 44, 13, 1, true⟩, ⟨136, 137, 32, 44, 14, 1, true⟩,
   ⟨274, 275, 64, 44, 13, 1, true⟩, ⟨275, 276, 64, 44, 14, 1, true⟩,
   ⟨276, 277, 64, 44, 14, 4, true⟩, ⟨554, 555, 128, 44, 14, 4, true⟩,
   ⟨1110, 1111, 256, 50, 15, 4, true⟩, ⟨2222, 2223, 512, 50, 17, 4, true⟩,
   ⟨4446, 4447, 1024, 50, 17, 5, true⟩]
theorem pcp095_od3_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp095_pPos pcp095_pNeg pcp095_pPosCol pcp095_pNegCol
      1018 1021 2585 2600 2000 3 48 1 4447 1024 64 16 pcp095_od3_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp095_od3_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od3_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od3_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od3_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od3_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od3_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od3_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od3_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od3_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od3_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od3_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od3_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od3_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od3_s0_13 <|
  checkOddSegFast_nil (by decide)

theorem pcp095_od3_s0 :
    OnRect 1018 1021 2585 2600 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp095_alpha 48 1 3
        64 16 4447 1024) :=
  pcp095_oddSeg 3 64 16 (by decide) 4447 1024 (by decide)
    pcp095_od3_s0_boxes rfl pcp095_od3_s0_ok

theorem pcp095_od3_s1_0 :
    pcp095_odBoxOk 3
      ⟨4847, 4849, 1024, 50, 16, 2, false⟩ = true := by
  decide +kernel
theorem pcp095_od3_s1_1 :
    pcp095_odBoxOk 3
      ⟨4849, 4853, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od3_s1_2 :
    pcp095_odBoxOk 3
      ⟨4853, 4861, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od3_s1_3 :
    pcp095_odBoxOk 3
      ⟨4861, 4877, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od3_s1_4 :
    pcp095_odBoxOk 3
      ⟨4877, 4893, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od3_s1_5 :
    pcp095_odBoxOk 3
      ⟨4893, 4909, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od3_s1_6 :
    pcp095_odBoxOk 3
      ⟨4909, 4941, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od3_s1_7 :
    pcp095_odBoxOk 3
      ⟨4941, 4973, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od3_s1_8 :
    pcp095_odBoxOk 3
      ⟨4973, 5005, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od3_s1_9 :
    pcp095_odBoxOk 3
      ⟨5005, 5037, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od3_s1_10 :
    pcp095_odBoxOk 3
      ⟨5037, 5069, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od3_s1_11 :
    pcp095_odBoxOk 3
      ⟨5069, 5101, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od3_s1_12 :
    pcp095_odBoxOk 3
      ⟨5101, 5133, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od3_s1_13 :
    pcp095_odBoxOk 3
      ⟨5133, 5197, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od3_s1_14 :
    pcp095_odBoxOk 3
      ⟨5197, 5261, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od3_s1_15 :
    pcp095_odBoxOk 3
      ⟨5261, 5325, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od3_s1_16 :
    pcp095_odBoxOk 3
      ⟨5325, 5389, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od3_s1_17 :
    pcp095_odBoxOk 3
      ⟨5389, 5453, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od3_s1_18 :
    pcp095_odBoxOk 3
      ⟨5453, 5517, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od3_s1_19 :
    pcp095_odBoxOk 3
      ⟨5517, 5581, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od3_s1_20 :
    pcp095_odBoxOk 3
      ⟨5581, 5645, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od3_s1_21 :
    pcp095_odBoxOk 3
      ⟨5645, 5709, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od3_s1_22 :
    pcp095_odBoxOk 3
      ⟨5709, 5773, 1024, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od3_s1_23 :
    pcp095_odBoxOk 3
      ⟨5773, 5901, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od3_s1_24 :
    pcp095_odBoxOk 3
      ⟨5901, 6029, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od3_s1_25 :
    pcp095_odBoxOk 3
      ⟨6029, 6157, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od3_s1_26 :
    pcp095_odBoxOk 3
      ⟨6157, 6285, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od3_s1_27 :
    pcp095_odBoxOk 3
      ⟨6285, 6413, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od3_s1_28 :
    pcp095_odBoxOk 3
      ⟨6413, 6541, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od3_s1_29 :
    pcp095_odBoxOk 3
      ⟨6541, 6669, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od3_s1_30 :
    pcp095_odBoxOk 3
      ⟨6669, 6797, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od3_s1_31 :
    pcp095_odBoxOk 3
      ⟨6797, 6925, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od3_s1_32 :
    pcp095_odBoxOk 3
      ⟨6925, 7053, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od3_s1_33 :
    pcp095_odBoxOk 3
      ⟨7053, 7181, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od3_s1_34 :
    pcp095_odBoxOk 3
      ⟨7181, 7309, 1024, 41, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od3_s1_35 :
    pcp095_odBoxOk 3
      ⟨7309, 7565, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od3_s1_36 :
    pcp095_odBoxOk 3
      ⟨7565, 7821, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od3_s1_37 :
    pcp095_odBoxOk 3
      ⟨7821, 8077, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od3_s1_38 :
    pcp095_odBoxOk 3
      ⟨8077, 8333, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od3_s1_39 :
    pcp095_odBoxOk 3
      ⟨8333, 8589, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od3_s1_40 :
    pcp095_odBoxOk 3
      ⟨8589, 8845, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od3_s1_41 :
    pcp095_odBoxOk 3
      ⟨8845, 9101, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od3_s1_42 :
    pcp095_odBoxOk 3
      ⟨9101, 9357, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od3_s1_43 :
    pcp095_odBoxOk 3
      ⟨9357, 9613, 1024, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od3_s1_44 :
    pcp095_odBoxOk 3
      ⟨9613, 9869, 1024, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od3_s1_45 :
    pcp095_odBoxOk 3
      ⟨9869, 10125, 1024, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od3_s1_46 :
    pcp095_odBoxOk 3
      ⟨10125, 10381, 1024, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od3_s1_47 :
    pcp095_odBoxOk 3
      ⟨10381, 10893, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od3_s1_48 :
    pcp095_odBoxOk 3
      ⟨10893, 11405, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od3_s1_49 :
    pcp095_odBoxOk 3
      ⟨11405, 11917, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od3_s1_50 :
    pcp095_odBoxOk 3
      ⟨11917, 12429, 1024, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od3_s1_51 :
    pcp095_odBoxOk 3
      ⟨12429, 12941, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od3_s1_52 :
    pcp095_odBoxOk 3
      ⟨12941, 13453, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od3_s1_53 :
    pcp095_odBoxOk 3
      ⟨13453, 13965, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od3_s1_54 :
    pcp095_odBoxOk 3
      ⟨13965, 14477, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od3_s1_55 :
    pcp095_odBoxOk 3
      ⟨14477, 14989, 1024, 34, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp095_od3_s1_56 :
    pcp095_odBoxOk 3
      ⟨14989, 15501, 1024, 34, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp095_od3_s1_57 :
    pcp095_odBoxOk 3
      ⟨15501, 16013, 1024, 33, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp095_od3_s1_58 :
    pcp095_odBoxOk 3
      ⟨16013, 16525, 1024, 33, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp095_od3_s1_59 :
    pcp095_odBoxOk 3
      ⟨16525, 17549, 1024, 32, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od3_s1_60 :
    pcp095_odBoxOk 3
      ⟨17549, 18573, 1024, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od3_s1_61 :
    pcp095_odBoxOk 3
      ⟨18573, 19597, 1024, 30, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp095_od3_s1_62 :
    pcp095_odBoxOk 3
      ⟨19597, 20621, 1024, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp095_od3_s1_63 :
    pcp095_odBoxOk 3
      ⟨20621, 21645, 1024, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp095_od3_s1_64 :
    pcp095_odBoxOk 3
      ⟨21645, 22669, 1024, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp095_od3_s1_65 :
    pcp095_odBoxOk 3
      ⟨22669, 23693, 1024, 26, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp095_od3_s1_66 :
    pcp095_odBoxOk 3
      ⟨23693, 24717, 1024, 25, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp095_od3_s1_67 :
    pcp095_odBoxOk 3
      ⟨24717, 25741, 1024, 24, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp095_od3_s1_68 :
    pcp095_odBoxOk 3
      ⟨25741, 26765, 1024, 23, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp095_od3_s1_69 :
    pcp095_odBoxOk 3
      ⟨26765, 27789, 1024, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp095_od3_s1_70 :
    pcp095_odBoxOk 3
      ⟨27789, 28813, 1024, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp095_od3_s1_71 :
    pcp095_odBoxOk 3
      ⟨28813, 30861, 1024, 20, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp095_od3_s1_72 :
    pcp095_odBoxOk 3
      ⟨30861, 32909, 1024, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp095_od3_s1_73 :
    pcp095_odBoxOk 3
      ⟨32909, 34957, 1024, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp095_od3_s1_74 :
    pcp095_odBoxOk 3
      ⟨34957, 37005, 1024, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp095_od3_s1_75 :
    pcp095_odBoxOk 3
      ⟨37005, 39053, 1024, 12, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp095_od3_s1_76 :
    pcp095_odBoxOk 3
      ⟨39053, 41101, 1024, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp095_od3_s1_77 :
    pcp095_odBoxOk 3
      ⟨41101, 43149, 1024, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp095_od3_s1_78 :
    pcp095_odBoxOk 3
      ⟨43149, 45197, 1024, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp095_od3_s1_79 :
    pcp095_odBoxOk 3
      ⟨90394, 94349, 2048, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp095_od3_s1_80 :
    pcp095_odBoxOk 3
      ⟨94349, 98304, 2048, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp095_od3_s1_boxes_c0 : List OddFastBox :=
  [⟨4847, 4849, 1024, 50, 16, 2, false⟩, ⟨4849, 4853, 1024, 50, 16, 1, false⟩,
   ⟨4853, 4861, 1024, 44, 15, 1, false⟩, ⟨4861, 4877, 1024, 44, 15, 1, false⟩,
   ⟨4877, 4893, 1024, 44, 13, 1, false⟩, ⟨4893, 4909, 1024, 44, 12, 1, false⟩,
   ⟨4909, 4941, 1024, 44, 14, 1, false⟩, ⟨4941, 4973, 1024, 44, 12, 1, false⟩,
   ⟨4973, 5005, 1024, 44, 11, 1, false⟩, ⟨5005, 5037, 1024, 44, 11, 1, false⟩,
   ⟨5037, 5069, 1024, 44, 11, 1, false⟩, ⟨5069, 5101, 1024, 44, 10, 1, false⟩,
   ⟨5101, 5133, 1024, 44, 10, 1, false⟩, ⟨5133, 5197, 1024, 43, 12, 1, false⟩,
   ⟨5197, 5261, 1024, 43, 11, 1, false⟩, ⟨5261, 5325, 1024, 43, 10, 1, false⟩,
   ⟨5325, 5389, 1024, 43, 10, 1, false⟩, ⟨5389, 5453, 1024, 43, 9, 1, false⟩,
   ⟨5453, 5517, 1024, 43, 9, 1, false⟩, ⟨5517, 5581, 1024, 43, 9, 1, false⟩,
   ⟨5581, 5645, 1024, 43, 9, 1, false⟩, ⟨5645, 5709, 1024, 43, 9, 1, false⟩,
   ⟨5709, 5773, 1024, 43, 8, 1, false⟩, ⟨5773, 5901, 1024, 43, 10, 1, false⟩,
   ⟨5901, 6029, 1024, 43, 9, 1, false⟩, ⟨6029, 6157, 1024, 43, 9, 1, false⟩,
   ⟨6157, 6285, 1024, 42, 8, 1, false⟩, ⟨6285, 6413, 1024, 42, 8, 1, false⟩,
   ⟨6413, 6541, 1024, 42, 8, 1, false⟩, ⟨6541, 6669, 1024, 42, 7, 1, false⟩,
   ⟨6669, 6797, 1024, 42, 7, 1, false⟩, ⟨6797, 6925, 1024, 42, 7, 1, false⟩,
   ⟨6925, 7053, 1024, 42, 7, 1, false⟩, ⟨7053, 7181, 1024, 42, 7, 1, false⟩,
   ⟨7181, 7309, 1024, 41, 6, 1, false⟩, ⟨7309, 7565, 1024, 41, 9, 1, false⟩,
   ⟨7565, 7821, 1024, 41, 8, 1, false⟩, ⟨7821, 8077, 1024, 41, 7, 1, false⟩,
   ⟨8077, 8333, 1024, 41, 7, 1, false⟩, ⟨8333, 8589, 1024, 40, 6, 1, false⟩,
   ⟨8589, 8845, 1024, 40, 6, 1, false⟩, ⟨8845, 9101, 1024, 40, 6, 1, false⟩,
   ⟨9101, 9357, 1024, 40, 6, 1, false⟩, ⟨9357, 9613, 1024, 39, 5, 1, false⟩,
   ⟨9613, 9869, 1024, 39, 5, 1, false⟩, ⟨9869, 10125, 1024, 39, 5, 1, false⟩,
   ⟨10125, 10381, 1024, 39, 5, 1, false⟩, ⟨10381, 10893, 1024, 38, 8, 1, false⟩,
   ⟨10893, 11405, 1024, 38, 7, 1, false⟩, ⟨11405, 11917, 1024, 37, 6, 1, false⟩,
   ⟨11917, 12429, 1024, 37, 5, 1, false⟩, ⟨12429, 12941, 1024, 36, 5, 1, false⟩,
   ⟨12941, 13453, 1024, 36, 5, 1, false⟩, ⟨13453, 13965, 1024, 35, 5, 1, false⟩,
   ⟨13965, 14477, 1024, 35, 5, 1, false⟩, ⟨14477, 14989, 1024, 34, 6, 0, false⟩,
   ⟨14989, 15501, 1024, 34, 5, 0, false⟩, ⟨15501, 16013, 1024, 33, 5, 0, false⟩,
   ⟨16013, 16525, 1024, 33, 5, 0, false⟩, ⟨16525, 17549, 1024, 32, 7, 1, false⟩]
def pcp095_od3_s1_boxes_c1 : List OddFastBox :=
  [⟨17549, 18573, 1024, 31, 6, 1, false⟩, ⟨18573, 19597, 1024, 30, 6, 0, false⟩,
   ⟨19597, 20621, 1024, 29, 5, 0, false⟩, ⟨20621, 21645, 1024, 28, 5, 0, false⟩,
   ⟨21645, 22669, 1024, 27, 5, 0, false⟩, ⟨22669, 23693, 1024, 26, 4, 0, false⟩,
   ⟨23693, 24717, 1024, 25, 4, 0, false⟩, ⟨24717, 25741, 1024, 24, 4, 0, false⟩,
   ⟨25741, 26765, 1024, 23, 4, 0, false⟩, ⟨26765, 27789, 1024, 22, 4, 0, false⟩,
   ⟨27789, 28813, 1024, 21, 4, 0, false⟩, ⟨28813, 30861, 1024, 20, 7, 0, false⟩,
   ⟨30861, 32909, 1024, 18, 5, 0, false⟩, ⟨32909, 34957, 1024, 16, 5, 0, false⟩,
   ⟨34957, 37005, 1024, 14, 5, 0, false⟩, ⟨37005, 39053, 1024, 12, 4, 0, false⟩,
   ⟨39053, 41101, 1024, 10, 4, 0, false⟩, ⟨41101, 43149, 1024, 8, 4, 0, false⟩,
   ⟨43149, 45197, 1024, 6, 4, 0, false⟩, ⟨90394, 94349, 2048, 4, 3, 0, false⟩,
   ⟨94349, 98304, 2048, 2, 2, 0, false⟩]
def pcp095_od3_s1_boxes : List OddFastBox :=
  pcp095_od3_s1_boxes_c0 ++ pcp095_od3_s1_boxes_c1
private theorem pcp095_od3_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp095_pPos pcp095_pNeg pcp095_pPosCol pcp095_pNegCol
      1018 1021 2585 2600 2000 3 48 1 98304 2048
      17549 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp095_pPos pcp095_pNeg pcp095_pPosCol pcp095_pNegCol
      1018 1021 2585 2600 2000 3 48 1 98304 2048
      4847 1024 (pcp095_od3_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp095_od3_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od3_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od3_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od3_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od3_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od3_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od3_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od3_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od3_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od3_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od3_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od3_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od3_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od3_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od3_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od3_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od3_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od3_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od3_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od3_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od3_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od3_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od3_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od3_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od3_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od3_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od3_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od3_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od3_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od3_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od3_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od3_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od3_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od3_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od3_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od3_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od3_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od3_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od3_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od3_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od3_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od3_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od3_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od3_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od3_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od3_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od3_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od3_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od3_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od3_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od3_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od3_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od3_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od3_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od3_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od3_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od3_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od3_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od3_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od3_s1_59 <|
  hr
private theorem pcp095_od3_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp095_pPos pcp095_pNeg pcp095_pPosCol pcp095_pNegCol
      1018 1021 2585 2600 2000 3 48 1 98304 2048
      17549 1024 pcp095_od3_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp095_od3_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od3_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od3_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od3_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od3_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od3_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od3_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od3_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od3_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od3_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od3_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od3_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od3_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od3_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od3_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od3_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od3_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od3_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od3_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od3_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od3_s1_80 <|
  checkOddSegFast_nil (by decide)
theorem pcp095_od3_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp095_pPos pcp095_pNeg pcp095_pPosCol pcp095_pNegCol
      1018 1021 2585 2600 2000 3 48 1 98304 2048
      4847 1024 pcp095_od3_s1_boxes = true :=
  pcp095_od3_s1_ok_s0 <|
  pcp095_od3_s1_ok_last

theorem pcp095_od3_s1 :
    OnRect 1018 1021 2585 2600 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp095_alpha 48 1 3
        4847 1024 98304 2048) :=
  pcp095_oddSeg 3 4847 1024 (by decide) 98304 2048 (by decide)
    pcp095_od3_s1_boxes rfl pcp095_od3_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
