/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP041Core

/-!
# Parent Odd Continuum Chunk 2 for `[64/125,4111/8000]x[133/100,267/200]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp041_od2_s0_0 :
    pcp041_odBoxOk 2
      ⟨24, 25, 8, 45, 15, 1, true⟩ = true := by
  decide +kernel
theorem pcp041_od2_s0_1 :
    pcp041_odBoxOk 2
      ⟨50, 51, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp041_od2_s0_2 :
    pcp041_odBoxOk 2
      ⟨51, 52, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp041_od2_s0_3 :
    pcp041_odBoxOk 2
      ⟨52, 53, 16, 45, 15, 1, true⟩ = true := by
  decide +kernel
theorem pcp041_od2_s0_4 :
    pcp041_odBoxOk 2
      ⟨106, 107, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp041_od2_s0_5 :
    pcp041_odBoxOk 2
      ⟨214, 215, 64, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp041_od2_s0_6 :
    pcp041_odBoxOk 2
      ⟨215, 216, 64, 45, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp041_od2_s0_7 :
    pcp041_odBoxOk 2
      ⟨864, 865, 256, 51, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp041_od2_s0_8 :
    pcp041_odBoxOk 2
      ⟨3460, 3461, 1024, 51, 15, 4, true⟩ = true := by
  decide +kernel
def pcp041_od2_s0_boxes : List OddFastBox :=
  [⟨24, 25, 8, 45, 15, 1, true⟩, ⟨50, 51, 16, 45, 10, 1, true⟩, ⟨51, 52, 16, 45, 11, 1, true⟩,
   ⟨52, 53, 16, 45, 15, 1, true⟩, ⟨106, 107, 32, 45, 12, 1, true⟩,
   ⟨214, 215, 64, 45, 12, 1, true⟩, ⟨215, 216, 64, 45, 14, 1, true⟩,
   ⟨864, 865, 256, 51, 14, 4, true⟩, ⟨3460, 3461, 1024, 51, 15, 4, true⟩]
theorem pcp041_od2_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp041_pPos pcp041_pNeg pcp041_pPosCol pcp041_pNegCol
      4096 4111 10640 10680 8000 2 48 1 3461 1024 24 8 pcp041_od2_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s0_8 <|
  checkOddSegFast_nil (by decide)

theorem pcp041_od2_s0 :
    OnRect 4096 4111 10640 10680 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp041_alpha 48 1 2
        24 8 3461 1024) :=
  pcp041_oddSeg 2 24 8 (by decide) 3461 1024 (by decide)
    pcp041_od2_s0_boxes rfl pcp041_od2_s0_ok

theorem pcp041_od2_s1_0 :
    pcp041_odBoxOk 2
      ⟨4773, 4775, 1024, 50, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_1 :
    pcp041_odBoxOk 2
      ⟨4775, 4779, 1024, 50, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_2 :
    pcp041_odBoxOk 2
      ⟨4779, 4787, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_3 :
    pcp041_odBoxOk 2
      ⟨4787, 4803, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_4 :
    pcp041_odBoxOk 2
      ⟨4803, 4819, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_5 :
    pcp041_odBoxOk 2
      ⟨4819, 4851, 1024, 44, 14, 2, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_6 :
    pcp041_odBoxOk 2
      ⟨4851, 4883, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_7 :
    pcp041_odBoxOk 2
      ⟨4883, 4915, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_8 :
    pcp041_odBoxOk 2
      ⟨4915, 4947, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_9 :
    pcp041_odBoxOk 2
      ⟨4947, 4979, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_10 :
    pcp041_odBoxOk 2
      ⟨4979, 5011, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_11 :
    pcp041_odBoxOk 2
      ⟨5011, 5043, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_12 :
    pcp041_odBoxOk 2
      ⟨5043, 5075, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_13 :
    pcp041_odBoxOk 2
      ⟨5075, 5107, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_14 :
    pcp041_odBoxOk 2
      ⟨5107, 5139, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_15 :
    pcp041_odBoxOk 2
      ⟨5139, 5203, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_16 :
    pcp041_odBoxOk 2
      ⟨5203, 5267, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_17 :
    pcp041_odBoxOk 2
      ⟨5267, 5331, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_18 :
    pcp041_odBoxOk 2
      ⟨5331, 5395, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_19 :
    pcp041_odBoxOk 2
      ⟨5395, 5459, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_20 :
    pcp041_odBoxOk 2
      ⟨5459, 5523, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_21 :
    pcp041_odBoxOk 2
      ⟨5523, 5587, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_22 :
    pcp041_odBoxOk 2
      ⟨5587, 5651, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_23 :
    pcp041_odBoxOk 2
      ⟨5651, 5715, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_24 :
    pcp041_odBoxOk 2
      ⟨5715, 5779, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_25 :
    pcp041_odBoxOk 2
      ⟨5779, 5843, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_26 :
    pcp041_odBoxOk 2
      ⟨5843, 5907, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_27 :
    pcp041_odBoxOk 2
      ⟨5907, 5971, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_28 :
    pcp041_odBoxOk 2
      ⟨5971, 6035, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_29 :
    pcp041_odBoxOk 2
      ⟨6035, 6099, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_30 :
    pcp041_odBoxOk 2
      ⟨6099, 6163, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_31 :
    pcp041_odBoxOk 2
      ⟨6163, 6227, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_32 :
    pcp041_odBoxOk 2
      ⟨6227, 6291, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_33 :
    pcp041_odBoxOk 2
      ⟨6291, 6355, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_34 :
    pcp041_odBoxOk 2
      ⟨6355, 6419, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_35 :
    pcp041_odBoxOk 2
      ⟨6419, 6483, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_36 :
    pcp041_odBoxOk 2
      ⟨6483, 6547, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_37 :
    pcp041_odBoxOk 2
      ⟨6547, 6611, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_38 :
    pcp041_odBoxOk 2
      ⟨6611, 6675, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_39 :
    pcp041_odBoxOk 2
      ⟨6675, 6739, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_40 :
    pcp041_odBoxOk 2
      ⟨6739, 6803, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_41 :
    pcp041_odBoxOk 2
      ⟨6803, 6867, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_42 :
    pcp041_odBoxOk 2
      ⟨6867, 6931, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_43 :
    pcp041_odBoxOk 2
      ⟨6931, 6995, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_44 :
    pcp041_odBoxOk 2
      ⟨6995, 7059, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_45 :
    pcp041_odBoxOk 2
      ⟨7059, 7123, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_46 :
    pcp041_odBoxOk 2
      ⟨7123, 7187, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_47 :
    pcp041_odBoxOk 2
      ⟨7187, 7251, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_48 :
    pcp041_odBoxOk 2
      ⟨7251, 7315, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_49 :
    pcp041_odBoxOk 2
      ⟨7315, 7379, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_50 :
    pcp041_odBoxOk 2
      ⟨7379, 7443, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_51 :
    pcp041_odBoxOk 2
      ⟨7443, 7507, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_52 :
    pcp041_odBoxOk 2
      ⟨7507, 7571, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_53 :
    pcp041_odBoxOk 2
      ⟨7571, 7635, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_54 :
    pcp041_odBoxOk 2
      ⟨7635, 7763, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_55 :
    pcp041_odBoxOk 2
      ⟨7763, 7891, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_56 :
    pcp041_odBoxOk 2
      ⟨7891, 8019, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_57 :
    pcp041_odBoxOk 2
      ⟨8019, 8147, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_58 :
    pcp041_odBoxOk 2
      ⟨8147, 8275, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_59 :
    pcp041_odBoxOk 2
      ⟨8275, 8403, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_60 :
    pcp041_odBoxOk 2
      ⟨8403, 8531, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_61 :
    pcp041_odBoxOk 2
      ⟨8531, 8659, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_62 :
    pcp041_odBoxOk 2
      ⟨8659, 8787, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_63 :
    pcp041_odBoxOk 2
      ⟨8787, 8915, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_64 :
    pcp041_odBoxOk 2
      ⟨8915, 9043, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_65 :
    pcp041_odBoxOk 2
      ⟨9043, 9171, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_66 :
    pcp041_odBoxOk 2
      ⟨9171, 9299, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_67 :
    pcp041_odBoxOk 2
      ⟨9299, 9427, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_68 :
    pcp041_odBoxOk 2
      ⟨9427, 9555, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_69 :
    pcp041_odBoxOk 2
      ⟨9555, 9683, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_70 :
    pcp041_odBoxOk 2
      ⟨9683, 9811, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_71 :
    pcp041_odBoxOk 2
      ⟨9811, 9939, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_72 :
    pcp041_odBoxOk 2
      ⟨9939, 10067, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_73 :
    pcp041_odBoxOk 2
      ⟨10067, 10195, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_74 :
    pcp041_odBoxOk 2
      ⟨10195, 10323, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_75 :
    pcp041_odBoxOk 2
      ⟨10323, 10451, 1024, 38, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_76 :
    pcp041_odBoxOk 2
      ⟨10451, 10707, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_77 :
    pcp041_odBoxOk 2
      ⟨10707, 10963, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_78 :
    pcp041_odBoxOk 2
      ⟨10963, 11219, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_79 :
    pcp041_odBoxOk 2
      ⟨11219, 11475, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_80 :
    pcp041_odBoxOk 2
      ⟨11475, 11731, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_81 :
    pcp041_odBoxOk 2
      ⟨11731, 11987, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_82 :
    pcp041_odBoxOk 2
      ⟨11987, 12243, 1024, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_83 :
    pcp041_odBoxOk 2
      ⟨12243, 12499, 1024, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_84 :
    pcp041_odBoxOk 2
      ⟨12499, 12755, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_85 :
    pcp041_odBoxOk 2
      ⟨12755, 13011, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_86 :
    pcp041_odBoxOk 2
      ⟨13011, 13267, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_87 :
    pcp041_odBoxOk 2
      ⟨13267, 13523, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_88 :
    pcp041_odBoxOk 2
      ⟨13523, 13779, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_89 :
    pcp041_odBoxOk 2
      ⟨13779, 14035, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_90 :
    pcp041_odBoxOk 2
      ⟨14035, 14291, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_91 :
    pcp041_odBoxOk 2
      ⟨14291, 14803, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_92 :
    pcp041_odBoxOk 2
      ⟨14803, 15315, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_93 :
    pcp041_odBoxOk 2
      ⟨15315, 15827, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_94 :
    pcp041_odBoxOk 2
      ⟨15827, 16339, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_95 :
    pcp041_odBoxOk 2
      ⟨16339, 16851, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_96 :
    pcp041_odBoxOk 2
      ⟨16851, 17363, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_97 :
    pcp041_odBoxOk 2
      ⟨17363, 17875, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_98 :
    pcp041_odBoxOk 2
      ⟨17875, 18387, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_99 :
    pcp041_odBoxOk 2
      ⟨18387, 18899, 1024, 31, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_100 :
    pcp041_odBoxOk 2
      ⟨18899, 19411, 1024, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_101 :
    pcp041_odBoxOk 2
      ⟨19411, 19923, 1024, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_102 :
    pcp041_odBoxOk 2
      ⟨19923, 20435, 1024, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_103 :
    pcp041_odBoxOk 2
      ⟨20435, 20947, 1024, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_104 :
    pcp041_odBoxOk 2
      ⟨20947, 21971, 1024, 28, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_105 :
    pcp041_odBoxOk 2
      ⟨21971, 22995, 1024, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_106 :
    pcp041_odBoxOk 2
      ⟨22995, 24019, 1024, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_107 :
    pcp041_odBoxOk 2
      ⟨24019, 25043, 1024, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_108 :
    pcp041_odBoxOk 2
      ⟨25043, 26067, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_109 :
    pcp041_odBoxOk 2
      ⟨26067, 27091, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_110 :
    pcp041_odBoxOk 2
      ⟨27091, 28115, 1024, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_111 :
    pcp041_odBoxOk 2
      ⟨28115, 29139, 1024, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_112 :
    pcp041_odBoxOk 2
      ⟨29139, 30163, 1024, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_113 :
    pcp041_odBoxOk 2
      ⟨30163, 31187, 1024, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_114 :
    pcp041_odBoxOk 2
      ⟨31187, 32211, 1024, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_115 :
    pcp041_odBoxOk 2
      ⟨32211, 33235, 1024, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_116 :
    pcp041_odBoxOk 2
      ⟨33235, 34259, 1024, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_117 :
    pcp041_odBoxOk 2
      ⟨34259, 36307, 1024, 15, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_118 :
    pcp041_odBoxOk 2
      ⟨36307, 38355, 1024, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_119 :
    pcp041_odBoxOk 2
      ⟨38355, 40403, 1024, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_120 :
    pcp041_odBoxOk 2
      ⟨40403, 42451, 1024, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_121 :
    pcp041_odBoxOk 2
      ⟨42451, 44499, 1024, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_122 :
    pcp041_odBoxOk 2
      ⟨44499, 46547, 1024, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od2_s1_123 :
    pcp041_odBoxOk 2
      ⟨46547, 49152, 1024, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp041_od2_s1_boxes_c0 : List OddFastBox :=
  [⟨4773, 4775, 1024, 50, 13, 1, false⟩, ⟨4775, 4779, 1024, 50, 13, 1, false⟩,
   ⟨4779, 4787, 1024, 44, 13, 1, false⟩, ⟨4787, 4803, 1024, 44, 13, 1, false⟩,
   ⟨4803, 4819, 1024, 44, 12, 1, false⟩, ⟨4819, 4851, 1024, 44, 14, 2, false⟩,
   ⟨4851, 4883, 1024, 44, 12, 1, false⟩, ⟨4883, 4915, 1024, 44, 11, 1, false⟩,
   ⟨4915, 4947, 1024, 44, 11, 1, false⟩, ⟨4947, 4979, 1024, 44, 11, 1, false⟩,
   ⟨4979, 5011, 1024, 44, 11, 1, false⟩, ⟨5011, 5043, 1024, 44, 10, 1, false⟩,
   ⟨5043, 5075, 1024, 44, 10, 1, false⟩, ⟨5075, 5107, 1024, 44, 10, 1, false⟩,
   ⟨5107, 5139, 1024, 44, 10, 1, false⟩, ⟨5139, 5203, 1024, 43, 13, 1, false⟩,
   ⟨5203, 5267, 1024, 43, 11, 1, false⟩, ⟨5267, 5331, 1024, 43, 11, 1, false⟩,
   ⟨5331, 5395, 1024, 43, 10, 1, false⟩, ⟨5395, 5459, 1024, 43, 10, 1, false⟩,
   ⟨5459, 5523, 1024, 43, 10, 1, false⟩, ⟨5523, 5587, 1024, 43, 9, 1, false⟩,
   ⟨5587, 5651, 1024, 43, 9, 1, false⟩, ⟨5651, 5715, 1024, 43, 9, 1, false⟩,
   ⟨5715, 5779, 1024, 43, 9, 1, false⟩, ⟨5779, 5843, 1024, 43, 9, 1, false⟩,
   ⟨5843, 5907, 1024, 43, 9, 1, false⟩, ⟨5907, 5971, 1024, 43, 9, 1, false⟩,
   ⟨5971, 6035, 1024, 43, 9, 1, false⟩, ⟨6035, 6099, 1024, 43, 9, 1, false⟩,
   ⟨6099, 6163, 1024, 43, 9, 1, false⟩, ⟨6163, 6227, 1024, 42, 9, 1, false⟩,
   ⟨6227, 6291, 1024, 42, 9, 1, false⟩, ⟨6291, 6355, 1024, 42, 8, 1, false⟩,
   ⟨6355, 6419, 1024, 42, 8, 1, false⟩, ⟨6419, 6483, 1024, 42, 8, 1, false⟩,
   ⟨6483, 6547, 1024, 42, 8, 1, false⟩, ⟨6547, 6611, 1024, 42, 8, 1, false⟩,
   ⟨6611, 6675, 1024, 42, 8, 1, false⟩, ⟨6675, 6739, 1024, 42, 8, 1, false⟩,
   ⟨6739, 6803, 1024, 42, 8, 1, false⟩, ⟨6803, 6867, 1024, 42, 8, 1, false⟩,
   ⟨6867, 6931, 1024, 42, 8, 1, false⟩, ⟨6931, 6995, 1024, 42, 8, 1, false⟩,
   ⟨6995, 7059, 1024, 42, 7, 1, false⟩, ⟨7059, 7123, 1024, 42, 7, 1, false⟩,
   ⟨7123, 7187, 1024, 42, 7, 1, false⟩, ⟨7187, 7251, 1024, 41, 7, 1, false⟩,
   ⟨7251, 7315, 1024, 41, 7, 1, false⟩, ⟨7315, 7379, 1024, 41, 7, 1, false⟩,
   ⟨7379, 7443, 1024, 41, 7, 1, false⟩, ⟨7443, 7507, 1024, 41, 7, 1, false⟩,
   ⟨7507, 7571, 1024, 41, 7, 1, false⟩, ⟨7571, 7635, 1024, 41, 7, 1, false⟩,
   ⟨7635, 7763, 1024, 41, 11, 1, false⟩, ⟨7763, 7891, 1024, 41, 9, 1, false⟩,
   ⟨7891, 8019, 1024, 41, 9, 1, false⟩, ⟨8019, 8147, 1024, 41, 9, 1, false⟩,
   ⟨8147, 8275, 1024, 41, 9, 1, false⟩, ⟨8275, 8403, 1024, 40, 8, 1, false⟩]
def pcp041_od2_s1_boxes_c1 : List OddFastBox :=
  [⟨8403, 8531, 1024, 40, 8, 1, false⟩, ⟨8531, 8659, 1024, 40, 7, 1, false⟩,
   ⟨8659, 8787, 1024, 40, 7, 1, false⟩, ⟨8787, 8915, 1024, 40, 7, 1, false⟩,
   ⟨8915, 9043, 1024, 40, 7, 1, false⟩, ⟨9043, 9171, 1024, 40, 7, 1, false⟩,
   ⟨9171, 9299, 1024, 40, 7, 1, false⟩, ⟨9299, 9427, 1024, 39, 7, 1, false⟩,
   ⟨9427, 9555, 1024, 39, 7, 1, false⟩, ⟨9555, 9683, 1024, 39, 7, 1, false⟩,
   ⟨9683, 9811, 1024, 39, 6, 1, false⟩, ⟨9811, 9939, 1024, 39, 6, 1, false⟩,
   ⟨9939, 10067, 1024, 39, 6, 1, false⟩, ⟨10067, 10195, 1024, 39, 6, 1, false⟩,
   ⟨10195, 10323, 1024, 39, 6, 1, false⟩, ⟨10323, 10451, 1024, 38, 5, 1, false⟩,
   ⟨10451, 10707, 1024, 38, 8, 1, false⟩, ⟨10707, 10963, 1024, 38, 7, 1, false⟩,
   ⟨10963, 11219, 1024, 38, 7, 1, false⟩, ⟨11219, 11475, 1024, 38, 7, 1, false⟩,
   ⟨11475, 11731, 1024, 37, 6, 1, false⟩, ⟨11731, 11987, 1024, 37, 6, 1, false⟩,
   ⟨11987, 12243, 1024, 37, 5, 1, false⟩, ⟨12243, 12499, 1024, 37, 5, 1, false⟩,
   ⟨12499, 12755, 1024, 36, 5, 1, false⟩, ⟨12755, 13011, 1024, 36, 5, 1, false⟩,
   ⟨13011, 13267, 1024, 36, 5, 1, false⟩, ⟨13267, 13523, 1024, 36, 5, 1, false⟩,
   ⟨13523, 13779, 1024, 35, 5, 1, false⟩, ⟨13779, 14035, 1024, 35, 5, 1, false⟩,
   ⟨14035, 14291, 1024, 35, 5, 1, false⟩, ⟨14291, 14803, 1024, 35, 7, 1, false⟩,
   ⟨14803, 15315, 1024, 34, 6, 1, false⟩, ⟨15315, 15827, 1024, 34, 6, 1, false⟩,
   ⟨15827, 16339, 1024, 33, 5, 1, false⟩, ⟨16339, 16851, 1024, 33, 5, 1, false⟩,
   ⟨16851, 17363, 1024, 32, 5, 1, false⟩, ⟨17363, 17875, 1024, 32, 5, 1, false⟩,
   ⟨17875, 18387, 1024, 31, 5, 1, false⟩, ⟨18387, 18899, 1024, 31, 6, 0, false⟩,
   ⟨18899, 19411, 1024, 30, 5, 0, false⟩, ⟨19411, 19923, 1024, 30, 5, 0, false⟩,
   ⟨19923, 20435, 1024, 29, 5, 0, false⟩, ⟨20435, 20947, 1024, 29, 5, 0, false⟩,
   ⟨20947, 21971, 1024, 28, 7, 1, false⟩, ⟨21971, 22995, 1024, 27, 6, 1, false⟩,
   ⟨22995, 24019, 1024, 26, 6, 0, false⟩, ⟨24019, 25043, 1024, 25, 5, 0, false⟩,
   ⟨25043, 26067, 1024, 24, 5, 0, false⟩, ⟨26067, 27091, 1024, 23, 5, 0, false⟩,
   ⟨27091, 28115, 1024, 22, 5, 0, false⟩, ⟨28115, 29139, 1024, 21, 5, 0, false⟩,
   ⟨29139, 30163, 1024, 20, 4, 0, false⟩, ⟨30163, 31187, 1024, 19, 4, 0, false⟩,
   ⟨31187, 32211, 1024, 18, 4, 0, false⟩, ⟨32211, 33235, 1024, 17, 4, 0, false⟩,
   ⟨33235, 34259, 1024, 16, 4, 0, false⟩, ⟨34259, 36307, 1024, 15, 7, 0, false⟩,
   ⟨36307, 38355, 1024, 13, 5, 0, false⟩, ⟨38355, 40403, 1024, 11, 5, 0, false⟩]
def pcp041_od2_s1_boxes_c2 : List OddFastBox :=
  [⟨40403, 42451, 1024, 9, 5, 0, false⟩, ⟨42451, 44499, 1024, 7, 5, 0, false⟩,
   ⟨44499, 46547, 1024, 5, 4, 0, false⟩, ⟨46547, 49152, 1024, 3, 3, 0, false⟩]
def pcp041_od2_s1_boxes : List OddFastBox :=
  pcp041_od2_s1_boxes_c0 ++ pcp041_od2_s1_boxes_c1 ++ pcp041_od2_s1_boxes_c2
private theorem pcp041_od2_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp041_pPos pcp041_pNeg pcp041_pPosCol pcp041_pNegCol
      4096 4111 10640 10680 8000 2 48 1 49152 1024
      8403 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp041_pPos pcp041_pNeg pcp041_pPosCol pcp041_pNegCol
      4096 4111 10640 10680 8000 2 48 1 49152 1024
      4773 1024 (pcp041_od2_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_59 <|
  hr
private theorem pcp041_od2_s1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp041_pPos pcp041_pNeg pcp041_pPosCol pcp041_pNegCol
      4096 4111 10640 10680 8000 2 48 1 49152 1024
      40403 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp041_pPos pcp041_pNeg pcp041_pPosCol pcp041_pNegCol
      4096 4111 10640 10680 8000 2 48 1 49152 1024
      8403 1024 (pcp041_od2_s1_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_119 <|
  hr
private theorem pcp041_od2_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp041_pPos pcp041_pNeg pcp041_pPosCol pcp041_pNegCol
      4096 4111 10640 10680 8000 2 48 1 49152 1024
      40403 1024 pcp041_od2_s1_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_120 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_121 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_122 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od2_s1_123 <|
  checkOddSegFast_nil (by decide)
theorem pcp041_od2_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp041_pPos pcp041_pNeg pcp041_pPosCol pcp041_pNegCol
      4096 4111 10640 10680 8000 2 48 1 49152 1024
      4773 1024 pcp041_od2_s1_boxes = true :=
  pcp041_od2_s1_ok_s0 <|
  pcp041_od2_s1_ok_s1 <|
  pcp041_od2_s1_ok_last

theorem pcp041_od2_s1 :
    OnRect 4096 4111 10640 10680 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp041_alpha 48 1 2
        4773 1024 49152 1024) :=
  pcp041_oddSeg 2 4773 1024 (by decide) 49152 1024 (by decide)
    pcp041_od2_s1_boxes rfl pcp041_od2_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
