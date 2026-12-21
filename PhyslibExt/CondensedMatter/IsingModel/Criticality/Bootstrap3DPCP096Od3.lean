/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP096Core

/-!
# Parent Odd Continuum Chunk 3 for `[509/1000,1021/2000]x[523/400,527/400]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp096_od3_s0_0 :
    pcp096_odBoxOk 3
      ⟨128, 129, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp096_od3_s0_1 :
    pcp096_odBoxOk 3
      ⟨129, 130, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp096_od3_s0_2 :
    pcp096_odBoxOk 3
      ⟨130, 131, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp096_od3_s0_3 :
    pcp096_odBoxOk 3
      ⟨131, 132, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp096_od3_s0_4 :
    pcp096_odBoxOk 3
      ⟨132, 133, 32, 44, 17, 1, true⟩ = true := by
  decide +kernel
theorem pcp096_od3_s0_5 :
    pcp096_odBoxOk 3
      ⟨266, 267, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp096_od3_s0_6 :
    pcp096_odBoxOk 3
      ⟨267, 268, 64, 44, 16, 1, true⟩ = true := by
  decide +kernel
theorem pcp096_od3_s0_7 :
    pcp096_odBoxOk 3
      ⟨268, 269, 64, 44, 16, 4, true⟩ = true := by
  decide +kernel
theorem pcp096_od3_s0_8 :
    pcp096_odBoxOk 3
      ⟨1076, 1077, 256, 50, 22, 4, true⟩ = true := by
  decide +kernel
theorem pcp096_od3_s0_9 :
    pcp096_odBoxOk 3
      ⟨4308, 4309, 1024, 50, 17, 5, true⟩ = true := by
  decide +kernel
def pcp096_od3_s0_boxes : List OddFastBox :=
  [⟨128, 129, 32, 44, 13, 1, true⟩, ⟨129, 130, 32, 44, 13, 1, true⟩,
   ⟨130, 131, 32, 44, 13, 1, true⟩, ⟨131, 132, 32, 44, 13, 1, true⟩,
   ⟨132, 133, 32, 44, 17, 1, true⟩, ⟨266, 267, 64, 44, 14, 1, true⟩,
   ⟨267, 268, 64, 44, 16, 1, true⟩, ⟨268, 269, 64, 44, 16, 4, true⟩,
   ⟨1076, 1077, 256, 50, 22, 4, true⟩, ⟨4308, 4309, 1024, 50, 17, 5, true⟩]
theorem pcp096_od3_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp096_pPos pcp096_pNeg pcp096_pPosCol pcp096_pNegCol
      1018 1021 2615 2635 2000 3 48 1 4309 1024 128 32 pcp096_od3_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp096_od3_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od3_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od3_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od3_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od3_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od3_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od3_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od3_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od3_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od3_s0_9 <|
  checkOddSegFast_nil (by decide)

theorem pcp096_od3_s0 :
    OnRect 1018 1021 2615 2635 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp096_alpha 48 1 3
        128 32 4309 1024) :=
  pcp096_oddSeg 3 128 32 (by decide) 4309 1024 (by decide)
    pcp096_od3_s0_boxes rfl pcp096_od3_s0_ok

theorem pcp096_od3_s1_0 :
    pcp096_odBoxOk 3
      ⟨5061, 5063, 1024, 50, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od3_s1_1 :
    pcp096_odBoxOk 3
      ⟨5063, 5067, 1024, 50, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od3_s1_2 :
    pcp096_odBoxOk 3
      ⟨5067, 5075, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od3_s1_3 :
    pcp096_odBoxOk 3
      ⟨5075, 5091, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od3_s1_4 :
    pcp096_odBoxOk 3
      ⟨5091, 5123, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od3_s1_5 :
    pcp096_odBoxOk 3
      ⟨5123, 5155, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od3_s1_6 :
    pcp096_odBoxOk 3
      ⟨5155, 5187, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od3_s1_7 :
    pcp096_odBoxOk 3
      ⟨5187, 5219, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od3_s1_8 :
    pcp096_odBoxOk 3
      ⟨5219, 5251, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od3_s1_9 :
    pcp096_odBoxOk 3
      ⟨5251, 5315, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od3_s1_10 :
    pcp096_odBoxOk 3
      ⟨5315, 5379, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od3_s1_11 :
    pcp096_odBoxOk 3
      ⟨5379, 5443, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od3_s1_12 :
    pcp096_odBoxOk 3
      ⟨5443, 5507, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od3_s1_13 :
    pcp096_odBoxOk 3
      ⟨5507, 5571, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od3_s1_14 :
    pcp096_odBoxOk 3
      ⟨5571, 5635, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od3_s1_15 :
    pcp096_odBoxOk 3
      ⟨5635, 5699, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od3_s1_16 :
    pcp096_odBoxOk 3
      ⟨5699, 5763, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od3_s1_17 :
    pcp096_odBoxOk 3
      ⟨5763, 5827, 1024, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od3_s1_18 :
    pcp096_odBoxOk 3
      ⟨5827, 5955, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od3_s1_19 :
    pcp096_odBoxOk 3
      ⟨5955, 6083, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od3_s1_20 :
    pcp096_odBoxOk 3
      ⟨6083, 6211, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od3_s1_21 :
    pcp096_odBoxOk 3
      ⟨6211, 6339, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od3_s1_22 :
    pcp096_odBoxOk 3
      ⟨6339, 6467, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od3_s1_23 :
    pcp096_odBoxOk 3
      ⟨6467, 6595, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od3_s1_24 :
    pcp096_odBoxOk 3
      ⟨6595, 6723, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od3_s1_25 :
    pcp096_odBoxOk 3
      ⟨6723, 6851, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od3_s1_26 :
    pcp096_odBoxOk 3
      ⟨6851, 6979, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od3_s1_27 :
    pcp096_odBoxOk 3
      ⟨6979, 7107, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od3_s1_28 :
    pcp096_odBoxOk 3
      ⟨7107, 7235, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od3_s1_29 :
    pcp096_odBoxOk 3
      ⟨7235, 7363, 1024, 41, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od3_s1_30 :
    pcp096_odBoxOk 3
      ⟨7363, 7619, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od3_s1_31 :
    pcp096_odBoxOk 3
      ⟨7619, 7875, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od3_s1_32 :
    pcp096_odBoxOk 3
      ⟨7875, 8131, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od3_s1_33 :
    pcp096_odBoxOk 3
      ⟨8131, 8387, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od3_s1_34 :
    pcp096_odBoxOk 3
      ⟨8387, 8643, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od3_s1_35 :
    pcp096_odBoxOk 3
      ⟨8643, 8899, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od3_s1_36 :
    pcp096_odBoxOk 3
      ⟨8899, 9155, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od3_s1_37 :
    pcp096_odBoxOk 3
      ⟨9155, 9411, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od3_s1_38 :
    pcp096_odBoxOk 3
      ⟨9411, 9667, 1024, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od3_s1_39 :
    pcp096_odBoxOk 3
      ⟨9667, 9923, 1024, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od3_s1_40 :
    pcp096_odBoxOk 3
      ⟨9923, 10179, 1024, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od3_s1_41 :
    pcp096_odBoxOk 3
      ⟨10179, 10435, 1024, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od3_s1_42 :
    pcp096_odBoxOk 3
      ⟨10435, 10947, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od3_s1_43 :
    pcp096_odBoxOk 3
      ⟨10947, 11459, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od3_s1_44 :
    pcp096_odBoxOk 3
      ⟨11459, 11971, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od3_s1_45 :
    pcp096_odBoxOk 3
      ⟨11971, 12483, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od3_s1_46 :
    pcp096_odBoxOk 3
      ⟨12483, 12995, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od3_s1_47 :
    pcp096_odBoxOk 3
      ⟨12995, 13507, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od3_s1_48 :
    pcp096_odBoxOk 3
      ⟨13507, 14019, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od3_s1_49 :
    pcp096_odBoxOk 3
      ⟨14019, 14531, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od3_s1_50 :
    pcp096_odBoxOk 3
      ⟨14531, 15043, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od3_s1_51 :
    pcp096_odBoxOk 3
      ⟨15043, 15555, 1024, 34, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od3_s1_52 :
    pcp096_odBoxOk 3
      ⟨15555, 16067, 1024, 33, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp096_od3_s1_53 :
    pcp096_odBoxOk 3
      ⟨16067, 16579, 1024, 33, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp096_od3_s1_54 :
    pcp096_odBoxOk 3
      ⟨16579, 17603, 1024, 32, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od3_s1_55 :
    pcp096_odBoxOk 3
      ⟨17603, 18627, 1024, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od3_s1_56 :
    pcp096_odBoxOk 3
      ⟨18627, 19651, 1024, 30, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp096_od3_s1_57 :
    pcp096_odBoxOk 3
      ⟨19651, 20675, 1024, 29, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp096_od3_s1_58 :
    pcp096_odBoxOk 3
      ⟨20675, 21699, 1024, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp096_od3_s1_59 :
    pcp096_odBoxOk 3
      ⟨21699, 22723, 1024, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp096_od3_s1_60 :
    pcp096_odBoxOk 3
      ⟨22723, 23747, 1024, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp096_od3_s1_61 :
    pcp096_odBoxOk 3
      ⟨23747, 24771, 1024, 25, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp096_od3_s1_62 :
    pcp096_odBoxOk 3
      ⟨24771, 25795, 1024, 24, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp096_od3_s1_63 :
    pcp096_odBoxOk 3
      ⟨25795, 26819, 1024, 23, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp096_od3_s1_64 :
    pcp096_odBoxOk 3
      ⟨26819, 27843, 1024, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp096_od3_s1_65 :
    pcp096_odBoxOk 3
      ⟨27843, 28867, 1024, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp096_od3_s1_66 :
    pcp096_odBoxOk 3
      ⟨28867, 30915, 1024, 20, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp096_od3_s1_67 :
    pcp096_odBoxOk 3
      ⟨30915, 32963, 1024, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp096_od3_s1_68 :
    pcp096_odBoxOk 3
      ⟨32963, 35011, 1024, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp096_od3_s1_69 :
    pcp096_odBoxOk 3
      ⟨35011, 37059, 1024, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp096_od3_s1_70 :
    pcp096_odBoxOk 3
      ⟨37059, 39107, 1024, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp096_od3_s1_71 :
    pcp096_odBoxOk 3
      ⟨39107, 41155, 1024, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp096_od3_s1_72 :
    pcp096_odBoxOk 3
      ⟨41155, 43203, 1024, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp096_od3_s1_73 :
    pcp096_odBoxOk 3
      ⟨43203, 45251, 1024, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp096_od3_s1_74 :
    pcp096_odBoxOk 3
      ⟨90502, 94403, 2048, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp096_od3_s1_75 :
    pcp096_odBoxOk 3
      ⟨94403, 98304, 2048, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp096_od3_s1_boxes : List OddFastBox :=
  [⟨5061, 5063, 1024, 50, 13, 1, false⟩, ⟨5063, 5067, 1024, 50, 12, 1, false⟩,
   ⟨5067, 5075, 1024, 44, 12, 1, false⟩, ⟨5075, 5091, 1024, 44, 12, 1, false⟩,
   ⟨5091, 5123, 1024, 44, 13, 1, false⟩, ⟨5123, 5155, 1024, 43, 12, 1, false⟩,
   ⟨5155, 5187, 1024, 43, 11, 1, false⟩, ⟨5187, 5219, 1024, 43, 11, 1, false⟩,
   ⟨5219, 5251, 1024, 43, 10, 1, false⟩, ⟨5251, 5315, 1024, 43, 12, 1, false⟩,
   ⟨5315, 5379, 1024, 43, 11, 1, false⟩, ⟨5379, 5443, 1024, 43, 10, 1, false⟩,
   ⟨5443, 5507, 1024, 43, 10, 1, false⟩, ⟨5507, 5571, 1024, 43, 9, 1, false⟩,
   ⟨5571, 5635, 1024, 43, 9, 1, false⟩, ⟨5635, 5699, 1024, 43, 9, 1, false⟩,
   ⟨5699, 5763, 1024, 43, 9, 1, false⟩, ⟨5763, 5827, 1024, 43, 8, 1, false⟩,
   ⟨5827, 5955, 1024, 43, 11, 1, false⟩, ⟨5955, 6083, 1024, 43, 9, 1, false⟩,
   ⟨6083, 6211, 1024, 43, 9, 1, false⟩, ⟨6211, 6339, 1024, 42, 8, 1, false⟩,
   ⟨6339, 6467, 1024, 42, 8, 1, false⟩, ⟨6467, 6595, 1024, 42, 8, 1, false⟩,
   ⟨6595, 6723, 1024, 42, 7, 1, false⟩, ⟨6723, 6851, 1024, 42, 7, 1, false⟩,
   ⟨6851, 6979, 1024, 42, 7, 1, false⟩, ⟨6979, 7107, 1024, 42, 7, 1, false⟩,
   ⟨7107, 7235, 1024, 42, 7, 1, false⟩, ⟨7235, 7363, 1024, 41, 6, 1, false⟩,
   ⟨7363, 7619, 1024, 41, 9, 1, false⟩, ⟨7619, 7875, 1024, 41, 8, 1, false⟩,
   ⟨7875, 8131, 1024, 41, 7, 1, false⟩, ⟨8131, 8387, 1024, 41, 7, 1, false⟩,
   ⟨8387, 8643, 1024, 40, 6, 1, false⟩, ⟨8643, 8899, 1024, 40, 6, 1, false⟩,
   ⟨8899, 9155, 1024, 40, 6, 1, false⟩, ⟨9155, 9411, 1024, 40, 6, 1, false⟩,
   ⟨9411, 9667, 1024, 39, 5, 1, false⟩, ⟨9667, 9923, 1024, 39, 5, 1, false⟩,
   ⟨9923, 10179, 1024, 39, 5, 1, false⟩, ⟨10179, 10435, 1024, 39, 5, 1, false⟩,
   ⟨10435, 10947, 1024, 38, 8, 1, false⟩, ⟨10947, 11459, 1024, 38, 7, 1, false⟩,
   ⟨11459, 11971, 1024, 37, 6, 1, false⟩, ⟨11971, 12483, 1024, 37, 6, 1, false⟩,
   ⟨12483, 12995, 1024, 36, 5, 1, false⟩, ⟨12995, 13507, 1024, 36, 5, 1, false⟩,
   ⟨13507, 14019, 1024, 35, 5, 1, false⟩, ⟨14019, 14531, 1024, 35, 5, 1, false⟩,
   ⟨14531, 15043, 1024, 34, 5, 1, false⟩, ⟨15043, 15555, 1024, 34, 4, 1, false⟩,
   ⟨15555, 16067, 1024, 33, 6, 0, false⟩, ⟨16067, 16579, 1024, 33, 5, 0, false⟩,
   ⟨16579, 17603, 1024, 32, 7, 1, false⟩, ⟨17603, 18627, 1024, 31, 6, 1, false⟩,
   ⟨18627, 19651, 1024, 30, 8, 0, false⟩, ⟨19651, 20675, 1024, 29, 6, 0, false⟩,
   ⟨20675, 21699, 1024, 28, 5, 0, false⟩, ⟨21699, 22723, 1024, 27, 5, 0, false⟩,
   ⟨22723, 23747, 1024, 26, 5, 0, false⟩, ⟨23747, 24771, 1024, 25, 4, 0, false⟩,
   ⟨24771, 25795, 1024, 24, 4, 0, false⟩, ⟨25795, 26819, 1024, 23, 4, 0, false⟩,
   ⟨26819, 27843, 1024, 22, 4, 0, false⟩, ⟨27843, 28867, 1024, 21, 4, 0, false⟩,
   ⟨28867, 30915, 1024, 20, 7, 0, false⟩, ⟨30915, 32963, 1024, 18, 5, 0, false⟩,
   ⟨32963, 35011, 1024, 16, 5, 0, false⟩, ⟨35011, 37059, 1024, 14, 5, 0, false⟩,
   ⟨37059, 39107, 1024, 12, 5, 0, false⟩, ⟨39107, 41155, 1024, 10, 4, 0, false⟩,
   ⟨41155, 43203, 1024, 8, 4, 0, false⟩, ⟨43203, 45251, 1024, 6, 4, 0, false⟩,
   ⟨90502, 94403, 2048, 4, 3, 0, false⟩, ⟨94403, 98304, 2048, 2, 2, 0, false⟩]
theorem pcp096_od3_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp096_pPos pcp096_pNeg pcp096_pPosCol pcp096_pNegCol
      1018 1021 2615 2635 2000 3 48 1 98304 2048 5061 1024 pcp096_od3_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp096_od3_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od3_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od3_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od3_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od3_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od3_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od3_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od3_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od3_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od3_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od3_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od3_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od3_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od3_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od3_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od3_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od3_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od3_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od3_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od3_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od3_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od3_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od3_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od3_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od3_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od3_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od3_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od3_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od3_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od3_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od3_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od3_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od3_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od3_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od3_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od3_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od3_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od3_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od3_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od3_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od3_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od3_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od3_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od3_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od3_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od3_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od3_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od3_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od3_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od3_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od3_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od3_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od3_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od3_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od3_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od3_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od3_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od3_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od3_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od3_s1_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od3_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od3_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od3_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od3_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od3_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od3_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od3_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od3_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od3_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od3_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od3_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od3_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od3_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od3_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od3_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od3_s1_75 <|
  checkOddSegFast_nil (by decide)

theorem pcp096_od3_s1 :
    OnRect 1018 1021 2615 2635 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp096_alpha 48 1 3
        5061 1024 98304 2048) :=
  pcp096_oddSeg 3 5061 1024 (by decide) 98304 2048 (by decide)
    pcp096_od3_s1_boxes rfl pcp096_od3_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
