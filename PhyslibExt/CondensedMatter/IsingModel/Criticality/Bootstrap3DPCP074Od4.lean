/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP074Core

/-!
# Parent Odd Continuum Chunk 4 for `[517/1000,324/625]x[557/400,697/500]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp074_od4_s0_0 :
    pcp074_odBoxOk 4
      ⟨160, 161, 32, 43, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp074_od4_s0_1 :
    pcp074_odBoxOk 4
      ⟨161, 163, 32, 43, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp074_od4_s0_2 :
    pcp074_odBoxOk 4
      ⟨163, 165, 32, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp074_od4_s0_3 :
    pcp074_odBoxOk 4
      ⟨165, 169, 32, 43, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp074_od4_s0_4 :
    pcp074_odBoxOk 4
      ⟨169, 173, 32, 43, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp074_od4_s0_5 :
    pcp074_odBoxOk 4
      ⟨173, 177, 32, 43, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp074_od4_s0_6 :
    pcp074_odBoxOk 4
      ⟨177, 179, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s0_7 :
    pcp074_odBoxOk 4
      ⟨179, 181, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s0_8 :
    pcp074_odBoxOk 4
      ⟨181, 183, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s0_9 :
    pcp074_odBoxOk 4
      ⟨183, 185, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s0_10 :
    pcp074_odBoxOk 4
      ⟨185, 187, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s0_11 :
    pcp074_odBoxOk 4
      ⟨187, 188, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s0_12 :
    pcp074_odBoxOk 4
      ⟨188, 189, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s0_13 :
    pcp074_odBoxOk 4
      ⟨189, 190, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s0_14 :
    pcp074_odBoxOk 4
      ⟨190, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s0_15 :
    pcp074_odBoxOk 4
      ⟨191, 192, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s0_16 :
    pcp074_odBoxOk 4
      ⟨192, 193, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s0_17 :
    pcp074_odBoxOk 4
      ⟨386, 387, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s0_18 :
    pcp074_odBoxOk 4
      ⟨387, 388, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s0_19 :
    pcp074_odBoxOk 4
      ⟨388, 389, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s0_20 :
    pcp074_odBoxOk 4
      ⟨389, 390, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s0_21 :
    pcp074_odBoxOk 4
      ⟨780, 781, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s0_22 :
    pcp074_odBoxOk 4
      ⟨781, 782, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s0_23 :
    pcp074_odBoxOk 4
      ⟨1564, 1565, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s0_24 :
    pcp074_odBoxOk 4
      ⟨6260, 6261, 1024, 48, 15, 1, false⟩ = true := by
  decide +kernel
def pcp074_od4_s0_boxes : List OddFastBox :=
  [⟨160, 161, 32, 43, 14, 1, true⟩, ⟨161, 163, 32, 43, 11, 1, true⟩,
   ⟨163, 165, 32, 43, 10, 1, true⟩, ⟨165, 169, 32, 43, 13, 1, true⟩,
   ⟨169, 173, 32, 43, 11, 1, true⟩, ⟨173, 177, 32, 43, 12, 1, true⟩,
   ⟨177, 179, 32, 43, 10, 1, false⟩, ⟨179, 181, 32, 43, 10, 1, false⟩,
   ⟨181, 183, 32, 43, 10, 1, false⟩, ⟨183, 185, 32, 43, 11, 1, false⟩,
   ⟨185, 187, 32, 43, 11, 1, false⟩, ⟨187, 188, 32, 43, 10, 1, false⟩,
   ⟨188, 189, 32, 43, 10, 1, false⟩, ⟨189, 190, 32, 43, 11, 1, false⟩,
   ⟨190, 191, 32, 43, 11, 1, false⟩, ⟨191, 192, 32, 43, 11, 1, false⟩,
   ⟨192, 193, 32, 42, 12, 1, false⟩, ⟨386, 387, 64, 42, 11, 1, false⟩,
   ⟨387, 388, 64, 42, 12, 1, false⟩, ⟨388, 389, 64, 42, 13, 1, false⟩,
   ⟨389, 390, 64, 42, 13, 1, false⟩, ⟨780, 781, 128, 42, 13, 1, false⟩,
   ⟨781, 782, 128, 42, 15, 1, false⟩, ⟨1564, 1565, 256, 48, 15, 1, false⟩,
   ⟨6260, 6261, 1024, 48, 15, 1, false⟩]
theorem pcp074_od4_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp074_pPos pcp074_pNeg pcp074_pPosCol pcp074_pNegCol
      5170 5184 13925 13940 10000 4 48 1 6261 1024 160 32 pcp074_od4_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s0_24 <|
  checkOddSegFast_nil (by decide)

theorem pcp074_od4_s0 :
    OnRect 5170 5184 13925 13940 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp074_alpha 48 1 4
        160 32 6261 1024) :=
  pcp074_oddSeg 4 160 32 (by decide) 6261 1024 (by decide)
    pcp074_od4_s0_boxes rfl pcp074_od4_s0_ok

theorem pcp074_od4_s1_0 :
    pcp074_odBoxOk 4
      ⟨6309, 6311, 1024, 48, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s1_1 :
    pcp074_odBoxOk 4
      ⟨6311, 6315, 1024, 48, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s1_2 :
    pcp074_odBoxOk 4
      ⟨6315, 6323, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s1_3 :
    pcp074_odBoxOk 4
      ⟨6323, 6339, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s1_4 :
    pcp074_odBoxOk 4
      ⟨6339, 6355, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s1_5 :
    pcp074_odBoxOk 4
      ⟨6355, 6371, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s1_6 :
    pcp074_odBoxOk 4
      ⟨6371, 6403, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s1_7 :
    pcp074_odBoxOk 4
      ⟨6403, 6435, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s1_8 :
    pcp074_odBoxOk 4
      ⟨6435, 6467, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s1_9 :
    pcp074_odBoxOk 4
      ⟨6467, 6499, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s1_10 :
    pcp074_odBoxOk 4
      ⟨6499, 6531, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s1_11 :
    pcp074_odBoxOk 4
      ⟨6531, 6595, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s1_12 :
    pcp074_odBoxOk 4
      ⟨6595, 6659, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s1_13 :
    pcp074_odBoxOk 4
      ⟨6659, 6723, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s1_14 :
    pcp074_odBoxOk 4
      ⟨6723, 6787, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s1_15 :
    pcp074_odBoxOk 4
      ⟨6787, 6851, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s1_16 :
    pcp074_odBoxOk 4
      ⟨6851, 6915, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s1_17 :
    pcp074_odBoxOk 4
      ⟨6915, 6979, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s1_18 :
    pcp074_odBoxOk 4
      ⟨6979, 7107, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s1_19 :
    pcp074_odBoxOk 4
      ⟨7107, 7235, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s1_20 :
    pcp074_odBoxOk 4
      ⟨7235, 7363, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s1_21 :
    pcp074_odBoxOk 4
      ⟨7363, 7491, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s1_22 :
    pcp074_odBoxOk 4
      ⟨7491, 7619, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s1_23 :
    pcp074_odBoxOk 4
      ⟨7619, 7747, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s1_24 :
    pcp074_odBoxOk 4
      ⟨7747, 7875, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s1_25 :
    pcp074_odBoxOk 4
      ⟨7875, 8003, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s1_26 :
    pcp074_odBoxOk 4
      ⟨8003, 8131, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s1_27 :
    pcp074_odBoxOk 4
      ⟨8131, 8259, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s1_28 :
    pcp074_odBoxOk 4
      ⟨8259, 8387, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s1_29 :
    pcp074_odBoxOk 4
      ⟨8387, 8515, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s1_30 :
    pcp074_odBoxOk 4
      ⟨8515, 8643, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s1_31 :
    pcp074_odBoxOk 4
      ⟨8643, 8771, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s1_32 :
    pcp074_odBoxOk 4
      ⟨8771, 8899, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s1_33 :
    pcp074_odBoxOk 4
      ⟨8899, 9027, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s1_34 :
    pcp074_odBoxOk 4
      ⟨9027, 9155, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s1_35 :
    pcp074_odBoxOk 4
      ⟨9155, 9283, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s1_36 :
    pcp074_odBoxOk 4
      ⟨9283, 9411, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s1_37 :
    pcp074_odBoxOk 4
      ⟨9411, 9539, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s1_38 :
    pcp074_odBoxOk 4
      ⟨9539, 9667, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s1_39 :
    pcp074_odBoxOk 4
      ⟨9667, 9795, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s1_40 :
    pcp074_odBoxOk 4
      ⟨9795, 9923, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s1_41 :
    pcp074_odBoxOk 4
      ⟨9923, 10051, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s1_42 :
    pcp074_odBoxOk 4
      ⟨10051, 10179, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s1_43 :
    pcp074_odBoxOk 4
      ⟨10179, 10307, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s1_44 :
    pcp074_odBoxOk 4
      ⟨10307, 10371, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s1_45 :
    pcp074_odBoxOk 4
      ⟨10371, 10435, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s1_46 :
    pcp074_odBoxOk 4
      ⟨10435, 10499, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s1_47 :
    pcp074_odBoxOk 4
      ⟨10499, 10563, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s1_48 :
    pcp074_odBoxOk 4
      ⟨10563, 10627, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s1_49 :
    pcp074_odBoxOk 4
      ⟨10627, 10691, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s1_50 :
    pcp074_odBoxOk 4
      ⟨10691, 10755, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s1_51 :
    pcp074_odBoxOk 4
      ⟨10755, 10819, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s1_52 :
    pcp074_odBoxOk 4
      ⟨10819, 10883, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s1_53 :
    pcp074_odBoxOk 4
      ⟨10883, 10947, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s1_54 :
    pcp074_odBoxOk 4
      ⟨10947, 11011, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s1_55 :
    pcp074_odBoxOk 4
      ⟨11011, 11075, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s1_56 :
    pcp074_odBoxOk 4
      ⟨11075, 11139, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s1_57 :
    pcp074_odBoxOk 4
      ⟨11139, 11203, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s1_58 :
    pcp074_odBoxOk 4
      ⟨11203, 11267, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s1_59 :
    pcp074_odBoxOk 4
      ⟨11267, 11331, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s1_60 :
    pcp074_odBoxOk 4
      ⟨11331, 11395, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s1_61 :
    pcp074_odBoxOk 4
      ⟨11395, 11459, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s1_62 :
    pcp074_odBoxOk 4
      ⟨11459, 11523, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s1_63 :
    pcp074_odBoxOk 4
      ⟨11523, 11587, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s1_64 :
    pcp074_odBoxOk 4
      ⟨11587, 11651, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s1_65 :
    pcp074_odBoxOk 4
      ⟨11651, 11715, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s1_66 :
    pcp074_odBoxOk 4
      ⟨11715, 11843, 1024, 37, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s1_67 :
    pcp074_odBoxOk 4
      ⟨11843, 11971, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s1_68 :
    pcp074_odBoxOk 4
      ⟨11971, 12099, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s1_69 :
    pcp074_odBoxOk 4
      ⟨12099, 12227, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s1_70 :
    pcp074_odBoxOk 4
      ⟨12227, 12355, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s1_71 :
    pcp074_odBoxOk 4
      ⟨12355, 12483, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s1_72 :
    pcp074_odBoxOk 4
      ⟨12483, 12611, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s1_73 :
    pcp074_odBoxOk 4
      ⟨12611, 12739, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s1_74 :
    pcp074_odBoxOk 4
      ⟨12739, 12867, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s1_75 :
    pcp074_odBoxOk 4
      ⟨12867, 13123, 1024, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s1_76 :
    pcp074_odBoxOk 4
      ⟨13123, 13379, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s1_77 :
    pcp074_odBoxOk 4
      ⟨13379, 13635, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s1_78 :
    pcp074_odBoxOk 4
      ⟨13635, 13891, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s1_79 :
    pcp074_odBoxOk 4
      ⟨13891, 14147, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s1_80 :
    pcp074_odBoxOk 4
      ⟨14147, 14403, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s1_81 :
    pcp074_odBoxOk 4
      ⟨14403, 14659, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s1_82 :
    pcp074_odBoxOk 4
      ⟨14659, 14915, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s1_83 :
    pcp074_odBoxOk 4
      ⟨14915, 15171, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s1_84 :
    pcp074_odBoxOk 4
      ⟨15171, 15427, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s1_85 :
    pcp074_odBoxOk 4
      ⟨15427, 15939, 1024, 33, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s1_86 :
    pcp074_odBoxOk 4
      ⟨15939, 16451, 1024, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s1_87 :
    pcp074_odBoxOk 4
      ⟨16451, 16963, 1024, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s1_88 :
    pcp074_odBoxOk 4
      ⟨16963, 17475, 1024, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s1_89 :
    pcp074_odBoxOk 4
      ⟨17475, 17987, 1024, 31, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s1_90 :
    pcp074_odBoxOk 4
      ⟨17987, 18499, 1024, 31, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s1_91 :
    pcp074_odBoxOk 4
      ⟨18499, 19011, 1024, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s1_92 :
    pcp074_odBoxOk 4
      ⟨19011, 19523, 1024, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s1_93 :
    pcp074_odBoxOk 4
      ⟨19523, 20035, 1024, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s1_94 :
    pcp074_odBoxOk 4
      ⟨20035, 20547, 1024, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s1_95 :
    pcp074_odBoxOk 4
      ⟨20547, 21059, 1024, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s1_96 :
    pcp074_odBoxOk 4
      ⟨21059, 21571, 1024, 28, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s1_97 :
    pcp074_odBoxOk 4
      ⟨21571, 22595, 1024, 27, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s1_98 :
    pcp074_odBoxOk 4
      ⟨22595, 23619, 1024, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s1_99 :
    pcp074_odBoxOk 4
      ⟨23619, 24643, 1024, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s1_100 :
    pcp074_odBoxOk 4
      ⟨24643, 25667, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s1_101 :
    pcp074_odBoxOk 4
      ⟨25667, 26691, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s1_102 :
    pcp074_odBoxOk 4
      ⟨26691, 27715, 1024, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s1_103 :
    pcp074_odBoxOk 4
      ⟨27715, 28739, 1024, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s1_104 :
    pcp074_odBoxOk 4
      ⟨28739, 29763, 1024, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s1_105 :
    pcp074_odBoxOk 4
      ⟨29763, 30787, 1024, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s1_106 :
    pcp074_odBoxOk 4
      ⟨30787, 31811, 1024, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s1_107 :
    pcp074_odBoxOk 4
      ⟨31811, 32835, 1024, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s1_108 :
    pcp074_odBoxOk 4
      ⟨32835, 33859, 1024, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s1_109 :
    pcp074_odBoxOk 4
      ⟨33859, 34883, 1024, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s1_110 :
    pcp074_odBoxOk 4
      ⟨34883, 36931, 1024, 14, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s1_111 :
    pcp074_odBoxOk 4
      ⟨36931, 38979, 1024, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s1_112 :
    pcp074_odBoxOk 4
      ⟨38979, 41027, 1024, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s1_113 :
    pcp074_odBoxOk 4
      ⟨41027, 43075, 1024, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s1_114 :
    pcp074_odBoxOk 4
      ⟨43075, 45123, 1024, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s1_115 :
    pcp074_odBoxOk 4
      ⟨90246, 94275, 2048, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od4_s1_116 :
    pcp074_odBoxOk 4
      ⟨94275, 98304, 2048, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp074_od4_s1_boxes_c0 : List OddFastBox :=
  [⟨6309, 6311, 1024, 48, 13, 1, false⟩, ⟨6311, 6315, 1024, 48, 13, 1, false⟩,
   ⟨6315, 6323, 1024, 42, 13, 1, false⟩, ⟨6323, 6339, 1024, 42, 13, 1, false⟩,
   ⟨6339, 6355, 1024, 42, 12, 1, false⟩, ⟨6355, 6371, 1024, 42, 12, 1, false⟩,
   ⟨6371, 6403, 1024, 42, 13, 1, false⟩, ⟨6403, 6435, 1024, 42, 11, 1, false⟩,
   ⟨6435, 6467, 1024, 42, 11, 1, false⟩, ⟨6467, 6499, 1024, 42, 10, 1, false⟩,
   ⟨6499, 6531, 1024, 42, 10, 1, false⟩, ⟨6531, 6595, 1024, 42, 11, 1, false⟩,
   ⟨6595, 6659, 1024, 42, 10, 1, false⟩, ⟨6659, 6723, 1024, 42, 10, 1, false⟩,
   ⟨6723, 6787, 1024, 42, 9, 1, false⟩, ⟨6787, 6851, 1024, 42, 9, 1, false⟩,
   ⟨6851, 6915, 1024, 42, 9, 1, false⟩, ⟨6915, 6979, 1024, 42, 9, 1, false⟩,
   ⟨6979, 7107, 1024, 42, 11, 1, false⟩, ⟨7107, 7235, 1024, 42, 9, 1, false⟩,
   ⟨7235, 7363, 1024, 41, 9, 1, false⟩, ⟨7363, 7491, 1024, 41, 9, 1, false⟩,
   ⟨7491, 7619, 1024, 41, 8, 1, false⟩, ⟨7619, 7747, 1024, 41, 8, 1, false⟩,
   ⟨7747, 7875, 1024, 41, 8, 1, false⟩, ⟨7875, 8003, 1024, 41, 8, 1, false⟩,
   ⟨8003, 8131, 1024, 41, 8, 1, false⟩, ⟨8131, 8259, 1024, 41, 7, 1, false⟩,
   ⟨8259, 8387, 1024, 40, 7, 1, false⟩, ⟨8387, 8515, 1024, 40, 7, 1, false⟩,
   ⟨8515, 8643, 1024, 40, 7, 1, false⟩, ⟨8643, 8771, 1024, 40, 7, 1, false⟩,
   ⟨8771, 8899, 1024, 40, 7, 1, false⟩, ⟨8899, 9027, 1024, 40, 7, 1, false⟩,
   ⟨9027, 9155, 1024, 40, 7, 1, false⟩, ⟨9155, 9283, 1024, 40, 7, 1, false⟩,
   ⟨9283, 9411, 1024, 39, 7, 1, false⟩, ⟨9411, 9539, 1024, 39, 8, 1, false⟩,
   ⟨9539, 9667, 1024, 39, 8, 1, false⟩, ⟨9667, 9795, 1024, 39, 8, 1, false⟩,
   ⟨9795, 9923, 1024, 39, 8, 1, false⟩, ⟨9923, 10051, 1024, 39, 8, 1, false⟩,
   ⟨10051, 10179, 1024, 39, 9, 1, false⟩, ⟨10179, 10307, 1024, 39, 9, 1, false⟩,
   ⟨10307, 10371, 1024, 38, 7, 1, false⟩, ⟨10371, 10435, 1024, 38, 8, 1, false⟩,
   ⟨10435, 10499, 1024, 38, 8, 1, false⟩, ⟨10499, 10563, 1024, 38, 8, 1, false⟩,
   ⟨10563, 10627, 1024, 38, 8, 1, false⟩, ⟨10627, 10691, 1024, 38, 8, 1, false⟩,
   ⟨10691, 10755, 1024, 38, 9, 1, false⟩, ⟨10755, 10819, 1024, 38, 9, 1, false⟩,
   ⟨10819, 10883, 1024, 38, 9, 1, false⟩, ⟨10883, 10947, 1024, 38, 9, 1, false⟩,
   ⟨10947, 11011, 1024, 38, 9, 1, false⟩, ⟨11011, 11075, 1024, 38, 9, 1, false⟩,
   ⟨11075, 11139, 1024, 38, 9, 1, false⟩, ⟨11139, 11203, 1024, 38, 9, 1, false⟩,
   ⟨11203, 11267, 1024, 38, 9, 1, false⟩, ⟨11267, 11331, 1024, 37, 9, 1, false⟩]
def pcp074_od4_s1_boxes_c1 : List OddFastBox :=
  [⟨11331, 11395, 1024, 37, 9, 1, false⟩, ⟨11395, 11459, 1024, 37, 9, 1, false⟩,
   ⟨11459, 11523, 1024, 37, 8, 1, false⟩, ⟨11523, 11587, 1024, 37, 8, 1, false⟩,
   ⟨11587, 11651, 1024, 37, 8, 1, false⟩, ⟨11651, 11715, 1024, 37, 7, 1, false⟩,
   ⟨11715, 11843, 1024, 37, 10, 1, false⟩, ⟨11843, 11971, 1024, 37, 9, 1, false⟩,
   ⟨11971, 12099, 1024, 37, 8, 1, false⟩, ⟨12099, 12227, 1024, 37, 7, 1, false⟩,
   ⟨12227, 12355, 1024, 37, 7, 1, false⟩, ⟨12355, 12483, 1024, 36, 7, 1, false⟩,
   ⟨12483, 12611, 1024, 36, 7, 1, false⟩, ⟨12611, 12739, 1024, 36, 6, 1, false⟩,
   ⟨12739, 12867, 1024, 36, 6, 1, false⟩, ⟨12867, 13123, 1024, 36, 9, 1, false⟩,
   ⟨13123, 13379, 1024, 36, 7, 1, false⟩, ⟨13379, 13635, 1024, 35, 7, 1, false⟩,
   ⟨13635, 13891, 1024, 35, 6, 1, false⟩, ⟨13891, 14147, 1024, 35, 6, 1, false⟩,
   ⟨14147, 14403, 1024, 35, 6, 1, false⟩, ⟨14403, 14659, 1024, 34, 5, 1, false⟩,
   ⟨14659, 14915, 1024, 34, 5, 1, false⟩, ⟨14915, 15171, 1024, 34, 5, 1, false⟩,
   ⟨15171, 15427, 1024, 34, 5, 1, false⟩, ⟨15427, 15939, 1024, 33, 8, 1, false⟩,
   ⟨15939, 16451, 1024, 33, 7, 1, false⟩, ⟨16451, 16963, 1024, 32, 6, 1, false⟩,
   ⟨16963, 17475, 1024, 32, 6, 1, false⟩, ⟨17475, 17987, 1024, 31, 7, 0, false⟩,
   ⟨17987, 18499, 1024, 31, 6, 0, false⟩, ⟨18499, 19011, 1024, 30, 5, 0, false⟩,
   ⟨19011, 19523, 1024, 30, 5, 0, false⟩, ⟨19523, 20035, 1024, 29, 5, 0, false⟩,
   ⟨20035, 20547, 1024, 29, 5, 0, false⟩, ⟨20547, 21059, 1024, 28, 5, 0, false⟩,
   ⟨21059, 21571, 1024, 28, 4, 0, false⟩, ⟨21571, 22595, 1024, 27, 7, 1, false⟩,
   ⟨22595, 23619, 1024, 26, 6, 0, false⟩, ⟨23619, 24643, 1024, 25, 5, 0, false⟩,
   ⟨24643, 25667, 1024, 24, 5, 0, false⟩, ⟨25667, 26691, 1024, 23, 5, 0, false⟩,
   ⟨26691, 27715, 1024, 22, 5, 0, false⟩, ⟨27715, 28739, 1024, 21, 5, 0, false⟩,
   ⟨28739, 29763, 1024, 20, 5, 0, false⟩, ⟨29763, 30787, 1024, 19, 4, 0, false⟩,
   ⟨30787, 31811, 1024, 18, 4, 0, false⟩, ⟨31811, 32835, 1024, 17, 4, 0, false⟩,
   ⟨32835, 33859, 1024, 16, 4, 0, false⟩, ⟨33859, 34883, 1024, 15, 4, 0, false⟩,
   ⟨34883, 36931, 1024, 14, 7, 0, false⟩, ⟨36931, 38979, 1024, 12, 6, 0, false⟩,
   ⟨38979, 41027, 1024, 10, 5, 0, false⟩, ⟨41027, 43075, 1024, 8, 5, 0, false⟩,
   ⟨43075, 45123, 1024, 6, 5, 0, false⟩, ⟨90246, 94275, 2048, 4, 4, 0, false⟩,
   ⟨94275, 98304, 2048, 2, 2, 0, false⟩]
def pcp074_od4_s1_boxes : List OddFastBox :=
  pcp074_od4_s1_boxes_c0 ++ pcp074_od4_s1_boxes_c1
private theorem pcp074_od4_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp074_pPos pcp074_pNeg pcp074_pPosCol pcp074_pNegCol
      5170 5184 13925 13940 10000 4 48 1 98304 2048
      11331 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp074_pPos pcp074_pNeg pcp074_pPosCol pcp074_pNegCol
      5170 5184 13925 13940 10000 4 48 1 98304 2048
      6309 1024 (pcp074_od4_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_59 <|
  hr
private theorem pcp074_od4_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp074_pPos pcp074_pNeg pcp074_pPosCol pcp074_pNegCol
      5170 5184 13925 13940 10000 4 48 1 98304 2048
      11331 1024 pcp074_od4_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od4_s1_116 <|
  checkOddSegFast_nil (by decide)
theorem pcp074_od4_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp074_pPos pcp074_pNeg pcp074_pPosCol pcp074_pNegCol
      5170 5184 13925 13940 10000 4 48 1 98304 2048
      6309 1024 pcp074_od4_s1_boxes = true :=
  pcp074_od4_s1_ok_s0 <|
  pcp074_od4_s1_ok_last

theorem pcp074_od4_s1 :
    OnRect 5170 5184 13925 13940 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp074_alpha 48 1 4
        6309 1024 98304 2048) :=
  pcp074_oddSeg 4 6309 1024 (by decide) 98304 2048 (by decide)
    pcp074_od4_s1_boxes rfl pcp074_od4_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
