/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP076Core

/-!
# Parent Odd Continuum Chunk 4 for `[1021/2000,64/125]x[511/400,103/80]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp076_od4_s0_0 :
    pcp076_odBoxOk 4
      ⟨40, 41, 8, 43, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp076_od4_s0_1 :
    pcp076_odBoxOk 4
      ⟨41, 42, 8, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp076_od4_s0_2 :
    pcp076_odBoxOk 4
      ⟨42, 43, 8, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp076_od4_s0_3 :
    pcp076_odBoxOk 4
      ⟨43, 44, 8, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp076_od4_s0_4 :
    pcp076_odBoxOk 4
      ⟨88, 89, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od4_s0_5 :
    pcp076_odBoxOk 4
      ⟨89, 90, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od4_s0_6 :
    pcp076_odBoxOk 4
      ⟨90, 91, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od4_s0_7 :
    pcp076_odBoxOk 4
      ⟨91, 92, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od4_s0_8 :
    pcp076_odBoxOk 4
      ⟨92, 93, 16, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od4_s0_9 :
    pcp076_odBoxOk 4
      ⟨186, 187, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od4_s0_10 :
    pcp076_odBoxOk 4
      ⟨187, 188, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od4_s0_11 :
    pcp076_odBoxOk 4
      ⟨188, 189, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od4_s0_12 :
    pcp076_odBoxOk 4
      ⟨378, 379, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od4_s0_13 :
    pcp076_odBoxOk 4
      ⟨1516, 1517, 256, 49, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od4_s0_14 :
    pcp076_odBoxOk 4
      ⟨6068, 6069, 1024, 49, 15, 1, false⟩ = true := by
  decide +kernel
def pcp076_od4_s0_boxes : List OddFastBox :=
  [⟨40, 41, 8, 43, 11, 1, true⟩, ⟨41, 42, 8, 43, 10, 1, true⟩, ⟨42, 43, 8, 43, 9, 1, true⟩,
   ⟨43, 44, 8, 43, 10, 1, true⟩, ⟨88, 89, 16, 43, 9, 1, false⟩, ⟨89, 90, 16, 43, 9, 1, false⟩,
   ⟨90, 91, 16, 43, 10, 1, false⟩, ⟨91, 92, 16, 43, 10, 1, false⟩, ⟨92, 93, 16, 43, 12, 1, false⟩,
   ⟨186, 187, 32, 43, 10, 1, false⟩, ⟨187, 188, 32, 43, 11, 1, false⟩,
   ⟨188, 189, 32, 43, 13, 1, false⟩, ⟨378, 379, 64, 43, 13, 1, false⟩,
   ⟨1516, 1517, 256, 49, 14, 1, false⟩, ⟨6068, 6069, 1024, 49, 15, 1, false⟩]
theorem pcp076_od4_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp076_pPos pcp076_pNeg pcp076_pPosCol pcp076_pNegCol
      1021 1024 2555 2575 2000 4 48 1 6069 1024 40 8 pcp076_od4_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp076_od4_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od4_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od4_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od4_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od4_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od4_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od4_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od4_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od4_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od4_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od4_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od4_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od4_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od4_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od4_s0_14 <|
  checkOddSegFast_nil (by decide)

theorem pcp076_od4_s0 :
    OnRect 1021 1024 2555 2575 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp076_alpha 48 1 4
        40 8 6069 1024) :=
  pcp076_oddSeg 4 40 8 (by decide) 6069 1024 (by decide)
    pcp076_od4_s0_boxes rfl pcp076_od4_s0_ok

theorem pcp076_od4_s1_0 :
    pcp076_odBoxOk 4
      ⟨6325, 6327, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od4_s1_1 :
    pcp076_odBoxOk 4
      ⟨6327, 6331, 1024, 48, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od4_s1_2 :
    pcp076_odBoxOk 4
      ⟨6331, 6339, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od4_s1_3 :
    pcp076_odBoxOk 4
      ⟨6339, 6355, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od4_s1_4 :
    pcp076_odBoxOk 4
      ⟨6355, 6387, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od4_s1_5 :
    pcp076_odBoxOk 4
      ⟨6387, 6419, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od4_s1_6 :
    pcp076_odBoxOk 4
      ⟨6419, 6483, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od4_s1_7 :
    pcp076_odBoxOk 4
      ⟨6483, 6547, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od4_s1_8 :
    pcp076_odBoxOk 4
      ⟨6547, 6611, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od4_s1_9 :
    pcp076_odBoxOk 4
      ⟨6611, 6675, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od4_s1_10 :
    pcp076_odBoxOk 4
      ⟨6675, 6739, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od4_s1_11 :
    pcp076_odBoxOk 4
      ⟨6739, 6867, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od4_s1_12 :
    pcp076_odBoxOk 4
      ⟨6867, 6995, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od4_s1_13 :
    pcp076_odBoxOk 4
      ⟨6995, 7123, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od4_s1_14 :
    pcp076_odBoxOk 4
      ⟨7123, 7251, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od4_s1_15 :
    pcp076_odBoxOk 4
      ⟨7251, 7379, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od4_s1_16 :
    pcp076_odBoxOk 4
      ⟨7379, 7507, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od4_s1_17 :
    pcp076_odBoxOk 4
      ⟨7507, 7635, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od4_s1_18 :
    pcp076_odBoxOk 4
      ⟨7635, 7763, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od4_s1_19 :
    pcp076_odBoxOk 4
      ⟨7763, 7891, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od4_s1_20 :
    pcp076_odBoxOk 4
      ⟨7891, 8019, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od4_s1_21 :
    pcp076_odBoxOk 4
      ⟨8019, 8147, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od4_s1_22 :
    pcp076_odBoxOk 4
      ⟨8147, 8275, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od4_s1_23 :
    pcp076_odBoxOk 4
      ⟨8275, 8531, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od4_s1_24 :
    pcp076_odBoxOk 4
      ⟨8531, 8787, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od4_s1_25 :
    pcp076_odBoxOk 4
      ⟨8787, 9043, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od4_s1_26 :
    pcp076_odBoxOk 4
      ⟨9043, 9299, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od4_s1_27 :
    pcp076_odBoxOk 4
      ⟨9299, 9555, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od4_s1_28 :
    pcp076_odBoxOk 4
      ⟨9555, 9811, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od4_s1_29 :
    pcp076_odBoxOk 4
      ⟨9811, 10067, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od4_s1_30 :
    pcp076_odBoxOk 4
      ⟨10067, 10323, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od4_s1_31 :
    pcp076_odBoxOk 4
      ⟨10323, 10579, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od4_s1_32 :
    pcp076_odBoxOk 4
      ⟨10579, 10835, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od4_s1_33 :
    pcp076_odBoxOk 4
      ⟨10835, 11091, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od4_s1_34 :
    pcp076_odBoxOk 4
      ⟨11091, 11347, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od4_s1_35 :
    pcp076_odBoxOk 4
      ⟨11347, 11603, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od4_s1_36 :
    pcp076_odBoxOk 4
      ⟨11603, 11859, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od4_s1_37 :
    pcp076_odBoxOk 4
      ⟨11859, 12115, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od4_s1_38 :
    pcp076_odBoxOk 4
      ⟨12115, 12371, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od4_s1_39 :
    pcp076_odBoxOk 4
      ⟨12371, 12627, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od4_s1_40 :
    pcp076_odBoxOk 4
      ⟨12627, 12883, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od4_s1_41 :
    pcp076_odBoxOk 4
      ⟨12883, 13139, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od4_s1_42 :
    pcp076_odBoxOk 4
      ⟨13139, 13395, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od4_s1_43 :
    pcp076_odBoxOk 4
      ⟨13395, 13651, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od4_s1_44 :
    pcp076_odBoxOk 4
      ⟨13651, 14163, 1024, 35, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od4_s1_45 :
    pcp076_odBoxOk 4
      ⟨14163, 14675, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od4_s1_46 :
    pcp076_odBoxOk 4
      ⟨14675, 15187, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od4_s1_47 :
    pcp076_odBoxOk 4
      ⟨15187, 15699, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od4_s1_48 :
    pcp076_odBoxOk 4
      ⟨15699, 16211, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od4_s1_49 :
    pcp076_odBoxOk 4
      ⟨16211, 16723, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od4_s1_50 :
    pcp076_odBoxOk 4
      ⟨16723, 17235, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od4_s1_51 :
    pcp076_odBoxOk 4
      ⟨17235, 17747, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od4_s1_52 :
    pcp076_odBoxOk 4
      ⟨17747, 18259, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od4_s1_53 :
    pcp076_odBoxOk 4
      ⟨18259, 18771, 1024, 31, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od4_s1_54 :
    pcp076_odBoxOk 4
      ⟨18771, 19795, 1024, 30, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od4_s1_55 :
    pcp076_odBoxOk 4
      ⟨19795, 20819, 1024, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od4_s1_56 :
    pcp076_odBoxOk 4
      ⟨20819, 21843, 1024, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od4_s1_57 :
    pcp076_odBoxOk 4
      ⟨21843, 22867, 1024, 27, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp076_od4_s1_58 :
    pcp076_odBoxOk 4
      ⟨22867, 23891, 1024, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp076_od4_s1_59 :
    pcp076_odBoxOk 4
      ⟨23891, 24915, 1024, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp076_od4_s1_60 :
    pcp076_odBoxOk 4
      ⟨24915, 25939, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp076_od4_s1_61 :
    pcp076_odBoxOk 4
      ⟨25939, 26963, 1024, 23, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp076_od4_s1_62 :
    pcp076_odBoxOk 4
      ⟨26963, 27987, 1024, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp076_od4_s1_63 :
    pcp076_odBoxOk 4
      ⟨27987, 30035, 1024, 21, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od4_s1_64 :
    pcp076_odBoxOk 4
      ⟨30035, 32083, 1024, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp076_od4_s1_65 :
    pcp076_odBoxOk 4
      ⟨32083, 34131, 1024, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp076_od4_s1_66 :
    pcp076_odBoxOk 4
      ⟨34131, 36179, 1024, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp076_od4_s1_67 :
    pcp076_odBoxOk 4
      ⟨36179, 38227, 1024, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp076_od4_s1_68 :
    pcp076_odBoxOk 4
      ⟨38227, 40275, 1024, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp076_od4_s1_69 :
    pcp076_odBoxOk 4
      ⟨40275, 42323, 1024, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp076_od4_s1_70 :
    pcp076_odBoxOk 4
      ⟨42323, 44371, 1024, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp076_od4_s1_71 :
    pcp076_odBoxOk 4
      ⟨44371, 46419, 1024, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp076_od4_s1_72 :
    pcp076_odBoxOk 4
      ⟨46419, 49152, 1024, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp076_od4_s1_boxes : List OddFastBox :=
  [⟨6325, 6327, 1024, 48, 14, 1, false⟩, ⟨6327, 6331, 1024, 48, 13, 1, false⟩,
   ⟨6331, 6339, 1024, 42, 12, 1, false⟩, ⟨6339, 6355, 1024, 42, 12, 1, false⟩,
   ⟨6355, 6387, 1024, 42, 12, 1, false⟩, ⟨6387, 6419, 1024, 42, 10, 1, false⟩,
   ⟨6419, 6483, 1024, 42, 13, 1, false⟩, ⟨6483, 6547, 1024, 42, 10, 1, false⟩,
   ⟨6547, 6611, 1024, 42, 9, 1, false⟩, ⟨6611, 6675, 1024, 42, 9, 1, false⟩,
   ⟨6675, 6739, 1024, 42, 8, 1, false⟩, ⟨6739, 6867, 1024, 42, 12, 1, false⟩,
   ⟨6867, 6995, 1024, 42, 9, 1, false⟩, ⟨6995, 7123, 1024, 42, 8, 1, false⟩,
   ⟨7123, 7251, 1024, 42, 8, 1, false⟩, ⟨7251, 7379, 1024, 41, 8, 1, false⟩,
   ⟨7379, 7507, 1024, 41, 7, 1, false⟩, ⟨7507, 7635, 1024, 41, 7, 1, false⟩,
   ⟨7635, 7763, 1024, 41, 7, 1, false⟩, ⟨7763, 7891, 1024, 41, 7, 1, false⟩,
   ⟨7891, 8019, 1024, 41, 7, 1, false⟩, ⟨8019, 8147, 1024, 41, 7, 1, false⟩,
   ⟨8147, 8275, 1024, 41, 7, 1, false⟩, ⟨8275, 8531, 1024, 40, 9, 1, false⟩,
   ⟨8531, 8787, 1024, 40, 8, 1, false⟩, ⟨8787, 9043, 1024, 40, 8, 1, false⟩,
   ⟨9043, 9299, 1024, 40, 7, 1, false⟩, ⟨9299, 9555, 1024, 39, 7, 1, false⟩,
   ⟨9555, 9811, 1024, 39, 7, 1, false⟩, ⟨9811, 10067, 1024, 39, 7, 1, false⟩,
   ⟨10067, 10323, 1024, 39, 7, 1, false⟩, ⟨10323, 10579, 1024, 38, 7, 1, false⟩,
   ⟨10579, 10835, 1024, 38, 7, 1, false⟩, ⟨10835, 11091, 1024, 38, 7, 1, false⟩,
   ⟨11091, 11347, 1024, 38, 7, 1, false⟩, ⟨11347, 11603, 1024, 37, 6, 1, false⟩,
   ⟨11603, 11859, 1024, 37, 6, 1, false⟩, ⟨11859, 12115, 1024, 37, 6, 1, false⟩,
   ⟨12115, 12371, 1024, 37, 6, 1, false⟩, ⟨12371, 12627, 1024, 36, 6, 1, false⟩,
   ⟨12627, 12883, 1024, 36, 5, 1, false⟩, ⟨12883, 13139, 1024, 36, 5, 1, false⟩,
   ⟨13139, 13395, 1024, 36, 5, 1, false⟩, ⟨13395, 13651, 1024, 35, 5, 1, false⟩,
   ⟨13651, 14163, 1024, 35, 8, 1, false⟩, ⟨14163, 14675, 1024, 35, 7, 1, false⟩,
   ⟨14675, 15187, 1024, 34, 6, 1, false⟩, ⟨15187, 15699, 1024, 34, 6, 1, false⟩,
   ⟨15699, 16211, 1024, 33, 5, 1, false⟩, ⟨16211, 16723, 1024, 33, 5, 1, false⟩,
   ⟨16723, 17235, 1024, 32, 5, 1, false⟩, ⟨17235, 17747, 1024, 32, 5, 1, false⟩,
   ⟨17747, 18259, 1024, 31, 5, 1, false⟩, ⟨18259, 18771, 1024, 31, 4, 1, false⟩,
   ⟨18771, 19795, 1024, 30, 7, 1, false⟩, ⟨19795, 20819, 1024, 29, 6, 1, false⟩,
   ⟨20819, 21843, 1024, 28, 5, 1, false⟩, ⟨21843, 22867, 1024, 27, 6, 0, false⟩,
   ⟨22867, 23891, 1024, 26, 5, 0, false⟩, ⟨23891, 24915, 1024, 25, 5, 0, false⟩,
   ⟨24915, 25939, 1024, 24, 5, 0, false⟩, ⟨25939, 26963, 1024, 23, 4, 0, false⟩,
   ⟨26963, 27987, 1024, 22, 4, 0, false⟩, ⟨27987, 30035, 1024, 21, 6, 1, false⟩,
   ⟨30035, 32083, 1024, 19, 6, 0, false⟩, ⟨32083, 34131, 1024, 17, 5, 0, false⟩,
   ⟨34131, 36179, 1024, 15, 5, 0, false⟩, ⟨36179, 38227, 1024, 13, 5, 0, false⟩,
   ⟨38227, 40275, 1024, 11, 4, 0, false⟩, ⟨40275, 42323, 1024, 9, 4, 0, false⟩,
   ⟨42323, 44371, 1024, 7, 4, 0, false⟩, ⟨44371, 46419, 1024, 5, 4, 0, false⟩,
   ⟨46419, 49152, 1024, 3, 3, 0, false⟩]
theorem pcp076_od4_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp076_pPos pcp076_pNeg pcp076_pPosCol pcp076_pNegCol
      1021 1024 2555 2575 2000 4 48 1 49152 1024 6325 1024 pcp076_od4_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp076_od4_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od4_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od4_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od4_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od4_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od4_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od4_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od4_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od4_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od4_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od4_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od4_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od4_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od4_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od4_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od4_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od4_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od4_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od4_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od4_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od4_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od4_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od4_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od4_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od4_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od4_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od4_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od4_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od4_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od4_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od4_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od4_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od4_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od4_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od4_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od4_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od4_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od4_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od4_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od4_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od4_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od4_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od4_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od4_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od4_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od4_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od4_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od4_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od4_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od4_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od4_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od4_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od4_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od4_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od4_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od4_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od4_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od4_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od4_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od4_s1_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od4_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od4_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od4_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od4_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od4_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od4_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od4_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od4_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od4_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od4_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od4_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od4_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od4_s1_72 <|
  checkOddSegFast_nil (by decide)

theorem pcp076_od4_s1 :
    OnRect 1021 1024 2555 2575 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp076_alpha 48 1 4
        6325 1024 49152 1024) :=
  pcp076_oddSeg 4 6325 1024 (by decide) 49152 1024 (by decide)
    pcp076_od4_s1_boxes rfl pcp076_od4_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
