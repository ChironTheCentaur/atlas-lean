/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP014Core

/-!
# Parent Odd Continuum Chunk 5 for `[103/200,517/1000]x[129/100,13/10]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp014_od5_s0_0 :
    pcp014_odBoxOk 5
      ⟨96, 97, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp014_od5_s0_1 :
    pcp014_odBoxOk 5
      ⟨97, 98, 16, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp014_od5_s0_2 :
    pcp014_odBoxOk 5
      ⟨196, 197, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp014_od5_s0_3 :
    pcp014_odBoxOk 5
      ⟨197, 198, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp014_od5_s0_4 :
    pcp014_odBoxOk 5
      ⟨198, 199, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp014_od5_s0_5 :
    pcp014_odBoxOk 5
      ⟨398, 399, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp014_od5_s0_6 :
    pcp014_odBoxOk 5
      ⟨798, 799, 128, 42, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp014_od5_s0_7 :
    pcp014_odBoxOk 5
      ⟨1598, 1599, 256, 48, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp014_od5_s0_8 :
    pcp014_odBoxOk 5
      ⟨6396, 6397, 1024, 48, 14, 4, true⟩ = true := by
  decide +kernel
def pcp014_od5_s0_boxes : List OddFastBox :=
  [⟨96, 97, 16, 42, 10, 1, true⟩, ⟨97, 98, 16, 42, 12, 1, true⟩, ⟨196, 197, 32, 42, 10, 1, true⟩,
   ⟨197, 198, 32, 42, 11, 1, true⟩, ⟨198, 199, 32, 42, 12, 1, true⟩,
   ⟨398, 399, 64, 42, 12, 1, true⟩, ⟨798, 799, 128, 42, 13, 1, true⟩,
   ⟨1598, 1599, 256, 48, 13, 4, true⟩, ⟨6396, 6397, 1024, 48, 14, 4, true⟩]
theorem pcp014_od5_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp014_pPos pcp014_pNeg pcp014_pPosCol pcp014_pNegCol
      515 517 1290 1300 1000 5 48 1 6397 1024 96 16 pcp014_od5_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp014_od5_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od5_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od5_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od5_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od5_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od5_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od5_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od5_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od5_s0_8 <|
  checkOddSegFast_nil (by decide)

theorem pcp014_od5_s0 :
    OnRect 515 517 1290 1300 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp014_alpha 48 1 5
        96 16 6397 1024) :=
  pcp014_oddSeg 5 96 16 (by decide) 6397 1024 (by decide)
    pcp014_od5_s0_boxes rfl pcp014_od5_s0_ok

theorem pcp014_od5_s1_0 :
    pcp014_odBoxOk 5
      ⟨7597, 7599, 1024, 47, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od5_s1_1 :
    pcp014_odBoxOk 5
      ⟨7599, 7603, 1024, 47, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od5_s1_2 :
    pcp014_odBoxOk 5
      ⟨7603, 7611, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od5_s1_3 :
    pcp014_odBoxOk 5
      ⟨7611, 7627, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od5_s1_4 :
    pcp014_odBoxOk 5
      ⟨7627, 7643, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od5_s1_5 :
    pcp014_odBoxOk 5
      ⟨7643, 7675, 1024, 41, 13, 2, false⟩ = true := by
  decide +kernel
theorem pcp014_od5_s1_6 :
    pcp014_odBoxOk 5
      ⟨7675, 7707, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od5_s1_7 :
    pcp014_odBoxOk 5
      ⟨7707, 7739, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od5_s1_8 :
    pcp014_odBoxOk 5
      ⟨7739, 7771, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od5_s1_9 :
    pcp014_odBoxOk 5
      ⟨7771, 7803, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od5_s1_10 :
    pcp014_odBoxOk 5
      ⟨7803, 7835, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od5_s1_11 :
    pcp014_odBoxOk 5
      ⟨7835, 7867, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od5_s1_12 :
    pcp014_odBoxOk 5
      ⟨7867, 7899, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od5_s1_13 :
    pcp014_odBoxOk 5
      ⟨7899, 7963, 1024, 41, 13, 2, false⟩ = true := by
  decide +kernel
theorem pcp014_od5_s1_14 :
    pcp014_odBoxOk 5
      ⟨7963, 8027, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od5_s1_15 :
    pcp014_odBoxOk 5
      ⟨8027, 8091, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od5_s1_16 :
    pcp014_odBoxOk 5
      ⟨8091, 8155, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od5_s1_17 :
    pcp014_odBoxOk 5
      ⟨8155, 8219, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od5_s1_18 :
    pcp014_odBoxOk 5
      ⟨8219, 8283, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od5_s1_19 :
    pcp014_odBoxOk 5
      ⟨8283, 8347, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od5_s1_20 :
    pcp014_odBoxOk 5
      ⟨8347, 8411, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od5_s1_21 :
    pcp014_odBoxOk 5
      ⟨8411, 8475, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od5_s1_22 :
    pcp014_odBoxOk 5
      ⟨8475, 8539, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od5_s1_23 :
    pcp014_odBoxOk 5
      ⟨8539, 8603, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od5_s1_24 :
    pcp014_odBoxOk 5
      ⟨8603, 8667, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od5_s1_25 :
    pcp014_odBoxOk 5
      ⟨8667, 8731, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od5_s1_26 :
    pcp014_odBoxOk 5
      ⟨8731, 8795, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od5_s1_27 :
    pcp014_odBoxOk 5
      ⟨8795, 8859, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od5_s1_28 :
    pcp014_odBoxOk 5
      ⟨8859, 8987, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od5_s1_29 :
    pcp014_odBoxOk 5
      ⟨8987, 9115, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od5_s1_30 :
    pcp014_odBoxOk 5
      ⟨9115, 9243, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od5_s1_31 :
    pcp014_odBoxOk 5
      ⟨9243, 9371, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od5_s1_32 :
    pcp014_odBoxOk 5
      ⟨9371, 9499, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od5_s1_33 :
    pcp014_odBoxOk 5
      ⟨9499, 9627, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od5_s1_34 :
    pcp014_odBoxOk 5
      ⟨9627, 9755, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od5_s1_35 :
    pcp014_odBoxOk 5
      ⟨9755, 9883, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od5_s1_36 :
    pcp014_odBoxOk 5
      ⟨9883, 10011, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od5_s1_37 :
    pcp014_odBoxOk 5
      ⟨10011, 10139, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od5_s1_38 :
    pcp014_odBoxOk 5
      ⟨10139, 10267, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od5_s1_39 :
    pcp014_odBoxOk 5
      ⟨10267, 10395, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od5_s1_40 :
    pcp014_odBoxOk 5
      ⟨10395, 10523, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od5_s1_41 :
    pcp014_odBoxOk 5
      ⟨10523, 10651, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od5_s1_42 :
    pcp014_odBoxOk 5
      ⟨10651, 10779, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od5_s1_43 :
    pcp014_odBoxOk 5
      ⟨10779, 10907, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od5_s1_44 :
    pcp014_odBoxOk 5
      ⟨10907, 11163, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od5_s1_45 :
    pcp014_odBoxOk 5
      ⟨11163, 11419, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od5_s1_46 :
    pcp014_odBoxOk 5
      ⟨11419, 11675, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od5_s1_47 :
    pcp014_odBoxOk 5
      ⟨11675, 11931, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od5_s1_48 :
    pcp014_odBoxOk 5
      ⟨11931, 12187, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od5_s1_49 :
    pcp014_odBoxOk 5
      ⟨12187, 12443, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od5_s1_50 :
    pcp014_odBoxOk 5
      ⟨12443, 12699, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od5_s1_51 :
    pcp014_odBoxOk 5
      ⟨12699, 12955, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od5_s1_52 :
    pcp014_odBoxOk 5
      ⟨12955, 13211, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od5_s1_53 :
    pcp014_odBoxOk 5
      ⟨13211, 13467, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od5_s1_54 :
    pcp014_odBoxOk 5
      ⟨13467, 13723, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od5_s1_55 :
    pcp014_odBoxOk 5
      ⟨13723, 13979, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od5_s1_56 :
    pcp014_odBoxOk 5
      ⟨13979, 14235, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od5_s1_57 :
    pcp014_odBoxOk 5
      ⟨14235, 14747, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od5_s1_58 :
    pcp014_odBoxOk 5
      ⟨14747, 15259, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od5_s1_59 :
    pcp014_odBoxOk 5
      ⟨15259, 15771, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od5_s1_60 :
    pcp014_odBoxOk 5
      ⟨15771, 16283, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od5_s1_61 :
    pcp014_odBoxOk 5
      ⟨16283, 16795, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od5_s1_62 :
    pcp014_odBoxOk 5
      ⟨16795, 17307, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od5_s1_63 :
    pcp014_odBoxOk 5
      ⟨17307, 17819, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od5_s1_64 :
    pcp014_odBoxOk 5
      ⟨17819, 18331, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od5_s1_65 :
    pcp014_odBoxOk 5
      ⟨18331, 18843, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od5_s1_66 :
    pcp014_odBoxOk 5
      ⟨18843, 19355, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od5_s1_67 :
    pcp014_odBoxOk 5
      ⟨19355, 20379, 1024, 30, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od5_s1_68 :
    pcp014_odBoxOk 5
      ⟨20379, 21403, 1024, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od5_s1_69 :
    pcp014_odBoxOk 5
      ⟨21403, 22427, 1024, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od5_s1_70 :
    pcp014_odBoxOk 5
      ⟨22427, 23451, 1024, 27, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od5_s1_71 :
    pcp014_odBoxOk 5
      ⟨23451, 24475, 1024, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od5_s1_72 :
    pcp014_odBoxOk 5
      ⟨24475, 25499, 1024, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od5_s1_73 :
    pcp014_odBoxOk 5
      ⟨25499, 26523, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od5_s1_74 :
    pcp014_odBoxOk 5
      ⟨26523, 27547, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od5_s1_75 :
    pcp014_odBoxOk 5
      ⟨27547, 28571, 1024, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od5_s1_76 :
    pcp014_odBoxOk 5
      ⟨28571, 29595, 1024, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od5_s1_77 :
    pcp014_odBoxOk 5
      ⟨29595, 31643, 1024, 20, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od5_s1_78 :
    pcp014_odBoxOk 5
      ⟨31643, 33691, 1024, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od5_s1_79 :
    pcp014_odBoxOk 5
      ⟨33691, 35739, 1024, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od5_s1_80 :
    pcp014_odBoxOk 5
      ⟨35739, 37787, 1024, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od5_s1_81 :
    pcp014_odBoxOk 5
      ⟨37787, 39835, 1024, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od5_s1_82 :
    pcp014_odBoxOk 5
      ⟨39835, 41883, 1024, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od5_s1_83 :
    pcp014_odBoxOk 5
      ⟨41883, 43931, 1024, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od5_s1_84 :
    pcp014_odBoxOk 5
      ⟨43931, 45979, 1024, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od5_s1_85 :
    pcp014_odBoxOk 5
      ⟨45979, 49152, 1024, 4, 4, 0, false⟩ = true := by
  decide +kernel
def pcp014_od5_s1_boxes_c0 : List OddFastBox :=
  [⟨7597, 7599, 1024, 47, 13, 1, false⟩, ⟨7599, 7603, 1024, 47, 13, 1, false⟩,
   ⟨7603, 7611, 1024, 41, 12, 1, false⟩, ⟨7611, 7627, 1024, 41, 13, 1, false⟩,
   ⟨7627, 7643, 1024, 41, 12, 1, false⟩, ⟨7643, 7675, 1024, 41, 13, 2, false⟩,
   ⟨7675, 7707, 1024, 41, 12, 1, false⟩, ⟨7707, 7739, 1024, 41, 11, 1, false⟩,
   ⟨7739, 7771, 1024, 41, 10, 1, false⟩, ⟨7771, 7803, 1024, 41, 10, 1, false⟩,
   ⟨7803, 7835, 1024, 41, 10, 1, false⟩, ⟨7835, 7867, 1024, 41, 10, 1, false⟩,
   ⟨7867, 7899, 1024, 41, 10, 1, false⟩, ⟨7899, 7963, 1024, 41, 13, 2, false⟩,
   ⟨7963, 8027, 1024, 41, 11, 1, false⟩, ⟨8027, 8091, 1024, 41, 10, 1, false⟩,
   ⟨8091, 8155, 1024, 41, 10, 1, false⟩, ⟨8155, 8219, 1024, 41, 9, 1, false⟩,
   ⟨8219, 8283, 1024, 40, 9, 1, false⟩, ⟨8283, 8347, 1024, 40, 9, 1, false⟩,
   ⟨8347, 8411, 1024, 40, 9, 1, false⟩, ⟨8411, 8475, 1024, 40, 8, 1, false⟩,
   ⟨8475, 8539, 1024, 40, 8, 1, false⟩, ⟨8539, 8603, 1024, 40, 8, 1, false⟩,
   ⟨8603, 8667, 1024, 40, 8, 1, false⟩, ⟨8667, 8731, 1024, 40, 8, 1, false⟩,
   ⟨8731, 8795, 1024, 40, 8, 1, false⟩, ⟨8795, 8859, 1024, 40, 8, 1, false⟩,
   ⟨8859, 8987, 1024, 40, 10, 1, false⟩, ⟨8987, 9115, 1024, 40, 9, 1, false⟩,
   ⟨9115, 9243, 1024, 40, 8, 1, false⟩, ⟨9243, 9371, 1024, 39, 8, 1, false⟩,
   ⟨9371, 9499, 1024, 39, 8, 1, false⟩, ⟨9499, 9627, 1024, 39, 8, 1, false⟩,
   ⟨9627, 9755, 1024, 39, 8, 1, false⟩, ⟨9755, 9883, 1024, 39, 7, 1, false⟩,
   ⟨9883, 10011, 1024, 39, 7, 1, false⟩, ⟨10011, 10139, 1024, 39, 7, 1, false⟩,
   ⟨10139, 10267, 1024, 39, 7, 1, false⟩, ⟨10267, 10395, 1024, 38, 7, 1, false⟩,
   ⟨10395, 10523, 1024, 38, 7, 1, false⟩, ⟨10523, 10651, 1024, 38, 6, 1, false⟩,
   ⟨10651, 10779, 1024, 38, 6, 1, false⟩, ⟨10779, 10907, 1024, 38, 6, 1, false⟩,
   ⟨10907, 11163, 1024, 38, 9, 1, false⟩, ⟨11163, 11419, 1024, 38, 8, 1, false⟩,
   ⟨11419, 11675, 1024, 37, 7, 1, false⟩, ⟨11675, 11931, 1024, 37, 7, 1, false⟩,
   ⟨11931, 12187, 1024, 37, 6, 1, false⟩, ⟨12187, 12443, 1024, 37, 6, 1, false⟩,
   ⟨12443, 12699, 1024, 36, 6, 1, false⟩, ⟨12699, 12955, 1024, 36, 6, 1, false⟩,
   ⟨12955, 13211, 1024, 36, 6, 1, false⟩, ⟨13211, 13467, 1024, 36, 6, 1, false⟩,
   ⟨13467, 13723, 1024, 35, 6, 1, false⟩, ⟨13723, 13979, 1024, 35, 5, 1, false⟩,
   ⟨13979, 14235, 1024, 35, 5, 1, false⟩, ⟨14235, 14747, 1024, 35, 7, 1, false⟩,
   ⟨14747, 15259, 1024, 34, 6, 1, false⟩, ⟨15259, 15771, 1024, 34, 6, 1, false⟩]
def pcp014_od5_s1_boxes_c1 : List OddFastBox :=
  [⟨15771, 16283, 1024, 33, 6, 1, false⟩, ⟨16283, 16795, 1024, 33, 6, 1, false⟩,
   ⟨16795, 17307, 1024, 32, 5, 1, false⟩, ⟨17307, 17819, 1024, 32, 5, 1, false⟩,
   ⟨17819, 18331, 1024, 31, 5, 1, false⟩, ⟨18331, 18843, 1024, 31, 5, 1, false⟩,
   ⟨18843, 19355, 1024, 30, 5, 1, false⟩, ⟨19355, 20379, 1024, 30, 8, 1, false⟩,
   ⟨20379, 21403, 1024, 29, 6, 1, false⟩, ⟨21403, 22427, 1024, 28, 6, 1, false⟩,
   ⟨22427, 23451, 1024, 27, 6, 0, false⟩, ⟨23451, 24475, 1024, 26, 6, 0, false⟩,
   ⟨24475, 25499, 1024, 25, 5, 0, false⟩, ⟨25499, 26523, 1024, 24, 5, 0, false⟩,
   ⟨26523, 27547, 1024, 23, 5, 0, false⟩, ⟨27547, 28571, 1024, 22, 4, 0, false⟩,
   ⟨28571, 29595, 1024, 21, 4, 0, false⟩, ⟨29595, 31643, 1024, 20, 7, 1, false⟩,
   ⟨31643, 33691, 1024, 18, 6, 0, false⟩, ⟨33691, 35739, 1024, 16, 6, 0, false⟩,
   ⟨35739, 37787, 1024, 14, 5, 0, false⟩, ⟨37787, 39835, 1024, 12, 5, 0, false⟩,
   ⟨39835, 41883, 1024, 10, 5, 0, false⟩, ⟨41883, 43931, 1024, 8, 4, 0, false⟩,
   ⟨43931, 45979, 1024, 6, 4, 0, false⟩, ⟨45979, 49152, 1024, 4, 4, 0, false⟩]
def pcp014_od5_s1_boxes : List OddFastBox :=
  pcp014_od5_s1_boxes_c0 ++ pcp014_od5_s1_boxes_c1
private theorem pcp014_od5_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp014_pPos pcp014_pNeg pcp014_pPosCol pcp014_pNegCol
      515 517 1290 1300 1000 5 48 1 49152 1024
      15771 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp014_pPos pcp014_pNeg pcp014_pPosCol pcp014_pNegCol
      515 517 1290 1300 1000 5 48 1 49152 1024
      7597 1024 (pcp014_od5_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp014_od5_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od5_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od5_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od5_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od5_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od5_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od5_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od5_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od5_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od5_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od5_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od5_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od5_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od5_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od5_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od5_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od5_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od5_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od5_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od5_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od5_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od5_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od5_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od5_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od5_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od5_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od5_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od5_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od5_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od5_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od5_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od5_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od5_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od5_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od5_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od5_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od5_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od5_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od5_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od5_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od5_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od5_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od5_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od5_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od5_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od5_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od5_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od5_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od5_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od5_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od5_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od5_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od5_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od5_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od5_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od5_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od5_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od5_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od5_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od5_s1_59 <|
  hr
private theorem pcp014_od5_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp014_pPos pcp014_pNeg pcp014_pPosCol pcp014_pNegCol
      515 517 1290 1300 1000 5 48 1 49152 1024
      15771 1024 pcp014_od5_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp014_od5_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od5_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od5_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od5_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od5_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od5_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od5_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od5_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od5_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od5_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od5_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od5_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od5_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od5_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od5_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od5_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od5_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od5_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od5_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od5_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od5_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od5_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od5_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od5_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od5_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od5_s1_85 <|
  checkOddSegFast_nil (by decide)
theorem pcp014_od5_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp014_pPos pcp014_pNeg pcp014_pPosCol pcp014_pNegCol
      515 517 1290 1300 1000 5 48 1 49152 1024
      7597 1024 pcp014_od5_s1_boxes = true :=
  pcp014_od5_s1_ok_s0 <|
  pcp014_od5_s1_ok_last

theorem pcp014_od5_s1 :
    OnRect 515 517 1290 1300 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp014_alpha 48 1 5
        7597 1024 49152 1024) :=
  pcp014_oddSeg 5 7597 1024 (by decide) 49152 1024 (by decide)
    pcp014_od5_s1_boxes rfl pcp014_od5_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
