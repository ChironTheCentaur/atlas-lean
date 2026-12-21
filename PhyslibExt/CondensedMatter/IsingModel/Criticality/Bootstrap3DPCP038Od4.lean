/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP038Core

/-!
# Parent Odd Continuum Chunk 4 for `[5177/10000,324/625]x[27997/20000,69999/50000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp038_od4_s0_0 :
    pcp038_odBoxOk 4
      ⟨160, 161, 32, 43, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp038_od4_s0_1 :
    pcp038_odBoxOk 4
      ⟨161, 163, 32, 43, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp038_od4_s0_2 :
    pcp038_odBoxOk 4
      ⟨163, 165, 32, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp038_od4_s0_3 :
    pcp038_odBoxOk 4
      ⟨165, 169, 32, 43, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp038_od4_s0_4 :
    pcp038_odBoxOk 4
      ⟨169, 173, 32, 43, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp038_od4_s0_5 :
    pcp038_odBoxOk 4
      ⟨173, 177, 32, 43, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp038_od4_s0_6 :
    pcp038_odBoxOk 4
      ⟨177, 179, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s0_7 :
    pcp038_odBoxOk 4
      ⟨179, 181, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s0_8 :
    pcp038_odBoxOk 4
      ⟨181, 183, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s0_9 :
    pcp038_odBoxOk 4
      ⟨183, 185, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s0_10 :
    pcp038_odBoxOk 4
      ⟨185, 187, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s0_11 :
    pcp038_odBoxOk 4
      ⟨187, 189, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s0_12 :
    pcp038_odBoxOk 4
      ⟨189, 190, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s0_13 :
    pcp038_odBoxOk 4
      ⟨190, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s0_14 :
    pcp038_odBoxOk 4
      ⟨191, 192, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s0_15 :
    pcp038_odBoxOk 4
      ⟨192, 193, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s0_16 :
    pcp038_odBoxOk 4
      ⟨193, 194, 32, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s0_17 :
    pcp038_odBoxOk 4
      ⟨388, 389, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s0_18 :
    pcp038_odBoxOk 4
      ⟨389, 390, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s0_19 :
    pcp038_odBoxOk 4
      ⟨390, 391, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s0_20 :
    pcp038_odBoxOk 4
      ⟨782, 783, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s0_21 :
    pcp038_odBoxOk 4
      ⟨783, 784, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s0_22 :
    pcp038_odBoxOk 4
      ⟨784, 785, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s0_23 :
    pcp038_odBoxOk 4
      ⟨1570, 1571, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s0_24 :
    pcp038_odBoxOk 4
      ⟨1571, 1572, 256, 48, 17, 1, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s0_25 :
    pcp038_odBoxOk 4
      ⟨3144, 3145, 512, 48, 17, 1, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s0_26 :
    pcp038_odBoxOk 4
      ⟨6290, 6291, 1024, 48, 19, 2, false⟩ = true := by
  decide +kernel
def pcp038_od4_s0_boxes : List OddFastBox :=
  [⟨160, 161, 32, 43, 13, 1, true⟩, ⟨161, 163, 32, 43, 11, 1, true⟩,
   ⟨163, 165, 32, 43, 9, 1, true⟩, ⟨165, 169, 32, 43, 12, 1, true⟩,
   ⟨169, 173, 32, 43, 11, 1, true⟩, ⟨173, 177, 32, 43, 11, 1, true⟩,
   ⟨177, 179, 32, 43, 10, 1, false⟩, ⟨179, 181, 32, 43, 10, 1, false⟩,
   ⟨181, 183, 32, 43, 10, 1, false⟩, ⟨183, 185, 32, 43, 11, 1, false⟩,
   ⟨185, 187, 32, 43, 11, 1, false⟩, ⟨187, 189, 32, 43, 13, 1, false⟩,
   ⟨189, 190, 32, 43, 10, 1, false⟩, ⟨190, 191, 32, 43, 11, 1, false⟩,
   ⟨191, 192, 32, 43, 11, 1, false⟩, ⟨192, 193, 32, 42, 12, 1, false⟩,
   ⟨193, 194, 32, 42, 13, 1, false⟩, ⟨388, 389, 64, 42, 12, 1, false⟩,
   ⟨389, 390, 64, 42, 12, 1, false⟩, ⟨390, 391, 64, 42, 13, 1, false⟩,
   ⟨782, 783, 128, 42, 13, 1, false⟩, ⟨783, 784, 128, 42, 13, 1, false⟩,
   ⟨784, 785, 128, 42, 15, 1, false⟩, ⟨1570, 1571, 256, 48, 15, 1, false⟩,
   ⟨1571, 1572, 256, 48, 17, 1, false⟩, ⟨3144, 3145, 512, 48, 17, 1, false⟩,
   ⟨6290, 6291, 1024, 48, 19, 2, false⟩]
theorem pcp038_od4_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp038_pPos pcp038_pNeg pcp038_pPosCol pcp038_pNegCol
      51770 51840 139985 139998 100000 4 48 1 6291 1024 160 32 pcp038_od4_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s0_26 <|
  checkOddSegFast_nil (by decide)

theorem pcp038_od4_s0 :
    OnRect 51770 51840 139985 139998 100000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp038_alpha 48 1 4
        160 32 6291 1024) :=
  pcp038_oddSeg 4 160 32 (by decide) 6291 1024 (by decide)
    pcp038_od4_s0_boxes rfl pcp038_od4_s0_ok

theorem pcp038_od4_s1_0 :
    pcp038_odBoxOk 4
      ⟨6307, 6309, 1024, 48, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_1 :
    pcp038_odBoxOk 4
      ⟨6309, 6313, 1024, 48, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_2 :
    pcp038_odBoxOk 4
      ⟨6313, 6321, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_3 :
    pcp038_odBoxOk 4
      ⟨6321, 6337, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_4 :
    pcp038_odBoxOk 4
      ⟨6337, 6353, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_5 :
    pcp038_odBoxOk 4
      ⟨6353, 6369, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_6 :
    pcp038_odBoxOk 4
      ⟨6369, 6401, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_7 :
    pcp038_odBoxOk 4
      ⟨6401, 6433, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_8 :
    pcp038_odBoxOk 4
      ⟨6433, 6465, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_9 :
    pcp038_odBoxOk 4
      ⟨6465, 6497, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_10 :
    pcp038_odBoxOk 4
      ⟨6497, 6529, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_11 :
    pcp038_odBoxOk 4
      ⟨6529, 6593, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_12 :
    pcp038_odBoxOk 4
      ⟨6593, 6657, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_13 :
    pcp038_odBoxOk 4
      ⟨6657, 6721, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_14 :
    pcp038_odBoxOk 4
      ⟨6721, 6785, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_15 :
    pcp038_odBoxOk 4
      ⟨6785, 6849, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_16 :
    pcp038_odBoxOk 4
      ⟨6849, 6913, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_17 :
    pcp038_odBoxOk 4
      ⟨6913, 6977, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_18 :
    pcp038_odBoxOk 4
      ⟨6977, 7105, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_19 :
    pcp038_odBoxOk 4
      ⟨7105, 7233, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_20 :
    pcp038_odBoxOk 4
      ⟨7233, 7361, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_21 :
    pcp038_odBoxOk 4
      ⟨7361, 7489, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_22 :
    pcp038_odBoxOk 4
      ⟨7489, 7617, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_23 :
    pcp038_odBoxOk 4
      ⟨7617, 7745, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_24 :
    pcp038_odBoxOk 4
      ⟨7745, 7873, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_25 :
    pcp038_odBoxOk 4
      ⟨7873, 8001, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_26 :
    pcp038_odBoxOk 4
      ⟨8001, 8129, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_27 :
    pcp038_odBoxOk 4
      ⟨8129, 8257, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_28 :
    pcp038_odBoxOk 4
      ⟨8257, 8385, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_29 :
    pcp038_odBoxOk 4
      ⟨8385, 8513, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_30 :
    pcp038_odBoxOk 4
      ⟨8513, 8641, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_31 :
    pcp038_odBoxOk 4
      ⟨8641, 8769, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_32 :
    pcp038_odBoxOk 4
      ⟨8769, 8897, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_33 :
    pcp038_odBoxOk 4
      ⟨8897, 9025, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_34 :
    pcp038_odBoxOk 4
      ⟨9025, 9153, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_35 :
    pcp038_odBoxOk 4
      ⟨9153, 9281, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_36 :
    pcp038_odBoxOk 4
      ⟨9281, 9409, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_37 :
    pcp038_odBoxOk 4
      ⟨9409, 9537, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_38 :
    pcp038_odBoxOk 4
      ⟨9537, 9665, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_39 :
    pcp038_odBoxOk 4
      ⟨9665, 9793, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_40 :
    pcp038_odBoxOk 4
      ⟨9793, 9921, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_41 :
    pcp038_odBoxOk 4
      ⟨9921, 10049, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_42 :
    pcp038_odBoxOk 4
      ⟨10049, 10177, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_43 :
    pcp038_odBoxOk 4
      ⟨10177, 10305, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_44 :
    pcp038_odBoxOk 4
      ⟨10305, 10433, 1024, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_45 :
    pcp038_odBoxOk 4
      ⟨10433, 10497, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_46 :
    pcp038_odBoxOk 4
      ⟨10497, 10561, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_47 :
    pcp038_odBoxOk 4
      ⟨10561, 10625, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_48 :
    pcp038_odBoxOk 4
      ⟨10625, 10689, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_49 :
    pcp038_odBoxOk 4
      ⟨10689, 10753, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_50 :
    pcp038_odBoxOk 4
      ⟨10753, 10817, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_51 :
    pcp038_odBoxOk 4
      ⟨10817, 10881, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_52 :
    pcp038_odBoxOk 4
      ⟨10881, 10945, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_53 :
    pcp038_odBoxOk 4
      ⟨10945, 11009, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_54 :
    pcp038_odBoxOk 4
      ⟨11009, 11073, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_55 :
    pcp038_odBoxOk 4
      ⟨11073, 11137, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_56 :
    pcp038_odBoxOk 4
      ⟨11137, 11201, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_57 :
    pcp038_odBoxOk 4
      ⟨11201, 11265, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_58 :
    pcp038_odBoxOk 4
      ⟨11265, 11329, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_59 :
    pcp038_odBoxOk 4
      ⟨11329, 11393, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_60 :
    pcp038_odBoxOk 4
      ⟨11393, 11457, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_61 :
    pcp038_odBoxOk 4
      ⟨11457, 11521, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_62 :
    pcp038_odBoxOk 4
      ⟨11521, 11585, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_63 :
    pcp038_odBoxOk 4
      ⟨11585, 11649, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_64 :
    pcp038_odBoxOk 4
      ⟨11649, 11713, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_65 :
    pcp038_odBoxOk 4
      ⟨11713, 11777, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_66 :
    pcp038_odBoxOk 4
      ⟨11777, 11905, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_67 :
    pcp038_odBoxOk 4
      ⟨11905, 12033, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_68 :
    pcp038_odBoxOk 4
      ⟨12033, 12161, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_69 :
    pcp038_odBoxOk 4
      ⟨12161, 12289, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_70 :
    pcp038_odBoxOk 4
      ⟨12289, 12417, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_71 :
    pcp038_odBoxOk 4
      ⟨12417, 12545, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_72 :
    pcp038_odBoxOk 4
      ⟨12545, 12673, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_73 :
    pcp038_odBoxOk 4
      ⟨12673, 12801, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_74 :
    pcp038_odBoxOk 4
      ⟨12801, 12929, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_75 :
    pcp038_odBoxOk 4
      ⟨12929, 13185, 1024, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_76 :
    pcp038_odBoxOk 4
      ⟨13185, 13441, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_77 :
    pcp038_odBoxOk 4
      ⟨13441, 13697, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_78 :
    pcp038_odBoxOk 4
      ⟨13697, 13953, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_79 :
    pcp038_odBoxOk 4
      ⟨13953, 14209, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_80 :
    pcp038_odBoxOk 4
      ⟨14209, 14465, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_81 :
    pcp038_odBoxOk 4
      ⟨14465, 14721, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_82 :
    pcp038_odBoxOk 4
      ⟨14721, 14977, 1024, 34, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_83 :
    pcp038_odBoxOk 4
      ⟨14977, 15233, 1024, 34, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_84 :
    pcp038_odBoxOk 4
      ⟨15233, 15489, 1024, 34, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_85 :
    pcp038_odBoxOk 4
      ⟨15489, 15745, 1024, 33, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_86 :
    pcp038_odBoxOk 4
      ⟨15745, 16257, 1024, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_87 :
    pcp038_odBoxOk 4
      ⟨16257, 16769, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_88 :
    pcp038_odBoxOk 4
      ⟨16769, 17281, 1024, 32, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_89 :
    pcp038_odBoxOk 4
      ⟨17281, 17793, 1024, 32, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_90 :
    pcp038_odBoxOk 4
      ⟨17793, 18305, 1024, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_91 :
    pcp038_odBoxOk 4
      ⟨18305, 18817, 1024, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_92 :
    pcp038_odBoxOk 4
      ⟨18817, 19329, 1024, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_93 :
    pcp038_odBoxOk 4
      ⟨19329, 19841, 1024, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_94 :
    pcp038_odBoxOk 4
      ⟨19841, 20353, 1024, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_95 :
    pcp038_odBoxOk 4
      ⟨20353, 20865, 1024, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_96 :
    pcp038_odBoxOk 4
      ⟨20865, 21377, 1024, 28, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_97 :
    pcp038_odBoxOk 4
      ⟨21377, 21889, 1024, 28, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_98 :
    pcp038_odBoxOk 4
      ⟨21889, 22913, 1024, 27, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_99 :
    pcp038_odBoxOk 4
      ⟨22913, 23937, 1024, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_100 :
    pcp038_odBoxOk 4
      ⟨23937, 24961, 1024, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_101 :
    pcp038_odBoxOk 4
      ⟨24961, 25985, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_102 :
    pcp038_odBoxOk 4
      ⟨25985, 27009, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_103 :
    pcp038_odBoxOk 4
      ⟨27009, 28033, 1024, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_104 :
    pcp038_odBoxOk 4
      ⟨28033, 29057, 1024, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_105 :
    pcp038_odBoxOk 4
      ⟨29057, 30081, 1024, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_106 :
    pcp038_odBoxOk 4
      ⟨30081, 31105, 1024, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_107 :
    pcp038_odBoxOk 4
      ⟨31105, 32129, 1024, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_108 :
    pcp038_odBoxOk 4
      ⟨32129, 33153, 1024, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_109 :
    pcp038_odBoxOk 4
      ⟨33153, 34177, 1024, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_110 :
    pcp038_odBoxOk 4
      ⟨34177, 35201, 1024, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_111 :
    pcp038_odBoxOk 4
      ⟨35201, 36225, 1024, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_112 :
    pcp038_odBoxOk 4
      ⟨36225, 38273, 1024, 13, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_113 :
    pcp038_odBoxOk 4
      ⟨38273, 40321, 1024, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_114 :
    pcp038_odBoxOk 4
      ⟨40321, 42369, 1024, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_115 :
    pcp038_odBoxOk 4
      ⟨42369, 44417, 1024, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_116 :
    pcp038_odBoxOk 4
      ⟨44417, 46465, 1024, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp038_od4_s1_117 :
    pcp038_odBoxOk 4
      ⟨46465, 49152, 1024, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp038_od4_s1_boxes_c0 : List OddFastBox :=
  [⟨6307, 6309, 1024, 48, 13, 1, false⟩, ⟨6309, 6313, 1024, 48, 13, 1, false⟩,
   ⟨6313, 6321, 1024, 42, 13, 1, false⟩, ⟨6321, 6337, 1024, 42, 15, 1, false⟩,
   ⟨6337, 6353, 1024, 42, 13, 1, false⟩, ⟨6353, 6369, 1024, 42, 12, 1, false⟩,
   ⟨6369, 6401, 1024, 42, 14, 1, false⟩, ⟨6401, 6433, 1024, 42, 12, 1, false⟩,
   ⟨6433, 6465, 1024, 42, 11, 1, false⟩, ⟨6465, 6497, 1024, 42, 11, 1, false⟩,
   ⟨6497, 6529, 1024, 42, 10, 1, false⟩, ⟨6529, 6593, 1024, 42, 11, 1, false⟩,
   ⟨6593, 6657, 1024, 42, 11, 1, false⟩, ⟨6657, 6721, 1024, 42, 10, 1, false⟩,
   ⟨6721, 6785, 1024, 42, 9, 1, false⟩, ⟨6785, 6849, 1024, 42, 9, 1, false⟩,
   ⟨6849, 6913, 1024, 42, 9, 1, false⟩, ⟨6913, 6977, 1024, 42, 9, 1, false⟩,
   ⟨6977, 7105, 1024, 42, 11, 1, false⟩, ⟨7105, 7233, 1024, 42, 9, 1, false⟩,
   ⟨7233, 7361, 1024, 41, 9, 1, false⟩, ⟨7361, 7489, 1024, 41, 9, 1, false⟩,
   ⟨7489, 7617, 1024, 41, 8, 1, false⟩, ⟨7617, 7745, 1024, 41, 8, 1, false⟩,
   ⟨7745, 7873, 1024, 41, 8, 1, false⟩, ⟨7873, 8001, 1024, 41, 8, 1, false⟩,
   ⟨8001, 8129, 1024, 41, 8, 1, false⟩, ⟨8129, 8257, 1024, 41, 7, 1, false⟩,
   ⟨8257, 8385, 1024, 40, 7, 1, false⟩, ⟨8385, 8513, 1024, 40, 7, 1, false⟩,
   ⟨8513, 8641, 1024, 40, 7, 1, false⟩, ⟨8641, 8769, 1024, 40, 7, 1, false⟩,
   ⟨8769, 8897, 1024, 40, 7, 1, false⟩, ⟨8897, 9025, 1024, 40, 7, 1, false⟩,
   ⟨9025, 9153, 1024, 40, 7, 1, false⟩, ⟨9153, 9281, 1024, 40, 7, 1, false⟩,
   ⟨9281, 9409, 1024, 39, 7, 1, false⟩, ⟨9409, 9537, 1024, 39, 7, 1, false⟩,
   ⟨9537, 9665, 1024, 39, 8, 1, false⟩, ⟨9665, 9793, 1024, 39, 8, 1, false⟩,
   ⟨9793, 9921, 1024, 39, 8, 1, false⟩, ⟨9921, 10049, 1024, 39, 8, 1, false⟩,
   ⟨10049, 10177, 1024, 39, 9, 1, false⟩, ⟨10177, 10305, 1024, 39, 9, 1, false⟩,
   ⟨10305, 10433, 1024, 38, 10, 1, false⟩, ⟨10433, 10497, 1024, 38, 8, 1, false⟩,
   ⟨10497, 10561, 1024, 38, 8, 1, false⟩, ⟨10561, 10625, 1024, 38, 8, 1, false⟩,
   ⟨10625, 10689, 1024, 38, 8, 1, false⟩, ⟨10689, 10753, 1024, 38, 8, 1, false⟩,
   ⟨10753, 10817, 1024, 38, 9, 1, false⟩, ⟨10817, 10881, 1024, 38, 9, 1, false⟩,
   ⟨10881, 10945, 1024, 38, 9, 1, false⟩, ⟨10945, 11009, 1024, 38, 9, 1, false⟩,
   ⟨11009, 11073, 1024, 38, 9, 1, false⟩, ⟨11073, 11137, 1024, 38, 9, 1, false⟩,
   ⟨11137, 11201, 1024, 38, 9, 1, false⟩, ⟨11201, 11265, 1024, 38, 9, 1, false⟩,
   ⟨11265, 11329, 1024, 37, 9, 1, false⟩, ⟨11329, 11393, 1024, 37, 9, 1, false⟩]
def pcp038_od4_s1_boxes_c1 : List OddFastBox :=
  [⟨11393, 11457, 1024, 37, 9, 1, false⟩, ⟨11457, 11521, 1024, 37, 8, 1, false⟩,
   ⟨11521, 11585, 1024, 37, 8, 1, false⟩, ⟨11585, 11649, 1024, 37, 8, 1, false⟩,
   ⟨11649, 11713, 1024, 37, 7, 1, false⟩, ⟨11713, 11777, 1024, 37, 7, 1, false⟩,
   ⟨11777, 11905, 1024, 37, 9, 1, false⟩, ⟨11905, 12033, 1024, 37, 8, 1, false⟩,
   ⟨12033, 12161, 1024, 37, 8, 1, false⟩, ⟨12161, 12289, 1024, 37, 7, 1, false⟩,
   ⟨12289, 12417, 1024, 36, 7, 1, false⟩, ⟨12417, 12545, 1024, 36, 7, 1, false⟩,
   ⟨12545, 12673, 1024, 36, 7, 1, false⟩, ⟨12673, 12801, 1024, 36, 6, 1, false⟩,
   ⟨12801, 12929, 1024, 36, 6, 1, false⟩, ⟨12929, 13185, 1024, 36, 9, 1, false⟩,
   ⟨13185, 13441, 1024, 36, 7, 1, false⟩, ⟨13441, 13697, 1024, 35, 7, 1, false⟩,
   ⟨13697, 13953, 1024, 35, 6, 1, false⟩, ⟨13953, 14209, 1024, 35, 6, 1, false⟩,
   ⟨14209, 14465, 1024, 35, 6, 1, false⟩, ⟨14465, 14721, 1024, 34, 6, 1, false⟩,
   ⟨14721, 14977, 1024, 34, 7, 0, false⟩, ⟨14977, 15233, 1024, 34, 6, 0, false⟩,
   ⟨15233, 15489, 1024, 34, 5, 0, false⟩, ⟨15489, 15745, 1024, 33, 5, 0, false⟩,
   ⟨15745, 16257, 1024, 33, 7, 1, false⟩, ⟨16257, 16769, 1024, 33, 6, 1, false⟩,
   ⟨16769, 17281, 1024, 32, 6, 0, false⟩, ⟨17281, 17793, 1024, 32, 5, 0, false⟩,
   ⟨17793, 18305, 1024, 31, 5, 0, false⟩, ⟨18305, 18817, 1024, 31, 5, 0, false⟩,
   ⟨18817, 19329, 1024, 30, 5, 0, false⟩, ⟨19329, 19841, 1024, 30, 5, 0, false⟩,
   ⟨19841, 20353, 1024, 29, 5, 0, false⟩, ⟨20353, 20865, 1024, 29, 5, 0, false⟩,
   ⟨20865, 21377, 1024, 28, 4, 0, false⟩, ⟨21377, 21889, 1024, 28, 4, 0, false⟩,
   ⟨21889, 22913, 1024, 27, 8, 1, false⟩, ⟨22913, 23937, 1024, 26, 6, 0, false⟩,
   ⟨23937, 24961, 1024, 25, 5, 0, false⟩, ⟨24961, 25985, 1024, 24, 5, 0, false⟩,
   ⟨25985, 27009, 1024, 23, 5, 0, false⟩, ⟨27009, 28033, 1024, 22, 5, 0, false⟩,
   ⟨28033, 29057, 1024, 21, 5, 0, false⟩, ⟨29057, 30081, 1024, 20, 5, 0, false⟩,
   ⟨30081, 31105, 1024, 19, 5, 0, false⟩, ⟨31105, 32129, 1024, 18, 4, 0, false⟩,
   ⟨32129, 33153, 1024, 17, 4, 0, false⟩, ⟨33153, 34177, 1024, 16, 4, 0, false⟩,
   ⟨34177, 35201, 1024, 15, 4, 0, false⟩, ⟨35201, 36225, 1024, 14, 4, 0, false⟩,
   ⟨36225, 38273, 1024, 13, 7, 0, false⟩, ⟨38273, 40321, 1024, 11, 6, 0, false⟩,
   ⟨40321, 42369, 1024, 9, 5, 0, false⟩, ⟨42369, 44417, 1024, 7, 5, 0, false⟩,
   ⟨44417, 46465, 1024, 5, 5, 0, false⟩, ⟨46465, 49152, 1024, 3, 3, 0, false⟩]
def pcp038_od4_s1_boxes : List OddFastBox :=
  pcp038_od4_s1_boxes_c0 ++ pcp038_od4_s1_boxes_c1
private theorem pcp038_od4_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp038_pPos pcp038_pNeg pcp038_pPosCol pcp038_pNegCol
      51770 51840 139985 139998 100000 4 48 1 49152 1024
      11393 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp038_pPos pcp038_pNeg pcp038_pPosCol pcp038_pNegCol
      51770 51840 139985 139998 100000 4 48 1 49152 1024
      6307 1024 (pcp038_od4_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_59 <|
  hr
private theorem pcp038_od4_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp038_pPos pcp038_pNeg pcp038_pPosCol pcp038_pNegCol
      51770 51840 139985 139998 100000 4 48 1 49152 1024
      11393 1024 pcp038_od4_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp038_od4_s1_117 <|
  checkOddSegFast_nil (by decide)
theorem pcp038_od4_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp038_pPos pcp038_pNeg pcp038_pPosCol pcp038_pNegCol
      51770 51840 139985 139998 100000 4 48 1 49152 1024
      6307 1024 pcp038_od4_s1_boxes = true :=
  pcp038_od4_s1_ok_s0 <|
  pcp038_od4_s1_ok_last

theorem pcp038_od4_s1 :
    OnRect 51770 51840 139985 139998 100000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp038_alpha 48 1 4
        6307 1024 49152 1024) :=
  pcp038_oddSeg 4 6307 1024 (by decide) 49152 1024 (by decide)
    pcp038_od4_s1_boxes rfl pcp038_od4_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
