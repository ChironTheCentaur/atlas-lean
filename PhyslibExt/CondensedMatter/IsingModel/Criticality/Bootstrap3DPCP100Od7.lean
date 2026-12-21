/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP100Core

/-!
# Parent Odd Continuum Chunk 7 for `[64/125,1027/2000]x[129/100,13/10]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp100_od7_s0_0 :
    pcp100_odBoxOk 7
      ⟨64, 65, 8, 40, 21, 1, true⟩ = true := by
  decide +kernel
theorem pcp100_od7_s0_1 :
    pcp100_odBoxOk 7
      ⟨130, 131, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp100_od7_s0_2 :
    pcp100_odBoxOk 7
      ⟨131, 132, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp100_od7_s0_3 :
    pcp100_odBoxOk 7
      ⟨264, 265, 32, 40, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp100_od7_s0_4 :
    pcp100_odBoxOk 7
      ⟨265, 266, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp100_od7_s0_5 :
    pcp100_odBoxOk 7
      ⟨266, 267, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp100_od7_s0_6 :
    pcp100_odBoxOk 7
      ⟨267, 268, 32, 40, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp100_od7_s0_7 :
    pcp100_odBoxOk 7
      ⟨536, 537, 64, 40, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp100_od7_s0_8 :
    pcp100_odBoxOk 7
      ⟨537, 538, 64, 40, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp100_od7_s0_9 :
    pcp100_odBoxOk 7
      ⟨1076, 1077, 128, 40, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp100_od7_s0_10 :
    pcp100_odBoxOk 7
      ⟨1077, 1078, 128, 40, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp100_od7_s0_11 :
    pcp100_odBoxOk 7
      ⟨4312, 4313, 512, 46, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp100_od7_s0_12 :
    pcp100_odBoxOk 7
      ⟨8626, 8627, 1024, 46, 15, 5, true⟩ = true := by
  decide +kernel
def pcp100_od7_s0_boxes : List OddFastBox :=
  [⟨64, 65, 8, 40, 21, 1, true⟩, ⟨130, 131, 16, 40, 9, 1, true⟩, ⟨131, 132, 16, 40, 10, 1, true⟩,
   ⟨264, 265, 32, 40, 9, 1, true⟩, ⟨265, 266, 32, 40, 10, 1, true⟩,
   ⟨266, 267, 32, 40, 10, 1, true⟩, ⟨267, 268, 32, 40, 12, 1, true⟩,
   ⟨536, 537, 64, 40, 11, 1, true⟩, ⟨537, 538, 64, 40, 13, 1, true⟩,
   ⟨1076, 1077, 128, 40, 13, 1, true⟩, ⟨1077, 1078, 128, 40, 13, 4, true⟩,
   ⟨4312, 4313, 512, 46, 14, 4, true⟩, ⟨8626, 8627, 1024, 46, 15, 5, true⟩]
theorem pcp100_od7_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp100_pPos pcp100_pNeg pcp100_pPosCol pcp100_pNegCol
      1024 1027 2580 2600 2000 7 48 1 8627 1024 64 8 pcp100_od7_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp100_od7_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od7_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od7_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od7_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od7_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od7_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od7_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od7_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od7_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od7_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od7_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od7_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od7_s0_12 <|
  checkOddSegFast_nil (by decide)

theorem pcp100_od7_s0 :
    OnRect 1024 1027 2580 2600 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp100_alpha 48 1 7
        64 8 8627 1024) :=
  pcp100_oddSeg 7 64 8 (by decide) 8627 1024 (by decide)
    pcp100_od7_s0_boxes rfl pcp100_od7_s0_ok

theorem pcp100_od7_s1_0 :
    pcp100_odBoxOk 7
      ⟨8723, 8725, 1024, 46, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od7_s1_1 :
    pcp100_odBoxOk 7
      ⟨8725, 8729, 1024, 46, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od7_s1_2 :
    pcp100_odBoxOk 7
      ⟨8729, 8737, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od7_s1_3 :
    pcp100_odBoxOk 7
      ⟨8737, 8753, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od7_s1_4 :
    pcp100_odBoxOk 7
      ⟨8753, 8769, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od7_s1_5 :
    pcp100_odBoxOk 7
      ⟨8769, 8785, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od7_s1_6 :
    pcp100_odBoxOk 7
      ⟨8785, 8817, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od7_s1_7 :
    pcp100_odBoxOk 7
      ⟨8817, 8849, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od7_s1_8 :
    pcp100_odBoxOk 7
      ⟨8849, 8881, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od7_s1_9 :
    pcp100_odBoxOk 7
      ⟨8881, 8913, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od7_s1_10 :
    pcp100_odBoxOk 7
      ⟨8913, 8945, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od7_s1_11 :
    pcp100_odBoxOk 7
      ⟨8945, 9009, 1024, 40, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od7_s1_12 :
    pcp100_odBoxOk 7
      ⟨9009, 9073, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od7_s1_13 :
    pcp100_odBoxOk 7
      ⟨9073, 9137, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od7_s1_14 :
    pcp100_odBoxOk 7
      ⟨9137, 9201, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od7_s1_15 :
    pcp100_odBoxOk 7
      ⟨9201, 9265, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od7_s1_16 :
    pcp100_odBoxOk 7
      ⟨9265, 9329, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od7_s1_17 :
    pcp100_odBoxOk 7
      ⟨9329, 9393, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od7_s1_18 :
    pcp100_odBoxOk 7
      ⟨9393, 9457, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od7_s1_19 :
    pcp100_odBoxOk 7
      ⟨9457, 9521, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od7_s1_20 :
    pcp100_odBoxOk 7
      ⟨9521, 9585, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od7_s1_21 :
    pcp100_odBoxOk 7
      ⟨9585, 9649, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od7_s1_22 :
    pcp100_odBoxOk 7
      ⟨9649, 9777, 1024, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od7_s1_23 :
    pcp100_odBoxOk 7
      ⟨9777, 9905, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od7_s1_24 :
    pcp100_odBoxOk 7
      ⟨9905, 10033, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od7_s1_25 :
    pcp100_odBoxOk 7
      ⟨10033, 10161, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od7_s1_26 :
    pcp100_odBoxOk 7
      ⟨10161, 10289, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od7_s1_27 :
    pcp100_odBoxOk 7
      ⟨10289, 10417, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od7_s1_28 :
    pcp100_odBoxOk 7
      ⟨10417, 10545, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od7_s1_29 :
    pcp100_odBoxOk 7
      ⟨10545, 10673, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od7_s1_30 :
    pcp100_odBoxOk 7
      ⟨10673, 10801, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od7_s1_31 :
    pcp100_odBoxOk 7
      ⟨10801, 10929, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od7_s1_32 :
    pcp100_odBoxOk 7
      ⟨10929, 11057, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od7_s1_33 :
    pcp100_odBoxOk 7
      ⟨11057, 11185, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od7_s1_34 :
    pcp100_odBoxOk 7
      ⟨11185, 11313, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od7_s1_35 :
    pcp100_odBoxOk 7
      ⟨11313, 11569, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od7_s1_36 :
    pcp100_odBoxOk 7
      ⟨11569, 11825, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od7_s1_37 :
    pcp100_odBoxOk 7
      ⟨11825, 12081, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od7_s1_38 :
    pcp100_odBoxOk 7
      ⟨12081, 12337, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od7_s1_39 :
    pcp100_odBoxOk 7
      ⟨12337, 12593, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od7_s1_40 :
    pcp100_odBoxOk 7
      ⟨12593, 12849, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od7_s1_41 :
    pcp100_odBoxOk 7
      ⟨12849, 13105, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od7_s1_42 :
    pcp100_odBoxOk 7
      ⟨13105, 13361, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od7_s1_43 :
    pcp100_odBoxOk 7
      ⟨13361, 13617, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od7_s1_44 :
    pcp100_odBoxOk 7
      ⟨13617, 13873, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od7_s1_45 :
    pcp100_odBoxOk 7
      ⟨13873, 14129, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od7_s1_46 :
    pcp100_odBoxOk 7
      ⟨14129, 14385, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od7_s1_47 :
    pcp100_odBoxOk 7
      ⟨14385, 14897, 1024, 34, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od7_s1_48 :
    pcp100_odBoxOk 7
      ⟨14897, 15409, 1024, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od7_s1_49 :
    pcp100_odBoxOk 7
      ⟨15409, 15921, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od7_s1_50 :
    pcp100_odBoxOk 7
      ⟨15921, 16433, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od7_s1_51 :
    pcp100_odBoxOk 7
      ⟨16433, 16945, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od7_s1_52 :
    pcp100_odBoxOk 7
      ⟨16945, 17457, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od7_s1_53 :
    pcp100_odBoxOk 7
      ⟨17457, 17969, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od7_s1_54 :
    pcp100_odBoxOk 7
      ⟨17969, 18481, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od7_s1_55 :
    pcp100_odBoxOk 7
      ⟨18481, 18993, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od7_s1_56 :
    pcp100_odBoxOk 7
      ⟨18993, 19505, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od7_s1_57 :
    pcp100_odBoxOk 7
      ⟨19505, 20017, 1024, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od7_s1_58 :
    pcp100_odBoxOk 7
      ⟨20017, 20529, 1024, 29, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp100_od7_s1_59 :
    pcp100_odBoxOk 7
      ⟨20529, 21041, 1024, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp100_od7_s1_60 :
    pcp100_odBoxOk 7
      ⟨21041, 22065, 1024, 28, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od7_s1_61 :
    pcp100_odBoxOk 7
      ⟨22065, 23089, 1024, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od7_s1_62 :
    pcp100_odBoxOk 7
      ⟨23089, 24113, 1024, 26, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od7_s1_63 :
    pcp100_odBoxOk 7
      ⟨24113, 25137, 1024, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp100_od7_s1_64 :
    pcp100_odBoxOk 7
      ⟨25137, 26161, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp100_od7_s1_65 :
    pcp100_odBoxOk 7
      ⟨26161, 27185, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp100_od7_s1_66 :
    pcp100_odBoxOk 7
      ⟨27185, 28209, 1024, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp100_od7_s1_67 :
    pcp100_odBoxOk 7
      ⟨28209, 29233, 1024, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp100_od7_s1_68 :
    pcp100_odBoxOk 7
      ⟨29233, 30257, 1024, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp100_od7_s1_69 :
    pcp100_odBoxOk 7
      ⟨30257, 31281, 1024, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp100_od7_s1_70 :
    pcp100_odBoxOk 7
      ⟨31281, 32305, 1024, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp100_od7_s1_71 :
    pcp100_odBoxOk 7
      ⟨32305, 33329, 1024, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp100_od7_s1_72 :
    pcp100_odBoxOk 7
      ⟨33329, 35377, 1024, 16, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od7_s1_73 :
    pcp100_odBoxOk 7
      ⟨35377, 37425, 1024, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp100_od7_s1_74 :
    pcp100_odBoxOk 7
      ⟨37425, 39473, 1024, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp100_od7_s1_75 :
    pcp100_odBoxOk 7
      ⟨39473, 41521, 1024, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp100_od7_s1_76 :
    pcp100_odBoxOk 7
      ⟨41521, 43569, 1024, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp100_od7_s1_77 :
    pcp100_odBoxOk 7
      ⟨43569, 45617, 1024, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp100_od7_s1_78 :
    pcp100_odBoxOk 7
      ⟨91234, 94769, 2048, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp100_od7_s1_79 :
    pcp100_odBoxOk 7
      ⟨94769, 98304, 2048, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp100_od7_s1_boxes : List OddFastBox :=
  [⟨8723, 8725, 1024, 46, 13, 1, false⟩, ⟨8725, 8729, 1024, 46, 13, 1, false⟩,
   ⟨8729, 8737, 1024, 40, 12, 1, false⟩, ⟨8737, 8753, 1024, 40, 12, 1, false⟩,
   ⟨8753, 8769, 1024, 40, 11, 1, false⟩, ⟨8769, 8785, 1024, 40, 11, 1, false⟩,
   ⟨8785, 8817, 1024, 40, 12, 1, false⟩, ⟨8817, 8849, 1024, 40, 11, 1, false⟩,
   ⟨8849, 8881, 1024, 40, 10, 1, false⟩, ⟨8881, 8913, 1024, 40, 10, 1, false⟩,
   ⟨8913, 8945, 1024, 40, 9, 1, false⟩, ⟨8945, 9009, 1024, 40, 13, 1, false⟩,
   ⟨9009, 9073, 1024, 40, 10, 1, false⟩, ⟨9073, 9137, 1024, 40, 9, 1, false⟩,
   ⟨9137, 9201, 1024, 40, 9, 1, false⟩, ⟨9201, 9265, 1024, 40, 9, 1, false⟩,
   ⟨9265, 9329, 1024, 39, 8, 1, false⟩, ⟨9329, 9393, 1024, 39, 8, 1, false⟩,
   ⟨9393, 9457, 1024, 39, 8, 1, false⟩, ⟨9457, 9521, 1024, 39, 8, 1, false⟩,
   ⟨9521, 9585, 1024, 39, 8, 1, false⟩, ⟨9585, 9649, 1024, 39, 7, 1, false⟩,
   ⟨9649, 9777, 1024, 39, 10, 1, false⟩, ⟨9777, 9905, 1024, 39, 9, 1, false⟩,
   ⟨9905, 10033, 1024, 39, 8, 1, false⟩, ⟨10033, 10161, 1024, 39, 8, 1, false⟩,
   ⟨10161, 10289, 1024, 39, 7, 1, false⟩, ⟨10289, 10417, 1024, 38, 7, 1, false⟩,
   ⟨10417, 10545, 1024, 38, 7, 1, false⟩, ⟨10545, 10673, 1024, 38, 7, 1, false⟩,
   ⟨10673, 10801, 1024, 38, 7, 1, false⟩, ⟨10801, 10929, 1024, 38, 6, 1, false⟩,
   ⟨10929, 11057, 1024, 38, 6, 1, false⟩, ⟨11057, 11185, 1024, 38, 6, 1, false⟩,
   ⟨11185, 11313, 1024, 38, 6, 1, false⟩, ⟨11313, 11569, 1024, 37, 8, 1, false⟩,
   ⟨11569, 11825, 1024, 37, 7, 1, false⟩, ⟨11825, 12081, 1024, 37, 7, 1, false⟩,
   ⟨12081, 12337, 1024, 37, 6, 1, false⟩, ⟨12337, 12593, 1024, 36, 6, 1, false⟩,
   ⟨12593, 12849, 1024, 36, 6, 1, false⟩, ⟨12849, 13105, 1024, 36, 6, 1, false⟩,
   ⟨13105, 13361, 1024, 36, 6, 1, false⟩, ⟨13361, 13617, 1024, 35, 5, 1, false⟩,
   ⟨13617, 13873, 1024, 35, 5, 1, false⟩, ⟨13873, 14129, 1024, 35, 5, 1, false⟩,
   ⟨14129, 14385, 1024, 35, 5, 1, false⟩, ⟨14385, 14897, 1024, 34, 9, 1, false⟩,
   ⟨14897, 15409, 1024, 34, 7, 1, false⟩, ⟨15409, 15921, 1024, 33, 6, 1, false⟩,
   ⟨15921, 16433, 1024, 33, 6, 1, false⟩, ⟨16433, 16945, 1024, 32, 5, 1, false⟩,
   ⟨16945, 17457, 1024, 32, 5, 1, false⟩, ⟨17457, 17969, 1024, 31, 5, 1, false⟩,
   ⟨17969, 18481, 1024, 31, 5, 1, false⟩, ⟨18481, 18993, 1024, 30, 5, 1, false⟩,
   ⟨18993, 19505, 1024, 30, 5, 1, false⟩, ⟨19505, 20017, 1024, 29, 5, 1, false⟩,
   ⟨20017, 20529, 1024, 29, 6, 0, false⟩, ⟨20529, 21041, 1024, 28, 5, 0, false⟩,
   ⟨21041, 22065, 1024, 28, 7, 1, false⟩, ⟨22065, 23089, 1024, 27, 6, 1, false⟩,
   ⟨23089, 24113, 1024, 26, 5, 1, false⟩, ⟨24113, 25137, 1024, 25, 6, 0, false⟩,
   ⟨25137, 26161, 1024, 24, 5, 0, false⟩, ⟨26161, 27185, 1024, 23, 5, 0, false⟩,
   ⟨27185, 28209, 1024, 22, 5, 0, false⟩, ⟨28209, 29233, 1024, 21, 5, 0, false⟩,
   ⟨29233, 30257, 1024, 20, 4, 0, false⟩, ⟨30257, 31281, 1024, 19, 4, 0, false⟩,
   ⟨31281, 32305, 1024, 18, 4, 0, false⟩, ⟨32305, 33329, 1024, 17, 4, 0, false⟩,
   ⟨33329, 35377, 1024, 16, 6, 1, false⟩, ⟨35377, 37425, 1024, 14, 6, 0, false⟩,
   ⟨37425, 39473, 1024, 12, 5, 0, false⟩, ⟨39473, 41521, 1024, 10, 5, 0, false⟩,
   ⟨41521, 43569, 1024, 8, 5, 0, false⟩, ⟨43569, 45617, 1024, 6, 4, 0, false⟩,
   ⟨91234, 94769, 2048, 4, 4, 0, false⟩, ⟨94769, 98304, 2048, 2, 2, 0, false⟩]
theorem pcp100_od7_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp100_pPos pcp100_pNeg pcp100_pPosCol pcp100_pNegCol
      1024 1027 2580 2600 2000 7 48 1 98304 2048 8723 1024 pcp100_od7_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp100_od7_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od7_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od7_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od7_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od7_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od7_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od7_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od7_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od7_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od7_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od7_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od7_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od7_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od7_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od7_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od7_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od7_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od7_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od7_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od7_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od7_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od7_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od7_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od7_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od7_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od7_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od7_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od7_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od7_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od7_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od7_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od7_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od7_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od7_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od7_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od7_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od7_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od7_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od7_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od7_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od7_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od7_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od7_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od7_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od7_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od7_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od7_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od7_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od7_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od7_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od7_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od7_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od7_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od7_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od7_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od7_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od7_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od7_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od7_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od7_s1_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od7_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od7_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od7_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od7_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od7_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od7_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od7_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od7_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od7_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od7_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od7_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od7_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od7_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od7_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od7_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od7_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od7_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od7_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od7_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od7_s1_79 <|
  checkOddSegFast_nil (by decide)

theorem pcp100_od7_s1 :
    OnRect 1024 1027 2580 2600 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp100_alpha 48 1 7
        8723 1024 98304 2048) :=
  pcp100_oddSeg 7 8723 1024 (by decide) 98304 2048 (by decide)
    pcp100_od7_s1_boxes rfl pcp100_od7_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
