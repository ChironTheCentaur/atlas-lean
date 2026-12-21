/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP039Core

/-!
# Parent Odd Continuum Chunk 3 for `[1021/2000,64/125]x[31/25,5/4]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp039_od3_s0_0 :
    pcp039_odBoxOk 3
      ⟨128, 129, 32, 44, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp039_od3_s0_1 :
    pcp039_odBoxOk 3
      ⟨258, 259, 64, 44, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp039_od3_s0_2 :
    pcp039_odBoxOk 3
      ⟨2072, 2073, 512, 50, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp039_od3_s0_3 :
    pcp039_odBoxOk 3
      ⟨4146, 4147, 1024, 50, 16, 5, true⟩ = true := by
  decide +kernel
def pcp039_od3_s0_boxes : List OddFastBox :=
  [⟨128, 129, 32, 44, 14, 4, true⟩, ⟨258, 259, 64, 44, 15, 4, true⟩,
   ⟨2072, 2073, 512, 50, 15, 4, true⟩, ⟨4146, 4147, 1024, 50, 16, 5, true⟩]
theorem pcp039_od3_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp039_pPos pcp039_pNeg pcp039_pPosCol pcp039_pNegCol
      1021 1024 2480 2500 2000 3 48 1 4147 1024 128 32 pcp039_od3_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp039_od3_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od3_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od3_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od3_s0_3 <|
  checkOddSegFast_nil (by decide)

theorem pcp039_od3_s0 :
    OnRect 1021 1024 2480 2500 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp039_alpha 48 1 3
        128 32 4147 1024) :=
  pcp039_oddSeg 3 128 32 (by decide) 4147 1024 (by decide)
    pcp039_od3_s0_boxes rfl pcp039_od3_s0_ok

theorem pcp039_od3_s1_0 :
    pcp039_odBoxOk 3
      ⟨4883, 4885, 1024, 50, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od3_s1_1 :
    pcp039_odBoxOk 3
      ⟨4885, 4889, 1024, 50, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od3_s1_2 :
    pcp039_odBoxOk 3
      ⟨4889, 4897, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od3_s1_3 :
    pcp039_odBoxOk 3
      ⟨4897, 4913, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od3_s1_4 :
    pcp039_odBoxOk 3
      ⟨4913, 4945, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od3_s1_5 :
    pcp039_odBoxOk 3
      ⟨4945, 4977, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od3_s1_6 :
    pcp039_odBoxOk 3
      ⟨4977, 5009, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od3_s1_7 :
    pcp039_odBoxOk 3
      ⟨5009, 5041, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od3_s1_8 :
    pcp039_odBoxOk 3
      ⟨5041, 5073, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od3_s1_9 :
    pcp039_odBoxOk 3
      ⟨5073, 5137, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od3_s1_10 :
    pcp039_odBoxOk 3
      ⟨5137, 5201, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od3_s1_11 :
    pcp039_odBoxOk 3
      ⟨5201, 5265, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od3_s1_12 :
    pcp039_odBoxOk 3
      ⟨5265, 5329, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od3_s1_13 :
    pcp039_odBoxOk 3
      ⟨5329, 5393, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od3_s1_14 :
    pcp039_odBoxOk 3
      ⟨5393, 5457, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od3_s1_15 :
    pcp039_odBoxOk 3
      ⟨5457, 5521, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od3_s1_16 :
    pcp039_odBoxOk 3
      ⟨5521, 5585, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od3_s1_17 :
    pcp039_odBoxOk 3
      ⟨5585, 5649, 1024, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od3_s1_18 :
    pcp039_odBoxOk 3
      ⟨5649, 5777, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od3_s1_19 :
    pcp039_odBoxOk 3
      ⟨5777, 5905, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od3_s1_20 :
    pcp039_odBoxOk 3
      ⟨5905, 6033, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od3_s1_21 :
    pcp039_odBoxOk 3
      ⟨6033, 6161, 1024, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od3_s1_22 :
    pcp039_odBoxOk 3
      ⟨6161, 6289, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od3_s1_23 :
    pcp039_odBoxOk 3
      ⟨6289, 6417, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od3_s1_24 :
    pcp039_odBoxOk 3
      ⟨6417, 6545, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od3_s1_25 :
    pcp039_odBoxOk 3
      ⟨6545, 6673, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od3_s1_26 :
    pcp039_odBoxOk 3
      ⟨6673, 6801, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od3_s1_27 :
    pcp039_odBoxOk 3
      ⟨6801, 6929, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od3_s1_28 :
    pcp039_odBoxOk 3
      ⟨6929, 7057, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od3_s1_29 :
    pcp039_odBoxOk 3
      ⟨7057, 7185, 1024, 42, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od3_s1_30 :
    pcp039_odBoxOk 3
      ⟨7185, 7441, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od3_s1_31 :
    pcp039_odBoxOk 3
      ⟨7441, 7697, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od3_s1_32 :
    pcp039_odBoxOk 3
      ⟨7697, 7953, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od3_s1_33 :
    pcp039_odBoxOk 3
      ⟨7953, 8209, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od3_s1_34 :
    pcp039_odBoxOk 3
      ⟨8209, 8465, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od3_s1_35 :
    pcp039_odBoxOk 3
      ⟨8465, 8721, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od3_s1_36 :
    pcp039_odBoxOk 3
      ⟨8721, 8977, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od3_s1_37 :
    pcp039_odBoxOk 3
      ⟨8977, 9233, 1024, 40, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od3_s1_38 :
    pcp039_odBoxOk 3
      ⟨9233, 9489, 1024, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od3_s1_39 :
    pcp039_odBoxOk 3
      ⟨9489, 9745, 1024, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od3_s1_40 :
    pcp039_odBoxOk 3
      ⟨9745, 10001, 1024, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od3_s1_41 :
    pcp039_odBoxOk 3
      ⟨10001, 10257, 1024, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od3_s1_42 :
    pcp039_odBoxOk 3
      ⟨10257, 10769, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od3_s1_43 :
    pcp039_odBoxOk 3
      ⟨10769, 11281, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od3_s1_44 :
    pcp039_odBoxOk 3
      ⟨11281, 11793, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od3_s1_45 :
    pcp039_odBoxOk 3
      ⟨11793, 12305, 1024, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od3_s1_46 :
    pcp039_odBoxOk 3
      ⟨12305, 12817, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od3_s1_47 :
    pcp039_odBoxOk 3
      ⟨12817, 13329, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od3_s1_48 :
    pcp039_odBoxOk 3
      ⟨13329, 13841, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od3_s1_49 :
    pcp039_odBoxOk 3
      ⟨13841, 14353, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od3_s1_50 :
    pcp039_odBoxOk 3
      ⟨14353, 14865, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od3_s1_51 :
    pcp039_odBoxOk 3
      ⟨14865, 15377, 1024, 34, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp039_od3_s1_52 :
    pcp039_odBoxOk 3
      ⟨15377, 15889, 1024, 33, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp039_od3_s1_53 :
    pcp039_odBoxOk 3
      ⟨15889, 16401, 1024, 33, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp039_od3_s1_54 :
    pcp039_odBoxOk 3
      ⟨16401, 17425, 1024, 32, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od3_s1_55 :
    pcp039_odBoxOk 3
      ⟨17425, 18449, 1024, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od3_s1_56 :
    pcp039_odBoxOk 3
      ⟨18449, 19473, 1024, 30, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp039_od3_s1_57 :
    pcp039_odBoxOk 3
      ⟨19473, 20497, 1024, 29, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp039_od3_s1_58 :
    pcp039_odBoxOk 3
      ⟨20497, 21521, 1024, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp039_od3_s1_59 :
    pcp039_odBoxOk 3
      ⟨21521, 22545, 1024, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp039_od3_s1_60 :
    pcp039_odBoxOk 3
      ⟨22545, 23569, 1024, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp039_od3_s1_61 :
    pcp039_odBoxOk 3
      ⟨23569, 24593, 1024, 25, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp039_od3_s1_62 :
    pcp039_odBoxOk 3
      ⟨24593, 25617, 1024, 24, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp039_od3_s1_63 :
    pcp039_odBoxOk 3
      ⟨25617, 26641, 1024, 23, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp039_od3_s1_64 :
    pcp039_odBoxOk 3
      ⟨26641, 27665, 1024, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp039_od3_s1_65 :
    pcp039_odBoxOk 3
      ⟨27665, 28689, 1024, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp039_od3_s1_66 :
    pcp039_odBoxOk 3
      ⟨28689, 30737, 1024, 20, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp039_od3_s1_67 :
    pcp039_odBoxOk 3
      ⟨30737, 32785, 1024, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp039_od3_s1_68 :
    pcp039_odBoxOk 3
      ⟨32785, 34833, 1024, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp039_od3_s1_69 :
    pcp039_odBoxOk 3
      ⟨34833, 36881, 1024, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp039_od3_s1_70 :
    pcp039_odBoxOk 3
      ⟨36881, 38929, 1024, 12, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp039_od3_s1_71 :
    pcp039_odBoxOk 3
      ⟨38929, 40977, 1024, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp039_od3_s1_72 :
    pcp039_odBoxOk 3
      ⟨40977, 43025, 1024, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp039_od3_s1_73 :
    pcp039_odBoxOk 3
      ⟨43025, 45073, 1024, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp039_od3_s1_74 :
    pcp039_odBoxOk 3
      ⟨90146, 94225, 2048, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp039_od3_s1_75 :
    pcp039_odBoxOk 3
      ⟨94225, 98304, 2048, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp039_od3_s1_boxes : List OddFastBox :=
  [⟨4883, 4885, 1024, 50, 13, 1, false⟩, ⟨4885, 4889, 1024, 50, 13, 1, false⟩,
   ⟨4889, 4897, 1024, 44, 12, 1, false⟩, ⟨4897, 4913, 1024, 44, 12, 1, false⟩,
   ⟨4913, 4945, 1024, 44, 13, 1, false⟩, ⟨4945, 4977, 1024, 44, 11, 1, false⟩,
   ⟨4977, 5009, 1024, 44, 11, 1, false⟩, ⟨5009, 5041, 1024, 44, 11, 1, false⟩,
   ⟨5041, 5073, 1024, 44, 10, 1, false⟩, ⟨5073, 5137, 1024, 44, 12, 1, false⟩,
   ⟨5137, 5201, 1024, 43, 11, 1, false⟩, ⟨5201, 5265, 1024, 43, 10, 1, false⟩,
   ⟨5265, 5329, 1024, 43, 10, 1, false⟩, ⟨5329, 5393, 1024, 43, 9, 1, false⟩,
   ⟨5393, 5457, 1024, 43, 9, 1, false⟩, ⟨5457, 5521, 1024, 43, 9, 1, false⟩,
   ⟨5521, 5585, 1024, 43, 9, 1, false⟩, ⟨5585, 5649, 1024, 43, 8, 1, false⟩,
   ⟨5649, 5777, 1024, 43, 10, 1, false⟩, ⟨5777, 5905, 1024, 43, 9, 1, false⟩,
   ⟨5905, 6033, 1024, 43, 9, 1, false⟩, ⟨6033, 6161, 1024, 43, 8, 1, false⟩,
   ⟨6161, 6289, 1024, 42, 8, 1, false⟩, ⟨6289, 6417, 1024, 42, 7, 1, false⟩,
   ⟨6417, 6545, 1024, 42, 7, 1, false⟩, ⟨6545, 6673, 1024, 42, 7, 1, false⟩,
   ⟨6673, 6801, 1024, 42, 7, 1, false⟩, ⟨6801, 6929, 1024, 42, 7, 1, false⟩,
   ⟨6929, 7057, 1024, 42, 7, 1, false⟩, ⟨7057, 7185, 1024, 42, 6, 1, false⟩,
   ⟨7185, 7441, 1024, 41, 9, 1, false⟩, ⟨7441, 7697, 1024, 41, 7, 1, false⟩,
   ⟨7697, 7953, 1024, 41, 7, 1, false⟩, ⟨7953, 8209, 1024, 41, 7, 1, false⟩,
   ⟨8209, 8465, 1024, 40, 6, 1, false⟩, ⟨8465, 8721, 1024, 40, 6, 1, false⟩,
   ⟨8721, 8977, 1024, 40, 6, 1, false⟩, ⟨8977, 9233, 1024, 40, 5, 1, false⟩,
   ⟨9233, 9489, 1024, 39, 5, 1, false⟩, ⟨9489, 9745, 1024, 39, 5, 1, false⟩,
   ⟨9745, 10001, 1024, 39, 5, 1, false⟩, ⟨10001, 10257, 1024, 39, 5, 1, false⟩,
   ⟨10257, 10769, 1024, 38, 8, 1, false⟩, ⟨10769, 11281, 1024, 38, 7, 1, false⟩,
   ⟨11281, 11793, 1024, 37, 6, 1, false⟩, ⟨11793, 12305, 1024, 37, 5, 1, false⟩,
   ⟨12305, 12817, 1024, 36, 5, 1, false⟩, ⟨12817, 13329, 1024, 36, 5, 1, false⟩,
   ⟨13329, 13841, 1024, 35, 5, 1, false⟩, ⟨13841, 14353, 1024, 35, 5, 1, false⟩,
   ⟨14353, 14865, 1024, 34, 5, 1, false⟩, ⟨14865, 15377, 1024, 34, 8, 0, false⟩,
   ⟨15377, 15889, 1024, 33, 5, 0, false⟩, ⟨15889, 16401, 1024, 33, 5, 0, false⟩,
   ⟨16401, 17425, 1024, 32, 7, 1, false⟩, ⟨17425, 18449, 1024, 31, 6, 1, false⟩,
   ⟨18449, 19473, 1024, 30, 7, 0, false⟩, ⟨19473, 20497, 1024, 29, 6, 0, false⟩,
   ⟨20497, 21521, 1024, 28, 5, 0, false⟩, ⟨21521, 22545, 1024, 27, 5, 0, false⟩,
   ⟨22545, 23569, 1024, 26, 5, 0, false⟩, ⟨23569, 24593, 1024, 25, 4, 0, false⟩,
   ⟨24593, 25617, 1024, 24, 4, 0, false⟩, ⟨25617, 26641, 1024, 23, 4, 0, false⟩,
   ⟨26641, 27665, 1024, 22, 4, 0, false⟩, ⟨27665, 28689, 1024, 21, 4, 0, false⟩,
   ⟨28689, 30737, 1024, 20, 7, 0, false⟩, ⟨30737, 32785, 1024, 18, 5, 0, false⟩,
   ⟨32785, 34833, 1024, 16, 5, 0, false⟩, ⟨34833, 36881, 1024, 14, 5, 0, false⟩,
   ⟨36881, 38929, 1024, 12, 4, 0, false⟩, ⟨38929, 40977, 1024, 10, 4, 0, false⟩,
   ⟨40977, 43025, 1024, 8, 4, 0, false⟩, ⟨43025, 45073, 1024, 6, 4, 0, false⟩,
   ⟨90146, 94225, 2048, 4, 3, 0, false⟩, ⟨94225, 98304, 2048, 2, 2, 0, false⟩]
theorem pcp039_od3_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp039_pPos pcp039_pNeg pcp039_pPosCol pcp039_pNegCol
      1021 1024 2480 2500 2000 3 48 1 98304 2048 4883 1024 pcp039_od3_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp039_od3_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od3_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od3_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od3_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od3_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od3_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od3_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od3_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od3_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od3_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od3_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od3_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od3_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od3_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od3_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od3_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od3_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od3_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od3_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od3_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od3_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od3_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od3_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od3_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od3_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od3_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od3_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od3_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od3_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od3_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od3_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od3_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od3_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od3_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od3_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od3_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od3_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od3_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od3_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od3_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od3_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od3_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od3_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od3_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od3_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od3_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od3_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od3_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od3_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od3_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od3_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od3_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od3_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od3_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od3_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od3_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od3_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od3_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od3_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od3_s1_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od3_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od3_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od3_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od3_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od3_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od3_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od3_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od3_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od3_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od3_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od3_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od3_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od3_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od3_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od3_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od3_s1_75 <|
  checkOddSegFast_nil (by decide)

theorem pcp039_od3_s1 :
    OnRect 1021 1024 2480 2500 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp039_alpha 48 1 3
        4883 1024 98304 2048) :=
  pcp039_oddSeg 3 4883 1024 (by decide) 98304 2048 (by decide)
    pcp039_od3_s1_boxes rfl pcp039_od3_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
