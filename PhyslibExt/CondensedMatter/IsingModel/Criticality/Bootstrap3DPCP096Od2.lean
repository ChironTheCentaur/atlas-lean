/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP096Core

/-!
# Parent Odd Continuum Chunk 2 for `[509/1000,1021/2000]x[523/400,527/400]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp096_od2_s0_0 :
    pcp096_odBoxOk 2
      ⟨24, 25, 8, 45, 12, 4, true⟩ = true := by
  decide +kernel
theorem pcp096_od2_s0_1 :
    pcp096_odBoxOk 2
      ⟨50, 51, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp096_od2_s0_2 :
    pcp096_odBoxOk 2
      ⟨51, 52, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp096_od2_s0_3 :
    pcp096_odBoxOk 2
      ⟨104, 105, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp096_od2_s0_4 :
    pcp096_odBoxOk 2
      ⟨105, 106, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp096_od2_s0_5 :
    pcp096_odBoxOk 2
      ⟨212, 213, 64, 45, 16, 4, true⟩ = true := by
  decide +kernel
theorem pcp096_od2_s0_6 :
    pcp096_odBoxOk 2
      ⟨3408, 3409, 1024, 51, 15, 5, true⟩ = true := by
  decide +kernel
def pcp096_od2_s0_boxes : List OddFastBox :=
  [⟨24, 25, 8, 45, 12, 4, true⟩, ⟨50, 51, 16, 45, 11, 1, true⟩, ⟨51, 52, 16, 45, 12, 1, true⟩,
   ⟨104, 105, 32, 45, 12, 1, true⟩, ⟨105, 106, 32, 45, 13, 1, true⟩,
   ⟨212, 213, 64, 45, 16, 4, true⟩, ⟨3408, 3409, 1024, 51, 15, 5, true⟩]
theorem pcp096_od2_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp096_pPos pcp096_pNeg pcp096_pPosCol pcp096_pNegCol
      1018 1021 2615 2635 2000 2 48 1 3409 1024 24 8 pcp096_od2_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp096_od2_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od2_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od2_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od2_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od2_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od2_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od2_s0_6 <|
  checkOddSegFast_nil (by decide)

theorem pcp096_od2_s0 :
    OnRect 1018 1021 2615 2635 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp096_alpha 48 1 2
        24 8 3409 1024) :=
  pcp096_oddSeg 2 24 8 (by decide) 3409 1024 (by decide)
    pcp096_od2_s0_boxes rfl pcp096_od2_s0_ok

theorem pcp096_od2_s1_0 :
    pcp096_odBoxOk 2
      ⟨4993, 4995, 1024, 50, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od2_s1_1 :
    pcp096_odBoxOk 2
      ⟨4995, 4999, 1024, 50, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od2_s1_2 :
    pcp096_odBoxOk 2
      ⟨4999, 5007, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od2_s1_3 :
    pcp096_odBoxOk 2
      ⟨5007, 5023, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od2_s1_4 :
    pcp096_odBoxOk 2
      ⟨5023, 5055, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od2_s1_5 :
    pcp096_odBoxOk 2
      ⟨5055, 5087, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od2_s1_6 :
    pcp096_odBoxOk 2
      ⟨5087, 5119, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od2_s1_7 :
    pcp096_odBoxOk 2
      ⟨5119, 5183, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od2_s1_8 :
    pcp096_odBoxOk 2
      ⟨5183, 5247, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od2_s1_9 :
    pcp096_odBoxOk 2
      ⟨5247, 5311, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od2_s1_10 :
    pcp096_odBoxOk 2
      ⟨5311, 5375, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od2_s1_11 :
    pcp096_odBoxOk 2
      ⟨5375, 5439, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od2_s1_12 :
    pcp096_odBoxOk 2
      ⟨5439, 5503, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od2_s1_13 :
    pcp096_odBoxOk 2
      ⟨5503, 5567, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od2_s1_14 :
    pcp096_odBoxOk 2
      ⟨5567, 5631, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od2_s1_15 :
    pcp096_odBoxOk 2
      ⟨5631, 5695, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od2_s1_16 :
    pcp096_odBoxOk 2
      ⟨5695, 5823, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od2_s1_17 :
    pcp096_odBoxOk 2
      ⟨5823, 5951, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od2_s1_18 :
    pcp096_odBoxOk 2
      ⟨5951, 6079, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od2_s1_19 :
    pcp096_odBoxOk 2
      ⟨6079, 6207, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od2_s1_20 :
    pcp096_odBoxOk 2
      ⟨6207, 6335, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od2_s1_21 :
    pcp096_odBoxOk 2
      ⟨6335, 6463, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od2_s1_22 :
    pcp096_odBoxOk 2
      ⟨6463, 6591, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od2_s1_23 :
    pcp096_odBoxOk 2
      ⟨6591, 6719, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od2_s1_24 :
    pcp096_odBoxOk 2
      ⟨6719, 6847, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od2_s1_25 :
    pcp096_odBoxOk 2
      ⟨6847, 6975, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od2_s1_26 :
    pcp096_odBoxOk 2
      ⟨6975, 7103, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od2_s1_27 :
    pcp096_odBoxOk 2
      ⟨7103, 7231, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od2_s1_28 :
    pcp096_odBoxOk 2
      ⟨7231, 7359, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od2_s1_29 :
    pcp096_odBoxOk 2
      ⟨7359, 7487, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od2_s1_30 :
    pcp096_odBoxOk 2
      ⟨7487, 7615, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od2_s1_31 :
    pcp096_odBoxOk 2
      ⟨7615, 7743, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od2_s1_32 :
    pcp096_odBoxOk 2
      ⟨7743, 7871, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od2_s1_33 :
    pcp096_odBoxOk 2
      ⟨7871, 7999, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od2_s1_34 :
    pcp096_odBoxOk 2
      ⟨7999, 8127, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od2_s1_35 :
    pcp096_odBoxOk 2
      ⟨8127, 8255, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od2_s1_36 :
    pcp096_odBoxOk 2
      ⟨8255, 8383, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od2_s1_37 :
    pcp096_odBoxOk 2
      ⟨8383, 8511, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od2_s1_38 :
    pcp096_odBoxOk 2
      ⟨8511, 8639, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od2_s1_39 :
    pcp096_odBoxOk 2
      ⟨8639, 8767, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od2_s1_40 :
    pcp096_odBoxOk 2
      ⟨8767, 8895, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od2_s1_41 :
    pcp096_odBoxOk 2
      ⟨8895, 9023, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od2_s1_42 :
    pcp096_odBoxOk 2
      ⟨9023, 9279, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od2_s1_43 :
    pcp096_odBoxOk 2
      ⟨9279, 9535, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od2_s1_44 :
    pcp096_odBoxOk 2
      ⟨9535, 9791, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od2_s1_45 :
    pcp096_odBoxOk 2
      ⟨9791, 10047, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od2_s1_46 :
    pcp096_odBoxOk 2
      ⟨10047, 10303, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od2_s1_47 :
    pcp096_odBoxOk 2
      ⟨10303, 10559, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od2_s1_48 :
    pcp096_odBoxOk 2
      ⟨10559, 10815, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od2_s1_49 :
    pcp096_odBoxOk 2
      ⟨10815, 11071, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od2_s1_50 :
    pcp096_odBoxOk 2
      ⟨11071, 11327, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od2_s1_51 :
    pcp096_odBoxOk 2
      ⟨11327, 11583, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od2_s1_52 :
    pcp096_odBoxOk 2
      ⟨11583, 11839, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od2_s1_53 :
    pcp096_odBoxOk 2
      ⟨11839, 12095, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od2_s1_54 :
    pcp096_odBoxOk 2
      ⟨12095, 12351, 1024, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od2_s1_55 :
    pcp096_odBoxOk 2
      ⟨12351, 12607, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od2_s1_56 :
    pcp096_odBoxOk 2
      ⟨12607, 12863, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od2_s1_57 :
    pcp096_odBoxOk 2
      ⟨12863, 13119, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od2_s1_58 :
    pcp096_odBoxOk 2
      ⟨13119, 13631, 1024, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od2_s1_59 :
    pcp096_odBoxOk 2
      ⟨13631, 14143, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od2_s1_60 :
    pcp096_odBoxOk 2
      ⟨14143, 14655, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od2_s1_61 :
    pcp096_odBoxOk 2
      ⟨14655, 15167, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od2_s1_62 :
    pcp096_odBoxOk 2
      ⟨15167, 15679, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od2_s1_63 :
    pcp096_odBoxOk 2
      ⟨15679, 16191, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od2_s1_64 :
    pcp096_odBoxOk 2
      ⟨16191, 16703, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od2_s1_65 :
    pcp096_odBoxOk 2
      ⟨16703, 17215, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od2_s1_66 :
    pcp096_odBoxOk 2
      ⟨17215, 17727, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od2_s1_67 :
    pcp096_odBoxOk 2
      ⟨17727, 18239, 1024, 31, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od2_s1_68 :
    pcp096_odBoxOk 2
      ⟨18239, 19263, 1024, 31, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od2_s1_69 :
    pcp096_odBoxOk 2
      ⟨19263, 20287, 1024, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od2_s1_70 :
    pcp096_odBoxOk 2
      ⟨20287, 21311, 1024, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od2_s1_71 :
    pcp096_odBoxOk 2
      ⟨21311, 22335, 1024, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp096_od2_s1_72 :
    pcp096_odBoxOk 2
      ⟨22335, 23359, 1024, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp096_od2_s1_73 :
    pcp096_odBoxOk 2
      ⟨23359, 24383, 1024, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp096_od2_s1_74 :
    pcp096_odBoxOk 2
      ⟨24383, 25407, 1024, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp096_od2_s1_75 :
    pcp096_odBoxOk 2
      ⟨25407, 26431, 1024, 24, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp096_od2_s1_76 :
    pcp096_odBoxOk 2
      ⟨26431, 27455, 1024, 23, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp096_od2_s1_77 :
    pcp096_odBoxOk 2
      ⟨27455, 29503, 1024, 22, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp096_od2_s1_78 :
    pcp096_odBoxOk 2
      ⟨29503, 31551, 1024, 20, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp096_od2_s1_79 :
    pcp096_odBoxOk 2
      ⟨31551, 33599, 1024, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp096_od2_s1_80 :
    pcp096_odBoxOk 2
      ⟨33599, 35647, 1024, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp096_od2_s1_81 :
    pcp096_odBoxOk 2
      ⟨35647, 37695, 1024, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp096_od2_s1_82 :
    pcp096_odBoxOk 2
      ⟨37695, 39743, 1024, 12, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp096_od2_s1_83 :
    pcp096_odBoxOk 2
      ⟨39743, 41791, 1024, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp096_od2_s1_84 :
    pcp096_odBoxOk 2
      ⟨41791, 43839, 1024, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp096_od2_s1_85 :
    pcp096_odBoxOk 2
      ⟨43839, 45887, 1024, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp096_od2_s1_86 :
    pcp096_odBoxOk 2
      ⟨45887, 49152, 1024, 4, 4, 0, false⟩ = true := by
  decide +kernel
def pcp096_od2_s1_boxes_c0 : List OddFastBox :=
  [⟨4993, 4995, 1024, 50, 12, 1, false⟩, ⟨4995, 4999, 1024, 50, 12, 1, false⟩,
   ⟨4999, 5007, 1024, 44, 12, 1, false⟩, ⟨5007, 5023, 1024, 44, 12, 1, false⟩,
   ⟨5023, 5055, 1024, 44, 12, 1, false⟩, ⟨5055, 5087, 1024, 44, 11, 1, false⟩,
   ⟨5087, 5119, 1024, 44, 11, 1, false⟩, ⟨5119, 5183, 1024, 44, 13, 1, false⟩,
   ⟨5183, 5247, 1024, 43, 11, 1, false⟩, ⟨5247, 5311, 1024, 43, 10, 1, false⟩,
   ⟨5311, 5375, 1024, 43, 10, 1, false⟩, ⟨5375, 5439, 1024, 43, 10, 1, false⟩,
   ⟨5439, 5503, 1024, 43, 9, 1, false⟩, ⟨5503, 5567, 1024, 43, 9, 1, false⟩,
   ⟨5567, 5631, 1024, 43, 9, 1, false⟩, ⟨5631, 5695, 1024, 43, 9, 1, false⟩,
   ⟨5695, 5823, 1024, 43, 11, 1, false⟩, ⟨5823, 5951, 1024, 43, 10, 1, false⟩,
   ⟨5951, 6079, 1024, 43, 9, 1, false⟩, ⟨6079, 6207, 1024, 43, 9, 1, false⟩,
   ⟨6207, 6335, 1024, 42, 9, 1, false⟩, ⟨6335, 6463, 1024, 42, 8, 1, false⟩,
   ⟨6463, 6591, 1024, 42, 8, 1, false⟩, ⟨6591, 6719, 1024, 42, 8, 1, false⟩,
   ⟨6719, 6847, 1024, 42, 8, 1, false⟩, ⟨6847, 6975, 1024, 42, 7, 1, false⟩,
   ⟨6975, 7103, 1024, 42, 7, 1, false⟩, ⟨7103, 7231, 1024, 42, 7, 1, false⟩,
   ⟨7231, 7359, 1024, 41, 7, 1, false⟩, ⟨7359, 7487, 1024, 41, 7, 1, false⟩,
   ⟨7487, 7615, 1024, 41, 7, 1, false⟩, ⟨7615, 7743, 1024, 41, 7, 1, false⟩,
   ⟨7743, 7871, 1024, 41, 7, 1, false⟩, ⟨7871, 7999, 1024, 41, 7, 1, false⟩,
   ⟨7999, 8127, 1024, 41, 7, 1, false⟩, ⟨8127, 8255, 1024, 41, 7, 1, false⟩,
   ⟨8255, 8383, 1024, 40, 7, 1, false⟩, ⟨8383, 8511, 1024, 40, 7, 1, false⟩,
   ⟨8511, 8639, 1024, 40, 7, 1, false⟩, ⟨8639, 8767, 1024, 40, 7, 1, false⟩,
   ⟨8767, 8895, 1024, 40, 7, 1, false⟩, ⟨8895, 9023, 1024, 40, 7, 1, false⟩,
   ⟨9023, 9279, 1024, 40, 10, 1, false⟩, ⟨9279, 9535, 1024, 39, 9, 1, false⟩,
   ⟨9535, 9791, 1024, 39, 8, 1, false⟩, ⟨9791, 10047, 1024, 39, 8, 1, false⟩,
   ⟨10047, 10303, 1024, 39, 7, 1, false⟩, ⟨10303, 10559, 1024, 38, 7, 1, false⟩,
   ⟨10559, 10815, 1024, 38, 7, 1, false⟩, ⟨10815, 11071, 1024, 38, 7, 1, false⟩,
   ⟨11071, 11327, 1024, 38, 7, 1, false⟩, ⟨11327, 11583, 1024, 37, 6, 1, false⟩,
   ⟨11583, 11839, 1024, 37, 6, 1, false⟩, ⟨11839, 12095, 1024, 37, 6, 1, false⟩,
   ⟨12095, 12351, 1024, 37, 5, 1, false⟩, ⟨12351, 12607, 1024, 36, 5, 1, false⟩,
   ⟨12607, 12863, 1024, 36, 5, 1, false⟩, ⟨12863, 13119, 1024, 36, 5, 1, false⟩,
   ⟨13119, 13631, 1024, 36, 8, 1, false⟩, ⟨13631, 14143, 1024, 35, 7, 1, false⟩]
def pcp096_od2_s1_boxes_c1 : List OddFastBox :=
  [⟨14143, 14655, 1024, 35, 6, 1, false⟩, ⟨14655, 15167, 1024, 34, 6, 1, false⟩,
   ⟨15167, 15679, 1024, 34, 5, 1, false⟩, ⟨15679, 16191, 1024, 33, 5, 1, false⟩,
   ⟨16191, 16703, 1024, 33, 5, 1, false⟩, ⟨16703, 17215, 1024, 32, 5, 1, false⟩,
   ⟨17215, 17727, 1024, 32, 5, 1, false⟩, ⟨17727, 18239, 1024, 31, 4, 1, false⟩,
   ⟨18239, 19263, 1024, 31, 7, 1, false⟩, ⟨19263, 20287, 1024, 30, 6, 1, false⟩,
   ⟨20287, 21311, 1024, 29, 5, 1, false⟩, ⟨21311, 22335, 1024, 28, 6, 0, false⟩,
   ⟨22335, 23359, 1024, 27, 5, 0, false⟩, ⟨23359, 24383, 1024, 26, 5, 0, false⟩,
   ⟨24383, 25407, 1024, 25, 5, 0, false⟩, ⟨25407, 26431, 1024, 24, 4, 0, false⟩,
   ⟨26431, 27455, 1024, 23, 4, 0, false⟩, ⟨27455, 29503, 1024, 22, 6, 1, false⟩,
   ⟨29503, 31551, 1024, 20, 6, 0, false⟩, ⟨31551, 33599, 1024, 18, 5, 0, false⟩,
   ⟨33599, 35647, 1024, 16, 5, 0, false⟩, ⟨35647, 37695, 1024, 14, 5, 0, false⟩,
   ⟨37695, 39743, 1024, 12, 4, 0, false⟩, ⟨39743, 41791, 1024, 10, 4, 0, false⟩,
   ⟨41791, 43839, 1024, 8, 4, 0, false⟩, ⟨43839, 45887, 1024, 6, 4, 0, false⟩,
   ⟨45887, 49152, 1024, 4, 4, 0, false⟩]
def pcp096_od2_s1_boxes : List OddFastBox :=
  pcp096_od2_s1_boxes_c0 ++ pcp096_od2_s1_boxes_c1
private theorem pcp096_od2_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp096_pPos pcp096_pNeg pcp096_pPosCol pcp096_pNegCol
      1018 1021 2615 2635 2000 2 48 1 49152 1024
      14143 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp096_pPos pcp096_pNeg pcp096_pPosCol pcp096_pNegCol
      1018 1021 2615 2635 2000 2 48 1 49152 1024
      4993 1024 (pcp096_od2_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp096_od2_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od2_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od2_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od2_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od2_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od2_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od2_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od2_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od2_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od2_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od2_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od2_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od2_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od2_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od2_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od2_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od2_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od2_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od2_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od2_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od2_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od2_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od2_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od2_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od2_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od2_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od2_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od2_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od2_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od2_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od2_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od2_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od2_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od2_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od2_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od2_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od2_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od2_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od2_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od2_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od2_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od2_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od2_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od2_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od2_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od2_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od2_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od2_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od2_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od2_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od2_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od2_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od2_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od2_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od2_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od2_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od2_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od2_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od2_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od2_s1_59 <|
  hr
private theorem pcp096_od2_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp096_pPos pcp096_pNeg pcp096_pPosCol pcp096_pNegCol
      1018 1021 2615 2635 2000 2 48 1 49152 1024
      14143 1024 pcp096_od2_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp096_od2_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od2_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od2_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od2_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od2_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od2_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od2_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od2_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od2_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od2_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od2_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od2_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od2_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od2_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od2_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od2_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od2_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od2_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od2_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od2_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od2_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od2_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od2_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od2_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od2_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od2_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp096_od2_s1_86 <|
  checkOddSegFast_nil (by decide)
theorem pcp096_od2_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp096_pPos pcp096_pNeg pcp096_pPosCol pcp096_pNegCol
      1018 1021 2615 2635 2000 2 48 1 49152 1024
      4993 1024 pcp096_od2_s1_boxes = true :=
  pcp096_od2_s1_ok_s0 <|
  pcp096_od2_s1_ok_last

theorem pcp096_od2_s1 :
    OnRect 1018 1021 2615 2635 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp096_alpha 48 1 2
        4993 1024 49152 1024) :=
  pcp096_oddSeg 2 4993 1024 (by decide) 49152 1024 (by decide)
    pcp096_od2_s1_boxes rfl pcp096_od2_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
