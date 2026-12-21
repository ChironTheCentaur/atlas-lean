/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP081Core

/-!
# Parent Odd Continuum Chunk 5 for `[1021/2000,64/125]x[527/400,531/400]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp081_od5_s0_0 :
    pcp081_odBoxOk 5
      ⟨48, 49, 8, 42, 12, 4, true⟩ = true := by
  decide +kernel
theorem pcp081_od5_s0_1 :
    pcp081_odBoxOk 5
      ⟨98, 99, 16, 42, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp081_od5_s0_2 :
    pcp081_odBoxOk 5
      ⟨99, 100, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp081_od5_s0_3 :
    pcp081_odBoxOk 5
      ⟨100, 101, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp081_od5_s0_4 :
    pcp081_odBoxOk 5
      ⟨101, 102, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp081_od5_s0_5 :
    pcp081_odBoxOk 5
      ⟨102, 103, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp081_od5_s0_6 :
    pcp081_odBoxOk 5
      ⟨103, 104, 16, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp081_od5_s0_7 :
    pcp081_odBoxOk 5
      ⟨208, 209, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od5_s0_8 :
    pcp081_odBoxOk 5
      ⟨209, 210, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od5_s0_9 :
    pcp081_odBoxOk 5
      ⟨210, 211, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od5_s0_10 :
    pcp081_odBoxOk 5
      ⟨211, 212, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od5_s0_11 :
    pcp081_odBoxOk 5
      ⟨212, 213, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od5_s0_12 :
    pcp081_odBoxOk 5
      ⟨213, 214, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od5_s0_13 :
    pcp081_odBoxOk 5
      ⟨214, 215, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od5_s0_14 :
    pcp081_odBoxOk 5
      ⟨215, 216, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od5_s0_15 :
    pcp081_odBoxOk 5
      ⟨216, 217, 32, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od5_s0_16 :
    pcp081_odBoxOk 5
      ⟨434, 435, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od5_s0_17 :
    pcp081_odBoxOk 5
      ⟨435, 436, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od5_s0_18 :
    pcp081_odBoxOk 5
      ⟨436, 437, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od5_s0_19 :
    pcp081_odBoxOk 5
      ⟨437, 438, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od5_s0_20 :
    pcp081_odBoxOk 5
      ⟨438, 439, 64, 42, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od5_s0_21 :
    pcp081_odBoxOk 5
      ⟨878, 879, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od5_s0_22 :
    pcp081_odBoxOk 5
      ⟨1758, 1759, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od5_s0_23 :
    pcp081_odBoxOk 5
      ⟨3518, 3519, 512, 48, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od5_s0_24 :
    pcp081_odBoxOk 5
      ⟨7038, 7039, 1024, 48, 15, 2, false⟩ = true := by
  decide +kernel
theorem pcp081_od5_s0_25 :
    pcp081_odBoxOk 5
      ⟨7039, 7040, 1024, 48, 17, 2, false⟩ = true := by
  decide +kernel
def pcp081_od5_s0_boxes : List OddFastBox :=
  [⟨48, 49, 8, 42, 12, 4, true⟩, ⟨98, 99, 16, 42, 9, 1, true⟩, ⟨99, 100, 16, 42, 10, 1, true⟩,
   ⟨100, 101, 16, 42, 10, 1, true⟩, ⟨101, 102, 16, 42, 11, 1, true⟩,
   ⟨102, 103, 16, 42, 11, 1, true⟩, ⟨103, 104, 16, 42, 12, 1, true⟩,
   ⟨208, 209, 32, 42, 10, 1, false⟩, ⟨209, 210, 32, 42, 10, 1, false⟩,
   ⟨210, 211, 32, 42, 11, 1, false⟩, ⟨211, 212, 32, 42, 11, 1, false⟩,
   ⟨212, 213, 32, 42, 11, 1, false⟩, ⟨213, 214, 32, 42, 11, 1, false⟩,
   ⟨214, 215, 32, 42, 11, 1, false⟩, ⟨215, 216, 32, 42, 12, 1, false⟩,
   ⟨216, 217, 32, 42, 13, 1, false⟩, ⟨434, 435, 64, 42, 11, 1, false⟩,
   ⟨435, 436, 64, 42, 12, 1, false⟩, ⟨436, 437, 64, 42, 12, 1, false⟩,
   ⟨437, 438, 64, 42, 13, 1, false⟩, ⟨438, 439, 64, 42, 15, 1, false⟩,
   ⟨878, 879, 128, 42, 14, 1, false⟩, ⟨1758, 1759, 256, 48, 14, 1, false⟩,
   ⟨3518, 3519, 512, 48, 16, 1, false⟩, ⟨7038, 7039, 1024, 48, 15, 2, false⟩,
   ⟨7039, 7040, 1024, 48, 17, 2, false⟩]
theorem pcp081_od5_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp081_pPos pcp081_pNeg pcp081_pPosCol pcp081_pNegCol
      1021 1024 2635 2655 2000 5 48 1 7040 1024 48 8 pcp081_od5_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp081_od5_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od5_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od5_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od5_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od5_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od5_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od5_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od5_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od5_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od5_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od5_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od5_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od5_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od5_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od5_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od5_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od5_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od5_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od5_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od5_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od5_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od5_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od5_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od5_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od5_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od5_s0_25 <|
  checkOddSegFast_nil (by decide)

theorem pcp081_od5_s0 :
    OnRect 1021 1024 2635 2655 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp081_alpha 48 1 5
        48 8 7040 1024) :=
  pcp081_oddSeg 5 48 8 (by decide) 7040 1024 (by decide)
    pcp081_od5_s0_boxes rfl pcp081_od5_s0_ok

theorem pcp081_od5_s1_0 :
    pcp081_odBoxOk 5
      ⟨3736, 3737, 512, 47, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od5_s1_1 :
    pcp081_odBoxOk 5
      ⟨3737, 3739, 512, 47, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od5_s1_2 :
    pcp081_odBoxOk 5
      ⟨3739, 3743, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od5_s1_3 :
    pcp081_odBoxOk 5
      ⟨3743, 3751, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od5_s1_4 :
    pcp081_odBoxOk 5
      ⟨3751, 3767, 512, 41, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od5_s1_5 :
    pcp081_odBoxOk 5
      ⟨3767, 3783, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od5_s1_6 :
    pcp081_odBoxOk 5
      ⟨3783, 3799, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od5_s1_7 :
    pcp081_odBoxOk 5
      ⟨3799, 3815, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od5_s1_8 :
    pcp081_odBoxOk 5
      ⟨3815, 3831, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od5_s1_9 :
    pcp081_odBoxOk 5
      ⟨3831, 3847, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od5_s1_10 :
    pcp081_odBoxOk 5
      ⟨3847, 3879, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od5_s1_11 :
    pcp081_odBoxOk 5
      ⟨3879, 3911, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od5_s1_12 :
    pcp081_odBoxOk 5
      ⟨3911, 3943, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od5_s1_13 :
    pcp081_odBoxOk 5
      ⟨3943, 3975, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od5_s1_14 :
    pcp081_odBoxOk 5
      ⟨3975, 4007, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od5_s1_15 :
    pcp081_odBoxOk 5
      ⟨4007, 4039, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od5_s1_16 :
    pcp081_odBoxOk 5
      ⟨4039, 4071, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od5_s1_17 :
    pcp081_odBoxOk 5
      ⟨4071, 4103, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od5_s1_18 :
    pcp081_odBoxOk 5
      ⟨4103, 4167, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od5_s1_19 :
    pcp081_odBoxOk 5
      ⟨4167, 4231, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od5_s1_20 :
    pcp081_odBoxOk 5
      ⟨4231, 4295, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od5_s1_21 :
    pcp081_odBoxOk 5
      ⟨4295, 4359, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od5_s1_22 :
    pcp081_odBoxOk 5
      ⟨4359, 4423, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od5_s1_23 :
    pcp081_odBoxOk 5
      ⟨4423, 4487, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od5_s1_24 :
    pcp081_odBoxOk 5
      ⟨4487, 4551, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od5_s1_25 :
    pcp081_odBoxOk 5
      ⟨4551, 4615, 512, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od5_s1_26 :
    pcp081_odBoxOk 5
      ⟨4615, 4679, 512, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od5_s1_27 :
    pcp081_odBoxOk 5
      ⟨4679, 4807, 512, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od5_s1_28 :
    pcp081_odBoxOk 5
      ⟨4807, 4935, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od5_s1_29 :
    pcp081_odBoxOk 5
      ⟨4935, 5063, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od5_s1_30 :
    pcp081_odBoxOk 5
      ⟨5063, 5191, 512, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od5_s1_31 :
    pcp081_odBoxOk 5
      ⟨5191, 5319, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od5_s1_32 :
    pcp081_odBoxOk 5
      ⟨5319, 5447, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od5_s1_33 :
    pcp081_odBoxOk 5
      ⟨5447, 5575, 512, 38, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od5_s1_34 :
    pcp081_odBoxOk 5
      ⟨5575, 5703, 512, 38, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od5_s1_35 :
    pcp081_odBoxOk 5
      ⟨5703, 5831, 512, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od5_s1_36 :
    pcp081_odBoxOk 5
      ⟨5831, 5959, 512, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od5_s1_37 :
    pcp081_odBoxOk 5
      ⟨5959, 6087, 512, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od5_s1_38 :
    pcp081_odBoxOk 5
      ⟨6087, 6343, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od5_s1_39 :
    pcp081_odBoxOk 5
      ⟨6343, 6599, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od5_s1_40 :
    pcp081_odBoxOk 5
      ⟨6599, 6855, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od5_s1_41 :
    pcp081_odBoxOk 5
      ⟨6855, 7111, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od5_s1_42 :
    pcp081_odBoxOk 5
      ⟨7111, 7367, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od5_s1_43 :
    pcp081_odBoxOk 5
      ⟨7367, 7623, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od5_s1_44 :
    pcp081_odBoxOk 5
      ⟨7623, 7879, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od5_s1_45 :
    pcp081_odBoxOk 5
      ⟨7879, 8135, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od5_s1_46 :
    pcp081_odBoxOk 5
      ⟨8135, 8391, 512, 33, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od5_s1_47 :
    pcp081_odBoxOk 5
      ⟨8391, 8647, 512, 32, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp081_od5_s1_48 :
    pcp081_odBoxOk 5
      ⟨8647, 8903, 512, 32, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp081_od5_s1_49 :
    pcp081_odBoxOk 5
      ⟨8903, 9415, 512, 31, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od5_s1_50 :
    pcp081_odBoxOk 5
      ⟨9415, 9927, 512, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od5_s1_51 :
    pcp081_odBoxOk 5
      ⟨9927, 10439, 512, 29, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp081_od5_s1_52 :
    pcp081_odBoxOk 5
      ⟨10439, 10951, 512, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp081_od5_s1_53 :
    pcp081_odBoxOk 5
      ⟨10951, 11463, 512, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp081_od5_s1_54 :
    pcp081_odBoxOk 5
      ⟨11463, 11975, 512, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp081_od5_s1_55 :
    pcp081_odBoxOk 5
      ⟨11975, 12487, 512, 25, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp081_od5_s1_56 :
    pcp081_odBoxOk 5
      ⟨12487, 12999, 512, 24, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp081_od5_s1_57 :
    pcp081_odBoxOk 5
      ⟨12999, 13511, 512, 23, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp081_od5_s1_58 :
    pcp081_odBoxOk 5
      ⟨13511, 14023, 512, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp081_od5_s1_59 :
    pcp081_odBoxOk 5
      ⟨14023, 14535, 512, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp081_od5_s1_60 :
    pcp081_odBoxOk 5
      ⟨14535, 15559, 512, 20, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od5_s1_61 :
    pcp081_odBoxOk 5
      ⟨15559, 16583, 512, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp081_od5_s1_62 :
    pcp081_odBoxOk 5
      ⟨16583, 17607, 512, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp081_od5_s1_63 :
    pcp081_odBoxOk 5
      ⟨17607, 18631, 512, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp081_od5_s1_64 :
    pcp081_odBoxOk 5
      ⟨18631, 19655, 512, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp081_od5_s1_65 :
    pcp081_odBoxOk 5
      ⟨19655, 20679, 512, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp081_od5_s1_66 :
    pcp081_odBoxOk 5
      ⟨20679, 21703, 512, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp081_od5_s1_67 :
    pcp081_odBoxOk 5
      ⟨21703, 22727, 512, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp081_od5_s1_68 :
    pcp081_odBoxOk 5
      ⟨45454, 47303, 1024, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp081_od5_s1_69 :
    pcp081_odBoxOk 5
      ⟨47303, 49152, 1024, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp081_od5_s1_boxes : List OddFastBox :=
  [⟨3736, 3737, 512, 47, 12, 1, false⟩, ⟨3737, 3739, 512, 47, 12, 1, false⟩,
   ⟨3739, 3743, 512, 41, 12, 1, false⟩, ⟨3743, 3751, 512, 41, 12, 1, false⟩,
   ⟨3751, 3767, 512, 41, 15, 1, false⟩, ⟨3767, 3783, 512, 41, 11, 1, false⟩,
   ⟨3783, 3799, 512, 41, 11, 1, false⟩, ⟨3799, 3815, 512, 41, 10, 1, false⟩,
   ⟨3815, 3831, 512, 41, 10, 1, false⟩, ⟨3831, 3847, 512, 41, 9, 1, false⟩,
   ⟨3847, 3879, 512, 41, 11, 1, false⟩, ⟨3879, 3911, 512, 41, 10, 1, false⟩,
   ⟨3911, 3943, 512, 41, 9, 1, false⟩, ⟨3943, 3975, 512, 41, 9, 1, false⟩,
   ⟨3975, 4007, 512, 41, 9, 1, false⟩, ⟨4007, 4039, 512, 41, 8, 1, false⟩,
   ⟨4039, 4071, 512, 41, 8, 1, false⟩, ⟨4071, 4103, 512, 41, 8, 1, false⟩,
   ⟨4103, 4167, 512, 40, 10, 1, false⟩, ⟨4167, 4231, 512, 40, 9, 1, false⟩,
   ⟨4231, 4295, 512, 40, 8, 1, false⟩, ⟨4295, 4359, 512, 40, 7, 1, false⟩,
   ⟨4359, 4423, 512, 40, 7, 1, false⟩, ⟨4423, 4487, 512, 40, 7, 1, false⟩,
   ⟨4487, 4551, 512, 40, 7, 1, false⟩, ⟨4551, 4615, 512, 40, 6, 1, false⟩,
   ⟨4615, 4679, 512, 39, 6, 1, false⟩, ⟨4679, 4807, 512, 39, 10, 1, false⟩,
   ⟨4807, 4935, 512, 39, 7, 1, false⟩, ⟨4935, 5063, 512, 39, 7, 1, false⟩,
   ⟨5063, 5191, 512, 39, 6, 1, false⟩, ⟨5191, 5319, 512, 38, 6, 1, false⟩,
   ⟨5319, 5447, 512, 38, 6, 1, false⟩, ⟨5447, 5575, 512, 38, 5, 1, false⟩,
   ⟨5575, 5703, 512, 38, 5, 1, false⟩, ⟨5703, 5831, 512, 37, 5, 1, false⟩,
   ⟨5831, 5959, 512, 37, 5, 1, false⟩, ⟨5959, 6087, 512, 37, 5, 1, false⟩,
   ⟨6087, 6343, 512, 37, 7, 1, false⟩, ⟨6343, 6599, 512, 36, 6, 1, false⟩,
   ⟨6599, 6855, 512, 36, 6, 1, false⟩, ⟨6855, 7111, 512, 35, 5, 1, false⟩,
   ⟨7111, 7367, 512, 35, 5, 1, false⟩, ⟨7367, 7623, 512, 34, 5, 1, false⟩,
   ⟨7623, 7879, 512, 34, 5, 1, false⟩, ⟨7879, 8135, 512, 33, 5, 1, false⟩,
   ⟨8135, 8391, 512, 33, 4, 1, false⟩, ⟨8391, 8647, 512, 32, 6, 0, false⟩,
   ⟨8647, 8903, 512, 32, 5, 0, false⟩, ⟨8903, 9415, 512, 31, 7, 1, false⟩,
   ⟨9415, 9927, 512, 30, 6, 1, false⟩, ⟨9927, 10439, 512, 29, 6, 0, false⟩,
   ⟨10439, 10951, 512, 28, 5, 0, false⟩, ⟨10951, 11463, 512, 27, 5, 0, false⟩,
   ⟨11463, 11975, 512, 26, 5, 0, false⟩, ⟨11975, 12487, 512, 25, 4, 0, false⟩,
   ⟨12487, 12999, 512, 24, 4, 0, false⟩, ⟨12999, 13511, 512, 23, 4, 0, false⟩,
   ⟨13511, 14023, 512, 22, 4, 0, false⟩, ⟨14023, 14535, 512, 21, 4, 0, false⟩,
   ⟨14535, 15559, 512, 20, 6, 1, false⟩, ⟨15559, 16583, 512, 18, 6, 0, false⟩,
   ⟨16583, 17607, 512, 16, 5, 0, false⟩, ⟨17607, 18631, 512, 14, 5, 0, false⟩,
   ⟨18631, 19655, 512, 12, 5, 0, false⟩, ⟨19655, 20679, 512, 10, 4, 0, false⟩,
   ⟨20679, 21703, 512, 8, 4, 0, false⟩, ⟨21703, 22727, 512, 6, 4, 0, false⟩,
   ⟨45454, 47303, 1024, 4, 3, 0, false⟩, ⟨47303, 49152, 1024, 2, 2, 0, false⟩]
theorem pcp081_od5_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp081_pPos pcp081_pNeg pcp081_pPosCol pcp081_pNegCol
      1021 1024 2635 2655 2000 5 48 1 49152 1024 3736 512 pcp081_od5_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp081_od5_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od5_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od5_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od5_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od5_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od5_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od5_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od5_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od5_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od5_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od5_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od5_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od5_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od5_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od5_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od5_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od5_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od5_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od5_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od5_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od5_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od5_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od5_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od5_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od5_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od5_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od5_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od5_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od5_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od5_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od5_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od5_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od5_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od5_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od5_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od5_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od5_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od5_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od5_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od5_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od5_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od5_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od5_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od5_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od5_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od5_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od5_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od5_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od5_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od5_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od5_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od5_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od5_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od5_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od5_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od5_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od5_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od5_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od5_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od5_s1_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od5_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od5_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od5_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od5_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od5_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od5_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od5_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od5_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od5_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od5_s1_69 <|
  checkOddSegFast_nil (by decide)

theorem pcp081_od5_s1 :
    OnRect 1021 1024 2635 2655 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp081_alpha 48 1 5
        3736 512 49152 1024) :=
  pcp081_oddSeg 5 3736 512 (by decide) 49152 1024 (by decide)
    pcp081_od5_s1_boxes rfl pcp081_od5_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
