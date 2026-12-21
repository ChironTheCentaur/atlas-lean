/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP027Core

/-!
# Parent Odd Continuum Chunk 1 for `[1027/2000,103/200]x[2199/1600,69/50]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp027_od1_s0_0 :
    pcp027_odBoxOk 1
      ⟨16, 17, 8, 46, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp027_od1_s0_1 :
    pcp027_odBoxOk 1
      ⟨17, 18, 8, 46, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp027_od1_s0_2 :
    pcp027_odBoxOk 1
      ⟨18, 19, 8, 46, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp027_od1_s0_3 :
    pcp027_odBoxOk 1
      ⟨19, 20, 8, 46, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp027_od1_s0_4 :
    pcp027_odBoxOk 1
      ⟨40, 41, 16, 46, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od1_s0_5 :
    pcp027_odBoxOk 1
      ⟨41, 42, 16, 46, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od1_s0_6 :
    pcp027_odBoxOk 1
      ⟨42, 43, 16, 46, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od1_s0_7 :
    pcp027_odBoxOk 1
      ⟨43, 44, 16, 46, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od1_s0_8 :
    pcp027_odBoxOk 1
      ⟨44, 45, 16, 46, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od1_s0_9 :
    pcp027_odBoxOk 1
      ⟨45, 46, 16, 46, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od1_s0_10 :
    pcp027_odBoxOk 1
      ⟨46, 47, 16, 46, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od1_s0_11 :
    pcp027_odBoxOk 1
      ⟨47, 48, 16, 46, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od1_s0_12 :
    pcp027_odBoxOk 1
      ⟨48, 49, 16, 45, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od1_s0_13 :
    pcp027_odBoxOk 1
      ⟨98, 99, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od1_s0_14 :
    pcp027_odBoxOk 1
      ⟨99, 100, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od1_s0_15 :
    pcp027_odBoxOk 1
      ⟨100, 101, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od1_s0_16 :
    pcp027_odBoxOk 1
      ⟨101, 102, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od1_s0_17 :
    pcp027_odBoxOk 1
      ⟨102, 103, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od1_s0_18 :
    pcp027_odBoxOk 1
      ⟨103, 104, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od1_s0_19 :
    pcp027_odBoxOk 1
      ⟨104, 105, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od1_s0_20 :
    pcp027_odBoxOk 1
      ⟨105, 106, 32, 45, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od1_s0_21 :
    pcp027_odBoxOk 1
      ⟨212, 213, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od1_s0_22 :
    pcp027_odBoxOk 1
      ⟨426, 427, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od1_s0_23 :
    pcp027_odBoxOk 1
      ⟨427, 428, 128, 45, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od1_s0_24 :
    pcp027_odBoxOk 1
      ⟨3424, 3425, 1024, 51, 16, 1, false⟩ = true := by
  decide +kernel
def pcp027_od1_s0_boxes : List OddFastBox :=
  [⟨16, 17, 8, 46, 10, 1, true⟩, ⟨17, 18, 8, 46, 10, 1, true⟩, ⟨18, 19, 8, 46, 10, 1, true⟩,
   ⟨19, 20, 8, 46, 11, 1, true⟩, ⟨40, 41, 16, 46, 10, 1, false⟩, ⟨41, 42, 16, 46, 10, 1, false⟩,
   ⟨42, 43, 16, 46, 10, 1, false⟩, ⟨43, 44, 16, 46, 10, 1, false⟩, ⟨44, 45, 16, 46, 11, 1, false⟩,
   ⟨45, 46, 16, 46, 11, 1, false⟩, ⟨46, 47, 16, 46, 11, 1, false⟩, ⟨47, 48, 16, 46, 12, 1, false⟩,
   ⟨48, 49, 16, 45, 12, 1, false⟩, ⟨98, 99, 32, 45, 11, 1, false⟩,
   ⟨99, 100, 32, 45, 11, 1, false⟩, ⟨100, 101, 32, 45, 11, 1, false⟩,
   ⟨101, 102, 32, 45, 12, 1, false⟩, ⟨102, 103, 32, 45, 12, 1, false⟩,
   ⟨103, 104, 32, 45, 12, 1, false⟩, ⟨104, 105, 32, 45, 13, 1, false⟩,
   ⟨105, 106, 32, 45, 14, 1, false⟩, ⟨212, 213, 64, 45, 14, 1, false⟩,
   ⟨426, 427, 128, 45, 14, 1, false⟩, ⟨427, 428, 128, 45, 16, 1, false⟩,
   ⟨3424, 3425, 1024, 51, 16, 1, false⟩]
theorem pcp027_od1_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp027_pPos pcp027_pNeg pcp027_pPosCol pcp027_pNegCol
      4108 4120 10995 11040 8000 1 48 1 3425 1024 16 8 pcp027_od1_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp027_od1_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od1_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od1_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od1_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od1_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od1_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od1_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od1_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od1_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od1_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od1_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od1_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od1_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od1_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od1_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od1_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od1_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od1_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od1_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od1_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od1_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od1_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od1_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od1_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od1_s0_24 <|
  checkOddSegFast_nil (by decide)

theorem pcp027_od1_s0 :
    OnRect 4108 4120 10995 11040 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp027_alpha 48 1 1
        16 8 3425 1024) :=
  pcp027_oddSeg 1 16 8 (by decide) 3425 1024 (by decide)
    pcp027_od1_s0_boxes rfl pcp027_od1_s0_ok

theorem pcp027_od1_s1_0 :
    pcp027_odBoxOk 1
      ⟨3825, 3827, 1024, 51, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od1_s1_1 :
    pcp027_odBoxOk 1
      ⟨3827, 3831, 1024, 51, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od1_s1_2 :
    pcp027_odBoxOk 1
      ⟨3831, 3839, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od1_s1_3 :
    pcp027_odBoxOk 1
      ⟨3839, 3855, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od1_s1_4 :
    pcp027_odBoxOk 1
      ⟨3855, 3887, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od1_s1_5 :
    pcp027_odBoxOk 1
      ⟨3887, 3919, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od1_s1_6 :
    pcp027_odBoxOk 1
      ⟨3919, 3951, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od1_s1_7 :
    pcp027_odBoxOk 1
      ⟨3951, 3983, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od1_s1_8 :
    pcp027_odBoxOk 1
      ⟨3983, 4047, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od1_s1_9 :
    pcp027_odBoxOk 1
      ⟨4047, 4111, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od1_s1_10 :
    pcp027_odBoxOk 1
      ⟨4111, 4175, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od1_s1_11 :
    pcp027_odBoxOk 1
      ⟨4175, 4239, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od1_s1_12 :
    pcp027_odBoxOk 1
      ⟨4239, 4303, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od1_s1_13 :
    pcp027_odBoxOk 1
      ⟨4303, 4367, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od1_s1_14 :
    pcp027_odBoxOk 1
      ⟨4367, 4431, 1024, 44, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od1_s1_15 :
    pcp027_odBoxOk 1
      ⟨4431, 4559, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od1_s1_16 :
    pcp027_odBoxOk 1
      ⟨4559, 4687, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od1_s1_17 :
    pcp027_odBoxOk 1
      ⟨4687, 4815, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od1_s1_18 :
    pcp027_odBoxOk 1
      ⟨4815, 4943, 1024, 44, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od1_s1_19 :
    pcp027_odBoxOk 1
      ⟨4943, 5071, 1024, 44, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od1_s1_20 :
    pcp027_odBoxOk 1
      ⟨5071, 5199, 1024, 44, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od1_s1_21 :
    pcp027_odBoxOk 1
      ⟨5199, 5327, 1024, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od1_s1_22 :
    pcp027_odBoxOk 1
      ⟨5327, 5455, 1024, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od1_s1_23 :
    pcp027_odBoxOk 1
      ⟨5455, 5583, 1024, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od1_s1_24 :
    pcp027_odBoxOk 1
      ⟨5583, 5711, 1024, 43, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od1_s1_25 :
    pcp027_odBoxOk 1
      ⟨5711, 5967, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od1_s1_26 :
    pcp027_odBoxOk 1
      ⟨5967, 6223, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od1_s1_27 :
    pcp027_odBoxOk 1
      ⟨6223, 6479, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od1_s1_28 :
    pcp027_odBoxOk 1
      ⟨6479, 6735, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od1_s1_29 :
    pcp027_odBoxOk 1
      ⟨6735, 6991, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od1_s1_30 :
    pcp027_odBoxOk 1
      ⟨6991, 7247, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od1_s1_31 :
    pcp027_odBoxOk 1
      ⟨7247, 7503, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od1_s1_32 :
    pcp027_odBoxOk 1
      ⟨7503, 7759, 1024, 41, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od1_s1_33 :
    pcp027_odBoxOk 1
      ⟨7759, 8015, 1024, 41, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od1_s1_34 :
    pcp027_odBoxOk 1
      ⟨8015, 8271, 1024, 41, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od1_s1_35 :
    pcp027_odBoxOk 1
      ⟨8271, 8527, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od1_s1_36 :
    pcp027_odBoxOk 1
      ⟨8527, 8783, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od1_s1_37 :
    pcp027_odBoxOk 1
      ⟨8783, 9039, 1024, 40, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od1_s1_38 :
    pcp027_odBoxOk 1
      ⟨9039, 9295, 1024, 40, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od1_s1_39 :
    pcp027_odBoxOk 1
      ⟨9295, 9551, 1024, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od1_s1_40 :
    pcp027_odBoxOk 1
      ⟨9551, 9807, 1024, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od1_s1_41 :
    pcp027_odBoxOk 1
      ⟨9807, 10063, 1024, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od1_s1_42 :
    pcp027_odBoxOk 1
      ⟨10063, 10575, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od1_s1_43 :
    pcp027_odBoxOk 1
      ⟨10575, 11087, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od1_s1_44 :
    pcp027_odBoxOk 1
      ⟨11087, 11599, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od1_s1_45 :
    pcp027_odBoxOk 1
      ⟨11599, 12111, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od1_s1_46 :
    pcp027_odBoxOk 1
      ⟨12111, 12623, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od1_s1_47 :
    pcp027_odBoxOk 1
      ⟨12623, 13135, 1024, 36, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od1_s1_48 :
    pcp027_odBoxOk 1
      ⟨13135, 13647, 1024, 36, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od1_s1_49 :
    pcp027_odBoxOk 1
      ⟨13647, 14159, 1024, 35, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od1_s1_50 :
    pcp027_odBoxOk 1
      ⟨14159, 14671, 1024, 35, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od1_s1_51 :
    pcp027_odBoxOk 1
      ⟨14671, 15183, 1024, 34, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od1_s1_52 :
    pcp027_odBoxOk 1
      ⟨15183, 15695, 1024, 34, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od1_s1_53 :
    pcp027_odBoxOk 1
      ⟨15695, 16207, 1024, 33, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od1_s1_54 :
    pcp027_odBoxOk 1
      ⟨16207, 16719, 1024, 33, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od1_s1_55 :
    pcp027_odBoxOk 1
      ⟨16719, 17743, 1024, 32, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od1_s1_56 :
    pcp027_odBoxOk 1
      ⟨17743, 18767, 1024, 31, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od1_s1_57 :
    pcp027_odBoxOk 1
      ⟨18767, 19791, 1024, 30, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od1_s1_58 :
    pcp027_odBoxOk 1
      ⟨19791, 20815, 1024, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od1_s1_59 :
    pcp027_odBoxOk 1
      ⟨20815, 21839, 1024, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od1_s1_60 :
    pcp027_odBoxOk 1
      ⟨21839, 22863, 1024, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od1_s1_61 :
    pcp027_odBoxOk 1
      ⟨22863, 23887, 1024, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od1_s1_62 :
    pcp027_odBoxOk 1
      ⟨23887, 24911, 1024, 25, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od1_s1_63 :
    pcp027_odBoxOk 1
      ⟨24911, 25935, 1024, 24, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od1_s1_64 :
    pcp027_odBoxOk 1
      ⟨25935, 26959, 1024, 23, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od1_s1_65 :
    pcp027_odBoxOk 1
      ⟨26959, 27983, 1024, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od1_s1_66 :
    pcp027_odBoxOk 1
      ⟨27983, 30031, 1024, 21, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od1_s1_67 :
    pcp027_odBoxOk 1
      ⟨30031, 32079, 1024, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od1_s1_68 :
    pcp027_odBoxOk 1
      ⟨32079, 34127, 1024, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od1_s1_69 :
    pcp027_odBoxOk 1
      ⟨34127, 36175, 1024, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od1_s1_70 :
    pcp027_odBoxOk 1
      ⟨36175, 38223, 1024, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od1_s1_71 :
    pcp027_odBoxOk 1
      ⟨38223, 40271, 1024, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od1_s1_72 :
    pcp027_odBoxOk 1
      ⟨40271, 42319, 1024, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od1_s1_73 :
    pcp027_odBoxOk 1
      ⟨42319, 44367, 1024, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od1_s1_74 :
    pcp027_odBoxOk 1
      ⟨44367, 46415, 1024, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od1_s1_75 :
    pcp027_odBoxOk 1
      ⟨46415, 49152, 1024, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp027_od1_s1_boxes : List OddFastBox :=
  [⟨3825, 3827, 1024, 51, 14, 1, false⟩, ⟨3827, 3831, 1024, 51, 14, 1, false⟩,
   ⟨3831, 3839, 1024, 45, 14, 1, false⟩, ⟨3839, 3855, 1024, 45, 13, 1, false⟩,
   ⟨3855, 3887, 1024, 45, 14, 1, false⟩, ⟨3887, 3919, 1024, 45, 12, 1, false⟩,
   ⟨3919, 3951, 1024, 45, 12, 1, false⟩, ⟨3951, 3983, 1024, 45, 11, 1, false⟩,
   ⟨3983, 4047, 1024, 45, 12, 1, false⟩, ⟨4047, 4111, 1024, 45, 11, 1, false⟩,
   ⟨4111, 4175, 1024, 44, 11, 1, false⟩, ⟨4175, 4239, 1024, 44, 10, 1, false⟩,
   ⟨4239, 4303, 1024, 44, 10, 1, false⟩, ⟨4303, 4367, 1024, 44, 10, 1, false⟩,
   ⟨4367, 4431, 1024, 44, 9, 1, false⟩, ⟨4431, 4559, 1024, 44, 11, 1, false⟩,
   ⟨4559, 4687, 1024, 44, 10, 1, false⟩, ⟨4687, 4815, 1024, 44, 10, 1, false⟩,
   ⟨4815, 4943, 1024, 44, 9, 1, false⟩, ⟨4943, 5071, 1024, 44, 9, 1, false⟩,
   ⟨5071, 5199, 1024, 44, 8, 1, false⟩, ⟨5199, 5327, 1024, 43, 8, 1, false⟩,
   ⟨5327, 5455, 1024, 43, 8, 1, false⟩, ⟨5455, 5583, 1024, 43, 8, 1, false⟩,
   ⟨5583, 5711, 1024, 43, 7, 1, false⟩, ⟨5711, 5967, 1024, 43, 10, 1, false⟩,
   ⟨5967, 6223, 1024, 43, 9, 1, false⟩, ⟨6223, 6479, 1024, 42, 8, 1, false⟩,
   ⟨6479, 6735, 1024, 42, 8, 1, false⟩, ⟨6735, 6991, 1024, 42, 7, 1, false⟩,
   ⟨6991, 7247, 1024, 42, 7, 1, false⟩, ⟨7247, 7503, 1024, 41, 7, 1, false⟩,
   ⟨7503, 7759, 1024, 41, 6, 1, false⟩, ⟨7759, 8015, 1024, 41, 6, 1, false⟩,
   ⟨8015, 8271, 1024, 41, 6, 1, false⟩, ⟨8271, 8527, 1024, 40, 6, 1, false⟩,
   ⟨8527, 8783, 1024, 40, 6, 1, false⟩, ⟨8783, 9039, 1024, 40, 5, 1, false⟩,
   ⟨9039, 9295, 1024, 40, 5, 1, false⟩, ⟨9295, 9551, 1024, 39, 5, 1, false⟩,
   ⟨9551, 9807, 1024, 39, 5, 1, false⟩, ⟨9807, 10063, 1024, 39, 5, 1, false⟩,
   ⟨10063, 10575, 1024, 39, 8, 1, false⟩, ⟨10575, 11087, 1024, 38, 7, 1, false⟩,
   ⟨11087, 11599, 1024, 38, 6, 1, false⟩, ⟨11599, 12111, 1024, 37, 6, 1, false⟩,
   ⟨12111, 12623, 1024, 37, 6, 1, false⟩, ⟨12623, 13135, 1024, 36, 6, 0, false⟩,
   ⟨13135, 13647, 1024, 36, 6, 0, false⟩, ⟨13647, 14159, 1024, 35, 5, 0, false⟩,
   ⟨14159, 14671, 1024, 35, 5, 0, false⟩, ⟨14671, 15183, 1024, 34, 5, 0, false⟩,
   ⟨15183, 15695, 1024, 34, 5, 0, false⟩, ⟨15695, 16207, 1024, 33, 5, 0, false⟩,
   ⟨16207, 16719, 1024, 33, 4, 0, false⟩, ⟨16719, 17743, 1024, 32, 8, 1, false⟩,
   ⟨17743, 18767, 1024, 31, 7, 0, false⟩, ⟨18767, 19791, 1024, 30, 6, 0, false⟩,
   ⟨19791, 20815, 1024, 29, 5, 0, false⟩, ⟨20815, 21839, 1024, 28, 5, 0, false⟩,
   ⟨21839, 22863, 1024, 27, 5, 0, false⟩, ⟨22863, 23887, 1024, 26, 5, 0, false⟩,
   ⟨23887, 24911, 1024, 25, 4, 0, false⟩, ⟨24911, 25935, 1024, 24, 4, 0, false⟩,
   ⟨25935, 26959, 1024, 23, 4, 0, false⟩, ⟨26959, 27983, 1024, 22, 4, 0, false⟩,
   ⟨27983, 30031, 1024, 21, 7, 0, false⟩, ⟨30031, 32079, 1024, 19, 6, 0, false⟩,
   ⟨32079, 34127, 1024, 17, 5, 0, false⟩, ⟨34127, 36175, 1024, 15, 5, 0, false⟩,
   ⟨36175, 38223, 1024, 13, 5, 0, false⟩, ⟨38223, 40271, 1024, 11, 5, 0, false⟩,
   ⟨40271, 42319, 1024, 9, 4, 0, false⟩, ⟨42319, 44367, 1024, 7, 4, 0, false⟩,
   ⟨44367, 46415, 1024, 5, 4, 0, false⟩, ⟨46415, 49152, 1024, 3, 3, 0, false⟩]
theorem pcp027_od1_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp027_pPos pcp027_pNeg pcp027_pPosCol pcp027_pNegCol
      4108 4120 10995 11040 8000 1 48 1 49152 1024 3825 1024 pcp027_od1_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp027_od1_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od1_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od1_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od1_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od1_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od1_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od1_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od1_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od1_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od1_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od1_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od1_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od1_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od1_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od1_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od1_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od1_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od1_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od1_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od1_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od1_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od1_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od1_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od1_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od1_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od1_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od1_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od1_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od1_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od1_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od1_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od1_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od1_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od1_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od1_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od1_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od1_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od1_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od1_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od1_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od1_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od1_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od1_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od1_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od1_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od1_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od1_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od1_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od1_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od1_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od1_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od1_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od1_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od1_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od1_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od1_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od1_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od1_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od1_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od1_s1_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od1_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od1_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od1_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od1_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od1_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od1_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od1_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od1_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od1_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od1_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od1_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od1_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od1_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od1_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od1_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od1_s1_75 <|
  checkOddSegFast_nil (by decide)

theorem pcp027_od1_s1 :
    OnRect 4108 4120 10995 11040 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp027_alpha 48 1 1
        3825 1024 49152 1024) :=
  pcp027_oddSeg 1 3825 1024 (by decide) 49152 1024 (by decide)
    pcp027_od1_s1_boxes rfl pcp027_od1_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
