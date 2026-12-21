/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP016Core

/-!
# Parent Odd Continuum Chunk 1 for `[103/200,517/1000]x[7/5,701/500]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp016_od1_s0_0 :
    pcp016_odBoxOk 1
      ⟨16, 17, 8, 46, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp016_od1_s0_1 :
    pcp016_odBoxOk 1
      ⟨17, 18, 8, 46, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp016_od1_s0_2 :
    pcp016_odBoxOk 1
      ⟨18, 19, 8, 46, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp016_od1_s0_3 :
    pcp016_odBoxOk 1
      ⟨19, 20, 8, 46, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp016_od1_s0_4 :
    pcp016_odBoxOk 1
      ⟨40, 41, 16, 46, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s0_5 :
    pcp016_odBoxOk 1
      ⟨41, 42, 16, 46, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s0_6 :
    pcp016_odBoxOk 1
      ⟨42, 43, 16, 46, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s0_7 :
    pcp016_odBoxOk 1
      ⟨43, 44, 16, 46, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s0_8 :
    pcp016_odBoxOk 1
      ⟨44, 45, 16, 46, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s0_9 :
    pcp016_odBoxOk 1
      ⟨45, 46, 16, 46, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s0_10 :
    pcp016_odBoxOk 1
      ⟨46, 47, 16, 46, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s0_11 :
    pcp016_odBoxOk 1
      ⟨94, 95, 32, 46, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s0_12 :
    pcp016_odBoxOk 1
      ⟨95, 96, 32, 46, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s0_13 :
    pcp016_odBoxOk 1
      ⟨96, 97, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s0_14 :
    pcp016_odBoxOk 1
      ⟨97, 98, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s0_15 :
    pcp016_odBoxOk 1
      ⟨98, 99, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s0_16 :
    pcp016_odBoxOk 1
      ⟨99, 100, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s0_17 :
    pcp016_odBoxOk 1
      ⟨100, 101, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s0_18 :
    pcp016_odBoxOk 1
      ⟨101, 102, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s0_19 :
    pcp016_odBoxOk 1
      ⟨102, 103, 32, 45, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s0_20 :
    pcp016_odBoxOk 1
      ⟨206, 207, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s0_21 :
    pcp016_odBoxOk 1
      ⟨207, 208, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s0_22 :
    pcp016_odBoxOk 1
      ⟨208, 209, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s0_23 :
    pcp016_odBoxOk 1
      ⟨418, 419, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s0_24 :
    pcp016_odBoxOk 1
      ⟨419, 420, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s0_25 :
    pcp016_odBoxOk 1
      ⟨840, 841, 256, 51, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s0_26 :
    pcp016_odBoxOk 1
      ⟨3364, 3365, 1024, 51, 17, 1, false⟩ = true := by
  decide +kernel
def pcp016_od1_s0_boxes : List OddFastBox :=
  [⟨16, 17, 8, 46, 10, 1, true⟩, ⟨17, 18, 8, 46, 10, 1, true⟩, ⟨18, 19, 8, 46, 11, 1, true⟩,
   ⟨19, 20, 8, 46, 12, 1, true⟩, ⟨40, 41, 16, 46, 11, 1, false⟩, ⟨41, 42, 16, 46, 11, 1, false⟩,
   ⟨42, 43, 16, 46, 11, 1, false⟩, ⟨43, 44, 16, 46, 11, 1, false⟩, ⟨44, 45, 16, 46, 12, 1, false⟩,
   ⟨45, 46, 16, 46, 12, 1, false⟩, ⟨46, 47, 16, 46, 13, 1, false⟩, ⟨94, 95, 32, 46, 11, 1, false⟩,
   ⟨95, 96, 32, 46, 11, 1, false⟩, ⟨96, 97, 32, 45, 11, 1, false⟩, ⟨97, 98, 32, 45, 11, 1, false⟩,
   ⟨98, 99, 32, 45, 11, 1, false⟩, ⟨99, 100, 32, 45, 12, 1, false⟩,
   ⟨100, 101, 32, 45, 12, 1, false⟩, ⟨101, 102, 32, 45, 13, 1, false⟩,
   ⟨102, 103, 32, 45, 14, 1, false⟩, ⟨206, 207, 64, 45, 13, 1, false⟩,
   ⟨207, 208, 64, 45, 13, 1, false⟩, ⟨208, 209, 64, 45, 14, 1, false⟩,
   ⟨418, 419, 128, 45, 14, 1, false⟩, ⟨419, 420, 128, 45, 15, 1, false⟩,
   ⟨840, 841, 256, 51, 16, 1, false⟩, ⟨3364, 3365, 1024, 51, 17, 1, false⟩]
theorem pcp016_od1_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp016_pPos pcp016_pNeg pcp016_pPosCol pcp016_pNegCol
      515 517 1400 1402 1000 1 48 1 3365 1024 16 8 pcp016_od1_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s0_26 <|
  checkOddSegFast_nil (by decide)

theorem pcp016_od1_s0 :
    OnRect 515 517 1400 1402 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp016_alpha 48 1 1
        16 8 3365 1024) :=
  pcp016_oddSeg 1 16 8 (by decide) 3365 1024 (by decide)
    pcp016_od1_s0_boxes rfl pcp016_od1_s0_ok

theorem pcp016_od1_s1_0 :
    pcp016_odBoxOk 1
      ⟨3477, 3479, 1024, 51, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s1_1 :
    pcp016_odBoxOk 1
      ⟨3479, 3483, 1024, 51, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s1_2 :
    pcp016_odBoxOk 1
      ⟨3483, 3491, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s1_3 :
    pcp016_odBoxOk 1
      ⟨3491, 3507, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s1_4 :
    pcp016_odBoxOk 1
      ⟨3507, 3523, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s1_5 :
    pcp016_odBoxOk 1
      ⟨3523, 3539, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s1_6 :
    pcp016_odBoxOk 1
      ⟨3539, 3571, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s1_7 :
    pcp016_odBoxOk 1
      ⟨3571, 3603, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s1_8 :
    pcp016_odBoxOk 1
      ⟨3603, 3635, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s1_9 :
    pcp016_odBoxOk 1
      ⟨3635, 3667, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s1_10 :
    pcp016_odBoxOk 1
      ⟨3667, 3699, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s1_11 :
    pcp016_odBoxOk 1
      ⟨3699, 3763, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s1_12 :
    pcp016_odBoxOk 1
      ⟨3763, 3827, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s1_13 :
    pcp016_odBoxOk 1
      ⟨3827, 3891, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s1_14 :
    pcp016_odBoxOk 1
      ⟨3891, 3955, 1024, 45, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s1_15 :
    pcp016_odBoxOk 1
      ⟨3955, 4019, 1024, 45, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s1_16 :
    pcp016_odBoxOk 1
      ⟨4019, 4083, 1024, 45, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s1_17 :
    pcp016_odBoxOk 1
      ⟨4083, 4147, 1024, 45, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s1_18 :
    pcp016_odBoxOk 1
      ⟨4147, 4275, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s1_19 :
    pcp016_odBoxOk 1
      ⟨4275, 4403, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s1_20 :
    pcp016_odBoxOk 1
      ⟨4403, 4531, 1024, 44, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s1_21 :
    pcp016_odBoxOk 1
      ⟨4531, 4659, 1024, 44, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s1_22 :
    pcp016_odBoxOk 1
      ⟨4659, 4787, 1024, 44, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s1_23 :
    pcp016_odBoxOk 1
      ⟨4787, 4915, 1024, 44, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s1_24 :
    pcp016_odBoxOk 1
      ⟨4915, 5043, 1024, 44, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s1_25 :
    pcp016_odBoxOk 1
      ⟨5043, 5171, 1024, 44, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s1_26 :
    pcp016_odBoxOk 1
      ⟨5171, 5299, 1024, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s1_27 :
    pcp016_odBoxOk 1
      ⟨5299, 5427, 1024, 43, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s1_28 :
    pcp016_odBoxOk 1
      ⟨5427, 5683, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s1_29 :
    pcp016_odBoxOk 1
      ⟨5683, 5939, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s1_30 :
    pcp016_odBoxOk 1
      ⟨5939, 6195, 1024, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s1_31 :
    pcp016_odBoxOk 1
      ⟨6195, 6451, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s1_32 :
    pcp016_odBoxOk 1
      ⟨6451, 6707, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s1_33 :
    pcp016_odBoxOk 1
      ⟨6707, 6963, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s1_34 :
    pcp016_odBoxOk 1
      ⟨6963, 7219, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s1_35 :
    pcp016_odBoxOk 1
      ⟨7219, 7475, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s1_36 :
    pcp016_odBoxOk 1
      ⟨7475, 7731, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s1_37 :
    pcp016_odBoxOk 1
      ⟨7731, 7987, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s1_38 :
    pcp016_odBoxOk 1
      ⟨7987, 8243, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s1_39 :
    pcp016_odBoxOk 1
      ⟨8243, 8499, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s1_40 :
    pcp016_odBoxOk 1
      ⟨8499, 8755, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s1_41 :
    pcp016_odBoxOk 1
      ⟨8755, 9011, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s1_42 :
    pcp016_odBoxOk 1
      ⟨9011, 9267, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s1_43 :
    pcp016_odBoxOk 1
      ⟨9267, 9523, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s1_44 :
    pcp016_odBoxOk 1
      ⟨9523, 9779, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s1_45 :
    pcp016_odBoxOk 1
      ⟨9779, 10035, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s1_46 :
    pcp016_odBoxOk 1
      ⟨10035, 10291, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s1_47 :
    pcp016_odBoxOk 1
      ⟨10291, 10547, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s1_48 :
    pcp016_odBoxOk 1
      ⟨10547, 10803, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s1_49 :
    pcp016_odBoxOk 1
      ⟨10803, 11059, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s1_50 :
    pcp016_odBoxOk 1
      ⟨11059, 11315, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s1_51 :
    pcp016_odBoxOk 1
      ⟨11315, 11571, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s1_52 :
    pcp016_odBoxOk 1
      ⟨11571, 11827, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s1_53 :
    pcp016_odBoxOk 1
      ⟨11827, 12083, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s1_54 :
    pcp016_odBoxOk 1
      ⟨12083, 12339, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s1_55 :
    pcp016_odBoxOk 1
      ⟨12339, 12595, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s1_56 :
    pcp016_odBoxOk 1
      ⟨12595, 12851, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s1_57 :
    pcp016_odBoxOk 1
      ⟨12851, 13107, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s1_58 :
    pcp016_odBoxOk 1
      ⟨13107, 13363, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s1_59 :
    pcp016_odBoxOk 1
      ⟨13363, 13619, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s1_60 :
    pcp016_odBoxOk 1
      ⟨13619, 13875, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s1_61 :
    pcp016_odBoxOk 1
      ⟨13875, 14131, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s1_62 :
    pcp016_odBoxOk 1
      ⟨14131, 14387, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s1_63 :
    pcp016_odBoxOk 1
      ⟨14387, 14643, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s1_64 :
    pcp016_odBoxOk 1
      ⟨14643, 14899, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s1_65 :
    pcp016_odBoxOk 1
      ⟨14899, 15411, 1024, 34, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s1_66 :
    pcp016_odBoxOk 1
      ⟨15411, 15923, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s1_67 :
    pcp016_odBoxOk 1
      ⟨15923, 16435, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s1_68 :
    pcp016_odBoxOk 1
      ⟨16435, 16947, 1024, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s1_69 :
    pcp016_odBoxOk 1
      ⟨16947, 17459, 1024, 32, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s1_70 :
    pcp016_odBoxOk 1
      ⟨17459, 17971, 1024, 31, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s1_71 :
    pcp016_odBoxOk 1
      ⟨17971, 18483, 1024, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s1_72 :
    pcp016_odBoxOk 1
      ⟨18483, 18995, 1024, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s1_73 :
    pcp016_odBoxOk 1
      ⟨18995, 19507, 1024, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s1_74 :
    pcp016_odBoxOk 1
      ⟨19507, 20019, 1024, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s1_75 :
    pcp016_odBoxOk 1
      ⟨20019, 20531, 1024, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s1_76 :
    pcp016_odBoxOk 1
      ⟨20531, 21043, 1024, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s1_77 :
    pcp016_odBoxOk 1
      ⟨21043, 21555, 1024, 28, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s1_78 :
    pcp016_odBoxOk 1
      ⟨21555, 22067, 1024, 27, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s1_79 :
    pcp016_odBoxOk 1
      ⟨22067, 23091, 1024, 27, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s1_80 :
    pcp016_odBoxOk 1
      ⟨23091, 24115, 1024, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s1_81 :
    pcp016_odBoxOk 1
      ⟨24115, 25139, 1024, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s1_82 :
    pcp016_odBoxOk 1
      ⟨25139, 26163, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s1_83 :
    pcp016_odBoxOk 1
      ⟨26163, 27187, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s1_84 :
    pcp016_odBoxOk 1
      ⟨27187, 28211, 1024, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s1_85 :
    pcp016_odBoxOk 1
      ⟨28211, 29235, 1024, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s1_86 :
    pcp016_odBoxOk 1
      ⟨29235, 30259, 1024, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s1_87 :
    pcp016_odBoxOk 1
      ⟨30259, 31283, 1024, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s1_88 :
    pcp016_odBoxOk 1
      ⟨31283, 32307, 1024, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s1_89 :
    pcp016_odBoxOk 1
      ⟨32307, 33331, 1024, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s1_90 :
    pcp016_odBoxOk 1
      ⟨33331, 34355, 1024, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s1_91 :
    pcp016_odBoxOk 1
      ⟨34355, 35379, 1024, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s1_92 :
    pcp016_odBoxOk 1
      ⟨35379, 36403, 1024, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s1_93 :
    pcp016_odBoxOk 1
      ⟨36403, 38451, 1024, 13, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s1_94 :
    pcp016_odBoxOk 1
      ⟨38451, 40499, 1024, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s1_95 :
    pcp016_odBoxOk 1
      ⟨40499, 42547, 1024, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s1_96 :
    pcp016_odBoxOk 1
      ⟨42547, 44595, 1024, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s1_97 :
    pcp016_odBoxOk 1
      ⟨44595, 46643, 1024, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od1_s1_98 :
    pcp016_odBoxOk 1
      ⟨46643, 49152, 1024, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp016_od1_s1_boxes_c0 : List OddFastBox :=
  [⟨3477, 3479, 1024, 51, 14, 1, false⟩, ⟨3479, 3483, 1024, 51, 14, 1, false⟩,
   ⟨3483, 3491, 1024, 45, 14, 1, false⟩, ⟨3491, 3507, 1024, 45, 14, 1, false⟩,
   ⟨3507, 3523, 1024, 45, 13, 1, false⟩, ⟨3523, 3539, 1024, 45, 13, 1, false⟩,
   ⟨3539, 3571, 1024, 45, 14, 1, false⟩, ⟨3571, 3603, 1024, 45, 13, 1, false⟩,
   ⟨3603, 3635, 1024, 45, 12, 1, false⟩, ⟨3635, 3667, 1024, 45, 11, 1, false⟩,
   ⟨3667, 3699, 1024, 45, 11, 1, false⟩, ⟨3699, 3763, 1024, 45, 13, 1, false⟩,
   ⟨3763, 3827, 1024, 45, 11, 1, false⟩, ⟨3827, 3891, 1024, 45, 11, 1, false⟩,
   ⟨3891, 3955, 1024, 45, 10, 1, false⟩, ⟨3955, 4019, 1024, 45, 10, 1, false⟩,
   ⟨4019, 4083, 1024, 45, 10, 1, false⟩, ⟨4083, 4147, 1024, 45, 9, 1, false⟩,
   ⟨4147, 4275, 1024, 44, 11, 1, false⟩, ⟨4275, 4403, 1024, 44, 10, 1, false⟩,
   ⟨4403, 4531, 1024, 44, 9, 1, false⟩, ⟨4531, 4659, 1024, 44, 9, 1, false⟩,
   ⟨4659, 4787, 1024, 44, 9, 1, false⟩, ⟨4787, 4915, 1024, 44, 9, 1, false⟩,
   ⟨4915, 5043, 1024, 44, 8, 1, false⟩, ⟨5043, 5171, 1024, 44, 8, 1, false⟩,
   ⟨5171, 5299, 1024, 43, 8, 1, false⟩, ⟨5299, 5427, 1024, 43, 7, 1, false⟩,
   ⟨5427, 5683, 1024, 43, 10, 1, false⟩, ⟨5683, 5939, 1024, 43, 9, 1, false⟩,
   ⟨5939, 6195, 1024, 43, 8, 1, false⟩, ⟨6195, 6451, 1024, 42, 8, 1, false⟩,
   ⟨6451, 6707, 1024, 42, 8, 1, false⟩, ⟨6707, 6963, 1024, 42, 7, 1, false⟩,
   ⟨6963, 7219, 1024, 42, 7, 1, false⟩, ⟨7219, 7475, 1024, 41, 7, 1, false⟩,
   ⟨7475, 7731, 1024, 41, 7, 1, false⟩, ⟨7731, 7987, 1024, 41, 7, 1, false⟩,
   ⟨7987, 8243, 1024, 41, 7, 1, false⟩, ⟨8243, 8499, 1024, 40, 7, 1, false⟩,
   ⟨8499, 8755, 1024, 40, 7, 1, false⟩, ⟨8755, 9011, 1024, 40, 7, 1, false⟩,
   ⟨9011, 9267, 1024, 40, 7, 1, false⟩, ⟨9267, 9523, 1024, 39, 7, 1, false⟩,
   ⟨9523, 9779, 1024, 39, 7, 1, false⟩, ⟨9779, 10035, 1024, 39, 7, 1, false⟩,
   ⟨10035, 10291, 1024, 39, 6, 1, false⟩, ⟨10291, 10547, 1024, 38, 6, 1, false⟩,
   ⟨10547, 10803, 1024, 38, 6, 1, false⟩, ⟨10803, 11059, 1024, 38, 6, 1, false⟩,
   ⟨11059, 11315, 1024, 38, 6, 1, false⟩, ⟨11315, 11571, 1024, 37, 6, 1, false⟩,
   ⟨11571, 11827, 1024, 37, 6, 1, false⟩, ⟨11827, 12083, 1024, 37, 6, 1, false⟩,
   ⟨12083, 12339, 1024, 37, 6, 1, false⟩, ⟨12339, 12595, 1024, 36, 6, 1, false⟩,
   ⟨12595, 12851, 1024, 36, 6, 1, false⟩, ⟨12851, 13107, 1024, 36, 5, 1, false⟩,
   ⟨13107, 13363, 1024, 36, 5, 1, false⟩, ⟨13363, 13619, 1024, 35, 5, 1, false⟩]
def pcp016_od1_s1_boxes_c1 : List OddFastBox :=
  [⟨13619, 13875, 1024, 35, 5, 1, false⟩, ⟨13875, 14131, 1024, 35, 5, 1, false⟩,
   ⟨14131, 14387, 1024, 35, 5, 1, false⟩, ⟨14387, 14643, 1024, 34, 5, 1, false⟩,
   ⟨14643, 14899, 1024, 34, 5, 1, false⟩, ⟨14899, 15411, 1024, 34, 8, 1, false⟩,
   ⟨15411, 15923, 1024, 33, 6, 1, false⟩, ⟨15923, 16435, 1024, 33, 6, 1, false⟩,
   ⟨16435, 16947, 1024, 32, 6, 1, false⟩, ⟨16947, 17459, 1024, 32, 7, 0, false⟩,
   ⟨17459, 17971, 1024, 31, 6, 0, false⟩, ⟨17971, 18483, 1024, 31, 5, 0, false⟩,
   ⟨18483, 18995, 1024, 30, 5, 0, false⟩, ⟨18995, 19507, 1024, 30, 5, 0, false⟩,
   ⟨19507, 20019, 1024, 29, 5, 0, false⟩, ⟨20019, 20531, 1024, 29, 5, 0, false⟩,
   ⟨20531, 21043, 1024, 28, 5, 0, false⟩, ⟨21043, 21555, 1024, 28, 4, 0, false⟩,
   ⟨21555, 22067, 1024, 27, 4, 0, false⟩, ⟨22067, 23091, 1024, 27, 7, 1, false⟩,
   ⟨23091, 24115, 1024, 26, 6, 0, false⟩, ⟨24115, 25139, 1024, 25, 6, 0, false⟩,
   ⟨25139, 26163, 1024, 24, 5, 0, false⟩, ⟨26163, 27187, 1024, 23, 5, 0, false⟩,
   ⟨27187, 28211, 1024, 22, 5, 0, false⟩, ⟨28211, 29235, 1024, 21, 5, 0, false⟩,
   ⟨29235, 30259, 1024, 20, 5, 0, false⟩, ⟨30259, 31283, 1024, 19, 4, 0, false⟩,
   ⟨31283, 32307, 1024, 18, 4, 0, false⟩, ⟨32307, 33331, 1024, 17, 4, 0, false⟩,
   ⟨33331, 34355, 1024, 16, 4, 0, false⟩, ⟨34355, 35379, 1024, 15, 4, 0, false⟩,
   ⟨35379, 36403, 1024, 14, 4, 0, false⟩, ⟨36403, 38451, 1024, 13, 7, 0, false⟩,
   ⟨38451, 40499, 1024, 11, 6, 0, false⟩, ⟨40499, 42547, 1024, 9, 5, 0, false⟩,
   ⟨42547, 44595, 1024, 7, 5, 0, false⟩, ⟨44595, 46643, 1024, 5, 4, 0, false⟩,
   ⟨46643, 49152, 1024, 3, 3, 0, false⟩]
def pcp016_od1_s1_boxes : List OddFastBox :=
  pcp016_od1_s1_boxes_c0 ++ pcp016_od1_s1_boxes_c1
private theorem pcp016_od1_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp016_pPos pcp016_pNeg pcp016_pPosCol pcp016_pNegCol
      515 517 1400 1402 1000 1 48 1 49152 1024
      13619 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp016_pPos pcp016_pNeg pcp016_pPosCol pcp016_pNegCol
      515 517 1400 1402 1000 1 48 1 49152 1024
      3477 1024 (pcp016_od1_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s1_59 <|
  hr
private theorem pcp016_od1_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp016_pPos pcp016_pNeg pcp016_pPosCol pcp016_pNegCol
      515 517 1400 1402 1000 1 48 1 49152 1024
      13619 1024 pcp016_od1_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od1_s1_98 <|
  checkOddSegFast_nil (by decide)
theorem pcp016_od1_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp016_pPos pcp016_pNeg pcp016_pPosCol pcp016_pNegCol
      515 517 1400 1402 1000 1 48 1 49152 1024
      3477 1024 pcp016_od1_s1_boxes = true :=
  pcp016_od1_s1_ok_s0 <|
  pcp016_od1_s1_ok_last

theorem pcp016_od1_s1 :
    OnRect 515 517 1400 1402 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp016_alpha 48 1 1
        3477 1024 49152 1024) :=
  pcp016_oddSeg 1 3477 1024 (by decide) 49152 1024 (by decide)
    pcp016_od1_s1_boxes rfl pcp016_od1_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
