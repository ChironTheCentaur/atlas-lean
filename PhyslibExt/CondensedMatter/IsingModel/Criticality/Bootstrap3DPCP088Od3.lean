/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP088Core

/-!
# Parent Odd Continuum Chunk 3 for `[1027/2000,103/200]x[4311/3200,4329/3200]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp088_od3_s0_0 :
    pcp088_odBoxOk 3
      ⟨128, 129, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp088_od3_s0_1 :
    pcp088_odBoxOk 3
      ⟨129, 130, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp088_od3_s0_2 :
    pcp088_odBoxOk 3
      ⟨130, 131, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp088_od3_s0_3 :
    pcp088_odBoxOk 3
      ⟨131, 132, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp088_od3_s0_4 :
    pcp088_odBoxOk 3
      ⟨132, 133, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp088_od3_s0_5 :
    pcp088_odBoxOk 3
      ⟨133, 134, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp088_od3_s0_6 :
    pcp088_odBoxOk 3
      ⟨134, 135, 32, 44, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp088_od3_s0_7 :
    pcp088_odBoxOk 3
      ⟨135, 136, 32, 44, 16, 4, true⟩ = true := by
  decide +kernel
theorem pcp088_od3_s0_8 :
    pcp088_odBoxOk 3
      ⟨272, 273, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
theorem pcp088_od3_s0_9 :
    pcp088_odBoxOk 3
      ⟨273, 274, 64, 44, 16, 1, true⟩ = true := by
  decide +kernel
theorem pcp088_od3_s0_10 :
    pcp088_odBoxOk 3
      ⟨274, 275, 64, 44, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp088_od3_s0_11 :
    pcp088_odBoxOk 3
      ⟨275, 276, 64, 44, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp088_od3_s0_12 :
    pcp088_odBoxOk 3
      ⟨552, 553, 128, 44, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp088_od3_s0_13 :
    pcp088_odBoxOk 3
      ⟨553, 554, 128, 44, 16, 4, true⟩ = true := by
  decide +kernel
theorem pcp088_od3_s0_14 :
    pcp088_odBoxOk 3
      ⟨1108, 1109, 256, 50, 18, 5, true⟩ = true := by
  decide +kernel
def pcp088_od3_s0_boxes : List OddFastBox :=
  [⟨128, 129, 32, 44, 13, 1, true⟩, ⟨129, 130, 32, 44, 13, 1, true⟩,
   ⟨130, 131, 32, 44, 13, 1, true⟩, ⟨131, 132, 32, 44, 13, 1, true⟩,
   ⟨132, 133, 32, 44, 14, 1, true⟩, ⟨133, 134, 32, 44, 14, 1, true⟩,
   ⟨134, 135, 32, 44, 14, 4, true⟩, ⟨135, 136, 32, 44, 16, 4, true⟩,
   ⟨272, 273, 64, 44, 15, 1, true⟩, ⟨273, 274, 64, 44, 16, 1, true⟩,
   ⟨274, 275, 64, 44, 14, 4, true⟩, ⟨275, 276, 64, 44, 15, 4, true⟩,
   ⟨552, 553, 128, 44, 15, 4, true⟩, ⟨553, 554, 128, 44, 16, 4, true⟩,
   ⟨1108, 1109, 256, 50, 18, 5, true⟩]
theorem pcp088_od3_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp088_pPos pcp088_pNeg pcp088_pPosCol pcp088_pNegCol
      8216 8240 21555 21645 16000 3 48 1 1109 256 128 32 pcp088_od3_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp088_od3_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od3_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od3_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od3_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od3_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od3_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od3_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od3_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od3_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od3_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od3_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od3_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od3_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od3_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od3_s0_14 <|
  checkOddSegFast_nil (by decide)

theorem pcp088_od3_s0 :
    OnRect 8216 8240 21555 21645 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp088_alpha 48 1 3
        128 32 1109 256) :=
  pcp088_oddSeg 3 128 32 (by decide) 1109 256 (by decide)
    pcp088_od3_s0_boxes rfl pcp088_od3_s0_ok

theorem pcp088_od3_s1_0 :
    pcp088_odBoxOk 3
      ⟨2650, 2651, 512, 49, 18, 2, false⟩ = true := by
  decide +kernel
theorem pcp088_od3_s1_1 :
    pcp088_odBoxOk 3
      ⟨2651, 2653, 512, 49, 16, 2, false⟩ = true := by
  decide +kernel
theorem pcp088_od3_s1_2 :
    pcp088_odBoxOk 3
      ⟨2653, 2657, 512, 43, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od3_s1_3 :
    pcp088_odBoxOk 3
      ⟨2657, 2665, 512, 43, 18, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od3_s1_4 :
    pcp088_odBoxOk 3
      ⟨2665, 2673, 512, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od3_s1_5 :
    pcp088_odBoxOk 3
      ⟨2673, 2681, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od3_s1_6 :
    pcp088_odBoxOk 3
      ⟨2681, 2689, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od3_s1_7 :
    pcp088_odBoxOk 3
      ⟨2689, 2705, 512, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od3_s1_8 :
    pcp088_odBoxOk 3
      ⟨2705, 2721, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od3_s1_9 :
    pcp088_odBoxOk 3
      ⟨2721, 2737, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od3_s1_10 :
    pcp088_odBoxOk 3
      ⟨2737, 2753, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od3_s1_11 :
    pcp088_odBoxOk 3
      ⟨2753, 2769, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od3_s1_12 :
    pcp088_odBoxOk 3
      ⟨2769, 2785, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od3_s1_13 :
    pcp088_odBoxOk 3
      ⟨2785, 2817, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od3_s1_14 :
    pcp088_odBoxOk 3
      ⟨2817, 2849, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od3_s1_15 :
    pcp088_odBoxOk 3
      ⟨2849, 2881, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od3_s1_16 :
    pcp088_odBoxOk 3
      ⟨2881, 2913, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od3_s1_17 :
    pcp088_odBoxOk 3
      ⟨2913, 2945, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od3_s1_18 :
    pcp088_odBoxOk 3
      ⟨2945, 2977, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od3_s1_19 :
    pcp088_odBoxOk 3
      ⟨2977, 3009, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od3_s1_20 :
    pcp088_odBoxOk 3
      ⟨3009, 3073, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od3_s1_21 :
    pcp088_odBoxOk 3
      ⟨3073, 3137, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od3_s1_22 :
    pcp088_odBoxOk 3
      ⟨3137, 3201, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od3_s1_23 :
    pcp088_odBoxOk 3
      ⟨3201, 3265, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od3_s1_24 :
    pcp088_odBoxOk 3
      ⟨3265, 3329, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od3_s1_25 :
    pcp088_odBoxOk 3
      ⟨3329, 3393, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od3_s1_26 :
    pcp088_odBoxOk 3
      ⟨3393, 3457, 512, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od3_s1_27 :
    pcp088_odBoxOk 3
      ⟨3457, 3585, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od3_s1_28 :
    pcp088_odBoxOk 3
      ⟨3585, 3713, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od3_s1_29 :
    pcp088_odBoxOk 3
      ⟨3713, 3841, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od3_s1_30 :
    pcp088_odBoxOk 3
      ⟨3841, 3969, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od3_s1_31 :
    pcp088_odBoxOk 3
      ⟨3969, 4097, 512, 41, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od3_s1_32 :
    pcp088_odBoxOk 3
      ⟨4097, 4225, 512, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od3_s1_33 :
    pcp088_odBoxOk 3
      ⟨4225, 4353, 512, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od3_s1_34 :
    pcp088_odBoxOk 3
      ⟨4353, 4481, 512, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od3_s1_35 :
    pcp088_odBoxOk 3
      ⟨4481, 4737, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od3_s1_36 :
    pcp088_odBoxOk 3
      ⟨4737, 4993, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od3_s1_37 :
    pcp088_odBoxOk 3
      ⟨4993, 5249, 512, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od3_s1_38 :
    pcp088_odBoxOk 3
      ⟨5249, 5505, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od3_s1_39 :
    pcp088_odBoxOk 3
      ⟨5505, 5761, 512, 38, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od3_s1_40 :
    pcp088_odBoxOk 3
      ⟨5761, 6017, 512, 37, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od3_s1_41 :
    pcp088_odBoxOk 3
      ⟨6017, 6273, 512, 37, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od3_s1_42 :
    pcp088_odBoxOk 3
      ⟨6273, 6529, 512, 36, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od3_s1_43 :
    pcp088_odBoxOk 3
      ⟨6529, 7041, 512, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp088_od3_s1_44 :
    pcp088_odBoxOk 3
      ⟨7041, 7553, 512, 35, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od3_s1_45 :
    pcp088_odBoxOk 3
      ⟨7553, 8065, 512, 34, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od3_s1_46 :
    pcp088_odBoxOk 3
      ⟨8065, 8577, 512, 33, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od3_s1_47 :
    pcp088_odBoxOk 3
      ⟨8577, 9089, 512, 32, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od3_s1_48 :
    pcp088_odBoxOk 3
      ⟨9089, 9601, 512, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od3_s1_49 :
    pcp088_odBoxOk 3
      ⟨9601, 10113, 512, 30, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od3_s1_50 :
    pcp088_odBoxOk 3
      ⟨10113, 10625, 512, 29, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od3_s1_51 :
    pcp088_odBoxOk 3
      ⟨10625, 11649, 512, 28, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od3_s1_52 :
    pcp088_odBoxOk 3
      ⟨11649, 12673, 512, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od3_s1_53 :
    pcp088_odBoxOk 3
      ⟨12673, 13697, 512, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od3_s1_54 :
    pcp088_odBoxOk 3
      ⟨13697, 14721, 512, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od3_s1_55 :
    pcp088_odBoxOk 3
      ⟨14721, 15745, 512, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od3_s1_56 :
    pcp088_odBoxOk 3
      ⟨15745, 16769, 512, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od3_s1_57 :
    pcp088_odBoxOk 3
      ⟨16769, 17793, 512, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od3_s1_58 :
    pcp088_odBoxOk 3
      ⟨17793, 18817, 512, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od3_s1_59 :
    pcp088_odBoxOk 3
      ⟨18817, 20865, 512, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od3_s1_60 :
    pcp088_odBoxOk 3
      ⟨20865, 22913, 512, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp088_od3_s1_61 :
    pcp088_odBoxOk 3
      ⟨22913, 24576, 512, 4, 4, 0, false⟩ = true := by
  decide +kernel
def pcp088_od3_s1_boxes : List OddFastBox :=
  [⟨2650, 2651, 512, 49, 18, 2, false⟩, ⟨2651, 2653, 512, 49, 16, 2, false⟩,
   ⟨2653, 2657, 512, 43, 16, 1, false⟩, ⟨2657, 2665, 512, 43, 18, 1, false⟩,
   ⟨2665, 2673, 512, 43, 14, 1, false⟩, ⟨2673, 2681, 512, 43, 13, 1, false⟩,
   ⟨2681, 2689, 512, 43, 13, 1, false⟩, ⟨2689, 2705, 512, 43, 14, 1, false⟩,
   ⟨2705, 2721, 512, 43, 13, 1, false⟩, ⟨2721, 2737, 512, 43, 12, 1, false⟩,
   ⟨2737, 2753, 512, 43, 12, 1, false⟩, ⟨2753, 2769, 512, 43, 11, 1, false⟩,
   ⟨2769, 2785, 512, 43, 11, 1, false⟩, ⟨2785, 2817, 512, 43, 13, 1, false⟩,
   ⟨2817, 2849, 512, 43, 11, 1, false⟩, ⟨2849, 2881, 512, 43, 11, 1, false⟩,
   ⟨2881, 2913, 512, 43, 10, 1, false⟩, ⟨2913, 2945, 512, 43, 10, 1, false⟩,
   ⟨2945, 2977, 512, 43, 9, 1, false⟩, ⟨2977, 3009, 512, 43, 9, 1, false⟩,
   ⟨3009, 3073, 512, 43, 11, 1, false⟩, ⟨3073, 3137, 512, 42, 10, 1, false⟩,
   ⟨3137, 3201, 512, 42, 9, 1, false⟩, ⟨3201, 3265, 512, 42, 8, 1, false⟩,
   ⟨3265, 3329, 512, 42, 8, 1, false⟩, ⟨3329, 3393, 512, 42, 8, 1, false⟩,
   ⟨3393, 3457, 512, 42, 7, 1, false⟩, ⟨3457, 3585, 512, 42, 9, 1, false⟩,
   ⟨3585, 3713, 512, 41, 8, 1, false⟩, ⟨3713, 3841, 512, 41, 7, 1, false⟩,
   ⟨3841, 3969, 512, 41, 7, 1, false⟩, ⟨3969, 4097, 512, 41, 6, 1, false⟩,
   ⟨4097, 4225, 512, 40, 6, 1, false⟩, ⟨4225, 4353, 512, 40, 6, 1, false⟩,
   ⟨4353, 4481, 512, 40, 6, 1, false⟩, ⟨4481, 4737, 512, 40, 8, 1, false⟩,
   ⟨4737, 4993, 512, 39, 7, 1, false⟩, ⟨4993, 5249, 512, 39, 6, 1, false⟩,
   ⟨5249, 5505, 512, 38, 6, 1, false⟩, ⟨5505, 5761, 512, 38, 8, 0, false⟩,
   ⟨5761, 6017, 512, 37, 6, 0, false⟩, ⟨6017, 6273, 512, 37, 6, 0, false⟩,
   ⟨6273, 6529, 512, 36, 5, 0, false⟩, ⟨6529, 7041, 512, 36, 7, 1, false⟩,
   ⟨7041, 7553, 512, 35, 7, 0, false⟩, ⟨7553, 8065, 512, 34, 6, 0, false⟩,
   ⟨8065, 8577, 512, 33, 6, 0, false⟩, ⟨8577, 9089, 512, 32, 5, 0, false⟩,
   ⟨9089, 9601, 512, 31, 5, 0, false⟩, ⟨9601, 10113, 512, 30, 4, 0, false⟩,
   ⟨10113, 10625, 512, 29, 4, 0, false⟩, ⟨10625, 11649, 512, 28, 7, 0, false⟩,
   ⟨11649, 12673, 512, 26, 6, 0, false⟩, ⟨12673, 13697, 512, 24, 5, 0, false⟩,
   ⟨13697, 14721, 512, 22, 5, 0, false⟩, ⟨14721, 15745, 512, 20, 5, 0, false⟩,
   ⟨15745, 16769, 512, 18, 4, 0, false⟩, ⟨16769, 17793, 512, 16, 4, 0, false⟩,
   ⟨17793, 18817, 512, 14, 4, 0, false⟩, ⟨18817, 20865, 512, 12, 6, 0, false⟩,
   ⟨20865, 22913, 512, 8, 5, 0, false⟩, ⟨22913, 24576, 512, 4, 4, 0, false⟩]
theorem pcp088_od3_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp088_pPos pcp088_pNeg pcp088_pPosCol pcp088_pNegCol
      8216 8240 21555 21645 16000 3 48 1 24576 512 2650 512 pcp088_od3_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp088_od3_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od3_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od3_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od3_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od3_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od3_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od3_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od3_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od3_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od3_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od3_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od3_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od3_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od3_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od3_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od3_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od3_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od3_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od3_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od3_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od3_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od3_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od3_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od3_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od3_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od3_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od3_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od3_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od3_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od3_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od3_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od3_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od3_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od3_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od3_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od3_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od3_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od3_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od3_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od3_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od3_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od3_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od3_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od3_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od3_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od3_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od3_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od3_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od3_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od3_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od3_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od3_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od3_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od3_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od3_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od3_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od3_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od3_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od3_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od3_s1_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od3_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp088_od3_s1_61 <|
  checkOddSegFast_nil (by decide)

theorem pcp088_od3_s1 :
    OnRect 8216 8240 21555 21645 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp088_alpha 48 1 3
        2650 512 24576 512) :=
  pcp088_oddSeg 3 2650 512 (by decide) 24576 512 (by decide)
    pcp088_od3_s1_boxes rfl pcp088_od3_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
