/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP053Core

/-!
# Parent Even Continuum Chunk 2 for `[1027/2000,103/200]x[521/400,21/16]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp053_ev4_s0_0 :
    pcp053_evBoxOk 4
      ⟨320, 321, 64, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s0_1 :
    pcp053_evBoxOk 4
      ⟨321, 323, 64, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s0_2 :
    pcp053_evBoxOk 4
      ⟨323, 325, 64, 22, 5, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s0_3 :
    pcp053_evBoxOk 4
      ⟨325, 327, 64, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s0_4 :
    pcp053_evBoxOk 4
      ⟨327, 329, 64, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s0_5 :
    pcp053_evBoxOk 4
      ⟨329, 331, 64, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s0_6 :
    pcp053_evBoxOk 4
      ⟨331, 333, 64, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s0_7 :
    pcp053_evBoxOk 4
      ⟨333, 335, 64, 22, 8, 2⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s0_8 :
    pcp053_evBoxOk 4
      ⟨335, 336, 64, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s0_9 :
    pcp053_evBoxOk 4
      ⟨336, 337, 64, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s0_10 :
    pcp053_evBoxOk 4
      ⟨337, 338, 64, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s0_11 :
    pcp053_evBoxOk 4
      ⟨338, 339, 64, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s0_12 :
    pcp053_evBoxOk 4
      ⟨339, 340, 64, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s0_13 :
    pcp053_evBoxOk 4
      ⟨680, 681, 128, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s0_14 :
    pcp053_evBoxOk 4
      ⟨681, 682, 128, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s0_15 :
    pcp053_evBoxOk 4
      ⟨682, 683, 128, 22, 8, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s0_16 :
    pcp053_evBoxOk 4
      ⟨683, 684, 128, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s0_17 :
    pcp053_evBoxOk 4
      ⟨684, 685, 128, 22, 8, 2⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s0_18 :
    pcp053_evBoxOk 4
      ⟨1370, 1371, 256, 26, 7, 2⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s0_19 :
    pcp053_evBoxOk 4
      ⟨1371, 1372, 256, 26, 8, 2⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s0_20 :
    pcp053_evBoxOk 4
      ⟨2744, 2745, 512, 26, 8, 2⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s0_21 :
    pcp053_evBoxOk 4
      ⟨5490, 5491, 1024, 26, 8, 2⟩ = true := by
  decide +kernel
def pcp053_ev4_s0_boxes : List EvenFastBox :=
  [⟨320, 321, 64, 22, 7, 2⟩, ⟨321, 323, 64, 22, 6, 1⟩, ⟨323, 325, 64, 22, 5, 1⟩,
   ⟨325, 327, 64, 22, 6, 1⟩, ⟨327, 329, 64, 22, 6, 1⟩, ⟨329, 331, 64, 22, 6, 1⟩,
   ⟨331, 333, 64, 22, 6, 1⟩, ⟨333, 335, 64, 22, 8, 2⟩, ⟨335, 336, 64, 22, 6, 1⟩,
   ⟨336, 337, 64, 22, 6, 1⟩, ⟨337, 338, 64, 22, 6, 1⟩, ⟨338, 339, 64, 22, 7, 1⟩,
   ⟨339, 340, 64, 22, 7, 2⟩, ⟨680, 681, 128, 22, 7, 1⟩, ⟨681, 682, 128, 22, 7, 1⟩,
   ⟨682, 683, 128, 22, 8, 1⟩, ⟨683, 684, 128, 22, 7, 2⟩, ⟨684, 685, 128, 22, 8, 2⟩,
   ⟨1370, 1371, 256, 26, 7, 2⟩, ⟨1371, 1372, 256, 26, 8, 2⟩, ⟨2744, 2745, 512, 26, 8, 2⟩,
   ⟨5490, 5491, 1024, 26, 8, 2⟩]
theorem pcp053_ev4_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp053_m11 pcp053_m12 pcp053_m22
      pcp053_m11Col pcp053_m12Col pcp053_m22Col
      pcp053_hsI pcp053_hσI pcp053_heI
      4 48 1 5491 1024 320 64 pcp053_ev4_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s0_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s0_15 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s0_16 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s0_17 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s0_18 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s0_19 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s0_20 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s0_21 <|
  checkEvenSegFast_nil (by decide)

theorem pcp053_ev4_s0 :
    OnRect 1027 1030 2605 2625 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp053_alpha 48 1 4
        320 64 5491 1024) :=
  pcp053_evenSeg 4 320 64 (by decide) 5491 1024 (by decide)
    pcp053_ev4_s0_boxes rfl pcp053_ev4_s0_ok

theorem pcp053_ev4_s1_0 :
    pcp053_evBoxOk 4
      ⟨5555, 5557, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_1 :
    pcp053_evBoxOk 4
      ⟨5557, 5561, 1024, 26, 7, 2⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_2 :
    pcp053_evBoxOk 4
      ⟨5561, 5569, 1024, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_3 :
    pcp053_evBoxOk 4
      ⟨5569, 5577, 1024, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_4 :
    pcp053_evBoxOk 4
      ⟨5577, 5585, 1024, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_5 :
    pcp053_evBoxOk 4
      ⟨5585, 5593, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_6 :
    pcp053_evBoxOk 4
      ⟨5593, 5601, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_7 :
    pcp053_evBoxOk 4
      ⟨5601, 5617, 1024, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_8 :
    pcp053_evBoxOk 4
      ⟨5617, 5633, 1024, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_9 :
    pcp053_evBoxOk 4
      ⟨5633, 5649, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_10 :
    pcp053_evBoxOk 4
      ⟨5649, 5665, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_11 :
    pcp053_evBoxOk 4
      ⟨5665, 5681, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_12 :
    pcp053_evBoxOk 4
      ⟨5681, 5697, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_13 :
    pcp053_evBoxOk 4
      ⟨5697, 5713, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_14 :
    pcp053_evBoxOk 4
      ⟨5713, 5729, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_15 :
    pcp053_evBoxOk 4
      ⟨5729, 5745, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_16 :
    pcp053_evBoxOk 4
      ⟨5745, 5777, 1024, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_17 :
    pcp053_evBoxOk 4
      ⟨5777, 5809, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_18 :
    pcp053_evBoxOk 4
      ⟨5809, 5841, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_19 :
    pcp053_evBoxOk 4
      ⟨5841, 5873, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_20 :
    pcp053_evBoxOk 4
      ⟨5873, 5905, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_21 :
    pcp053_evBoxOk 4
      ⟨5905, 5937, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_22 :
    pcp053_evBoxOk 4
      ⟨5937, 5969, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_23 :
    pcp053_evBoxOk 4
      ⟨5969, 6001, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_24 :
    pcp053_evBoxOk 4
      ⟨6001, 6033, 1024, 22, 5, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_25 :
    pcp053_evBoxOk 4
      ⟨6033, 6065, 1024, 22, 5, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_26 :
    pcp053_evBoxOk 4
      ⟨6065, 6097, 1024, 22, 5, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_27 :
    pcp053_evBoxOk 4
      ⟨6097, 6129, 1024, 22, 5, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_28 :
    pcp053_evBoxOk 4
      ⟨6129, 6161, 1024, 22, 5, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_29 :
    pcp053_evBoxOk 4
      ⟨6161, 6193, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_30 :
    pcp053_evBoxOk 4
      ⟨6193, 6225, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_31 :
    pcp053_evBoxOk 4
      ⟨6225, 6257, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_32 :
    pcp053_evBoxOk 4
      ⟨6257, 6289, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_33 :
    pcp053_evBoxOk 4
      ⟨6289, 6321, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_34 :
    pcp053_evBoxOk 4
      ⟨6321, 6353, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_35 :
    pcp053_evBoxOk 4
      ⟨6353, 6385, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_36 :
    pcp053_evBoxOk 4
      ⟨6385, 6417, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_37 :
    pcp053_evBoxOk 4
      ⟨6417, 6449, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_38 :
    pcp053_evBoxOk 4
      ⟨6449, 6481, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_39 :
    pcp053_evBoxOk 4
      ⟨6481, 6513, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_40 :
    pcp053_evBoxOk 4
      ⟨6513, 6545, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_41 :
    pcp053_evBoxOk 4
      ⟨6545, 6577, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_42 :
    pcp053_evBoxOk 4
      ⟨6577, 6609, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_43 :
    pcp053_evBoxOk 4
      ⟨6609, 6641, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_44 :
    pcp053_evBoxOk 4
      ⟨6641, 6673, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_45 :
    pcp053_evBoxOk 4
      ⟨6673, 6705, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_46 :
    pcp053_evBoxOk 4
      ⟨6705, 6737, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_47 :
    pcp053_evBoxOk 4
      ⟨6737, 6769, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_48 :
    pcp053_evBoxOk 4
      ⟨6769, 6801, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_49 :
    pcp053_evBoxOk 4
      ⟨6801, 6833, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_50 :
    pcp053_evBoxOk 4
      ⟨6833, 6865, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_51 :
    pcp053_evBoxOk 4
      ⟨6865, 6897, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_52 :
    pcp053_evBoxOk 4
      ⟨6897, 6929, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_53 :
    pcp053_evBoxOk 4
      ⟨6929, 6961, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_54 :
    pcp053_evBoxOk 4
      ⟨6961, 6993, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_55 :
    pcp053_evBoxOk 4
      ⟨6993, 7025, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_56 :
    pcp053_evBoxOk 4
      ⟨7025, 7057, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_57 :
    pcp053_evBoxOk 4
      ⟨7057, 7089, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_58 :
    pcp053_evBoxOk 4
      ⟨7089, 7121, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_59 :
    pcp053_evBoxOk 4
      ⟨7121, 7153, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_60 :
    pcp053_evBoxOk 4
      ⟨7153, 7185, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_61 :
    pcp053_evBoxOk 4
      ⟨7185, 7217, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_62 :
    pcp053_evBoxOk 4
      ⟨7217, 7249, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_63 :
    pcp053_evBoxOk 4
      ⟨7249, 7281, 1024, 21, 6, 2⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_64 :
    pcp053_evBoxOk 4
      ⟨7281, 7313, 1024, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_65 :
    pcp053_evBoxOk 4
      ⟨7313, 7329, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_66 :
    pcp053_evBoxOk 4
      ⟨7329, 7345, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_67 :
    pcp053_evBoxOk 4
      ⟨7345, 7361, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_68 :
    pcp053_evBoxOk 4
      ⟨7361, 7377, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_69 :
    pcp053_evBoxOk 4
      ⟨7377, 7393, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_70 :
    pcp053_evBoxOk 4
      ⟨7393, 7409, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_71 :
    pcp053_evBoxOk 4
      ⟨7409, 7425, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_72 :
    pcp053_evBoxOk 4
      ⟨7425, 7441, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_73 :
    pcp053_evBoxOk 4
      ⟨7441, 7457, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_74 :
    pcp053_evBoxOk 4
      ⟨7457, 7473, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_75 :
    pcp053_evBoxOk 4
      ⟨7473, 7489, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_76 :
    pcp053_evBoxOk 4
      ⟨7489, 7505, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_77 :
    pcp053_evBoxOk 4
      ⟨7505, 7521, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_78 :
    pcp053_evBoxOk 4
      ⟨7521, 7537, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_79 :
    pcp053_evBoxOk 4
      ⟨7537, 7553, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_80 :
    pcp053_evBoxOk 4
      ⟨7553, 7569, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_81 :
    pcp053_evBoxOk 4
      ⟨7569, 7585, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_82 :
    pcp053_evBoxOk 4
      ⟨7585, 7601, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_83 :
    pcp053_evBoxOk 4
      ⟨7601, 7617, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_84 :
    pcp053_evBoxOk 4
      ⟨7617, 7633, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_85 :
    pcp053_evBoxOk 4
      ⟨7633, 7649, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_86 :
    pcp053_evBoxOk 4
      ⟨7649, 7665, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_87 :
    pcp053_evBoxOk 4
      ⟨7665, 7681, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_88 :
    pcp053_evBoxOk 4
      ⟨7681, 7697, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_89 :
    pcp053_evBoxOk 4
      ⟨7697, 7713, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_90 :
    pcp053_evBoxOk 4
      ⟨7713, 7745, 1024, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_91 :
    pcp053_evBoxOk 4
      ⟨7745, 7777, 1024, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_92 :
    pcp053_evBoxOk 4
      ⟨7777, 7809, 1024, 21, 6, 2⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_93 :
    pcp053_evBoxOk 4
      ⟨7809, 7841, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_94 :
    pcp053_evBoxOk 4
      ⟨7841, 7873, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_95 :
    pcp053_evBoxOk 4
      ⟨7873, 7905, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_96 :
    pcp053_evBoxOk 4
      ⟨7905, 7937, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_97 :
    pcp053_evBoxOk 4
      ⟨7937, 7969, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_98 :
    pcp053_evBoxOk 4
      ⟨7969, 8001, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_99 :
    pcp053_evBoxOk 4
      ⟨8001, 8033, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_100 :
    pcp053_evBoxOk 4
      ⟨8033, 8065, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_101 :
    pcp053_evBoxOk 4
      ⟨8065, 8097, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_102 :
    pcp053_evBoxOk 4
      ⟨8097, 8129, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_103 :
    pcp053_evBoxOk 4
      ⟨8129, 8161, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_104 :
    pcp053_evBoxOk 4
      ⟨8161, 8193, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_105 :
    pcp053_evBoxOk 4
      ⟨8193, 8225, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_106 :
    pcp053_evBoxOk 4
      ⟨8225, 8257, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_107 :
    pcp053_evBoxOk 4
      ⟨8257, 8289, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_108 :
    pcp053_evBoxOk 4
      ⟨8289, 8321, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_109 :
    pcp053_evBoxOk 4
      ⟨8321, 8353, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_110 :
    pcp053_evBoxOk 4
      ⟨8353, 8385, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_111 :
    pcp053_evBoxOk 4
      ⟨8385, 8417, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_112 :
    pcp053_evBoxOk 4
      ⟨8417, 8449, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_113 :
    pcp053_evBoxOk 4
      ⟨8449, 8481, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_114 :
    pcp053_evBoxOk 4
      ⟨8481, 8513, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_115 :
    pcp053_evBoxOk 4
      ⟨8513, 8545, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_116 :
    pcp053_evBoxOk 4
      ⟨8545, 8577, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_117 :
    pcp053_evBoxOk 4
      ⟨8577, 8609, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_118 :
    pcp053_evBoxOk 4
      ⟨8609, 8641, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_119 :
    pcp053_evBoxOk 4
      ⟨8641, 8673, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_120 :
    pcp053_evBoxOk 4
      ⟨8673, 8705, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_121 :
    pcp053_evBoxOk 4
      ⟨8705, 8737, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_122 :
    pcp053_evBoxOk 4
      ⟨8737, 8769, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_123 :
    pcp053_evBoxOk 4
      ⟨8769, 8801, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_124 :
    pcp053_evBoxOk 4
      ⟨8801, 8833, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_125 :
    pcp053_evBoxOk 4
      ⟨8833, 8865, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_126 :
    pcp053_evBoxOk 4
      ⟨8865, 8897, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_127 :
    pcp053_evBoxOk 4
      ⟨8897, 8929, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_128 :
    pcp053_evBoxOk 4
      ⟨8929, 8961, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_129 :
    pcp053_evBoxOk 4
      ⟨8961, 8993, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_130 :
    pcp053_evBoxOk 4
      ⟨8993, 9025, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_131 :
    pcp053_evBoxOk 4
      ⟨9025, 9057, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_132 :
    pcp053_evBoxOk 4
      ⟨9057, 9089, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_133 :
    pcp053_evBoxOk 4
      ⟨9089, 9121, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_134 :
    pcp053_evBoxOk 4
      ⟨9121, 9153, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_135 :
    pcp053_evBoxOk 4
      ⟨9153, 9185, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_136 :
    pcp053_evBoxOk 4
      ⟨9185, 9217, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_137 :
    pcp053_evBoxOk 4
      ⟨9217, 9249, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_138 :
    pcp053_evBoxOk 4
      ⟨9249, 9281, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_139 :
    pcp053_evBoxOk 4
      ⟨9281, 9313, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_140 :
    pcp053_evBoxOk 4
      ⟨9313, 9345, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_141 :
    pcp053_evBoxOk 4
      ⟨9345, 9377, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_142 :
    pcp053_evBoxOk 4
      ⟨9377, 9409, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_143 :
    pcp053_evBoxOk 4
      ⟨9409, 9441, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_144 :
    pcp053_evBoxOk 4
      ⟨9441, 9473, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_145 :
    pcp053_evBoxOk 4
      ⟨9473, 9505, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_146 :
    pcp053_evBoxOk 4
      ⟨9505, 9537, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_147 :
    pcp053_evBoxOk 4
      ⟨9537, 9569, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_148 :
    pcp053_evBoxOk 4
      ⟨9569, 9601, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_149 :
    pcp053_evBoxOk 4
      ⟨9601, 9633, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_150 :
    pcp053_evBoxOk 4
      ⟨9633, 9665, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_151 :
    pcp053_evBoxOk 4
      ⟨9665, 9697, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_152 :
    pcp053_evBoxOk 4
      ⟨9697, 9729, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_153 :
    pcp053_evBoxOk 4
      ⟨9729, 9761, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_154 :
    pcp053_evBoxOk 4
      ⟨9761, 9793, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_155 :
    pcp053_evBoxOk 4
      ⟨9793, 9825, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_156 :
    pcp053_evBoxOk 4
      ⟨9825, 9857, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_157 :
    pcp053_evBoxOk 4
      ⟨9857, 9889, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_158 :
    pcp053_evBoxOk 4
      ⟨9889, 9921, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_159 :
    pcp053_evBoxOk 4
      ⟨9921, 9953, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_160 :
    pcp053_evBoxOk 4
      ⟨9953, 9985, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_161 :
    pcp053_evBoxOk 4
      ⟨9985, 10017, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_162 :
    pcp053_evBoxOk 4
      ⟨10017, 10049, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_163 :
    pcp053_evBoxOk 4
      ⟨10049, 10081, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_164 :
    pcp053_evBoxOk 4
      ⟨10081, 10113, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_165 :
    pcp053_evBoxOk 4
      ⟨10113, 10145, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_166 :
    pcp053_evBoxOk 4
      ⟨10145, 10177, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_167 :
    pcp053_evBoxOk 4
      ⟨10177, 10209, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_168 :
    pcp053_evBoxOk 4
      ⟨10209, 10241, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_169 :
    pcp053_evBoxOk 4
      ⟨10241, 10273, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_170 :
    pcp053_evBoxOk 4
      ⟨10273, 10305, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_171 :
    pcp053_evBoxOk 4
      ⟨10305, 10337, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_172 :
    pcp053_evBoxOk 4
      ⟨10337, 10369, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_173 :
    pcp053_evBoxOk 4
      ⟨10369, 10401, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_174 :
    pcp053_evBoxOk 4
      ⟨10401, 10433, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_175 :
    pcp053_evBoxOk 4
      ⟨10433, 10465, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_176 :
    pcp053_evBoxOk 4
      ⟨10465, 10497, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_177 :
    pcp053_evBoxOk 4
      ⟨10497, 10529, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_178 :
    pcp053_evBoxOk 4
      ⟨10529, 10561, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_179 :
    pcp053_evBoxOk 4
      ⟨10561, 10593, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_180 :
    pcp053_evBoxOk 4
      ⟨10593, 10625, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_181 :
    pcp053_evBoxOk 4
      ⟨10625, 10657, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_182 :
    pcp053_evBoxOk 4
      ⟨10657, 10689, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_183 :
    pcp053_evBoxOk 4
      ⟨10689, 10753, 1024, 19, 6, 2⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_184 :
    pcp053_evBoxOk 4
      ⟨10753, 10817, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_185 :
    pcp053_evBoxOk 4
      ⟨10817, 10881, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_186 :
    pcp053_evBoxOk 4
      ⟨10881, 10945, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_187 :
    pcp053_evBoxOk 4
      ⟨10945, 11009, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_188 :
    pcp053_evBoxOk 4
      ⟨11009, 11073, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_189 :
    pcp053_evBoxOk 4
      ⟨11073, 11137, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_190 :
    pcp053_evBoxOk 4
      ⟨11137, 11201, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_191 :
    pcp053_evBoxOk 4
      ⟨11201, 11265, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_192 :
    pcp053_evBoxOk 4
      ⟨11265, 11329, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_193 :
    pcp053_evBoxOk 4
      ⟨11329, 11393, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_194 :
    pcp053_evBoxOk 4
      ⟨11393, 11457, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_195 :
    pcp053_evBoxOk 4
      ⟨11457, 11521, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_196 :
    pcp053_evBoxOk 4
      ⟨11521, 11585, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_197 :
    pcp053_evBoxOk 4
      ⟨11585, 11649, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_198 :
    pcp053_evBoxOk 4
      ⟨11649, 11713, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_199 :
    pcp053_evBoxOk 4
      ⟨11713, 11777, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_200 :
    pcp053_evBoxOk 4
      ⟨11777, 11841, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_201 :
    pcp053_evBoxOk 4
      ⟨11841, 11969, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_202 :
    pcp053_evBoxOk 4
      ⟨11969, 12097, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_203 :
    pcp053_evBoxOk 4
      ⟨12097, 12225, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_204 :
    pcp053_evBoxOk 4
      ⟨12225, 12353, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_205 :
    pcp053_evBoxOk 4
      ⟨12353, 12481, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_206 :
    pcp053_evBoxOk 4
      ⟨12481, 12609, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_207 :
    pcp053_evBoxOk 4
      ⟨12609, 12737, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_208 :
    pcp053_evBoxOk 4
      ⟨12737, 12865, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_209 :
    pcp053_evBoxOk 4
      ⟨12865, 12993, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_210 :
    pcp053_evBoxOk 4
      ⟨12993, 13121, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_211 :
    pcp053_evBoxOk 4
      ⟨13121, 13249, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_212 :
    pcp053_evBoxOk 4
      ⟨13249, 13377, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_213 :
    pcp053_evBoxOk 4
      ⟨13377, 13505, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_214 :
    pcp053_evBoxOk 4
      ⟨13505, 13633, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_215 :
    pcp053_evBoxOk 4
      ⟨13633, 13761, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_216 :
    pcp053_evBoxOk 4
      ⟨13761, 13889, 1024, 18, 3, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_217 :
    pcp053_evBoxOk 4
      ⟨13889, 14017, 1024, 18, 3, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_218 :
    pcp053_evBoxOk 4
      ⟨14017, 14145, 1024, 18, 3, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_219 :
    pcp053_evBoxOk 4
      ⟨14145, 14273, 1024, 18, 3, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_220 :
    pcp053_evBoxOk 4
      ⟨14273, 14529, 1024, 18, 5, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_221 :
    pcp053_evBoxOk 4
      ⟨14529, 14785, 1024, 17, 4, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_222 :
    pcp053_evBoxOk 4
      ⟨14785, 15041, 1024, 17, 4, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_223 :
    pcp053_evBoxOk 4
      ⟨15041, 15297, 1024, 17, 4, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_224 :
    pcp053_evBoxOk 4
      ⟨15297, 15553, 1024, 17, 4, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_225 :
    pcp053_evBoxOk 4
      ⟨15553, 15809, 1024, 17, 4, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_226 :
    pcp053_evBoxOk 4
      ⟨15809, 16065, 1024, 17, 3, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_227 :
    pcp053_evBoxOk 4
      ⟨16065, 16321, 1024, 17, 3, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_228 :
    pcp053_evBoxOk 4
      ⟨16321, 16577, 1024, 17, 3, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_229 :
    pcp053_evBoxOk 4
      ⟨16577, 16833, 1024, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_230 :
    pcp053_evBoxOk 4
      ⟨16833, 17089, 1024, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_231 :
    pcp053_evBoxOk 4
      ⟨17089, 17345, 1024, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_232 :
    pcp053_evBoxOk 4
      ⟨17345, 17601, 1024, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_233 :
    pcp053_evBoxOk 4
      ⟨17601, 17857, 1024, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_234 :
    pcp053_evBoxOk 4
      ⟨17857, 18113, 1024, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_235 :
    pcp053_evBoxOk 4
      ⟨18113, 18369, 1024, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_236 :
    pcp053_evBoxOk 4
      ⟨18369, 18625, 1024, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_237 :
    pcp053_evBoxOk 4
      ⟨18625, 18881, 1024, 15, 3, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_238 :
    pcp053_evBoxOk 4
      ⟨18881, 19137, 1024, 15, 3, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_239 :
    pcp053_evBoxOk 4
      ⟨19137, 19649, 1024, 15, 4, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_240 :
    pcp053_evBoxOk 4
      ⟨19649, 20161, 1024, 15, 4, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_241 :
    pcp053_evBoxOk 4
      ⟨20161, 20673, 1024, 15, 3, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_242 :
    pcp053_evBoxOk 4
      ⟨20673, 21185, 1024, 14, 3, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_243 :
    pcp053_evBoxOk 4
      ⟨21185, 21697, 1024, 14, 3, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_244 :
    pcp053_evBoxOk 4
      ⟨21697, 22209, 1024, 14, 3, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_245 :
    pcp053_evBoxOk 4
      ⟨22209, 22721, 1024, 14, 3, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_246 :
    pcp053_evBoxOk 4
      ⟨22721, 23233, 1024, 13, 3, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_247 :
    pcp053_evBoxOk 4
      ⟨23233, 23745, 1024, 13, 3, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_248 :
    pcp053_evBoxOk 4
      ⟨23745, 24257, 1024, 13, 3, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_249 :
    pcp053_evBoxOk 4
      ⟨24257, 24769, 1024, 13, 3, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_250 :
    pcp053_evBoxOk 4
      ⟨24769, 25281, 1024, 12, 3, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_251 :
    pcp053_evBoxOk 4
      ⟨25281, 25793, 1024, 12, 3, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_252 :
    pcp053_evBoxOk 4
      ⟨25793, 26305, 1024, 12, 3, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_253 :
    pcp053_evBoxOk 4
      ⟨26305, 26817, 1024, 12, 3, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_254 :
    pcp053_evBoxOk 4
      ⟨26817, 27329, 1024, 11, 3, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_255 :
    pcp053_evBoxOk 4
      ⟨27329, 27841, 1024, 11, 3, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_256 :
    pcp053_evBoxOk 4
      ⟨27841, 28353, 1024, 11, 3, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_257 :
    pcp053_evBoxOk 4
      ⟨28353, 28865, 1024, 11, 3, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_258 :
    pcp053_evBoxOk 4
      ⟨28865, 29377, 1024, 10, 2, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_259 :
    pcp053_evBoxOk 4
      ⟨29377, 30401, 1024, 10, 4, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_260 :
    pcp053_evBoxOk 4
      ⟨30401, 31425, 1024, 10, 3, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_261 :
    pcp053_evBoxOk 4
      ⟨31425, 32449, 1024, 9, 3, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_262 :
    pcp053_evBoxOk 4
      ⟨32449, 33473, 1024, 9, 3, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_263 :
    pcp053_evBoxOk 4
      ⟨33473, 34497, 1024, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_264 :
    pcp053_evBoxOk 4
      ⟨34497, 35521, 1024, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_265 :
    pcp053_evBoxOk 4
      ⟨35521, 36545, 1024, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_266 :
    pcp053_evBoxOk 4
      ⟨36545, 37569, 1024, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_267 :
    pcp053_evBoxOk 4
      ⟨37569, 38593, 1024, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_268 :
    pcp053_evBoxOk 4
      ⟨38593, 39617, 1024, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_269 :
    pcp053_evBoxOk 4
      ⟨39617, 40641, 1024, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_270 :
    pcp053_evBoxOk 4
      ⟨40641, 41665, 1024, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_271 :
    pcp053_evBoxOk 4
      ⟨41665, 42689, 1024, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_272 :
    pcp053_evBoxOk 4
      ⟨42689, 43713, 1024, 4, 2, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_273 :
    pcp053_evBoxOk 4
      ⟨43713, 44737, 1024, 3, 2, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_274 :
    pcp053_evBoxOk 4
      ⟨44737, 45761, 1024, 3, 2, 1⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_275 :
    pcp053_evBoxOk 4
      ⟨45761, 46785, 1024, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_276 :
    pcp053_evBoxOk 4
      ⟨46785, 47809, 1024, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp053_ev4_s1_277 :
    pcp053_evBoxOk 4
      ⟨47809, 49152, 1024, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp053_ev4_s1_boxes_c0 : List EvenFastBox :=
  [⟨5555, 5557, 1024, 26, 8, 1⟩, ⟨5557, 5561, 1024, 26, 7, 2⟩, ⟨5561, 5569, 1024, 22, 7, 2⟩,
   ⟨5569, 5577, 1024, 22, 7, 2⟩, ⟨5577, 5585, 1024, 22, 7, 2⟩, ⟨5585, 5593, 1024, 22, 7, 1⟩,
   ⟨5593, 5601, 1024, 22, 7, 1⟩, ⟨5601, 5617, 1024, 22, 7, 2⟩, ⟨5617, 5633, 1024, 22, 7, 2⟩,
   ⟨5633, 5649, 1024, 22, 7, 1⟩, ⟨5649, 5665, 1024, 22, 7, 1⟩, ⟨5665, 5681, 1024, 22, 6, 1⟩,
   ⟨5681, 5697, 1024, 22, 6, 1⟩, ⟨5697, 5713, 1024, 22, 6, 1⟩, ⟨5713, 5729, 1024, 22, 6, 1⟩,
   ⟨5729, 5745, 1024, 22, 6, 1⟩, ⟨5745, 5777, 1024, 22, 7, 2⟩, ⟨5777, 5809, 1024, 22, 7, 1⟩,
   ⟨5809, 5841, 1024, 22, 6, 1⟩, ⟨5841, 5873, 1024, 22, 6, 1⟩, ⟨5873, 5905, 1024, 22, 6, 1⟩,
   ⟨5905, 5937, 1024, 22, 6, 1⟩, ⟨5937, 5969, 1024, 22, 6, 1⟩, ⟨5969, 6001, 1024, 22, 6, 1⟩,
   ⟨6001, 6033, 1024, 22, 5, 1⟩, ⟨6033, 6065, 1024, 22, 5, 1⟩, ⟨6065, 6097, 1024, 22, 5, 1⟩,
   ⟨6097, 6129, 1024, 22, 5, 1⟩, ⟨6129, 6161, 1024, 22, 5, 1⟩, ⟨6161, 6193, 1024, 21, 5, 1⟩,
   ⟨6193, 6225, 1024, 21, 5, 1⟩, ⟨6225, 6257, 1024, 21, 5, 1⟩, ⟨6257, 6289, 1024, 21, 5, 1⟩,
   ⟨6289, 6321, 1024, 21, 5, 1⟩, ⟨6321, 6353, 1024, 21, 5, 1⟩, ⟨6353, 6385, 1024, 21, 5, 1⟩,
   ⟨6385, 6417, 1024, 21, 5, 1⟩, ⟨6417, 6449, 1024, 21, 5, 1⟩, ⟨6449, 6481, 1024, 21, 5, 1⟩,
   ⟨6481, 6513, 1024, 21, 5, 1⟩, ⟨6513, 6545, 1024, 21, 5, 1⟩, ⟨6545, 6577, 1024, 21, 5, 1⟩,
   ⟨6577, 6609, 1024, 21, 5, 1⟩, ⟨6609, 6641, 1024, 21, 5, 1⟩, ⟨6641, 6673, 1024, 21, 5, 1⟩,
   ⟨6673, 6705, 1024, 21, 5, 1⟩, ⟨6705, 6737, 1024, 21, 5, 1⟩, ⟨6737, 6769, 1024, 21, 5, 1⟩,
   ⟨6769, 6801, 1024, 21, 5, 1⟩, ⟨6801, 6833, 1024, 21, 5, 1⟩, ⟨6833, 6865, 1024, 21, 5, 1⟩,
   ⟨6865, 6897, 1024, 21, 5, 1⟩, ⟨6897, 6929, 1024, 21, 6, 1⟩, ⟨6929, 6961, 1024, 21, 6, 1⟩,
   ⟨6961, 6993, 1024, 21, 6, 1⟩, ⟨6993, 7025, 1024, 21, 6, 1⟩, ⟨7025, 7057, 1024, 21, 6, 1⟩,
   ⟨7057, 7089, 1024, 21, 6, 1⟩, ⟨7089, 7121, 1024, 21, 6, 1⟩, ⟨7121, 7153, 1024, 21, 6, 1⟩]
def pcp053_ev4_s1_boxes_c1 : List EvenFastBox :=
  [⟨7153, 7185, 1024, 21, 6, 1⟩, ⟨7185, 7217, 1024, 21, 6, 1⟩, ⟨7217, 7249, 1024, 21, 7, 1⟩,
   ⟨7249, 7281, 1024, 21, 6, 2⟩, ⟨7281, 7313, 1024, 21, 7, 2⟩, ⟨7313, 7329, 1024, 21, 6, 1⟩,
   ⟨7329, 7345, 1024, 21, 6, 1⟩, ⟨7345, 7361, 1024, 21, 6, 1⟩, ⟨7361, 7377, 1024, 21, 6, 1⟩,
   ⟨7377, 7393, 1024, 21, 6, 1⟩, ⟨7393, 7409, 1024, 21, 6, 1⟩, ⟨7409, 7425, 1024, 21, 6, 1⟩,
   ⟨7425, 7441, 1024, 21, 6, 1⟩, ⟨7441, 7457, 1024, 21, 6, 1⟩, ⟨7457, 7473, 1024, 21, 6, 1⟩,
   ⟨7473, 7489, 1024, 21, 6, 1⟩, ⟨7489, 7505, 1024, 21, 6, 1⟩, ⟨7505, 7521, 1024, 21, 6, 1⟩,
   ⟨7521, 7537, 1024, 21, 6, 1⟩, ⟨7537, 7553, 1024, 21, 6, 1⟩, ⟨7553, 7569, 1024, 21, 6, 1⟩,
   ⟨7569, 7585, 1024, 21, 6, 1⟩, ⟨7585, 7601, 1024, 21, 6, 1⟩, ⟨7601, 7617, 1024, 21, 6, 1⟩,
   ⟨7617, 7633, 1024, 21, 6, 1⟩, ⟨7633, 7649, 1024, 21, 6, 1⟩, ⟨7649, 7665, 1024, 21, 6, 1⟩,
   ⟨7665, 7681, 1024, 21, 6, 1⟩, ⟨7681, 7697, 1024, 21, 6, 1⟩, ⟨7697, 7713, 1024, 21, 6, 1⟩,
   ⟨7713, 7745, 1024, 21, 7, 2⟩, ⟨7745, 7777, 1024, 21, 7, 2⟩, ⟨7777, 7809, 1024, 21, 6, 2⟩,
   ⟨7809, 7841, 1024, 21, 7, 1⟩, ⟨7841, 7873, 1024, 21, 6, 1⟩, ⟨7873, 7905, 1024, 21, 6, 1⟩,
   ⟨7905, 7937, 1024, 21, 6, 1⟩, ⟨7937, 7969, 1024, 21, 6, 1⟩, ⟨7969, 8001, 1024, 21, 6, 1⟩,
   ⟨8001, 8033, 1024, 21, 6, 1⟩, ⟨8033, 8065, 1024, 21, 6, 1⟩, ⟨8065, 8097, 1024, 21, 6, 1⟩,
   ⟨8097, 8129, 1024, 21, 6, 1⟩, ⟨8129, 8161, 1024, 21, 6, 1⟩, ⟨8161, 8193, 1024, 21, 5, 1⟩,
   ⟨8193, 8225, 1024, 20, 5, 1⟩, ⟨8225, 8257, 1024, 20, 5, 1⟩, ⟨8257, 8289, 1024, 20, 5, 1⟩,
   ⟨8289, 8321, 1024, 20, 5, 1⟩, ⟨8321, 8353, 1024, 20, 5, 1⟩, ⟨8353, 8385, 1024, 20, 5, 1⟩,
   ⟨8385, 8417, 1024, 20, 5, 1⟩, ⟨8417, 8449, 1024, 20, 5, 1⟩, ⟨8449, 8481, 1024, 20, 5, 1⟩,
   ⟨8481, 8513, 1024, 20, 5, 1⟩, ⟨8513, 8545, 1024, 20, 5, 1⟩, ⟨8545, 8577, 1024, 20, 5, 1⟩,
   ⟨8577, 8609, 1024, 20, 5, 1⟩, ⟨8609, 8641, 1024, 20, 5, 1⟩, ⟨8641, 8673, 1024, 20, 5, 1⟩]
def pcp053_ev4_s1_boxes_c2 : List EvenFastBox :=
  [⟨8673, 8705, 1024, 20, 5, 1⟩, ⟨8705, 8737, 1024, 20, 5, 1⟩, ⟨8737, 8769, 1024, 20, 5, 1⟩,
   ⟨8769, 8801, 1024, 20, 5, 1⟩, ⟨8801, 8833, 1024, 20, 5, 1⟩, ⟨8833, 8865, 1024, 20, 5, 1⟩,
   ⟨8865, 8897, 1024, 20, 5, 1⟩, ⟨8897, 8929, 1024, 20, 5, 1⟩, ⟨8929, 8961, 1024, 20, 5, 1⟩,
   ⟨8961, 8993, 1024, 20, 5, 1⟩, ⟨8993, 9025, 1024, 20, 5, 1⟩, ⟨9025, 9057, 1024, 20, 5, 1⟩,
   ⟨9057, 9089, 1024, 20, 5, 1⟩, ⟨9089, 9121, 1024, 20, 5, 1⟩, ⟨9121, 9153, 1024, 20, 5, 1⟩,
   ⟨9153, 9185, 1024, 20, 5, 1⟩, ⟨9185, 9217, 1024, 20, 5, 1⟩, ⟨9217, 9249, 1024, 20, 5, 1⟩,
   ⟨9249, 9281, 1024, 20, 5, 1⟩, ⟨9281, 9313, 1024, 20, 5, 1⟩, ⟨9313, 9345, 1024, 20, 5, 1⟩,
   ⟨9345, 9377, 1024, 20, 5, 1⟩, ⟨9377, 9409, 1024, 20, 5, 1⟩, ⟨9409, 9441, 1024, 20, 5, 1⟩,
   ⟨9441, 9473, 1024, 20, 5, 1⟩, ⟨9473, 9505, 1024, 20, 5, 1⟩, ⟨9505, 9537, 1024, 20, 5, 1⟩,
   ⟨9537, 9569, 1024, 20, 5, 1⟩, ⟨9569, 9601, 1024, 20, 6, 1⟩, ⟨9601, 9633, 1024, 20, 6, 1⟩,
   ⟨9633, 9665, 1024, 20, 6, 1⟩, ⟨9665, 9697, 1024, 20, 6, 1⟩, ⟨9697, 9729, 1024, 20, 6, 1⟩,
   ⟨9729, 9761, 1024, 20, 6, 1⟩, ⟨9761, 9793, 1024, 20, 6, 1⟩, ⟨9793, 9825, 1024, 20, 6, 1⟩,
   ⟨9825, 9857, 1024, 20, 6, 1⟩, ⟨9857, 9889, 1024, 20, 6, 1⟩, ⟨9889, 9921, 1024, 20, 6, 1⟩,
   ⟨9921, 9953, 1024, 20, 6, 1⟩, ⟨9953, 9985, 1024, 20, 6, 1⟩, ⟨9985, 10017, 1024, 20, 6, 1⟩,
   ⟨10017, 10049, 1024, 20, 6, 1⟩, ⟨10049, 10081, 1024, 20, 6, 1⟩, ⟨10081, 10113, 1024, 20, 6, 1⟩,
   ⟨10113, 10145, 1024, 20, 5, 1⟩, ⟨10145, 10177, 1024, 20, 5, 1⟩, ⟨10177, 10209, 1024, 20, 5, 1⟩,
   ⟨10209, 10241, 1024, 20, 5, 1⟩, ⟨10241, 10273, 1024, 19, 5, 1⟩, ⟨10273, 10305, 1024, 19, 5, 1⟩,
   ⟨10305, 10337, 1024, 19, 5, 1⟩, ⟨10337, 10369, 1024, 19, 5, 1⟩, ⟨10369, 10401, 1024, 19, 5, 1⟩,
   ⟨10401, 10433, 1024, 19, 5, 1⟩, ⟨10433, 10465, 1024, 19, 5, 1⟩, ⟨10465, 10497, 1024, 19, 5, 1⟩,
   ⟨10497, 10529, 1024, 19, 5, 1⟩, ⟨10529, 10561, 1024, 19, 5, 1⟩, ⟨10561, 10593, 1024, 19, 5, 1⟩]
def pcp053_ev4_s1_boxes_c3 : List EvenFastBox :=
  [⟨10593, 10625, 1024, 19, 5, 1⟩, ⟨10625, 10657, 1024, 19, 5, 1⟩, ⟨10657, 10689, 1024, 19, 5, 1⟩,
   ⟨10689, 10753, 1024, 19, 6, 2⟩, ⟨10753, 10817, 1024, 19, 6, 1⟩, ⟨10817, 10881, 1024, 19, 5, 1⟩,
   ⟨10881, 10945, 1024, 19, 5, 1⟩, ⟨10945, 11009, 1024, 19, 5, 1⟩, ⟨11009, 11073, 1024, 19, 5, 1⟩,
   ⟨11073, 11137, 1024, 19, 5, 1⟩, ⟨11137, 11201, 1024, 19, 5, 1⟩, ⟨11201, 11265, 1024, 19, 4, 1⟩,
   ⟨11265, 11329, 1024, 19, 4, 1⟩, ⟨11329, 11393, 1024, 19, 4, 1⟩, ⟨11393, 11457, 1024, 19, 4, 1⟩,
   ⟨11457, 11521, 1024, 19, 4, 1⟩, ⟨11521, 11585, 1024, 19, 4, 1⟩, ⟨11585, 11649, 1024, 19, 4, 1⟩,
   ⟨11649, 11713, 1024, 19, 4, 1⟩, ⟨11713, 11777, 1024, 19, 4, 1⟩, ⟨11777, 11841, 1024, 19, 4, 1⟩,
   ⟨11841, 11969, 1024, 19, 5, 1⟩, ⟨11969, 12097, 1024, 19, 5, 1⟩, ⟨12097, 12225, 1024, 19, 4, 1⟩,
   ⟨12225, 12353, 1024, 19, 4, 1⟩, ⟨12353, 12481, 1024, 18, 4, 1⟩, ⟨12481, 12609, 1024, 18, 4, 1⟩,
   ⟨12609, 12737, 1024, 18, 4, 1⟩, ⟨12737, 12865, 1024, 18, 4, 1⟩, ⟨12865, 12993, 1024, 18, 4, 1⟩,
   ⟨12993, 13121, 1024, 18, 4, 1⟩, ⟨13121, 13249, 1024, 18, 4, 1⟩, ⟨13249, 13377, 1024, 18, 4, 1⟩,
   ⟨13377, 13505, 1024, 18, 4, 1⟩, ⟨13505, 13633, 1024, 18, 4, 1⟩, ⟨13633, 13761, 1024, 18, 4, 1⟩,
   ⟨13761, 13889, 1024, 18, 3, 1⟩, ⟨13889, 14017, 1024, 18, 3, 1⟩, ⟨14017, 14145, 1024, 18, 3, 1⟩,
   ⟨14145, 14273, 1024, 18, 3, 1⟩, ⟨14273, 14529, 1024, 18, 5, 1⟩, ⟨14529, 14785, 1024, 17, 4, 1⟩,
   ⟨14785, 15041, 1024, 17, 4, 1⟩, ⟨15041, 15297, 1024, 17, 4, 1⟩, ⟨15297, 15553, 1024, 17, 4, 1⟩,
   ⟨15553, 15809, 1024, 17, 4, 1⟩, ⟨15809, 16065, 1024, 17, 3, 1⟩, ⟨16065, 16321, 1024, 17, 3, 1⟩,
   ⟨16321, 16577, 1024, 17, 3, 1⟩, ⟨16577, 16833, 1024, 16, 3, 1⟩, ⟨16833, 17089, 1024, 16, 3, 1⟩,
   ⟨17089, 17345, 1024, 16, 3, 1⟩, ⟨17345, 17601, 1024, 16, 3, 1⟩, ⟨17601, 17857, 1024, 16, 3, 1⟩,
   ⟨17857, 18113, 1024, 16, 3, 1⟩, ⟨18113, 18369, 1024, 16, 3, 1⟩, ⟨18369, 18625, 1024, 16, 3, 1⟩,
   ⟨18625, 18881, 1024, 15, 3, 1⟩, ⟨18881, 19137, 1024, 15, 3, 1⟩, ⟨19137, 19649, 1024, 15, 4, 1⟩]
def pcp053_ev4_s1_boxes_c4 : List EvenFastBox :=
  [⟨19649, 20161, 1024, 15, 4, 1⟩, ⟨20161, 20673, 1024, 15, 3, 1⟩, ⟨20673, 21185, 1024, 14, 3, 1⟩,
   ⟨21185, 21697, 1024, 14, 3, 1⟩, ⟨21697, 22209, 1024, 14, 3, 1⟩, ⟨22209, 22721, 1024, 14, 3, 1⟩,
   ⟨22721, 23233, 1024, 13, 3, 1⟩, ⟨23233, 23745, 1024, 13, 3, 1⟩, ⟨23745, 24257, 1024, 13, 3, 1⟩,
   ⟨24257, 24769, 1024, 13, 3, 1⟩, ⟨24769, 25281, 1024, 12, 3, 1⟩, ⟨25281, 25793, 1024, 12, 3, 1⟩,
   ⟨25793, 26305, 1024, 12, 3, 1⟩, ⟨26305, 26817, 1024, 12, 3, 1⟩, ⟨26817, 27329, 1024, 11, 3, 1⟩,
   ⟨27329, 27841, 1024, 11, 3, 1⟩, ⟨27841, 28353, 1024, 11, 3, 1⟩, ⟨28353, 28865, 1024, 11, 3, 1⟩,
   ⟨28865, 29377, 1024, 10, 2, 1⟩, ⟨29377, 30401, 1024, 10, 4, 1⟩, ⟨30401, 31425, 1024, 10, 3, 1⟩,
   ⟨31425, 32449, 1024, 9, 3, 1⟩, ⟨32449, 33473, 1024, 9, 3, 1⟩, ⟨33473, 34497, 1024, 8, 3, 1⟩,
   ⟨34497, 35521, 1024, 8, 3, 1⟩, ⟨35521, 36545, 1024, 7, 3, 1⟩, ⟨36545, 37569, 1024, 7, 3, 1⟩,
   ⟨37569, 38593, 1024, 6, 3, 1⟩, ⟨38593, 39617, 1024, 6, 3, 1⟩, ⟨39617, 40641, 1024, 5, 3, 1⟩,
   ⟨40641, 41665, 1024, 5, 3, 1⟩, ⟨41665, 42689, 1024, 4, 3, 1⟩, ⟨42689, 43713, 1024, 4, 2, 1⟩,
   ⟨43713, 44737, 1024, 3, 2, 1⟩, ⟨44737, 45761, 1024, 3, 2, 1⟩, ⟨45761, 46785, 1024, 2, 2, 0⟩,
   ⟨46785, 47809, 1024, 2, 2, 0⟩, ⟨47809, 49152, 1024, 1, 1, 1⟩]
def pcp053_ev4_s1_boxes : List EvenFastBox :=
  pcp053_ev4_s1_boxes_c0 ++ pcp053_ev4_s1_boxes_c1 ++ pcp053_ev4_s1_boxes_c2 ++
  pcp053_ev4_s1_boxes_c3 ++ pcp053_ev4_s1_boxes_c4
private theorem pcp053_ev4_s1_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp053_m11 pcp053_m12 pcp053_m22
      pcp053_m11Col pcp053_m12Col pcp053_m22Col
      pcp053_hsI pcp053_hσI pcp053_heI
      4 48 1 49152 1024
      7153 1024 rest = true) :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp053_m11 pcp053_m12 pcp053_m22
      pcp053_m11Col pcp053_m12Col pcp053_m22Col
      pcp053_hsI pcp053_hσI pcp053_heI
      4 48 1 49152 1024
      5555 1024 (pcp053_ev4_s1_boxes_c0 ++ rest) = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_15 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_16 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_17 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_18 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_19 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_20 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_21 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_22 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_23 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_24 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_25 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_26 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_27 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_28 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_29 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_30 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_31 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_32 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_33 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_34 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_35 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_36 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_37 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_38 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_39 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_40 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_41 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_42 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_43 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_44 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_45 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_46 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_47 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_48 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_49 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_50 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_51 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_52 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_53 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_54 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_55 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_56 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_57 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_58 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_59 <|
  hr
private theorem pcp053_ev4_s1_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp053_m11 pcp053_m12 pcp053_m22
      pcp053_m11Col pcp053_m12Col pcp053_m22Col
      pcp053_hsI pcp053_hσI pcp053_heI
      4 48 1 49152 1024
      8673 1024 rest = true) :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp053_m11 pcp053_m12 pcp053_m22
      pcp053_m11Col pcp053_m12Col pcp053_m22Col
      pcp053_hsI pcp053_hσI pcp053_heI
      4 48 1 49152 1024
      7153 1024 (pcp053_ev4_s1_boxes_c1 ++ rest) = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_60 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_61 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_62 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_63 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_64 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_65 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_66 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_67 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_68 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_69 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_70 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_71 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_72 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_73 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_74 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_75 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_76 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_77 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_78 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_79 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_80 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_81 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_82 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_83 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_84 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_85 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_86 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_87 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_88 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_89 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_90 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_91 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_92 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_93 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_94 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_95 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_96 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_97 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_98 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_99 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_100 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_101 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_102 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_103 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_104 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_105 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_106 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_107 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_108 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_109 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_110 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_111 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_112 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_113 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_114 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_115 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_116 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_117 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_118 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_119 <|
  hr
private theorem pcp053_ev4_s1_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp053_m11 pcp053_m12 pcp053_m22
      pcp053_m11Col pcp053_m12Col pcp053_m22Col
      pcp053_hsI pcp053_hσI pcp053_heI
      4 48 1 49152 1024
      10593 1024 rest = true) :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp053_m11 pcp053_m12 pcp053_m22
      pcp053_m11Col pcp053_m12Col pcp053_m22Col
      pcp053_hsI pcp053_hσI pcp053_heI
      4 48 1 49152 1024
      8673 1024 (pcp053_ev4_s1_boxes_c2 ++ rest) = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_120 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_121 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_122 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_123 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_124 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_125 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_126 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_127 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_128 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_129 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_130 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_131 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_132 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_133 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_134 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_135 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_136 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_137 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_138 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_139 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_140 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_141 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_142 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_143 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_144 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_145 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_146 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_147 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_148 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_149 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_150 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_151 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_152 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_153 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_154 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_155 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_156 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_157 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_158 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_159 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_160 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_161 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_162 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_163 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_164 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_165 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_166 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_167 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_168 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_169 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_170 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_171 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_172 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_173 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_174 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_175 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_176 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_177 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_178 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_179 <|
  hr
private theorem pcp053_ev4_s1_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp053_m11 pcp053_m12 pcp053_m22
      pcp053_m11Col pcp053_m12Col pcp053_m22Col
      pcp053_hsI pcp053_hσI pcp053_heI
      4 48 1 49152 1024
      19649 1024 rest = true) :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp053_m11 pcp053_m12 pcp053_m22
      pcp053_m11Col pcp053_m12Col pcp053_m22Col
      pcp053_hsI pcp053_hσI pcp053_heI
      4 48 1 49152 1024
      10593 1024 (pcp053_ev4_s1_boxes_c3 ++ rest) = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_180 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_181 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_182 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_183 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_184 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_185 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_186 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_187 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_188 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_189 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_190 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_191 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_192 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_193 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_194 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_195 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_196 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_197 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_198 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_199 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_200 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_201 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_202 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_203 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_204 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_205 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_206 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_207 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_208 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_209 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_210 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_211 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_212 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_213 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_214 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_215 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_216 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_217 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_218 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_219 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_220 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_221 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_222 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_223 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_224 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_225 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_226 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_227 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_228 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_229 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_230 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_231 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_232 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_233 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_234 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_235 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_236 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_237 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_238 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_239 <|
  hr
private theorem pcp053_ev4_s1_ok_last :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp053_m11 pcp053_m12 pcp053_m22
      pcp053_m11Col pcp053_m12Col pcp053_m22Col
      pcp053_hsI pcp053_hσI pcp053_heI
      4 48 1 49152 1024
      19649 1024 pcp053_ev4_s1_boxes_c4 = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_240 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_241 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_242 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_243 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_244 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_245 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_246 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_247 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_248 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_249 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_250 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_251 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_252 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_253 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_254 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_255 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_256 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_257 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_258 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_259 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_260 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_261 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_262 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_263 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_264 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_265 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_266 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_267 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_268 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_269 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_270 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_271 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_272 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_273 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_274 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_275 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_276 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp053_ev4_s1_277 <|
  checkEvenSegFast_nil (by decide)
theorem pcp053_ev4_s1_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp053_m11 pcp053_m12 pcp053_m22
      pcp053_m11Col pcp053_m12Col pcp053_m22Col
      pcp053_hsI pcp053_hσI pcp053_heI
      4 48 1 49152 1024
      5555 1024 pcp053_ev4_s1_boxes = true :=
  pcp053_ev4_s1_ok_s0 <|
  pcp053_ev4_s1_ok_s1 <|
  pcp053_ev4_s1_ok_s2 <|
  pcp053_ev4_s1_ok_s3 <|
  pcp053_ev4_s1_ok_last

theorem pcp053_ev4_s1 :
    OnRect 1027 1030 2605 2625 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp053_alpha 48 1 4
        5555 1024 49152 1024) :=
  pcp053_evenSeg 4 5555 1024 (by decide) 49152 1024 (by decide)
    pcp053_ev4_s1_boxes rfl pcp053_ev4_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
