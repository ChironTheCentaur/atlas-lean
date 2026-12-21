/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP020Core

/-!
# Parent Even Continuum Chunk 2 for `[103/200,517/1000]x[127/100,32/25]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp020_ev4_s0_0 :
    pcp020_evBoxOk 4
      ⟨320, 321, 64, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s0_1 :
    pcp020_evBoxOk 4
      ⟨321, 323, 64, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s0_2 :
    pcp020_evBoxOk 4
      ⟨323, 325, 64, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s0_3 :
    pcp020_evBoxOk 4
      ⟨325, 327, 64, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s0_4 :
    pcp020_evBoxOk 4
      ⟨327, 329, 64, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s0_5 :
    pcp020_evBoxOk 4
      ⟨329, 331, 64, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s0_6 :
    pcp020_evBoxOk 4
      ⟨331, 332, 64, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s0_7 :
    pcp020_evBoxOk 4
      ⟨332, 333, 64, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s0_8 :
    pcp020_evBoxOk 4
      ⟨333, 334, 64, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s0_9 :
    pcp020_evBoxOk 4
      ⟨334, 335, 64, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s0_10 :
    pcp020_evBoxOk 4
      ⟨335, 336, 64, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s0_11 :
    pcp020_evBoxOk 4
      ⟨336, 337, 64, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s0_12 :
    pcp020_evBoxOk 4
      ⟨337, 338, 64, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s0_13 :
    pcp020_evBoxOk 4
      ⟨676, 677, 128, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s0_14 :
    pcp020_evBoxOk 4
      ⟨677, 678, 128, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s0_15 :
    pcp020_evBoxOk 4
      ⟨678, 679, 128, 22, 8, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s0_16 :
    pcp020_evBoxOk 4
      ⟨679, 680, 128, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s0_17 :
    pcp020_evBoxOk 4
      ⟨680, 681, 128, 22, 8, 2⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s0_18 :
    pcp020_evBoxOk 4
      ⟨1362, 1363, 256, 26, 8, 2⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s0_19 :
    pcp020_evBoxOk 4
      ⟨2726, 2727, 512, 26, 8, 2⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s0_20 :
    pcp020_evBoxOk 4
      ⟨5454, 5455, 1024, 26, 8, 2⟩ = true := by
  decide +kernel
def pcp020_ev4_s0_boxes : List EvenFastBox :=
  [⟨320, 321, 64, 22, 6, 1⟩, ⟨321, 323, 64, 22, 6, 1⟩, ⟨323, 325, 64, 22, 6, 1⟩,
   ⟨325, 327, 64, 22, 6, 1⟩, ⟨327, 329, 64, 22, 6, 1⟩, ⟨329, 331, 64, 22, 7, 2⟩,
   ⟨331, 332, 64, 22, 6, 1⟩, ⟨332, 333, 64, 22, 6, 1⟩, ⟨333, 334, 64, 22, 6, 1⟩,
   ⟨334, 335, 64, 22, 7, 1⟩, ⟨335, 336, 64, 22, 7, 1⟩, ⟨336, 337, 64, 22, 7, 2⟩,
   ⟨337, 338, 64, 22, 7, 2⟩, ⟨676, 677, 128, 22, 7, 1⟩, ⟨677, 678, 128, 22, 7, 1⟩,
   ⟨678, 679, 128, 22, 8, 1⟩, ⟨679, 680, 128, 22, 7, 2⟩, ⟨680, 681, 128, 22, 8, 2⟩,
   ⟨1362, 1363, 256, 26, 8, 2⟩, ⟨2726, 2727, 512, 26, 8, 2⟩, ⟨5454, 5455, 1024, 26, 8, 2⟩]
theorem pcp020_ev4_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp020_m11 pcp020_m12 pcp020_m22
      pcp020_m11Col pcp020_m12Col pcp020_m22Col
      pcp020_hsI pcp020_hσI pcp020_heI
      4 48 1 5455 1024 320 64 pcp020_ev4_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s0_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s0_15 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s0_16 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s0_17 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s0_18 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s0_19 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s0_20 <|
  checkEvenSegFast_nil (by decide)

theorem pcp020_ev4_s0 :
    OnRect 515 517 1270 1280 1000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp020_alpha 48 1 4
        320 64 5455 1024) :=
  pcp020_evenSeg 4 320 64 (by decide) 5455 1024 (by decide)
    pcp020_ev4_s0_boxes rfl pcp020_ev4_s0_ok

theorem pcp020_ev4_s1_0 :
    pcp020_evBoxOk 4
      ⟨5567, 5569, 1024, 26, 9, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s1_1 :
    pcp020_evBoxOk 4
      ⟨5569, 5573, 1024, 26, 7, 2⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s1_2 :
    pcp020_evBoxOk 4
      ⟨5573, 5581, 1024, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s1_3 :
    pcp020_evBoxOk 4
      ⟨5581, 5589, 1024, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s1_4 :
    pcp020_evBoxOk 4
      ⟨5589, 5597, 1024, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s1_5 :
    pcp020_evBoxOk 4
      ⟨5597, 5605, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s1_6 :
    pcp020_evBoxOk 4
      ⟨5605, 5613, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s1_7 :
    pcp020_evBoxOk 4
      ⟨5613, 5629, 1024, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s1_8 :
    pcp020_evBoxOk 4
      ⟨5629, 5645, 1024, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s1_9 :
    pcp020_evBoxOk 4
      ⟨5645, 5661, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s1_10 :
    pcp020_evBoxOk 4
      ⟨5661, 5677, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s1_11 :
    pcp020_evBoxOk 4
      ⟨5677, 5693, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s1_12 :
    pcp020_evBoxOk 4
      ⟨5693, 5709, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s1_13 :
    pcp020_evBoxOk 4
      ⟨5709, 5725, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s1_14 :
    pcp020_evBoxOk 4
      ⟨5725, 5741, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s1_15 :
    pcp020_evBoxOk 4
      ⟨5741, 5757, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s1_16 :
    pcp020_evBoxOk 4
      ⟨5757, 5773, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s1_17 :
    pcp020_evBoxOk 4
      ⟨5773, 5789, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s1_18 :
    pcp020_evBoxOk 4
      ⟨5789, 5805, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s1_19 :
    pcp020_evBoxOk 4
      ⟨5805, 5821, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s1_20 :
    pcp020_evBoxOk 4
      ⟨5821, 5853, 1024, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s1_21 :
    pcp020_evBoxOk 4
      ⟨5853, 5885, 1024, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s1_22 :
    pcp020_evBoxOk 4
      ⟨5885, 5917, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s1_23 :
    pcp020_evBoxOk 4
      ⟨5917, 5949, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s1_24 :
    pcp020_evBoxOk 4
      ⟨5949, 5981, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s1_25 :
    pcp020_evBoxOk 4
      ⟨5981, 6013, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s1_26 :
    pcp020_evBoxOk 4
      ⟨6013, 6045, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s1_27 :
    pcp020_evBoxOk 4
      ⟨6045, 6077, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s1_28 :
    pcp020_evBoxOk 4
      ⟨6077, 6109, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s1_29 :
    pcp020_evBoxOk 4
      ⟨6109, 6141, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s1_30 :
    pcp020_evBoxOk 4
      ⟨6141, 6173, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s1_31 :
    pcp020_evBoxOk 4
      ⟨6173, 6205, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s1_32 :
    pcp020_evBoxOk 4
      ⟨6205, 6237, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s1_33 :
    pcp020_evBoxOk 4
      ⟨6237, 6269, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s1_34 :
    pcp020_evBoxOk 4
      ⟨6269, 6301, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s1_35 :
    pcp020_evBoxOk 4
      ⟨6301, 6333, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s1_36 :
    pcp020_evBoxOk 4
      ⟨6333, 6365, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s1_37 :
    pcp020_evBoxOk 4
      ⟨6365, 6397, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s1_38 :
    pcp020_evBoxOk 4
      ⟨6397, 6429, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s1_39 :
    pcp020_evBoxOk 4
      ⟨6429, 6461, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s1_40 :
    pcp020_evBoxOk 4
      ⟨6461, 6493, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s1_41 :
    pcp020_evBoxOk 4
      ⟨6493, 6525, 1024, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s1_42 :
    pcp020_evBoxOk 4
      ⟨6525, 6557, 1024, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s1_43 :
    pcp020_evBoxOk 4
      ⟨6557, 6573, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s1_44 :
    pcp020_evBoxOk 4
      ⟨6573, 6589, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s1_45 :
    pcp020_evBoxOk 4
      ⟨6589, 6605, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s1_46 :
    pcp020_evBoxOk 4
      ⟨6605, 6621, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s1_47 :
    pcp020_evBoxOk 4
      ⟨6621, 6637, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s1_48 :
    pcp020_evBoxOk 4
      ⟨6637, 6653, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s1_49 :
    pcp020_evBoxOk 4
      ⟨6653, 6669, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s1_50 :
    pcp020_evBoxOk 4
      ⟨6669, 6685, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s1_51 :
    pcp020_evBoxOk 4
      ⟨6685, 6701, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s1_52 :
    pcp020_evBoxOk 4
      ⟨6701, 6717, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s1_53 :
    pcp020_evBoxOk 4
      ⟨6717, 6733, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s1_54 :
    pcp020_evBoxOk 4
      ⟨6733, 6749, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s1_55 :
    pcp020_evBoxOk 4
      ⟨6749, 6765, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s1_56 :
    pcp020_evBoxOk 4
      ⟨6765, 6781, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s1_57 :
    pcp020_evBoxOk 4
      ⟨6781, 6797, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s1_58 :
    pcp020_evBoxOk 4
      ⟨6797, 6813, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s1_59 :
    pcp020_evBoxOk 4
      ⟨6813, 6829, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s1_60 :
    pcp020_evBoxOk 4
      ⟨6829, 6845, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s1_61 :
    pcp020_evBoxOk 4
      ⟨6845, 6861, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s1_62 :
    pcp020_evBoxOk 4
      ⟨6861, 6877, 1024, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s1_63 :
    pcp020_evBoxOk 4
      ⟨6877, 6893, 1024, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s1_64 :
    pcp020_evBoxOk 4
      ⟨6893, 6909, 1024, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s1_65 :
    pcp020_evBoxOk 4
      ⟨6909, 6925, 1024, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s1_66 :
    pcp020_evBoxOk 4
      ⟨6925, 6933, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s1_67 :
    pcp020_evBoxOk 4
      ⟨6933, 6941, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s1_68 :
    pcp020_evBoxOk 4
      ⟨6941, 6949, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s1_69 :
    pcp020_evBoxOk 4
      ⟨6949, 6957, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s1_70 :
    pcp020_evBoxOk 4
      ⟨6957, 6965, 1024, 21, 8, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s1_71 :
    pcp020_evBoxOk 4
      ⟨6965, 6973, 1024, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s1_72 :
    pcp020_evBoxOk 4
      ⟨6973, 6981, 1024, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s1_73 :
    pcp020_evBoxOk 4
      ⟨6981, 6989, 1024, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s1_74 :
    pcp020_evBoxOk 4
      ⟨6989, 6997, 1024, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s1_75 :
    pcp020_evBoxOk 4
      ⟨6997, 7005, 1024, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s1_76 :
    pcp020_evBoxOk 4
      ⟨7005, 7013, 1024, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s1_77 :
    pcp020_evBoxOk 4
      ⟨7013, 7021, 1024, 21, 8, 2⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s1_78 :
    pcp020_evBoxOk 4
      ⟨7021, 7025, 1024, 25, 7, 2⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s1_79 :
    pcp020_evBoxOk 4
      ⟨7025, 7029, 1024, 25, 7, 2⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s1_80 :
    pcp020_evBoxOk 4
      ⟨7029, 7033, 1024, 25, 8, 2⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s1_81 :
    pcp020_evBoxOk 4
      ⟨7033, 7037, 1024, 25, 8, 2⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s1_82 :
    pcp020_evBoxOk 4
      ⟨7037, 7039, 1024, 25, 8, 2⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s1_83 :
    pcp020_evBoxOk 4
      ⟨7039, 7041, 1024, 25, 8, 2⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s1_84 :
    pcp020_evBoxOk 4
      ⟨7041, 7042, 1024, 25, 8, 2⟩ = true := by
  decide +kernel
def pcp020_ev4_s1_boxes_c0 : List EvenFastBox :=
  [⟨5567, 5569, 1024, 26, 9, 1⟩, ⟨5569, 5573, 1024, 26, 7, 2⟩, ⟨5573, 5581, 1024, 22, 7, 2⟩,
   ⟨5581, 5589, 1024, 22, 7, 2⟩, ⟨5589, 5597, 1024, 22, 7, 2⟩, ⟨5597, 5605, 1024, 22, 7, 1⟩,
   ⟨5605, 5613, 1024, 22, 7, 1⟩, ⟨5613, 5629, 1024, 22, 7, 2⟩, ⟨5629, 5645, 1024, 22, 7, 2⟩,
   ⟨5645, 5661, 1024, 22, 7, 1⟩, ⟨5661, 5677, 1024, 22, 7, 1⟩, ⟨5677, 5693, 1024, 22, 6, 1⟩,
   ⟨5693, 5709, 1024, 22, 6, 1⟩, ⟨5709, 5725, 1024, 22, 6, 1⟩, ⟨5725, 5741, 1024, 22, 6, 1⟩,
   ⟨5741, 5757, 1024, 22, 6, 1⟩, ⟨5757, 5773, 1024, 22, 6, 1⟩, ⟨5773, 5789, 1024, 22, 6, 1⟩,
   ⟨5789, 5805, 1024, 22, 6, 1⟩, ⟨5805, 5821, 1024, 22, 6, 1⟩, ⟨5821, 5853, 1024, 22, 7, 2⟩,
   ⟨5853, 5885, 1024, 22, 7, 2⟩, ⟨5885, 5917, 1024, 22, 7, 1⟩, ⟨5917, 5949, 1024, 22, 7, 1⟩,
   ⟨5949, 5981, 1024, 22, 6, 1⟩, ⟨5981, 6013, 1024, 22, 6, 1⟩, ⟨6013, 6045, 1024, 22, 6, 1⟩,
   ⟨6045, 6077, 1024, 22, 6, 1⟩, ⟨6077, 6109, 1024, 22, 6, 1⟩, ⟨6109, 6141, 1024, 22, 6, 1⟩,
   ⟨6141, 6173, 1024, 22, 6, 1⟩, ⟨6173, 6205, 1024, 21, 6, 1⟩, ⟨6205, 6237, 1024, 21, 6, 1⟩,
   ⟨6237, 6269, 1024, 21, 6, 1⟩, ⟨6269, 6301, 1024, 21, 6, 1⟩, ⟨6301, 6333, 1024, 21, 6, 1⟩,
   ⟨6333, 6365, 1024, 21, 6, 1⟩, ⟨6365, 6397, 1024, 21, 6, 1⟩, ⟨6397, 6429, 1024, 21, 6, 1⟩,
   ⟨6429, 6461, 1024, 21, 7, 1⟩, ⟨6461, 6493, 1024, 21, 7, 1⟩, ⟨6493, 6525, 1024, 21, 7, 2⟩,
   ⟨6525, 6557, 1024, 21, 7, 2⟩, ⟨6557, 6573, 1024, 21, 6, 1⟩, ⟨6573, 6589, 1024, 21, 6, 1⟩,
   ⟨6589, 6605, 1024, 21, 6, 1⟩, ⟨6605, 6621, 1024, 21, 6, 1⟩, ⟨6621, 6637, 1024, 21, 6, 1⟩,
   ⟨6637, 6653, 1024, 21, 6, 1⟩, ⟨6653, 6669, 1024, 21, 6, 1⟩, ⟨6669, 6685, 1024, 21, 6, 1⟩,
   ⟨6685, 6701, 1024, 21, 6, 1⟩, ⟨6701, 6717, 1024, 21, 6, 1⟩, ⟨6717, 6733, 1024, 21, 6, 1⟩,
   ⟨6733, 6749, 1024, 21, 6, 1⟩, ⟨6749, 6765, 1024, 21, 6, 1⟩, ⟨6765, 6781, 1024, 21, 6, 1⟩,
   ⟨6781, 6797, 1024, 21, 6, 1⟩, ⟨6797, 6813, 1024, 21, 7, 1⟩, ⟨6813, 6829, 1024, 21, 7, 1⟩]
def pcp020_ev4_s1_boxes_c1 : List EvenFastBox :=
  [⟨6829, 6845, 1024, 21, 7, 1⟩, ⟨6845, 6861, 1024, 21, 7, 1⟩, ⟨6861, 6877, 1024, 21, 7, 2⟩,
   ⟨6877, 6893, 1024, 21, 7, 2⟩, ⟨6893, 6909, 1024, 21, 7, 2⟩, ⟨6909, 6925, 1024, 21, 7, 2⟩,
   ⟨6925, 6933, 1024, 21, 7, 1⟩, ⟨6933, 6941, 1024, 21, 7, 1⟩, ⟨6941, 6949, 1024, 21, 7, 1⟩,
   ⟨6949, 6957, 1024, 21, 7, 1⟩, ⟨6957, 6965, 1024, 21, 8, 1⟩, ⟨6965, 6973, 1024, 21, 7, 2⟩,
   ⟨6973, 6981, 1024, 21, 7, 2⟩, ⟨6981, 6989, 1024, 21, 7, 2⟩, ⟨6989, 6997, 1024, 21, 7, 2⟩,
   ⟨6997, 7005, 1024, 21, 7, 2⟩, ⟨7005, 7013, 1024, 21, 7, 2⟩, ⟨7013, 7021, 1024, 21, 8, 2⟩,
   ⟨7021, 7025, 1024, 25, 7, 2⟩, ⟨7025, 7029, 1024, 25, 7, 2⟩, ⟨7029, 7033, 1024, 25, 8, 2⟩,
   ⟨7033, 7037, 1024, 25, 8, 2⟩, ⟨7037, 7039, 1024, 25, 8, 2⟩, ⟨7039, 7041, 1024, 25, 8, 2⟩,
   ⟨7041, 7042, 1024, 25, 8, 2⟩]
def pcp020_ev4_s1_boxes : List EvenFastBox :=
  pcp020_ev4_s1_boxes_c0 ++ pcp020_ev4_s1_boxes_c1
private theorem pcp020_ev4_s1_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp020_m11 pcp020_m12 pcp020_m22
      pcp020_m11Col pcp020_m12Col pcp020_m22Col
      pcp020_hsI pcp020_hσI pcp020_heI
      4 48 1 7042 1024
      6829 1024 rest = true) :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp020_m11 pcp020_m12 pcp020_m22
      pcp020_m11Col pcp020_m12Col pcp020_m22Col
      pcp020_hsI pcp020_hσI pcp020_heI
      4 48 1 7042 1024
      5567 1024 (pcp020_ev4_s1_boxes_c0 ++ rest) = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s1_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s1_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s1_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s1_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s1_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s1_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s1_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s1_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s1_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s1_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s1_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s1_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s1_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s1_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s1_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s1_15 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s1_16 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s1_17 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s1_18 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s1_19 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s1_20 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s1_21 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s1_22 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s1_23 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s1_24 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s1_25 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s1_26 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s1_27 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s1_28 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s1_29 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s1_30 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s1_31 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s1_32 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s1_33 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s1_34 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s1_35 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s1_36 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s1_37 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s1_38 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s1_39 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s1_40 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s1_41 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s1_42 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s1_43 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s1_44 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s1_45 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s1_46 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s1_47 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s1_48 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s1_49 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s1_50 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s1_51 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s1_52 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s1_53 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s1_54 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s1_55 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s1_56 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s1_57 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s1_58 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s1_59 <|
  hr
private theorem pcp020_ev4_s1_ok_last :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp020_m11 pcp020_m12 pcp020_m22
      pcp020_m11Col pcp020_m12Col pcp020_m22Col
      pcp020_hsI pcp020_hσI pcp020_heI
      4 48 1 7042 1024
      6829 1024 pcp020_ev4_s1_boxes_c1 = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s1_60 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s1_61 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s1_62 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s1_63 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s1_64 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s1_65 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s1_66 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s1_67 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s1_68 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s1_69 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s1_70 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s1_71 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s1_72 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s1_73 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s1_74 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s1_75 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s1_76 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s1_77 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s1_78 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s1_79 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s1_80 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s1_81 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s1_82 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s1_83 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s1_84 <|
  checkEvenSegFast_nil (by decide)
theorem pcp020_ev4_s1_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp020_m11 pcp020_m12 pcp020_m22
      pcp020_m11Col pcp020_m12Col pcp020_m22Col
      pcp020_hsI pcp020_hσI pcp020_heI
      4 48 1 7042 1024
      5567 1024 pcp020_ev4_s1_boxes = true :=
  pcp020_ev4_s1_ok_s0 <|
  pcp020_ev4_s1_ok_last

theorem pcp020_ev4_s1 :
    OnRect 515 517 1270 1280 1000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp020_alpha 48 1 4
        5567 1024 7042 1024) :=
  pcp020_evenSeg 4 5567 1024 (by decide) 7042 1024 (by decide)
    pcp020_ev4_s1_boxes rfl pcp020_ev4_s1_ok

theorem pcp020_ev4_s2_0 :
    pcp020_evBoxOk 4
      ⟨3609, 3610, 512, 25, 8, 2⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_1 :
    pcp020_evBoxOk 4
      ⟨1805, 1806, 256, 25, 8, 2⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_2 :
    pcp020_evBoxOk 4
      ⟨1806, 1807, 256, 25, 8, 2⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_3 :
    pcp020_evBoxOk 4
      ⟨1807, 1808, 256, 25, 7, 2⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_4 :
    pcp020_evBoxOk 4
      ⟨1808, 1809, 256, 25, 7, 2⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_5 :
    pcp020_evBoxOk 4
      ⟨1809, 1811, 256, 21, 9, 2⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_6 :
    pcp020_evBoxOk 4
      ⟨1811, 1813, 256, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_7 :
    pcp020_evBoxOk 4
      ⟨1813, 1815, 256, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_8 :
    pcp020_evBoxOk 4
      ⟨1815, 1817, 256, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_9 :
    pcp020_evBoxOk 4
      ⟨1817, 1819, 256, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_10 :
    pcp020_evBoxOk 4
      ⟨1819, 1821, 256, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_11 :
    pcp020_evBoxOk 4
      ⟨1821, 1823, 256, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_12 :
    pcp020_evBoxOk 4
      ⟨1823, 1825, 256, 21, 8, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_13 :
    pcp020_evBoxOk 4
      ⟨1825, 1827, 256, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_14 :
    pcp020_evBoxOk 4
      ⟨1827, 1829, 256, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_15 :
    pcp020_evBoxOk 4
      ⟨1829, 1831, 256, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_16 :
    pcp020_evBoxOk 4
      ⟨1831, 1833, 256, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_17 :
    pcp020_evBoxOk 4
      ⟨1833, 1837, 256, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_18 :
    pcp020_evBoxOk 4
      ⟨1837, 1841, 256, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_19 :
    pcp020_evBoxOk 4
      ⟨1841, 1845, 256, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_20 :
    pcp020_evBoxOk 4
      ⟨1845, 1849, 256, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_21 :
    pcp020_evBoxOk 4
      ⟨1849, 1853, 256, 21, 8, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_22 :
    pcp020_evBoxOk 4
      ⟨1853, 1857, 256, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_23 :
    pcp020_evBoxOk 4
      ⟨1857, 1861, 256, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_24 :
    pcp020_evBoxOk 4
      ⟨1861, 1865, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_25 :
    pcp020_evBoxOk 4
      ⟨1865, 1869, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_26 :
    pcp020_evBoxOk 4
      ⟨1869, 1873, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_27 :
    pcp020_evBoxOk 4
      ⟨1873, 1877, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_28 :
    pcp020_evBoxOk 4
      ⟨1877, 1881, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_29 :
    pcp020_evBoxOk 4
      ⟨1881, 1885, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_30 :
    pcp020_evBoxOk 4
      ⟨1885, 1889, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_31 :
    pcp020_evBoxOk 4
      ⟨1889, 1893, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_32 :
    pcp020_evBoxOk 4
      ⟨1893, 1897, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_33 :
    pcp020_evBoxOk 4
      ⟨1897, 1901, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_34 :
    pcp020_evBoxOk 4
      ⟨1901, 1905, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_35 :
    pcp020_evBoxOk 4
      ⟨1905, 1909, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_36 :
    pcp020_evBoxOk 4
      ⟨1909, 1913, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_37 :
    pcp020_evBoxOk 4
      ⟨1913, 1917, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_38 :
    pcp020_evBoxOk 4
      ⟨1917, 1921, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_39 :
    pcp020_evBoxOk 4
      ⟨1921, 1929, 256, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_40 :
    pcp020_evBoxOk 4
      ⟨1929, 1937, 256, 21, 6, 2⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_41 :
    pcp020_evBoxOk 4
      ⟨1937, 1945, 256, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_42 :
    pcp020_evBoxOk 4
      ⟨1945, 1953, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_43 :
    pcp020_evBoxOk 4
      ⟨1953, 1961, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_44 :
    pcp020_evBoxOk 4
      ⟨1961, 1969, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_45 :
    pcp020_evBoxOk 4
      ⟨1969, 1977, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_46 :
    pcp020_evBoxOk 4
      ⟨1977, 1985, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_47 :
    pcp020_evBoxOk 4
      ⟨1985, 1993, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_48 :
    pcp020_evBoxOk 4
      ⟨1993, 2001, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_49 :
    pcp020_evBoxOk 4
      ⟨2001, 2009, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_50 :
    pcp020_evBoxOk 4
      ⟨2009, 2017, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_51 :
    pcp020_evBoxOk 4
      ⟨2017, 2025, 256, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_52 :
    pcp020_evBoxOk 4
      ⟨2025, 2033, 256, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_53 :
    pcp020_evBoxOk 4
      ⟨2033, 2041, 256, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_54 :
    pcp020_evBoxOk 4
      ⟨2041, 2049, 256, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_55 :
    pcp020_evBoxOk 4
      ⟨2049, 2057, 256, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_56 :
    pcp020_evBoxOk 4
      ⟨2057, 2065, 256, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_57 :
    pcp020_evBoxOk 4
      ⟨2065, 2073, 256, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_58 :
    pcp020_evBoxOk 4
      ⟨2073, 2081, 256, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_59 :
    pcp020_evBoxOk 4
      ⟨2081, 2089, 256, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_60 :
    pcp020_evBoxOk 4
      ⟨2089, 2097, 256, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_61 :
    pcp020_evBoxOk 4
      ⟨2097, 2105, 256, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_62 :
    pcp020_evBoxOk 4
      ⟨2105, 2113, 256, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_63 :
    pcp020_evBoxOk 4
      ⟨2113, 2121, 256, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_64 :
    pcp020_evBoxOk 4
      ⟨2121, 2129, 256, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_65 :
    pcp020_evBoxOk 4
      ⟨2129, 2137, 256, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_66 :
    pcp020_evBoxOk 4
      ⟨2137, 2145, 256, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_67 :
    pcp020_evBoxOk 4
      ⟨2145, 2153, 256, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_68 :
    pcp020_evBoxOk 4
      ⟨2153, 2161, 256, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_69 :
    pcp020_evBoxOk 4
      ⟨2161, 2169, 256, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_70 :
    pcp020_evBoxOk 4
      ⟨2169, 2177, 256, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_71 :
    pcp020_evBoxOk 4
      ⟨2177, 2185, 256, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_72 :
    pcp020_evBoxOk 4
      ⟨2185, 2193, 256, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_73 :
    pcp020_evBoxOk 4
      ⟨2193, 2201, 256, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_74 :
    pcp020_evBoxOk 4
      ⟨2201, 2209, 256, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_75 :
    pcp020_evBoxOk 4
      ⟨2209, 2217, 256, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_76 :
    pcp020_evBoxOk 4
      ⟨2217, 2225, 256, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_77 :
    pcp020_evBoxOk 4
      ⟨2225, 2233, 256, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_78 :
    pcp020_evBoxOk 4
      ⟨2233, 2241, 256, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_79 :
    pcp020_evBoxOk 4
      ⟨2241, 2249, 256, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_80 :
    pcp020_evBoxOk 4
      ⟨2249, 2257, 256, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_81 :
    pcp020_evBoxOk 4
      ⟨2257, 2265, 256, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_82 :
    pcp020_evBoxOk 4
      ⟨2265, 2273, 256, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_83 :
    pcp020_evBoxOk 4
      ⟨2273, 2281, 256, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_84 :
    pcp020_evBoxOk 4
      ⟨2281, 2289, 256, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_85 :
    pcp020_evBoxOk 4
      ⟨2289, 2297, 256, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_86 :
    pcp020_evBoxOk 4
      ⟨2297, 2305, 256, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_87 :
    pcp020_evBoxOk 4
      ⟨2305, 2313, 256, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_88 :
    pcp020_evBoxOk 4
      ⟨2313, 2321, 256, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_89 :
    pcp020_evBoxOk 4
      ⟨2321, 2329, 256, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_90 :
    pcp020_evBoxOk 4
      ⟨2329, 2337, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_91 :
    pcp020_evBoxOk 4
      ⟨2337, 2345, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_92 :
    pcp020_evBoxOk 4
      ⟨2345, 2353, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_93 :
    pcp020_evBoxOk 4
      ⟨2353, 2361, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_94 :
    pcp020_evBoxOk 4
      ⟨2361, 2369, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_95 :
    pcp020_evBoxOk 4
      ⟨2369, 2377, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_96 :
    pcp020_evBoxOk 4
      ⟨2377, 2385, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_97 :
    pcp020_evBoxOk 4
      ⟨2385, 2393, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_98 :
    pcp020_evBoxOk 4
      ⟨2393, 2401, 256, 20, 7, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_99 :
    pcp020_evBoxOk 4
      ⟨2401, 2409, 256, 20, 6, 2⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_100 :
    pcp020_evBoxOk 4
      ⟨2409, 2417, 256, 20, 7, 2⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_101 :
    pcp020_evBoxOk 4
      ⟨2417, 2421, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_102 :
    pcp020_evBoxOk 4
      ⟨2421, 2425, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_103 :
    pcp020_evBoxOk 4
      ⟨2425, 2429, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_104 :
    pcp020_evBoxOk 4
      ⟨2429, 2433, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_105 :
    pcp020_evBoxOk 4
      ⟨2433, 2437, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_106 :
    pcp020_evBoxOk 4
      ⟨2437, 2441, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_107 :
    pcp020_evBoxOk 4
      ⟨2441, 2445, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_108 :
    pcp020_evBoxOk 4
      ⟨2445, 2449, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_109 :
    pcp020_evBoxOk 4
      ⟨2449, 2453, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_110 :
    pcp020_evBoxOk 4
      ⟨2453, 2457, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_111 :
    pcp020_evBoxOk 4
      ⟨2457, 2461, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_112 :
    pcp020_evBoxOk 4
      ⟨2461, 2465, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_113 :
    pcp020_evBoxOk 4
      ⟨2465, 2469, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_114 :
    pcp020_evBoxOk 4
      ⟨2469, 2473, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_115 :
    pcp020_evBoxOk 4
      ⟨2473, 2477, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_116 :
    pcp020_evBoxOk 4
      ⟨2477, 2481, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_117 :
    pcp020_evBoxOk 4
      ⟨2481, 2485, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_118 :
    pcp020_evBoxOk 4
      ⟨2485, 2489, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_119 :
    pcp020_evBoxOk 4
      ⟨2489, 2493, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_120 :
    pcp020_evBoxOk 4
      ⟨2493, 2497, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_121 :
    pcp020_evBoxOk 4
      ⟨2497, 2501, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_122 :
    pcp020_evBoxOk 4
      ⟨2501, 2505, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_123 :
    pcp020_evBoxOk 4
      ⟨2505, 2509, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_124 :
    pcp020_evBoxOk 4
      ⟨2509, 2513, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_125 :
    pcp020_evBoxOk 4
      ⟨2513, 2517, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_126 :
    pcp020_evBoxOk 4
      ⟨2517, 2521, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_127 :
    pcp020_evBoxOk 4
      ⟨2521, 2525, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_128 :
    pcp020_evBoxOk 4
      ⟨2525, 2529, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_129 :
    pcp020_evBoxOk 4
      ⟨2529, 2533, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_130 :
    pcp020_evBoxOk 4
      ⟨2533, 2537, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_131 :
    pcp020_evBoxOk 4
      ⟨2537, 2541, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_132 :
    pcp020_evBoxOk 4
      ⟨2541, 2545, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_133 :
    pcp020_evBoxOk 4
      ⟨2545, 2549, 256, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_134 :
    pcp020_evBoxOk 4
      ⟨2549, 2553, 256, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_135 :
    pcp020_evBoxOk 4
      ⟨2553, 2561, 256, 20, 7, 2⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_136 :
    pcp020_evBoxOk 4
      ⟨2561, 2569, 256, 19, 6, 2⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_137 :
    pcp020_evBoxOk 4
      ⟨2569, 2577, 256, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_138 :
    pcp020_evBoxOk 4
      ⟨2577, 2585, 256, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_139 :
    pcp020_evBoxOk 4
      ⟨2585, 2593, 256, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_140 :
    pcp020_evBoxOk 4
      ⟨2593, 2601, 256, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_141 :
    pcp020_evBoxOk 4
      ⟨2601, 2609, 256, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_142 :
    pcp020_evBoxOk 4
      ⟨2609, 2617, 256, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_143 :
    pcp020_evBoxOk 4
      ⟨2617, 2625, 256, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_144 :
    pcp020_evBoxOk 4
      ⟨2625, 2633, 256, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_145 :
    pcp020_evBoxOk 4
      ⟨2633, 2641, 256, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_146 :
    pcp020_evBoxOk 4
      ⟨2641, 2649, 256, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_147 :
    pcp020_evBoxOk 4
      ⟨2649, 2657, 256, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_148 :
    pcp020_evBoxOk 4
      ⟨2657, 2665, 256, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_149 :
    pcp020_evBoxOk 4
      ⟨2665, 2673, 256, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_150 :
    pcp020_evBoxOk 4
      ⟨2673, 2681, 256, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_151 :
    pcp020_evBoxOk 4
      ⟨2681, 2689, 256, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_152 :
    pcp020_evBoxOk 4
      ⟨2689, 2705, 256, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_153 :
    pcp020_evBoxOk 4
      ⟨2705, 2721, 256, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_154 :
    pcp020_evBoxOk 4
      ⟨2721, 2737, 256, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_155 :
    pcp020_evBoxOk 4
      ⟨2737, 2753, 256, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_156 :
    pcp020_evBoxOk 4
      ⟨2753, 2769, 256, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_157 :
    pcp020_evBoxOk 4
      ⟨2769, 2785, 256, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_158 :
    pcp020_evBoxOk 4
      ⟨2785, 2801, 256, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_159 :
    pcp020_evBoxOk 4
      ⟨2801, 2817, 256, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_160 :
    pcp020_evBoxOk 4
      ⟨2817, 2833, 256, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_161 :
    pcp020_evBoxOk 4
      ⟨2833, 2849, 256, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_162 :
    pcp020_evBoxOk 4
      ⟨2849, 2865, 256, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_163 :
    pcp020_evBoxOk 4
      ⟨2865, 2881, 256, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_164 :
    pcp020_evBoxOk 4
      ⟨2881, 2897, 256, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_165 :
    pcp020_evBoxOk 4
      ⟨2897, 2913, 256, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_166 :
    pcp020_evBoxOk 4
      ⟨2913, 2929, 256, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_167 :
    pcp020_evBoxOk 4
      ⟨2929, 2945, 256, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_168 :
    pcp020_evBoxOk 4
      ⟨2945, 2977, 256, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_169 :
    pcp020_evBoxOk 4
      ⟨2977, 3009, 256, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_170 :
    pcp020_evBoxOk 4
      ⟨3009, 3041, 256, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_171 :
    pcp020_evBoxOk 4
      ⟨3041, 3073, 256, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_172 :
    pcp020_evBoxOk 4
      ⟨3073, 3105, 256, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_173 :
    pcp020_evBoxOk 4
      ⟨3105, 3137, 256, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_174 :
    pcp020_evBoxOk 4
      ⟨3137, 3169, 256, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_175 :
    pcp020_evBoxOk 4
      ⟨3169, 3201, 256, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_176 :
    pcp020_evBoxOk 4
      ⟨3201, 3233, 256, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_177 :
    pcp020_evBoxOk 4
      ⟨3233, 3265, 256, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_178 :
    pcp020_evBoxOk 4
      ⟨3265, 3297, 256, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_179 :
    pcp020_evBoxOk 4
      ⟨3297, 3329, 256, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_180 :
    pcp020_evBoxOk 4
      ⟨3329, 3361, 256, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_181 :
    pcp020_evBoxOk 4
      ⟨3361, 3393, 256, 18, 3, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_182 :
    pcp020_evBoxOk 4
      ⟨3393, 3425, 256, 18, 3, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_183 :
    pcp020_evBoxOk 4
      ⟨3425, 3457, 256, 18, 3, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_184 :
    pcp020_evBoxOk 4
      ⟨3457, 3521, 256, 18, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_185 :
    pcp020_evBoxOk 4
      ⟨3521, 3585, 256, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_186 :
    pcp020_evBoxOk 4
      ⟨3585, 3649, 256, 17, 4, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_187 :
    pcp020_evBoxOk 4
      ⟨3649, 3713, 256, 17, 4, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_188 :
    pcp020_evBoxOk 4
      ⟨3713, 3777, 256, 17, 4, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_189 :
    pcp020_evBoxOk 4
      ⟨3777, 3841, 256, 17, 3, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_190 :
    pcp020_evBoxOk 4
      ⟨3841, 3905, 256, 17, 3, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_191 :
    pcp020_evBoxOk 4
      ⟨3905, 3969, 256, 17, 3, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_192 :
    pcp020_evBoxOk 4
      ⟨3969, 4033, 256, 17, 3, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_193 :
    pcp020_evBoxOk 4
      ⟨4033, 4097, 256, 17, 3, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_194 :
    pcp020_evBoxOk 4
      ⟨4097, 4161, 256, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_195 :
    pcp020_evBoxOk 4
      ⟨4161, 4225, 256, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_196 :
    pcp020_evBoxOk 4
      ⟨4225, 4289, 256, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_197 :
    pcp020_evBoxOk 4
      ⟨4289, 4353, 256, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_198 :
    pcp020_evBoxOk 4
      ⟨4353, 4417, 256, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_199 :
    pcp020_evBoxOk 4
      ⟨4417, 4481, 256, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_200 :
    pcp020_evBoxOk 4
      ⟨4481, 4545, 256, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_201 :
    pcp020_evBoxOk 4
      ⟨4545, 4673, 256, 16, 4, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_202 :
    pcp020_evBoxOk 4
      ⟨4673, 4801, 256, 15, 4, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_203 :
    pcp020_evBoxOk 4
      ⟨4801, 4929, 256, 15, 3, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_204 :
    pcp020_evBoxOk 4
      ⟨4929, 5057, 256, 15, 3, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_205 :
    pcp020_evBoxOk 4
      ⟨5057, 5185, 256, 15, 3, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_206 :
    pcp020_evBoxOk 4
      ⟨5185, 5313, 256, 14, 3, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_207 :
    pcp020_evBoxOk 4
      ⟨5313, 5441, 256, 14, 3, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_208 :
    pcp020_evBoxOk 4
      ⟨5441, 5569, 256, 14, 3, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_209 :
    pcp020_evBoxOk 4
      ⟨5569, 5697, 256, 14, 3, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_210 :
    pcp020_evBoxOk 4
      ⟨5697, 5825, 256, 13, 3, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_211 :
    pcp020_evBoxOk 4
      ⟨5825, 5953, 256, 13, 3, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_212 :
    pcp020_evBoxOk 4
      ⟨5953, 6081, 256, 13, 3, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_213 :
    pcp020_evBoxOk 4
      ⟨6081, 6209, 256, 13, 3, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_214 :
    pcp020_evBoxOk 4
      ⟨6209, 6337, 256, 12, 3, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_215 :
    pcp020_evBoxOk 4
      ⟨6337, 6465, 256, 12, 3, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_216 :
    pcp020_evBoxOk 4
      ⟨6465, 6593, 256, 12, 3, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_217 :
    pcp020_evBoxOk 4
      ⟨6593, 6721, 256, 12, 3, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_218 :
    pcp020_evBoxOk 4
      ⟨6721, 6849, 256, 11, 3, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_219 :
    pcp020_evBoxOk 4
      ⟨6849, 7105, 256, 11, 4, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_220 :
    pcp020_evBoxOk 4
      ⟨7105, 7361, 256, 11, 3, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_221 :
    pcp020_evBoxOk 4
      ⟨7361, 7617, 256, 10, 3, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_222 :
    pcp020_evBoxOk 4
      ⟨7617, 7873, 256, 10, 3, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_223 :
    pcp020_evBoxOk 4
      ⟨7873, 8129, 256, 9, 3, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_224 :
    pcp020_evBoxOk 4
      ⟨8129, 8385, 256, 9, 3, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_225 :
    pcp020_evBoxOk 4
      ⟨8385, 8641, 256, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_226 :
    pcp020_evBoxOk 4
      ⟨8641, 8897, 256, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_227 :
    pcp020_evBoxOk 4
      ⟨8897, 9153, 256, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_228 :
    pcp020_evBoxOk 4
      ⟨9153, 9409, 256, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_229 :
    pcp020_evBoxOk 4
      ⟨9409, 9665, 256, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_230 :
    pcp020_evBoxOk 4
      ⟨9665, 9921, 256, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_231 :
    pcp020_evBoxOk 4
      ⟨9921, 10177, 256, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_232 :
    pcp020_evBoxOk 4
      ⟨10177, 10433, 256, 5, 2, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_233 :
    pcp020_evBoxOk 4
      ⟨10433, 10689, 256, 4, 2, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_234 :
    pcp020_evBoxOk 4
      ⟨10689, 10945, 256, 4, 2, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_235 :
    pcp020_evBoxOk 4
      ⟨10945, 11201, 256, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_236 :
    pcp020_evBoxOk 4
      ⟨11201, 11457, 256, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_237 :
    pcp020_evBoxOk 4
      ⟨11457, 11713, 256, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_238 :
    pcp020_evBoxOk 4
      ⟨11713, 12225, 256, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev4_s2_239 :
    pcp020_evBoxOk 4
      ⟨12225, 12288, 256, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp020_ev4_s2_boxes_c0 : List EvenFastBox :=
  [⟨3609, 3610, 512, 25, 8, 2⟩, ⟨1805, 1806, 256, 25, 8, 2⟩, ⟨1806, 1807, 256, 25, 8, 2⟩,
   ⟨1807, 1808, 256, 25, 7, 2⟩, ⟨1808, 1809, 256, 25, 7, 2⟩, ⟨1809, 1811, 256, 21, 9, 2⟩,
   ⟨1811, 1813, 256, 21, 7, 2⟩, ⟨1813, 1815, 256, 21, 7, 2⟩, ⟨1815, 1817, 256, 21, 7, 2⟩,
   ⟨1817, 1819, 256, 21, 7, 2⟩, ⟨1819, 1821, 256, 21, 7, 2⟩, ⟨1821, 1823, 256, 21, 7, 2⟩,
   ⟨1823, 1825, 256, 21, 8, 1⟩, ⟨1825, 1827, 256, 21, 7, 1⟩, ⟨1827, 1829, 256, 21, 7, 1⟩,
   ⟨1829, 1831, 256, 21, 7, 1⟩, ⟨1831, 1833, 256, 21, 7, 1⟩, ⟨1833, 1837, 256, 21, 7, 2⟩,
   ⟨1837, 1841, 256, 21, 7, 2⟩, ⟨1841, 1845, 256, 21, 7, 2⟩, ⟨1845, 1849, 256, 21, 7, 2⟩,
   ⟨1849, 1853, 256, 21, 8, 1⟩, ⟨1853, 1857, 256, 21, 7, 1⟩, ⟨1857, 1861, 256, 21, 7, 1⟩,
   ⟨1861, 1865, 256, 21, 6, 1⟩, ⟨1865, 1869, 256, 21, 6, 1⟩, ⟨1869, 1873, 256, 21, 6, 1⟩,
   ⟨1873, 1877, 256, 21, 6, 1⟩, ⟨1877, 1881, 256, 21, 6, 1⟩, ⟨1881, 1885, 256, 21, 6, 1⟩,
   ⟨1885, 1889, 256, 21, 6, 1⟩, ⟨1889, 1893, 256, 21, 6, 1⟩, ⟨1893, 1897, 256, 21, 6, 1⟩,
   ⟨1897, 1901, 256, 21, 6, 1⟩, ⟨1901, 1905, 256, 21, 6, 1⟩, ⟨1905, 1909, 256, 21, 6, 1⟩,
   ⟨1909, 1913, 256, 21, 6, 1⟩, ⟨1913, 1917, 256, 21, 6, 1⟩, ⟨1917, 1921, 256, 21, 6, 1⟩,
   ⟨1921, 1929, 256, 21, 7, 2⟩, ⟨1929, 1937, 256, 21, 6, 2⟩, ⟨1937, 1945, 256, 21, 7, 1⟩,
   ⟨1945, 1953, 256, 21, 6, 1⟩, ⟨1953, 1961, 256, 21, 6, 1⟩, ⟨1961, 1969, 256, 21, 6, 1⟩,
   ⟨1969, 1977, 256, 21, 6, 1⟩, ⟨1977, 1985, 256, 21, 6, 1⟩, ⟨1985, 1993, 256, 21, 6, 1⟩,
   ⟨1993, 2001, 256, 21, 6, 1⟩, ⟨2001, 2009, 256, 21, 6, 1⟩, ⟨2009, 2017, 256, 21, 6, 1⟩,
   ⟨2017, 2025, 256, 21, 6, 1⟩, ⟨2025, 2033, 256, 21, 5, 1⟩, ⟨2033, 2041, 256, 21, 5, 1⟩,
   ⟨2041, 2049, 256, 21, 5, 1⟩, ⟨2049, 2057, 256, 20, 5, 1⟩, ⟨2057, 2065, 256, 20, 5, 1⟩,
   ⟨2065, 2073, 256, 20, 5, 1⟩, ⟨2073, 2081, 256, 20, 5, 1⟩, ⟨2081, 2089, 256, 20, 5, 1⟩]
def pcp020_ev4_s2_boxes_c1 : List EvenFastBox :=
  [⟨2089, 2097, 256, 20, 5, 1⟩, ⟨2097, 2105, 256, 20, 5, 1⟩, ⟨2105, 2113, 256, 20, 5, 1⟩,
   ⟨2113, 2121, 256, 20, 5, 1⟩, ⟨2121, 2129, 256, 20, 5, 1⟩, ⟨2129, 2137, 256, 20, 5, 1⟩,
   ⟨2137, 2145, 256, 20, 5, 1⟩, ⟨2145, 2153, 256, 20, 5, 1⟩, ⟨2153, 2161, 256, 20, 5, 1⟩,
   ⟨2161, 2169, 256, 20, 5, 1⟩, ⟨2169, 2177, 256, 20, 5, 1⟩, ⟨2177, 2185, 256, 20, 5, 1⟩,
   ⟨2185, 2193, 256, 20, 5, 1⟩, ⟨2193, 2201, 256, 20, 5, 1⟩, ⟨2201, 2209, 256, 20, 5, 1⟩,
   ⟨2209, 2217, 256, 20, 5, 1⟩, ⟨2217, 2225, 256, 20, 5, 1⟩, ⟨2225, 2233, 256, 20, 5, 1⟩,
   ⟨2233, 2241, 256, 20, 5, 1⟩, ⟨2241, 2249, 256, 20, 5, 1⟩, ⟨2249, 2257, 256, 20, 5, 1⟩,
   ⟨2257, 2265, 256, 20, 5, 1⟩, ⟨2265, 2273, 256, 20, 5, 1⟩, ⟨2273, 2281, 256, 20, 5, 1⟩,
   ⟨2281, 2289, 256, 20, 5, 1⟩, ⟨2289, 2297, 256, 20, 5, 1⟩, ⟨2297, 2305, 256, 20, 5, 1⟩,
   ⟨2305, 2313, 256, 20, 5, 1⟩, ⟨2313, 2321, 256, 20, 5, 1⟩, ⟨2321, 2329, 256, 20, 5, 1⟩,
   ⟨2329, 2337, 256, 20, 6, 1⟩, ⟨2337, 2345, 256, 20, 6, 1⟩, ⟨2345, 2353, 256, 20, 6, 1⟩,
   ⟨2353, 2361, 256, 20, 6, 1⟩, ⟨2361, 2369, 256, 20, 6, 1⟩, ⟨2369, 2377, 256, 20, 6, 1⟩,
   ⟨2377, 2385, 256, 20, 6, 1⟩, ⟨2385, 2393, 256, 20, 6, 1⟩, ⟨2393, 2401, 256, 20, 7, 1⟩,
   ⟨2401, 2409, 256, 20, 6, 2⟩, ⟨2409, 2417, 256, 20, 7, 2⟩, ⟨2417, 2421, 256, 20, 6, 1⟩,
   ⟨2421, 2425, 256, 20, 6, 1⟩, ⟨2425, 2429, 256, 20, 6, 1⟩, ⟨2429, 2433, 256, 20, 6, 1⟩,
   ⟨2433, 2437, 256, 20, 6, 1⟩, ⟨2437, 2441, 256, 20, 6, 1⟩, ⟨2441, 2445, 256, 20, 6, 1⟩,
   ⟨2445, 2449, 256, 20, 6, 1⟩, ⟨2449, 2453, 256, 20, 6, 1⟩, ⟨2453, 2457, 256, 20, 6, 1⟩,
   ⟨2457, 2461, 256, 20, 6, 1⟩, ⟨2461, 2465, 256, 20, 6, 1⟩, ⟨2465, 2469, 256, 20, 6, 1⟩,
   ⟨2469, 2473, 256, 20, 6, 1⟩, ⟨2473, 2477, 256, 20, 6, 1⟩, ⟨2477, 2481, 256, 20, 6, 1⟩,
   ⟨2481, 2485, 256, 20, 6, 1⟩, ⟨2485, 2489, 256, 20, 6, 1⟩, ⟨2489, 2493, 256, 20, 6, 1⟩]
def pcp020_ev4_s2_boxes_c2 : List EvenFastBox :=
  [⟨2493, 2497, 256, 20, 6, 1⟩, ⟨2497, 2501, 256, 20, 6, 1⟩, ⟨2501, 2505, 256, 20, 6, 1⟩,
   ⟨2505, 2509, 256, 20, 6, 1⟩, ⟨2509, 2513, 256, 20, 6, 1⟩, ⟨2513, 2517, 256, 20, 6, 1⟩,
   ⟨2517, 2521, 256, 20, 6, 1⟩, ⟨2521, 2525, 256, 20, 6, 1⟩, ⟨2525, 2529, 256, 20, 6, 1⟩,
   ⟨2529, 2533, 256, 20, 6, 1⟩, ⟨2533, 2537, 256, 20, 6, 1⟩, ⟨2537, 2541, 256, 20, 6, 1⟩,
   ⟨2541, 2545, 256, 20, 6, 1⟩, ⟨2545, 2549, 256, 20, 6, 1⟩, ⟨2549, 2553, 256, 20, 5, 1⟩,
   ⟨2553, 2561, 256, 20, 7, 2⟩, ⟨2561, 2569, 256, 19, 6, 2⟩, ⟨2569, 2577, 256, 19, 6, 1⟩,
   ⟨2577, 2585, 256, 19, 6, 1⟩, ⟨2585, 2593, 256, 19, 6, 1⟩, ⟨2593, 2601, 256, 19, 5, 1⟩,
   ⟨2601, 2609, 256, 19, 5, 1⟩, ⟨2609, 2617, 256, 19, 5, 1⟩, ⟨2617, 2625, 256, 19, 5, 1⟩,
   ⟨2625, 2633, 256, 19, 5, 1⟩, ⟨2633, 2641, 256, 19, 5, 1⟩, ⟨2641, 2649, 256, 19, 5, 1⟩,
   ⟨2649, 2657, 256, 19, 5, 1⟩, ⟨2657, 2665, 256, 19, 5, 1⟩, ⟨2665, 2673, 256, 19, 5, 1⟩,
   ⟨2673, 2681, 256, 19, 5, 1⟩, ⟨2681, 2689, 256, 19, 5, 1⟩, ⟨2689, 2705, 256, 19, 6, 1⟩,
   ⟨2705, 2721, 256, 19, 5, 1⟩, ⟨2721, 2737, 256, 19, 5, 1⟩, ⟨2737, 2753, 256, 19, 5, 1⟩,
   ⟨2753, 2769, 256, 19, 5, 1⟩, ⟨2769, 2785, 256, 19, 5, 1⟩, ⟨2785, 2801, 256, 19, 5, 1⟩,
   ⟨2801, 2817, 256, 19, 4, 1⟩, ⟨2817, 2833, 256, 19, 4, 1⟩, ⟨2833, 2849, 256, 19, 4, 1⟩,
   ⟨2849, 2865, 256, 19, 4, 1⟩, ⟨2865, 2881, 256, 19, 4, 1⟩, ⟨2881, 2897, 256, 19, 4, 1⟩,
   ⟨2897, 2913, 256, 19, 4, 1⟩, ⟨2913, 2929, 256, 19, 4, 1⟩, ⟨2929, 2945, 256, 19, 4, 1⟩,
   ⟨2945, 2977, 256, 19, 5, 1⟩, ⟨2977, 3009, 256, 19, 5, 1⟩, ⟨3009, 3041, 256, 19, 4, 1⟩,
   ⟨3041, 3073, 256, 19, 4, 1⟩, ⟨3073, 3105, 256, 18, 4, 1⟩, ⟨3105, 3137, 256, 18, 4, 1⟩,
   ⟨3137, 3169, 256, 18, 4, 1⟩, ⟨3169, 3201, 256, 18, 4, 1⟩, ⟨3201, 3233, 256, 18, 4, 1⟩,
   ⟨3233, 3265, 256, 18, 4, 1⟩, ⟨3265, 3297, 256, 18, 4, 1⟩, ⟨3297, 3329, 256, 18, 4, 1⟩]
def pcp020_ev4_s2_boxes_c3 : List EvenFastBox :=
  [⟨3329, 3361, 256, 18, 4, 1⟩, ⟨3361, 3393, 256, 18, 3, 1⟩, ⟨3393, 3425, 256, 18, 3, 1⟩,
   ⟨3425, 3457, 256, 18, 3, 1⟩, ⟨3457, 3521, 256, 18, 6, 1⟩, ⟨3521, 3585, 256, 18, 4, 1⟩,
   ⟨3585, 3649, 256, 17, 4, 1⟩, ⟨3649, 3713, 256, 17, 4, 1⟩, ⟨3713, 3777, 256, 17, 4, 1⟩,
   ⟨3777, 3841, 256, 17, 3, 1⟩, ⟨3841, 3905, 256, 17, 3, 1⟩, ⟨3905, 3969, 256, 17, 3, 1⟩,
   ⟨3969, 4033, 256, 17, 3, 1⟩, ⟨4033, 4097, 256, 17, 3, 1⟩, ⟨4097, 4161, 256, 16, 3, 1⟩,
   ⟨4161, 4225, 256, 16, 3, 1⟩, ⟨4225, 4289, 256, 16, 3, 1⟩, ⟨4289, 4353, 256, 16, 3, 1⟩,
   ⟨4353, 4417, 256, 16, 3, 1⟩, ⟨4417, 4481, 256, 16, 3, 1⟩, ⟨4481, 4545, 256, 16, 3, 1⟩,
   ⟨4545, 4673, 256, 16, 4, 1⟩, ⟨4673, 4801, 256, 15, 4, 1⟩, ⟨4801, 4929, 256, 15, 3, 1⟩,
   ⟨4929, 5057, 256, 15, 3, 1⟩, ⟨5057, 5185, 256, 15, 3, 1⟩, ⟨5185, 5313, 256, 14, 3, 1⟩,
   ⟨5313, 5441, 256, 14, 3, 1⟩, ⟨5441, 5569, 256, 14, 3, 1⟩, ⟨5569, 5697, 256, 14, 3, 1⟩,
   ⟨5697, 5825, 256, 13, 3, 1⟩, ⟨5825, 5953, 256, 13, 3, 1⟩, ⟨5953, 6081, 256, 13, 3, 1⟩,
   ⟨6081, 6209, 256, 13, 3, 1⟩, ⟨6209, 6337, 256, 12, 3, 1⟩, ⟨6337, 6465, 256, 12, 3, 1⟩,
   ⟨6465, 6593, 256, 12, 3, 1⟩, ⟨6593, 6721, 256, 12, 3, 1⟩, ⟨6721, 6849, 256, 11, 3, 1⟩,
   ⟨6849, 7105, 256, 11, 4, 1⟩, ⟨7105, 7361, 256, 11, 3, 1⟩, ⟨7361, 7617, 256, 10, 3, 1⟩,
   ⟨7617, 7873, 256, 10, 3, 1⟩, ⟨7873, 8129, 256, 9, 3, 1⟩, ⟨8129, 8385, 256, 9, 3, 1⟩,
   ⟨8385, 8641, 256, 8, 3, 1⟩, ⟨8641, 8897, 256, 8, 3, 1⟩, ⟨8897, 9153, 256, 7, 3, 1⟩,
   ⟨9153, 9409, 256, 7, 3, 1⟩, ⟨9409, 9665, 256, 6, 3, 1⟩, ⟨9665, 9921, 256, 6, 3, 1⟩,
   ⟨9921, 10177, 256, 5, 3, 1⟩, ⟨10177, 10433, 256, 5, 2, 1⟩, ⟨10433, 10689, 256, 4, 2, 1⟩,
   ⟨10689, 10945, 256, 4, 2, 1⟩, ⟨10945, 11201, 256, 3, 3, 0⟩, ⟨11201, 11457, 256, 3, 3, 0⟩,
   ⟨11457, 11713, 256, 2, 2, 0⟩, ⟨11713, 12225, 256, 2, 2, 1⟩, ⟨12225, 12288, 256, 1, 1, 0⟩]
def pcp020_ev4_s2_boxes : List EvenFastBox :=
  pcp020_ev4_s2_boxes_c0 ++ pcp020_ev4_s2_boxes_c1 ++ pcp020_ev4_s2_boxes_c2 ++
  pcp020_ev4_s2_boxes_c3
private theorem pcp020_ev4_s2_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp020_m11 pcp020_m12 pcp020_m22
      pcp020_m11Col pcp020_m12Col pcp020_m22Col
      pcp020_hsI pcp020_hσI pcp020_heI
      4 48 1 12288 256
      2089 256 rest = true) :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp020_m11 pcp020_m12 pcp020_m22
      pcp020_m11Col pcp020_m12Col pcp020_m22Col
      pcp020_hsI pcp020_hσI pcp020_heI
      4 48 1 12288 256
      3609 512 (pcp020_ev4_s2_boxes_c0 ++ rest) = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_15 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_16 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_17 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_18 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_19 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_20 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_21 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_22 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_23 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_24 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_25 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_26 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_27 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_28 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_29 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_30 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_31 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_32 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_33 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_34 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_35 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_36 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_37 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_38 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_39 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_40 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_41 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_42 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_43 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_44 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_45 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_46 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_47 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_48 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_49 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_50 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_51 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_52 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_53 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_54 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_55 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_56 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_57 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_58 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_59 <|
  hr
private theorem pcp020_ev4_s2_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp020_m11 pcp020_m12 pcp020_m22
      pcp020_m11Col pcp020_m12Col pcp020_m22Col
      pcp020_hsI pcp020_hσI pcp020_heI
      4 48 1 12288 256
      2493 256 rest = true) :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp020_m11 pcp020_m12 pcp020_m22
      pcp020_m11Col pcp020_m12Col pcp020_m22Col
      pcp020_hsI pcp020_hσI pcp020_heI
      4 48 1 12288 256
      2089 256 (pcp020_ev4_s2_boxes_c1 ++ rest) = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_60 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_61 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_62 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_63 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_64 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_65 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_66 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_67 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_68 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_69 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_70 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_71 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_72 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_73 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_74 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_75 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_76 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_77 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_78 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_79 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_80 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_81 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_82 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_83 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_84 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_85 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_86 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_87 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_88 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_89 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_90 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_91 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_92 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_93 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_94 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_95 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_96 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_97 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_98 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_99 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_100 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_101 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_102 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_103 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_104 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_105 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_106 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_107 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_108 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_109 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_110 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_111 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_112 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_113 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_114 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_115 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_116 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_117 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_118 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_119 <|
  hr
private theorem pcp020_ev4_s2_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp020_m11 pcp020_m12 pcp020_m22
      pcp020_m11Col pcp020_m12Col pcp020_m22Col
      pcp020_hsI pcp020_hσI pcp020_heI
      4 48 1 12288 256
      3329 256 rest = true) :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp020_m11 pcp020_m12 pcp020_m22
      pcp020_m11Col pcp020_m12Col pcp020_m22Col
      pcp020_hsI pcp020_hσI pcp020_heI
      4 48 1 12288 256
      2493 256 (pcp020_ev4_s2_boxes_c2 ++ rest) = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_120 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_121 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_122 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_123 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_124 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_125 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_126 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_127 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_128 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_129 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_130 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_131 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_132 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_133 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_134 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_135 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_136 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_137 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_138 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_139 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_140 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_141 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_142 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_143 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_144 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_145 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_146 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_147 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_148 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_149 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_150 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_151 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_152 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_153 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_154 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_155 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_156 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_157 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_158 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_159 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_160 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_161 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_162 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_163 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_164 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_165 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_166 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_167 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_168 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_169 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_170 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_171 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_172 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_173 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_174 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_175 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_176 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_177 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_178 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_179 <|
  hr
private theorem pcp020_ev4_s2_ok_last :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp020_m11 pcp020_m12 pcp020_m22
      pcp020_m11Col pcp020_m12Col pcp020_m22Col
      pcp020_hsI pcp020_hσI pcp020_heI
      4 48 1 12288 256
      3329 256 pcp020_ev4_s2_boxes_c3 = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_180 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_181 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_182 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_183 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_184 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_185 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_186 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_187 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_188 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_189 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_190 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_191 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_192 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_193 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_194 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_195 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_196 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_197 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_198 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_199 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_200 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_201 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_202 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_203 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_204 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_205 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_206 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_207 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_208 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_209 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_210 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_211 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_212 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_213 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_214 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_215 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_216 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_217 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_218 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_219 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_220 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_221 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_222 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_223 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_224 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_225 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_226 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_227 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_228 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_229 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_230 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_231 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_232 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_233 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_234 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_235 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_236 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_237 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_238 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev4_s2_239 <|
  checkEvenSegFast_nil (by decide)
theorem pcp020_ev4_s2_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp020_m11 pcp020_m12 pcp020_m22
      pcp020_m11Col pcp020_m12Col pcp020_m22Col
      pcp020_hsI pcp020_hσI pcp020_heI
      4 48 1 12288 256
      3609 512 pcp020_ev4_s2_boxes = true :=
  pcp020_ev4_s2_ok_s0 <|
  pcp020_ev4_s2_ok_s1 <|
  pcp020_ev4_s2_ok_s2 <|
  pcp020_ev4_s2_ok_last

theorem pcp020_ev4_s2 :
    OnRect 515 517 1270 1280 1000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp020_alpha 48 1 4
        3609 512 12288 256) :=
  pcp020_evenSeg 4 3609 512 (by decide) 12288 256 (by decide)
    pcp020_ev4_s2_boxes rfl pcp020_ev4_s2_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
