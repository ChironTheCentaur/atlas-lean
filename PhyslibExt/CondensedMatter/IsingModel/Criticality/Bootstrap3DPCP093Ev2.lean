/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP093Core

/-!
# Parent Even Continuum Chunk 2 for `[509/1000,1021/2000]x[31/25,5/4]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp093_ev4_s0_0 :
    pcp093_evBoxOk 4
      ⟨320, 321, 64, 22, 6, 2⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s0_1 :
    pcp093_evBoxOk 4
      ⟨321, 323, 64, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s0_2 :
    pcp093_evBoxOk 4
      ⟨323, 325, 64, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s0_3 :
    pcp093_evBoxOk 4
      ⟨325, 326, 64, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s0_4 :
    pcp093_evBoxOk 4
      ⟨326, 327, 64, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s0_5 :
    pcp093_evBoxOk 4
      ⟨327, 328, 64, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s0_6 :
    pcp093_evBoxOk 4
      ⟨328, 329, 64, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s0_7 :
    pcp093_evBoxOk 4
      ⟨329, 330, 64, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s0_8 :
    pcp093_evBoxOk 4
      ⟨330, 331, 64, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s0_9 :
    pcp093_evBoxOk 4
      ⟨662, 663, 128, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s0_10 :
    pcp093_evBoxOk 4
      ⟨663, 664, 128, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s0_11 :
    pcp093_evBoxOk 4
      ⟨664, 665, 128, 22, 8, 2⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s0_12 :
    pcp093_evBoxOk 4
      ⟨1330, 1331, 256, 26, 8, 2⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s0_13 :
    pcp093_evBoxOk 4
      ⟨2662, 2663, 512, 26, 8, 2⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s0_14 :
    pcp093_evBoxOk 4
      ⟨5326, 5327, 1024, 26, 9, 2⟩ = true := by
  decide +kernel
def pcp093_ev4_s0_boxes : List EvenFastBox :=
  [⟨320, 321, 64, 22, 6, 2⟩, ⟨321, 323, 64, 22, 7, 2⟩, ⟨323, 325, 64, 22, 7, 2⟩,
   ⟨325, 326, 64, 22, 6, 1⟩, ⟨326, 327, 64, 22, 6, 1⟩, ⟨327, 328, 64, 22, 6, 1⟩,
   ⟨328, 329, 64, 22, 7, 1⟩, ⟨329, 330, 64, 22, 7, 1⟩, ⟨330, 331, 64, 22, 7, 2⟩,
   ⟨662, 663, 128, 22, 7, 1⟩, ⟨663, 664, 128, 22, 7, 2⟩, ⟨664, 665, 128, 22, 8, 2⟩,
   ⟨1330, 1331, 256, 26, 8, 2⟩, ⟨2662, 2663, 512, 26, 8, 2⟩, ⟨5326, 5327, 1024, 26, 9, 2⟩]
theorem pcp093_ev4_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp093_m11 pcp093_m12 pcp093_m22
      pcp093_m11Col pcp093_m12Col pcp093_m22Col
      pcp093_hsI pcp093_hσI pcp093_heI
      4 48 1 5327 1024 320 64 pcp093_ev4_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s0_14 <|
  checkEvenSegFast_nil (by decide)

theorem pcp093_ev4_s0 :
    OnRect 1018 1021 2480 2500 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp093_alpha 48 1 4
        320 64 5327 1024) :=
  pcp093_evenSeg 4 320 64 (by decide) 5327 1024 (by decide)
    pcp093_ev4_s0_boxes rfl pcp093_ev4_s0_ok

theorem pcp093_ev4_s1_0 :
    pcp093_evBoxOk 4
      ⟨5407, 5409, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_1 :
    pcp093_evBoxOk 4
      ⟨5409, 5413, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_2 :
    pcp093_evBoxOk 4
      ⟨5413, 5421, 1024, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_3 :
    pcp093_evBoxOk 4
      ⟨5421, 5429, 1024, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_4 :
    pcp093_evBoxOk 4
      ⟨5429, 5437, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_5 :
    pcp093_evBoxOk 4
      ⟨5437, 5453, 1024, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_6 :
    pcp093_evBoxOk 4
      ⟨5453, 5469, 1024, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_7 :
    pcp093_evBoxOk 4
      ⟨5469, 5485, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_8 :
    pcp093_evBoxOk 4
      ⟨5485, 5501, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_9 :
    pcp093_evBoxOk 4
      ⟨5501, 5517, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_10 :
    pcp093_evBoxOk 4
      ⟨5517, 5533, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_11 :
    pcp093_evBoxOk 4
      ⟨5533, 5549, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_12 :
    pcp093_evBoxOk 4
      ⟨5549, 5565, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_13 :
    pcp093_evBoxOk 4
      ⟨5565, 5597, 1024, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_14 :
    pcp093_evBoxOk 4
      ⟨5597, 5629, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_15 :
    pcp093_evBoxOk 4
      ⟨5629, 5661, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_16 :
    pcp093_evBoxOk 4
      ⟨5661, 5693, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_17 :
    pcp093_evBoxOk 4
      ⟨5693, 5725, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_18 :
    pcp093_evBoxOk 4
      ⟨5725, 5757, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_19 :
    pcp093_evBoxOk 4
      ⟨5757, 5789, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_20 :
    pcp093_evBoxOk 4
      ⟨5789, 5821, 1024, 22, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_21 :
    pcp093_evBoxOk 4
      ⟨5821, 5853, 1024, 22, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_22 :
    pcp093_evBoxOk 4
      ⟨5853, 5885, 1024, 22, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_23 :
    pcp093_evBoxOk 4
      ⟨5885, 5917, 1024, 22, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_24 :
    pcp093_evBoxOk 4
      ⟨5917, 5949, 1024, 22, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_25 :
    pcp093_evBoxOk 4
      ⟨5949, 5981, 1024, 22, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_26 :
    pcp093_evBoxOk 4
      ⟨5981, 6013, 1024, 22, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_27 :
    pcp093_evBoxOk 4
      ⟨6013, 6045, 1024, 22, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_28 :
    pcp093_evBoxOk 4
      ⟨6045, 6077, 1024, 22, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_29 :
    pcp093_evBoxOk 4
      ⟨6077, 6109, 1024, 22, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_30 :
    pcp093_evBoxOk 4
      ⟨6109, 6141, 1024, 22, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_31 :
    pcp093_evBoxOk 4
      ⟨6141, 6173, 1024, 22, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_32 :
    pcp093_evBoxOk 4
      ⟨6173, 6205, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_33 :
    pcp093_evBoxOk 4
      ⟨6205, 6237, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_34 :
    pcp093_evBoxOk 4
      ⟨6237, 6269, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_35 :
    pcp093_evBoxOk 4
      ⟨6269, 6301, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_36 :
    pcp093_evBoxOk 4
      ⟨6301, 6333, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_37 :
    pcp093_evBoxOk 4
      ⟨6333, 6365, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_38 :
    pcp093_evBoxOk 4
      ⟨6365, 6397, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_39 :
    pcp093_evBoxOk 4
      ⟨6397, 6429, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_40 :
    pcp093_evBoxOk 4
      ⟨6429, 6461, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_41 :
    pcp093_evBoxOk 4
      ⟨6461, 6493, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_42 :
    pcp093_evBoxOk 4
      ⟨6493, 6525, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_43 :
    pcp093_evBoxOk 4
      ⟨6525, 6557, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_44 :
    pcp093_evBoxOk 4
      ⟨6557, 6589, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_45 :
    pcp093_evBoxOk 4
      ⟨6589, 6621, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_46 :
    pcp093_evBoxOk 4
      ⟨6621, 6653, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_47 :
    pcp093_evBoxOk 4
      ⟨6653, 6685, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_48 :
    pcp093_evBoxOk 4
      ⟨6685, 6717, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_49 :
    pcp093_evBoxOk 4
      ⟨6717, 6749, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_50 :
    pcp093_evBoxOk 4
      ⟨6749, 6781, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_51 :
    pcp093_evBoxOk 4
      ⟨6781, 6813, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_52 :
    pcp093_evBoxOk 4
      ⟨6813, 6845, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_53 :
    pcp093_evBoxOk 4
      ⟨6845, 6877, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_54 :
    pcp093_evBoxOk 4
      ⟨6877, 6909, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_55 :
    pcp093_evBoxOk 4
      ⟨6909, 6941, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_56 :
    pcp093_evBoxOk 4
      ⟨6941, 6973, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_57 :
    pcp093_evBoxOk 4
      ⟨6973, 7005, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_58 :
    pcp093_evBoxOk 4
      ⟨7005, 7037, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_59 :
    pcp093_evBoxOk 4
      ⟨7037, 7069, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_60 :
    pcp093_evBoxOk 4
      ⟨7069, 7101, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_61 :
    pcp093_evBoxOk 4
      ⟨7101, 7133, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_62 :
    pcp093_evBoxOk 4
      ⟨7133, 7165, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_63 :
    pcp093_evBoxOk 4
      ⟨7165, 7197, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_64 :
    pcp093_evBoxOk 4
      ⟨7197, 7229, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_65 :
    pcp093_evBoxOk 4
      ⟨7229, 7261, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_66 :
    pcp093_evBoxOk 4
      ⟨7261, 7293, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_67 :
    pcp093_evBoxOk 4
      ⟨7293, 7325, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_68 :
    pcp093_evBoxOk 4
      ⟨7325, 7357, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_69 :
    pcp093_evBoxOk 4
      ⟨7357, 7389, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_70 :
    pcp093_evBoxOk 4
      ⟨7389, 7421, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_71 :
    pcp093_evBoxOk 4
      ⟨7421, 7453, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_72 :
    pcp093_evBoxOk 4
      ⟨7453, 7485, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_73 :
    pcp093_evBoxOk 4
      ⟨7485, 7517, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_74 :
    pcp093_evBoxOk 4
      ⟨7517, 7549, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_75 :
    pcp093_evBoxOk 4
      ⟨7549, 7581, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_76 :
    pcp093_evBoxOk 4
      ⟨7581, 7613, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_77 :
    pcp093_evBoxOk 4
      ⟨7613, 7645, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_78 :
    pcp093_evBoxOk 4
      ⟨7645, 7677, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_79 :
    pcp093_evBoxOk 4
      ⟨7677, 7709, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_80 :
    pcp093_evBoxOk 4
      ⟨7709, 7741, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_81 :
    pcp093_evBoxOk 4
      ⟨7741, 7773, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_82 :
    pcp093_evBoxOk 4
      ⟨7773, 7805, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_83 :
    pcp093_evBoxOk 4
      ⟨7805, 7837, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_84 :
    pcp093_evBoxOk 4
      ⟨7837, 7869, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_85 :
    pcp093_evBoxOk 4
      ⟨7869, 7901, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_86 :
    pcp093_evBoxOk 4
      ⟨7901, 7933, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_87 :
    pcp093_evBoxOk 4
      ⟨7933, 7965, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_88 :
    pcp093_evBoxOk 4
      ⟨7965, 7997, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_89 :
    pcp093_evBoxOk 4
      ⟨7997, 8029, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_90 :
    pcp093_evBoxOk 4
      ⟨8029, 8061, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_91 :
    pcp093_evBoxOk 4
      ⟨8061, 8093, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_92 :
    pcp093_evBoxOk 4
      ⟨8093, 8125, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_93 :
    pcp093_evBoxOk 4
      ⟨8125, 8157, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_94 :
    pcp093_evBoxOk 4
      ⟨8157, 8189, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_95 :
    pcp093_evBoxOk 4
      ⟨8189, 8221, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_96 :
    pcp093_evBoxOk 4
      ⟨8221, 8253, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_97 :
    pcp093_evBoxOk 4
      ⟨8253, 8285, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_98 :
    pcp093_evBoxOk 4
      ⟨8285, 8317, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_99 :
    pcp093_evBoxOk 4
      ⟨8317, 8349, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_100 :
    pcp093_evBoxOk 4
      ⟨8349, 8381, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_101 :
    pcp093_evBoxOk 4
      ⟨8381, 8413, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_102 :
    pcp093_evBoxOk 4
      ⟨8413, 8445, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_103 :
    pcp093_evBoxOk 4
      ⟨8445, 8477, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_104 :
    pcp093_evBoxOk 4
      ⟨8477, 8509, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_105 :
    pcp093_evBoxOk 4
      ⟨8509, 8541, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_106 :
    pcp093_evBoxOk 4
      ⟨8541, 8573, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_107 :
    pcp093_evBoxOk 4
      ⟨8573, 8605, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_108 :
    pcp093_evBoxOk 4
      ⟨8605, 8637, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_109 :
    pcp093_evBoxOk 4
      ⟨8637, 8669, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_110 :
    pcp093_evBoxOk 4
      ⟨8669, 8701, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_111 :
    pcp093_evBoxOk 4
      ⟨8701, 8733, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_112 :
    pcp093_evBoxOk 4
      ⟨8733, 8765, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_113 :
    pcp093_evBoxOk 4
      ⟨8765, 8797, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_114 :
    pcp093_evBoxOk 4
      ⟨8797, 8829, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_115 :
    pcp093_evBoxOk 4
      ⟨8829, 8861, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_116 :
    pcp093_evBoxOk 4
      ⟨8861, 8893, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_117 :
    pcp093_evBoxOk 4
      ⟨8893, 8925, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_118 :
    pcp093_evBoxOk 4
      ⟨8925, 8957, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_119 :
    pcp093_evBoxOk 4
      ⟨8957, 8989, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_120 :
    pcp093_evBoxOk 4
      ⟨8989, 9021, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_121 :
    pcp093_evBoxOk 4
      ⟨9021, 9053, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_122 :
    pcp093_evBoxOk 4
      ⟨9053, 9085, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_123 :
    pcp093_evBoxOk 4
      ⟨9085, 9117, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_124 :
    pcp093_evBoxOk 4
      ⟨9117, 9149, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_125 :
    pcp093_evBoxOk 4
      ⟨9149, 9181, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_126 :
    pcp093_evBoxOk 4
      ⟨9181, 9213, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_127 :
    pcp093_evBoxOk 4
      ⟨9213, 9245, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_128 :
    pcp093_evBoxOk 4
      ⟨9245, 9277, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_129 :
    pcp093_evBoxOk 4
      ⟨9277, 9309, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_130 :
    pcp093_evBoxOk 4
      ⟨9309, 9341, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_131 :
    pcp093_evBoxOk 4
      ⟨9341, 9373, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_132 :
    pcp093_evBoxOk 4
      ⟨9373, 9405, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_133 :
    pcp093_evBoxOk 4
      ⟨9405, 9437, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_134 :
    pcp093_evBoxOk 4
      ⟨9437, 9469, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_135 :
    pcp093_evBoxOk 4
      ⟨9469, 9501, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_136 :
    pcp093_evBoxOk 4
      ⟨9501, 9533, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_137 :
    pcp093_evBoxOk 4
      ⟨9533, 9565, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_138 :
    pcp093_evBoxOk 4
      ⟨9565, 9597, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_139 :
    pcp093_evBoxOk 4
      ⟨9597, 9629, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_140 :
    pcp093_evBoxOk 4
      ⟨9629, 9661, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_141 :
    pcp093_evBoxOk 4
      ⟨9661, 9693, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_142 :
    pcp093_evBoxOk 4
      ⟨9693, 9725, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_143 :
    pcp093_evBoxOk 4
      ⟨9725, 9789, 1024, 20, 7, 2⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_144 :
    pcp093_evBoxOk 4
      ⟨9789, 9853, 1024, 20, 6, 2⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_145 :
    pcp093_evBoxOk 4
      ⟨9853, 9917, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_146 :
    pcp093_evBoxOk 4
      ⟨9917, 9981, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_147 :
    pcp093_evBoxOk 4
      ⟨9981, 10045, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_148 :
    pcp093_evBoxOk 4
      ⟨10045, 10109, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_149 :
    pcp093_evBoxOk 4
      ⟨10109, 10173, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_150 :
    pcp093_evBoxOk 4
      ⟨10173, 10237, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_151 :
    pcp093_evBoxOk 4
      ⟨10237, 10301, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_152 :
    pcp093_evBoxOk 4
      ⟨10301, 10365, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_153 :
    pcp093_evBoxOk 4
      ⟨10365, 10429, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_154 :
    pcp093_evBoxOk 4
      ⟨10429, 10493, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_155 :
    pcp093_evBoxOk 4
      ⟨10493, 10557, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_156 :
    pcp093_evBoxOk 4
      ⟨10557, 10621, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_157 :
    pcp093_evBoxOk 4
      ⟨10621, 10685, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_158 :
    pcp093_evBoxOk 4
      ⟨10685, 10749, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_159 :
    pcp093_evBoxOk 4
      ⟨10749, 10813, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_160 :
    pcp093_evBoxOk 4
      ⟨10813, 10877, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_161 :
    pcp093_evBoxOk 4
      ⟨10877, 10941, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_162 :
    pcp093_evBoxOk 4
      ⟨10941, 11005, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_163 :
    pcp093_evBoxOk 4
      ⟨11005, 11069, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_164 :
    pcp093_evBoxOk 4
      ⟨11069, 11133, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_165 :
    pcp093_evBoxOk 4
      ⟨11133, 11197, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_166 :
    pcp093_evBoxOk 4
      ⟨11197, 11261, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_167 :
    pcp093_evBoxOk 4
      ⟨11261, 11325, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_168 :
    pcp093_evBoxOk 4
      ⟨11325, 11389, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_169 :
    pcp093_evBoxOk 4
      ⟨11389, 11517, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_170 :
    pcp093_evBoxOk 4
      ⟨11517, 11645, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_171 :
    pcp093_evBoxOk 4
      ⟨11645, 11773, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_172 :
    pcp093_evBoxOk 4
      ⟨11773, 11901, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_173 :
    pcp093_evBoxOk 4
      ⟨11901, 12029, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_174 :
    pcp093_evBoxOk 4
      ⟨12029, 12157, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_175 :
    pcp093_evBoxOk 4
      ⟨12157, 12285, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_176 :
    pcp093_evBoxOk 4
      ⟨12285, 12413, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_177 :
    pcp093_evBoxOk 4
      ⟨12413, 12541, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_178 :
    pcp093_evBoxOk 4
      ⟨12541, 12669, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_179 :
    pcp093_evBoxOk 4
      ⟨12669, 12797, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_180 :
    pcp093_evBoxOk 4
      ⟨12797, 12925, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_181 :
    pcp093_evBoxOk 4
      ⟨12925, 13053, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_182 :
    pcp093_evBoxOk 4
      ⟨13053, 13181, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_183 :
    pcp093_evBoxOk 4
      ⟨13181, 13309, 1024, 18, 3, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_184 :
    pcp093_evBoxOk 4
      ⟨13309, 13437, 1024, 18, 3, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_185 :
    pcp093_evBoxOk 4
      ⟨13437, 13565, 1024, 18, 3, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_186 :
    pcp093_evBoxOk 4
      ⟨13565, 13693, 1024, 18, 3, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_187 :
    pcp093_evBoxOk 4
      ⟨13693, 13949, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_188 :
    pcp093_evBoxOk 4
      ⟨13949, 14205, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_189 :
    pcp093_evBoxOk 4
      ⟨14205, 14461, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_190 :
    pcp093_evBoxOk 4
      ⟨14461, 14717, 1024, 17, 4, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_191 :
    pcp093_evBoxOk 4
      ⟨14717, 14973, 1024, 17, 4, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_192 :
    pcp093_evBoxOk 4
      ⟨14973, 15229, 1024, 17, 3, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_193 :
    pcp093_evBoxOk 4
      ⟨15229, 15485, 1024, 17, 3, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_194 :
    pcp093_evBoxOk 4
      ⟨15485, 15741, 1024, 17, 3, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_195 :
    pcp093_evBoxOk 4
      ⟨15741, 15997, 1024, 17, 3, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_196 :
    pcp093_evBoxOk 4
      ⟨15997, 16253, 1024, 17, 3, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_197 :
    pcp093_evBoxOk 4
      ⟨16253, 16509, 1024, 17, 3, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_198 :
    pcp093_evBoxOk 4
      ⟨16509, 16765, 1024, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_199 :
    pcp093_evBoxOk 4
      ⟨16765, 17021, 1024, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_200 :
    pcp093_evBoxOk 4
      ⟨17021, 17277, 1024, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_201 :
    pcp093_evBoxOk 4
      ⟨17277, 17533, 1024, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_202 :
    pcp093_evBoxOk 4
      ⟨17533, 17789, 1024, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_203 :
    pcp093_evBoxOk 4
      ⟨17789, 18045, 1024, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_204 :
    pcp093_evBoxOk 4
      ⟨18045, 18557, 1024, 16, 5, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_205 :
    pcp093_evBoxOk 4
      ⟨18557, 19069, 1024, 15, 4, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_206 :
    pcp093_evBoxOk 4
      ⟨19069, 19581, 1024, 15, 3, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_207 :
    pcp093_evBoxOk 4
      ⟨19581, 20093, 1024, 15, 3, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_208 :
    pcp093_evBoxOk 4
      ⟨20093, 20605, 1024, 15, 3, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_209 :
    pcp093_evBoxOk 4
      ⟨20605, 21117, 1024, 14, 3, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_210 :
    pcp093_evBoxOk 4
      ⟨21117, 21629, 1024, 14, 3, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_211 :
    pcp093_evBoxOk 4
      ⟨21629, 22141, 1024, 14, 3, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_212 :
    pcp093_evBoxOk 4
      ⟨22141, 22653, 1024, 14, 3, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_213 :
    pcp093_evBoxOk 4
      ⟨22653, 23165, 1024, 13, 3, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_214 :
    pcp093_evBoxOk 4
      ⟨23165, 23677, 1024, 13, 3, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_215 :
    pcp093_evBoxOk 4
      ⟨23677, 24189, 1024, 13, 3, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_216 :
    pcp093_evBoxOk 4
      ⟨24189, 24701, 1024, 13, 3, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_217 :
    pcp093_evBoxOk 4
      ⟨24701, 25213, 1024, 12, 3, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_218 :
    pcp093_evBoxOk 4
      ⟨25213, 25725, 1024, 12, 3, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_219 :
    pcp093_evBoxOk 4
      ⟨25725, 26237, 1024, 12, 3, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_220 :
    pcp093_evBoxOk 4
      ⟨26237, 26749, 1024, 12, 3, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_221 :
    pcp093_evBoxOk 4
      ⟨26749, 27261, 1024, 11, 2, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_222 :
    pcp093_evBoxOk 4
      ⟨27261, 27773, 1024, 11, 2, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_223 :
    pcp093_evBoxOk 4
      ⟨27773, 28797, 1024, 11, 4, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_224 :
    pcp093_evBoxOk 4
      ⟨28797, 29821, 1024, 10, 3, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_225 :
    pcp093_evBoxOk 4
      ⟨29821, 30845, 1024, 10, 3, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_226 :
    pcp093_evBoxOk 4
      ⟨30845, 31869, 1024, 9, 3, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_227 :
    pcp093_evBoxOk 4
      ⟨31869, 32893, 1024, 9, 3, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_228 :
    pcp093_evBoxOk 4
      ⟨32893, 33917, 1024, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_229 :
    pcp093_evBoxOk 4
      ⟨33917, 34941, 1024, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_230 :
    pcp093_evBoxOk 4
      ⟨34941, 35965, 1024, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_231 :
    pcp093_evBoxOk 4
      ⟨35965, 36989, 1024, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_232 :
    pcp093_evBoxOk 4
      ⟨36989, 38013, 1024, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_233 :
    pcp093_evBoxOk 4
      ⟨38013, 39037, 1024, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_234 :
    pcp093_evBoxOk 4
      ⟨39037, 40061, 1024, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_235 :
    pcp093_evBoxOk 4
      ⟨40061, 41085, 1024, 5, 2, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_236 :
    pcp093_evBoxOk 4
      ⟨41085, 42109, 1024, 4, 2, 1⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_237 :
    pcp093_evBoxOk 4
      ⟨42109, 43133, 1024, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_238 :
    pcp093_evBoxOk 4
      ⟨43133, 44157, 1024, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_239 :
    pcp093_evBoxOk 4
      ⟨44157, 45181, 1024, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_240 :
    pcp093_evBoxOk 4
      ⟨45181, 46205, 1024, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_241 :
    pcp093_evBoxOk 4
      ⟨46205, 47229, 1024, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp093_ev4_s1_242 :
    pcp093_evBoxOk 4
      ⟨47229, 49152, 1024, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp093_ev4_s1_boxes_c0 : List EvenFastBox :=
  [⟨5407, 5409, 1024, 26, 7, 1⟩, ⟨5409, 5413, 1024, 26, 8, 1⟩, ⟨5413, 5421, 1024, 22, 7, 2⟩,
   ⟨5421, 5429, 1024, 22, 7, 2⟩, ⟨5429, 5437, 1024, 22, 7, 1⟩, ⟨5437, 5453, 1024, 22, 7, 2⟩,
   ⟨5453, 5469, 1024, 22, 7, 2⟩, ⟨5469, 5485, 1024, 22, 7, 1⟩, ⟨5485, 5501, 1024, 22, 6, 1⟩,
   ⟨5501, 5517, 1024, 22, 6, 1⟩, ⟨5517, 5533, 1024, 22, 6, 1⟩, ⟨5533, 5549, 1024, 22, 6, 1⟩,
   ⟨5549, 5565, 1024, 22, 6, 1⟩, ⟨5565, 5597, 1024, 22, 7, 2⟩, ⟨5597, 5629, 1024, 22, 6, 1⟩,
   ⟨5629, 5661, 1024, 22, 6, 1⟩, ⟨5661, 5693, 1024, 22, 6, 1⟩, ⟨5693, 5725, 1024, 22, 6, 1⟩,
   ⟨5725, 5757, 1024, 22, 6, 1⟩, ⟨5757, 5789, 1024, 22, 6, 1⟩, ⟨5789, 5821, 1024, 22, 5, 1⟩,
   ⟨5821, 5853, 1024, 22, 5, 1⟩, ⟨5853, 5885, 1024, 22, 5, 1⟩, ⟨5885, 5917, 1024, 22, 5, 1⟩,
   ⟨5917, 5949, 1024, 22, 5, 1⟩, ⟨5949, 5981, 1024, 22, 5, 1⟩, ⟨5981, 6013, 1024, 22, 5, 1⟩,
   ⟨6013, 6045, 1024, 22, 5, 1⟩, ⟨6045, 6077, 1024, 22, 5, 1⟩, ⟨6077, 6109, 1024, 22, 5, 1⟩,
   ⟨6109, 6141, 1024, 22, 5, 1⟩, ⟨6141, 6173, 1024, 22, 5, 1⟩, ⟨6173, 6205, 1024, 21, 5, 1⟩,
   ⟨6205, 6237, 1024, 21, 5, 1⟩, ⟨6237, 6269, 1024, 21, 5, 1⟩, ⟨6269, 6301, 1024, 21, 5, 1⟩,
   ⟨6301, 6333, 1024, 21, 5, 1⟩, ⟨6333, 6365, 1024, 21, 5, 1⟩, ⟨6365, 6397, 1024, 21, 5, 1⟩,
   ⟨6397, 6429, 1024, 21, 5, 1⟩, ⟨6429, 6461, 1024, 21, 5, 1⟩, ⟨6461, 6493, 1024, 21, 5, 1⟩,
   ⟨6493, 6525, 1024, 21, 5, 1⟩, ⟨6525, 6557, 1024, 21, 5, 1⟩, ⟨6557, 6589, 1024, 21, 5, 1⟩,
   ⟨6589, 6621, 1024, 21, 5, 1⟩, ⟨6621, 6653, 1024, 21, 5, 1⟩, ⟨6653, 6685, 1024, 21, 5, 1⟩,
   ⟨6685, 6717, 1024, 21, 5, 1⟩, ⟨6717, 6749, 1024, 21, 5, 1⟩, ⟨6749, 6781, 1024, 21, 5, 1⟩,
   ⟨6781, 6813, 1024, 21, 5, 1⟩, ⟨6813, 6845, 1024, 21, 5, 1⟩, ⟨6845, 6877, 1024, 21, 5, 1⟩,
   ⟨6877, 6909, 1024, 21, 5, 1⟩, ⟨6909, 6941, 1024, 21, 5, 1⟩, ⟨6941, 6973, 1024, 21, 5, 1⟩,
   ⟨6973, 7005, 1024, 21, 5, 1⟩, ⟨7005, 7037, 1024, 21, 5, 1⟩, ⟨7037, 7069, 1024, 21, 5, 1⟩]
def pcp093_ev4_s1_boxes_c1 : List EvenFastBox :=
  [⟨7069, 7101, 1024, 21, 5, 1⟩, ⟨7101, 7133, 1024, 21, 6, 1⟩, ⟨7133, 7165, 1024, 21, 6, 1⟩,
   ⟨7165, 7197, 1024, 21, 6, 1⟩, ⟨7197, 7229, 1024, 21, 6, 1⟩, ⟨7229, 7261, 1024, 21, 6, 1⟩,
   ⟨7261, 7293, 1024, 21, 6, 1⟩, ⟨7293, 7325, 1024, 21, 6, 1⟩, ⟨7325, 7357, 1024, 21, 6, 1⟩,
   ⟨7357, 7389, 1024, 21, 6, 1⟩, ⟨7389, 7421, 1024, 21, 6, 1⟩, ⟨7421, 7453, 1024, 21, 6, 1⟩,
   ⟨7453, 7485, 1024, 21, 6, 1⟩, ⟨7485, 7517, 1024, 21, 6, 1⟩, ⟨7517, 7549, 1024, 21, 6, 1⟩,
   ⟨7549, 7581, 1024, 21, 6, 1⟩, ⟨7581, 7613, 1024, 21, 6, 1⟩, ⟨7613, 7645, 1024, 21, 5, 1⟩,
   ⟨7645, 7677, 1024, 21, 5, 1⟩, ⟨7677, 7709, 1024, 21, 5, 1⟩, ⟨7709, 7741, 1024, 21, 5, 1⟩,
   ⟨7741, 7773, 1024, 21, 5, 1⟩, ⟨7773, 7805, 1024, 21, 5, 1⟩, ⟨7805, 7837, 1024, 21, 5, 1⟩,
   ⟨7837, 7869, 1024, 21, 5, 1⟩, ⟨7869, 7901, 1024, 21, 5, 1⟩, ⟨7901, 7933, 1024, 21, 5, 1⟩,
   ⟨7933, 7965, 1024, 21, 5, 1⟩, ⟨7965, 7997, 1024, 21, 5, 1⟩, ⟨7997, 8029, 1024, 21, 5, 1⟩,
   ⟨8029, 8061, 1024, 21, 5, 1⟩, ⟨8061, 8093, 1024, 21, 5, 1⟩, ⟨8093, 8125, 1024, 21, 5, 1⟩,
   ⟨8125, 8157, 1024, 21, 5, 1⟩, ⟨8157, 8189, 1024, 21, 5, 1⟩, ⟨8189, 8221, 1024, 21, 5, 1⟩,
   ⟨8221, 8253, 1024, 20, 5, 1⟩, ⟨8253, 8285, 1024, 20, 5, 1⟩, ⟨8285, 8317, 1024, 20, 5, 1⟩,
   ⟨8317, 8349, 1024, 20, 5, 1⟩, ⟨8349, 8381, 1024, 20, 5, 1⟩, ⟨8381, 8413, 1024, 20, 5, 1⟩,
   ⟨8413, 8445, 1024, 20, 5, 1⟩, ⟨8445, 8477, 1024, 20, 5, 1⟩, ⟨8477, 8509, 1024, 20, 5, 1⟩,
   ⟨8509, 8541, 1024, 20, 5, 1⟩, ⟨8541, 8573, 1024, 20, 5, 1⟩, ⟨8573, 8605, 1024, 20, 5, 1⟩,
   ⟨8605, 8637, 1024, 20, 5, 1⟩, ⟨8637, 8669, 1024, 20, 5, 1⟩, ⟨8669, 8701, 1024, 20, 5, 1⟩,
   ⟨8701, 8733, 1024, 20, 5, 1⟩, ⟨8733, 8765, 1024, 20, 5, 1⟩, ⟨8765, 8797, 1024, 20, 5, 1⟩,
   ⟨8797, 8829, 1024, 20, 5, 1⟩, ⟨8829, 8861, 1024, 20, 5, 1⟩, ⟨8861, 8893, 1024, 20, 5, 1⟩,
   ⟨8893, 8925, 1024, 20, 5, 1⟩, ⟨8925, 8957, 1024, 20, 5, 1⟩, ⟨8957, 8989, 1024, 20, 5, 1⟩]
def pcp093_ev4_s1_boxes_c2 : List EvenFastBox :=
  [⟨8989, 9021, 1024, 20, 5, 1⟩, ⟨9021, 9053, 1024, 20, 5, 1⟩, ⟨9053, 9085, 1024, 20, 5, 1⟩,
   ⟨9085, 9117, 1024, 20, 5, 1⟩, ⟨9117, 9149, 1024, 20, 5, 1⟩, ⟨9149, 9181, 1024, 20, 5, 1⟩,
   ⟨9181, 9213, 1024, 20, 5, 1⟩, ⟨9213, 9245, 1024, 20, 5, 1⟩, ⟨9245, 9277, 1024, 20, 5, 1⟩,
   ⟨9277, 9309, 1024, 20, 5, 1⟩, ⟨9309, 9341, 1024, 20, 5, 1⟩, ⟨9341, 9373, 1024, 20, 5, 1⟩,
   ⟨9373, 9405, 1024, 20, 5, 1⟩, ⟨9405, 9437, 1024, 20, 5, 1⟩, ⟨9437, 9469, 1024, 20, 5, 1⟩,
   ⟨9469, 9501, 1024, 20, 5, 1⟩, ⟨9501, 9533, 1024, 20, 5, 1⟩, ⟨9533, 9565, 1024, 20, 5, 1⟩,
   ⟨9565, 9597, 1024, 20, 5, 1⟩, ⟨9597, 9629, 1024, 20, 5, 1⟩, ⟨9629, 9661, 1024, 20, 5, 1⟩,
   ⟨9661, 9693, 1024, 20, 5, 1⟩, ⟨9693, 9725, 1024, 20, 5, 1⟩, ⟨9725, 9789, 1024, 20, 7, 2⟩,
   ⟨9789, 9853, 1024, 20, 6, 2⟩, ⟨9853, 9917, 1024, 20, 6, 1⟩, ⟨9917, 9981, 1024, 20, 6, 1⟩,
   ⟨9981, 10045, 1024, 20, 6, 1⟩, ⟨10045, 10109, 1024, 20, 5, 1⟩, ⟨10109, 10173, 1024, 20, 5, 1⟩,
   ⟨10173, 10237, 1024, 20, 5, 1⟩, ⟨10237, 10301, 1024, 20, 5, 1⟩, ⟨10301, 10365, 1024, 19, 5, 1⟩,
   ⟨10365, 10429, 1024, 19, 5, 1⟩, ⟨10429, 10493, 1024, 19, 5, 1⟩, ⟨10493, 10557, 1024, 19, 5, 1⟩,
   ⟨10557, 10621, 1024, 19, 5, 1⟩, ⟨10621, 10685, 1024, 19, 5, 1⟩, ⟨10685, 10749, 1024, 19, 5, 1⟩,
   ⟨10749, 10813, 1024, 19, 4, 1⟩, ⟨10813, 10877, 1024, 19, 4, 1⟩, ⟨10877, 10941, 1024, 19, 4, 1⟩,
   ⟨10941, 11005, 1024, 19, 4, 1⟩, ⟨11005, 11069, 1024, 19, 4, 1⟩, ⟨11069, 11133, 1024, 19, 4, 1⟩,
   ⟨11133, 11197, 1024, 19, 4, 1⟩, ⟨11197, 11261, 1024, 19, 4, 1⟩, ⟨11261, 11325, 1024, 19, 4, 1⟩,
   ⟨11325, 11389, 1024, 19, 4, 1⟩, ⟨11389, 11517, 1024, 19, 6, 1⟩, ⟨11517, 11645, 1024, 19, 5, 1⟩,
   ⟨11645, 11773, 1024, 19, 4, 1⟩, ⟨11773, 11901, 1024, 19, 4, 1⟩, ⟨11901, 12029, 1024, 19, 4, 1⟩,
   ⟨12029, 12157, 1024, 19, 4, 1⟩, ⟨12157, 12285, 1024, 19, 4, 1⟩, ⟨12285, 12413, 1024, 19, 4, 1⟩,
   ⟨12413, 12541, 1024, 18, 4, 1⟩, ⟨12541, 12669, 1024, 18, 4, 1⟩, ⟨12669, 12797, 1024, 18, 4, 1⟩]
def pcp093_ev4_s1_boxes_c3 : List EvenFastBox :=
  [⟨12797, 12925, 1024, 18, 4, 1⟩, ⟨12925, 13053, 1024, 18, 4, 1⟩, ⟨13053, 13181, 1024, 18, 4, 1⟩,
   ⟨13181, 13309, 1024, 18, 3, 1⟩, ⟨13309, 13437, 1024, 18, 3, 1⟩, ⟨13437, 13565, 1024, 18, 3, 1⟩,
   ⟨13565, 13693, 1024, 18, 3, 1⟩, ⟨13693, 13949, 1024, 18, 4, 1⟩, ⟨13949, 14205, 1024, 18, 4, 1⟩,
   ⟨14205, 14461, 1024, 18, 4, 1⟩, ⟨14461, 14717, 1024, 17, 4, 1⟩, ⟨14717, 14973, 1024, 17, 4, 1⟩,
   ⟨14973, 15229, 1024, 17, 3, 1⟩, ⟨15229, 15485, 1024, 17, 3, 1⟩, ⟨15485, 15741, 1024, 17, 3, 1⟩,
   ⟨15741, 15997, 1024, 17, 3, 1⟩, ⟨15997, 16253, 1024, 17, 3, 1⟩, ⟨16253, 16509, 1024, 17, 3, 1⟩,
   ⟨16509, 16765, 1024, 16, 3, 1⟩, ⟨16765, 17021, 1024, 16, 3, 1⟩, ⟨17021, 17277, 1024, 16, 3, 1⟩,
   ⟨17277, 17533, 1024, 16, 3, 1⟩, ⟨17533, 17789, 1024, 16, 3, 1⟩, ⟨17789, 18045, 1024, 16, 3, 1⟩,
   ⟨18045, 18557, 1024, 16, 5, 1⟩, ⟨18557, 19069, 1024, 15, 4, 1⟩, ⟨19069, 19581, 1024, 15, 3, 1⟩,
   ⟨19581, 20093, 1024, 15, 3, 1⟩, ⟨20093, 20605, 1024, 15, 3, 1⟩, ⟨20605, 21117, 1024, 14, 3, 1⟩,
   ⟨21117, 21629, 1024, 14, 3, 1⟩, ⟨21629, 22141, 1024, 14, 3, 1⟩, ⟨22141, 22653, 1024, 14, 3, 1⟩,
   ⟨22653, 23165, 1024, 13, 3, 1⟩, ⟨23165, 23677, 1024, 13, 3, 1⟩, ⟨23677, 24189, 1024, 13, 3, 1⟩,
   ⟨24189, 24701, 1024, 13, 3, 1⟩, ⟨24701, 25213, 1024, 12, 3, 1⟩, ⟨25213, 25725, 1024, 12, 3, 1⟩,
   ⟨25725, 26237, 1024, 12, 3, 1⟩, ⟨26237, 26749, 1024, 12, 3, 1⟩, ⟨26749, 27261, 1024, 11, 2, 1⟩,
   ⟨27261, 27773, 1024, 11, 2, 1⟩, ⟨27773, 28797, 1024, 11, 4, 1⟩, ⟨28797, 29821, 1024, 10, 3, 1⟩,
   ⟨29821, 30845, 1024, 10, 3, 1⟩, ⟨30845, 31869, 1024, 9, 3, 1⟩, ⟨31869, 32893, 1024, 9, 3, 1⟩,
   ⟨32893, 33917, 1024, 8, 3, 1⟩, ⟨33917, 34941, 1024, 8, 3, 1⟩, ⟨34941, 35965, 1024, 7, 3, 1⟩,
   ⟨35965, 36989, 1024, 7, 3, 1⟩, ⟨36989, 38013, 1024, 6, 3, 1⟩, ⟨38013, 39037, 1024, 6, 3, 1⟩,
   ⟨39037, 40061, 1024, 5, 3, 1⟩, ⟨40061, 41085, 1024, 5, 2, 1⟩, ⟨41085, 42109, 1024, 4, 2, 1⟩,
   ⟨42109, 43133, 1024, 4, 3, 0⟩, ⟨43133, 44157, 1024, 3, 3, 0⟩, ⟨44157, 45181, 1024, 3, 3, 0⟩]
def pcp093_ev4_s1_boxes_c4 : List EvenFastBox :=
  [⟨45181, 46205, 1024, 2, 2, 0⟩, ⟨46205, 47229, 1024, 2, 2, 0⟩, ⟨47229, 49152, 1024, 1, 1, 1⟩]
def pcp093_ev4_s1_boxes : List EvenFastBox :=
  pcp093_ev4_s1_boxes_c0 ++ pcp093_ev4_s1_boxes_c1 ++ pcp093_ev4_s1_boxes_c2 ++
  pcp093_ev4_s1_boxes_c3 ++ pcp093_ev4_s1_boxes_c4
private theorem pcp093_ev4_s1_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp093_m11 pcp093_m12 pcp093_m22
      pcp093_m11Col pcp093_m12Col pcp093_m22Col
      pcp093_hsI pcp093_hσI pcp093_heI
      4 48 1 49152 1024
      7069 1024 rest = true) :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp093_m11 pcp093_m12 pcp093_m22
      pcp093_m11Col pcp093_m12Col pcp093_m22Col
      pcp093_hsI pcp093_hσI pcp093_heI
      4 48 1 49152 1024
      5407 1024 (pcp093_ev4_s1_boxes_c0 ++ rest) = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_15 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_16 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_17 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_18 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_19 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_20 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_21 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_22 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_23 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_24 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_25 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_26 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_27 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_28 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_29 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_30 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_31 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_32 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_33 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_34 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_35 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_36 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_37 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_38 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_39 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_40 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_41 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_42 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_43 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_44 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_45 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_46 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_47 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_48 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_49 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_50 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_51 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_52 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_53 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_54 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_55 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_56 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_57 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_58 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_59 <|
  hr
private theorem pcp093_ev4_s1_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp093_m11 pcp093_m12 pcp093_m22
      pcp093_m11Col pcp093_m12Col pcp093_m22Col
      pcp093_hsI pcp093_hσI pcp093_heI
      4 48 1 49152 1024
      8989 1024 rest = true) :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp093_m11 pcp093_m12 pcp093_m22
      pcp093_m11Col pcp093_m12Col pcp093_m22Col
      pcp093_hsI pcp093_hσI pcp093_heI
      4 48 1 49152 1024
      7069 1024 (pcp093_ev4_s1_boxes_c1 ++ rest) = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_60 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_61 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_62 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_63 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_64 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_65 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_66 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_67 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_68 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_69 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_70 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_71 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_72 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_73 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_74 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_75 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_76 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_77 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_78 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_79 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_80 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_81 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_82 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_83 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_84 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_85 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_86 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_87 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_88 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_89 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_90 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_91 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_92 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_93 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_94 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_95 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_96 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_97 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_98 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_99 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_100 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_101 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_102 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_103 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_104 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_105 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_106 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_107 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_108 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_109 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_110 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_111 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_112 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_113 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_114 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_115 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_116 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_117 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_118 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_119 <|
  hr
private theorem pcp093_ev4_s1_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp093_m11 pcp093_m12 pcp093_m22
      pcp093_m11Col pcp093_m12Col pcp093_m22Col
      pcp093_hsI pcp093_hσI pcp093_heI
      4 48 1 49152 1024
      12797 1024 rest = true) :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp093_m11 pcp093_m12 pcp093_m22
      pcp093_m11Col pcp093_m12Col pcp093_m22Col
      pcp093_hsI pcp093_hσI pcp093_heI
      4 48 1 49152 1024
      8989 1024 (pcp093_ev4_s1_boxes_c2 ++ rest) = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_120 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_121 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_122 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_123 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_124 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_125 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_126 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_127 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_128 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_129 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_130 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_131 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_132 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_133 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_134 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_135 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_136 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_137 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_138 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_139 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_140 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_141 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_142 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_143 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_144 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_145 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_146 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_147 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_148 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_149 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_150 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_151 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_152 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_153 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_154 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_155 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_156 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_157 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_158 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_159 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_160 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_161 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_162 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_163 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_164 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_165 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_166 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_167 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_168 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_169 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_170 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_171 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_172 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_173 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_174 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_175 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_176 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_177 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_178 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_179 <|
  hr
private theorem pcp093_ev4_s1_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp093_m11 pcp093_m12 pcp093_m22
      pcp093_m11Col pcp093_m12Col pcp093_m22Col
      pcp093_hsI pcp093_hσI pcp093_heI
      4 48 1 49152 1024
      45181 1024 rest = true) :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp093_m11 pcp093_m12 pcp093_m22
      pcp093_m11Col pcp093_m12Col pcp093_m22Col
      pcp093_hsI pcp093_hσI pcp093_heI
      4 48 1 49152 1024
      12797 1024 (pcp093_ev4_s1_boxes_c3 ++ rest) = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_180 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_181 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_182 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_183 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_184 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_185 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_186 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_187 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_188 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_189 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_190 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_191 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_192 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_193 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_194 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_195 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_196 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_197 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_198 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_199 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_200 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_201 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_202 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_203 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_204 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_205 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_206 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_207 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_208 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_209 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_210 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_211 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_212 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_213 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_214 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_215 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_216 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_217 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_218 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_219 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_220 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_221 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_222 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_223 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_224 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_225 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_226 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_227 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_228 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_229 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_230 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_231 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_232 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_233 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_234 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_235 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_236 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_237 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_238 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_239 <|
  hr
private theorem pcp093_ev4_s1_ok_last :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp093_m11 pcp093_m12 pcp093_m22
      pcp093_m11Col pcp093_m12Col pcp093_m22Col
      pcp093_hsI pcp093_hσI pcp093_heI
      4 48 1 49152 1024
      45181 1024 pcp093_ev4_s1_boxes_c4 = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_240 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_241 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp093_ev4_s1_242 <|
  checkEvenSegFast_nil (by decide)
theorem pcp093_ev4_s1_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp093_m11 pcp093_m12 pcp093_m22
      pcp093_m11Col pcp093_m12Col pcp093_m22Col
      pcp093_hsI pcp093_hσI pcp093_heI
      4 48 1 49152 1024
      5407 1024 pcp093_ev4_s1_boxes = true :=
  pcp093_ev4_s1_ok_s0 <|
  pcp093_ev4_s1_ok_s1 <|
  pcp093_ev4_s1_ok_s2 <|
  pcp093_ev4_s1_ok_s3 <|
  pcp093_ev4_s1_ok_last

theorem pcp093_ev4_s1 :
    OnRect 1018 1021 2480 2500 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp093_alpha 48 1 4
        5407 1024 49152 1024) :=
  pcp093_evenSeg 4 5407 1024 (by decide) 49152 1024 (by decide)
    pcp093_ev4_s1_boxes rfl pcp093_ev4_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
