/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP017Core

/-!
# Parent Odd Continuum Chunk 2 for `[517/1000,324/625]x[2767/2000,5549/4000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp017_od2_s0_0 :
    pcp017_odBoxOk 2
      ⟨24, 25, 8, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp017_od2_s0_1 :
    pcp017_odBoxOk 2
      ⟨50, 51, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp017_od2_s0_2 :
    pcp017_odBoxOk 2
      ⟨51, 52, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp017_od2_s0_3 :
    pcp017_odBoxOk 2
      ⟨52, 53, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp017_od2_s0_4 :
    pcp017_odBoxOk 2
      ⟨53, 54, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp017_od2_s0_5 :
    pcp017_odBoxOk 2
      ⟨54, 55, 16, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp017_od2_s0_6 :
    pcp017_odBoxOk 2
      ⟨110, 111, 32, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp017_od2_s0_7 :
    pcp017_odBoxOk 2
      ⟨111, 112, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp017_od2_s0_8 :
    pcp017_odBoxOk 2
      ⟨224, 225, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s0_9 :
    pcp017_odBoxOk 2
      ⟨225, 226, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s0_10 :
    pcp017_odBoxOk 2
      ⟨226, 227, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s0_11 :
    pcp017_odBoxOk 2
      ⟨227, 228, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s0_12 :
    pcp017_odBoxOk 2
      ⟨228, 229, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s0_13 :
    pcp017_odBoxOk 2
      ⟨229, 230, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s0_14 :
    pcp017_odBoxOk 2
      ⟨460, 461, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s0_15 :
    pcp017_odBoxOk 2
      ⟨461, 462, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s0_16 :
    pcp017_odBoxOk 2
      ⟨462, 463, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s0_17 :
    pcp017_odBoxOk 2
      ⟨926, 927, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s0_18 :
    pcp017_odBoxOk 2
      ⟨1854, 1855, 512, 51, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s0_19 :
    pcp017_odBoxOk 2
      ⟨3710, 3711, 1024, 51, 17, 1, false⟩ = true := by
  decide +kernel
def pcp017_od2_s0_boxes : List OddFastBox :=
  [⟨24, 25, 8, 45, 12, 1, true⟩, ⟨50, 51, 16, 45, 10, 1, true⟩, ⟨51, 52, 16, 45, 10, 1, true⟩,
   ⟨52, 53, 16, 45, 11, 1, true⟩, ⟨53, 54, 16, 45, 12, 1, true⟩, ⟨54, 55, 16, 45, 13, 1, true⟩,
   ⟨110, 111, 32, 45, 11, 1, true⟩, ⟨111, 112, 32, 45, 12, 1, true⟩,
   ⟨224, 225, 64, 45, 12, 1, false⟩, ⟨225, 226, 64, 45, 12, 1, false⟩,
   ⟨226, 227, 64, 45, 12, 1, false⟩, ⟨227, 228, 64, 45, 13, 1, false⟩,
   ⟨228, 229, 64, 45, 13, 1, false⟩, ⟨229, 230, 64, 45, 14, 1, false⟩,
   ⟨460, 461, 128, 45, 13, 1, false⟩, ⟨461, 462, 128, 45, 14, 1, false⟩,
   ⟨462, 463, 128, 45, 15, 1, false⟩, ⟨926, 927, 256, 51, 15, 1, false⟩,
   ⟨1854, 1855, 512, 51, 16, 1, false⟩, ⟨3710, 3711, 1024, 51, 17, 1, false⟩]
theorem pcp017_od2_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp017_pPos pcp017_pNeg pcp017_pPosCol pcp017_pNegCol
      10340 10368 27670 27745 20000 2 48 1 3711 1024 24 8 pcp017_od2_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s0_19 <|
  checkOddSegFast_nil (by decide)

theorem pcp017_od2_s0 :
    OnRect 10340 10368 27670 27745 20000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp017_alpha 48 1 2
        24 8 3711 1024) :=
  pcp017_oddSeg 2 24 8 (by decide) 3711 1024 (by decide)
    pcp017_od2_s0_boxes rfl pcp017_od2_s0_ok

theorem pcp017_od2_s1_0 :
    pcp017_odBoxOk 2
      ⟨5183, 5185, 1024, 49, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_1 :
    pcp017_odBoxOk 2
      ⟨5185, 5189, 1024, 49, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_2 :
    pcp017_odBoxOk 2
      ⟨5189, 5197, 1024, 43, 17, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_3 :
    pcp017_odBoxOk 2
      ⟨5197, 5205, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_4 :
    pcp017_odBoxOk 2
      ⟨5205, 5213, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_5 :
    pcp017_odBoxOk 2
      ⟨5213, 5221, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_6 :
    pcp017_odBoxOk 2
      ⟨5221, 5229, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_7 :
    pcp017_odBoxOk 2
      ⟨5229, 5245, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_8 :
    pcp017_odBoxOk 2
      ⟨5245, 5261, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_9 :
    pcp017_odBoxOk 2
      ⟨5261, 5277, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_10 :
    pcp017_odBoxOk 2
      ⟨5277, 5293, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_11 :
    pcp017_odBoxOk 2
      ⟨5293, 5309, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_12 :
    pcp017_odBoxOk 2
      ⟨5309, 5325, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_13 :
    pcp017_odBoxOk 2
      ⟨5325, 5341, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_14 :
    pcp017_odBoxOk 2
      ⟨5341, 5357, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_15 :
    pcp017_odBoxOk 2
      ⟨5357, 5373, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_16 :
    pcp017_odBoxOk 2
      ⟨5373, 5389, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_17 :
    pcp017_odBoxOk 2
      ⟨5389, 5405, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_18 :
    pcp017_odBoxOk 2
      ⟨5405, 5421, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_19 :
    pcp017_odBoxOk 2
      ⟨5421, 5437, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_20 :
    pcp017_odBoxOk 2
      ⟨5437, 5453, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_21 :
    pcp017_odBoxOk 2
      ⟨5453, 5469, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_22 :
    pcp017_odBoxOk 2
      ⟨5469, 5485, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_23 :
    pcp017_odBoxOk 2
      ⟨5485, 5501, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_24 :
    pcp017_odBoxOk 2
      ⟨5501, 5517, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_25 :
    pcp017_odBoxOk 2
      ⟨5517, 5533, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_26 :
    pcp017_odBoxOk 2
      ⟨5533, 5549, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_27 :
    pcp017_odBoxOk 2
      ⟨5549, 5581, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_28 :
    pcp017_odBoxOk 2
      ⟨5581, 5613, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_29 :
    pcp017_odBoxOk 2
      ⟨5613, 5645, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_30 :
    pcp017_odBoxOk 2
      ⟨5645, 5677, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_31 :
    pcp017_odBoxOk 2
      ⟨5677, 5709, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_32 :
    pcp017_odBoxOk 2
      ⟨5709, 5741, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_33 :
    pcp017_odBoxOk 2
      ⟨5741, 5773, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_34 :
    pcp017_odBoxOk 2
      ⟨5773, 5805, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_35 :
    pcp017_odBoxOk 2
      ⟨5805, 5837, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_36 :
    pcp017_odBoxOk 2
      ⟨5837, 5869, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_37 :
    pcp017_odBoxOk 2
      ⟨5869, 5901, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_38 :
    pcp017_odBoxOk 2
      ⟨5901, 5933, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_39 :
    pcp017_odBoxOk 2
      ⟨5933, 5965, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_40 :
    pcp017_odBoxOk 2
      ⟨5965, 5997, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_41 :
    pcp017_odBoxOk 2
      ⟨5997, 6029, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_42 :
    pcp017_odBoxOk 2
      ⟨6029, 6061, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_43 :
    pcp017_odBoxOk 2
      ⟨6061, 6093, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_44 :
    pcp017_odBoxOk 2
      ⟨6093, 6125, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_45 :
    pcp017_odBoxOk 2
      ⟨6125, 6157, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_46 :
    pcp017_odBoxOk 2
      ⟨6157, 6189, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_47 :
    pcp017_odBoxOk 2
      ⟨6189, 6221, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_48 :
    pcp017_odBoxOk 2
      ⟨6221, 6253, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_49 :
    pcp017_odBoxOk 2
      ⟨6253, 6285, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_50 :
    pcp017_odBoxOk 2
      ⟨6285, 6317, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_51 :
    pcp017_odBoxOk 2
      ⟨6317, 6333, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_52 :
    pcp017_odBoxOk 2
      ⟨6333, 6349, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_53 :
    pcp017_odBoxOk 2
      ⟨6349, 6365, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_54 :
    pcp017_odBoxOk 2
      ⟨6365, 6381, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_55 :
    pcp017_odBoxOk 2
      ⟨6381, 6397, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_56 :
    pcp017_odBoxOk 2
      ⟨6397, 6413, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_57 :
    pcp017_odBoxOk 2
      ⟨6413, 6429, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_58 :
    pcp017_odBoxOk 2
      ⟨6429, 6445, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_59 :
    pcp017_odBoxOk 2
      ⟨6445, 6461, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_60 :
    pcp017_odBoxOk 2
      ⟨6461, 6477, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_61 :
    pcp017_odBoxOk 2
      ⟨6477, 6493, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_62 :
    pcp017_odBoxOk 2
      ⟨6493, 6509, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_63 :
    pcp017_odBoxOk 2
      ⟨6509, 6525, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_64 :
    pcp017_odBoxOk 2
      ⟨6525, 6541, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_65 :
    pcp017_odBoxOk 2
      ⟨6541, 6557, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_66 :
    pcp017_odBoxOk 2
      ⟨6557, 6573, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_67 :
    pcp017_odBoxOk 2
      ⟨6573, 6589, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_68 :
    pcp017_odBoxOk 2
      ⟨6589, 6605, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_69 :
    pcp017_odBoxOk 2
      ⟨6605, 6621, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_70 :
    pcp017_odBoxOk 2
      ⟨6621, 6637, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_71 :
    pcp017_odBoxOk 2
      ⟨6637, 6653, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_72 :
    pcp017_odBoxOk 2
      ⟨6653, 6669, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_73 :
    pcp017_odBoxOk 2
      ⟨6669, 6685, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_74 :
    pcp017_odBoxOk 2
      ⟨6685, 6701, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_75 :
    pcp017_odBoxOk 2
      ⟨6701, 6717, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_76 :
    pcp017_odBoxOk 2
      ⟨6717, 6733, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_77 :
    pcp017_odBoxOk 2
      ⟨6733, 6749, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_78 :
    pcp017_odBoxOk 2
      ⟨6749, 6765, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_79 :
    pcp017_odBoxOk 2
      ⟨6765, 6781, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_80 :
    pcp017_odBoxOk 2
      ⟨6781, 6797, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_81 :
    pcp017_odBoxOk 2
      ⟨6797, 6813, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_82 :
    pcp017_odBoxOk 2
      ⟨6813, 6829, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_83 :
    pcp017_odBoxOk 2
      ⟨6829, 6845, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_84 :
    pcp017_odBoxOk 2
      ⟨6845, 6861, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_85 :
    pcp017_odBoxOk 2
      ⟨6861, 6877, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_86 :
    pcp017_odBoxOk 2
      ⟨6877, 6893, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_87 :
    pcp017_odBoxOk 2
      ⟨6893, 6909, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_88 :
    pcp017_odBoxOk 2
      ⟨6909, 6925, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_89 :
    pcp017_odBoxOk 2
      ⟨6925, 6941, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_90 :
    pcp017_odBoxOk 2
      ⟨6941, 6957, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_91 :
    pcp017_odBoxOk 2
      ⟨6957, 6973, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_92 :
    pcp017_odBoxOk 2
      ⟨6973, 6989, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_93 :
    pcp017_odBoxOk 2
      ⟨6989, 7005, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_94 :
    pcp017_odBoxOk 2
      ⟨7005, 7021, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_95 :
    pcp017_odBoxOk 2
      ⟨7021, 7037, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_96 :
    pcp017_odBoxOk 2
      ⟨7037, 7053, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_97 :
    pcp017_odBoxOk 2
      ⟨7053, 7069, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_98 :
    pcp017_odBoxOk 2
      ⟨7069, 7085, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_99 :
    pcp017_odBoxOk 2
      ⟨7085, 7101, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_100 :
    pcp017_odBoxOk 2
      ⟨7101, 7117, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_101 :
    pcp017_odBoxOk 2
      ⟨7117, 7149, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_102 :
    pcp017_odBoxOk 2
      ⟨7149, 7181, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_103 :
    pcp017_odBoxOk 2
      ⟨7181, 7213, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_104 :
    pcp017_odBoxOk 2
      ⟨7213, 7245, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_105 :
    pcp017_odBoxOk 2
      ⟨7245, 7277, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_106 :
    pcp017_odBoxOk 2
      ⟨7277, 7309, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_107 :
    pcp017_odBoxOk 2
      ⟨7309, 7341, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_108 :
    pcp017_odBoxOk 2
      ⟨7341, 7373, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_109 :
    pcp017_odBoxOk 2
      ⟨7373, 7405, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_110 :
    pcp017_odBoxOk 2
      ⟨7405, 7437, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_111 :
    pcp017_odBoxOk 2
      ⟨7437, 7469, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_112 :
    pcp017_odBoxOk 2
      ⟨7469, 7501, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_113 :
    pcp017_odBoxOk 2
      ⟨7501, 7533, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_114 :
    pcp017_odBoxOk 2
      ⟨7533, 7565, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_115 :
    pcp017_odBoxOk 2
      ⟨7565, 7597, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_116 :
    pcp017_odBoxOk 2
      ⟨7597, 7629, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_117 :
    pcp017_odBoxOk 2
      ⟨7629, 7661, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_118 :
    pcp017_odBoxOk 2
      ⟨7661, 7693, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_119 :
    pcp017_odBoxOk 2
      ⟨7693, 7757, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_120 :
    pcp017_odBoxOk 2
      ⟨7757, 7821, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_121 :
    pcp017_odBoxOk 2
      ⟨7821, 7885, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_122 :
    pcp017_odBoxOk 2
      ⟨7885, 7949, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_123 :
    pcp017_odBoxOk 2
      ⟨7949, 8013, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_124 :
    pcp017_odBoxOk 2
      ⟨8013, 8077, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_125 :
    pcp017_odBoxOk 2
      ⟨8077, 8141, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_126 :
    pcp017_odBoxOk 2
      ⟨8141, 8205, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_127 :
    pcp017_odBoxOk 2
      ⟨8205, 8269, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_128 :
    pcp017_odBoxOk 2
      ⟨8269, 8333, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_129 :
    pcp017_odBoxOk 2
      ⟨8333, 8397, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_130 :
    pcp017_odBoxOk 2
      ⟨8397, 8461, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_131 :
    pcp017_odBoxOk 2
      ⟨8461, 8525, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_132 :
    pcp017_odBoxOk 2
      ⟨8525, 8589, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_133 :
    pcp017_odBoxOk 2
      ⟨8589, 8653, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_134 :
    pcp017_odBoxOk 2
      ⟨8653, 8717, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_135 :
    pcp017_odBoxOk 2
      ⟨8717, 8781, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_136 :
    pcp017_odBoxOk 2
      ⟨8781, 8845, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_137 :
    pcp017_odBoxOk 2
      ⟨8845, 8973, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_138 :
    pcp017_odBoxOk 2
      ⟨8973, 9101, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_139 :
    pcp017_odBoxOk 2
      ⟨9101, 9229, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_140 :
    pcp017_odBoxOk 2
      ⟨9229, 9357, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_141 :
    pcp017_odBoxOk 2
      ⟨9357, 9485, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_142 :
    pcp017_odBoxOk 2
      ⟨9485, 9613, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_143 :
    pcp017_odBoxOk 2
      ⟨9613, 9741, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_144 :
    pcp017_odBoxOk 2
      ⟨9741, 9869, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_145 :
    pcp017_odBoxOk 2
      ⟨9869, 9997, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_146 :
    pcp017_odBoxOk 2
      ⟨9997, 10125, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_147 :
    pcp017_odBoxOk 2
      ⟨10125, 10253, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_148 :
    pcp017_odBoxOk 2
      ⟨10253, 10381, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_149 :
    pcp017_odBoxOk 2
      ⟨10381, 10509, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_150 :
    pcp017_odBoxOk 2
      ⟨10509, 10637, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_151 :
    pcp017_odBoxOk 2
      ⟨10637, 10765, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_152 :
    pcp017_odBoxOk 2
      ⟨10765, 10893, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_153 :
    pcp017_odBoxOk 2
      ⟨10893, 11021, 1024, 38, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_154 :
    pcp017_odBoxOk 2
      ⟨11021, 11149, 1024, 38, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_155 :
    pcp017_odBoxOk 2
      ⟨11149, 11405, 1024, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_156 :
    pcp017_odBoxOk 2
      ⟨11405, 11661, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_157 :
    pcp017_odBoxOk 2
      ⟨11661, 11917, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_158 :
    pcp017_odBoxOk 2
      ⟨11917, 12173, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_159 :
    pcp017_odBoxOk 2
      ⟨12173, 12429, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_160 :
    pcp017_odBoxOk 2
      ⟨12429, 12685, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_161 :
    pcp017_odBoxOk 2
      ⟨12685, 12941, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_162 :
    pcp017_odBoxOk 2
      ⟨12941, 13197, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_163 :
    pcp017_odBoxOk 2
      ⟨13197, 13453, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_164 :
    pcp017_odBoxOk 2
      ⟨13453, 13709, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_165 :
    pcp017_odBoxOk 2
      ⟨13709, 13965, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_166 :
    pcp017_odBoxOk 2
      ⟨13965, 14221, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_167 :
    pcp017_odBoxOk 2
      ⟨14221, 14477, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_168 :
    pcp017_odBoxOk 2
      ⟨14477, 14733, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_169 :
    pcp017_odBoxOk 2
      ⟨14733, 14989, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_170 :
    pcp017_odBoxOk 2
      ⟨14989, 15245, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_171 :
    pcp017_odBoxOk 2
      ⟨15245, 15501, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_172 :
    pcp017_odBoxOk 2
      ⟨15501, 15757, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_173 :
    pcp017_odBoxOk 2
      ⟨15757, 16013, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_174 :
    pcp017_odBoxOk 2
      ⟨16013, 16269, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_175 :
    pcp017_odBoxOk 2
      ⟨16269, 16781, 1024, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_176 :
    pcp017_odBoxOk 2
      ⟨16781, 17293, 1024, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_177 :
    pcp017_odBoxOk 2
      ⟨17293, 17805, 1024, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_178 :
    pcp017_odBoxOk 2
      ⟨17805, 18317, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_179 :
    pcp017_odBoxOk 2
      ⟨18317, 18829, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_180 :
    pcp017_odBoxOk 2
      ⟨18829, 19341, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_181 :
    pcp017_odBoxOk 2
      ⟨19341, 19853, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_182 :
    pcp017_odBoxOk 2
      ⟨19853, 20365, 1024, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_183 :
    pcp017_odBoxOk 2
      ⟨20365, 20877, 1024, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_184 :
    pcp017_odBoxOk 2
      ⟨20877, 21389, 1024, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_185 :
    pcp017_odBoxOk 2
      ⟨21389, 21901, 1024, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_186 :
    pcp017_odBoxOk 2
      ⟨21901, 22413, 1024, 27, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_187 :
    pcp017_odBoxOk 2
      ⟨22413, 22925, 1024, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_188 :
    pcp017_odBoxOk 2
      ⟨22925, 23437, 1024, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_189 :
    pcp017_odBoxOk 2
      ⟨23437, 23949, 1024, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_190 :
    pcp017_odBoxOk 2
      ⟨23949, 24461, 1024, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_191 :
    pcp017_odBoxOk 2
      ⟨24461, 24973, 1024, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_192 :
    pcp017_odBoxOk 2
      ⟨24973, 25485, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_193 :
    pcp017_odBoxOk 2
      ⟨25485, 25997, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_194 :
    pcp017_odBoxOk 2
      ⟨25997, 27021, 1024, 23, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_195 :
    pcp017_odBoxOk 2
      ⟨27021, 28045, 1024, 22, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_196 :
    pcp017_odBoxOk 2
      ⟨28045, 29069, 1024, 21, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_197 :
    pcp017_odBoxOk 2
      ⟨29069, 30093, 1024, 20, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_198 :
    pcp017_odBoxOk 2
      ⟨30093, 31117, 1024, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_199 :
    pcp017_odBoxOk 2
      ⟨31117, 32141, 1024, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_200 :
    pcp017_odBoxOk 2
      ⟨32141, 33165, 1024, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_201 :
    pcp017_odBoxOk 2
      ⟨33165, 34189, 1024, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_202 :
    pcp017_odBoxOk 2
      ⟨34189, 35213, 1024, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_203 :
    pcp017_odBoxOk 2
      ⟨35213, 36237, 1024, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_204 :
    pcp017_odBoxOk 2
      ⟨36237, 37261, 1024, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_205 :
    pcp017_odBoxOk 2
      ⟨37261, 38285, 1024, 12, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_206 :
    pcp017_odBoxOk 2
      ⟨38285, 39309, 1024, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_207 :
    pcp017_odBoxOk 2
      ⟨39309, 40333, 1024, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_208 :
    pcp017_odBoxOk 2
      ⟨40333, 41357, 1024, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_209 :
    pcp017_odBoxOk 2
      ⟨41357, 42381, 1024, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_210 :
    pcp017_odBoxOk 2
      ⟨42381, 43405, 1024, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_211 :
    pcp017_odBoxOk 2
      ⟨43405, 44429, 1024, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_212 :
    pcp017_odBoxOk 2
      ⟨44429, 46477, 1024, 5, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_213 :
    pcp017_odBoxOk 2
      ⟨92954, 95629, 2048, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od2_s1_214 :
    pcp017_odBoxOk 2
      ⟨95629, 98304, 2048, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp017_od2_s1_boxes_c0 : List OddFastBox :=
  [⟨5183, 5185, 1024, 49, 16, 1, false⟩, ⟨5185, 5189, 1024, 49, 16, 1, false⟩,
   ⟨5189, 5197, 1024, 43, 17, 1, false⟩, ⟨5197, 5205, 1024, 43, 15, 1, false⟩,
   ⟨5205, 5213, 1024, 43, 14, 1, false⟩, ⟨5213, 5221, 1024, 43, 13, 1, false⟩,
   ⟨5221, 5229, 1024, 43, 13, 1, false⟩, ⟨5229, 5245, 1024, 43, 15, 1, false⟩,
   ⟨5245, 5261, 1024, 43, 14, 1, false⟩, ⟨5261, 5277, 1024, 43, 13, 1, false⟩,
   ⟨5277, 5293, 1024, 43, 13, 1, false⟩, ⟨5293, 5309, 1024, 43, 13, 1, false⟩,
   ⟨5309, 5325, 1024, 43, 13, 1, false⟩, ⟨5325, 5341, 1024, 43, 12, 1, false⟩,
   ⟨5341, 5357, 1024, 43, 12, 1, false⟩, ⟨5357, 5373, 1024, 43, 12, 1, false⟩,
   ⟨5373, 5389, 1024, 43, 12, 1, false⟩, ⟨5389, 5405, 1024, 43, 12, 1, false⟩,
   ⟨5405, 5421, 1024, 43, 12, 1, false⟩, ⟨5421, 5437, 1024, 43, 12, 1, false⟩,
   ⟨5437, 5453, 1024, 43, 12, 1, false⟩, ⟨5453, 5469, 1024, 43, 11, 1, false⟩,
   ⟨5469, 5485, 1024, 43, 11, 1, false⟩, ⟨5485, 5501, 1024, 43, 11, 1, false⟩,
   ⟨5501, 5517, 1024, 43, 11, 1, false⟩, ⟨5517, 5533, 1024, 43, 11, 1, false⟩,
   ⟨5533, 5549, 1024, 43, 11, 1, false⟩, ⟨5549, 5581, 1024, 43, 15, 1, false⟩,
   ⟨5581, 5613, 1024, 43, 13, 1, false⟩, ⟨5613, 5645, 1024, 43, 13, 1, false⟩,
   ⟨5645, 5677, 1024, 43, 13, 1, false⟩, ⟨5677, 5709, 1024, 43, 13, 1, false⟩,
   ⟨5709, 5741, 1024, 43, 13, 1, false⟩, ⟨5741, 5773, 1024, 43, 12, 1, false⟩,
   ⟨5773, 5805, 1024, 43, 12, 1, false⟩, ⟨5805, 5837, 1024, 43, 12, 1, false⟩,
   ⟨5837, 5869, 1024, 43, 12, 1, false⟩, ⟨5869, 5901, 1024, 43, 12, 1, false⟩,
   ⟨5901, 5933, 1024, 43, 12, 1, false⟩, ⟨5933, 5965, 1024, 43, 12, 1, false⟩,
   ⟨5965, 5997, 1024, 43, 12, 1, false⟩, ⟨5997, 6029, 1024, 43, 12, 1, false⟩,
   ⟨6029, 6061, 1024, 43, 12, 1, false⟩, ⟨6061, 6093, 1024, 43, 12, 1, false⟩,
   ⟨6093, 6125, 1024, 43, 12, 1, false⟩, ⟨6125, 6157, 1024, 43, 12, 1, false⟩,
   ⟨6157, 6189, 1024, 42, 13, 1, false⟩, ⟨6189, 6221, 1024, 42, 13, 1, false⟩,
   ⟨6221, 6253, 1024, 42, 13, 1, false⟩, ⟨6253, 6285, 1024, 42, 13, 1, false⟩,
   ⟨6285, 6317, 1024, 42, 15, 1, false⟩, ⟨6317, 6333, 1024, 42, 11, 1, false⟩,
   ⟨6333, 6349, 1024, 42, 11, 1, false⟩, ⟨6349, 6365, 1024, 42, 11, 1, false⟩,
   ⟨6365, 6381, 1024, 42, 11, 1, false⟩, ⟨6381, 6397, 1024, 42, 11, 1, false⟩,
   ⟨6397, 6413, 1024, 42, 11, 1, false⟩, ⟨6413, 6429, 1024, 42, 11, 1, false⟩,
   ⟨6429, 6445, 1024, 42, 11, 1, false⟩, ⟨6445, 6461, 1024, 42, 11, 1, false⟩]
def pcp017_od2_s1_boxes_c1 : List OddFastBox :=
  [⟨6461, 6477, 1024, 42, 11, 1, false⟩, ⟨6477, 6493, 1024, 42, 11, 1, false⟩,
   ⟨6493, 6509, 1024, 42, 11, 1, false⟩, ⟨6509, 6525, 1024, 42, 11, 1, false⟩,
   ⟨6525, 6541, 1024, 42, 11, 1, false⟩, ⟨6541, 6557, 1024, 42, 11, 1, false⟩,
   ⟨6557, 6573, 1024, 42, 11, 1, false⟩, ⟨6573, 6589, 1024, 42, 11, 1, false⟩,
   ⟨6589, 6605, 1024, 42, 11, 1, false⟩, ⟨6605, 6621, 1024, 42, 11, 1, false⟩,
   ⟨6621, 6637, 1024, 42, 12, 1, false⟩, ⟨6637, 6653, 1024, 42, 12, 1, false⟩,
   ⟨6653, 6669, 1024, 42, 12, 1, false⟩, ⟨6669, 6685, 1024, 42, 12, 1, false⟩,
   ⟨6685, 6701, 1024, 42, 12, 1, false⟩, ⟨6701, 6717, 1024, 42, 12, 1, false⟩,
   ⟨6717, 6733, 1024, 42, 12, 1, false⟩, ⟨6733, 6749, 1024, 42, 12, 1, false⟩,
   ⟨6749, 6765, 1024, 42, 12, 1, false⟩, ⟨6765, 6781, 1024, 42, 12, 1, false⟩,
   ⟨6781, 6797, 1024, 42, 12, 1, false⟩, ⟨6797, 6813, 1024, 42, 12, 1, false⟩,
   ⟨6813, 6829, 1024, 42, 12, 1, false⟩, ⟨6829, 6845, 1024, 42, 12, 1, false⟩,
   ⟨6845, 6861, 1024, 42, 12, 1, false⟩, ⟨6861, 6877, 1024, 42, 12, 1, false⟩,
   ⟨6877, 6893, 1024, 42, 12, 1, false⟩, ⟨6893, 6909, 1024, 42, 12, 1, false⟩,
   ⟨6909, 6925, 1024, 42, 11, 1, false⟩, ⟨6925, 6941, 1024, 42, 11, 1, false⟩,
   ⟨6941, 6957, 1024, 42, 11, 1, false⟩, ⟨6957, 6973, 1024, 42, 11, 1, false⟩,
   ⟨6973, 6989, 1024, 42, 11, 1, false⟩, ⟨6989, 7005, 1024, 42, 11, 1, false⟩,
   ⟨7005, 7021, 1024, 42, 11, 1, false⟩, ⟨7021, 7037, 1024, 42, 11, 1, false⟩,
   ⟨7037, 7053, 1024, 42, 11, 1, false⟩, ⟨7053, 7069, 1024, 42, 11, 1, false⟩,
   ⟨7069, 7085, 1024, 42, 11, 1, false⟩, ⟨7085, 7101, 1024, 42, 11, 1, false⟩,
   ⟨7101, 7117, 1024, 42, 11, 1, false⟩, ⟨7117, 7149, 1024, 42, 13, 1, false⟩,
   ⟨7149, 7181, 1024, 42, 12, 1, false⟩, ⟨7181, 7213, 1024, 41, 11, 1, false⟩,
   ⟨7213, 7245, 1024, 41, 11, 1, false⟩, ⟨7245, 7277, 1024, 41, 11, 1, false⟩,
   ⟨7277, 7309, 1024, 41, 11, 1, false⟩, ⟨7309, 7341, 1024, 41, 10, 1, false⟩,
   ⟨7341, 7373, 1024, 41, 10, 1, false⟩, ⟨7373, 7405, 1024, 41, 10, 1, false⟩,
   ⟨7405, 7437, 1024, 41, 10, 1, false⟩, ⟨7437, 7469, 1024, 41, 9, 1, false⟩,
   ⟨7469, 7501, 1024, 41, 9, 1, false⟩, ⟨7501, 7533, 1024, 41, 9, 1, false⟩,
   ⟨7533, 7565, 1024, 41, 9, 1, false⟩, ⟨7565, 7597, 1024, 41, 9, 1, false⟩,
   ⟨7597, 7629, 1024, 41, 9, 1, false⟩, ⟨7629, 7661, 1024, 41, 9, 1, false⟩,
   ⟨7661, 7693, 1024, 41, 9, 1, false⟩, ⟨7693, 7757, 1024, 41, 11, 1, false⟩]
def pcp017_od2_s1_boxes_c2 : List OddFastBox :=
  [⟨7757, 7821, 1024, 41, 10, 1, false⟩, ⟨7821, 7885, 1024, 41, 10, 1, false⟩,
   ⟨7885, 7949, 1024, 41, 9, 1, false⟩, ⟨7949, 8013, 1024, 41, 9, 1, false⟩,
   ⟨8013, 8077, 1024, 41, 9, 1, false⟩, ⟨8077, 8141, 1024, 41, 9, 1, false⟩,
   ⟨8141, 8205, 1024, 41, 9, 1, false⟩, ⟨8205, 8269, 1024, 40, 8, 1, false⟩,
   ⟨8269, 8333, 1024, 40, 8, 1, false⟩, ⟨8333, 8397, 1024, 40, 8, 1, false⟩,
   ⟨8397, 8461, 1024, 40, 8, 1, false⟩, ⟨8461, 8525, 1024, 40, 7, 1, false⟩,
   ⟨8525, 8589, 1024, 40, 7, 1, false⟩, ⟨8589, 8653, 1024, 40, 7, 1, false⟩,
   ⟨8653, 8717, 1024, 40, 7, 1, false⟩, ⟨8717, 8781, 1024, 40, 7, 1, false⟩,
   ⟨8781, 8845, 1024, 40, 7, 1, false⟩, ⟨8845, 8973, 1024, 40, 10, 1, false⟩,
   ⟨8973, 9101, 1024, 40, 9, 1, false⟩, ⟨9101, 9229, 1024, 40, 8, 1, false⟩,
   ⟨9229, 9357, 1024, 39, 8, 1, false⟩, ⟨9357, 9485, 1024, 39, 7, 1, false⟩,
   ⟨9485, 9613, 1024, 39, 7, 1, false⟩, ⟨9613, 9741, 1024, 39, 7, 1, false⟩,
   ⟨9741, 9869, 1024, 39, 7, 1, false⟩, ⟨9869, 9997, 1024, 39, 7, 1, false⟩,
   ⟨9997, 10125, 1024, 39, 7, 1, false⟩, ⟨10125, 10253, 1024, 39, 7, 1, false⟩,
   ⟨10253, 10381, 1024, 38, 7, 1, false⟩, ⟨10381, 10509, 1024, 38, 6, 1, false⟩,
   ⟨10509, 10637, 1024, 38, 6, 1, false⟩, ⟨10637, 10765, 1024, 38, 6, 1, false⟩,
   ⟨10765, 10893, 1024, 38, 6, 1, false⟩, ⟨10893, 11021, 1024, 38, 5, 1, false⟩,
   ⟨11021, 11149, 1024, 38, 5, 1, false⟩, ⟨11149, 11405, 1024, 38, 11, 1, false⟩,
   ⟨11405, 11661, 1024, 37, 7, 1, false⟩, ⟨11661, 11917, 1024, 37, 7, 1, false⟩,
   ⟨11917, 12173, 1024, 37, 7, 1, false⟩, ⟨12173, 12429, 1024, 37, 6, 1, false⟩,
   ⟨12429, 12685, 1024, 36, 6, 1, false⟩, ⟨12685, 12941, 1024, 36, 6, 1, false⟩,
   ⟨12941, 13197, 1024, 36, 5, 1, false⟩, ⟨13197, 13453, 1024, 36, 5, 1, false⟩,
   ⟨13453, 13709, 1024, 35, 5, 1, false⟩, ⟨13709, 13965, 1024, 35, 5, 1, false⟩,
   ⟨13965, 14221, 1024, 35, 5, 1, false⟩, ⟨14221, 14477, 1024, 35, 5, 1, false⟩,
   ⟨14477, 14733, 1024, 34, 5, 1, false⟩, ⟨14733, 14989, 1024, 34, 5, 1, false⟩,
   ⟨14989, 15245, 1024, 34, 5, 1, false⟩, ⟨15245, 15501, 1024, 34, 5, 1, false⟩,
   ⟨15501, 15757, 1024, 33, 5, 1, false⟩, ⟨15757, 16013, 1024, 33, 5, 1, false⟩,
   ⟨16013, 16269, 1024, 33, 5, 1, false⟩, ⟨16269, 16781, 1024, 33, 7, 1, false⟩,
   ⟨16781, 17293, 1024, 32, 6, 1, false⟩, ⟨17293, 17805, 1024, 32, 6, 1, false⟩,
   ⟨17805, 18317, 1024, 31, 5, 1, false⟩, ⟨18317, 18829, 1024, 31, 5, 1, false⟩]
def pcp017_od2_s1_boxes_c3 : List OddFastBox :=
  [⟨18829, 19341, 1024, 30, 5, 1, false⟩, ⟨19341, 19853, 1024, 30, 5, 1, false⟩,
   ⟨19853, 20365, 1024, 29, 5, 1, false⟩, ⟨20365, 20877, 1024, 29, 5, 1, false⟩,
   ⟨20877, 21389, 1024, 28, 5, 1, false⟩, ⟨21389, 21901, 1024, 28, 5, 1, false⟩,
   ⟨21901, 22413, 1024, 27, 6, 0, false⟩, ⟨22413, 22925, 1024, 27, 5, 0, false⟩,
   ⟨22925, 23437, 1024, 26, 5, 0, false⟩, ⟨23437, 23949, 1024, 26, 5, 0, false⟩,
   ⟨23949, 24461, 1024, 25, 5, 0, false⟩, ⟨24461, 24973, 1024, 25, 5, 0, false⟩,
   ⟨24973, 25485, 1024, 24, 5, 0, false⟩, ⟨25485, 25997, 1024, 24, 5, 0, false⟩,
   ⟨25997, 27021, 1024, 23, 7, 1, false⟩, ⟨27021, 28045, 1024, 22, 6, 1, false⟩,
   ⟨28045, 29069, 1024, 21, 5, 1, false⟩, ⟨29069, 30093, 1024, 20, 6, 0, false⟩,
   ⟨30093, 31117, 1024, 19, 5, 0, false⟩, ⟨31117, 32141, 1024, 18, 5, 0, false⟩,
   ⟨32141, 33165, 1024, 17, 5, 0, false⟩, ⟨33165, 34189, 1024, 16, 5, 0, false⟩,
   ⟨34189, 35213, 1024, 15, 5, 0, false⟩, ⟨35213, 36237, 1024, 14, 5, 0, false⟩,
   ⟨36237, 37261, 1024, 13, 5, 0, false⟩, ⟨37261, 38285, 1024, 12, 4, 0, false⟩,
   ⟨38285, 39309, 1024, 11, 4, 0, false⟩, ⟨39309, 40333, 1024, 10, 4, 0, false⟩,
   ⟨40333, 41357, 1024, 9, 4, 0, false⟩, ⟨41357, 42381, 1024, 8, 4, 0, false⟩,
   ⟨42381, 43405, 1024, 7, 4, 0, false⟩, ⟨43405, 44429, 1024, 6, 4, 0, false⟩,
   ⟨44429, 46477, 1024, 5, 5, 1, false⟩, ⟨92954, 95629, 2048, 3, 3, 0, false⟩,
   ⟨95629, 98304, 2048, 2, 2, 0, false⟩]
def pcp017_od2_s1_boxes : List OddFastBox :=
  pcp017_od2_s1_boxes_c0 ++ pcp017_od2_s1_boxes_c1 ++ pcp017_od2_s1_boxes_c2 ++
  pcp017_od2_s1_boxes_c3
private theorem pcp017_od2_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp017_pPos pcp017_pNeg pcp017_pPosCol pcp017_pNegCol
      10340 10368 27670 27745 20000 2 48 1 98304 2048
      6461 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp017_pPos pcp017_pNeg pcp017_pPosCol pcp017_pNegCol
      10340 10368 27670 27745 20000 2 48 1 98304 2048
      5183 1024 (pcp017_od2_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_59 <|
  hr
private theorem pcp017_od2_s1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp017_pPos pcp017_pNeg pcp017_pPosCol pcp017_pNegCol
      10340 10368 27670 27745 20000 2 48 1 98304 2048
      7757 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp017_pPos pcp017_pNeg pcp017_pPosCol pcp017_pNegCol
      10340 10368 27670 27745 20000 2 48 1 98304 2048
      6461 1024 (pcp017_od2_s1_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_119 <|
  hr
private theorem pcp017_od2_s1_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp017_pPos pcp017_pNeg pcp017_pPosCol pcp017_pNegCol
      10340 10368 27670 27745 20000 2 48 1 98304 2048
      18829 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp017_pPos pcp017_pNeg pcp017_pPosCol pcp017_pNegCol
      10340 10368 27670 27745 20000 2 48 1 98304 2048
      7757 1024 (pcp017_od2_s1_boxes_c2 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_120 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_121 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_122 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_123 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_124 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_125 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_126 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_127 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_128 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_129 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_130 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_131 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_132 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_133 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_134 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_135 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_136 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_137 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_138 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_139 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_140 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_141 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_142 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_143 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_144 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_145 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_146 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_147 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_148 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_149 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_150 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_151 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_152 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_153 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_154 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_155 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_156 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_157 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_158 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_159 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_160 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_161 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_162 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_163 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_164 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_165 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_166 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_167 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_168 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_169 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_170 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_171 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_172 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_173 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_174 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_175 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_176 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_177 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_178 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_179 <|
  hr
private theorem pcp017_od2_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp017_pPos pcp017_pNeg pcp017_pPosCol pcp017_pNegCol
      10340 10368 27670 27745 20000 2 48 1 98304 2048
      18829 1024 pcp017_od2_s1_boxes_c3 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_180 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_181 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_182 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_183 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_184 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_185 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_186 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_187 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_188 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_189 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_190 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_191 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_192 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_193 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_194 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_195 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_196 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_197 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_198 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_199 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_200 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_201 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_202 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_203 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_204 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_205 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_206 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_207 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_208 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_209 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_210 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_211 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_212 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_213 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od2_s1_214 <|
  checkOddSegFast_nil (by decide)
theorem pcp017_od2_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp017_pPos pcp017_pNeg pcp017_pPosCol pcp017_pNegCol
      10340 10368 27670 27745 20000 2 48 1 98304 2048
      5183 1024 pcp017_od2_s1_boxes = true :=
  pcp017_od2_s1_ok_s0 <|
  pcp017_od2_s1_ok_s1 <|
  pcp017_od2_s1_ok_s2 <|
  pcp017_od2_s1_ok_last

theorem pcp017_od2_s1 :
    OnRect 10340 10368 27670 27745 20000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp017_alpha 48 1 2
        5183 1024 98304 2048) :=
  pcp017_oddSeg 2 5183 1024 (by decide) 98304 2048 (by decide)
    pcp017_od2_s1_boxes rfl pcp017_od2_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
