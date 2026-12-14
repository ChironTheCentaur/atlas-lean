/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6RQ06bCore

/-!
# Mixed Odd Chunk 3 for `[0.517525,0.5177]x[1.396,1.3962]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `b6rq_06b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6rq_06b_od3_0 :
    b6rq_06b_odBoxOk 3
      ⟨128, 129, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_1 :
    b6rq_06b_odBoxOk 3
      ⟨129, 130, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_2 :
    b6rq_06b_odBoxOk 3
      ⟨130, 131, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_3 :
    b6rq_06b_odBoxOk 3
      ⟨131, 132, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_4 :
    b6rq_06b_odBoxOk 3
      ⟨132, 133, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_5 :
    b6rq_06b_odBoxOk 3
      ⟨133, 134, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_6 :
    b6rq_06b_odBoxOk 3
      ⟨134, 135, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_7 :
    b6rq_06b_odBoxOk 3
      ⟨135, 136, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_8 :
    b6rq_06b_odBoxOk 3
      ⟨136, 137, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_9 :
    b6rq_06b_odBoxOk 3
      ⟨137, 138, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_10 :
    b6rq_06b_odBoxOk 3
      ⟨138, 139, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_11 :
    b6rq_06b_odBoxOk 3
      ⟨139, 140, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_12 :
    b6rq_06b_odBoxOk 3
      ⟨140, 141, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_13 :
    b6rq_06b_odBoxOk 3
      ⟨141, 142, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_14 :
    b6rq_06b_odBoxOk 3
      ⟨142, 143, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_15 :
    b6rq_06b_odBoxOk 3
      ⟨286, 287, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_16 :
    b6rq_06b_odBoxOk 3
      ⟨287, 288, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_17 :
    b6rq_06b_odBoxOk 3
      ⟨288, 289, 64, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_18 :
    b6rq_06b_odBoxOk 3
      ⟨578, 579, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_19 :
    b6rq_06b_odBoxOk 3
      ⟨579, 580, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_20 :
    b6rq_06b_odBoxOk 3
      ⟨580, 581, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_21 :
    b6rq_06b_odBoxOk 3
      ⟨581, 582, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_22 :
    b6rq_06b_odBoxOk 3
      ⟨582, 583, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_23 :
    b6rq_06b_odBoxOk 3
      ⟨583, 584, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_24 :
    b6rq_06b_odBoxOk 3
      ⟨584, 585, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_25 :
    b6rq_06b_odBoxOk 3
      ⟨585, 586, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_26 :
    b6rq_06b_odBoxOk 3
      ⟨586, 587, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_27 :
    b6rq_06b_odBoxOk 3
      ⟨587, 588, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_28 :
    b6rq_06b_odBoxOk 3
      ⟨588, 589, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_29 :
    b6rq_06b_odBoxOk 3
      ⟨1178, 1179, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_30 :
    b6rq_06b_odBoxOk 3
      ⟨1179, 1180, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_31 :
    b6rq_06b_odBoxOk 3
      ⟨1180, 1181, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_32 :
    b6rq_06b_odBoxOk 3
      ⟨1181, 1182, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_33 :
    b6rq_06b_odBoxOk 3
      ⟨1182, 1183, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_34 :
    b6rq_06b_odBoxOk 3
      ⟨1183, 1184, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_35 :
    b6rq_06b_odBoxOk 3
      ⟨1184, 1185, 256, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_36 :
    b6rq_06b_odBoxOk 3
      ⟨2370, 2371, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_37 :
    b6rq_06b_odBoxOk 3
      ⟨2371, 2372, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_38 :
    b6rq_06b_odBoxOk 3
      ⟨2372, 2373, 512, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_39 :
    b6rq_06b_odBoxOk 3
      ⟨2373, 2374, 512, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_40 :
    b6rq_06b_odBoxOk 3
      ⟨4748, 4749, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_41 :
    b6rq_06b_odBoxOk 3
      ⟨4749, 4750, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_42 :
    b6rq_06b_odBoxOk 3
      ⟨4750, 4751, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_43 :
    b6rq_06b_odBoxOk 3
      ⟨4751, 4752, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_44 :
    b6rq_06b_odBoxOk 3
      ⟨4752, 4753, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_45 :
    b6rq_06b_odBoxOk 3
      ⟨4753, 4754, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_46 :
    b6rq_06b_odBoxOk 3
      ⟨4754, 4755, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_47 :
    b6rq_06b_odBoxOk 3
      ⟨4755, 4756, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_48 :
    b6rq_06b_odBoxOk 3
      ⟨4756, 4757, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_49 :
    b6rq_06b_odBoxOk 3
      ⟨4757, 4759, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_50 :
    b6rq_06b_odBoxOk 3
      ⟨4759, 4761, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_51 :
    b6rq_06b_odBoxOk 3
      ⟨4761, 4763, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_52 :
    b6rq_06b_odBoxOk 3
      ⟨4763, 4765, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_53 :
    b6rq_06b_odBoxOk 3
      ⟨4765, 4769, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_54 :
    b6rq_06b_odBoxOk 3
      ⟨4769, 4773, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_55 :
    b6rq_06b_odBoxOk 3
      ⟨4773, 4777, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_56 :
    b6rq_06b_odBoxOk 3
      ⟨4777, 4781, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_57 :
    b6rq_06b_odBoxOk 3
      ⟨4781, 4785, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_58 :
    b6rq_06b_odBoxOk 3
      ⟨4785, 4789, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_59 :
    b6rq_06b_odBoxOk 3
      ⟨4789, 4797, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_60 :
    b6rq_06b_odBoxOk 3
      ⟨4797, 4805, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_61 :
    b6rq_06b_odBoxOk 3
      ⟨4805, 4813, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_62 :
    b6rq_06b_odBoxOk 3
      ⟨4813, 4821, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_63 :
    b6rq_06b_odBoxOk 3
      ⟨4821, 4829, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_64 :
    b6rq_06b_odBoxOk 3
      ⟨4829, 4837, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_65 :
    b6rq_06b_odBoxOk 3
      ⟨4837, 4845, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_66 :
    b6rq_06b_odBoxOk 3
      ⟨4845, 4861, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_67 :
    b6rq_06b_odBoxOk 3
      ⟨4861, 4877, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_68 :
    b6rq_06b_odBoxOk 3
      ⟨4877, 4893, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_69 :
    b6rq_06b_odBoxOk 3
      ⟨4893, 4909, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_70 :
    b6rq_06b_odBoxOk 3
      ⟨4909, 4925, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_71 :
    b6rq_06b_odBoxOk 3
      ⟨4925, 4941, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_72 :
    b6rq_06b_odBoxOk 3
      ⟨4941, 4957, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_73 :
    b6rq_06b_odBoxOk 3
      ⟨4957, 4973, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_74 :
    b6rq_06b_odBoxOk 3
      ⟨4973, 4989, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_75 :
    b6rq_06b_odBoxOk 3
      ⟨4989, 5005, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_76 :
    b6rq_06b_odBoxOk 3
      ⟨5005, 5037, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_77 :
    b6rq_06b_odBoxOk 3
      ⟨5037, 5069, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_78 :
    b6rq_06b_odBoxOk 3
      ⟨5069, 5101, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_79 :
    b6rq_06b_odBoxOk 3
      ⟨5101, 5133, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_80 :
    b6rq_06b_odBoxOk 3
      ⟨5133, 5165, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_81 :
    b6rq_06b_odBoxOk 3
      ⟨5165, 5197, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_82 :
    b6rq_06b_odBoxOk 3
      ⟨5197, 5229, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_83 :
    b6rq_06b_odBoxOk 3
      ⟨5229, 5261, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_84 :
    b6rq_06b_odBoxOk 3
      ⟨5261, 5293, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_85 :
    b6rq_06b_odBoxOk 3
      ⟨5293, 5325, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_86 :
    b6rq_06b_odBoxOk 3
      ⟨5325, 5357, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_87 :
    b6rq_06b_odBoxOk 3
      ⟨5357, 5389, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_88 :
    b6rq_06b_odBoxOk 3
      ⟨5389, 5421, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_89 :
    b6rq_06b_odBoxOk 3
      ⟨5421, 5453, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_90 :
    b6rq_06b_odBoxOk 3
      ⟨5453, 5485, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_91 :
    b6rq_06b_odBoxOk 3
      ⟨5485, 5517, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_92 :
    b6rq_06b_odBoxOk 3
      ⟨5517, 5549, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_93 :
    b6rq_06b_odBoxOk 3
      ⟨5549, 5581, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_94 :
    b6rq_06b_odBoxOk 3
      ⟨5581, 5613, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_95 :
    b6rq_06b_odBoxOk 3
      ⟨5613, 5645, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_96 :
    b6rq_06b_odBoxOk 3
      ⟨5645, 5677, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_97 :
    b6rq_06b_odBoxOk 3
      ⟨5677, 5709, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_98 :
    b6rq_06b_odBoxOk 3
      ⟨5709, 5741, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_99 :
    b6rq_06b_odBoxOk 3
      ⟨5741, 5773, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_100 :
    b6rq_06b_odBoxOk 3
      ⟨5773, 5805, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_101 :
    b6rq_06b_odBoxOk 3
      ⟨5805, 5837, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_102 :
    b6rq_06b_odBoxOk 3
      ⟨5837, 5869, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_103 :
    b6rq_06b_odBoxOk 3
      ⟨5869, 5901, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_104 :
    b6rq_06b_odBoxOk 3
      ⟨5901, 5933, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_105 :
    b6rq_06b_odBoxOk 3
      ⟨5933, 5965, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_106 :
    b6rq_06b_odBoxOk 3
      ⟨5965, 5997, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_107 :
    b6rq_06b_odBoxOk 3
      ⟨5997, 6029, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_108 :
    b6rq_06b_odBoxOk 3
      ⟨6029, 6061, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_109 :
    b6rq_06b_odBoxOk 3
      ⟨6061, 6093, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_110 :
    b6rq_06b_odBoxOk 3
      ⟨6093, 6125, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_111 :
    b6rq_06b_odBoxOk 3
      ⟨6125, 6157, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_112 :
    b6rq_06b_odBoxOk 3
      ⟨6157, 6189, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_113 :
    b6rq_06b_odBoxOk 3
      ⟨6189, 6221, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_114 :
    b6rq_06b_odBoxOk 3
      ⟨6221, 6253, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_115 :
    b6rq_06b_odBoxOk 3
      ⟨6253, 6285, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_116 :
    b6rq_06b_odBoxOk 3
      ⟨6285, 6317, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_117 :
    b6rq_06b_odBoxOk 3
      ⟨6317, 6349, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_118 :
    b6rq_06b_odBoxOk 3
      ⟨6349, 6381, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_119 :
    b6rq_06b_odBoxOk 3
      ⟨6381, 6413, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_120 :
    b6rq_06b_odBoxOk 3
      ⟨6413, 6445, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_121 :
    b6rq_06b_odBoxOk 3
      ⟨6445, 6477, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_122 :
    b6rq_06b_odBoxOk 3
      ⟨6477, 6509, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_123 :
    b6rq_06b_odBoxOk 3
      ⟨6509, 6541, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_124 :
    b6rq_06b_odBoxOk 3
      ⟨6541, 6573, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_125 :
    b6rq_06b_odBoxOk 3
      ⟨6573, 6605, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_126 :
    b6rq_06b_odBoxOk 3
      ⟨6605, 6637, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_127 :
    b6rq_06b_odBoxOk 3
      ⟨6637, 6669, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_128 :
    b6rq_06b_odBoxOk 3
      ⟨6669, 6701, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_129 :
    b6rq_06b_odBoxOk 3
      ⟨6701, 6733, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_130 :
    b6rq_06b_odBoxOk 3
      ⟨6733, 6765, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_131 :
    b6rq_06b_odBoxOk 3
      ⟨6765, 6781, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_132 :
    b6rq_06b_odBoxOk 3
      ⟨6781, 6797, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_133 :
    b6rq_06b_odBoxOk 3
      ⟨6797, 6813, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_134 :
    b6rq_06b_odBoxOk 3
      ⟨6813, 6829, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_135 :
    b6rq_06b_odBoxOk 3
      ⟨6829, 6845, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_136 :
    b6rq_06b_odBoxOk 3
      ⟨6845, 6877, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_137 :
    b6rq_06b_odBoxOk 3
      ⟨6877, 6909, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_138 :
    b6rq_06b_odBoxOk 3
      ⟨6909, 6941, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_139 :
    b6rq_06b_odBoxOk 3
      ⟨6941, 6973, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_140 :
    b6rq_06b_odBoxOk 3
      ⟨6973, 7005, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_141 :
    b6rq_06b_odBoxOk 3
      ⟨7005, 7037, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_142 :
    b6rq_06b_odBoxOk 3
      ⟨7037, 7069, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_143 :
    b6rq_06b_odBoxOk 3
      ⟨7069, 7101, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_144 :
    b6rq_06b_odBoxOk 3
      ⟨7101, 7133, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_145 :
    b6rq_06b_odBoxOk 3
      ⟨7133, 7165, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_146 :
    b6rq_06b_odBoxOk 3
      ⟨7165, 7197, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_147 :
    b6rq_06b_odBoxOk 3
      ⟨7197, 7229, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_148 :
    b6rq_06b_odBoxOk 3
      ⟨7229, 7261, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_149 :
    b6rq_06b_odBoxOk 3
      ⟨7261, 7293, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_150 :
    b6rq_06b_odBoxOk 3
      ⟨7293, 7325, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_151 :
    b6rq_06b_odBoxOk 3
      ⟨7325, 7389, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_152 :
    b6rq_06b_odBoxOk 3
      ⟨7389, 7453, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_153 :
    b6rq_06b_odBoxOk 3
      ⟨7453, 7517, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_154 :
    b6rq_06b_odBoxOk 3
      ⟨7517, 7581, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_155 :
    b6rq_06b_odBoxOk 3
      ⟨7581, 7645, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_156 :
    b6rq_06b_odBoxOk 3
      ⟨7645, 7709, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_157 :
    b6rq_06b_odBoxOk 3
      ⟨7709, 7773, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_158 :
    b6rq_06b_odBoxOk 3
      ⟨7773, 7837, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_159 :
    b6rq_06b_odBoxOk 3
      ⟨7837, 7901, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_160 :
    b6rq_06b_odBoxOk 3
      ⟨7901, 7965, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_161 :
    b6rq_06b_odBoxOk 3
      ⟨7965, 8029, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_162 :
    b6rq_06b_odBoxOk 3
      ⟨8029, 8093, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_163 :
    b6rq_06b_odBoxOk 3
      ⟨8093, 8157, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_164 :
    b6rq_06b_odBoxOk 3
      ⟨8157, 8285, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_165 :
    b6rq_06b_odBoxOk 3
      ⟨8285, 8413, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_166 :
    b6rq_06b_odBoxOk 3
      ⟨8413, 8541, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_167 :
    b6rq_06b_odBoxOk 3
      ⟨8541, 8669, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_168 :
    b6rq_06b_odBoxOk 3
      ⟨8669, 8797, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_169 :
    b6rq_06b_odBoxOk 3
      ⟨8797, 8925, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_170 :
    b6rq_06b_odBoxOk 3
      ⟨8925, 9053, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_171 :
    b6rq_06b_odBoxOk 3
      ⟨9053, 9181, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_172 :
    b6rq_06b_odBoxOk 3
      ⟨9181, 9309, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_173 :
    b6rq_06b_odBoxOk 3
      ⟨9309, 9437, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_174 :
    b6rq_06b_odBoxOk 3
      ⟨9437, 9565, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_175 :
    b6rq_06b_odBoxOk 3
      ⟨9565, 9693, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_176 :
    b6rq_06b_odBoxOk 3
      ⟨9693, 9821, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_177 :
    b6rq_06b_odBoxOk 3
      ⟨9821, 9949, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_178 :
    b6rq_06b_odBoxOk 3
      ⟨9949, 10077, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_179 :
    b6rq_06b_odBoxOk 3
      ⟨10077, 10333, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_180 :
    b6rq_06b_odBoxOk 3
      ⟨10333, 10589, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_181 :
    b6rq_06b_odBoxOk 3
      ⟨10589, 10845, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_182 :
    b6rq_06b_odBoxOk 3
      ⟨10845, 11101, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_183 :
    b6rq_06b_odBoxOk 3
      ⟨11101, 11357, 1024, 38, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_184 :
    b6rq_06b_odBoxOk 3
      ⟨11357, 11613, 1024, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_185 :
    b6rq_06b_odBoxOk 3
      ⟨11613, 11869, 1024, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_186 :
    b6rq_06b_odBoxOk 3
      ⟨11869, 12125, 1024, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_187 :
    b6rq_06b_odBoxOk 3
      ⟨12125, 12381, 1024, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_188 :
    b6rq_06b_odBoxOk 3
      ⟨12381, 12637, 1024, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_189 :
    b6rq_06b_odBoxOk 3
      ⟨12637, 12893, 1024, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_190 :
    b6rq_06b_odBoxOk 3
      ⟨12893, 13149, 1024, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_191 :
    b6rq_06b_odBoxOk 3
      ⟨13149, 13405, 1024, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_192 :
    b6rq_06b_odBoxOk 3
      ⟨13405, 13661, 1024, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_193 :
    b6rq_06b_odBoxOk 3
      ⟨13661, 13917, 1024, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_194 :
    b6rq_06b_odBoxOk 3
      ⟨13917, 14429, 1024, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_195 :
    b6rq_06b_odBoxOk 3
      ⟨14429, 14941, 1024, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_196 :
    b6rq_06b_odBoxOk 3
      ⟨14941, 15453, 1024, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_197 :
    b6rq_06b_odBoxOk 3
      ⟨15453, 15965, 1024, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_198 :
    b6rq_06b_odBoxOk 3
      ⟨15965, 16477, 1024, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_199 :
    b6rq_06b_odBoxOk 3
      ⟨16477, 16989, 1024, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_200 :
    b6rq_06b_odBoxOk 3
      ⟨16989, 17501, 1024, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_201 :
    b6rq_06b_odBoxOk 3
      ⟨17501, 18013, 1024, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_202 :
    b6rq_06b_odBoxOk 3
      ⟨18013, 18525, 1024, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_203 :
    b6rq_06b_odBoxOk 3
      ⟨18525, 19037, 1024, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_204 :
    b6rq_06b_odBoxOk 3
      ⟨19037, 19549, 1024, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_205 :
    b6rq_06b_odBoxOk 3
      ⟨19549, 20061, 1024, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_206 :
    b6rq_06b_odBoxOk 3
      ⟨20061, 20573, 1024, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_207 :
    b6rq_06b_odBoxOk 3
      ⟨20573, 21085, 1024, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_208 :
    b6rq_06b_odBoxOk 3
      ⟨21085, 22109, 1024, 28, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_209 :
    b6rq_06b_odBoxOk 3
      ⟨22109, 23133, 1024, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_210 :
    b6rq_06b_odBoxOk 3
      ⟨23133, 24157, 1024, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_211 :
    b6rq_06b_odBoxOk 3
      ⟨24157, 25181, 1024, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_212 :
    b6rq_06b_odBoxOk 3
      ⟨25181, 26205, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_213 :
    b6rq_06b_odBoxOk 3
      ⟨26205, 27229, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_214 :
    b6rq_06b_odBoxOk 3
      ⟨27229, 28253, 1024, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_215 :
    b6rq_06b_odBoxOk 3
      ⟨28253, 29277, 1024, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_216 :
    b6rq_06b_odBoxOk 3
      ⟨29277, 30301, 1024, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_217 :
    b6rq_06b_odBoxOk 3
      ⟨30301, 31325, 1024, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_218 :
    b6rq_06b_odBoxOk 3
      ⟨31325, 32349, 1024, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_219 :
    b6rq_06b_odBoxOk 3
      ⟨32349, 33373, 1024, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_220 :
    b6rq_06b_odBoxOk 3
      ⟨33373, 34397, 1024, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_221 :
    b6rq_06b_odBoxOk 3
      ⟨34397, 35421, 1024, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_222 :
    b6rq_06b_odBoxOk 3
      ⟨35421, 36445, 1024, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_223 :
    b6rq_06b_odBoxOk 3
      ⟨36445, 38493, 1024, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_224 :
    b6rq_06b_odBoxOk 3
      ⟨38493, 40541, 1024, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_225 :
    b6rq_06b_odBoxOk 3
      ⟨40541, 42589, 1024, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_226 :
    b6rq_06b_odBoxOk 3
      ⟨42589, 44637, 1024, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_227 :
    b6rq_06b_odBoxOk 3
      ⟨44637, 46685, 1024, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_228 :
    b6rq_06b_odBoxOk 3
      ⟨46685, 49152, 1024, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06b_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rq_06b_pPos b6rq_06b_pNeg b6rq_06b_pPosCol b6rq_06b_pNegCol
      20701 20708 55840 55848 40000 3
      48 1
      4797 1024 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rq_06b_pPos b6rq_06b_pNeg b6rq_06b_pPosCol b6rq_06b_pNegCol
      20701 20708 55840 55848 40000 3
      48 1
      4 1 (b6rq_06b_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_59 <|
  hr
private theorem b6rq_06b_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rq_06b_pPos b6rq_06b_pNeg b6rq_06b_pPosCol b6rq_06b_pNegCol
      20701 20708 55840 55848 40000 3
      48 1
      6413 1024 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rq_06b_pPos b6rq_06b_pNeg b6rq_06b_pPosCol b6rq_06b_pNegCol
      20701 20708 55840 55848 40000 3
      48 1
      4797 1024 (b6rq_06b_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_119 <|
  hr
private theorem b6rq_06b_od3_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rq_06b_pPos b6rq_06b_pNeg b6rq_06b_pPosCol b6rq_06b_pNegCol
      20701 20708 55840 55848 40000 3
      48 1
      10333 1024 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rq_06b_pPos b6rq_06b_pNeg b6rq_06b_pPosCol b6rq_06b_pNegCol
      20701 20708 55840 55848 40000 3
      48 1
      6413 1024 (b6rq_06b_od3_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_179 <|
  hr
private theorem b6rq_06b_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rq_06b_pPos b6rq_06b_pNeg b6rq_06b_pPosCol b6rq_06b_pNegCol
      20701 20708 55840 55848 40000 3
      48 1
      10333 1024 b6rq_06b_od3_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06b_od3_228 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6rq_06b_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rq_06b_pPos b6rq_06b_pNeg b6rq_06b_pPosCol b6rq_06b_pNegCol
      20701 20708 55840 55848 40000 3
      48 1
      4 1 b6rq_06b_od3_boxes = true :=
  b6rq_06b_od3_ok_s0 <|
  b6rq_06b_od3_ok_s1 <|
  b6rq_06b_od3_ok_s2 <|
  b6rq_06b_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
