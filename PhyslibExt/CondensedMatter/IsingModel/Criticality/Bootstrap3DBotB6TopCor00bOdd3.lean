/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6TopCor00bCore

/-!
# Mixed Odd Chunk 3 for `[0.517044,0.517088]x[1.399938,1.4]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `b6tc_00b` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6tc_00b_od3_0 :
    b6tc_00b_odBoxOk 3
      ⟨512, 513, 128, 56, 17, 1, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_1 :
    b6tc_00b_odBoxOk 3
      ⟨513, 515, 128, 56, 18, 4, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_2 :
    b6tc_00b_odBoxOk 3
      ⟨515, 517, 128, 56, 16, 1, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_3 :
    b6tc_00b_odBoxOk 3
      ⟨517, 519, 128, 56, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_4 :
    b6tc_00b_odBoxOk 3
      ⟨519, 521, 128, 56, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_5 :
    b6tc_00b_odBoxOk 3
      ⟨521, 523, 128, 56, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_6 :
    b6tc_00b_odBoxOk 3
      ⟨523, 525, 128, 56, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_7 :
    b6tc_00b_odBoxOk 3
      ⟨525, 527, 128, 56, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_8 :
    b6tc_00b_odBoxOk 3
      ⟨527, 529, 128, 56, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_9 :
    b6tc_00b_odBoxOk 3
      ⟨529, 531, 128, 56, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_10 :
    b6tc_00b_odBoxOk 3
      ⟨531, 533, 128, 56, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_11 :
    b6tc_00b_odBoxOk 3
      ⟨533, 535, 128, 56, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_12 :
    b6tc_00b_odBoxOk 3
      ⟨535, 537, 128, 56, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_13 :
    b6tc_00b_odBoxOk 3
      ⟨537, 539, 128, 56, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_14 :
    b6tc_00b_odBoxOk 3
      ⟨539, 541, 128, 56, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_15 :
    b6tc_00b_odBoxOk 3
      ⟨541, 543, 128, 56, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_16 :
    b6tc_00b_odBoxOk 3
      ⟨543, 545, 128, 56, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_17 :
    b6tc_00b_odBoxOk 3
      ⟨545, 547, 128, 56, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_18 :
    b6tc_00b_odBoxOk 3
      ⟨547, 549, 128, 56, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_19 :
    b6tc_00b_odBoxOk 3
      ⟨549, 551, 128, 56, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_20 :
    b6tc_00b_odBoxOk 3
      ⟨551, 553, 128, 56, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_21 :
    b6tc_00b_odBoxOk 3
      ⟨553, 555, 128, 56, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_22 :
    b6tc_00b_odBoxOk 3
      ⟨555, 557, 128, 56, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_23 :
    b6tc_00b_odBoxOk 3
      ⟨557, 559, 128, 56, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_24 :
    b6tc_00b_odBoxOk 3
      ⟨559, 561, 128, 56, 16, 1, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_25 :
    b6tc_00b_odBoxOk 3
      ⟨561, 563, 128, 56, 16, 1, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_26 :
    b6tc_00b_odBoxOk 3
      ⟨563, 565, 128, 56, 17, 1, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_27 :
    b6tc_00b_odBoxOk 3
      ⟨565, 567, 128, 56, 17, 1, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_28 :
    b6tc_00b_odBoxOk 3
      ⟨567, 569, 128, 56, 18, 4, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_29 :
    b6tc_00b_odBoxOk 3
      ⟨569, 570, 128, 56, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_30 :
    b6tc_00b_odBoxOk 3
      ⟨570, 571, 128, 56, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_31 :
    b6tc_00b_odBoxOk 3
      ⟨571, 572, 128, 56, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_32 :
    b6tc_00b_odBoxOk 3
      ⟨572, 573, 128, 56, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_33 :
    b6tc_00b_odBoxOk 3
      ⟨573, 574, 128, 56, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_34 :
    b6tc_00b_odBoxOk 3
      ⟨574, 575, 128, 56, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_35 :
    b6tc_00b_odBoxOk 3
      ⟨575, 576, 128, 56, 16, 1, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_36 :
    b6tc_00b_odBoxOk 3
      ⟨4608, 4609, 1024, 62, 20, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_37 :
    b6tc_00b_odBoxOk 3
      ⟨4609, 4610, 1024, 62, 20, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_38 :
    b6tc_00b_odBoxOk 3
      ⟨4610, 4611, 1024, 62, 20, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_39 :
    b6tc_00b_odBoxOk 3
      ⟨4611, 4612, 1024, 62, 20, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_40 :
    b6tc_00b_odBoxOk 3
      ⟨4612, 4613, 1024, 62, 20, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_41 :
    b6tc_00b_odBoxOk 3
      ⟨4613, 4614, 1024, 62, 20, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_42 :
    b6tc_00b_odBoxOk 3
      ⟨4614, 4615, 1024, 62, 20, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_43 :
    b6tc_00b_odBoxOk 3
      ⟨4615, 4616, 1024, 62, 20, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_44 :
    b6tc_00b_odBoxOk 3
      ⟨4616, 4617, 1024, 62, 20, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_45 :
    b6tc_00b_odBoxOk 3
      ⟨4617, 4618, 1024, 62, 20, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_46 :
    b6tc_00b_odBoxOk 3
      ⟨4618, 4619, 1024, 62, 20, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_47 :
    b6tc_00b_odBoxOk 3
      ⟨4619, 4620, 1024, 62, 20, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_48 :
    b6tc_00b_odBoxOk 3
      ⟨4620, 4621, 1024, 62, 20, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_49 :
    b6tc_00b_odBoxOk 3
      ⟨4621, 4622, 1024, 62, 20, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_50 :
    b6tc_00b_odBoxOk 3
      ⟨4622, 4623, 1024, 62, 20, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_51 :
    b6tc_00b_odBoxOk 3
      ⟨4623, 4624, 1024, 62, 20, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_52 :
    b6tc_00b_odBoxOk 3
      ⟨4624, 4625, 1024, 62, 20, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_53 :
    b6tc_00b_odBoxOk 3
      ⟨4625, 4626, 1024, 62, 20, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_54 :
    b6tc_00b_odBoxOk 3
      ⟨4626, 4627, 1024, 62, 20, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_55 :
    b6tc_00b_odBoxOk 3
      ⟨4627, 4628, 1024, 62, 20, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_56 :
    b6tc_00b_odBoxOk 3
      ⟨4628, 4629, 1024, 62, 20, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_57 :
    b6tc_00b_odBoxOk 3
      ⟨4629, 4630, 1024, 62, 20, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_58 :
    b6tc_00b_odBoxOk 3
      ⟨4630, 4631, 1024, 62, 20, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_59 :
    b6tc_00b_odBoxOk 3
      ⟨4631, 4632, 1024, 62, 20, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_60 :
    b6tc_00b_odBoxOk 3
      ⟨4632, 4633, 1024, 62, 20, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_61 :
    b6tc_00b_odBoxOk 3
      ⟨4633, 4634, 1024, 62, 20, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_62 :
    b6tc_00b_odBoxOk 3
      ⟨4634, 4635, 1024, 62, 20, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_63 :
    b6tc_00b_odBoxOk 3
      ⟨4635, 4636, 1024, 62, 20, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_64 :
    b6tc_00b_odBoxOk 3
      ⟨4636, 4637, 1024, 62, 20, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_65 :
    b6tc_00b_odBoxOk 3
      ⟨4637, 4638, 1024, 62, 21, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_66 :
    b6tc_00b_odBoxOk 3
      ⟨4638, 4639, 1024, 62, 21, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_67 :
    b6tc_00b_odBoxOk 3
      ⟨4639, 4640, 1024, 62, 21, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_68 :
    b6tc_00b_odBoxOk 3
      ⟨4640, 4641, 1024, 62, 21, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_69 :
    b6tc_00b_odBoxOk 3
      ⟨4641, 4642, 1024, 62, 21, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_70 :
    b6tc_00b_odBoxOk 3
      ⟨4642, 4643, 1024, 62, 21, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_71 :
    b6tc_00b_odBoxOk 3
      ⟨4643, 4644, 1024, 62, 21, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_72 :
    b6tc_00b_odBoxOk 3
      ⟨4644, 4645, 1024, 62, 21, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_73 :
    b6tc_00b_odBoxOk 3
      ⟨4645, 4646, 1024, 62, 21, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_74 :
    b6tc_00b_odBoxOk 3
      ⟨4646, 4647, 1024, 62, 21, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_75 :
    b6tc_00b_odBoxOk 3
      ⟨4647, 4648, 1024, 62, 21, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_76 :
    b6tc_00b_odBoxOk 3
      ⟨4648, 4649, 1024, 62, 21, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_77 :
    b6tc_00b_odBoxOk 3
      ⟨4649, 4650, 1024, 62, 21, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_78 :
    b6tc_00b_odBoxOk 3
      ⟨4650, 4651, 1024, 62, 21, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_79 :
    b6tc_00b_odBoxOk 3
      ⟨4651, 4652, 1024, 62, 21, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_80 :
    b6tc_00b_odBoxOk 3
      ⟨4652, 4653, 1024, 62, 21, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_81 :
    b6tc_00b_odBoxOk 3
      ⟨4653, 4654, 1024, 62, 21, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_82 :
    b6tc_00b_odBoxOk 3
      ⟨4654, 4655, 1024, 62, 21, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_83 :
    b6tc_00b_odBoxOk 3
      ⟨4655, 4656, 1024, 62, 21, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_84 :
    b6tc_00b_odBoxOk 3
      ⟨4656, 4657, 1024, 62, 21, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_85 :
    b6tc_00b_odBoxOk 3
      ⟨4657, 4658, 1024, 62, 21, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_86 :
    b6tc_00b_odBoxOk 3
      ⟨4658, 4659, 1024, 62, 21, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_87 :
    b6tc_00b_odBoxOk 3
      ⟨4659, 4660, 1024, 62, 21, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_88 :
    b6tc_00b_odBoxOk 3
      ⟨4660, 4661, 1024, 62, 21, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_89 :
    b6tc_00b_odBoxOk 3
      ⟨4661, 4662, 1024, 62, 21, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_90 :
    b6tc_00b_odBoxOk 3
      ⟨4662, 4663, 1024, 62, 21, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_91 :
    b6tc_00b_odBoxOk 3
      ⟨4663, 4664, 1024, 62, 21, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_92 :
    b6tc_00b_odBoxOk 3
      ⟨4664, 4665, 1024, 62, 21, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_93 :
    b6tc_00b_odBoxOk 3
      ⟨4665, 4666, 1024, 62, 21, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_94 :
    b6tc_00b_odBoxOk 3
      ⟨4666, 4667, 1024, 62, 21, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_95 :
    b6tc_00b_odBoxOk 3
      ⟨4667, 4668, 1024, 62, 21, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_96 :
    b6tc_00b_odBoxOk 3
      ⟨4668, 4669, 1024, 62, 21, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_97 :
    b6tc_00b_odBoxOk 3
      ⟨4669, 4670, 1024, 62, 21, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_98 :
    b6tc_00b_odBoxOk 3
      ⟨4670, 4671, 1024, 62, 21, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_99 :
    b6tc_00b_odBoxOk 3
      ⟨4671, 4672, 1024, 62, 21, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_100 :
    b6tc_00b_odBoxOk 3
      ⟨4672, 4673, 1024, 62, 21, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_101 :
    b6tc_00b_odBoxOk 3
      ⟨4673, 4674, 1024, 62, 21, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_102 :
    b6tc_00b_odBoxOk 3
      ⟨4674, 4675, 1024, 62, 21, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_103 :
    b6tc_00b_odBoxOk 3
      ⟨4675, 4676, 1024, 62, 21, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_104 :
    b6tc_00b_odBoxOk 3
      ⟨4676, 4677, 1024, 62, 21, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_105 :
    b6tc_00b_odBoxOk 3
      ⟨4677, 4678, 1024, 62, 22, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_106 :
    b6tc_00b_odBoxOk 3
      ⟨4678, 4679, 1024, 62, 22, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_107 :
    b6tc_00b_odBoxOk 3
      ⟨4679, 4680, 1024, 62, 22, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_108 :
    b6tc_00b_odBoxOk 3
      ⟨4680, 4681, 1024, 62, 22, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_109 :
    b6tc_00b_odBoxOk 3
      ⟨4681, 4682, 1024, 62, 22, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_110 :
    b6tc_00b_odBoxOk 3
      ⟨4682, 4683, 1024, 62, 22, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_111 :
    b6tc_00b_odBoxOk 3
      ⟨4683, 4684, 1024, 62, 22, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_112 :
    b6tc_00b_odBoxOk 3
      ⟨4684, 4685, 1024, 62, 22, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_113 :
    b6tc_00b_odBoxOk 3
      ⟨4685, 4686, 1024, 62, 22, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_114 :
    b6tc_00b_odBoxOk 3
      ⟨4686, 4687, 1024, 62, 22, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_115 :
    b6tc_00b_odBoxOk 3
      ⟨4687, 4688, 1024, 62, 22, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_116 :
    b6tc_00b_odBoxOk 3
      ⟨4688, 4689, 1024, 62, 22, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_117 :
    b6tc_00b_odBoxOk 3
      ⟨4689, 4690, 1024, 62, 22, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_118 :
    b6tc_00b_odBoxOk 3
      ⟨4690, 4691, 1024, 62, 22, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_119 :
    b6tc_00b_odBoxOk 3
      ⟨4691, 4692, 1024, 62, 22, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_120 :
    b6tc_00b_odBoxOk 3
      ⟨4692, 4693, 1024, 62, 22, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_121 :
    b6tc_00b_odBoxOk 3
      ⟨4693, 4694, 1024, 62, 22, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_122 :
    b6tc_00b_odBoxOk 3
      ⟨4694, 4695, 1024, 62, 22, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_123 :
    b6tc_00b_odBoxOk 3
      ⟨4695, 4696, 1024, 62, 22, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_124 :
    b6tc_00b_odBoxOk 3
      ⟨4696, 4697, 1024, 62, 22, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_125 :
    b6tc_00b_odBoxOk 3
      ⟨4697, 4698, 1024, 62, 22, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_126 :
    b6tc_00b_odBoxOk 3
      ⟨4698, 4699, 1024, 62, 22, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_127 :
    b6tc_00b_odBoxOk 3
      ⟨4699, 4700, 1024, 62, 22, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_128 :
    b6tc_00b_odBoxOk 3
      ⟨4700, 4701, 1024, 62, 22, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_129 :
    b6tc_00b_odBoxOk 3
      ⟨4701, 4702, 1024, 62, 22, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_130 :
    b6tc_00b_odBoxOk 3
      ⟨4702, 4703, 1024, 62, 22, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_131 :
    b6tc_00b_odBoxOk 3
      ⟨4703, 4704, 1024, 62, 22, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_132 :
    b6tc_00b_odBoxOk 3
      ⟨4704, 4705, 1024, 62, 22, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_133 :
    b6tc_00b_odBoxOk 3
      ⟨4705, 4706, 1024, 62, 22, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_134 :
    b6tc_00b_odBoxOk 3
      ⟨4706, 4707, 1024, 62, 22, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_135 :
    b6tc_00b_odBoxOk 3
      ⟨4707, 4708, 1024, 62, 22, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_136 :
    b6tc_00b_odBoxOk 3
      ⟨4708, 4709, 1024, 62, 22, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_137 :
    b6tc_00b_odBoxOk 3
      ⟨4709, 4710, 1024, 62, 22, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_138 :
    b6tc_00b_odBoxOk 3
      ⟨4710, 4711, 1024, 62, 22, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_139 :
    b6tc_00b_odBoxOk 3
      ⟨4711, 4712, 1024, 62, 22, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_140 :
    b6tc_00b_odBoxOk 3
      ⟨4712, 4713, 1024, 62, 22, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_141 :
    b6tc_00b_odBoxOk 3
      ⟨4713, 4714, 1024, 62, 22, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_142 :
    b6tc_00b_odBoxOk 3
      ⟨4714, 4715, 1024, 62, 22, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_143 :
    b6tc_00b_odBoxOk 3
      ⟨4715, 4716, 1024, 62, 22, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_144 :
    b6tc_00b_odBoxOk 3
      ⟨4716, 4717, 1024, 62, 22, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_145 :
    b6tc_00b_odBoxOk 3
      ⟨4717, 4718, 1024, 62, 22, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_146 :
    b6tc_00b_odBoxOk 3
      ⟨4718, 4719, 1024, 62, 22, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_147 :
    b6tc_00b_odBoxOk 3
      ⟨4719, 4720, 1024, 62, 22, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_148 :
    b6tc_00b_odBoxOk 3
      ⟨4720, 4721, 1024, 62, 22, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_149 :
    b6tc_00b_odBoxOk 3
      ⟨4721, 4722, 1024, 62, 22, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_150 :
    b6tc_00b_odBoxOk 3
      ⟨4722, 4723, 1024, 62, 22, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_151 :
    b6tc_00b_odBoxOk 3
      ⟨4723, 4724, 1024, 62, 22, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_152 :
    b6tc_00b_odBoxOk 3
      ⟨4724, 4725, 1024, 62, 22, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_153 :
    b6tc_00b_odBoxOk 3
      ⟨4725, 4726, 1024, 62, 22, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_154 :
    b6tc_00b_odBoxOk 3
      ⟨4726, 4727, 1024, 62, 22, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_155 :
    b6tc_00b_odBoxOk 3
      ⟨4727, 4728, 1024, 62, 22, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_156 :
    b6tc_00b_odBoxOk 3
      ⟨4728, 4729, 1024, 62, 22, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_157 :
    b6tc_00b_odBoxOk 3
      ⟨4729, 4730, 1024, 62, 22, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_158 :
    b6tc_00b_odBoxOk 3
      ⟨4730, 4731, 1024, 62, 22, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_159 :
    b6tc_00b_odBoxOk 3
      ⟨4731, 4732, 1024, 62, 22, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_160 :
    b6tc_00b_odBoxOk 3
      ⟨4732, 4733, 1024, 62, 22, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_161 :
    b6tc_00b_odBoxOk 3
      ⟨4733, 4734, 1024, 62, 22, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_162 :
    b6tc_00b_odBoxOk 3
      ⟨4734, 4735, 1024, 62, 22, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_163 :
    b6tc_00b_odBoxOk 3
      ⟨4735, 4736, 1024, 62, 22, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_164 :
    b6tc_00b_odBoxOk 3
      ⟨4736, 4737, 1024, 62, 22, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_165 :
    b6tc_00b_odBoxOk 3
      ⟨4737, 4738, 1024, 62, 22, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_166 :
    b6tc_00b_odBoxOk 3
      ⟨4738, 4739, 1024, 62, 22, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_167 :
    b6tc_00b_odBoxOk 3
      ⟨4739, 4740, 1024, 62, 22, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_168 :
    b6tc_00b_odBoxOk 3
      ⟨4740, 4741, 1024, 62, 22, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_169 :
    b6tc_00b_odBoxOk 3
      ⟨4741, 4742, 1024, 62, 22, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_170 :
    b6tc_00b_odBoxOk 3
      ⟨4742, 4743, 1024, 62, 22, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_171 :
    b6tc_00b_odBoxOk 3
      ⟨4743, 4744, 1024, 62, 22, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_172 :
    b6tc_00b_odBoxOk 3
      ⟨4744, 4745, 1024, 62, 22, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_173 :
    b6tc_00b_odBoxOk 3
      ⟨4745, 4746, 1024, 62, 22, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_174 :
    b6tc_00b_odBoxOk 3
      ⟨4746, 4747, 1024, 62, 22, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_175 :
    b6tc_00b_odBoxOk 3
      ⟨4747, 4748, 1024, 62, 22, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_176 :
    b6tc_00b_odBoxOk 3
      ⟨4748, 4749, 1024, 62, 22, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_177 :
    b6tc_00b_odBoxOk 3
      ⟨4749, 4750, 1024, 62, 22, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_178 :
    b6tc_00b_odBoxOk 3
      ⟨4750, 4751, 1024, 62, 22, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_179 :
    b6tc_00b_odBoxOk 3
      ⟨4751, 4752, 1024, 62, 22, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_180 :
    b6tc_00b_odBoxOk 3
      ⟨4752, 4753, 1024, 62, 22, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_181 :
    b6tc_00b_odBoxOk 3
      ⟨4753, 4754, 1024, 62, 22, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_182 :
    b6tc_00b_odBoxOk 3
      ⟨4754, 4755, 1024, 62, 22, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_183 :
    b6tc_00b_odBoxOk 3
      ⟨4755, 4756, 1024, 62, 21, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_184 :
    b6tc_00b_odBoxOk 3
      ⟨4756, 4757, 1024, 62, 21, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_185 :
    b6tc_00b_odBoxOk 3
      ⟨4757, 4758, 1024, 62, 21, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_186 :
    b6tc_00b_odBoxOk 3
      ⟨4758, 4759, 1024, 62, 21, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_187 :
    b6tc_00b_odBoxOk 3
      ⟨4759, 4760, 1024, 62, 21, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_188 :
    b6tc_00b_odBoxOk 3
      ⟨4760, 4761, 1024, 62, 21, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_189 :
    b6tc_00b_odBoxOk 3
      ⟨4761, 4762, 1024, 62, 21, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_190 :
    b6tc_00b_odBoxOk 3
      ⟨4762, 4763, 1024, 62, 21, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_191 :
    b6tc_00b_odBoxOk 3
      ⟨4763, 4764, 1024, 62, 21, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_192 :
    b6tc_00b_odBoxOk 3
      ⟨4764, 4765, 1024, 62, 21, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_193 :
    b6tc_00b_odBoxOk 3
      ⟨4765, 4766, 1024, 62, 21, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_194 :
    b6tc_00b_odBoxOk 3
      ⟨4766, 4767, 1024, 62, 21, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_195 :
    b6tc_00b_odBoxOk 3
      ⟨4767, 4768, 1024, 62, 21, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_196 :
    b6tc_00b_odBoxOk 3
      ⟨4768, 4769, 1024, 62, 21, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_197 :
    b6tc_00b_odBoxOk 3
      ⟨4769, 4770, 1024, 62, 21, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_198 :
    b6tc_00b_odBoxOk 3
      ⟨4770, 4771, 1024, 62, 21, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_199 :
    b6tc_00b_odBoxOk 3
      ⟨4771, 4772, 1024, 62, 21, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_200 :
    b6tc_00b_odBoxOk 3
      ⟨4772, 4773, 1024, 62, 21, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_201 :
    b6tc_00b_odBoxOk 3
      ⟨4773, 4774, 1024, 62, 21, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_202 :
    b6tc_00b_odBoxOk 3
      ⟨4774, 4775, 1024, 62, 21, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_203 :
    b6tc_00b_odBoxOk 3
      ⟨4775, 4776, 1024, 62, 21, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_204 :
    b6tc_00b_odBoxOk 3
      ⟨4776, 4777, 1024, 62, 21, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_205 :
    b6tc_00b_odBoxOk 3
      ⟨4777, 4778, 1024, 62, 21, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_206 :
    b6tc_00b_odBoxOk 3
      ⟨4778, 4779, 1024, 62, 21, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_207 :
    b6tc_00b_odBoxOk 3
      ⟨4779, 4780, 1024, 62, 21, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_208 :
    b6tc_00b_odBoxOk 3
      ⟨4780, 4781, 1024, 62, 21, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_209 :
    b6tc_00b_odBoxOk 3
      ⟨4781, 4782, 1024, 62, 21, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_210 :
    b6tc_00b_odBoxOk 3
      ⟨4782, 4783, 1024, 62, 21, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_211 :
    b6tc_00b_odBoxOk 3
      ⟨4783, 4784, 1024, 62, 21, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_212 :
    b6tc_00b_odBoxOk 3
      ⟨4784, 4785, 1024, 62, 21, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_213 :
    b6tc_00b_odBoxOk 3
      ⟨4785, 4786, 1024, 62, 21, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_214 :
    b6tc_00b_odBoxOk 3
      ⟨4786, 4787, 1024, 62, 21, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_215 :
    b6tc_00b_odBoxOk 3
      ⟨4787, 4788, 1024, 62, 21, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_216 :
    b6tc_00b_odBoxOk 3
      ⟨4788, 4789, 1024, 62, 21, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_217 :
    b6tc_00b_odBoxOk 3
      ⟨4789, 4790, 1024, 62, 21, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_218 :
    b6tc_00b_odBoxOk 3
      ⟨4790, 4791, 1024, 62, 20, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_219 :
    b6tc_00b_odBoxOk 3
      ⟨4791, 4792, 1024, 62, 20, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_220 :
    b6tc_00b_odBoxOk 3
      ⟨4792, 4793, 1024, 62, 20, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_221 :
    b6tc_00b_odBoxOk 3
      ⟨4793, 4794, 1024, 62, 20, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_222 :
    b6tc_00b_odBoxOk 3
      ⟨4794, 4795, 1024, 62, 20, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_223 :
    b6tc_00b_odBoxOk 3
      ⟨4795, 4796, 1024, 62, 20, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_224 :
    b6tc_00b_odBoxOk 3
      ⟨4796, 4797, 1024, 62, 20, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_225 :
    b6tc_00b_odBoxOk 3
      ⟨4797, 4798, 1024, 62, 20, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_226 :
    b6tc_00b_odBoxOk 3
      ⟨4798, 4799, 1024, 62, 20, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_227 :
    b6tc_00b_odBoxOk 3
      ⟨4799, 4800, 1024, 62, 20, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_228 :
    b6tc_00b_odBoxOk 3
      ⟨4800, 4801, 1024, 62, 20, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_229 :
    b6tc_00b_odBoxOk 3
      ⟨4801, 4802, 1024, 62, 20, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_230 :
    b6tc_00b_odBoxOk 3
      ⟨4802, 4803, 1024, 62, 20, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_231 :
    b6tc_00b_odBoxOk 3
      ⟨4803, 4804, 1024, 62, 20, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_232 :
    b6tc_00b_odBoxOk 3
      ⟨4804, 4805, 1024, 62, 20, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_233 :
    b6tc_00b_odBoxOk 3
      ⟨4805, 4807, 1024, 62, 24, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_234 :
    b6tc_00b_odBoxOk 3
      ⟨4807, 4809, 1024, 62, 23, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_235 :
    b6tc_00b_odBoxOk 3
      ⟨4809, 4811, 1024, 62, 23, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_236 :
    b6tc_00b_odBoxOk 3
      ⟨4811, 4813, 1024, 62, 23, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_237 :
    b6tc_00b_odBoxOk 3
      ⟨4813, 4815, 1024, 62, 22, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_238 :
    b6tc_00b_odBoxOk 3
      ⟨4815, 4817, 1024, 62, 22, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_239 :
    b6tc_00b_odBoxOk 3
      ⟨4817, 4819, 1024, 62, 22, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_240 :
    b6tc_00b_odBoxOk 3
      ⟨4819, 4821, 1024, 62, 22, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_241 :
    b6tc_00b_odBoxOk 3
      ⟨4821, 4823, 1024, 62, 22, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_242 :
    b6tc_00b_odBoxOk 3
      ⟨4823, 4825, 1024, 62, 22, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_243 :
    b6tc_00b_odBoxOk 3
      ⟨4825, 4827, 1024, 62, 21, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_244 :
    b6tc_00b_odBoxOk 3
      ⟨4827, 4829, 1024, 62, 21, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_245 :
    b6tc_00b_odBoxOk 3
      ⟨4829, 4831, 1024, 62, 21, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_246 :
    b6tc_00b_odBoxOk 3
      ⟨4831, 4833, 1024, 62, 21, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_247 :
    b6tc_00b_odBoxOk 3
      ⟨4833, 4835, 1024, 62, 21, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_248 :
    b6tc_00b_odBoxOk 3
      ⟨4835, 4837, 1024, 62, 21, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_249 :
    b6tc_00b_odBoxOk 3
      ⟨4837, 4839, 1024, 62, 21, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_250 :
    b6tc_00b_odBoxOk 3
      ⟨4839, 4841, 1024, 62, 21, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_251 :
    b6tc_00b_odBoxOk 3
      ⟨4841, 4843, 1024, 62, 21, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_252 :
    b6tc_00b_odBoxOk 3
      ⟨4843, 4845, 1024, 62, 21, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_253 :
    b6tc_00b_odBoxOk 3
      ⟨4845, 4847, 1024, 62, 21, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_254 :
    b6tc_00b_odBoxOk 3
      ⟨4847, 4849, 1024, 62, 21, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_255 :
    b6tc_00b_odBoxOk 3
      ⟨4849, 4851, 1024, 62, 20, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_256 :
    b6tc_00b_odBoxOk 3
      ⟨4851, 4853, 1024, 62, 20, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_257 :
    b6tc_00b_odBoxOk 3
      ⟨4853, 4855, 1024, 62, 20, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_258 :
    b6tc_00b_odBoxOk 3
      ⟨4855, 4857, 1024, 62, 20, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_259 :
    b6tc_00b_odBoxOk 3
      ⟨4857, 4859, 1024, 62, 20, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_260 :
    b6tc_00b_odBoxOk 3
      ⟨4859, 4861, 1024, 62, 20, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_261 :
    b6tc_00b_odBoxOk 3
      ⟨4861, 4863, 1024, 62, 20, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_262 :
    b6tc_00b_odBoxOk 3
      ⟨4863, 4865, 1024, 62, 20, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_263 :
    b6tc_00b_odBoxOk 3
      ⟨4865, 4867, 1024, 62, 20, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_264 :
    b6tc_00b_odBoxOk 3
      ⟨4867, 4869, 1024, 62, 20, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_265 :
    b6tc_00b_odBoxOk 3
      ⟨4869, 4871, 1024, 62, 20, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_266 :
    b6tc_00b_odBoxOk 3
      ⟨4871, 4873, 1024, 62, 20, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_267 :
    b6tc_00b_odBoxOk 3
      ⟨4873, 4875, 1024, 62, 20, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_268 :
    b6tc_00b_odBoxOk 3
      ⟨4875, 4877, 1024, 62, 20, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_269 :
    b6tc_00b_odBoxOk 3
      ⟨4877, 4879, 1024, 62, 20, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_270 :
    b6tc_00b_odBoxOk 3
      ⟨4879, 4881, 1024, 62, 20, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_271 :
    b6tc_00b_odBoxOk 3
      ⟨4881, 4883, 1024, 62, 20, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_272 :
    b6tc_00b_odBoxOk 3
      ⟨4883, 4885, 1024, 62, 20, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_273 :
    b6tc_00b_odBoxOk 3
      ⟨4885, 4887, 1024, 62, 20, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_274 :
    b6tc_00b_odBoxOk 3
      ⟨4887, 4889, 1024, 62, 20, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_275 :
    b6tc_00b_odBoxOk 3
      ⟨4889, 4891, 1024, 62, 20, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_276 :
    b6tc_00b_odBoxOk 3
      ⟨4891, 4893, 1024, 62, 20, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_277 :
    b6tc_00b_odBoxOk 3
      ⟨4893, 4895, 1024, 62, 19, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_278 :
    b6tc_00b_odBoxOk 3
      ⟨4895, 4897, 1024, 62, 19, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_279 :
    b6tc_00b_odBoxOk 3
      ⟨4897, 4899, 1024, 62, 19, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_280 :
    b6tc_00b_odBoxOk 3
      ⟨4899, 4901, 1024, 62, 19, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_281 :
    b6tc_00b_odBoxOk 3
      ⟨4901, 4903, 1024, 62, 19, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_282 :
    b6tc_00b_odBoxOk 3
      ⟨4903, 4905, 1024, 62, 19, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_283 :
    b6tc_00b_odBoxOk 3
      ⟨4905, 4907, 1024, 62, 19, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_284 :
    b6tc_00b_odBoxOk 3
      ⟨4907, 4909, 1024, 62, 19, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_285 :
    b6tc_00b_odBoxOk 3
      ⟨4909, 4911, 1024, 62, 19, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_286 :
    b6tc_00b_odBoxOk 3
      ⟨4911, 4913, 1024, 62, 19, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_287 :
    b6tc_00b_odBoxOk 3
      ⟨4913, 4915, 1024, 62, 19, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_288 :
    b6tc_00b_odBoxOk 3
      ⟨4915, 4917, 1024, 62, 19, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_289 :
    b6tc_00b_odBoxOk 3
      ⟨4917, 4919, 1024, 62, 19, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_290 :
    b6tc_00b_odBoxOk 3
      ⟨4919, 4921, 1024, 62, 19, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_291 :
    b6tc_00b_odBoxOk 3
      ⟨4921, 4923, 1024, 62, 19, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_292 :
    b6tc_00b_odBoxOk 3
      ⟨4923, 4925, 1024, 62, 19, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_293 :
    b6tc_00b_odBoxOk 3
      ⟨4925, 4927, 1024, 62, 19, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_294 :
    b6tc_00b_odBoxOk 3
      ⟨4927, 4929, 1024, 62, 19, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_295 :
    b6tc_00b_odBoxOk 3
      ⟨4929, 4931, 1024, 62, 19, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_296 :
    b6tc_00b_odBoxOk 3
      ⟨4931, 4933, 1024, 62, 19, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_297 :
    b6tc_00b_odBoxOk 3
      ⟨4933, 4935, 1024, 62, 19, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_298 :
    b6tc_00b_odBoxOk 3
      ⟨4935, 4937, 1024, 62, 19, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_299 :
    b6tc_00b_odBoxOk 3
      ⟨4937, 4939, 1024, 62, 19, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_300 :
    b6tc_00b_odBoxOk 3
      ⟨4939, 4941, 1024, 62, 19, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_301 :
    b6tc_00b_odBoxOk 3
      ⟨4941, 4943, 1024, 62, 19, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_302 :
    b6tc_00b_odBoxOk 3
      ⟨4943, 4945, 1024, 62, 19, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_303 :
    b6tc_00b_odBoxOk 3
      ⟨4945, 4947, 1024, 62, 19, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_304 :
    b6tc_00b_odBoxOk 3
      ⟨4947, 4949, 1024, 62, 19, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_305 :
    b6tc_00b_odBoxOk 3
      ⟨4949, 4951, 1024, 62, 19, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_306 :
    b6tc_00b_odBoxOk 3
      ⟨4951, 4953, 1024, 62, 19, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_307 :
    b6tc_00b_odBoxOk 3
      ⟨4953, 4955, 1024, 62, 19, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_308 :
    b6tc_00b_odBoxOk 3
      ⟨4955, 4957, 1024, 62, 19, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_309 :
    b6tc_00b_odBoxOk 3
      ⟨4957, 4959, 1024, 62, 19, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_310 :
    b6tc_00b_odBoxOk 3
      ⟨4959, 4961, 1024, 62, 19, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_311 :
    b6tc_00b_odBoxOk 3
      ⟨4961, 4965, 1024, 62, 22, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_312 :
    b6tc_00b_odBoxOk 3
      ⟨4965, 4973, 1024, 56, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_313 :
    b6tc_00b_odBoxOk 3
      ⟨4973, 4981, 1024, 56, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_314 :
    b6tc_00b_odBoxOk 3
      ⟨4981, 4989, 1024, 56, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_315 :
    b6tc_00b_odBoxOk 3
      ⟨4989, 4997, 1024, 56, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_316 :
    b6tc_00b_odBoxOk 3
      ⟨4997, 5005, 1024, 56, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_317 :
    b6tc_00b_odBoxOk 3
      ⟨5005, 5013, 1024, 56, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_318 :
    b6tc_00b_odBoxOk 3
      ⟨5013, 5021, 1024, 56, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_319 :
    b6tc_00b_odBoxOk 3
      ⟨5021, 5029, 1024, 56, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_320 :
    b6tc_00b_odBoxOk 3
      ⟨5029, 5037, 1024, 56, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_321 :
    b6tc_00b_odBoxOk 3
      ⟨5037, 5045, 1024, 56, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_322 :
    b6tc_00b_odBoxOk 3
      ⟨5045, 5053, 1024, 56, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_323 :
    b6tc_00b_odBoxOk 3
      ⟨5053, 5061, 1024, 56, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_324 :
    b6tc_00b_odBoxOk 3
      ⟨5061, 5069, 1024, 56, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_325 :
    b6tc_00b_odBoxOk 3
      ⟨5069, 5085, 1024, 56, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_326 :
    b6tc_00b_odBoxOk 3
      ⟨5085, 5101, 1024, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_327 :
    b6tc_00b_odBoxOk 3
      ⟨5101, 5117, 1024, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_328 :
    b6tc_00b_odBoxOk 3
      ⟨5117, 5133, 1024, 56, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_329 :
    b6tc_00b_odBoxOk 3
      ⟨5133, 5149, 1024, 55, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_330 :
    b6tc_00b_odBoxOk 3
      ⟨5149, 5165, 1024, 55, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_331 :
    b6tc_00b_odBoxOk 3
      ⟨5165, 5181, 1024, 55, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_332 :
    b6tc_00b_odBoxOk 3
      ⟨5181, 5197, 1024, 55, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_333 :
    b6tc_00b_odBoxOk 3
      ⟨5197, 5213, 1024, 55, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_334 :
    b6tc_00b_odBoxOk 3
      ⟨5213, 5229, 1024, 55, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_335 :
    b6tc_00b_odBoxOk 3
      ⟨5229, 5245, 1024, 55, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_336 :
    b6tc_00b_odBoxOk 3
      ⟨5245, 5261, 1024, 55, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_337 :
    b6tc_00b_odBoxOk 3
      ⟨5261, 5277, 1024, 55, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_338 :
    b6tc_00b_odBoxOk 3
      ⟨5277, 5293, 1024, 55, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_339 :
    b6tc_00b_odBoxOk 3
      ⟨5293, 5309, 1024, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_340 :
    b6tc_00b_odBoxOk 3
      ⟨5309, 5325, 1024, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_341 :
    b6tc_00b_odBoxOk 3
      ⟨5325, 5341, 1024, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_342 :
    b6tc_00b_odBoxOk 3
      ⟨5341, 5357, 1024, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_343 :
    b6tc_00b_odBoxOk 3
      ⟨5357, 5373, 1024, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_344 :
    b6tc_00b_odBoxOk 3
      ⟨5373, 5389, 1024, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_345 :
    b6tc_00b_odBoxOk 3
      ⟨5389, 5405, 1024, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_346 :
    b6tc_00b_odBoxOk 3
      ⟨5405, 5421, 1024, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_347 :
    b6tc_00b_odBoxOk 3
      ⟨5421, 5437, 1024, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_348 :
    b6tc_00b_odBoxOk 3
      ⟨5437, 5453, 1024, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_349 :
    b6tc_00b_odBoxOk 3
      ⟨5453, 5469, 1024, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_350 :
    b6tc_00b_odBoxOk 3
      ⟨5469, 5485, 1024, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_351 :
    b6tc_00b_odBoxOk 3
      ⟨5485, 5501, 1024, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_352 :
    b6tc_00b_odBoxOk 3
      ⟨5501, 5517, 1024, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_353 :
    b6tc_00b_odBoxOk 3
      ⟨5517, 5533, 1024, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_354 :
    b6tc_00b_odBoxOk 3
      ⟨5533, 5549, 1024, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_355 :
    b6tc_00b_odBoxOk 3
      ⟨5549, 5565, 1024, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_356 :
    b6tc_00b_odBoxOk 3
      ⟨5565, 5581, 1024, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_357 :
    b6tc_00b_odBoxOk 3
      ⟨5581, 5597, 1024, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_358 :
    b6tc_00b_odBoxOk 3
      ⟨5597, 5613, 1024, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_359 :
    b6tc_00b_odBoxOk 3
      ⟨5613, 5629, 1024, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_360 :
    b6tc_00b_odBoxOk 3
      ⟨5629, 5645, 1024, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_361 :
    b6tc_00b_odBoxOk 3
      ⟨5645, 5661, 1024, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_362 :
    b6tc_00b_odBoxOk 3
      ⟨5661, 5677, 1024, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_363 :
    b6tc_00b_odBoxOk 3
      ⟨5677, 5693, 1024, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_364 :
    b6tc_00b_odBoxOk 3
      ⟨5693, 5709, 1024, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_365 :
    b6tc_00b_odBoxOk 3
      ⟨5709, 5725, 1024, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_366 :
    b6tc_00b_odBoxOk 3
      ⟨5725, 5741, 1024, 55, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_367 :
    b6tc_00b_odBoxOk 3
      ⟨5741, 5757, 1024, 55, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_368 :
    b6tc_00b_odBoxOk 3
      ⟨5757, 5773, 1024, 55, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_369 :
    b6tc_00b_odBoxOk 3
      ⟨5773, 5789, 1024, 55, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_370 :
    b6tc_00b_odBoxOk 3
      ⟨5789, 5805, 1024, 55, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_371 :
    b6tc_00b_odBoxOk 3
      ⟨5805, 5821, 1024, 55, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_372 :
    b6tc_00b_odBoxOk 3
      ⟨5821, 5837, 1024, 55, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_373 :
    b6tc_00b_odBoxOk 3
      ⟨5837, 5853, 1024, 55, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_374 :
    b6tc_00b_odBoxOk 3
      ⟨5853, 5869, 1024, 55, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_375 :
    b6tc_00b_odBoxOk 3
      ⟨5869, 5885, 1024, 55, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_376 :
    b6tc_00b_odBoxOk 3
      ⟨5885, 5901, 1024, 55, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_377 :
    b6tc_00b_odBoxOk 3
      ⟨5901, 5909, 1024, 55, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_378 :
    b6tc_00b_odBoxOk 3
      ⟨5909, 5917, 1024, 55, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_379 :
    b6tc_00b_odBoxOk 3
      ⟨5917, 5925, 1024, 55, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_380 :
    b6tc_00b_odBoxOk 3
      ⟨5925, 5933, 1024, 55, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_381 :
    b6tc_00b_odBoxOk 3
      ⟨5933, 5941, 1024, 55, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_382 :
    b6tc_00b_odBoxOk 3
      ⟨5941, 5949, 1024, 55, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_383 :
    b6tc_00b_odBoxOk 3
      ⟨5949, 5957, 1024, 55, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_384 :
    b6tc_00b_odBoxOk 3
      ⟨5957, 5965, 1024, 55, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_385 :
    b6tc_00b_odBoxOk 3
      ⟨5965, 5973, 1024, 55, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_386 :
    b6tc_00b_odBoxOk 3
      ⟨5973, 5981, 1024, 55, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_387 :
    b6tc_00b_odBoxOk 3
      ⟨5981, 5989, 1024, 55, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_388 :
    b6tc_00b_odBoxOk 3
      ⟨5989, 5997, 1024, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_389 :
    b6tc_00b_odBoxOk 3
      ⟨5997, 6005, 1024, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_390 :
    b6tc_00b_odBoxOk 3
      ⟨6005, 6013, 1024, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_391 :
    b6tc_00b_odBoxOk 3
      ⟨6013, 6021, 1024, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_392 :
    b6tc_00b_odBoxOk 3
      ⟨6021, 6029, 1024, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_393 :
    b6tc_00b_odBoxOk 3
      ⟨6029, 6037, 1024, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_394 :
    b6tc_00b_odBoxOk 3
      ⟨6037, 6045, 1024, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_395 :
    b6tc_00b_odBoxOk 3
      ⟨6045, 6053, 1024, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_396 :
    b6tc_00b_odBoxOk 3
      ⟨6053, 6061, 1024, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_397 :
    b6tc_00b_odBoxOk 3
      ⟨6061, 6069, 1024, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_398 :
    b6tc_00b_odBoxOk 3
      ⟨6069, 6077, 1024, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_399 :
    b6tc_00b_odBoxOk 3
      ⟨6077, 6085, 1024, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_400 :
    b6tc_00b_odBoxOk 3
      ⟨6085, 6093, 1024, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_401 :
    b6tc_00b_odBoxOk 3
      ⟨6093, 6101, 1024, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_402 :
    b6tc_00b_odBoxOk 3
      ⟨6101, 6109, 1024, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_403 :
    b6tc_00b_odBoxOk 3
      ⟨6109, 6117, 1024, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_404 :
    b6tc_00b_odBoxOk 3
      ⟨6117, 6125, 1024, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_405 :
    b6tc_00b_odBoxOk 3
      ⟨6125, 6133, 1024, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_406 :
    b6tc_00b_odBoxOk 3
      ⟨6133, 6141, 1024, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_407 :
    b6tc_00b_odBoxOk 3
      ⟨6141, 6149, 1024, 55, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_408 :
    b6tc_00b_odBoxOk 3
      ⟨6149, 6157, 1024, 54, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_409 :
    b6tc_00b_odBoxOk 3
      ⟨6157, 6165, 1024, 54, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_410 :
    b6tc_00b_odBoxOk 3
      ⟨6165, 6173, 1024, 54, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_411 :
    b6tc_00b_odBoxOk 3
      ⟨6173, 6181, 1024, 54, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_412 :
    b6tc_00b_odBoxOk 3
      ⟨6181, 6189, 1024, 54, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_413 :
    b6tc_00b_odBoxOk 3
      ⟨6189, 6197, 1024, 54, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_414 :
    b6tc_00b_odBoxOk 3
      ⟨6197, 6205, 1024, 54, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_415 :
    b6tc_00b_odBoxOk 3
      ⟨6205, 6213, 1024, 54, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_416 :
    b6tc_00b_odBoxOk 3
      ⟨6213, 6221, 1024, 54, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_417 :
    b6tc_00b_odBoxOk 3
      ⟨6221, 6229, 1024, 54, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_418 :
    b6tc_00b_odBoxOk 3
      ⟨6229, 6237, 1024, 54, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_419 :
    b6tc_00b_odBoxOk 3
      ⟨6237, 6245, 1024, 54, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_420 :
    b6tc_00b_odBoxOk 3
      ⟨6245, 6253, 1024, 54, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_421 :
    b6tc_00b_odBoxOk 3
      ⟨6253, 6261, 1024, 54, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_422 :
    b6tc_00b_odBoxOk 3
      ⟨6261, 6269, 1024, 54, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_423 :
    b6tc_00b_odBoxOk 3
      ⟨6269, 6277, 1024, 54, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_424 :
    b6tc_00b_odBoxOk 3
      ⟨6277, 6285, 1024, 54, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_425 :
    b6tc_00b_odBoxOk 3
      ⟨6285, 6293, 1024, 54, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_426 :
    b6tc_00b_odBoxOk 3
      ⟨6293, 6301, 1024, 54, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_427 :
    b6tc_00b_odBoxOk 3
      ⟨6301, 6309, 1024, 54, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_428 :
    b6tc_00b_odBoxOk 3
      ⟨6309, 6317, 1024, 54, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_429 :
    b6tc_00b_odBoxOk 3
      ⟨6317, 6325, 1024, 54, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_430 :
    b6tc_00b_odBoxOk 3
      ⟨6325, 6333, 1024, 54, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_431 :
    b6tc_00b_odBoxOk 3
      ⟨6333, 6341, 1024, 54, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_432 :
    b6tc_00b_odBoxOk 3
      ⟨6341, 6349, 1024, 54, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_433 :
    b6tc_00b_odBoxOk 3
      ⟨6349, 6357, 1024, 54, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_434 :
    b6tc_00b_odBoxOk 3
      ⟨6357, 6365, 1024, 54, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_435 :
    b6tc_00b_odBoxOk 3
      ⟨6365, 6373, 1024, 54, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_436 :
    b6tc_00b_odBoxOk 3
      ⟨6373, 6381, 1024, 54, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_437 :
    b6tc_00b_odBoxOk 3
      ⟨6381, 6389, 1024, 54, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_438 :
    b6tc_00b_odBoxOk 3
      ⟨6389, 6397, 1024, 54, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_439 :
    b6tc_00b_odBoxOk 3
      ⟨6397, 6405, 1024, 54, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_440 :
    b6tc_00b_odBoxOk 3
      ⟨6405, 6413, 1024, 54, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_441 :
    b6tc_00b_odBoxOk 3
      ⟨6413, 6421, 1024, 54, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_442 :
    b6tc_00b_odBoxOk 3
      ⟨6421, 6429, 1024, 54, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_443 :
    b6tc_00b_odBoxOk 3
      ⟨6429, 6437, 1024, 54, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_444 :
    b6tc_00b_odBoxOk 3
      ⟨6437, 6445, 1024, 54, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_445 :
    b6tc_00b_odBoxOk 3
      ⟨6445, 6453, 1024, 54, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_446 :
    b6tc_00b_odBoxOk 3
      ⟨6453, 6461, 1024, 54, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_447 :
    b6tc_00b_odBoxOk 3
      ⟨6461, 6469, 1024, 54, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_448 :
    b6tc_00b_odBoxOk 3
      ⟨6469, 6477, 1024, 54, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_449 :
    b6tc_00b_odBoxOk 3
      ⟨6477, 6485, 1024, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_450 :
    b6tc_00b_odBoxOk 3
      ⟨6485, 6493, 1024, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_451 :
    b6tc_00b_odBoxOk 3
      ⟨6493, 6501, 1024, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_452 :
    b6tc_00b_odBoxOk 3
      ⟨6501, 6509, 1024, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_453 :
    b6tc_00b_odBoxOk 3
      ⟨6509, 6517, 1024, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_454 :
    b6tc_00b_odBoxOk 3
      ⟨6517, 6525, 1024, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_455 :
    b6tc_00b_odBoxOk 3
      ⟨6525, 6533, 1024, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_456 :
    b6tc_00b_odBoxOk 3
      ⟨6533, 6541, 1024, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_457 :
    b6tc_00b_odBoxOk 3
      ⟨6541, 6549, 1024, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_458 :
    b6tc_00b_odBoxOk 3
      ⟨6549, 6557, 1024, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_459 :
    b6tc_00b_odBoxOk 3
      ⟨6557, 6565, 1024, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_460 :
    b6tc_00b_odBoxOk 3
      ⟨6565, 6573, 1024, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_461 :
    b6tc_00b_odBoxOk 3
      ⟨6573, 6581, 1024, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_462 :
    b6tc_00b_odBoxOk 3
      ⟨6581, 6589, 1024, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_463 :
    b6tc_00b_odBoxOk 3
      ⟨6589, 6597, 1024, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_464 :
    b6tc_00b_odBoxOk 3
      ⟨6597, 6605, 1024, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_465 :
    b6tc_00b_odBoxOk 3
      ⟨6605, 6613, 1024, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_466 :
    b6tc_00b_odBoxOk 3
      ⟨6613, 6621, 1024, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_467 :
    b6tc_00b_odBoxOk 3
      ⟨6621, 6629, 1024, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_468 :
    b6tc_00b_odBoxOk 3
      ⟨6629, 6637, 1024, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_469 :
    b6tc_00b_odBoxOk 3
      ⟨6637, 6645, 1024, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_470 :
    b6tc_00b_odBoxOk 3
      ⟨6645, 6653, 1024, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_471 :
    b6tc_00b_odBoxOk 3
      ⟨6653, 6661, 1024, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_472 :
    b6tc_00b_odBoxOk 3
      ⟨6661, 6669, 1024, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_473 :
    b6tc_00b_odBoxOk 3
      ⟨6669, 6677, 1024, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_474 :
    b6tc_00b_odBoxOk 3
      ⟨6677, 6685, 1024, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_475 :
    b6tc_00b_odBoxOk 3
      ⟨6685, 6693, 1024, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_476 :
    b6tc_00b_odBoxOk 3
      ⟨6693, 6701, 1024, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_477 :
    b6tc_00b_odBoxOk 3
      ⟨6701, 6709, 1024, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_478 :
    b6tc_00b_odBoxOk 3
      ⟨6709, 6717, 1024, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_479 :
    b6tc_00b_odBoxOk 3
      ⟨6717, 6733, 1024, 54, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_480 :
    b6tc_00b_odBoxOk 3
      ⟨6733, 6749, 1024, 54, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_481 :
    b6tc_00b_odBoxOk 3
      ⟨6749, 6765, 1024, 54, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_482 :
    b6tc_00b_odBoxOk 3
      ⟨6765, 6781, 1024, 54, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_483 :
    b6tc_00b_odBoxOk 3
      ⟨6781, 6797, 1024, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_484 :
    b6tc_00b_odBoxOk 3
      ⟨6797, 6813, 1024, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_485 :
    b6tc_00b_odBoxOk 3
      ⟨6813, 6829, 1024, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_486 :
    b6tc_00b_odBoxOk 3
      ⟨6829, 6845, 1024, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_487 :
    b6tc_00b_odBoxOk 3
      ⟨6845, 6861, 1024, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_488 :
    b6tc_00b_odBoxOk 3
      ⟨6861, 6877, 1024, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_489 :
    b6tc_00b_odBoxOk 3
      ⟨6877, 6893, 1024, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_490 :
    b6tc_00b_odBoxOk 3
      ⟨6893, 6909, 1024, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_491 :
    b6tc_00b_odBoxOk 3
      ⟨6909, 6925, 1024, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_492 :
    b6tc_00b_odBoxOk 3
      ⟨6925, 6941, 1024, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_493 :
    b6tc_00b_odBoxOk 3
      ⟨6941, 6957, 1024, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_494 :
    b6tc_00b_odBoxOk 3
      ⟨6957, 6973, 1024, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_495 :
    b6tc_00b_odBoxOk 3
      ⟨6973, 6989, 1024, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_496 :
    b6tc_00b_odBoxOk 3
      ⟨6989, 7005, 1024, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_497 :
    b6tc_00b_odBoxOk 3
      ⟨7005, 7021, 1024, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_498 :
    b6tc_00b_odBoxOk 3
      ⟨7021, 7037, 1024, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_499 :
    b6tc_00b_odBoxOk 3
      ⟨7037, 7053, 1024, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_500 :
    b6tc_00b_odBoxOk 3
      ⟨7053, 7069, 1024, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_501 :
    b6tc_00b_odBoxOk 3
      ⟨7069, 7085, 1024, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_502 :
    b6tc_00b_odBoxOk 3
      ⟨7085, 7101, 1024, 54, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_503 :
    b6tc_00b_odBoxOk 3
      ⟨7101, 7117, 1024, 54, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_504 :
    b6tc_00b_odBoxOk 3
      ⟨7117, 7133, 1024, 54, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_505 :
    b6tc_00b_odBoxOk 3
      ⟨7133, 7149, 1024, 54, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_506 :
    b6tc_00b_odBoxOk 3
      ⟨7149, 7165, 1024, 54, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_507 :
    b6tc_00b_odBoxOk 3
      ⟨7165, 7181, 1024, 54, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_508 :
    b6tc_00b_odBoxOk 3
      ⟨7181, 7197, 1024, 53, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_509 :
    b6tc_00b_odBoxOk 3
      ⟨7197, 7213, 1024, 53, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_510 :
    b6tc_00b_odBoxOk 3
      ⟨7213, 7229, 1024, 53, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_511 :
    b6tc_00b_odBoxOk 3
      ⟨7229, 7245, 1024, 53, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_512 :
    b6tc_00b_odBoxOk 3
      ⟨7245, 7261, 1024, 53, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_513 :
    b6tc_00b_odBoxOk 3
      ⟨7261, 7277, 1024, 53, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_514 :
    b6tc_00b_odBoxOk 3
      ⟨7277, 7293, 1024, 53, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_515 :
    b6tc_00b_odBoxOk 3
      ⟨7293, 7309, 1024, 53, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_516 :
    b6tc_00b_odBoxOk 3
      ⟨7309, 7325, 1024, 53, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_517 :
    b6tc_00b_odBoxOk 3
      ⟨7325, 7341, 1024, 53, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_518 :
    b6tc_00b_odBoxOk 3
      ⟨7341, 7357, 1024, 53, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_519 :
    b6tc_00b_odBoxOk 3
      ⟨7357, 7373, 1024, 53, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_520 :
    b6tc_00b_odBoxOk 3
      ⟨7373, 7389, 1024, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_521 :
    b6tc_00b_odBoxOk 3
      ⟨7389, 7405, 1024, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_522 :
    b6tc_00b_odBoxOk 3
      ⟨7405, 7421, 1024, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_523 :
    b6tc_00b_odBoxOk 3
      ⟨7421, 7437, 1024, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_524 :
    b6tc_00b_odBoxOk 3
      ⟨7437, 7453, 1024, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_525 :
    b6tc_00b_odBoxOk 3
      ⟨7453, 7469, 1024, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_526 :
    b6tc_00b_odBoxOk 3
      ⟨7469, 7485, 1024, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_527 :
    b6tc_00b_odBoxOk 3
      ⟨7485, 7501, 1024, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_528 :
    b6tc_00b_odBoxOk 3
      ⟨7501, 7517, 1024, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_529 :
    b6tc_00b_odBoxOk 3
      ⟨7517, 7533, 1024, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_530 :
    b6tc_00b_odBoxOk 3
      ⟨7533, 7549, 1024, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_531 :
    b6tc_00b_odBoxOk 3
      ⟨7549, 7565, 1024, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_532 :
    b6tc_00b_odBoxOk 3
      ⟨7565, 7581, 1024, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_533 :
    b6tc_00b_odBoxOk 3
      ⟨7581, 7597, 1024, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_534 :
    b6tc_00b_odBoxOk 3
      ⟨7597, 7613, 1024, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_535 :
    b6tc_00b_odBoxOk 3
      ⟨7613, 7629, 1024, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_536 :
    b6tc_00b_odBoxOk 3
      ⟨7629, 7645, 1024, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_537 :
    b6tc_00b_odBoxOk 3
      ⟨7645, 7661, 1024, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_538 :
    b6tc_00b_odBoxOk 3
      ⟨7661, 7677, 1024, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_539 :
    b6tc_00b_odBoxOk 3
      ⟨7677, 7693, 1024, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_540 :
    b6tc_00b_odBoxOk 3
      ⟨7693, 7709, 1024, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_541 :
    b6tc_00b_odBoxOk 3
      ⟨7709, 7725, 1024, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_542 :
    b6tc_00b_odBoxOk 3
      ⟨7725, 7741, 1024, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_543 :
    b6tc_00b_odBoxOk 3
      ⟨7741, 7757, 1024, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_544 :
    b6tc_00b_odBoxOk 3
      ⟨7757, 7773, 1024, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_545 :
    b6tc_00b_odBoxOk 3
      ⟨7773, 7789, 1024, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_546 :
    b6tc_00b_odBoxOk 3
      ⟨7789, 7805, 1024, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_547 :
    b6tc_00b_odBoxOk 3
      ⟨7805, 7821, 1024, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_548 :
    b6tc_00b_odBoxOk 3
      ⟨7821, 7837, 1024, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_549 :
    b6tc_00b_odBoxOk 3
      ⟨7837, 7853, 1024, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_550 :
    b6tc_00b_odBoxOk 3
      ⟨7853, 7869, 1024, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_551 :
    b6tc_00b_odBoxOk 3
      ⟨7869, 7885, 1024, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_552 :
    b6tc_00b_odBoxOk 3
      ⟨7885, 7901, 1024, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_553 :
    b6tc_00b_odBoxOk 3
      ⟨7901, 7917, 1024, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_554 :
    b6tc_00b_odBoxOk 3
      ⟨7917, 7933, 1024, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_555 :
    b6tc_00b_odBoxOk 3
      ⟨7933, 7949, 1024, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_556 :
    b6tc_00b_odBoxOk 3
      ⟨7949, 7965, 1024, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_557 :
    b6tc_00b_odBoxOk 3
      ⟨7965, 7981, 1024, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_558 :
    b6tc_00b_odBoxOk 3
      ⟨7981, 7997, 1024, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_559 :
    b6tc_00b_odBoxOk 3
      ⟨7997, 8013, 1024, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_560 :
    b6tc_00b_odBoxOk 3
      ⟨8013, 8029, 1024, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_561 :
    b6tc_00b_odBoxOk 3
      ⟨8029, 8045, 1024, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_562 :
    b6tc_00b_odBoxOk 3
      ⟨8045, 8061, 1024, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_563 :
    b6tc_00b_odBoxOk 3
      ⟨8061, 8077, 1024, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_564 :
    b6tc_00b_odBoxOk 3
      ⟨8077, 8093, 1024, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_565 :
    b6tc_00b_odBoxOk 3
      ⟨8093, 8109, 1024, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_566 :
    b6tc_00b_odBoxOk 3
      ⟨8109, 8125, 1024, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_567 :
    b6tc_00b_odBoxOk 3
      ⟨8125, 8141, 1024, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_568 :
    b6tc_00b_odBoxOk 3
      ⟨8141, 8157, 1024, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_569 :
    b6tc_00b_odBoxOk 3
      ⟨8157, 8173, 1024, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_570 :
    b6tc_00b_odBoxOk 3
      ⟨8173, 8189, 1024, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_571 :
    b6tc_00b_odBoxOk 3
      ⟨8189, 8205, 1024, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_572 :
    b6tc_00b_odBoxOk 3
      ⟨8205, 8221, 1024, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_573 :
    b6tc_00b_odBoxOk 3
      ⟨8221, 8237, 1024, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_574 :
    b6tc_00b_odBoxOk 3
      ⟨8237, 8253, 1024, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_575 :
    b6tc_00b_odBoxOk 3
      ⟨8253, 8269, 1024, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_576 :
    b6tc_00b_odBoxOk 3
      ⟨8269, 8285, 1024, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_577 :
    b6tc_00b_odBoxOk 3
      ⟨8285, 8301, 1024, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_578 :
    b6tc_00b_odBoxOk 3
      ⟨8301, 8317, 1024, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_579 :
    b6tc_00b_odBoxOk 3
      ⟨8317, 8333, 1024, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_580 :
    b6tc_00b_odBoxOk 3
      ⟨8333, 8349, 1024, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_581 :
    b6tc_00b_odBoxOk 3
      ⟨8349, 8365, 1024, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_582 :
    b6tc_00b_odBoxOk 3
      ⟨8365, 8381, 1024, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_583 :
    b6tc_00b_odBoxOk 3
      ⟨8381, 8397, 1024, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_584 :
    b6tc_00b_odBoxOk 3
      ⟨8397, 8413, 1024, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_585 :
    b6tc_00b_odBoxOk 3
      ⟨8413, 8429, 1024, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_586 :
    b6tc_00b_odBoxOk 3
      ⟨8429, 8445, 1024, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_587 :
    b6tc_00b_odBoxOk 3
      ⟨8445, 8461, 1024, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_588 :
    b6tc_00b_odBoxOk 3
      ⟨8461, 8477, 1024, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_589 :
    b6tc_00b_odBoxOk 3
      ⟨8477, 8493, 1024, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_590 :
    b6tc_00b_odBoxOk 3
      ⟨8493, 8509, 1024, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_591 :
    b6tc_00b_odBoxOk 3
      ⟨8509, 8525, 1024, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_592 :
    b6tc_00b_odBoxOk 3
      ⟨8525, 8541, 1024, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_593 :
    b6tc_00b_odBoxOk 3
      ⟨8541, 8557, 1024, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_594 :
    b6tc_00b_odBoxOk 3
      ⟨8557, 8573, 1024, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_595 :
    b6tc_00b_odBoxOk 3
      ⟨8573, 8589, 1024, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_596 :
    b6tc_00b_odBoxOk 3
      ⟨8589, 8605, 1024, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_597 :
    b6tc_00b_odBoxOk 3
      ⟨8605, 8621, 1024, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_598 :
    b6tc_00b_odBoxOk 3
      ⟨8621, 8637, 1024, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_599 :
    b6tc_00b_odBoxOk 3
      ⟨8637, 8653, 1024, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_600 :
    b6tc_00b_odBoxOk 3
      ⟨8653, 8669, 1024, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_601 :
    b6tc_00b_odBoxOk 3
      ⟨8669, 8685, 1024, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_602 :
    b6tc_00b_odBoxOk 3
      ⟨8685, 8701, 1024, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_603 :
    b6tc_00b_odBoxOk 3
      ⟨8701, 8717, 1024, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_604 :
    b6tc_00b_odBoxOk 3
      ⟨8717, 8733, 1024, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_605 :
    b6tc_00b_odBoxOk 3
      ⟨8733, 8749, 1024, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_606 :
    b6tc_00b_odBoxOk 3
      ⟨8749, 8765, 1024, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_607 :
    b6tc_00b_odBoxOk 3
      ⟨8765, 8781, 1024, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_608 :
    b6tc_00b_odBoxOk 3
      ⟨8781, 8797, 1024, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_609 :
    b6tc_00b_odBoxOk 3
      ⟨8797, 8813, 1024, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_610 :
    b6tc_00b_odBoxOk 3
      ⟨8813, 8829, 1024, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_611 :
    b6tc_00b_odBoxOk 3
      ⟨8829, 8845, 1024, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_612 :
    b6tc_00b_odBoxOk 3
      ⟨8845, 8861, 1024, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_613 :
    b6tc_00b_odBoxOk 3
      ⟨8861, 8877, 1024, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_614 :
    b6tc_00b_odBoxOk 3
      ⟨8877, 8893, 1024, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_615 :
    b6tc_00b_odBoxOk 3
      ⟨8893, 8909, 1024, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_616 :
    b6tc_00b_odBoxOk 3
      ⟨8909, 8925, 1024, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_617 :
    b6tc_00b_odBoxOk 3
      ⟨8925, 8941, 1024, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_618 :
    b6tc_00b_odBoxOk 3
      ⟨8941, 8957, 1024, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_619 :
    b6tc_00b_odBoxOk 3
      ⟨8957, 8973, 1024, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_620 :
    b6tc_00b_odBoxOk 3
      ⟨8973, 8989, 1024, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_621 :
    b6tc_00b_odBoxOk 3
      ⟨8989, 9005, 1024, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_622 :
    b6tc_00b_odBoxOk 3
      ⟨9005, 9021, 1024, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_623 :
    b6tc_00b_odBoxOk 3
      ⟨9021, 9037, 1024, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_624 :
    b6tc_00b_odBoxOk 3
      ⟨9037, 9053, 1024, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_625 :
    b6tc_00b_odBoxOk 3
      ⟨9053, 9069, 1024, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_626 :
    b6tc_00b_odBoxOk 3
      ⟨9069, 9085, 1024, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_627 :
    b6tc_00b_odBoxOk 3
      ⟨9085, 9101, 1024, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_628 :
    b6tc_00b_odBoxOk 3
      ⟨9101, 9117, 1024, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_629 :
    b6tc_00b_odBoxOk 3
      ⟨9117, 9133, 1024, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_630 :
    b6tc_00b_odBoxOk 3
      ⟨9133, 9149, 1024, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_631 :
    b6tc_00b_odBoxOk 3
      ⟨9149, 9165, 1024, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_632 :
    b6tc_00b_odBoxOk 3
      ⟨9165, 9181, 1024, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_633 :
    b6tc_00b_odBoxOk 3
      ⟨9181, 9197, 1024, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_634 :
    b6tc_00b_odBoxOk 3
      ⟨9197, 9213, 1024, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_635 :
    b6tc_00b_odBoxOk 3
      ⟨9213, 9229, 1024, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_636 :
    b6tc_00b_odBoxOk 3
      ⟨9229, 9245, 1024, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_637 :
    b6tc_00b_odBoxOk 3
      ⟨9245, 9261, 1024, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_638 :
    b6tc_00b_odBoxOk 3
      ⟨9261, 9277, 1024, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_639 :
    b6tc_00b_odBoxOk 3
      ⟨9277, 9293, 1024, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_640 :
    b6tc_00b_odBoxOk 3
      ⟨9293, 9309, 1024, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_641 :
    b6tc_00b_odBoxOk 3
      ⟨9309, 9325, 1024, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_642 :
    b6tc_00b_odBoxOk 3
      ⟨9325, 9341, 1024, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_643 :
    b6tc_00b_odBoxOk 3
      ⟨9341, 9357, 1024, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_644 :
    b6tc_00b_odBoxOk 3
      ⟨9357, 9373, 1024, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_645 :
    b6tc_00b_odBoxOk 3
      ⟨9373, 9389, 1024, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_646 :
    b6tc_00b_odBoxOk 3
      ⟨9389, 9405, 1024, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_647 :
    b6tc_00b_odBoxOk 3
      ⟨9405, 9421, 1024, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_648 :
    b6tc_00b_odBoxOk 3
      ⟨9421, 9437, 1024, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_649 :
    b6tc_00b_odBoxOk 3
      ⟨9437, 9453, 1024, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_650 :
    b6tc_00b_odBoxOk 3
      ⟨9453, 9469, 1024, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_651 :
    b6tc_00b_odBoxOk 3
      ⟨9469, 9485, 1024, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_652 :
    b6tc_00b_odBoxOk 3
      ⟨9485, 9501, 1024, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_653 :
    b6tc_00b_odBoxOk 3
      ⟨9501, 9517, 1024, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_654 :
    b6tc_00b_odBoxOk 3
      ⟨9517, 9533, 1024, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_655 :
    b6tc_00b_odBoxOk 3
      ⟨9533, 9549, 1024, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_656 :
    b6tc_00b_odBoxOk 3
      ⟨9549, 9565, 1024, 51, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_657 :
    b6tc_00b_odBoxOk 3
      ⟨9565, 9581, 1024, 51, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_658 :
    b6tc_00b_odBoxOk 3
      ⟨9581, 9597, 1024, 51, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_659 :
    b6tc_00b_odBoxOk 3
      ⟨9597, 9613, 1024, 51, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_660 :
    b6tc_00b_odBoxOk 3
      ⟨9613, 9629, 1024, 51, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_661 :
    b6tc_00b_odBoxOk 3
      ⟨9629, 9645, 1024, 51, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_662 :
    b6tc_00b_odBoxOk 3
      ⟨9645, 9661, 1024, 51, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_663 :
    b6tc_00b_odBoxOk 3
      ⟨9661, 9677, 1024, 51, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_664 :
    b6tc_00b_odBoxOk 3
      ⟨9677, 9693, 1024, 51, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_665 :
    b6tc_00b_odBoxOk 3
      ⟨9693, 9709, 1024, 51, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_666 :
    b6tc_00b_odBoxOk 3
      ⟨9709, 9725, 1024, 51, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_667 :
    b6tc_00b_odBoxOk 3
      ⟨9725, 9741, 1024, 51, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_668 :
    b6tc_00b_odBoxOk 3
      ⟨9741, 9757, 1024, 51, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_669 :
    b6tc_00b_odBoxOk 3
      ⟨9757, 9773, 1024, 51, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_670 :
    b6tc_00b_odBoxOk 3
      ⟨9773, 9789, 1024, 51, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_671 :
    b6tc_00b_odBoxOk 3
      ⟨9789, 9805, 1024, 51, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_672 :
    b6tc_00b_odBoxOk 3
      ⟨9805, 9821, 1024, 51, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_673 :
    b6tc_00b_odBoxOk 3
      ⟨9821, 9837, 1024, 51, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_674 :
    b6tc_00b_odBoxOk 3
      ⟨9837, 9853, 1024, 51, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_675 :
    b6tc_00b_odBoxOk 3
      ⟨9853, 9869, 1024, 51, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_676 :
    b6tc_00b_odBoxOk 3
      ⟨9869, 9885, 1024, 51, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_677 :
    b6tc_00b_odBoxOk 3
      ⟨9885, 9901, 1024, 51, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_678 :
    b6tc_00b_odBoxOk 3
      ⟨9901, 9917, 1024, 51, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_679 :
    b6tc_00b_odBoxOk 3
      ⟨9917, 9933, 1024, 51, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_680 :
    b6tc_00b_odBoxOk 3
      ⟨9933, 9949, 1024, 51, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_681 :
    b6tc_00b_odBoxOk 3
      ⟨9949, 9965, 1024, 51, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_682 :
    b6tc_00b_odBoxOk 3
      ⟨9965, 9981, 1024, 51, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_683 :
    b6tc_00b_odBoxOk 3
      ⟨9981, 9997, 1024, 51, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_684 :
    b6tc_00b_odBoxOk 3
      ⟨9997, 10013, 1024, 51, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_685 :
    b6tc_00b_odBoxOk 3
      ⟨10013, 10029, 1024, 51, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_686 :
    b6tc_00b_odBoxOk 3
      ⟨10029, 10045, 1024, 51, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_687 :
    b6tc_00b_odBoxOk 3
      ⟨10045, 10061, 1024, 51, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_688 :
    b6tc_00b_odBoxOk 3
      ⟨10061, 10077, 1024, 51, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_689 :
    b6tc_00b_odBoxOk 3
      ⟨10077, 10093, 1024, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_690 :
    b6tc_00b_odBoxOk 3
      ⟨10093, 10109, 1024, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_691 :
    b6tc_00b_odBoxOk 3
      ⟨10109, 10125, 1024, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_692 :
    b6tc_00b_odBoxOk 3
      ⟨10125, 10141, 1024, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_693 :
    b6tc_00b_odBoxOk 3
      ⟨10141, 10157, 1024, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_694 :
    b6tc_00b_odBoxOk 3
      ⟨10157, 10173, 1024, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_695 :
    b6tc_00b_odBoxOk 3
      ⟨10173, 10189, 1024, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_696 :
    b6tc_00b_odBoxOk 3
      ⟨10189, 10205, 1024, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_697 :
    b6tc_00b_odBoxOk 3
      ⟨10205, 10221, 1024, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_698 :
    b6tc_00b_odBoxOk 3
      ⟨10221, 10237, 1024, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_699 :
    b6tc_00b_odBoxOk 3
      ⟨10237, 10253, 1024, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_700 :
    b6tc_00b_odBoxOk 3
      ⟨10253, 10269, 1024, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_701 :
    b6tc_00b_odBoxOk 3
      ⟨10269, 10285, 1024, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_702 :
    b6tc_00b_odBoxOk 3
      ⟨10285, 10301, 1024, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_703 :
    b6tc_00b_odBoxOk 3
      ⟨10301, 10317, 1024, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_704 :
    b6tc_00b_odBoxOk 3
      ⟨10317, 10333, 1024, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_705 :
    b6tc_00b_odBoxOk 3
      ⟨10333, 10349, 1024, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_706 :
    b6tc_00b_odBoxOk 3
      ⟨10349, 10365, 1024, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_707 :
    b6tc_00b_odBoxOk 3
      ⟨10365, 10381, 1024, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_708 :
    b6tc_00b_odBoxOk 3
      ⟨10381, 10397, 1024, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_709 :
    b6tc_00b_odBoxOk 3
      ⟨10397, 10413, 1024, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_710 :
    b6tc_00b_odBoxOk 3
      ⟨10413, 10429, 1024, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_711 :
    b6tc_00b_odBoxOk 3
      ⟨10429, 10445, 1024, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_712 :
    b6tc_00b_odBoxOk 3
      ⟨10445, 10461, 1024, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_713 :
    b6tc_00b_odBoxOk 3
      ⟨10461, 10477, 1024, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_714 :
    b6tc_00b_odBoxOk 3
      ⟨10477, 10493, 1024, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_715 :
    b6tc_00b_odBoxOk 3
      ⟨10493, 10509, 1024, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_716 :
    b6tc_00b_odBoxOk 3
      ⟨10509, 10525, 1024, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_717 :
    b6tc_00b_odBoxOk 3
      ⟨10525, 10541, 1024, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_718 :
    b6tc_00b_odBoxOk 3
      ⟨10541, 10557, 1024, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_719 :
    b6tc_00b_odBoxOk 3
      ⟨10557, 10573, 1024, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_720 :
    b6tc_00b_odBoxOk 3
      ⟨10573, 10589, 1024, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_721 :
    b6tc_00b_odBoxOk 3
      ⟨10589, 10605, 1024, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_722 :
    b6tc_00b_odBoxOk 3
      ⟨10605, 10621, 1024, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_723 :
    b6tc_00b_odBoxOk 3
      ⟨10621, 10637, 1024, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_724 :
    b6tc_00b_odBoxOk 3
      ⟨10637, 10669, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_725 :
    b6tc_00b_odBoxOk 3
      ⟨10669, 10701, 1024, 50, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_726 :
    b6tc_00b_odBoxOk 3
      ⟨10701, 10733, 1024, 50, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_727 :
    b6tc_00b_odBoxOk 3
      ⟨10733, 10765, 1024, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_728 :
    b6tc_00b_odBoxOk 3
      ⟨10765, 10797, 1024, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_729 :
    b6tc_00b_odBoxOk 3
      ⟨10797, 10829, 1024, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_730 :
    b6tc_00b_odBoxOk 3
      ⟨10829, 10861, 1024, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_731 :
    b6tc_00b_odBoxOk 3
      ⟨10861, 10893, 1024, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_732 :
    b6tc_00b_odBoxOk 3
      ⟨10893, 10925, 1024, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_733 :
    b6tc_00b_odBoxOk 3
      ⟨10925, 10957, 1024, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_734 :
    b6tc_00b_odBoxOk 3
      ⟨10957, 10989, 1024, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_735 :
    b6tc_00b_odBoxOk 3
      ⟨10989, 11021, 1024, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_736 :
    b6tc_00b_odBoxOk 3
      ⟨11021, 11053, 1024, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_737 :
    b6tc_00b_odBoxOk 3
      ⟨11053, 11085, 1024, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_738 :
    b6tc_00b_odBoxOk 3
      ⟨11085, 11117, 1024, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_739 :
    b6tc_00b_odBoxOk 3
      ⟨11117, 11149, 1024, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_740 :
    b6tc_00b_odBoxOk 3
      ⟨11149, 11181, 1024, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_741 :
    b6tc_00b_odBoxOk 3
      ⟨11181, 11213, 1024, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_742 :
    b6tc_00b_odBoxOk 3
      ⟨11213, 11245, 1024, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_743 :
    b6tc_00b_odBoxOk 3
      ⟨11245, 11277, 1024, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_744 :
    b6tc_00b_odBoxOk 3
      ⟨11277, 11309, 1024, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_745 :
    b6tc_00b_odBoxOk 3
      ⟨11309, 11341, 1024, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_746 :
    b6tc_00b_odBoxOk 3
      ⟨11341, 11373, 1024, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_747 :
    b6tc_00b_odBoxOk 3
      ⟨11373, 11405, 1024, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_748 :
    b6tc_00b_odBoxOk 3
      ⟨11405, 11437, 1024, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_749 :
    b6tc_00b_odBoxOk 3
      ⟨11437, 11469, 1024, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_750 :
    b6tc_00b_odBoxOk 3
      ⟨11469, 11501, 1024, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_751 :
    b6tc_00b_odBoxOk 3
      ⟨11501, 11533, 1024, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_752 :
    b6tc_00b_odBoxOk 3
      ⟨11533, 11565, 1024, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_753 :
    b6tc_00b_odBoxOk 3
      ⟨11565, 11597, 1024, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_754 :
    b6tc_00b_odBoxOk 3
      ⟨11597, 11629, 1024, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_755 :
    b6tc_00b_odBoxOk 3
      ⟨11629, 11661, 1024, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_756 :
    b6tc_00b_odBoxOk 3
      ⟨11661, 11693, 1024, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_757 :
    b6tc_00b_odBoxOk 3
      ⟨11693, 11725, 1024, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_758 :
    b6tc_00b_odBoxOk 3
      ⟨11725, 11757, 1024, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_759 :
    b6tc_00b_odBoxOk 3
      ⟨11757, 11789, 1024, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_760 :
    b6tc_00b_odBoxOk 3
      ⟨11789, 11821, 1024, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_761 :
    b6tc_00b_odBoxOk 3
      ⟨11821, 11853, 1024, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_762 :
    b6tc_00b_odBoxOk 3
      ⟨11853, 11917, 1024, 49, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_763 :
    b6tc_00b_odBoxOk 3
      ⟨11917, 11981, 1024, 49, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_764 :
    b6tc_00b_odBoxOk 3
      ⟨11981, 12045, 1024, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_765 :
    b6tc_00b_odBoxOk 3
      ⟨12045, 12109, 1024, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_766 :
    b6tc_00b_odBoxOk 3
      ⟨12109, 12173, 1024, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_767 :
    b6tc_00b_odBoxOk 3
      ⟨12173, 12237, 1024, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_768 :
    b6tc_00b_odBoxOk 3
      ⟨12237, 12301, 1024, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_769 :
    b6tc_00b_odBoxOk 3
      ⟨12301, 12365, 1024, 48, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_770 :
    b6tc_00b_odBoxOk 3
      ⟨12365, 12429, 1024, 48, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_771 :
    b6tc_00b_odBoxOk 3
      ⟨12429, 12493, 1024, 48, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_772 :
    b6tc_00b_odBoxOk 3
      ⟨12493, 12557, 1024, 48, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_773 :
    b6tc_00b_odBoxOk 3
      ⟨12557, 12621, 1024, 48, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_774 :
    b6tc_00b_odBoxOk 3
      ⟨12621, 12685, 1024, 48, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_775 :
    b6tc_00b_odBoxOk 3
      ⟨12685, 12749, 1024, 48, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_776 :
    b6tc_00b_odBoxOk 3
      ⟨12749, 12813, 1024, 48, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_777 :
    b6tc_00b_odBoxOk 3
      ⟨12813, 12877, 1024, 48, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_778 :
    b6tc_00b_odBoxOk 3
      ⟨12877, 12941, 1024, 48, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_779 :
    b6tc_00b_odBoxOk 3
      ⟨12941, 13005, 1024, 48, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_780 :
    b6tc_00b_odBoxOk 3
      ⟨13005, 13069, 1024, 48, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_781 :
    b6tc_00b_odBoxOk 3
      ⟨13069, 13133, 1024, 48, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_782 :
    b6tc_00b_odBoxOk 3
      ⟨13133, 13197, 1024, 48, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_783 :
    b6tc_00b_odBoxOk 3
      ⟨13197, 13261, 1024, 48, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_784 :
    b6tc_00b_odBoxOk 3
      ⟨13261, 13325, 1024, 48, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_785 :
    b6tc_00b_odBoxOk 3
      ⟨13325, 13389, 1024, 47, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_786 :
    b6tc_00b_odBoxOk 3
      ⟨13389, 13453, 1024, 47, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_787 :
    b6tc_00b_odBoxOk 3
      ⟨13453, 13517, 1024, 47, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_788 :
    b6tc_00b_odBoxOk 3
      ⟨13517, 13581, 1024, 47, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_789 :
    b6tc_00b_odBoxOk 3
      ⟨13581, 13645, 1024, 47, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_790 :
    b6tc_00b_odBoxOk 3
      ⟨13645, 13709, 1024, 47, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_791 :
    b6tc_00b_odBoxOk 3
      ⟨13709, 13773, 1024, 47, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_792 :
    b6tc_00b_odBoxOk 3
      ⟨13773, 13837, 1024, 47, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_793 :
    b6tc_00b_odBoxOk 3
      ⟨13837, 13901, 1024, 47, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_794 :
    b6tc_00b_odBoxOk 3
      ⟨13901, 13965, 1024, 47, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_795 :
    b6tc_00b_odBoxOk 3
      ⟨13965, 14029, 1024, 47, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_796 :
    b6tc_00b_odBoxOk 3
      ⟨14029, 14093, 1024, 47, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_797 :
    b6tc_00b_odBoxOk 3
      ⟨14093, 14157, 1024, 47, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_798 :
    b6tc_00b_odBoxOk 3
      ⟨14157, 14221, 1024, 47, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_799 :
    b6tc_00b_odBoxOk 3
      ⟨14221, 14349, 1024, 47, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_800 :
    b6tc_00b_odBoxOk 3
      ⟨14349, 14477, 1024, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_801 :
    b6tc_00b_odBoxOk 3
      ⟨14477, 14605, 1024, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_802 :
    b6tc_00b_odBoxOk 3
      ⟨14605, 14733, 1024, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_803 :
    b6tc_00b_odBoxOk 3
      ⟨14733, 14861, 1024, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_804 :
    b6tc_00b_odBoxOk 3
      ⟨14861, 14989, 1024, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_805 :
    b6tc_00b_odBoxOk 3
      ⟨14989, 15117, 1024, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_806 :
    b6tc_00b_odBoxOk 3
      ⟨15117, 15245, 1024, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_807 :
    b6tc_00b_odBoxOk 3
      ⟨15245, 15373, 1024, 46, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_808 :
    b6tc_00b_odBoxOk 3
      ⟨15373, 15501, 1024, 45, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_809 :
    b6tc_00b_odBoxOk 3
      ⟨15501, 15629, 1024, 45, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_810 :
    b6tc_00b_odBoxOk 3
      ⟨15629, 15757, 1024, 45, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_811 :
    b6tc_00b_odBoxOk 3
      ⟨15757, 15885, 1024, 45, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_812 :
    b6tc_00b_odBoxOk 3
      ⟨15885, 16013, 1024, 45, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_813 :
    b6tc_00b_odBoxOk 3
      ⟨16013, 16141, 1024, 45, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_814 :
    b6tc_00b_odBoxOk 3
      ⟨16141, 16269, 1024, 45, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_815 :
    b6tc_00b_odBoxOk 3
      ⟨16269, 16397, 1024, 45, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_816 :
    b6tc_00b_odBoxOk 3
      ⟨16397, 16525, 1024, 44, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_817 :
    b6tc_00b_odBoxOk 3
      ⟨16525, 16653, 1024, 44, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_818 :
    b6tc_00b_odBoxOk 3
      ⟨16653, 16781, 1024, 44, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_819 :
    b6tc_00b_odBoxOk 3
      ⟨16781, 16909, 1024, 44, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_820 :
    b6tc_00b_odBoxOk 3
      ⟨16909, 17037, 1024, 44, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_821 :
    b6tc_00b_odBoxOk 3
      ⟨17037, 17165, 1024, 44, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_822 :
    b6tc_00b_odBoxOk 3
      ⟨17165, 17293, 1024, 44, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_823 :
    b6tc_00b_odBoxOk 3
      ⟨17293, 17421, 1024, 44, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_824 :
    b6tc_00b_odBoxOk 3
      ⟨17421, 17549, 1024, 43, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_825 :
    b6tc_00b_odBoxOk 3
      ⟨17549, 17677, 1024, 43, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_826 :
    b6tc_00b_odBoxOk 3
      ⟨17677, 17805, 1024, 43, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_827 :
    b6tc_00b_odBoxOk 3
      ⟨17805, 17933, 1024, 43, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_828 :
    b6tc_00b_odBoxOk 3
      ⟨17933, 18061, 1024, 43, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_829 :
    b6tc_00b_odBoxOk 3
      ⟨18061, 18189, 1024, 43, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_830 :
    b6tc_00b_odBoxOk 3
      ⟨18189, 18317, 1024, 43, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_831 :
    b6tc_00b_odBoxOk 3
      ⟨18317, 18445, 1024, 43, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_832 :
    b6tc_00b_odBoxOk 3
      ⟨18445, 18701, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_833 :
    b6tc_00b_odBoxOk 3
      ⟨18701, 18957, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_834 :
    b6tc_00b_odBoxOk 3
      ⟨18957, 19213, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_835 :
    b6tc_00b_odBoxOk 3
      ⟨19213, 19469, 1024, 42, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_836 :
    b6tc_00b_odBoxOk 3
      ⟨19469, 19725, 1024, 41, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_837 :
    b6tc_00b_odBoxOk 3
      ⟨19725, 19981, 1024, 41, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_838 :
    b6tc_00b_odBoxOk 3
      ⟨19981, 20237, 1024, 41, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_839 :
    b6tc_00b_odBoxOk 3
      ⟨20237, 20493, 1024, 41, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_840 :
    b6tc_00b_odBoxOk 3
      ⟨20493, 20749, 1024, 40, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_841 :
    b6tc_00b_odBoxOk 3
      ⟨20749, 21005, 1024, 40, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_842 :
    b6tc_00b_odBoxOk 3
      ⟨21005, 21261, 1024, 40, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_843 :
    b6tc_00b_odBoxOk 3
      ⟨21261, 21517, 1024, 40, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_844 :
    b6tc_00b_odBoxOk 3
      ⟨21517, 21773, 1024, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_845 :
    b6tc_00b_odBoxOk 3
      ⟨21773, 22029, 1024, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_846 :
    b6tc_00b_odBoxOk 3
      ⟨22029, 22285, 1024, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_847 :
    b6tc_00b_odBoxOk 3
      ⟨22285, 22541, 1024, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_848 :
    b6tc_00b_odBoxOk 3
      ⟨22541, 22797, 1024, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_849 :
    b6tc_00b_odBoxOk 3
      ⟨22797, 23053, 1024, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_850 :
    b6tc_00b_odBoxOk 3
      ⟨23053, 23309, 1024, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_851 :
    b6tc_00b_odBoxOk 3
      ⟨23309, 23565, 1024, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_852 :
    b6tc_00b_odBoxOk 3
      ⟨23565, 23821, 1024, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_853 :
    b6tc_00b_odBoxOk 3
      ⟨23821, 24077, 1024, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_854 :
    b6tc_00b_odBoxOk 3
      ⟨24077, 24333, 1024, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_855 :
    b6tc_00b_odBoxOk 3
      ⟨24333, 24589, 1024, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_856 :
    b6tc_00b_odBoxOk 3
      ⟨24589, 24845, 1024, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_857 :
    b6tc_00b_odBoxOk 3
      ⟨24845, 25101, 1024, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_858 :
    b6tc_00b_odBoxOk 3
      ⟨25101, 25357, 1024, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_859 :
    b6tc_00b_odBoxOk 3
      ⟨25357, 25613, 1024, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_860 :
    b6tc_00b_odBoxOk 3
      ⟨25613, 25869, 1024, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_861 :
    b6tc_00b_odBoxOk 3
      ⟨25869, 26381, 1024, 35, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_862 :
    b6tc_00b_odBoxOk 3
      ⟨26381, 26893, 1024, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_863 :
    b6tc_00b_odBoxOk 3
      ⟨26893, 27405, 1024, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_864 :
    b6tc_00b_odBoxOk 3
      ⟨27405, 27917, 1024, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_865 :
    b6tc_00b_odBoxOk 3
      ⟨27917, 28429, 1024, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_866 :
    b6tc_00b_odBoxOk 3
      ⟨28429, 28941, 1024, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_867 :
    b6tc_00b_odBoxOk 3
      ⟨28941, 29453, 1024, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_868 :
    b6tc_00b_odBoxOk 3
      ⟨29453, 29965, 1024, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_869 :
    b6tc_00b_odBoxOk 3
      ⟨29965, 30477, 1024, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_870 :
    b6tc_00b_odBoxOk 3
      ⟨30477, 30989, 1024, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_871 :
    b6tc_00b_odBoxOk 3
      ⟨30989, 31501, 1024, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_872 :
    b6tc_00b_odBoxOk 3
      ⟨31501, 32013, 1024, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_873 :
    b6tc_00b_odBoxOk 3
      ⟨32013, 32525, 1024, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_874 :
    b6tc_00b_odBoxOk 3
      ⟨32525, 33037, 1024, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_875 :
    b6tc_00b_odBoxOk 3
      ⟨33037, 33549, 1024, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_876 :
    b6tc_00b_odBoxOk 3
      ⟨33549, 34061, 1024, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_877 :
    b6tc_00b_odBoxOk 3
      ⟨34061, 34573, 1024, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_878 :
    b6tc_00b_odBoxOk 3
      ⟨34573, 35085, 1024, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_879 :
    b6tc_00b_odBoxOk 3
      ⟨35085, 35597, 1024, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_880 :
    b6tc_00b_odBoxOk 3
      ⟨35597, 36109, 1024, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_881 :
    b6tc_00b_odBoxOk 3
      ⟨36109, 36621, 1024, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_882 :
    b6tc_00b_odBoxOk 3
      ⟨36621, 37133, 1024, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_883 :
    b6tc_00b_odBoxOk 3
      ⟨37133, 37645, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_884 :
    b6tc_00b_odBoxOk 3
      ⟨37645, 38157, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_885 :
    b6tc_00b_odBoxOk 3
      ⟨38157, 38669, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_886 :
    b6tc_00b_odBoxOk 3
      ⟨38669, 39693, 1024, 23, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_887 :
    b6tc_00b_odBoxOk 3
      ⟨39693, 40717, 1024, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_888 :
    b6tc_00b_odBoxOk 3
      ⟨40717, 41741, 1024, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_889 :
    b6tc_00b_odBoxOk 3
      ⟨41741, 42765, 1024, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_890 :
    b6tc_00b_odBoxOk 3
      ⟨42765, 43789, 1024, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_891 :
    b6tc_00b_odBoxOk 3
      ⟨43789, 44813, 1024, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_892 :
    b6tc_00b_odBoxOk 3
      ⟨44813, 45837, 1024, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_893 :
    b6tc_00b_odBoxOk 3
      ⟨45837, 46861, 1024, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_894 :
    b6tc_00b_odBoxOk 3
      ⟨46861, 47885, 1024, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_895 :
    b6tc_00b_odBoxOk 3
      ⟨47885, 48909, 1024, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_896 :
    b6tc_00b_odBoxOk 3
      ⟨48909, 49933, 1024, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_897 :
    b6tc_00b_odBoxOk 3
      ⟨49933, 50957, 1024, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_898 :
    b6tc_00b_odBoxOk 3
      ⟨50957, 51981, 1024, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_899 :
    b6tc_00b_odBoxOk 3
      ⟨51981, 53005, 1024, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_900 :
    b6tc_00b_odBoxOk 3
      ⟨53005, 54029, 1024, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_901 :
    b6tc_00b_odBoxOk 3
      ⟨54029, 55053, 1024, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_902 :
    b6tc_00b_odBoxOk 3
      ⟨55053, 56077, 1024, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_903 :
    b6tc_00b_odBoxOk 3
      ⟨56077, 57101, 1024, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_904 :
    b6tc_00b_odBoxOk 3
      ⟨57101, 58125, 1024, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_905 :
    b6tc_00b_odBoxOk 3
      ⟨58125, 59149, 1024, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_906 :
    b6tc_00b_odBoxOk 3
      ⟨59149, 60173, 1024, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_907 :
    b6tc_00b_odBoxOk 3
      ⟨60173, 61440, 1024, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tc_00b_pPos b6tc_00b_pNeg b6tc_00b_pPosCol b6tc_00b_pNegCol
      82727 82734 223990 224000 160000 3
      60 1
      4632 1024 rest = true) :
    checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tc_00b_pPos b6tc_00b_pNeg b6tc_00b_pPosCol b6tc_00b_pNegCol
      82727 82734 223990 224000 160000 3
      60 1
      4 1 (b6tc_00b_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_59 <|
  hr
private theorem b6tc_00b_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tc_00b_pPos b6tc_00b_pNeg b6tc_00b_pPosCol b6tc_00b_pNegCol
      82727 82734 223990 224000 160000 3
      60 1
      4692 1024 rest = true) :
    checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tc_00b_pPos b6tc_00b_pNeg b6tc_00b_pPosCol b6tc_00b_pNegCol
      82727 82734 223990 224000 160000 3
      60 1
      4632 1024 (b6tc_00b_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_119 <|
  hr
private theorem b6tc_00b_od3_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tc_00b_pPos b6tc_00b_pNeg b6tc_00b_pPosCol b6tc_00b_pNegCol
      82727 82734 223990 224000 160000 3
      60 1
      4752 1024 rest = true) :
    checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tc_00b_pPos b6tc_00b_pNeg b6tc_00b_pPosCol b6tc_00b_pNegCol
      82727 82734 223990 224000 160000 3
      60 1
      4692 1024 (b6tc_00b_od3_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_179 <|
  hr
private theorem b6tc_00b_od3_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tc_00b_pPos b6tc_00b_pNeg b6tc_00b_pPosCol b6tc_00b_pNegCol
      82727 82734 223990 224000 160000 3
      60 1
      4819 1024 rest = true) :
    checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tc_00b_pPos b6tc_00b_pNeg b6tc_00b_pPosCol b6tc_00b_pNegCol
      82727 82734 223990 224000 160000 3
      60 1
      4752 1024 (b6tc_00b_od3_boxes_c3 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_239 <|
  hr
private theorem b6tc_00b_od3_ok_s4 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tc_00b_pPos b6tc_00b_pNeg b6tc_00b_pPosCol b6tc_00b_pNegCol
      82727 82734 223990 224000 160000 3
      60 1
      4939 1024 rest = true) :
    checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tc_00b_pPos b6tc_00b_pNeg b6tc_00b_pPosCol b6tc_00b_pNegCol
      82727 82734 223990 224000 160000 3
      60 1
      4819 1024 (b6tc_00b_od3_boxes_c4 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_240 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_241 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_242 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_243 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_244 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_245 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_246 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_247 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_248 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_249 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_250 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_251 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_252 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_253 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_254 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_255 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_256 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_257 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_258 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_259 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_260 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_261 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_262 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_263 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_264 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_265 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_266 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_267 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_268 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_269 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_270 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_271 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_272 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_273 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_274 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_275 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_276 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_277 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_278 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_279 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_280 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_281 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_282 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_283 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_284 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_285 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_286 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_287 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_288 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_289 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_290 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_291 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_292 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_293 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_294 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_295 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_296 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_297 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_298 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_299 <|
  hr
private theorem b6tc_00b_od3_ok_s5 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tc_00b_pPos b6tc_00b_pNeg b6tc_00b_pPosCol b6tc_00b_pNegCol
      82727 82734 223990 224000 160000 3
      60 1
      5629 1024 rest = true) :
    checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tc_00b_pPos b6tc_00b_pNeg b6tc_00b_pPosCol b6tc_00b_pNegCol
      82727 82734 223990 224000 160000 3
      60 1
      4939 1024 (b6tc_00b_od3_boxes_c5 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_300 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_301 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_302 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_303 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_304 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_305 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_306 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_307 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_308 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_309 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_310 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_311 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_312 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_313 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_314 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_315 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_316 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_317 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_318 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_319 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_320 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_321 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_322 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_323 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_324 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_325 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_326 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_327 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_328 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_329 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_330 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_331 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_332 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_333 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_334 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_335 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_336 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_337 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_338 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_339 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_340 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_341 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_342 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_343 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_344 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_345 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_346 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_347 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_348 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_349 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_350 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_351 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_352 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_353 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_354 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_355 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_356 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_357 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_358 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_359 <|
  hr
private theorem b6tc_00b_od3_ok_s6 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tc_00b_pPos b6tc_00b_pNeg b6tc_00b_pPosCol b6tc_00b_pNegCol
      82727 82734 223990 224000 160000 3
      60 1
      6245 1024 rest = true) :
    checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tc_00b_pPos b6tc_00b_pNeg b6tc_00b_pPosCol b6tc_00b_pNegCol
      82727 82734 223990 224000 160000 3
      60 1
      5629 1024 (b6tc_00b_od3_boxes_c6 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_360 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_361 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_362 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_363 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_364 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_365 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_366 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_367 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_368 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_369 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_370 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_371 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_372 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_373 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_374 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_375 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_376 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_377 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_378 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_379 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_380 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_381 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_382 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_383 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_384 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_385 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_386 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_387 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_388 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_389 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_390 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_391 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_392 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_393 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_394 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_395 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_396 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_397 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_398 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_399 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_400 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_401 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_402 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_403 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_404 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_405 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_406 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_407 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_408 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_409 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_410 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_411 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_412 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_413 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_414 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_415 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_416 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_417 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_418 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_419 <|
  hr
private theorem b6tc_00b_od3_ok_s7 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tc_00b_pPos b6tc_00b_pNeg b6tc_00b_pPosCol b6tc_00b_pNegCol
      82727 82734 223990 224000 160000 3
      60 1
      6733 1024 rest = true) :
    checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tc_00b_pPos b6tc_00b_pNeg b6tc_00b_pPosCol b6tc_00b_pNegCol
      82727 82734 223990 224000 160000 3
      60 1
      6245 1024 (b6tc_00b_od3_boxes_c7 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_420 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_421 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_422 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_423 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_424 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_425 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_426 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_427 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_428 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_429 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_430 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_431 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_432 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_433 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_434 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_435 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_436 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_437 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_438 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_439 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_440 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_441 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_442 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_443 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_444 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_445 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_446 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_447 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_448 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_449 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_450 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_451 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_452 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_453 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_454 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_455 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_456 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_457 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_458 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_459 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_460 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_461 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_462 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_463 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_464 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_465 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_466 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_467 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_468 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_469 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_470 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_471 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_472 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_473 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_474 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_475 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_476 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_477 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_478 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_479 <|
  hr
private theorem b6tc_00b_od3_ok_s8 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tc_00b_pPos b6tc_00b_pNeg b6tc_00b_pPosCol b6tc_00b_pNegCol
      82727 82734 223990 224000 160000 3
      60 1
      7693 1024 rest = true) :
    checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tc_00b_pPos b6tc_00b_pNeg b6tc_00b_pPosCol b6tc_00b_pNegCol
      82727 82734 223990 224000 160000 3
      60 1
      6733 1024 (b6tc_00b_od3_boxes_c8 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_480 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_481 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_482 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_483 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_484 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_485 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_486 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_487 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_488 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_489 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_490 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_491 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_492 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_493 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_494 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_495 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_496 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_497 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_498 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_499 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_500 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_501 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_502 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_503 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_504 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_505 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_506 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_507 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_508 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_509 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_510 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_511 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_512 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_513 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_514 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_515 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_516 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_517 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_518 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_519 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_520 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_521 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_522 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_523 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_524 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_525 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_526 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_527 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_528 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_529 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_530 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_531 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_532 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_533 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_534 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_535 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_536 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_537 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_538 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_539 <|
  hr
private theorem b6tc_00b_od3_ok_s9 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tc_00b_pPos b6tc_00b_pNeg b6tc_00b_pPosCol b6tc_00b_pNegCol
      82727 82734 223990 224000 160000 3
      60 1
      8653 1024 rest = true) :
    checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tc_00b_pPos b6tc_00b_pNeg b6tc_00b_pPosCol b6tc_00b_pNegCol
      82727 82734 223990 224000 160000 3
      60 1
      7693 1024 (b6tc_00b_od3_boxes_c9 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_540 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_541 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_542 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_543 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_544 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_545 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_546 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_547 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_548 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_549 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_550 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_551 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_552 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_553 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_554 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_555 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_556 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_557 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_558 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_559 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_560 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_561 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_562 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_563 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_564 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_565 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_566 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_567 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_568 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_569 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_570 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_571 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_572 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_573 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_574 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_575 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_576 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_577 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_578 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_579 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_580 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_581 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_582 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_583 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_584 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_585 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_586 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_587 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_588 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_589 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_590 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_591 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_592 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_593 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_594 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_595 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_596 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_597 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_598 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_599 <|
  hr
private theorem b6tc_00b_od3_ok_s10 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tc_00b_pPos b6tc_00b_pNeg b6tc_00b_pPosCol b6tc_00b_pNegCol
      82727 82734 223990 224000 160000 3
      60 1
      9613 1024 rest = true) :
    checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tc_00b_pPos b6tc_00b_pNeg b6tc_00b_pPosCol b6tc_00b_pNegCol
      82727 82734 223990 224000 160000 3
      60 1
      8653 1024 (b6tc_00b_od3_boxes_c10 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_600 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_601 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_602 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_603 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_604 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_605 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_606 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_607 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_608 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_609 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_610 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_611 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_612 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_613 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_614 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_615 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_616 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_617 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_618 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_619 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_620 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_621 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_622 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_623 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_624 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_625 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_626 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_627 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_628 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_629 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_630 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_631 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_632 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_633 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_634 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_635 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_636 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_637 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_638 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_639 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_640 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_641 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_642 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_643 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_644 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_645 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_646 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_647 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_648 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_649 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_650 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_651 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_652 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_653 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_654 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_655 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_656 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_657 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_658 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_659 <|
  hr
private theorem b6tc_00b_od3_ok_s11 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tc_00b_pPos b6tc_00b_pNeg b6tc_00b_pPosCol b6tc_00b_pNegCol
      82727 82734 223990 224000 160000 3
      60 1
      10573 1024 rest = true) :
    checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tc_00b_pPos b6tc_00b_pNeg b6tc_00b_pPosCol b6tc_00b_pNegCol
      82727 82734 223990 224000 160000 3
      60 1
      9613 1024 (b6tc_00b_od3_boxes_c11 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_660 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_661 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_662 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_663 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_664 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_665 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_666 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_667 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_668 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_669 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_670 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_671 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_672 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_673 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_674 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_675 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_676 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_677 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_678 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_679 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_680 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_681 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_682 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_683 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_684 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_685 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_686 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_687 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_688 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_689 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_690 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_691 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_692 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_693 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_694 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_695 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_696 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_697 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_698 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_699 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_700 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_701 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_702 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_703 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_704 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_705 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_706 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_707 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_708 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_709 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_710 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_711 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_712 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_713 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_714 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_715 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_716 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_717 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_718 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_719 <|
  hr
private theorem b6tc_00b_od3_ok_s12 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tc_00b_pPos b6tc_00b_pNeg b6tc_00b_pPosCol b6tc_00b_pNegCol
      82727 82734 223990 224000 160000 3
      60 1
      13005 1024 rest = true) :
    checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tc_00b_pPos b6tc_00b_pNeg b6tc_00b_pPosCol b6tc_00b_pNegCol
      82727 82734 223990 224000 160000 3
      60 1
      10573 1024 (b6tc_00b_od3_boxes_c12 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_720 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_721 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_722 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_723 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_724 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_725 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_726 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_727 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_728 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_729 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_730 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_731 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_732 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_733 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_734 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_735 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_736 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_737 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_738 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_739 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_740 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_741 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_742 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_743 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_744 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_745 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_746 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_747 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_748 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_749 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_750 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_751 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_752 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_753 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_754 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_755 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_756 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_757 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_758 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_759 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_760 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_761 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_762 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_763 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_764 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_765 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_766 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_767 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_768 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_769 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_770 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_771 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_772 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_773 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_774 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_775 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_776 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_777 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_778 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_779 <|
  hr
private theorem b6tc_00b_od3_ok_s13 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tc_00b_pPos b6tc_00b_pNeg b6tc_00b_pPosCol b6tc_00b_pNegCol
      82727 82734 223990 224000 160000 3
      60 1
      20493 1024 rest = true) :
    checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tc_00b_pPos b6tc_00b_pNeg b6tc_00b_pPosCol b6tc_00b_pNegCol
      82727 82734 223990 224000 160000 3
      60 1
      13005 1024 (b6tc_00b_od3_boxes_c13 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_780 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_781 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_782 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_783 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_784 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_785 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_786 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_787 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_788 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_789 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_790 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_791 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_792 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_793 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_794 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_795 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_796 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_797 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_798 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_799 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_800 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_801 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_802 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_803 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_804 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_805 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_806 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_807 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_808 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_809 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_810 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_811 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_812 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_813 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_814 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_815 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_816 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_817 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_818 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_819 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_820 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_821 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_822 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_823 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_824 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_825 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_826 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_827 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_828 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_829 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_830 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_831 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_832 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_833 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_834 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_835 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_836 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_837 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_838 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_839 <|
  hr
private theorem b6tc_00b_od3_ok_s14 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tc_00b_pPos b6tc_00b_pNeg b6tc_00b_pPosCol b6tc_00b_pNegCol
      82727 82734 223990 224000 160000 3
      60 1
      53005 1024 rest = true) :
    checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tc_00b_pPos b6tc_00b_pNeg b6tc_00b_pPosCol b6tc_00b_pNegCol
      82727 82734 223990 224000 160000 3
      60 1
      20493 1024 (b6tc_00b_od3_boxes_c14 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_840 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_841 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_842 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_843 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_844 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_845 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_846 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_847 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_848 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_849 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_850 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_851 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_852 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_853 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_854 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_855 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_856 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_857 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_858 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_859 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_860 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_861 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_862 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_863 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_864 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_865 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_866 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_867 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_868 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_869 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_870 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_871 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_872 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_873 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_874 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_875 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_876 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_877 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_878 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_879 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_880 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_881 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_882 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_883 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_884 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_885 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_886 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_887 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_888 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_889 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_890 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_891 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_892 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_893 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_894 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_895 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_896 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_897 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_898 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_899 <|
  hr
private theorem b6tc_00b_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tc_00b_pPos b6tc_00b_pNeg b6tc_00b_pPosCol b6tc_00b_pNegCol
      82727 82734 223990 224000 160000 3
      60 1
      53005 1024 b6tc_00b_od3_boxes_c15 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_900 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_901 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_902 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_903 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_904 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_905 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_906 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od3_907 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6tc_00b_od3_ok :
    checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tc_00b_pPos b6tc_00b_pNeg b6tc_00b_pPosCol b6tc_00b_pNegCol
      82727 82734 223990 224000 160000 3
      60 1
      4 1 b6tc_00b_od3_boxes = true :=
  b6tc_00b_od3_ok_s0 <|
  b6tc_00b_od3_ok_s1 <|
  b6tc_00b_od3_ok_s2 <|
  b6tc_00b_od3_ok_s3 <|
  b6tc_00b_od3_ok_s4 <|
  b6tc_00b_od3_ok_s5 <|
  b6tc_00b_od3_ok_s6 <|
  b6tc_00b_od3_ok_s7 <|
  b6tc_00b_od3_ok_s8 <|
  b6tc_00b_od3_ok_s9 <|
  b6tc_00b_od3_ok_s10 <|
  b6tc_00b_od3_ok_s11 <|
  b6tc_00b_od3_ok_s12 <|
  b6tc_00b_od3_ok_s13 <|
  b6tc_00b_od3_ok_s14 <|
  b6tc_00b_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
