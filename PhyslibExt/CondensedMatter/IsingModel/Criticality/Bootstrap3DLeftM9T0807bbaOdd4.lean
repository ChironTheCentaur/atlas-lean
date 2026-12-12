/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0807bbaCore

/-!
# Mixed Odd Chunk 4 for `[0.51675,0.517]x[1.3995,1.39975]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `m9t08_07bba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t08_07bba_od4_0 :
    m9t08_07bba_odBoxOk 4
      ⟨80, 81, 16, 55, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_1 :
    m9t08_07bba_odBoxOk 4
      ⟨81, 82, 16, 55, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_2 :
    m9t08_07bba_odBoxOk 4
      ⟨82, 83, 16, 55, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_3 :
    m9t08_07bba_odBoxOk 4
      ⟨83, 84, 16, 55, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_4 :
    m9t08_07bba_odBoxOk 4
      ⟨84, 85, 16, 55, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_5 :
    m9t08_07bba_odBoxOk 4
      ⟨85, 86, 16, 55, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_6 :
    m9t08_07bba_odBoxOk 4
      ⟨86, 87, 16, 55, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_7 :
    m9t08_07bba_odBoxOk 4
      ⟨87, 88, 16, 55, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_8 :
    m9t08_07bba_odBoxOk 4
      ⟨176, 177, 32, 55, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_9 :
    m9t08_07bba_odBoxOk 4
      ⟨177, 178, 32, 55, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_10 :
    m9t08_07bba_odBoxOk 4
      ⟨178, 179, 32, 55, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_11 :
    m9t08_07bba_odBoxOk 4
      ⟨179, 180, 32, 55, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_12 :
    m9t08_07bba_odBoxOk 4
      ⟨180, 181, 32, 55, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_13 :
    m9t08_07bba_odBoxOk 4
      ⟨181, 182, 32, 55, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_14 :
    m9t08_07bba_odBoxOk 4
      ⟨182, 183, 32, 55, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_15 :
    m9t08_07bba_odBoxOk 4
      ⟨183, 184, 32, 55, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_16 :
    m9t08_07bba_odBoxOk 4
      ⟨184, 185, 32, 55, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_17 :
    m9t08_07bba_odBoxOk 4
      ⟨185, 186, 32, 55, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_18 :
    m9t08_07bba_odBoxOk 4
      ⟨186, 187, 32, 55, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_19 :
    m9t08_07bba_odBoxOk 4
      ⟨187, 188, 32, 55, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_20 :
    m9t08_07bba_odBoxOk 4
      ⟨188, 189, 32, 55, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_21 :
    m9t08_07bba_odBoxOk 4
      ⟨189, 190, 32, 55, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_22 :
    m9t08_07bba_odBoxOk 4
      ⟨190, 191, 32, 55, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_23 :
    m9t08_07bba_odBoxOk 4
      ⟨382, 383, 64, 55, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_24 :
    m9t08_07bba_odBoxOk 4
      ⟨383, 384, 64, 55, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_25 :
    m9t08_07bba_odBoxOk 4
      ⟨384, 385, 64, 54, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_26 :
    m9t08_07bba_odBoxOk 4
      ⟨385, 386, 64, 54, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_27 :
    m9t08_07bba_odBoxOk 4
      ⟨386, 387, 64, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_28 :
    m9t08_07bba_odBoxOk 4
      ⟨387, 388, 64, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_29 :
    m9t08_07bba_odBoxOk 4
      ⟨776, 777, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_30 :
    m9t08_07bba_odBoxOk 4
      ⟨777, 778, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_31 :
    m9t08_07bba_odBoxOk 4
      ⟨778, 779, 128, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_32 :
    m9t08_07bba_odBoxOk 4
      ⟨779, 780, 128, 54, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_33 :
    m9t08_07bba_odBoxOk 4
      ⟨1560, 1561, 256, 60, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_34 :
    m9t08_07bba_odBoxOk 4
      ⟨1561, 1562, 256, 60, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_35 :
    m9t08_07bba_odBoxOk 4
      ⟨1562, 1563, 256, 60, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_36 :
    m9t08_07bba_odBoxOk 4
      ⟨1563, 1564, 256, 60, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_37 :
    m9t08_07bba_odBoxOk 4
      ⟨3128, 3129, 512, 60, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_38 :
    m9t08_07bba_odBoxOk 4
      ⟨3129, 3130, 512, 60, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_39 :
    m9t08_07bba_odBoxOk 4
      ⟨3130, 3131, 512, 60, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_40 :
    m9t08_07bba_odBoxOk 4
      ⟨3131, 3132, 512, 60, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_41 :
    m9t08_07bba_odBoxOk 4
      ⟨3132, 3133, 512, 60, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_42 :
    m9t08_07bba_odBoxOk 4
      ⟨3133, 3135, 512, 60, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_43 :
    m9t08_07bba_odBoxOk 4
      ⟨3135, 3137, 512, 60, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_44 :
    m9t08_07bba_odBoxOk 4
      ⟨3137, 3139, 512, 60, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_45 :
    m9t08_07bba_odBoxOk 4
      ⟨3139, 3143, 512, 54, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_46 :
    m9t08_07bba_odBoxOk 4
      ⟨3143, 3147, 512, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_47 :
    m9t08_07bba_odBoxOk 4
      ⟨3147, 3151, 512, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_48 :
    m9t08_07bba_odBoxOk 4
      ⟨3151, 3155, 512, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_49 :
    m9t08_07bba_odBoxOk 4
      ⟨3155, 3163, 512, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_50 :
    m9t08_07bba_odBoxOk 4
      ⟨3163, 3171, 512, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_51 :
    m9t08_07bba_odBoxOk 4
      ⟨3171, 3179, 512, 54, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_52 :
    m9t08_07bba_odBoxOk 4
      ⟨3179, 3187, 512, 54, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_53 :
    m9t08_07bba_odBoxOk 4
      ⟨3187, 3195, 512, 54, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_54 :
    m9t08_07bba_odBoxOk 4
      ⟨3195, 3211, 512, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_55 :
    m9t08_07bba_odBoxOk 4
      ⟨3211, 3227, 512, 54, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_56 :
    m9t08_07bba_odBoxOk 4
      ⟨3227, 3243, 512, 54, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_57 :
    m9t08_07bba_odBoxOk 4
      ⟨3243, 3259, 512, 54, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_58 :
    m9t08_07bba_odBoxOk 4
      ⟨3259, 3275, 512, 54, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_59 :
    m9t08_07bba_odBoxOk 4
      ⟨3275, 3291, 512, 54, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_60 :
    m9t08_07bba_odBoxOk 4
      ⟨3291, 3307, 512, 54, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_61 :
    m9t08_07bba_odBoxOk 4
      ⟨3307, 3323, 512, 54, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_62 :
    m9t08_07bba_odBoxOk 4
      ⟨3323, 3355, 512, 54, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_63 :
    m9t08_07bba_odBoxOk 4
      ⟨3355, 3387, 512, 54, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_64 :
    m9t08_07bba_odBoxOk 4
      ⟨3387, 3419, 512, 54, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_65 :
    m9t08_07bba_odBoxOk 4
      ⟨3419, 3451, 512, 54, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_66 :
    m9t08_07bba_odBoxOk 4
      ⟨3451, 3483, 512, 54, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_67 :
    m9t08_07bba_odBoxOk 4
      ⟨3483, 3515, 512, 54, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_68 :
    m9t08_07bba_odBoxOk 4
      ⟨3515, 3547, 512, 54, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_69 :
    m9t08_07bba_odBoxOk 4
      ⟨3547, 3579, 512, 54, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_70 :
    m9t08_07bba_odBoxOk 4
      ⟨3579, 3611, 512, 54, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_71 :
    m9t08_07bba_odBoxOk 4
      ⟨3611, 3643, 512, 53, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_72 :
    m9t08_07bba_odBoxOk 4
      ⟨3643, 3675, 512, 53, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_73 :
    m9t08_07bba_odBoxOk 4
      ⟨3675, 3707, 512, 53, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_74 :
    m9t08_07bba_odBoxOk 4
      ⟨3707, 3739, 512, 53, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_75 :
    m9t08_07bba_odBoxOk 4
      ⟨3739, 3771, 512, 53, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_76 :
    m9t08_07bba_odBoxOk 4
      ⟨3771, 3803, 512, 53, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_77 :
    m9t08_07bba_odBoxOk 4
      ⟨3803, 3867, 512, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_78 :
    m9t08_07bba_odBoxOk 4
      ⟨3867, 3931, 512, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_79 :
    m9t08_07bba_odBoxOk 4
      ⟨3931, 3995, 512, 53, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_80 :
    m9t08_07bba_odBoxOk 4
      ⟨3995, 4059, 512, 53, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_81 :
    m9t08_07bba_odBoxOk 4
      ⟨4059, 4123, 512, 53, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_82 :
    m9t08_07bba_odBoxOk 4
      ⟨4123, 4187, 512, 52, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_83 :
    m9t08_07bba_odBoxOk 4
      ⟨4187, 4251, 512, 52, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_84 :
    m9t08_07bba_odBoxOk 4
      ⟨4251, 4315, 512, 52, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_85 :
    m9t08_07bba_odBoxOk 4
      ⟨4315, 4379, 512, 52, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_86 :
    m9t08_07bba_odBoxOk 4
      ⟨4379, 4443, 512, 52, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_87 :
    m9t08_07bba_odBoxOk 4
      ⟨4443, 4507, 512, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_88 :
    m9t08_07bba_odBoxOk 4
      ⟨4507, 4539, 512, 52, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_89 :
    m9t08_07bba_odBoxOk 4
      ⟨4539, 4571, 512, 52, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_90 :
    m9t08_07bba_odBoxOk 4
      ⟨4571, 4603, 512, 52, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_91 :
    m9t08_07bba_odBoxOk 4
      ⟨4603, 4635, 512, 52, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_92 :
    m9t08_07bba_odBoxOk 4
      ⟨4635, 4667, 512, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_93 :
    m9t08_07bba_odBoxOk 4
      ⟨4667, 4699, 512, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_94 :
    m9t08_07bba_odBoxOk 4
      ⟨4699, 4731, 512, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_95 :
    m9t08_07bba_odBoxOk 4
      ⟨4731, 4763, 512, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_96 :
    m9t08_07bba_odBoxOk 4
      ⟨4763, 4795, 512, 51, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_97 :
    m9t08_07bba_odBoxOk 4
      ⟨4795, 4827, 512, 51, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_98 :
    m9t08_07bba_odBoxOk 4
      ⟨4827, 4859, 512, 51, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_99 :
    m9t08_07bba_odBoxOk 4
      ⟨4859, 4891, 512, 51, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_100 :
    m9t08_07bba_odBoxOk 4
      ⟨4891, 4923, 512, 51, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_101 :
    m9t08_07bba_odBoxOk 4
      ⟨4923, 4955, 512, 51, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_102 :
    m9t08_07bba_odBoxOk 4
      ⟨4955, 4987, 512, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_103 :
    m9t08_07bba_odBoxOk 4
      ⟨4987, 5019, 512, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_104 :
    m9t08_07bba_odBoxOk 4
      ⟨5019, 5035, 512, 51, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_105 :
    m9t08_07bba_odBoxOk 4
      ⟨5035, 5051, 512, 51, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_106 :
    m9t08_07bba_odBoxOk 4
      ⟨5051, 5067, 512, 51, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_107 :
    m9t08_07bba_odBoxOk 4
      ⟨5067, 5083, 512, 51, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_108 :
    m9t08_07bba_odBoxOk 4
      ⟨5083, 5099, 512, 51, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_109 :
    m9t08_07bba_odBoxOk 4
      ⟨5099, 5115, 512, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_110 :
    m9t08_07bba_odBoxOk 4
      ⟨5115, 5131, 512, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_111 :
    m9t08_07bba_odBoxOk 4
      ⟨5131, 5147, 512, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_112 :
    m9t08_07bba_odBoxOk 4
      ⟨5147, 5163, 512, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_113 :
    m9t08_07bba_odBoxOk 4
      ⟨5163, 5179, 512, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_114 :
    m9t08_07bba_odBoxOk 4
      ⟨5179, 5195, 512, 50, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_115 :
    m9t08_07bba_odBoxOk 4
      ⟨5195, 5203, 512, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_116 :
    m9t08_07bba_odBoxOk 4
      ⟨5203, 5211, 512, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_117 :
    m9t08_07bba_odBoxOk 4
      ⟨5211, 5219, 512, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_118 :
    m9t08_07bba_odBoxOk 4
      ⟨5219, 5227, 512, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_119 :
    m9t08_07bba_odBoxOk 4
      ⟨5227, 5235, 512, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_120 :
    m9t08_07bba_odBoxOk 4
      ⟨5235, 5243, 512, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_121 :
    m9t08_07bba_odBoxOk 4
      ⟨5243, 5251, 512, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_122 :
    m9t08_07bba_odBoxOk 4
      ⟨5251, 5259, 512, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_123 :
    m9t08_07bba_odBoxOk 4
      ⟨5259, 5267, 512, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_124 :
    m9t08_07bba_odBoxOk 4
      ⟨5267, 5275, 512, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_125 :
    m9t08_07bba_odBoxOk 4
      ⟨5275, 5291, 512, 50, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_126 :
    m9t08_07bba_odBoxOk 4
      ⟨5291, 5307, 512, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_127 :
    m9t08_07bba_odBoxOk 4
      ⟨5307, 5323, 512, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_128 :
    m9t08_07bba_odBoxOk 4
      ⟨5323, 5339, 512, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_129 :
    m9t08_07bba_odBoxOk 4
      ⟨5339, 5355, 512, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_130 :
    m9t08_07bba_odBoxOk 4
      ⟨5355, 5371, 512, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_131 :
    m9t08_07bba_odBoxOk 4
      ⟨5371, 5387, 512, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_132 :
    m9t08_07bba_odBoxOk 4
      ⟨5387, 5403, 512, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_133 :
    m9t08_07bba_odBoxOk 4
      ⟨5403, 5419, 512, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_134 :
    m9t08_07bba_odBoxOk 4
      ⟨5419, 5451, 512, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_135 :
    m9t08_07bba_odBoxOk 4
      ⟨5451, 5483, 512, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_136 :
    m9t08_07bba_odBoxOk 4
      ⟨5483, 5515, 512, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_137 :
    m9t08_07bba_odBoxOk 4
      ⟨5515, 5547, 512, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_138 :
    m9t08_07bba_odBoxOk 4
      ⟨5547, 5579, 512, 50, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_139 :
    m9t08_07bba_odBoxOk 4
      ⟨5579, 5611, 512, 50, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_140 :
    m9t08_07bba_odBoxOk 4
      ⟨5611, 5643, 512, 50, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_141 :
    m9t08_07bba_odBoxOk 4
      ⟨5643, 5675, 512, 49, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_142 :
    m9t08_07bba_odBoxOk 4
      ⟨5675, 5707, 512, 49, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_143 :
    m9t08_07bba_odBoxOk 4
      ⟨5707, 5739, 512, 49, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_144 :
    m9t08_07bba_odBoxOk 4
      ⟨5739, 5803, 512, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_145 :
    m9t08_07bba_odBoxOk 4
      ⟨5803, 5867, 512, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_146 :
    m9t08_07bba_odBoxOk 4
      ⟨5867, 5931, 512, 49, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_147 :
    m9t08_07bba_odBoxOk 4
      ⟨5931, 5995, 512, 49, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_148 :
    m9t08_07bba_odBoxOk 4
      ⟨5995, 6059, 512, 49, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_149 :
    m9t08_07bba_odBoxOk 4
      ⟨6059, 6123, 512, 49, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_150 :
    m9t08_07bba_odBoxOk 4
      ⟨6123, 6187, 512, 49, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_151 :
    m9t08_07bba_odBoxOk 4
      ⟨6187, 6251, 512, 48, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_152 :
    m9t08_07bba_odBoxOk 4
      ⟨6251, 6315, 512, 48, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_153 :
    m9t08_07bba_odBoxOk 4
      ⟨6315, 6379, 512, 48, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_154 :
    m9t08_07bba_odBoxOk 4
      ⟨6379, 6443, 512, 48, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_155 :
    m9t08_07bba_odBoxOk 4
      ⟨6443, 6507, 512, 48, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_156 :
    m9t08_07bba_odBoxOk 4
      ⟨6507, 6635, 512, 48, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_157 :
    m9t08_07bba_odBoxOk 4
      ⟨6635, 6763, 512, 48, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_158 :
    m9t08_07bba_odBoxOk 4
      ⟨6763, 6891, 512, 47, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_159 :
    m9t08_07bba_odBoxOk 4
      ⟨6891, 7019, 512, 47, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_160 :
    m9t08_07bba_odBoxOk 4
      ⟨7019, 7147, 512, 47, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_161 :
    m9t08_07bba_odBoxOk 4
      ⟨7147, 7275, 512, 47, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_162 :
    m9t08_07bba_odBoxOk 4
      ⟨7275, 7403, 512, 46, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_163 :
    m9t08_07bba_odBoxOk 4
      ⟨7403, 7531, 512, 46, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_164 :
    m9t08_07bba_odBoxOk 4
      ⟨7531, 7659, 512, 46, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_165 :
    m9t08_07bba_odBoxOk 4
      ⟨7659, 7787, 512, 46, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_166 :
    m9t08_07bba_odBoxOk 4
      ⟨7787, 7915, 512, 45, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_167 :
    m9t08_07bba_odBoxOk 4
      ⟨7915, 8043, 512, 45, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_168 :
    m9t08_07bba_odBoxOk 4
      ⟨8043, 8171, 512, 45, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_169 :
    m9t08_07bba_odBoxOk 4
      ⟨8171, 8299, 512, 45, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_170 :
    m9t08_07bba_odBoxOk 4
      ⟨8299, 8555, 512, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_171 :
    m9t08_07bba_odBoxOk 4
      ⟨8555, 8811, 512, 44, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_172 :
    m9t08_07bba_odBoxOk 4
      ⟨8811, 9067, 512, 43, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_173 :
    m9t08_07bba_odBoxOk 4
      ⟨9067, 9323, 512, 43, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_174 :
    m9t08_07bba_odBoxOk 4
      ⟨9323, 9579, 512, 42, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_175 :
    m9t08_07bba_odBoxOk 4
      ⟨9579, 9835, 512, 42, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_176 :
    m9t08_07bba_odBoxOk 4
      ⟨9835, 10091, 512, 41, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_177 :
    m9t08_07bba_odBoxOk 4
      ⟨10091, 10347, 512, 41, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_178 :
    m9t08_07bba_odBoxOk 4
      ⟨10347, 10603, 512, 40, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_179 :
    m9t08_07bba_odBoxOk 4
      ⟨10603, 10859, 512, 40, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_180 :
    m9t08_07bba_odBoxOk 4
      ⟨10859, 11115, 512, 39, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_181 :
    m9t08_07bba_odBoxOk 4
      ⟨11115, 11371, 512, 39, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_182 :
    m9t08_07bba_odBoxOk 4
      ⟨11371, 11627, 512, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_183 :
    m9t08_07bba_odBoxOk 4
      ⟨11627, 11883, 512, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_184 :
    m9t08_07bba_odBoxOk 4
      ⟨11883, 12139, 512, 37, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_185 :
    m9t08_07bba_odBoxOk 4
      ⟨12139, 12395, 512, 37, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_186 :
    m9t08_07bba_odBoxOk 4
      ⟨12395, 12907, 512, 36, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_187 :
    m9t08_07bba_odBoxOk 4
      ⟨12907, 13419, 512, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_188 :
    m9t08_07bba_odBoxOk 4
      ⟨13419, 13931, 512, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_189 :
    m9t08_07bba_odBoxOk 4
      ⟨13931, 14443, 512, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_190 :
    m9t08_07bba_odBoxOk 4
      ⟨14443, 14955, 512, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_191 :
    m9t08_07bba_odBoxOk 4
      ⟨14955, 15467, 512, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_192 :
    m9t08_07bba_odBoxOk 4
      ⟨15467, 15979, 512, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_193 :
    m9t08_07bba_odBoxOk 4
      ⟨15979, 16491, 512, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_194 :
    m9t08_07bba_odBoxOk 4
      ⟨16491, 17003, 512, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_195 :
    m9t08_07bba_odBoxOk 4
      ⟨17003, 17515, 512, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_196 :
    m9t08_07bba_odBoxOk 4
      ⟨17515, 18027, 512, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_197 :
    m9t08_07bba_odBoxOk 4
      ⟨18027, 18539, 512, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_198 :
    m9t08_07bba_odBoxOk 4
      ⟨18539, 19051, 512, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_199 :
    m9t08_07bba_odBoxOk 4
      ⟨19051, 19563, 512, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_200 :
    m9t08_07bba_odBoxOk 4
      ⟨19563, 20075, 512, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_201 :
    m9t08_07bba_odBoxOk 4
      ⟨20075, 20587, 512, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_202 :
    m9t08_07bba_odBoxOk 4
      ⟨20587, 21099, 512, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_203 :
    m9t08_07bba_odBoxOk 4
      ⟨21099, 21611, 512, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_204 :
    m9t08_07bba_odBoxOk 4
      ⟨21611, 22635, 512, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_205 :
    m9t08_07bba_odBoxOk 4
      ⟨22635, 23659, 512, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_206 :
    m9t08_07bba_odBoxOk 4
      ⟨23659, 24683, 512, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_207 :
    m9t08_07bba_odBoxOk 4
      ⟨24683, 25707, 512, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_208 :
    m9t08_07bba_odBoxOk 4
      ⟨25707, 26731, 512, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_209 :
    m9t08_07bba_odBoxOk 4
      ⟨26731, 27755, 512, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_210 :
    m9t08_07bba_odBoxOk 4
      ⟨27755, 28779, 512, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_211 :
    m9t08_07bba_odBoxOk 4
      ⟨57558, 59499, 1024, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_212 :
    m9t08_07bba_odBoxOk 4
      ⟨59499, 61440, 1024, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_07bba_pPos m9t08_07bba_pNeg m9t08_07bba_pPosCol m9t08_07bba_pNegCol
      2067 2068 5598 5599 4000 4
      60 1
      3291 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_07bba_pPos m9t08_07bba_pNeg m9t08_07bba_pPosCol m9t08_07bba_pNegCol
      2067 2068 5598 5599 4000 4
      60 1
      5 1 (m9t08_07bba_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_59 <|
  hr
private theorem m9t08_07bba_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_07bba_pPos m9t08_07bba_pNeg m9t08_07bba_pPosCol m9t08_07bba_pNegCol
      2067 2068 5598 5599 4000 4
      60 1
      5235 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_07bba_pPos m9t08_07bba_pNeg m9t08_07bba_pPosCol m9t08_07bba_pNegCol
      2067 2068 5598 5599 4000 4
      60 1
      3291 512 (m9t08_07bba_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_119 <|
  hr
private theorem m9t08_07bba_od4_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_07bba_pPos m9t08_07bba_pNeg m9t08_07bba_pPosCol m9t08_07bba_pNegCol
      2067 2068 5598 5599 4000 4
      60 1
      10859 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_07bba_pPos m9t08_07bba_pNeg m9t08_07bba_pPosCol m9t08_07bba_pNegCol
      2067 2068 5598 5599 4000 4
      60 1
      5235 512 (m9t08_07bba_od4_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_179 <|
  hr
private theorem m9t08_07bba_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_07bba_pPos m9t08_07bba_pNeg m9t08_07bba_pPosCol m9t08_07bba_pNegCol
      2067 2068 5598 5599 4000 4
      60 1
      10859 512 m9t08_07bba_od4_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od4_212 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t08_07bba_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_07bba_pPos m9t08_07bba_pNeg m9t08_07bba_pPosCol m9t08_07bba_pNegCol
      2067 2068 5598 5599 4000 4
      60 1
      5 1 m9t08_07bba_od4_boxes = true :=
  m9t08_07bba_od4_ok_s0 <|
  m9t08_07bba_od4_ok_s1 <|
  m9t08_07bba_od4_ok_s2 <|
  m9t08_07bba_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
