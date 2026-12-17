/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R4CZ00Core

/-!
# Mixed Even Chunk 3 for `[0.51735,0.5177]x[1.399,1.3991]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `b6r4cz_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r4cz_00_ev6_0 :
    b6r4cz_00_evBoxOk 6 ⟨1792, 1793, 256, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_1 :
    b6r4cz_00_evBoxOk 6 ⟨1793, 1795, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_2 :
    b6r4cz_00_evBoxOk 6 ⟨1795, 1796, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_3 :
    b6r4cz_00_evBoxOk 6 ⟨1796, 1797, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_4 :
    b6r4cz_00_evBoxOk 6 ⟨1797, 1798, 256, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_5 :
    b6r4cz_00_evBoxOk 6 ⟨3596, 3597, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_6 :
    b6r4cz_00_evBoxOk 6 ⟨3597, 3598, 512, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_7 :
    b6r4cz_00_evBoxOk 6 ⟨3598, 3599, 512, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_8 :
    b6r4cz_00_evBoxOk 6 ⟨7198, 7199, 1024, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_9 :
    b6r4cz_00_evBoxOk 6 ⟨7199, 7200, 1024, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_10 :
    b6r4cz_00_evBoxOk 6 ⟨7200, 7201, 1024, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_11 :
    b6r4cz_00_evBoxOk 6 ⟨7201, 7203, 1024, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_12 :
    b6r4cz_00_evBoxOk 6 ⟨7203, 7205, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_13 :
    b6r4cz_00_evBoxOk 6 ⟨7205, 7209, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_14 :
    b6r4cz_00_evBoxOk 6 ⟨7209, 7213, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_15 :
    b6r4cz_00_evBoxOk 6 ⟨7213, 7217, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_16 :
    b6r4cz_00_evBoxOk 6 ⟨7217, 7225, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_17 :
    b6r4cz_00_evBoxOk 6 ⟨7225, 7233, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_18 :
    b6r4cz_00_evBoxOk 6 ⟨7233, 7241, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_19 :
    b6r4cz_00_evBoxOk 6 ⟨7241, 7257, 1024, 21, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_20 :
    b6r4cz_00_evBoxOk 6 ⟨7257, 7273, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_21 :
    b6r4cz_00_evBoxOk 6 ⟨7273, 7289, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_22 :
    b6r4cz_00_evBoxOk 6 ⟨7289, 7305, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_23 :
    b6r4cz_00_evBoxOk 6 ⟨7305, 7321, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_24 :
    b6r4cz_00_evBoxOk 6 ⟨7321, 7337, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_25 :
    b6r4cz_00_evBoxOk 6 ⟨7337, 7353, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_26 :
    b6r4cz_00_evBoxOk 6 ⟨7353, 7369, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_27 :
    b6r4cz_00_evBoxOk 6 ⟨7369, 7401, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_28 :
    b6r4cz_00_evBoxOk 6 ⟨7401, 7433, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_29 :
    b6r4cz_00_evBoxOk 6 ⟨7433, 7465, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_30 :
    b6r4cz_00_evBoxOk 6 ⟨7465, 7497, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_31 :
    b6r4cz_00_evBoxOk 6 ⟨7497, 7529, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_32 :
    b6r4cz_00_evBoxOk 6 ⟨7529, 7561, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_33 :
    b6r4cz_00_evBoxOk 6 ⟨7561, 7593, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_34 :
    b6r4cz_00_evBoxOk 6 ⟨7593, 7625, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_35 :
    b6r4cz_00_evBoxOk 6 ⟨7625, 7657, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_36 :
    b6r4cz_00_evBoxOk 6 ⟨7657, 7689, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_37 :
    b6r4cz_00_evBoxOk 6 ⟨7689, 7721, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_38 :
    b6r4cz_00_evBoxOk 6 ⟨7721, 7753, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_39 :
    b6r4cz_00_evBoxOk 6 ⟨7753, 7785, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_40 :
    b6r4cz_00_evBoxOk 6 ⟨7785, 7817, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_41 :
    b6r4cz_00_evBoxOk 6 ⟨7817, 7849, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_42 :
    b6r4cz_00_evBoxOk 6 ⟨7849, 7881, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_43 :
    b6r4cz_00_evBoxOk 6 ⟨7881, 7913, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_44 :
    b6r4cz_00_evBoxOk 6 ⟨7913, 7945, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_45 :
    b6r4cz_00_evBoxOk 6 ⟨7945, 7977, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_46 :
    b6r4cz_00_evBoxOk 6 ⟨7977, 8009, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_47 :
    b6r4cz_00_evBoxOk 6 ⟨8009, 8041, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_48 :
    b6r4cz_00_evBoxOk 6 ⟨8041, 8073, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_49 :
    b6r4cz_00_evBoxOk 6 ⟨8073, 8105, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_50 :
    b6r4cz_00_evBoxOk 6 ⟨8105, 8137, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_51 :
    b6r4cz_00_evBoxOk 6 ⟨8137, 8169, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_52 :
    b6r4cz_00_evBoxOk 6 ⟨8169, 8201, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_53 :
    b6r4cz_00_evBoxOk 6 ⟨8201, 8233, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_54 :
    b6r4cz_00_evBoxOk 6 ⟨8233, 8265, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_55 :
    b6r4cz_00_evBoxOk 6 ⟨8265, 8297, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_56 :
    b6r4cz_00_evBoxOk 6 ⟨8297, 8329, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_57 :
    b6r4cz_00_evBoxOk 6 ⟨8329, 8361, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_58 :
    b6r4cz_00_evBoxOk 6 ⟨8361, 8393, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_59 :
    b6r4cz_00_evBoxOk 6 ⟨8393, 8425, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_60 :
    b6r4cz_00_evBoxOk 6 ⟨8425, 8457, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_61 :
    b6r4cz_00_evBoxOk 6 ⟨8457, 8473, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_62 :
    b6r4cz_00_evBoxOk 6 ⟨8473, 8489, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_63 :
    b6r4cz_00_evBoxOk 6 ⟨8489, 8505, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_64 :
    b6r4cz_00_evBoxOk 6 ⟨8505, 8521, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_65 :
    b6r4cz_00_evBoxOk 6 ⟨8521, 8537, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_66 :
    b6r4cz_00_evBoxOk 6 ⟨8537, 8553, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_67 :
    b6r4cz_00_evBoxOk 6 ⟨8553, 8569, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_68 :
    b6r4cz_00_evBoxOk 6 ⟨8569, 8585, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_69 :
    b6r4cz_00_evBoxOk 6 ⟨8585, 8601, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_70 :
    b6r4cz_00_evBoxOk 6 ⟨8601, 8617, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_71 :
    b6r4cz_00_evBoxOk 6 ⟨8617, 8633, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_72 :
    b6r4cz_00_evBoxOk 6 ⟨8633, 8649, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_73 :
    b6r4cz_00_evBoxOk 6 ⟨8649, 8665, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_74 :
    b6r4cz_00_evBoxOk 6 ⟨8665, 8681, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_75 :
    b6r4cz_00_evBoxOk 6 ⟨8681, 8697, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_76 :
    b6r4cz_00_evBoxOk 6 ⟨8697, 8713, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_77 :
    b6r4cz_00_evBoxOk 6 ⟨8713, 8729, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_78 :
    b6r4cz_00_evBoxOk 6 ⟨8729, 8737, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_79 :
    b6r4cz_00_evBoxOk 6 ⟨8737, 8745, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_80 :
    b6r4cz_00_evBoxOk 6 ⟨8745, 8753, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_81 :
    b6r4cz_00_evBoxOk 6 ⟨8753, 8761, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_82 :
    b6r4cz_00_evBoxOk 6 ⟨8761, 8769, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_83 :
    b6r4cz_00_evBoxOk 6 ⟨8769, 8777, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_84 :
    b6r4cz_00_evBoxOk 6 ⟨8777, 8785, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_85 :
    b6r4cz_00_evBoxOk 6 ⟨8785, 8793, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_86 :
    b6r4cz_00_evBoxOk 6 ⟨8793, 8801, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_87 :
    b6r4cz_00_evBoxOk 6 ⟨8801, 8809, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_88 :
    b6r4cz_00_evBoxOk 6 ⟨8809, 8817, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_89 :
    b6r4cz_00_evBoxOk 6 ⟨8817, 8825, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_90 :
    b6r4cz_00_evBoxOk 6 ⟨8825, 8833, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_91 :
    b6r4cz_00_evBoxOk 6 ⟨8833, 8841, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_92 :
    b6r4cz_00_evBoxOk 6 ⟨8841, 8849, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_93 :
    b6r4cz_00_evBoxOk 6 ⟨8849, 8857, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_94 :
    b6r4cz_00_evBoxOk 6 ⟨8857, 8865, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_95 :
    b6r4cz_00_evBoxOk 6 ⟨8865, 8873, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_96 :
    b6r4cz_00_evBoxOk 6 ⟨8873, 8881, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_97 :
    b6r4cz_00_evBoxOk 6 ⟨8881, 8889, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_98 :
    b6r4cz_00_evBoxOk 6 ⟨8889, 8897, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_99 :
    b6r4cz_00_evBoxOk 6 ⟨8897, 8905, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_100 :
    b6r4cz_00_evBoxOk 6 ⟨8905, 8913, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_101 :
    b6r4cz_00_evBoxOk 6 ⟨8913, 8921, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_102 :
    b6r4cz_00_evBoxOk 6 ⟨8921, 8929, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_103 :
    b6r4cz_00_evBoxOk 6 ⟨8929, 8945, 1024, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_104 :
    b6r4cz_00_evBoxOk 6 ⟨8945, 8961, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_105 :
    b6r4cz_00_evBoxOk 6 ⟨8961, 8977, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_106 :
    b6r4cz_00_evBoxOk 6 ⟨8977, 8993, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_107 :
    b6r4cz_00_evBoxOk 6 ⟨8993, 9009, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_108 :
    b6r4cz_00_evBoxOk 6 ⟨9009, 9025, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_109 :
    b6r4cz_00_evBoxOk 6 ⟨9025, 9041, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_110 :
    b6r4cz_00_evBoxOk 6 ⟨9041, 9057, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_111 :
    b6r4cz_00_evBoxOk 6 ⟨9057, 9073, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_112 :
    b6r4cz_00_evBoxOk 6 ⟨9073, 9089, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_113 :
    b6r4cz_00_evBoxOk 6 ⟨9089, 9105, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_114 :
    b6r4cz_00_evBoxOk 6 ⟨9105, 9121, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_115 :
    b6r4cz_00_evBoxOk 6 ⟨9121, 9137, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_116 :
    b6r4cz_00_evBoxOk 6 ⟨9137, 9169, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_117 :
    b6r4cz_00_evBoxOk 6 ⟨9169, 9201, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_118 :
    b6r4cz_00_evBoxOk 6 ⟨9201, 9233, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_119 :
    b6r4cz_00_evBoxOk 6 ⟨9233, 9265, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_120 :
    b6r4cz_00_evBoxOk 6 ⟨9265, 9297, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_121 :
    b6r4cz_00_evBoxOk 6 ⟨9297, 9329, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_122 :
    b6r4cz_00_evBoxOk 6 ⟨9329, 9361, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_123 :
    b6r4cz_00_evBoxOk 6 ⟨9361, 9393, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_124 :
    b6r4cz_00_evBoxOk 6 ⟨9393, 9425, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_125 :
    b6r4cz_00_evBoxOk 6 ⟨9425, 9457, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_126 :
    b6r4cz_00_evBoxOk 6 ⟨9457, 9489, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_127 :
    b6r4cz_00_evBoxOk 6 ⟨9489, 9521, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_128 :
    b6r4cz_00_evBoxOk 6 ⟨9521, 9553, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_129 :
    b6r4cz_00_evBoxOk 6 ⟨9553, 9585, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_130 :
    b6r4cz_00_evBoxOk 6 ⟨9585, 9617, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_131 :
    b6r4cz_00_evBoxOk 6 ⟨9617, 9649, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_132 :
    b6r4cz_00_evBoxOk 6 ⟨9649, 9681, 1024, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_133 :
    b6r4cz_00_evBoxOk 6 ⟨9681, 9713, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_134 :
    b6r4cz_00_evBoxOk 6 ⟨9713, 9745, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_135 :
    b6r4cz_00_evBoxOk 6 ⟨9745, 9777, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_136 :
    b6r4cz_00_evBoxOk 6 ⟨9777, 9809, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_137 :
    b6r4cz_00_evBoxOk 6 ⟨9809, 9841, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_138 :
    b6r4cz_00_evBoxOk 6 ⟨9841, 9873, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_139 :
    b6r4cz_00_evBoxOk 6 ⟨9873, 9905, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_140 :
    b6r4cz_00_evBoxOk 6 ⟨9905, 9937, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_141 :
    b6r4cz_00_evBoxOk 6 ⟨9937, 9969, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_142 :
    b6r4cz_00_evBoxOk 6 ⟨9969, 10001, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_143 :
    b6r4cz_00_evBoxOk 6 ⟨10001, 10033, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_144 :
    b6r4cz_00_evBoxOk 6 ⟨10033, 10065, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_145 :
    b6r4cz_00_evBoxOk 6 ⟨10065, 10081, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_146 :
    b6r4cz_00_evBoxOk 6 ⟨10081, 10097, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_147 :
    b6r4cz_00_evBoxOk 6 ⟨10097, 10113, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_148 :
    b6r4cz_00_evBoxOk 6 ⟨10113, 10129, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_149 :
    b6r4cz_00_evBoxOk 6 ⟨10129, 10145, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_150 :
    b6r4cz_00_evBoxOk 6 ⟨10145, 10161, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_151 :
    b6r4cz_00_evBoxOk 6 ⟨10161, 10177, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_152 :
    b6r4cz_00_evBoxOk 6 ⟨10177, 10193, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_153 :
    b6r4cz_00_evBoxOk 6 ⟨10193, 10209, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_154 :
    b6r4cz_00_evBoxOk 6 ⟨10209, 10225, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_155 :
    b6r4cz_00_evBoxOk 6 ⟨10225, 10241, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_156 :
    b6r4cz_00_evBoxOk 6 ⟨10241, 10257, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_157 :
    b6r4cz_00_evBoxOk 6 ⟨10257, 10273, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_158 :
    b6r4cz_00_evBoxOk 6 ⟨10273, 10281, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_159 :
    b6r4cz_00_evBoxOk 6 ⟨10281, 10289, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_160 :
    b6r4cz_00_evBoxOk 6 ⟨10289, 10297, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_161 :
    b6r4cz_00_evBoxOk 6 ⟨10297, 10305, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_162 :
    b6r4cz_00_evBoxOk 6 ⟨10305, 10313, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_163 :
    b6r4cz_00_evBoxOk 6 ⟨10313, 10321, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_164 :
    b6r4cz_00_evBoxOk 6 ⟨10321, 10329, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_165 :
    b6r4cz_00_evBoxOk 6 ⟨10329, 10337, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_166 :
    b6r4cz_00_evBoxOk 6 ⟨10337, 10345, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_167 :
    b6r4cz_00_evBoxOk 6 ⟨10345, 10353, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_168 :
    b6r4cz_00_evBoxOk 6 ⟨10353, 10361, 1024, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_169 :
    b6r4cz_00_evBoxOk 6 ⟨10361, 10365, 1024, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_170 :
    b6r4cz_00_evBoxOk 6 ⟨10365, 10369, 1024, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_171 :
    b6r4cz_00_evBoxOk 6 ⟨10369, 10373, 1024, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_172 :
    b6r4cz_00_evBoxOk 6 ⟨10373, 10377, 1024, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_173 :
    b6r4cz_00_evBoxOk 6 ⟨10377, 10381, 1024, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_174 :
    b6r4cz_00_evBoxOk 6 ⟨10381, 10385, 1024, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_175 :
    b6r4cz_00_evBoxOk 6 ⟨10385, 10389, 1024, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_176 :
    b6r4cz_00_evBoxOk 6 ⟨10389, 10393, 1024, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_177 :
    b6r4cz_00_evBoxOk 6 ⟨10393, 10397, 1024, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_178 :
    b6r4cz_00_evBoxOk 6 ⟨10397, 10401, 1024, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_179 :
    b6r4cz_00_evBoxOk 6 ⟨10401, 10409, 1024, 19, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_180 :
    b6r4cz_00_evBoxOk 6 ⟨10409, 10417, 1024, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_181 :
    b6r4cz_00_evBoxOk 6 ⟨10417, 10425, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_182 :
    b6r4cz_00_evBoxOk 6 ⟨10425, 10433, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_183 :
    b6r4cz_00_evBoxOk 6 ⟨10433, 10441, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_184 :
    b6r4cz_00_evBoxOk 6 ⟨10441, 10449, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_185 :
    b6r4cz_00_evBoxOk 6 ⟨10449, 10457, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_186 :
    b6r4cz_00_evBoxOk 6 ⟨10457, 10465, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_187 :
    b6r4cz_00_evBoxOk 6 ⟨10465, 10473, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_188 :
    b6r4cz_00_evBoxOk 6 ⟨10473, 10481, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_189 :
    b6r4cz_00_evBoxOk 6 ⟨10481, 10497, 1024, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_190 :
    b6r4cz_00_evBoxOk 6 ⟨10497, 10513, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_191 :
    b6r4cz_00_evBoxOk 6 ⟨10513, 10529, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_192 :
    b6r4cz_00_evBoxOk 6 ⟨10529, 10545, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_193 :
    b6r4cz_00_evBoxOk 6 ⟨10545, 10561, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_194 :
    b6r4cz_00_evBoxOk 6 ⟨10561, 10577, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_195 :
    b6r4cz_00_evBoxOk 6 ⟨10577, 10593, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_196 :
    b6r4cz_00_evBoxOk 6 ⟨10593, 10609, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_197 :
    b6r4cz_00_evBoxOk 6 ⟨10609, 10625, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_198 :
    b6r4cz_00_evBoxOk 6 ⟨10625, 10641, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_199 :
    b6r4cz_00_evBoxOk 6 ⟨10641, 10657, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_200 :
    b6r4cz_00_evBoxOk 6 ⟨10657, 10673, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_201 :
    b6r4cz_00_evBoxOk 6 ⟨10673, 10705, 1024, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_202 :
    b6r4cz_00_evBoxOk 6 ⟨10705, 10737, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_203 :
    b6r4cz_00_evBoxOk 6 ⟨10737, 10769, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_204 :
    b6r4cz_00_evBoxOk 6 ⟨10769, 10801, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_205 :
    b6r4cz_00_evBoxOk 6 ⟨10801, 10833, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_206 :
    b6r4cz_00_evBoxOk 6 ⟨10833, 10865, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_207 :
    b6r4cz_00_evBoxOk 6 ⟨10865, 10897, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_208 :
    b6r4cz_00_evBoxOk 6 ⟨10897, 10929, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_209 :
    b6r4cz_00_evBoxOk 6 ⟨10929, 10961, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_210 :
    b6r4cz_00_evBoxOk 6 ⟨10961, 10993, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_211 :
    b6r4cz_00_evBoxOk 6 ⟨10993, 11025, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_212 :
    b6r4cz_00_evBoxOk 6 ⟨11025, 11057, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_213 :
    b6r4cz_00_evBoxOk 6 ⟨11057, 11089, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_214 :
    b6r4cz_00_evBoxOk 6 ⟨11089, 11121, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_215 :
    b6r4cz_00_evBoxOk 6 ⟨11121, 11153, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_216 :
    b6r4cz_00_evBoxOk 6 ⟨11153, 11185, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_217 :
    b6r4cz_00_evBoxOk 6 ⟨11185, 11217, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_218 :
    b6r4cz_00_evBoxOk 6 ⟨11217, 11249, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_219 :
    b6r4cz_00_evBoxOk 6 ⟨11249, 11313, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_220 :
    b6r4cz_00_evBoxOk 6 ⟨11313, 11377, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_221 :
    b6r4cz_00_evBoxOk 6 ⟨11377, 11441, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_222 :
    b6r4cz_00_evBoxOk 6 ⟨11441, 11505, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_223 :
    b6r4cz_00_evBoxOk 6 ⟨11505, 11569, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_224 :
    b6r4cz_00_evBoxOk 6 ⟨11569, 11633, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_225 :
    b6r4cz_00_evBoxOk 6 ⟨11633, 11697, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_226 :
    b6r4cz_00_evBoxOk 6 ⟨11697, 11761, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_227 :
    b6r4cz_00_evBoxOk 6 ⟨11761, 11825, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_228 :
    b6r4cz_00_evBoxOk 6 ⟨11825, 11889, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_229 :
    b6r4cz_00_evBoxOk 6 ⟨11889, 11953, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_230 :
    b6r4cz_00_evBoxOk 6 ⟨11953, 12017, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_231 :
    b6r4cz_00_evBoxOk 6 ⟨12017, 12081, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_232 :
    b6r4cz_00_evBoxOk 6 ⟨12081, 12145, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_233 :
    b6r4cz_00_evBoxOk 6 ⟨12145, 12209, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_234 :
    b6r4cz_00_evBoxOk 6 ⟨12209, 12273, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_235 :
    b6r4cz_00_evBoxOk 6 ⟨12273, 12337, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_236 :
    b6r4cz_00_evBoxOk 6 ⟨12337, 12401, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_237 :
    b6r4cz_00_evBoxOk 6 ⟨12401, 12465, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_238 :
    b6r4cz_00_evBoxOk 6 ⟨12465, 12529, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_239 :
    b6r4cz_00_evBoxOk 6 ⟨12529, 12593, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_240 :
    b6r4cz_00_evBoxOk 6 ⟨12593, 12657, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_241 :
    b6r4cz_00_evBoxOk 6 ⟨12657, 12721, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_242 :
    b6r4cz_00_evBoxOk 6 ⟨12721, 12785, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_243 :
    b6r4cz_00_evBoxOk 6 ⟨12785, 12849, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_244 :
    b6r4cz_00_evBoxOk 6 ⟨12849, 12977, 1024, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_245 :
    b6r4cz_00_evBoxOk 6 ⟨12977, 13105, 1024, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_246 :
    b6r4cz_00_evBoxOk 6 ⟨13105, 13233, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_247 :
    b6r4cz_00_evBoxOk 6 ⟨13233, 13361, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_248 :
    b6r4cz_00_evBoxOk 6 ⟨13361, 13489, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_249 :
    b6r4cz_00_evBoxOk 6 ⟨13489, 13617, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_250 :
    b6r4cz_00_evBoxOk 6 ⟨13617, 13745, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_251 :
    b6r4cz_00_evBoxOk 6 ⟨13745, 13873, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_252 :
    b6r4cz_00_evBoxOk 6 ⟨13873, 14001, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_253 :
    b6r4cz_00_evBoxOk 6 ⟨14001, 14129, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_254 :
    b6r4cz_00_evBoxOk 6 ⟨14129, 14257, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_255 :
    b6r4cz_00_evBoxOk 6 ⟨14257, 14385, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_256 :
    b6r4cz_00_evBoxOk 6 ⟨14385, 14513, 1024, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_257 :
    b6r4cz_00_evBoxOk 6 ⟨14513, 14641, 1024, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_258 :
    b6r4cz_00_evBoxOk 6 ⟨14641, 14769, 1024, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_259 :
    b6r4cz_00_evBoxOk 6 ⟨14769, 14897, 1024, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_260 :
    b6r4cz_00_evBoxOk 6 ⟨14897, 15025, 1024, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_261 :
    b6r4cz_00_evBoxOk 6 ⟨15025, 15153, 1024, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_262 :
    b6r4cz_00_evBoxOk 6 ⟨15153, 15281, 1024, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_263 :
    b6r4cz_00_evBoxOk 6 ⟨15281, 15409, 1024, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_264 :
    b6r4cz_00_evBoxOk 6 ⟨15409, 15537, 1024, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_265 :
    b6r4cz_00_evBoxOk 6 ⟨15537, 15665, 1024, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_266 :
    b6r4cz_00_evBoxOk 6 ⟨15665, 15793, 1024, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_267 :
    b6r4cz_00_evBoxOk 6 ⟨15793, 15921, 1024, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_268 :
    b6r4cz_00_evBoxOk 6 ⟨15921, 16049, 1024, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_269 :
    b6r4cz_00_evBoxOk 6 ⟨16049, 16177, 1024, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_270 :
    b6r4cz_00_evBoxOk 6 ⟨16177, 16305, 1024, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_271 :
    b6r4cz_00_evBoxOk 6 ⟨16305, 16561, 1024, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_272 :
    b6r4cz_00_evBoxOk 6 ⟨16561, 16817, 1024, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_273 :
    b6r4cz_00_evBoxOk 6 ⟨16817, 17073, 1024, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_274 :
    b6r4cz_00_evBoxOk 6 ⟨17073, 17329, 1024, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_275 :
    b6r4cz_00_evBoxOk 6 ⟨17329, 17585, 1024, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_276 :
    b6r4cz_00_evBoxOk 6 ⟨17585, 17841, 1024, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_277 :
    b6r4cz_00_evBoxOk 6 ⟨17841, 18097, 1024, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_278 :
    b6r4cz_00_evBoxOk 6 ⟨18097, 18353, 1024, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_279 :
    b6r4cz_00_evBoxOk 6 ⟨18353, 18609, 1024, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_280 :
    b6r4cz_00_evBoxOk 6 ⟨18609, 18865, 1024, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_281 :
    b6r4cz_00_evBoxOk 6 ⟨18865, 19121, 1024, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_282 :
    b6r4cz_00_evBoxOk 6 ⟨19121, 19377, 1024, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_283 :
    b6r4cz_00_evBoxOk 6 ⟨19377, 19633, 1024, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_284 :
    b6r4cz_00_evBoxOk 6 ⟨19633, 19889, 1024, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_285 :
    b6r4cz_00_evBoxOk 6 ⟨19889, 20145, 1024, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_286 :
    b6r4cz_00_evBoxOk 6 ⟨20145, 20401, 1024, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_287 :
    b6r4cz_00_evBoxOk 6 ⟨20401, 20657, 1024, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_288 :
    b6r4cz_00_evBoxOk 6 ⟨20657, 20913, 1024, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_289 :
    b6r4cz_00_evBoxOk 6 ⟨20913, 21169, 1024, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_290 :
    b6r4cz_00_evBoxOk 6 ⟨21169, 21681, 1024, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_291 :
    b6r4cz_00_evBoxOk 6 ⟨21681, 22193, 1024, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_292 :
    b6r4cz_00_evBoxOk 6 ⟨22193, 22705, 1024, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_293 :
    b6r4cz_00_evBoxOk 6 ⟨22705, 23217, 1024, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_294 :
    b6r4cz_00_evBoxOk 6 ⟨23217, 23729, 1024, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_295 :
    b6r4cz_00_evBoxOk 6 ⟨23729, 24241, 1024, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_296 :
    b6r4cz_00_evBoxOk 6 ⟨24241, 24753, 1024, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_297 :
    b6r4cz_00_evBoxOk 6 ⟨24753, 25265, 1024, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_298 :
    b6r4cz_00_evBoxOk 6 ⟨25265, 25777, 1024, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_299 :
    b6r4cz_00_evBoxOk 6 ⟨25777, 26289, 1024, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_300 :
    b6r4cz_00_evBoxOk 6 ⟨26289, 26801, 1024, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_301 :
    b6r4cz_00_evBoxOk 6 ⟨26801, 27313, 1024, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_302 :
    b6r4cz_00_evBoxOk 6 ⟨27313, 27825, 1024, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_303 :
    b6r4cz_00_evBoxOk 6 ⟨27825, 28337, 1024, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_304 :
    b6r4cz_00_evBoxOk 6 ⟨28337, 28849, 1024, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_305 :
    b6r4cz_00_evBoxOk 6 ⟨28849, 29361, 1024, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_306 :
    b6r4cz_00_evBoxOk 6 ⟨29361, 29873, 1024, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_307 :
    b6r4cz_00_evBoxOk 6 ⟨29873, 30385, 1024, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_308 :
    b6r4cz_00_evBoxOk 6 ⟨30385, 30897, 1024, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_309 :
    b6r4cz_00_evBoxOk 6 ⟨30897, 31921, 1024, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_310 :
    b6r4cz_00_evBoxOk 6 ⟨31921, 32945, 1024, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_311 :
    b6r4cz_00_evBoxOk 6 ⟨32945, 33969, 1024, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_312 :
    b6r4cz_00_evBoxOk 6 ⟨33969, 34993, 1024, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_313 :
    b6r4cz_00_evBoxOk 6 ⟨34993, 36017, 1024, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_314 :
    b6r4cz_00_evBoxOk 6 ⟨36017, 37041, 1024, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_315 :
    b6r4cz_00_evBoxOk 6 ⟨37041, 38065, 1024, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_316 :
    b6r4cz_00_evBoxOk 6 ⟨38065, 39089, 1024, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_317 :
    b6r4cz_00_evBoxOk 6 ⟨39089, 40113, 1024, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_318 :
    b6r4cz_00_evBoxOk 6 ⟨40113, 41137, 1024, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_319 :
    b6r4cz_00_evBoxOk 6 ⟨41137, 42161, 1024, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_320 :
    b6r4cz_00_evBoxOk 6 ⟨42161, 43185, 1024, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_321 :
    b6r4cz_00_evBoxOk 6 ⟨43185, 44209, 1024, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_322 :
    b6r4cz_00_evBoxOk 6 ⟨44209, 45233, 1024, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_323 :
    b6r4cz_00_evBoxOk 6 ⟨45233, 46257, 1024, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_324 :
    b6r4cz_00_evBoxOk 6 ⟨46257, 47281, 1024, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_325 :
    b6r4cz_00_evBoxOk 6 ⟨94562, 96433, 2048, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_326 :
    b6r4cz_00_evBoxOk 6 ⟨96433, 98304, 2048, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6r4cz_00_ev6_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4cz_00_m11 b6r4cz_00_m12 b6r4cz_00_m22
      b6r4cz_00_m11Col b6r4cz_00_m12Col b6r4cz_00_m22Col
      b6r4cz_00_hsI b6r4cz_00_hσI b6r4cz_00_heI
      6 48 1
      8425 1024 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4cz_00_m11 b6r4cz_00_m12 b6r4cz_00_m22
      b6r4cz_00_m11Col b6r4cz_00_m12Col b6r4cz_00_m22Col
      b6r4cz_00_hsI b6r4cz_00_hσI b6r4cz_00_heI
      6 48 1
      7 1 (b6r4cz_00_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_59 <|
  hr
private theorem b6r4cz_00_ev6_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4cz_00_m11 b6r4cz_00_m12 b6r4cz_00_m22
      b6r4cz_00_m11Col b6r4cz_00_m12Col b6r4cz_00_m22Col
      b6r4cz_00_hsI b6r4cz_00_hσI b6r4cz_00_heI
      6 48 1
      9265 1024 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4cz_00_m11 b6r4cz_00_m12 b6r4cz_00_m22
      b6r4cz_00_m11Col b6r4cz_00_m12Col b6r4cz_00_m22Col
      b6r4cz_00_hsI b6r4cz_00_hσI b6r4cz_00_heI
      6 48 1
      8425 1024 (b6r4cz_00_ev6_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_119 <|
  hr
private theorem b6r4cz_00_ev6_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4cz_00_m11 b6r4cz_00_m12 b6r4cz_00_m22
      b6r4cz_00_m11Col b6r4cz_00_m12Col b6r4cz_00_m22Col
      b6r4cz_00_hsI b6r4cz_00_hσI b6r4cz_00_heI
      6 48 1
      10409 1024 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4cz_00_m11 b6r4cz_00_m12 b6r4cz_00_m22
      b6r4cz_00_m11Col b6r4cz_00_m12Col b6r4cz_00_m22Col
      b6r4cz_00_hsI b6r4cz_00_hσI b6r4cz_00_heI
      6 48 1
      9265 1024 (b6r4cz_00_ev6_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_179 <|
  hr
private theorem b6r4cz_00_ev6_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4cz_00_m11 b6r4cz_00_m12 b6r4cz_00_m22
      b6r4cz_00_m11Col b6r4cz_00_m12Col b6r4cz_00_m22Col
      b6r4cz_00_hsI b6r4cz_00_hσI b6r4cz_00_heI
      6 48 1
      12593 1024 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4cz_00_m11 b6r4cz_00_m12 b6r4cz_00_m22
      b6r4cz_00_m11Col b6r4cz_00_m12Col b6r4cz_00_m22Col
      b6r4cz_00_hsI b6r4cz_00_hσI b6r4cz_00_heI
      6 48 1
      10409 1024 (b6r4cz_00_ev6_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_239 <|
  hr
private theorem b6r4cz_00_ev6_ok_s4 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4cz_00_m11 b6r4cz_00_m12 b6r4cz_00_m22
      b6r4cz_00_m11Col b6r4cz_00_m12Col b6r4cz_00_m22Col
      b6r4cz_00_hsI b6r4cz_00_hσI b6r4cz_00_heI
      6 48 1
      26289 1024 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4cz_00_m11 b6r4cz_00_m12 b6r4cz_00_m22
      b6r4cz_00_m11Col b6r4cz_00_m12Col b6r4cz_00_m22Col
      b6r4cz_00_hsI b6r4cz_00_hσI b6r4cz_00_heI
      6 48 1
      12593 1024 (b6r4cz_00_ev6_boxes_c4 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_284 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_285 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_286 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_287 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_288 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_289 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_290 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_291 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_292 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_293 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_294 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_295 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_296 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_297 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_298 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_299 <|
  hr
private theorem b6r4cz_00_ev6_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4cz_00_m11 b6r4cz_00_m12 b6r4cz_00_m22
      b6r4cz_00_m11Col b6r4cz_00_m12Col b6r4cz_00_m22Col
      b6r4cz_00_hsI b6r4cz_00_hσI b6r4cz_00_heI
      6 48 1
      26289 1024 b6r4cz_00_ev6_boxes_c5 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_300 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_301 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_302 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_303 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_304 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_305 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_306 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_307 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_308 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_309 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_310 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_311 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_312 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_313 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_314 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_315 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_316 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_317 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_318 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_319 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_320 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_321 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_322 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_323 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_324 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_325 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4cz_00_ev6_326 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem b6r4cz_00_ev6_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4cz_00_m11 b6r4cz_00_m12 b6r4cz_00_m22
      b6r4cz_00_m11Col b6r4cz_00_m12Col b6r4cz_00_m22Col
      b6r4cz_00_hsI b6r4cz_00_hσI b6r4cz_00_heI
      6 48 1
      7 1 b6r4cz_00_ev6_boxes = true :=
  b6r4cz_00_ev6_ok_s0 <|
  b6r4cz_00_ev6_ok_s1 <|
  b6r4cz_00_ev6_ok_s2 <|
  b6r4cz_00_ev6_ok_s3 <|
  b6r4cz_00_ev6_ok_s4 <|
  b6r4cz_00_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
