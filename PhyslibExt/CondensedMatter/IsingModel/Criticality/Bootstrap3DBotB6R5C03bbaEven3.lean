/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R5C03bbaCore

/-!
# Mixed Even Chunk 3 for `[0.517613,0.5177]x[1.3992,1.3993]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `b6r5c_03bba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r5c_03bba_ev6_0 :
    b6r5c_03bba_evBoxOk 6 ⟨1792, 1793, 256, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_1 :
    b6r5c_03bba_evBoxOk 6 ⟨1793, 1795, 256, 21, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_2 :
    b6r5c_03bba_evBoxOk 6 ⟨1795, 1796, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_3 :
    b6r5c_03bba_evBoxOk 6 ⟨1796, 1797, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_4 :
    b6r5c_03bba_evBoxOk 6 ⟨1797, 1798, 256, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_5 :
    b6r5c_03bba_evBoxOk 6 ⟨3596, 3597, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_6 :
    b6r5c_03bba_evBoxOk 6 ⟨3597, 3598, 512, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_7 :
    b6r5c_03bba_evBoxOk 6 ⟨3598, 3599, 512, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_8 :
    b6r5c_03bba_evBoxOk 6 ⟨7198, 7199, 1024, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_9 :
    b6r5c_03bba_evBoxOk 6 ⟨7199, 7201, 1024, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_10 :
    b6r5c_03bba_evBoxOk 6 ⟨7201, 7203, 1024, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_11 :
    b6r5c_03bba_evBoxOk 6 ⟨7203, 7205, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_12 :
    b6r5c_03bba_evBoxOk 6 ⟨7205, 7209, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_13 :
    b6r5c_03bba_evBoxOk 6 ⟨7209, 7213, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_14 :
    b6r5c_03bba_evBoxOk 6 ⟨7213, 7217, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_15 :
    b6r5c_03bba_evBoxOk 6 ⟨7217, 7225, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_16 :
    b6r5c_03bba_evBoxOk 6 ⟨7225, 7233, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_17 :
    b6r5c_03bba_evBoxOk 6 ⟨7233, 7241, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_18 :
    b6r5c_03bba_evBoxOk 6 ⟨7241, 7249, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_19 :
    b6r5c_03bba_evBoxOk 6 ⟨7249, 7265, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_20 :
    b6r5c_03bba_evBoxOk 6 ⟨7265, 7281, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_21 :
    b6r5c_03bba_evBoxOk 6 ⟨7281, 7297, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_22 :
    b6r5c_03bba_evBoxOk 6 ⟨7297, 7313, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_23 :
    b6r5c_03bba_evBoxOk 6 ⟨7313, 7329, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_24 :
    b6r5c_03bba_evBoxOk 6 ⟨7329, 7345, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_25 :
    b6r5c_03bba_evBoxOk 6 ⟨7345, 7361, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_26 :
    b6r5c_03bba_evBoxOk 6 ⟨7361, 7393, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_27 :
    b6r5c_03bba_evBoxOk 6 ⟨7393, 7425, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_28 :
    b6r5c_03bba_evBoxOk 6 ⟨7425, 7457, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_29 :
    b6r5c_03bba_evBoxOk 6 ⟨7457, 7489, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_30 :
    b6r5c_03bba_evBoxOk 6 ⟨7489, 7521, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_31 :
    b6r5c_03bba_evBoxOk 6 ⟨7521, 7553, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_32 :
    b6r5c_03bba_evBoxOk 6 ⟨7553, 7585, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_33 :
    b6r5c_03bba_evBoxOk 6 ⟨7585, 7617, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_34 :
    b6r5c_03bba_evBoxOk 6 ⟨7617, 7649, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_35 :
    b6r5c_03bba_evBoxOk 6 ⟨7649, 7681, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_36 :
    b6r5c_03bba_evBoxOk 6 ⟨7681, 7713, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_37 :
    b6r5c_03bba_evBoxOk 6 ⟨7713, 7745, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_38 :
    b6r5c_03bba_evBoxOk 6 ⟨7745, 7777, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_39 :
    b6r5c_03bba_evBoxOk 6 ⟨7777, 7809, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_40 :
    b6r5c_03bba_evBoxOk 6 ⟨7809, 7841, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_41 :
    b6r5c_03bba_evBoxOk 6 ⟨7841, 7873, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_42 :
    b6r5c_03bba_evBoxOk 6 ⟨7873, 7905, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_43 :
    b6r5c_03bba_evBoxOk 6 ⟨7905, 7937, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_44 :
    b6r5c_03bba_evBoxOk 6 ⟨7937, 7969, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_45 :
    b6r5c_03bba_evBoxOk 6 ⟨7969, 8001, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_46 :
    b6r5c_03bba_evBoxOk 6 ⟨8001, 8033, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_47 :
    b6r5c_03bba_evBoxOk 6 ⟨8033, 8065, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_48 :
    b6r5c_03bba_evBoxOk 6 ⟨8065, 8097, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_49 :
    b6r5c_03bba_evBoxOk 6 ⟨8097, 8129, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_50 :
    b6r5c_03bba_evBoxOk 6 ⟨8129, 8161, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_51 :
    b6r5c_03bba_evBoxOk 6 ⟨8161, 8193, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_52 :
    b6r5c_03bba_evBoxOk 6 ⟨8193, 8225, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_53 :
    b6r5c_03bba_evBoxOk 6 ⟨8225, 8257, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_54 :
    b6r5c_03bba_evBoxOk 6 ⟨8257, 8289, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_55 :
    b6r5c_03bba_evBoxOk 6 ⟨8289, 8321, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_56 :
    b6r5c_03bba_evBoxOk 6 ⟨8321, 8353, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_57 :
    b6r5c_03bba_evBoxOk 6 ⟨8353, 8385, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_58 :
    b6r5c_03bba_evBoxOk 6 ⟨8385, 8417, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_59 :
    b6r5c_03bba_evBoxOk 6 ⟨8417, 8449, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_60 :
    b6r5c_03bba_evBoxOk 6 ⟨8449, 8481, 1024, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_61 :
    b6r5c_03bba_evBoxOk 6 ⟨8481, 8497, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_62 :
    b6r5c_03bba_evBoxOk 6 ⟨8497, 8513, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_63 :
    b6r5c_03bba_evBoxOk 6 ⟨8513, 8529, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_64 :
    b6r5c_03bba_evBoxOk 6 ⟨8529, 8545, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_65 :
    b6r5c_03bba_evBoxOk 6 ⟨8545, 8561, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_66 :
    b6r5c_03bba_evBoxOk 6 ⟨8561, 8577, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_67 :
    b6r5c_03bba_evBoxOk 6 ⟨8577, 8593, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_68 :
    b6r5c_03bba_evBoxOk 6 ⟨8593, 8609, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_69 :
    b6r5c_03bba_evBoxOk 6 ⟨8609, 8625, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_70 :
    b6r5c_03bba_evBoxOk 6 ⟨8625, 8641, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_71 :
    b6r5c_03bba_evBoxOk 6 ⟨8641, 8657, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_72 :
    b6r5c_03bba_evBoxOk 6 ⟨8657, 8673, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_73 :
    b6r5c_03bba_evBoxOk 6 ⟨8673, 8689, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_74 :
    b6r5c_03bba_evBoxOk 6 ⟨8689, 8705, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_75 :
    b6r5c_03bba_evBoxOk 6 ⟨8705, 8721, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_76 :
    b6r5c_03bba_evBoxOk 6 ⟨8721, 8737, 1024, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_77 :
    b6r5c_03bba_evBoxOk 6 ⟨8737, 8745, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_78 :
    b6r5c_03bba_evBoxOk 6 ⟨8745, 8753, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_79 :
    b6r5c_03bba_evBoxOk 6 ⟨8753, 8761, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_80 :
    b6r5c_03bba_evBoxOk 6 ⟨8761, 8769, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_81 :
    b6r5c_03bba_evBoxOk 6 ⟨8769, 8777, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_82 :
    b6r5c_03bba_evBoxOk 6 ⟨8777, 8785, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_83 :
    b6r5c_03bba_evBoxOk 6 ⟨8785, 8793, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_84 :
    b6r5c_03bba_evBoxOk 6 ⟨8793, 8801, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_85 :
    b6r5c_03bba_evBoxOk 6 ⟨8801, 8809, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_86 :
    b6r5c_03bba_evBoxOk 6 ⟨8809, 8817, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_87 :
    b6r5c_03bba_evBoxOk 6 ⟨8817, 8825, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_88 :
    b6r5c_03bba_evBoxOk 6 ⟨8825, 8833, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_89 :
    b6r5c_03bba_evBoxOk 6 ⟨8833, 8841, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_90 :
    b6r5c_03bba_evBoxOk 6 ⟨8841, 8849, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_91 :
    b6r5c_03bba_evBoxOk 6 ⟨8849, 8857, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_92 :
    b6r5c_03bba_evBoxOk 6 ⟨8857, 8865, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_93 :
    b6r5c_03bba_evBoxOk 6 ⟨8865, 8873, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_94 :
    b6r5c_03bba_evBoxOk 6 ⟨8873, 8881, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_95 :
    b6r5c_03bba_evBoxOk 6 ⟨8881, 8889, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_96 :
    b6r5c_03bba_evBoxOk 6 ⟨8889, 8897, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_97 :
    b6r5c_03bba_evBoxOk 6 ⟨8897, 8905, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_98 :
    b6r5c_03bba_evBoxOk 6 ⟨8905, 8913, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_99 :
    b6r5c_03bba_evBoxOk 6 ⟨8913, 8921, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_100 :
    b6r5c_03bba_evBoxOk 6 ⟨8921, 8929, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_101 :
    b6r5c_03bba_evBoxOk 6 ⟨8929, 8937, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_102 :
    b6r5c_03bba_evBoxOk 6 ⟨8937, 8953, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_103 :
    b6r5c_03bba_evBoxOk 6 ⟨8953, 8969, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_104 :
    b6r5c_03bba_evBoxOk 6 ⟨8969, 8985, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_105 :
    b6r5c_03bba_evBoxOk 6 ⟨8985, 9001, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_106 :
    b6r5c_03bba_evBoxOk 6 ⟨9001, 9017, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_107 :
    b6r5c_03bba_evBoxOk 6 ⟨9017, 9033, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_108 :
    b6r5c_03bba_evBoxOk 6 ⟨9033, 9049, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_109 :
    b6r5c_03bba_evBoxOk 6 ⟨9049, 9065, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_110 :
    b6r5c_03bba_evBoxOk 6 ⟨9065, 9081, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_111 :
    b6r5c_03bba_evBoxOk 6 ⟨9081, 9097, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_112 :
    b6r5c_03bba_evBoxOk 6 ⟨9097, 9113, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_113 :
    b6r5c_03bba_evBoxOk 6 ⟨9113, 9129, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_114 :
    b6r5c_03bba_evBoxOk 6 ⟨9129, 9145, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_115 :
    b6r5c_03bba_evBoxOk 6 ⟨9145, 9177, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_116 :
    b6r5c_03bba_evBoxOk 6 ⟨9177, 9209, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_117 :
    b6r5c_03bba_evBoxOk 6 ⟨9209, 9241, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_118 :
    b6r5c_03bba_evBoxOk 6 ⟨9241, 9273, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_119 :
    b6r5c_03bba_evBoxOk 6 ⟨9273, 9305, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_120 :
    b6r5c_03bba_evBoxOk 6 ⟨9305, 9337, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_121 :
    b6r5c_03bba_evBoxOk 6 ⟨9337, 9369, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_122 :
    b6r5c_03bba_evBoxOk 6 ⟨9369, 9401, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_123 :
    b6r5c_03bba_evBoxOk 6 ⟨9401, 9433, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_124 :
    b6r5c_03bba_evBoxOk 6 ⟨9433, 9465, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_125 :
    b6r5c_03bba_evBoxOk 6 ⟨9465, 9497, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_126 :
    b6r5c_03bba_evBoxOk 6 ⟨9497, 9529, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_127 :
    b6r5c_03bba_evBoxOk 6 ⟨9529, 9561, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_128 :
    b6r5c_03bba_evBoxOk 6 ⟨9561, 9593, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_129 :
    b6r5c_03bba_evBoxOk 6 ⟨9593, 9625, 1024, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_130 :
    b6r5c_03bba_evBoxOk 6 ⟨9625, 9657, 1024, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_131 :
    b6r5c_03bba_evBoxOk 6 ⟨9657, 9689, 1024, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_132 :
    b6r5c_03bba_evBoxOk 6 ⟨9689, 9721, 1024, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_133 :
    b6r5c_03bba_evBoxOk 6 ⟨9721, 9753, 1024, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_134 :
    b6r5c_03bba_evBoxOk 6 ⟨9753, 9785, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_135 :
    b6r5c_03bba_evBoxOk 6 ⟨9785, 9817, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_136 :
    b6r5c_03bba_evBoxOk 6 ⟨9817, 9849, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_137 :
    b6r5c_03bba_evBoxOk 6 ⟨9849, 9881, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_138 :
    b6r5c_03bba_evBoxOk 6 ⟨9881, 9913, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_139 :
    b6r5c_03bba_evBoxOk 6 ⟨9913, 9945, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_140 :
    b6r5c_03bba_evBoxOk 6 ⟨9945, 9977, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_141 :
    b6r5c_03bba_evBoxOk 6 ⟨9977, 10009, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_142 :
    b6r5c_03bba_evBoxOk 6 ⟨10009, 10041, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_143 :
    b6r5c_03bba_evBoxOk 6 ⟨10041, 10073, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_144 :
    b6r5c_03bba_evBoxOk 6 ⟨10073, 10105, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_145 :
    b6r5c_03bba_evBoxOk 6 ⟨10105, 10137, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_146 :
    b6r5c_03bba_evBoxOk 6 ⟨10137, 10153, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_147 :
    b6r5c_03bba_evBoxOk 6 ⟨10153, 10169, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_148 :
    b6r5c_03bba_evBoxOk 6 ⟨10169, 10185, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_149 :
    b6r5c_03bba_evBoxOk 6 ⟨10185, 10201, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_150 :
    b6r5c_03bba_evBoxOk 6 ⟨10201, 10217, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_151 :
    b6r5c_03bba_evBoxOk 6 ⟨10217, 10233, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_152 :
    b6r5c_03bba_evBoxOk 6 ⟨10233, 10249, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_153 :
    b6r5c_03bba_evBoxOk 6 ⟨10249, 10265, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_154 :
    b6r5c_03bba_evBoxOk 6 ⟨10265, 10281, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_155 :
    b6r5c_03bba_evBoxOk 6 ⟨10281, 10297, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_156 :
    b6r5c_03bba_evBoxOk 6 ⟨10297, 10313, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_157 :
    b6r5c_03bba_evBoxOk 6 ⟨10313, 10329, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_158 :
    b6r5c_03bba_evBoxOk 6 ⟨10329, 10345, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_159 :
    b6r5c_03bba_evBoxOk 6 ⟨10345, 10353, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_160 :
    b6r5c_03bba_evBoxOk 6 ⟨10353, 10361, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_161 :
    b6r5c_03bba_evBoxOk 6 ⟨10361, 10369, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_162 :
    b6r5c_03bba_evBoxOk 6 ⟨10369, 10377, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_163 :
    b6r5c_03bba_evBoxOk 6 ⟨10377, 10385, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_164 :
    b6r5c_03bba_evBoxOk 6 ⟨10385, 10393, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_165 :
    b6r5c_03bba_evBoxOk 6 ⟨10393, 10401, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_166 :
    b6r5c_03bba_evBoxOk 6 ⟨10401, 10409, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_167 :
    b6r5c_03bba_evBoxOk 6 ⟨10409, 10417, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_168 :
    b6r5c_03bba_evBoxOk 6 ⟨10417, 10425, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_169 :
    b6r5c_03bba_evBoxOk 6 ⟨10425, 10433, 1024, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_170 :
    b6r5c_03bba_evBoxOk 6 ⟨10433, 10441, 1024, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_171 :
    b6r5c_03bba_evBoxOk 6 ⟨10441, 10449, 1024, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_172 :
    b6r5c_03bba_evBoxOk 6 ⟨10449, 10457, 1024, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_173 :
    b6r5c_03bba_evBoxOk 6 ⟨10457, 10465, 1024, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_174 :
    b6r5c_03bba_evBoxOk 6 ⟨10465, 10473, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_175 :
    b6r5c_03bba_evBoxOk 6 ⟨10473, 10481, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_176 :
    b6r5c_03bba_evBoxOk 6 ⟨10481, 10489, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_177 :
    b6r5c_03bba_evBoxOk 6 ⟨10489, 10497, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_178 :
    b6r5c_03bba_evBoxOk 6 ⟨10497, 10505, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_179 :
    b6r5c_03bba_evBoxOk 6 ⟨10505, 10513, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_180 :
    b6r5c_03bba_evBoxOk 6 ⟨10513, 10521, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_181 :
    b6r5c_03bba_evBoxOk 6 ⟨10521, 10529, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_182 :
    b6r5c_03bba_evBoxOk 6 ⟨10529, 10537, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_183 :
    b6r5c_03bba_evBoxOk 6 ⟨10537, 10545, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_184 :
    b6r5c_03bba_evBoxOk 6 ⟨10545, 10553, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_185 :
    b6r5c_03bba_evBoxOk 6 ⟨10553, 10569, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_186 :
    b6r5c_03bba_evBoxOk 6 ⟨10569, 10585, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_187 :
    b6r5c_03bba_evBoxOk 6 ⟨10585, 10601, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_188 :
    b6r5c_03bba_evBoxOk 6 ⟨10601, 10617, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_189 :
    b6r5c_03bba_evBoxOk 6 ⟨10617, 10633, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_190 :
    b6r5c_03bba_evBoxOk 6 ⟨10633, 10649, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_191 :
    b6r5c_03bba_evBoxOk 6 ⟨10649, 10665, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_192 :
    b6r5c_03bba_evBoxOk 6 ⟨10665, 10681, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_193 :
    b6r5c_03bba_evBoxOk 6 ⟨10681, 10697, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_194 :
    b6r5c_03bba_evBoxOk 6 ⟨10697, 10713, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_195 :
    b6r5c_03bba_evBoxOk 6 ⟨10713, 10729, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_196 :
    b6r5c_03bba_evBoxOk 6 ⟨10729, 10745, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_197 :
    b6r5c_03bba_evBoxOk 6 ⟨10745, 10777, 1024, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_198 :
    b6r5c_03bba_evBoxOk 6 ⟨10777, 10809, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_199 :
    b6r5c_03bba_evBoxOk 6 ⟨10809, 10841, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_200 :
    b6r5c_03bba_evBoxOk 6 ⟨10841, 10873, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_201 :
    b6r5c_03bba_evBoxOk 6 ⟨10873, 10905, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_202 :
    b6r5c_03bba_evBoxOk 6 ⟨10905, 10937, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_203 :
    b6r5c_03bba_evBoxOk 6 ⟨10937, 10969, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_204 :
    b6r5c_03bba_evBoxOk 6 ⟨10969, 11001, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_205 :
    b6r5c_03bba_evBoxOk 6 ⟨11001, 11033, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_206 :
    b6r5c_03bba_evBoxOk 6 ⟨11033, 11065, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_207 :
    b6r5c_03bba_evBoxOk 6 ⟨11065, 11097, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_208 :
    b6r5c_03bba_evBoxOk 6 ⟨11097, 11129, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_209 :
    b6r5c_03bba_evBoxOk 6 ⟨11129, 11161, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_210 :
    b6r5c_03bba_evBoxOk 6 ⟨11161, 11193, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_211 :
    b6r5c_03bba_evBoxOk 6 ⟨11193, 11225, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_212 :
    b6r5c_03bba_evBoxOk 6 ⟨11225, 11257, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_213 :
    b6r5c_03bba_evBoxOk 6 ⟨11257, 11289, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_214 :
    b6r5c_03bba_evBoxOk 6 ⟨11289, 11321, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_215 :
    b6r5c_03bba_evBoxOk 6 ⟨11321, 11385, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_216 :
    b6r5c_03bba_evBoxOk 6 ⟨11385, 11449, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_217 :
    b6r5c_03bba_evBoxOk 6 ⟨11449, 11513, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_218 :
    b6r5c_03bba_evBoxOk 6 ⟨11513, 11577, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_219 :
    b6r5c_03bba_evBoxOk 6 ⟨11577, 11641, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_220 :
    b6r5c_03bba_evBoxOk 6 ⟨11641, 11705, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_221 :
    b6r5c_03bba_evBoxOk 6 ⟨11705, 11769, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_222 :
    b6r5c_03bba_evBoxOk 6 ⟨11769, 11833, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_223 :
    b6r5c_03bba_evBoxOk 6 ⟨11833, 11897, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_224 :
    b6r5c_03bba_evBoxOk 6 ⟨11897, 11961, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_225 :
    b6r5c_03bba_evBoxOk 6 ⟨11961, 12025, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_226 :
    b6r5c_03bba_evBoxOk 6 ⟨12025, 12089, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_227 :
    b6r5c_03bba_evBoxOk 6 ⟨12089, 12153, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_228 :
    b6r5c_03bba_evBoxOk 6 ⟨12153, 12217, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_229 :
    b6r5c_03bba_evBoxOk 6 ⟨12217, 12281, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_230 :
    b6r5c_03bba_evBoxOk 6 ⟨12281, 12345, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_231 :
    b6r5c_03bba_evBoxOk 6 ⟨12345, 12409, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_232 :
    b6r5c_03bba_evBoxOk 6 ⟨12409, 12473, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_233 :
    b6r5c_03bba_evBoxOk 6 ⟨12473, 12537, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_234 :
    b6r5c_03bba_evBoxOk 6 ⟨12537, 12601, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_235 :
    b6r5c_03bba_evBoxOk 6 ⟨12601, 12665, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_236 :
    b6r5c_03bba_evBoxOk 6 ⟨12665, 12729, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_237 :
    b6r5c_03bba_evBoxOk 6 ⟨12729, 12793, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_238 :
    b6r5c_03bba_evBoxOk 6 ⟨12793, 12857, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_239 :
    b6r5c_03bba_evBoxOk 6 ⟨12857, 12985, 1024, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_240 :
    b6r5c_03bba_evBoxOk 6 ⟨12985, 13113, 1024, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_241 :
    b6r5c_03bba_evBoxOk 6 ⟨13113, 13241, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_242 :
    b6r5c_03bba_evBoxOk 6 ⟨13241, 13369, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_243 :
    b6r5c_03bba_evBoxOk 6 ⟨13369, 13497, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_244 :
    b6r5c_03bba_evBoxOk 6 ⟨13497, 13625, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_245 :
    b6r5c_03bba_evBoxOk 6 ⟨13625, 13753, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_246 :
    b6r5c_03bba_evBoxOk 6 ⟨13753, 13881, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_247 :
    b6r5c_03bba_evBoxOk 6 ⟨13881, 14009, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_248 :
    b6r5c_03bba_evBoxOk 6 ⟨14009, 14137, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_249 :
    b6r5c_03bba_evBoxOk 6 ⟨14137, 14265, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_250 :
    b6r5c_03bba_evBoxOk 6 ⟨14265, 14393, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_251 :
    b6r5c_03bba_evBoxOk 6 ⟨14393, 14521, 1024, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_252 :
    b6r5c_03bba_evBoxOk 6 ⟨14521, 14649, 1024, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_253 :
    b6r5c_03bba_evBoxOk 6 ⟨14649, 14777, 1024, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_254 :
    b6r5c_03bba_evBoxOk 6 ⟨14777, 14905, 1024, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_255 :
    b6r5c_03bba_evBoxOk 6 ⟨14905, 15033, 1024, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_256 :
    b6r5c_03bba_evBoxOk 6 ⟨15033, 15161, 1024, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_257 :
    b6r5c_03bba_evBoxOk 6 ⟨15161, 15289, 1024, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_258 :
    b6r5c_03bba_evBoxOk 6 ⟨15289, 15417, 1024, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_259 :
    b6r5c_03bba_evBoxOk 6 ⟨15417, 15545, 1024, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_260 :
    b6r5c_03bba_evBoxOk 6 ⟨15545, 15673, 1024, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_261 :
    b6r5c_03bba_evBoxOk 6 ⟨15673, 15801, 1024, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_262 :
    b6r5c_03bba_evBoxOk 6 ⟨15801, 16057, 1024, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_263 :
    b6r5c_03bba_evBoxOk 6 ⟨16057, 16313, 1024, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_264 :
    b6r5c_03bba_evBoxOk 6 ⟨16313, 16569, 1024, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_265 :
    b6r5c_03bba_evBoxOk 6 ⟨16569, 16825, 1024, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_266 :
    b6r5c_03bba_evBoxOk 6 ⟨16825, 17081, 1024, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_267 :
    b6r5c_03bba_evBoxOk 6 ⟨17081, 17337, 1024, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_268 :
    b6r5c_03bba_evBoxOk 6 ⟨17337, 17593, 1024, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_269 :
    b6r5c_03bba_evBoxOk 6 ⟨17593, 17849, 1024, 16, 5, 0⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_270 :
    b6r5c_03bba_evBoxOk 6 ⟨17849, 18105, 1024, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_271 :
    b6r5c_03bba_evBoxOk 6 ⟨18105, 18361, 1024, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_272 :
    b6r5c_03bba_evBoxOk 6 ⟨18361, 18617, 1024, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_273 :
    b6r5c_03bba_evBoxOk 6 ⟨18617, 18873, 1024, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_274 :
    b6r5c_03bba_evBoxOk 6 ⟨18873, 19129, 1024, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_275 :
    b6r5c_03bba_evBoxOk 6 ⟨19129, 19385, 1024, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_276 :
    b6r5c_03bba_evBoxOk 6 ⟨19385, 19641, 1024, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_277 :
    b6r5c_03bba_evBoxOk 6 ⟨19641, 19897, 1024, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_278 :
    b6r5c_03bba_evBoxOk 6 ⟨19897, 20153, 1024, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_279 :
    b6r5c_03bba_evBoxOk 6 ⟨20153, 20409, 1024, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_280 :
    b6r5c_03bba_evBoxOk 6 ⟨20409, 20921, 1024, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_281 :
    b6r5c_03bba_evBoxOk 6 ⟨20921, 21433, 1024, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_282 :
    b6r5c_03bba_evBoxOk 6 ⟨21433, 21945, 1024, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_283 :
    b6r5c_03bba_evBoxOk 6 ⟨21945, 22457, 1024, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_284 :
    b6r5c_03bba_evBoxOk 6 ⟨22457, 22969, 1024, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_285 :
    b6r5c_03bba_evBoxOk 6 ⟨22969, 23481, 1024, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_286 :
    b6r5c_03bba_evBoxOk 6 ⟨23481, 23993, 1024, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_287 :
    b6r5c_03bba_evBoxOk 6 ⟨23993, 24505, 1024, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_288 :
    b6r5c_03bba_evBoxOk 6 ⟨24505, 25017, 1024, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_289 :
    b6r5c_03bba_evBoxOk 6 ⟨25017, 25529, 1024, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_290 :
    b6r5c_03bba_evBoxOk 6 ⟨25529, 26041, 1024, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_291 :
    b6r5c_03bba_evBoxOk 6 ⟨26041, 26553, 1024, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_292 :
    b6r5c_03bba_evBoxOk 6 ⟨26553, 27065, 1024, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_293 :
    b6r5c_03bba_evBoxOk 6 ⟨27065, 27577, 1024, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_294 :
    b6r5c_03bba_evBoxOk 6 ⟨27577, 28089, 1024, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_295 :
    b6r5c_03bba_evBoxOk 6 ⟨28089, 28601, 1024, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_296 :
    b6r5c_03bba_evBoxOk 6 ⟨28601, 29113, 1024, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_297 :
    b6r5c_03bba_evBoxOk 6 ⟨29113, 29625, 1024, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_298 :
    b6r5c_03bba_evBoxOk 6 ⟨29625, 30649, 1024, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_299 :
    b6r5c_03bba_evBoxOk 6 ⟨30649, 31673, 1024, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_300 :
    b6r5c_03bba_evBoxOk 6 ⟨31673, 32697, 1024, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_301 :
    b6r5c_03bba_evBoxOk 6 ⟨32697, 33721, 1024, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_302 :
    b6r5c_03bba_evBoxOk 6 ⟨33721, 34745, 1024, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_303 :
    b6r5c_03bba_evBoxOk 6 ⟨34745, 35769, 1024, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_304 :
    b6r5c_03bba_evBoxOk 6 ⟨35769, 36793, 1024, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_305 :
    b6r5c_03bba_evBoxOk 6 ⟨36793, 37817, 1024, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_306 :
    b6r5c_03bba_evBoxOk 6 ⟨37817, 38841, 1024, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_307 :
    b6r5c_03bba_evBoxOk 6 ⟨38841, 39865, 1024, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_308 :
    b6r5c_03bba_evBoxOk 6 ⟨39865, 40889, 1024, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_309 :
    b6r5c_03bba_evBoxOk 6 ⟨40889, 41913, 1024, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_310 :
    b6r5c_03bba_evBoxOk 6 ⟨41913, 42937, 1024, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_311 :
    b6r5c_03bba_evBoxOk 6 ⟨42937, 43961, 1024, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_312 :
    b6r5c_03bba_evBoxOk 6 ⟨43961, 44985, 1024, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_313 :
    b6r5c_03bba_evBoxOk 6 ⟨44985, 46009, 1024, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_314 :
    b6r5c_03bba_evBoxOk 6 ⟨46009, 47033, 1024, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_315 :
    b6r5c_03bba_evBoxOk 6 ⟨47033, 48057, 1024, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_316 :
    b6r5c_03bba_evBoxOk 6 ⟨48057, 49152, 1024, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6r5c_03bba_ev6_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_03bba_m11 b6r5c_03bba_m12 b6r5c_03bba_m22
      b6r5c_03bba_m11Col b6r5c_03bba_m12Col b6r5c_03bba_m22Col
      b6r5c_03bba_hsI b6r5c_03bba_hσI b6r5c_03bba_heI
      6 48 1
      8449 1024 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_03bba_m11 b6r5c_03bba_m12 b6r5c_03bba_m22
      b6r5c_03bba_m11Col b6r5c_03bba_m12Col b6r5c_03bba_m22Col
      b6r5c_03bba_hsI b6r5c_03bba_hσI b6r5c_03bba_heI
      6 48 1
      7 1 (b6r5c_03bba_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_59 <|
  hr
private theorem b6r5c_03bba_ev6_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_03bba_m11 b6r5c_03bba_m12 b6r5c_03bba_m22
      b6r5c_03bba_m11Col b6r5c_03bba_m12Col b6r5c_03bba_m22Col
      b6r5c_03bba_hsI b6r5c_03bba_hσI b6r5c_03bba_heI
      6 48 1
      9305 1024 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_03bba_m11 b6r5c_03bba_m12 b6r5c_03bba_m22
      b6r5c_03bba_m11Col b6r5c_03bba_m12Col b6r5c_03bba_m22Col
      b6r5c_03bba_hsI b6r5c_03bba_hσI b6r5c_03bba_heI
      6 48 1
      8449 1024 (b6r5c_03bba_ev6_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_119 <|
  hr
private theorem b6r5c_03bba_ev6_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_03bba_m11 b6r5c_03bba_m12 b6r5c_03bba_m22
      b6r5c_03bba_m11Col b6r5c_03bba_m12Col b6r5c_03bba_m22Col
      b6r5c_03bba_hsI b6r5c_03bba_hσI b6r5c_03bba_heI
      6 48 1
      10513 1024 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_03bba_m11 b6r5c_03bba_m12 b6r5c_03bba_m22
      b6r5c_03bba_m11Col b6r5c_03bba_m12Col b6r5c_03bba_m22Col
      b6r5c_03bba_hsI b6r5c_03bba_hσI b6r5c_03bba_heI
      6 48 1
      9305 1024 (b6r5c_03bba_ev6_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_179 <|
  hr
private theorem b6r5c_03bba_ev6_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_03bba_m11 b6r5c_03bba_m12 b6r5c_03bba_m22
      b6r5c_03bba_m11Col b6r5c_03bba_m12Col b6r5c_03bba_m22Col
      b6r5c_03bba_hsI b6r5c_03bba_hσI b6r5c_03bba_heI
      6 48 1
      12985 1024 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_03bba_m11 b6r5c_03bba_m12 b6r5c_03bba_m22
      b6r5c_03bba_m11Col b6r5c_03bba_m12Col b6r5c_03bba_m22Col
      b6r5c_03bba_hsI b6r5c_03bba_hσI b6r5c_03bba_heI
      6 48 1
      10513 1024 (b6r5c_03bba_ev6_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_239 <|
  hr
private theorem b6r5c_03bba_ev6_ok_s4 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_03bba_m11 b6r5c_03bba_m12 b6r5c_03bba_m22
      b6r5c_03bba_m11Col b6r5c_03bba_m12Col b6r5c_03bba_m22Col
      b6r5c_03bba_hsI b6r5c_03bba_hσI b6r5c_03bba_heI
      6 48 1
      31673 1024 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_03bba_m11 b6r5c_03bba_m12 b6r5c_03bba_m22
      b6r5c_03bba_m11Col b6r5c_03bba_m12Col b6r5c_03bba_m22Col
      b6r5c_03bba_hsI b6r5c_03bba_hσI b6r5c_03bba_heI
      6 48 1
      12985 1024 (b6r5c_03bba_ev6_boxes_c4 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_284 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_285 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_286 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_287 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_288 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_289 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_290 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_291 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_292 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_293 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_294 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_295 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_296 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_297 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_298 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_299 <|
  hr
private theorem b6r5c_03bba_ev6_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_03bba_m11 b6r5c_03bba_m12 b6r5c_03bba_m22
      b6r5c_03bba_m11Col b6r5c_03bba_m12Col b6r5c_03bba_m22Col
      b6r5c_03bba_hsI b6r5c_03bba_hσI b6r5c_03bba_heI
      6 48 1
      31673 1024 b6r5c_03bba_ev6_boxes_c5 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_300 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_301 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_302 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_303 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_304 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_305 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_306 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_307 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_308 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_309 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_310 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_311 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_312 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_313 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_314 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_315 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bba_ev6_316 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem b6r5c_03bba_ev6_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_03bba_m11 b6r5c_03bba_m12 b6r5c_03bba_m22
      b6r5c_03bba_m11Col b6r5c_03bba_m12Col b6r5c_03bba_m22Col
      b6r5c_03bba_hsI b6r5c_03bba_hσI b6r5c_03bba_heI
      6 48 1
      7 1 b6r5c_03bba_ev6_boxes = true :=
  b6r5c_03bba_ev6_ok_s0 <|
  b6r5c_03bba_ev6_ok_s1 <|
  b6r5c_03bba_ev6_ok_s2 <|
  b6r5c_03bba_ev6_ok_s3 <|
  b6r5c_03bba_ev6_ok_s4 <|
  b6r5c_03bba_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
