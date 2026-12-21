/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP010Core

/-!
# Parent Even Continuum Chunk 3 for `[517/1000,5177/10000]x[5593/4000,1399/1000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp010_ev6_s0_0 :
    pcp010_evBoxOk 6
      ⟨1792, 1793, 256, 25, 10, 2⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_1 :
    pcp010_evBoxOk 6
      ⟨1793, 1795, 256, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_2 :
    pcp010_evBoxOk 6
      ⟨1795, 1796, 256, 25, 7, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_3 :
    pcp010_evBoxOk 6
      ⟨1796, 1797, 256, 25, 7, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_4 :
    pcp010_evBoxOk 6
      ⟨1797, 1798, 256, 25, 7, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_5 :
    pcp010_evBoxOk 6
      ⟨3596, 3597, 512, 25, 7, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_6 :
    pcp010_evBoxOk 6
      ⟨3597, 3598, 512, 25, 8, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_7 :
    pcp010_evBoxOk 6
      ⟨3598, 3599, 512, 25, 8, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_8 :
    pcp010_evBoxOk 6
      ⟨7198, 7199, 1024, 25, 8, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_9 :
    pcp010_evBoxOk 6
      ⟨7199, 7200, 1024, 25, 9, 2⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_10 :
    pcp010_evBoxOk 6
      ⟨7200, 7201, 1024, 25, 10, 2⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_11 :
    pcp010_evBoxOk 6
      ⟨7201, 7202, 1024, 25, 8, 2⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_12 :
    pcp010_evBoxOk 6
      ⟨7202, 7203, 1024, 25, 8, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_13 :
    pcp010_evBoxOk 6
      ⟨7203, 7205, 1024, 25, 8, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_14 :
    pcp010_evBoxOk 6
      ⟨7205, 7207, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_15 :
    pcp010_evBoxOk 6
      ⟨7207, 7211, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_16 :
    pcp010_evBoxOk 6
      ⟨7211, 7215, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_17 :
    pcp010_evBoxOk 6
      ⟨7215, 7223, 1024, 21, 8, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_18 :
    pcp010_evBoxOk 6
      ⟨7223, 7231, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_19 :
    pcp010_evBoxOk 6
      ⟨7231, 7239, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_20 :
    pcp010_evBoxOk 6
      ⟨7239, 7247, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_21 :
    pcp010_evBoxOk 6
      ⟨7247, 7263, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_22 :
    pcp010_evBoxOk 6
      ⟨7263, 7279, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_23 :
    pcp010_evBoxOk 6
      ⟨7279, 7295, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_24 :
    pcp010_evBoxOk 6
      ⟨7295, 7311, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_25 :
    pcp010_evBoxOk 6
      ⟨7311, 7327, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_26 :
    pcp010_evBoxOk 6
      ⟨7327, 7343, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_27 :
    pcp010_evBoxOk 6
      ⟨7343, 7359, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_28 :
    pcp010_evBoxOk 6
      ⟨7359, 7391, 1024, 21, 8, 2⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_29 :
    pcp010_evBoxOk 6
      ⟨7391, 7423, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_30 :
    pcp010_evBoxOk 6
      ⟨7423, 7455, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_31 :
    pcp010_evBoxOk 6
      ⟨7455, 7487, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_32 :
    pcp010_evBoxOk 6
      ⟨7487, 7519, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_33 :
    pcp010_evBoxOk 6
      ⟨7519, 7551, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_34 :
    pcp010_evBoxOk 6
      ⟨7551, 7583, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_35 :
    pcp010_evBoxOk 6
      ⟨7583, 7615, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_36 :
    pcp010_evBoxOk 6
      ⟨7615, 7647, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_37 :
    pcp010_evBoxOk 6
      ⟨7647, 7679, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_38 :
    pcp010_evBoxOk 6
      ⟨7679, 7711, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_39 :
    pcp010_evBoxOk 6
      ⟨7711, 7743, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_40 :
    pcp010_evBoxOk 6
      ⟨7743, 7775, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_41 :
    pcp010_evBoxOk 6
      ⟨7775, 7807, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_42 :
    pcp010_evBoxOk 6
      ⟨7807, 7839, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_43 :
    pcp010_evBoxOk 6
      ⟨7839, 7871, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_44 :
    pcp010_evBoxOk 6
      ⟨7871, 7903, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_45 :
    pcp010_evBoxOk 6
      ⟨7903, 7935, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_46 :
    pcp010_evBoxOk 6
      ⟨7935, 7967, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_47 :
    pcp010_evBoxOk 6
      ⟨7967, 7999, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_48 :
    pcp010_evBoxOk 6
      ⟨7999, 8031, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_49 :
    pcp010_evBoxOk 6
      ⟨8031, 8063, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_50 :
    pcp010_evBoxOk 6
      ⟨8063, 8095, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_51 :
    pcp010_evBoxOk 6
      ⟨8095, 8127, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_52 :
    pcp010_evBoxOk 6
      ⟨8127, 8159, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_53 :
    pcp010_evBoxOk 6
      ⟨8159, 8191, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_54 :
    pcp010_evBoxOk 6
      ⟨8191, 8223, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_55 :
    pcp010_evBoxOk 6
      ⟨8223, 8255, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_56 :
    pcp010_evBoxOk 6
      ⟨8255, 8287, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_57 :
    pcp010_evBoxOk 6
      ⟨8287, 8319, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_58 :
    pcp010_evBoxOk 6
      ⟨8319, 8351, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_59 :
    pcp010_evBoxOk 6
      ⟨8351, 8383, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_60 :
    pcp010_evBoxOk 6
      ⟨8383, 8415, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_61 :
    pcp010_evBoxOk 6
      ⟨8415, 8447, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_62 :
    pcp010_evBoxOk 6
      ⟨8447, 8463, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_63 :
    pcp010_evBoxOk 6
      ⟨8463, 8479, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_64 :
    pcp010_evBoxOk 6
      ⟨8479, 8495, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_65 :
    pcp010_evBoxOk 6
      ⟨8495, 8511, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_66 :
    pcp010_evBoxOk 6
      ⟨8511, 8527, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_67 :
    pcp010_evBoxOk 6
      ⟨8527, 8543, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_68 :
    pcp010_evBoxOk 6
      ⟨8543, 8559, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_69 :
    pcp010_evBoxOk 6
      ⟨8559, 8575, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_70 :
    pcp010_evBoxOk 6
      ⟨8575, 8591, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_71 :
    pcp010_evBoxOk 6
      ⟨8591, 8607, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_72 :
    pcp010_evBoxOk 6
      ⟨8607, 8623, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_73 :
    pcp010_evBoxOk 6
      ⟨8623, 8639, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_74 :
    pcp010_evBoxOk 6
      ⟨8639, 8655, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_75 :
    pcp010_evBoxOk 6
      ⟨8655, 8671, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_76 :
    pcp010_evBoxOk 6
      ⟨8671, 8687, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_77 :
    pcp010_evBoxOk 6
      ⟨8687, 8703, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_78 :
    pcp010_evBoxOk 6
      ⟨8703, 8711, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_79 :
    pcp010_evBoxOk 6
      ⟨8711, 8719, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_80 :
    pcp010_evBoxOk 6
      ⟨8719, 8727, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_81 :
    pcp010_evBoxOk 6
      ⟨8727, 8735, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_82 :
    pcp010_evBoxOk 6
      ⟨8735, 8743, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_83 :
    pcp010_evBoxOk 6
      ⟨8743, 8751, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_84 :
    pcp010_evBoxOk 6
      ⟨8751, 8759, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_85 :
    pcp010_evBoxOk 6
      ⟨8759, 8767, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_86 :
    pcp010_evBoxOk 6
      ⟨8767, 8775, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_87 :
    pcp010_evBoxOk 6
      ⟨8775, 8783, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_88 :
    pcp010_evBoxOk 6
      ⟨8783, 8791, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_89 :
    pcp010_evBoxOk 6
      ⟨8791, 8799, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_90 :
    pcp010_evBoxOk 6
      ⟨8799, 8807, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_91 :
    pcp010_evBoxOk 6
      ⟨8807, 8815, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_92 :
    pcp010_evBoxOk 6
      ⟨8815, 8823, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_93 :
    pcp010_evBoxOk 6
      ⟨8823, 8831, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_94 :
    pcp010_evBoxOk 6
      ⟨8831, 8839, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_95 :
    pcp010_evBoxOk 6
      ⟨8839, 8847, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_96 :
    pcp010_evBoxOk 6
      ⟨8847, 8855, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_97 :
    pcp010_evBoxOk 6
      ⟨8855, 8863, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_98 :
    pcp010_evBoxOk 6
      ⟨8863, 8871, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_99 :
    pcp010_evBoxOk 6
      ⟨8871, 8879, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_100 :
    pcp010_evBoxOk 6
      ⟨8879, 8887, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_101 :
    pcp010_evBoxOk 6
      ⟨8887, 8895, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_102 :
    pcp010_evBoxOk 6
      ⟨8895, 8903, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_103 :
    pcp010_evBoxOk 6
      ⟨8903, 8911, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_104 :
    pcp010_evBoxOk 6
      ⟨8911, 8919, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_105 :
    pcp010_evBoxOk 6
      ⟨8919, 8935, 1024, 20, 7, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_106 :
    pcp010_evBoxOk 6
      ⟨8935, 8951, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_107 :
    pcp010_evBoxOk 6
      ⟨8951, 8967, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_108 :
    pcp010_evBoxOk 6
      ⟨8967, 8983, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_109 :
    pcp010_evBoxOk 6
      ⟨8983, 8999, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_110 :
    pcp010_evBoxOk 6
      ⟨8999, 9015, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_111 :
    pcp010_evBoxOk 6
      ⟨9015, 9031, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_112 :
    pcp010_evBoxOk 6
      ⟨9031, 9047, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_113 :
    pcp010_evBoxOk 6
      ⟨9047, 9063, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_114 :
    pcp010_evBoxOk 6
      ⟨9063, 9079, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_115 :
    pcp010_evBoxOk 6
      ⟨9079, 9095, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_116 :
    pcp010_evBoxOk 6
      ⟨9095, 9111, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_117 :
    pcp010_evBoxOk 6
      ⟨9111, 9143, 1024, 20, 7, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_118 :
    pcp010_evBoxOk 6
      ⟨9143, 9175, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_119 :
    pcp010_evBoxOk 6
      ⟨9175, 9207, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_120 :
    pcp010_evBoxOk 6
      ⟨9207, 9239, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_121 :
    pcp010_evBoxOk 6
      ⟨9239, 9271, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_122 :
    pcp010_evBoxOk 6
      ⟨9271, 9303, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_123 :
    pcp010_evBoxOk 6
      ⟨9303, 9335, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_124 :
    pcp010_evBoxOk 6
      ⟨9335, 9367, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_125 :
    pcp010_evBoxOk 6
      ⟨9367, 9399, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_126 :
    pcp010_evBoxOk 6
      ⟨9399, 9431, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_127 :
    pcp010_evBoxOk 6
      ⟨9431, 9463, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_128 :
    pcp010_evBoxOk 6
      ⟨9463, 9495, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_129 :
    pcp010_evBoxOk 6
      ⟨9495, 9527, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_130 :
    pcp010_evBoxOk 6
      ⟨9527, 9559, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_131 :
    pcp010_evBoxOk 6
      ⟨9559, 9591, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_132 :
    pcp010_evBoxOk 6
      ⟨9591, 9623, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_133 :
    pcp010_evBoxOk 6
      ⟨9623, 9655, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_134 :
    pcp010_evBoxOk 6
      ⟨9655, 9687, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_135 :
    pcp010_evBoxOk 6
      ⟨9687, 9719, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_136 :
    pcp010_evBoxOk 6
      ⟨9719, 9751, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_137 :
    pcp010_evBoxOk 6
      ⟨9751, 9783, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_138 :
    pcp010_evBoxOk 6
      ⟨9783, 9815, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_139 :
    pcp010_evBoxOk 6
      ⟨9815, 9847, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_140 :
    pcp010_evBoxOk 6
      ⟨9847, 9879, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_141 :
    pcp010_evBoxOk 6
      ⟨9879, 9911, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_142 :
    pcp010_evBoxOk 6
      ⟨9911, 9943, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_143 :
    pcp010_evBoxOk 6
      ⟨9943, 9975, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_144 :
    pcp010_evBoxOk 6
      ⟨9975, 10007, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_145 :
    pcp010_evBoxOk 6
      ⟨10007, 10039, 1024, 20, 9, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_146 :
    pcp010_evBoxOk 6
      ⟨10039, 10055, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_147 :
    pcp010_evBoxOk 6
      ⟨10055, 10071, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_148 :
    pcp010_evBoxOk 6
      ⟨10071, 10087, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_149 :
    pcp010_evBoxOk 6
      ⟨10087, 10103, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_150 :
    pcp010_evBoxOk 6
      ⟨10103, 10119, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_151 :
    pcp010_evBoxOk 6
      ⟨10119, 10135, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_152 :
    pcp010_evBoxOk 6
      ⟨10135, 10151, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_153 :
    pcp010_evBoxOk 6
      ⟨10151, 10167, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_154 :
    pcp010_evBoxOk 6
      ⟨10167, 10183, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_155 :
    pcp010_evBoxOk 6
      ⟨10183, 10199, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_156 :
    pcp010_evBoxOk 6
      ⟨10199, 10215, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_157 :
    pcp010_evBoxOk 6
      ⟨10215, 10231, 1024, 20, 7, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_158 :
    pcp010_evBoxOk 6
      ⟨10231, 10239, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_159 :
    pcp010_evBoxOk 6
      ⟨10239, 10247, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_160 :
    pcp010_evBoxOk 6
      ⟨10247, 10255, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_161 :
    pcp010_evBoxOk 6
      ⟨10255, 10263, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_162 :
    pcp010_evBoxOk 6
      ⟨10263, 10271, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_163 :
    pcp010_evBoxOk 6
      ⟨10271, 10279, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_164 :
    pcp010_evBoxOk 6
      ⟨10279, 10287, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_165 :
    pcp010_evBoxOk 6
      ⟨10287, 10295, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_166 :
    pcp010_evBoxOk 6
      ⟨10295, 10303, 1024, 19, 7, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_167 :
    pcp010_evBoxOk 6
      ⟨10303, 10307, 1024, 23, 6, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_168 :
    pcp010_evBoxOk 6
      ⟨10307, 10311, 1024, 23, 6, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_169 :
    pcp010_evBoxOk 6
      ⟨10311, 10315, 1024, 23, 6, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_170 :
    pcp010_evBoxOk 6
      ⟨10315, 10319, 1024, 23, 6, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_171 :
    pcp010_evBoxOk 6
      ⟨10319, 10323, 1024, 23, 6, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_172 :
    pcp010_evBoxOk 6
      ⟨10323, 10327, 1024, 23, 7, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_173 :
    pcp010_evBoxOk 6
      ⟨10327, 10331, 1024, 23, 7, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_174 :
    pcp010_evBoxOk 6
      ⟨10331, 10335, 1024, 23, 7, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_175 :
    pcp010_evBoxOk 6
      ⟨10335, 10339, 1024, 23, 7, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_176 :
    pcp010_evBoxOk 6
      ⟨10339, 10343, 1024, 23, 7, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_177 :
    pcp010_evBoxOk 6
      ⟨10343, 10347, 1024, 23, 6, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_178 :
    pcp010_evBoxOk 6
      ⟨10347, 10351, 1024, 23, 6, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_179 :
    pcp010_evBoxOk 6
      ⟨10351, 10355, 1024, 23, 6, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_180 :
    pcp010_evBoxOk 6
      ⟨10355, 10359, 1024, 23, 6, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_181 :
    pcp010_evBoxOk 6
      ⟨10359, 10363, 1024, 23, 6, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_182 :
    pcp010_evBoxOk 6
      ⟨10363, 10367, 1024, 23, 6, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_183 :
    pcp010_evBoxOk 6
      ⟨10367, 10375, 1024, 19, 7, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_184 :
    pcp010_evBoxOk 6
      ⟨10375, 10383, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_185 :
    pcp010_evBoxOk 6
      ⟨10383, 10391, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_186 :
    pcp010_evBoxOk 6
      ⟨10391, 10399, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_187 :
    pcp010_evBoxOk 6
      ⟨10399, 10407, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_188 :
    pcp010_evBoxOk 6
      ⟨10407, 10415, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_189 :
    pcp010_evBoxOk 6
      ⟨10415, 10423, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_190 :
    pcp010_evBoxOk 6
      ⟨10423, 10431, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_191 :
    pcp010_evBoxOk 6
      ⟨10431, 10439, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_192 :
    pcp010_evBoxOk 6
      ⟨10439, 10455, 1024, 19, 7, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_193 :
    pcp010_evBoxOk 6
      ⟨10455, 10471, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_194 :
    pcp010_evBoxOk 6
      ⟨10471, 10487, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_195 :
    pcp010_evBoxOk 6
      ⟨10487, 10503, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_196 :
    pcp010_evBoxOk 6
      ⟨10503, 10519, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_197 :
    pcp010_evBoxOk 6
      ⟨10519, 10535, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_198 :
    pcp010_evBoxOk 6
      ⟨10535, 10551, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_199 :
    pcp010_evBoxOk 6
      ⟨10551, 10567, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_200 :
    pcp010_evBoxOk 6
      ⟨10567, 10583, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_201 :
    pcp010_evBoxOk 6
      ⟨10583, 10599, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_202 :
    pcp010_evBoxOk 6
      ⟨10599, 10615, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_203 :
    pcp010_evBoxOk 6
      ⟨10615, 10631, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_204 :
    pcp010_evBoxOk 6
      ⟨10631, 10647, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_205 :
    pcp010_evBoxOk 6
      ⟨10647, 10679, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_206 :
    pcp010_evBoxOk 6
      ⟨10679, 10711, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_207 :
    pcp010_evBoxOk 6
      ⟨10711, 10743, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_208 :
    pcp010_evBoxOk 6
      ⟨10743, 10775, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_209 :
    pcp010_evBoxOk 6
      ⟨10775, 10807, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_210 :
    pcp010_evBoxOk 6
      ⟨10807, 10839, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_211 :
    pcp010_evBoxOk 6
      ⟨10839, 10871, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_212 :
    pcp010_evBoxOk 6
      ⟨10871, 10903, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_213 :
    pcp010_evBoxOk 6
      ⟨10903, 10935, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_214 :
    pcp010_evBoxOk 6
      ⟨10935, 10967, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_215 :
    pcp010_evBoxOk 6
      ⟨10967, 10999, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_216 :
    pcp010_evBoxOk 6
      ⟨10999, 11031, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_217 :
    pcp010_evBoxOk 6
      ⟨11031, 11063, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_218 :
    pcp010_evBoxOk 6
      ⟨11063, 11095, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_219 :
    pcp010_evBoxOk 6
      ⟨11095, 11127, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_220 :
    pcp010_evBoxOk 6
      ⟨11127, 11159, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_221 :
    pcp010_evBoxOk 6
      ⟨11159, 11191, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_222 :
    pcp010_evBoxOk 6
      ⟨11191, 11223, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_223 :
    pcp010_evBoxOk 6
      ⟨11223, 11287, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_224 :
    pcp010_evBoxOk 6
      ⟨11287, 11351, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_225 :
    pcp010_evBoxOk 6
      ⟨11351, 11415, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_226 :
    pcp010_evBoxOk 6
      ⟨11415, 11479, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_227 :
    pcp010_evBoxOk 6
      ⟨11479, 11543, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_228 :
    pcp010_evBoxOk 6
      ⟨11543, 11607, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_229 :
    pcp010_evBoxOk 6
      ⟨11607, 11671, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_230 :
    pcp010_evBoxOk 6
      ⟨11671, 11735, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_231 :
    pcp010_evBoxOk 6
      ⟨11735, 11799, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_232 :
    pcp010_evBoxOk 6
      ⟨11799, 11863, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_233 :
    pcp010_evBoxOk 6
      ⟨11863, 11927, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_234 :
    pcp010_evBoxOk 6
      ⟨11927, 11991, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_235 :
    pcp010_evBoxOk 6
      ⟨11991, 12055, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_236 :
    pcp010_evBoxOk 6
      ⟨12055, 12119, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_237 :
    pcp010_evBoxOk 6
      ⟨12119, 12183, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_238 :
    pcp010_evBoxOk 6
      ⟨12183, 12247, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_239 :
    pcp010_evBoxOk 6
      ⟨12247, 12311, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_240 :
    pcp010_evBoxOk 6
      ⟨12311, 12375, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_241 :
    pcp010_evBoxOk 6
      ⟨12375, 12439, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_242 :
    pcp010_evBoxOk 6
      ⟨12439, 12503, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_243 :
    pcp010_evBoxOk 6
      ⟨12503, 12567, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_244 :
    pcp010_evBoxOk 6
      ⟨12567, 12631, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_245 :
    pcp010_evBoxOk 6
      ⟨12631, 12695, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_246 :
    pcp010_evBoxOk 6
      ⟨12695, 12759, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_247 :
    pcp010_evBoxOk 6
      ⟨12759, 12823, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_248 :
    pcp010_evBoxOk 6
      ⟨12823, 12887, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_249 :
    pcp010_evBoxOk 6
      ⟨12887, 12951, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_250 :
    pcp010_evBoxOk 6
      ⟨12951, 13015, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_251 :
    pcp010_evBoxOk 6
      ⟨13015, 13079, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_252 :
    pcp010_evBoxOk 6
      ⟨13079, 13143, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_253 :
    pcp010_evBoxOk 6
      ⟨13143, 13207, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_254 :
    pcp010_evBoxOk 6
      ⟨13207, 13271, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_255 :
    pcp010_evBoxOk 6
      ⟨13271, 13335, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_256 :
    pcp010_evBoxOk 6
      ⟨13335, 13463, 1024, 18, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_257 :
    pcp010_evBoxOk 6
      ⟨13463, 13591, 1024, 18, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_258 :
    pcp010_evBoxOk 6
      ⟨13591, 13719, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_259 :
    pcp010_evBoxOk 6
      ⟨13719, 13847, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_260 :
    pcp010_evBoxOk 6
      ⟨13847, 13975, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_261 :
    pcp010_evBoxOk 6
      ⟨13975, 14103, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_262 :
    pcp010_evBoxOk 6
      ⟨14103, 14231, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_263 :
    pcp010_evBoxOk 6
      ⟨14231, 14359, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_264 :
    pcp010_evBoxOk 6
      ⟨14359, 14487, 1024, 17, 4, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_265 :
    pcp010_evBoxOk 6
      ⟨14487, 14615, 1024, 17, 4, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_266 :
    pcp010_evBoxOk 6
      ⟨14615, 14743, 1024, 17, 4, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_267 :
    pcp010_evBoxOk 6
      ⟨14743, 14871, 1024, 17, 4, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_268 :
    pcp010_evBoxOk 6
      ⟨14871, 14999, 1024, 17, 4, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_269 :
    pcp010_evBoxOk 6
      ⟨14999, 15127, 1024, 17, 4, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_270 :
    pcp010_evBoxOk 6
      ⟨15127, 15255, 1024, 17, 4, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_271 :
    pcp010_evBoxOk 6
      ⟨15255, 15383, 1024, 17, 4, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_272 :
    pcp010_evBoxOk 6
      ⟨15383, 15511, 1024, 17, 4, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_273 :
    pcp010_evBoxOk 6
      ⟨15511, 15639, 1024, 17, 4, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_274 :
    pcp010_evBoxOk 6
      ⟨15639, 15767, 1024, 17, 3, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_275 :
    pcp010_evBoxOk 6
      ⟨15767, 15895, 1024, 17, 3, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_276 :
    pcp010_evBoxOk 6
      ⟨15895, 16023, 1024, 17, 3, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_277 :
    pcp010_evBoxOk 6
      ⟨16023, 16151, 1024, 17, 3, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_278 :
    pcp010_evBoxOk 6
      ⟨16151, 16279, 1024, 17, 3, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_279 :
    pcp010_evBoxOk 6
      ⟨16279, 16407, 1024, 17, 3, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_280 :
    pcp010_evBoxOk 6
      ⟨16407, 16535, 1024, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_281 :
    pcp010_evBoxOk 6
      ⟨16535, 16791, 1024, 16, 5, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_282 :
    pcp010_evBoxOk 6
      ⟨16791, 17047, 1024, 16, 4, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_283 :
    pcp010_evBoxOk 6
      ⟨17047, 17303, 1024, 16, 4, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_284 :
    pcp010_evBoxOk 6
      ⟨17303, 17559, 1024, 16, 4, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_285 :
    pcp010_evBoxOk 6
      ⟨17559, 17815, 1024, 16, 4, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_286 :
    pcp010_evBoxOk 6
      ⟨17815, 18071, 1024, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_287 :
    pcp010_evBoxOk 6
      ⟨18071, 18327, 1024, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_288 :
    pcp010_evBoxOk 6
      ⟨18327, 18583, 1024, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_289 :
    pcp010_evBoxOk 6
      ⟨18583, 18839, 1024, 15, 3, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_290 :
    pcp010_evBoxOk 6
      ⟨18839, 19095, 1024, 15, 3, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_291 :
    pcp010_evBoxOk 6
      ⟨19095, 19351, 1024, 15, 3, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_292 :
    pcp010_evBoxOk 6
      ⟨19351, 19607, 1024, 15, 3, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_293 :
    pcp010_evBoxOk 6
      ⟨19607, 19863, 1024, 15, 3, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_294 :
    pcp010_evBoxOk 6
      ⟨19863, 20119, 1024, 15, 3, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_295 :
    pcp010_evBoxOk 6
      ⟨20119, 20375, 1024, 15, 3, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_296 :
    pcp010_evBoxOk 6
      ⟨20375, 20631, 1024, 15, 3, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_297 :
    pcp010_evBoxOk 6
      ⟨20631, 20887, 1024, 14, 3, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_298 :
    pcp010_evBoxOk 6
      ⟨20887, 21143, 1024, 14, 3, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_299 :
    pcp010_evBoxOk 6
      ⟨21143, 21399, 1024, 14, 3, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_300 :
    pcp010_evBoxOk 6
      ⟨21399, 21911, 1024, 14, 4, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_301 :
    pcp010_evBoxOk 6
      ⟨21911, 22423, 1024, 14, 4, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_302 :
    pcp010_evBoxOk 6
      ⟨22423, 22935, 1024, 14, 3, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_303 :
    pcp010_evBoxOk 6
      ⟨22935, 23447, 1024, 13, 3, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_304 :
    pcp010_evBoxOk 6
      ⟨23447, 23959, 1024, 13, 3, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_305 :
    pcp010_evBoxOk 6
      ⟨23959, 24471, 1024, 13, 3, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_306 :
    pcp010_evBoxOk 6
      ⟨24471, 24983, 1024, 13, 3, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_307 :
    pcp010_evBoxOk 6
      ⟨24983, 25495, 1024, 12, 3, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_308 :
    pcp010_evBoxOk 6
      ⟨25495, 26007, 1024, 12, 4, 0⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_309 :
    pcp010_evBoxOk 6
      ⟨26007, 26519, 1024, 12, 3, 0⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_310 :
    pcp010_evBoxOk 6
      ⟨26519, 27031, 1024, 12, 3, 0⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_311 :
    pcp010_evBoxOk 6
      ⟨27031, 27543, 1024, 11, 3, 0⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_312 :
    pcp010_evBoxOk 6
      ⟨27543, 28055, 1024, 11, 3, 0⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_313 :
    pcp010_evBoxOk 6
      ⟨28055, 28567, 1024, 11, 3, 0⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_314 :
    pcp010_evBoxOk 6
      ⟨28567, 29079, 1024, 11, 3, 0⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_315 :
    pcp010_evBoxOk 6
      ⟨29079, 29591, 1024, 10, 3, 0⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_316 :
    pcp010_evBoxOk 6
      ⟨29591, 30103, 1024, 10, 3, 0⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_317 :
    pcp010_evBoxOk 6
      ⟨30103, 30615, 1024, 10, 3, 0⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_318 :
    pcp010_evBoxOk 6
      ⟨30615, 31639, 1024, 10, 4, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_319 :
    pcp010_evBoxOk 6
      ⟨31639, 32663, 1024, 9, 3, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_320 :
    pcp010_evBoxOk 6
      ⟨32663, 33687, 1024, 9, 4, 0⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_321 :
    pcp010_evBoxOk 6
      ⟨33687, 34711, 1024, 8, 3, 0⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_322 :
    pcp010_evBoxOk 6
      ⟨34711, 35735, 1024, 8, 3, 0⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_323 :
    pcp010_evBoxOk 6
      ⟨35735, 36759, 1024, 7, 3, 0⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_324 :
    pcp010_evBoxOk 6
      ⟨36759, 37783, 1024, 7, 3, 0⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_325 :
    pcp010_evBoxOk 6
      ⟨37783, 38807, 1024, 6, 3, 0⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_326 :
    pcp010_evBoxOk 6
      ⟨38807, 39831, 1024, 6, 3, 0⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_327 :
    pcp010_evBoxOk 6
      ⟨39831, 40855, 1024, 5, 3, 0⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_328 :
    pcp010_evBoxOk 6
      ⟨40855, 41879, 1024, 5, 3, 0⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_329 :
    pcp010_evBoxOk 6
      ⟨41879, 42903, 1024, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_330 :
    pcp010_evBoxOk 6
      ⟨42903, 43927, 1024, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_331 :
    pcp010_evBoxOk 6
      ⟨43927, 44951, 1024, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_332 :
    pcp010_evBoxOk 6
      ⟨44951, 45975, 1024, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_333 :
    pcp010_evBoxOk 6
      ⟨45975, 46999, 1024, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_334 :
    pcp010_evBoxOk 6
      ⟨46999, 48023, 1024, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp010_ev6_s0_335 :
    pcp010_evBoxOk 6
      ⟨48023, 49152, 1024, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp010_ev6_s0_boxes_c0 : List EvenFastBox :=
  [⟨1792, 1793, 256, 25, 10, 2⟩, ⟨1793, 1795, 256, 21, 7, 1⟩, ⟨1795, 1796, 256, 25, 7, 1⟩,
   ⟨1796, 1797, 256, 25, 7, 1⟩, ⟨1797, 1798, 256, 25, 7, 1⟩, ⟨3596, 3597, 512, 25, 7, 1⟩,
   ⟨3597, 3598, 512, 25, 8, 1⟩, ⟨3598, 3599, 512, 25, 8, 1⟩, ⟨7198, 7199, 1024, 25, 8, 1⟩,
   ⟨7199, 7200, 1024, 25, 9, 2⟩, ⟨7200, 7201, 1024, 25, 10, 2⟩, ⟨7201, 7202, 1024, 25, 8, 2⟩,
   ⟨7202, 7203, 1024, 25, 8, 1⟩, ⟨7203, 7205, 1024, 25, 8, 1⟩, ⟨7205, 7207, 1024, 25, 7, 1⟩,
   ⟨7207, 7211, 1024, 25, 7, 1⟩, ⟨7211, 7215, 1024, 25, 7, 1⟩, ⟨7215, 7223, 1024, 21, 8, 1⟩,
   ⟨7223, 7231, 1024, 21, 6, 1⟩, ⟨7231, 7239, 1024, 21, 6, 1⟩, ⟨7239, 7247, 1024, 21, 6, 1⟩,
   ⟨7247, 7263, 1024, 21, 6, 1⟩, ⟨7263, 7279, 1024, 21, 6, 1⟩, ⟨7279, 7295, 1024, 21, 6, 1⟩,
   ⟨7295, 7311, 1024, 21, 5, 1⟩, ⟨7311, 7327, 1024, 21, 5, 1⟩, ⟨7327, 7343, 1024, 21, 5, 1⟩,
   ⟨7343, 7359, 1024, 21, 5, 1⟩, ⟨7359, 7391, 1024, 21, 8, 2⟩, ⟨7391, 7423, 1024, 21, 6, 1⟩,
   ⟨7423, 7455, 1024, 21, 5, 1⟩, ⟨7455, 7487, 1024, 21, 5, 1⟩, ⟨7487, 7519, 1024, 21, 5, 1⟩,
   ⟨7519, 7551, 1024, 21, 5, 1⟩, ⟨7551, 7583, 1024, 21, 5, 1⟩, ⟨7583, 7615, 1024, 21, 5, 1⟩,
   ⟨7615, 7647, 1024, 21, 5, 1⟩, ⟨7647, 7679, 1024, 21, 5, 1⟩, ⟨7679, 7711, 1024, 21, 5, 1⟩,
   ⟨7711, 7743, 1024, 21, 5, 1⟩, ⟨7743, 7775, 1024, 21, 5, 1⟩, ⟨7775, 7807, 1024, 21, 5, 1⟩,
   ⟨7807, 7839, 1024, 21, 5, 1⟩, ⟨7839, 7871, 1024, 21, 5, 1⟩, ⟨7871, 7903, 1024, 21, 5, 1⟩,
   ⟨7903, 7935, 1024, 21, 5, 1⟩, ⟨7935, 7967, 1024, 21, 5, 1⟩, ⟨7967, 7999, 1024, 21, 5, 1⟩,
   ⟨7999, 8031, 1024, 21, 5, 1⟩, ⟨8031, 8063, 1024, 21, 5, 1⟩, ⟨8063, 8095, 1024, 21, 5, 1⟩,
   ⟨8095, 8127, 1024, 21, 5, 1⟩, ⟨8127, 8159, 1024, 21, 5, 1⟩, ⟨8159, 8191, 1024, 21, 5, 1⟩,
   ⟨8191, 8223, 1024, 21, 5, 1⟩, ⟨8223, 8255, 1024, 20, 5, 1⟩, ⟨8255, 8287, 1024, 20, 5, 1⟩,
   ⟨8287, 8319, 1024, 20, 5, 1⟩, ⟨8319, 8351, 1024, 20, 5, 1⟩, ⟨8351, 8383, 1024, 20, 5, 1⟩]
def pcp010_ev6_s0_boxes_c1 : List EvenFastBox :=
  [⟨8383, 8415, 1024, 20, 6, 1⟩, ⟨8415, 8447, 1024, 20, 6, 1⟩, ⟨8447, 8463, 1024, 20, 5, 1⟩,
   ⟨8463, 8479, 1024, 20, 5, 1⟩, ⟨8479, 8495, 1024, 20, 5, 1⟩, ⟨8495, 8511, 1024, 20, 5, 1⟩,
   ⟨8511, 8527, 1024, 20, 5, 1⟩, ⟨8527, 8543, 1024, 20, 5, 1⟩, ⟨8543, 8559, 1024, 20, 5, 1⟩,
   ⟨8559, 8575, 1024, 20, 5, 1⟩, ⟨8575, 8591, 1024, 20, 5, 1⟩, ⟨8591, 8607, 1024, 20, 5, 1⟩,
   ⟨8607, 8623, 1024, 20, 5, 1⟩, ⟨8623, 8639, 1024, 20, 5, 1⟩, ⟨8639, 8655, 1024, 20, 6, 1⟩,
   ⟨8655, 8671, 1024, 20, 6, 1⟩, ⟨8671, 8687, 1024, 20, 6, 1⟩, ⟨8687, 8703, 1024, 20, 6, 1⟩,
   ⟨8703, 8711, 1024, 20, 5, 1⟩, ⟨8711, 8719, 1024, 20, 5, 1⟩, ⟨8719, 8727, 1024, 20, 6, 1⟩,
   ⟨8727, 8735, 1024, 20, 6, 1⟩, ⟨8735, 8743, 1024, 20, 6, 1⟩, ⟨8743, 8751, 1024, 20, 6, 1⟩,
   ⟨8751, 8759, 1024, 20, 6, 1⟩, ⟨8759, 8767, 1024, 20, 6, 1⟩, ⟨8767, 8775, 1024, 20, 6, 1⟩,
   ⟨8775, 8783, 1024, 20, 6, 1⟩, ⟨8783, 8791, 1024, 20, 6, 1⟩, ⟨8791, 8799, 1024, 20, 6, 1⟩,
   ⟨8799, 8807, 1024, 20, 6, 1⟩, ⟨8807, 8815, 1024, 20, 6, 1⟩, ⟨8815, 8823, 1024, 20, 6, 1⟩,
   ⟨8823, 8831, 1024, 20, 6, 1⟩, ⟨8831, 8839, 1024, 20, 6, 1⟩, ⟨8839, 8847, 1024, 20, 6, 1⟩,
   ⟨8847, 8855, 1024, 20, 6, 1⟩, ⟨8855, 8863, 1024, 20, 6, 1⟩, ⟨8863, 8871, 1024, 20, 6, 1⟩,
   ⟨8871, 8879, 1024, 20, 6, 1⟩, ⟨8879, 8887, 1024, 20, 6, 1⟩, ⟨8887, 8895, 1024, 20, 6, 1⟩,
   ⟨8895, 8903, 1024, 20, 6, 1⟩, ⟨8903, 8911, 1024, 20, 6, 1⟩, ⟨8911, 8919, 1024, 20, 5, 1⟩,
   ⟨8919, 8935, 1024, 20, 7, 1⟩, ⟨8935, 8951, 1024, 20, 6, 1⟩, ⟨8951, 8967, 1024, 20, 6, 1⟩,
   ⟨8967, 8983, 1024, 20, 6, 1⟩, ⟨8983, 8999, 1024, 20, 5, 1⟩, ⟨8999, 9015, 1024, 20, 5, 1⟩,
   ⟨9015, 9031, 1024, 20, 5, 1⟩, ⟨9031, 9047, 1024, 20, 5, 1⟩, ⟨9047, 9063, 1024, 20, 5, 1⟩,
   ⟨9063, 9079, 1024, 20, 5, 1⟩, ⟨9079, 9095, 1024, 20, 5, 1⟩, ⟨9095, 9111, 1024, 20, 5, 1⟩,
   ⟨9111, 9143, 1024, 20, 7, 1⟩, ⟨9143, 9175, 1024, 20, 6, 1⟩, ⟨9175, 9207, 1024, 20, 5, 1⟩]
def pcp010_ev6_s0_boxes_c2 : List EvenFastBox :=
  [⟨9207, 9239, 1024, 20, 5, 1⟩, ⟨9239, 9271, 1024, 20, 5, 1⟩, ⟨9271, 9303, 1024, 20, 5, 1⟩,
   ⟨9303, 9335, 1024, 20, 5, 1⟩, ⟨9335, 9367, 1024, 20, 5, 1⟩, ⟨9367, 9399, 1024, 20, 5, 1⟩,
   ⟨9399, 9431, 1024, 20, 5, 1⟩, ⟨9431, 9463, 1024, 20, 5, 1⟩, ⟨9463, 9495, 1024, 20, 5, 1⟩,
   ⟨9495, 9527, 1024, 20, 5, 1⟩, ⟨9527, 9559, 1024, 20, 5, 1⟩, ⟨9559, 9591, 1024, 20, 5, 1⟩,
   ⟨9591, 9623, 1024, 20, 5, 1⟩, ⟨9623, 9655, 1024, 20, 5, 1⟩, ⟨9655, 9687, 1024, 20, 5, 1⟩,
   ⟨9687, 9719, 1024, 20, 5, 1⟩, ⟨9719, 9751, 1024, 20, 5, 1⟩, ⟨9751, 9783, 1024, 20, 5, 1⟩,
   ⟨9783, 9815, 1024, 20, 5, 1⟩, ⟨9815, 9847, 1024, 20, 5, 1⟩, ⟨9847, 9879, 1024, 20, 5, 1⟩,
   ⟨9879, 9911, 1024, 20, 5, 1⟩, ⟨9911, 9943, 1024, 20, 5, 1⟩, ⟨9943, 9975, 1024, 20, 5, 1⟩,
   ⟨9975, 10007, 1024, 20, 6, 1⟩, ⟨10007, 10039, 1024, 20, 9, 1⟩, ⟨10039, 10055, 1024, 20, 5, 1⟩,
   ⟨10055, 10071, 1024, 20, 5, 1⟩, ⟨10071, 10087, 1024, 20, 5, 1⟩, ⟨10087, 10103, 1024, 20, 5, 1⟩,
   ⟨10103, 10119, 1024, 20, 5, 1⟩, ⟨10119, 10135, 1024, 20, 5, 1⟩, ⟨10135, 10151, 1024, 20, 5, 1⟩,
   ⟨10151, 10167, 1024, 20, 5, 1⟩, ⟨10167, 10183, 1024, 20, 6, 1⟩, ⟨10183, 10199, 1024, 20, 6, 1⟩,
   ⟨10199, 10215, 1024, 20, 6, 1⟩, ⟨10215, 10231, 1024, 20, 7, 1⟩, ⟨10231, 10239, 1024, 20, 6, 1⟩,
   ⟨10239, 10247, 1024, 20, 6, 1⟩, ⟨10247, 10255, 1024, 19, 6, 1⟩, ⟨10255, 10263, 1024, 19, 6, 1⟩,
   ⟨10263, 10271, 1024, 19, 6, 1⟩, ⟨10271, 10279, 1024, 19, 6, 1⟩, ⟨10279, 10287, 1024, 19, 6, 1⟩,
   ⟨10287, 10295, 1024, 19, 6, 1⟩, ⟨10295, 10303, 1024, 19, 7, 1⟩, ⟨10303, 10307, 1024, 23, 6, 1⟩,
   ⟨10307, 10311, 1024, 23, 6, 1⟩, ⟨10311, 10315, 1024, 23, 6, 1⟩, ⟨10315, 10319, 1024, 23, 6, 1⟩,
   ⟨10319, 10323, 1024, 23, 6, 1⟩, ⟨10323, 10327, 1024, 23, 7, 1⟩, ⟨10327, 10331, 1024, 23, 7, 1⟩,
   ⟨10331, 10335, 1024, 23, 7, 1⟩, ⟨10335, 10339, 1024, 23, 7, 1⟩, ⟨10339, 10343, 1024, 23, 7, 1⟩,
   ⟨10343, 10347, 1024, 23, 6, 1⟩, ⟨10347, 10351, 1024, 23, 6, 1⟩, ⟨10351, 10355, 1024, 23, 6, 1⟩]
def pcp010_ev6_s0_boxes_c3 : List EvenFastBox :=
  [⟨10355, 10359, 1024, 23, 6, 1⟩, ⟨10359, 10363, 1024, 23, 6, 1⟩, ⟨10363, 10367, 1024, 23, 6, 1⟩,
   ⟨10367, 10375, 1024, 19, 7, 1⟩, ⟨10375, 10383, 1024, 19, 6, 1⟩, ⟨10383, 10391, 1024, 19, 6, 1⟩,
   ⟨10391, 10399, 1024, 19, 6, 1⟩, ⟨10399, 10407, 1024, 19, 6, 1⟩, ⟨10407, 10415, 1024, 19, 6, 1⟩,
   ⟨10415, 10423, 1024, 19, 6, 1⟩, ⟨10423, 10431, 1024, 19, 6, 1⟩, ⟨10431, 10439, 1024, 19, 6, 1⟩,
   ⟨10439, 10455, 1024, 19, 7, 1⟩, ⟨10455, 10471, 1024, 19, 6, 1⟩, ⟨10471, 10487, 1024, 19, 6, 1⟩,
   ⟨10487, 10503, 1024, 19, 6, 1⟩, ⟨10503, 10519, 1024, 19, 5, 1⟩, ⟨10519, 10535, 1024, 19, 5, 1⟩,
   ⟨10535, 10551, 1024, 19, 5, 1⟩, ⟨10551, 10567, 1024, 19, 5, 1⟩, ⟨10567, 10583, 1024, 19, 5, 1⟩,
   ⟨10583, 10599, 1024, 19, 5, 1⟩, ⟨10599, 10615, 1024, 19, 5, 1⟩, ⟨10615, 10631, 1024, 19, 5, 1⟩,
   ⟨10631, 10647, 1024, 19, 5, 1⟩, ⟨10647, 10679, 1024, 19, 6, 1⟩, ⟨10679, 10711, 1024, 19, 5, 1⟩,
   ⟨10711, 10743, 1024, 19, 5, 1⟩, ⟨10743, 10775, 1024, 19, 5, 1⟩, ⟨10775, 10807, 1024, 19, 5, 1⟩,
   ⟨10807, 10839, 1024, 19, 5, 1⟩, ⟨10839, 10871, 1024, 19, 5, 1⟩, ⟨10871, 10903, 1024, 19, 5, 1⟩,
   ⟨10903, 10935, 1024, 19, 5, 1⟩, ⟨10935, 10967, 1024, 19, 5, 1⟩, ⟨10967, 10999, 1024, 19, 5, 1⟩,
   ⟨10999, 11031, 1024, 19, 5, 1⟩, ⟨11031, 11063, 1024, 19, 4, 1⟩, ⟨11063, 11095, 1024, 19, 4, 1⟩,
   ⟨11095, 11127, 1024, 19, 4, 1⟩, ⟨11127, 11159, 1024, 19, 4, 1⟩, ⟨11159, 11191, 1024, 19, 4, 1⟩,
   ⟨11191, 11223, 1024, 19, 4, 1⟩, ⟨11223, 11287, 1024, 19, 6, 1⟩, ⟨11287, 11351, 1024, 19, 5, 1⟩,
   ⟨11351, 11415, 1024, 19, 5, 1⟩, ⟨11415, 11479, 1024, 19, 5, 1⟩, ⟨11479, 11543, 1024, 19, 5, 1⟩,
   ⟨11543, 11607, 1024, 19, 5, 1⟩, ⟨11607, 11671, 1024, 19, 4, 1⟩, ⟨11671, 11735, 1024, 19, 4, 1⟩,
   ⟨11735, 11799, 1024, 19, 4, 1⟩, ⟨11799, 11863, 1024, 19, 4, 1⟩, ⟨11863, 11927, 1024, 19, 4, 1⟩,
   ⟨11927, 11991, 1024, 19, 4, 1⟩, ⟨11991, 12055, 1024, 19, 4, 1⟩, ⟨12055, 12119, 1024, 19, 4, 1⟩,
   ⟨12119, 12183, 1024, 19, 4, 1⟩, ⟨12183, 12247, 1024, 19, 4, 1⟩, ⟨12247, 12311, 1024, 19, 4, 1⟩]
def pcp010_ev6_s0_boxes_c4 : List EvenFastBox :=
  [⟨12311, 12375, 1024, 18, 4, 1⟩, ⟨12375, 12439, 1024, 18, 4, 1⟩, ⟨12439, 12503, 1024, 18, 4, 1⟩,
   ⟨12503, 12567, 1024, 18, 4, 1⟩, ⟨12567, 12631, 1024, 18, 4, 1⟩, ⟨12631, 12695, 1024, 18, 4, 1⟩,
   ⟨12695, 12759, 1024, 18, 4, 1⟩, ⟨12759, 12823, 1024, 18, 4, 1⟩, ⟨12823, 12887, 1024, 18, 4, 1⟩,
   ⟨12887, 12951, 1024, 18, 4, 1⟩, ⟨12951, 13015, 1024, 18, 4, 1⟩, ⟨13015, 13079, 1024, 18, 4, 1⟩,
   ⟨13079, 13143, 1024, 18, 4, 1⟩, ⟨13143, 13207, 1024, 18, 4, 1⟩, ⟨13207, 13271, 1024, 18, 4, 1⟩,
   ⟨13271, 13335, 1024, 18, 4, 1⟩, ⟨13335, 13463, 1024, 18, 5, 1⟩, ⟨13463, 13591, 1024, 18, 5, 1⟩,
   ⟨13591, 13719, 1024, 18, 4, 1⟩, ⟨13719, 13847, 1024, 18, 4, 1⟩, ⟨13847, 13975, 1024, 18, 4, 1⟩,
   ⟨13975, 14103, 1024, 18, 4, 1⟩, ⟨14103, 14231, 1024, 18, 4, 1⟩, ⟨14231, 14359, 1024, 18, 4, 1⟩,
   ⟨14359, 14487, 1024, 17, 4, 1⟩, ⟨14487, 14615, 1024, 17, 4, 1⟩, ⟨14615, 14743, 1024, 17, 4, 1⟩,
   ⟨14743, 14871, 1024, 17, 4, 1⟩, ⟨14871, 14999, 1024, 17, 4, 1⟩, ⟨14999, 15127, 1024, 17, 4, 1⟩,
   ⟨15127, 15255, 1024, 17, 4, 1⟩, ⟨15255, 15383, 1024, 17, 4, 1⟩, ⟨15383, 15511, 1024, 17, 4, 1⟩,
   ⟨15511, 15639, 1024, 17, 4, 1⟩, ⟨15639, 15767, 1024, 17, 3, 1⟩, ⟨15767, 15895, 1024, 17, 3, 1⟩,
   ⟨15895, 16023, 1024, 17, 3, 1⟩, ⟨16023, 16151, 1024, 17, 3, 1⟩, ⟨16151, 16279, 1024, 17, 3, 1⟩,
   ⟨16279, 16407, 1024, 17, 3, 1⟩, ⟨16407, 16535, 1024, 16, 3, 1⟩, ⟨16535, 16791, 1024, 16, 5, 1⟩,
   ⟨16791, 17047, 1024, 16, 4, 1⟩, ⟨17047, 17303, 1024, 16, 4, 1⟩, ⟨17303, 17559, 1024, 16, 4, 1⟩,
   ⟨17559, 17815, 1024, 16, 4, 1⟩, ⟨17815, 18071, 1024, 16, 3, 1⟩, ⟨18071, 18327, 1024, 16, 3, 1⟩,
   ⟨18327, 18583, 1024, 16, 3, 1⟩, ⟨18583, 18839, 1024, 15, 3, 1⟩, ⟨18839, 19095, 1024, 15, 3, 1⟩,
   ⟨19095, 19351, 1024, 15, 3, 1⟩, ⟨19351, 19607, 1024, 15, 3, 1⟩, ⟨19607, 19863, 1024, 15, 3, 1⟩,
   ⟨19863, 20119, 1024, 15, 3, 1⟩, ⟨20119, 20375, 1024, 15, 3, 1⟩, ⟨20375, 20631, 1024, 15, 3, 1⟩,
   ⟨20631, 20887, 1024, 14, 3, 1⟩, ⟨20887, 21143, 1024, 14, 3, 1⟩, ⟨21143, 21399, 1024, 14, 3, 1⟩]
def pcp010_ev6_s0_boxes_c5 : List EvenFastBox :=
  [⟨21399, 21911, 1024, 14, 4, 1⟩, ⟨21911, 22423, 1024, 14, 4, 1⟩, ⟨22423, 22935, 1024, 14, 3, 1⟩,
   ⟨22935, 23447, 1024, 13, 3, 1⟩, ⟨23447, 23959, 1024, 13, 3, 1⟩, ⟨23959, 24471, 1024, 13, 3, 1⟩,
   ⟨24471, 24983, 1024, 13, 3, 1⟩, ⟨24983, 25495, 1024, 12, 3, 1⟩, ⟨25495, 26007, 1024, 12, 4, 0⟩,
   ⟨26007, 26519, 1024, 12, 3, 0⟩, ⟨26519, 27031, 1024, 12, 3, 0⟩, ⟨27031, 27543, 1024, 11, 3, 0⟩,
   ⟨27543, 28055, 1024, 11, 3, 0⟩, ⟨28055, 28567, 1024, 11, 3, 0⟩, ⟨28567, 29079, 1024, 11, 3, 0⟩,
   ⟨29079, 29591, 1024, 10, 3, 0⟩, ⟨29591, 30103, 1024, 10, 3, 0⟩, ⟨30103, 30615, 1024, 10, 3, 0⟩,
   ⟨30615, 31639, 1024, 10, 4, 1⟩, ⟨31639, 32663, 1024, 9, 3, 1⟩, ⟨32663, 33687, 1024, 9, 4, 0⟩,
   ⟨33687, 34711, 1024, 8, 3, 0⟩, ⟨34711, 35735, 1024, 8, 3, 0⟩, ⟨35735, 36759, 1024, 7, 3, 0⟩,
   ⟨36759, 37783, 1024, 7, 3, 0⟩, ⟨37783, 38807, 1024, 6, 3, 0⟩, ⟨38807, 39831, 1024, 6, 3, 0⟩,
   ⟨39831, 40855, 1024, 5, 3, 0⟩, ⟨40855, 41879, 1024, 5, 3, 0⟩, ⟨41879, 42903, 1024, 4, 3, 0⟩,
   ⟨42903, 43927, 1024, 4, 3, 0⟩, ⟨43927, 44951, 1024, 3, 3, 0⟩, ⟨44951, 45975, 1024, 3, 3, 0⟩,
   ⟨45975, 46999, 1024, 2, 2, 0⟩, ⟨46999, 48023, 1024, 2, 2, 0⟩, ⟨48023, 49152, 1024, 1, 1, 0⟩]
def pcp010_ev6_s0_boxes : List EvenFastBox :=
  pcp010_ev6_s0_boxes_c0 ++ pcp010_ev6_s0_boxes_c1 ++ pcp010_ev6_s0_boxes_c2 ++
  pcp010_ev6_s0_boxes_c3 ++ pcp010_ev6_s0_boxes_c4 ++ pcp010_ev6_s0_boxes_c5
private theorem pcp010_ev6_s0_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp010_m11 pcp010_m12 pcp010_m22
      pcp010_m11Col pcp010_m12Col pcp010_m22Col
      pcp010_hsI pcp010_hσI pcp010_heI
      6 48 1 49152 1024
      8383 1024 rest = true) :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp010_m11 pcp010_m12 pcp010_m22
      pcp010_m11Col pcp010_m12Col pcp010_m22Col
      pcp010_hsI pcp010_hσI pcp010_heI
      6 48 1 49152 1024
      1792 256 (pcp010_ev6_s0_boxes_c0 ++ rest) = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_15 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_16 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_17 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_18 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_19 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_20 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_21 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_22 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_23 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_24 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_25 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_26 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_27 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_28 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_29 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_30 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_31 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_32 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_33 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_34 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_35 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_36 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_37 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_38 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_39 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_40 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_41 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_42 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_43 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_44 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_45 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_46 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_47 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_48 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_49 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_50 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_51 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_52 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_53 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_54 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_55 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_56 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_57 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_58 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_59 <|
  hr
private theorem pcp010_ev6_s0_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp010_m11 pcp010_m12 pcp010_m22
      pcp010_m11Col pcp010_m12Col pcp010_m22Col
      pcp010_hsI pcp010_hσI pcp010_heI
      6 48 1 49152 1024
      9207 1024 rest = true) :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp010_m11 pcp010_m12 pcp010_m22
      pcp010_m11Col pcp010_m12Col pcp010_m22Col
      pcp010_hsI pcp010_hσI pcp010_heI
      6 48 1 49152 1024
      8383 1024 (pcp010_ev6_s0_boxes_c1 ++ rest) = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_60 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_61 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_62 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_63 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_64 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_65 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_66 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_67 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_68 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_69 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_70 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_71 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_72 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_73 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_74 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_75 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_76 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_77 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_78 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_79 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_80 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_81 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_82 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_83 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_84 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_85 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_86 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_87 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_88 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_89 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_90 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_91 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_92 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_93 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_94 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_95 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_96 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_97 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_98 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_99 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_100 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_101 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_102 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_103 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_104 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_105 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_106 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_107 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_108 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_109 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_110 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_111 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_112 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_113 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_114 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_115 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_116 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_117 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_118 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_119 <|
  hr
private theorem pcp010_ev6_s0_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp010_m11 pcp010_m12 pcp010_m22
      pcp010_m11Col pcp010_m12Col pcp010_m22Col
      pcp010_hsI pcp010_hσI pcp010_heI
      6 48 1 49152 1024
      10355 1024 rest = true) :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp010_m11 pcp010_m12 pcp010_m22
      pcp010_m11Col pcp010_m12Col pcp010_m22Col
      pcp010_hsI pcp010_hσI pcp010_heI
      6 48 1 49152 1024
      9207 1024 (pcp010_ev6_s0_boxes_c2 ++ rest) = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_120 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_121 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_122 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_123 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_124 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_125 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_126 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_127 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_128 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_129 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_130 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_131 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_132 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_133 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_134 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_135 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_136 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_137 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_138 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_139 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_140 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_141 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_142 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_143 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_144 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_145 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_146 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_147 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_148 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_149 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_150 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_151 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_152 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_153 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_154 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_155 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_156 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_157 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_158 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_159 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_160 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_161 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_162 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_163 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_164 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_165 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_166 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_167 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_168 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_169 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_170 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_171 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_172 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_173 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_174 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_175 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_176 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_177 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_178 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_179 <|
  hr
private theorem pcp010_ev6_s0_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp010_m11 pcp010_m12 pcp010_m22
      pcp010_m11Col pcp010_m12Col pcp010_m22Col
      pcp010_hsI pcp010_hσI pcp010_heI
      6 48 1 49152 1024
      12311 1024 rest = true) :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp010_m11 pcp010_m12 pcp010_m22
      pcp010_m11Col pcp010_m12Col pcp010_m22Col
      pcp010_hsI pcp010_hσI pcp010_heI
      6 48 1 49152 1024
      10355 1024 (pcp010_ev6_s0_boxes_c3 ++ rest) = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_180 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_181 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_182 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_183 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_184 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_185 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_186 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_187 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_188 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_189 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_190 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_191 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_192 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_193 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_194 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_195 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_196 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_197 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_198 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_199 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_200 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_201 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_202 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_203 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_204 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_205 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_206 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_207 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_208 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_209 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_210 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_211 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_212 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_213 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_214 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_215 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_216 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_217 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_218 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_219 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_220 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_221 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_222 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_223 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_224 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_225 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_226 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_227 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_228 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_229 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_230 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_231 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_232 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_233 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_234 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_235 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_236 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_237 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_238 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_239 <|
  hr
private theorem pcp010_ev6_s0_ok_s4 {rest : List EvenFastBox}
    (hr : checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp010_m11 pcp010_m12 pcp010_m22
      pcp010_m11Col pcp010_m12Col pcp010_m22Col
      pcp010_hsI pcp010_hσI pcp010_heI
      6 48 1 49152 1024
      21399 1024 rest = true) :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp010_m11 pcp010_m12 pcp010_m22
      pcp010_m11Col pcp010_m12Col pcp010_m22Col
      pcp010_hsI pcp010_hσI pcp010_heI
      6 48 1 49152 1024
      12311 1024 (pcp010_ev6_s0_boxes_c4 ++ rest) = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_240 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_241 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_242 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_243 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_244 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_245 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_246 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_247 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_248 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_249 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_250 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_251 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_252 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_253 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_254 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_255 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_256 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_257 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_258 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_259 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_260 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_261 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_262 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_263 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_264 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_265 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_266 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_267 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_268 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_269 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_270 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_271 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_272 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_273 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_274 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_275 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_276 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_277 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_278 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_279 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_280 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_281 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_282 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_283 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_284 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_285 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_286 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_287 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_288 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_289 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_290 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_291 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_292 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_293 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_294 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_295 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_296 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_297 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_298 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_299 <|
  hr
private theorem pcp010_ev6_s0_ok_last :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp010_m11 pcp010_m12 pcp010_m22
      pcp010_m11Col pcp010_m12Col pcp010_m22Col
      pcp010_hsI pcp010_hσI pcp010_heI
      6 48 1 49152 1024
      21399 1024 pcp010_ev6_s0_boxes_c5 = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_300 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_301 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_302 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_303 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_304 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_305 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_306 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_307 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_308 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_309 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_310 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_311 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_312 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_313 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_314 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_315 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_316 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_317 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_318 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_319 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_320 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_321 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_322 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_323 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_324 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_325 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_326 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_327 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_328 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_329 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_330 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_331 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_332 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_333 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_334 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev6_s0_335 <|
  checkEvenSegFast_nil (by decide)
theorem pcp010_ev6_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp010_m11 pcp010_m12 pcp010_m22
      pcp010_m11Col pcp010_m12Col pcp010_m22Col
      pcp010_hsI pcp010_hσI pcp010_heI
      6 48 1 49152 1024
      1792 256 pcp010_ev6_s0_boxes = true :=
  pcp010_ev6_s0_ok_s0 <|
  pcp010_ev6_s0_ok_s1 <|
  pcp010_ev6_s0_ok_s2 <|
  pcp010_ev6_s0_ok_s3 <|
  pcp010_ev6_s0_ok_s4 <|
  pcp010_ev6_s0_ok_last

theorem pcp010_ev6_s0 :
    OnRect 10340 10354 27965 27980 20000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp010_alpha 48 1 6
        1792 256 49152 1024) :=
  pcp010_evenSeg 6 1792 256 (by decide) 49152 1024 (by decide)
    pcp010_ev6_s0_boxes rfl pcp010_ev6_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
