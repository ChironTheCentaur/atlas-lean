/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R2AZ00baCore

/-!
# Mixed Even Chunk 3 for `[0.5176,0.5177]x[1.39775,1.397875]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `b6r2az_00ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r2az_00ba_ev6_0 :
    b6r2az_00ba_evBoxOk 6 ⟨1792, 1793, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_1 :
    b6r2az_00ba_evBoxOk 6 ⟨1793, 1794, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_2 :
    b6r2az_00ba_evBoxOk 6 ⟨1794, 1795, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_3 :
    b6r2az_00ba_evBoxOk 6 ⟨1795, 1796, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_4 :
    b6r2az_00ba_evBoxOk 6 ⟨1796, 1797, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_5 :
    b6r2az_00ba_evBoxOk 6 ⟨3594, 3595, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_6 :
    b6r2az_00ba_evBoxOk 6 ⟨3595, 3596, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_7 :
    b6r2az_00ba_evBoxOk 6 ⟨3596, 3597, 512, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_8 :
    b6r2az_00ba_evBoxOk 6 ⟨3597, 3598, 512, 25, 9, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_9 :
    b6r2az_00ba_evBoxOk 6 ⟨7196, 7197, 1024, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_10 :
    b6r2az_00ba_evBoxOk 6 ⟨7197, 7199, 1024, 25, 9, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_11 :
    b6r2az_00ba_evBoxOk 6 ⟨7199, 7201, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_12 :
    b6r2az_00ba_evBoxOk 6 ⟨7201, 7203, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_13 :
    b6r2az_00ba_evBoxOk 6 ⟨7203, 7207, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_14 :
    b6r2az_00ba_evBoxOk 6 ⟨7207, 7211, 1024, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_15 :
    b6r2az_00ba_evBoxOk 6 ⟨7211, 7215, 1024, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_16 :
    b6r2az_00ba_evBoxOk 6 ⟨7215, 7223, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_17 :
    b6r2az_00ba_evBoxOk 6 ⟨7223, 7231, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_18 :
    b6r2az_00ba_evBoxOk 6 ⟨7231, 7239, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_19 :
    b6r2az_00ba_evBoxOk 6 ⟨7239, 7247, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_20 :
    b6r2az_00ba_evBoxOk 6 ⟨7247, 7263, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_21 :
    b6r2az_00ba_evBoxOk 6 ⟨7263, 7279, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_22 :
    b6r2az_00ba_evBoxOk 6 ⟨7279, 7295, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_23 :
    b6r2az_00ba_evBoxOk 6 ⟨7295, 7311, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_24 :
    b6r2az_00ba_evBoxOk 6 ⟨7311, 7327, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_25 :
    b6r2az_00ba_evBoxOk 6 ⟨7327, 7343, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_26 :
    b6r2az_00ba_evBoxOk 6 ⟨7343, 7359, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_27 :
    b6r2az_00ba_evBoxOk 6 ⟨7359, 7375, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_28 :
    b6r2az_00ba_evBoxOk 6 ⟨7375, 7391, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_29 :
    b6r2az_00ba_evBoxOk 6 ⟨7391, 7407, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_30 :
    b6r2az_00ba_evBoxOk 6 ⟨7407, 7439, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_31 :
    b6r2az_00ba_evBoxOk 6 ⟨7439, 7471, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_32 :
    b6r2az_00ba_evBoxOk 6 ⟨7471, 7503, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_33 :
    b6r2az_00ba_evBoxOk 6 ⟨7503, 7535, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_34 :
    b6r2az_00ba_evBoxOk 6 ⟨7535, 7567, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_35 :
    b6r2az_00ba_evBoxOk 6 ⟨7567, 7599, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_36 :
    b6r2az_00ba_evBoxOk 6 ⟨7599, 7631, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_37 :
    b6r2az_00ba_evBoxOk 6 ⟨7631, 7663, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_38 :
    b6r2az_00ba_evBoxOk 6 ⟨7663, 7695, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_39 :
    b6r2az_00ba_evBoxOk 6 ⟨7695, 7727, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_40 :
    b6r2az_00ba_evBoxOk 6 ⟨7727, 7759, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_41 :
    b6r2az_00ba_evBoxOk 6 ⟨7759, 7791, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_42 :
    b6r2az_00ba_evBoxOk 6 ⟨7791, 7823, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_43 :
    b6r2az_00ba_evBoxOk 6 ⟨7823, 7855, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_44 :
    b6r2az_00ba_evBoxOk 6 ⟨7855, 7887, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_45 :
    b6r2az_00ba_evBoxOk 6 ⟨7887, 7919, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_46 :
    b6r2az_00ba_evBoxOk 6 ⟨7919, 7951, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_47 :
    b6r2az_00ba_evBoxOk 6 ⟨7951, 7983, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_48 :
    b6r2az_00ba_evBoxOk 6 ⟨7983, 8015, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_49 :
    b6r2az_00ba_evBoxOk 6 ⟨8015, 8047, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_50 :
    b6r2az_00ba_evBoxOk 6 ⟨8047, 8079, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_51 :
    b6r2az_00ba_evBoxOk 6 ⟨8079, 8111, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_52 :
    b6r2az_00ba_evBoxOk 6 ⟨8111, 8143, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_53 :
    b6r2az_00ba_evBoxOk 6 ⟨8143, 8175, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_54 :
    b6r2az_00ba_evBoxOk 6 ⟨8175, 8207, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_55 :
    b6r2az_00ba_evBoxOk 6 ⟨8207, 8239, 1024, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_56 :
    b6r2az_00ba_evBoxOk 6 ⟨8239, 8255, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_57 :
    b6r2az_00ba_evBoxOk 6 ⟨8255, 8271, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_58 :
    b6r2az_00ba_evBoxOk 6 ⟨8271, 8287, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_59 :
    b6r2az_00ba_evBoxOk 6 ⟨8287, 8303, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_60 :
    b6r2az_00ba_evBoxOk 6 ⟨8303, 8319, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_61 :
    b6r2az_00ba_evBoxOk 6 ⟨8319, 8335, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_62 :
    b6r2az_00ba_evBoxOk 6 ⟨8335, 8351, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_63 :
    b6r2az_00ba_evBoxOk 6 ⟨8351, 8367, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_64 :
    b6r2az_00ba_evBoxOk 6 ⟨8367, 8383, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_65 :
    b6r2az_00ba_evBoxOk 6 ⟨8383, 8399, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_66 :
    b6r2az_00ba_evBoxOk 6 ⟨8399, 8415, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_67 :
    b6r2az_00ba_evBoxOk 6 ⟨8415, 8431, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_68 :
    b6r2az_00ba_evBoxOk 6 ⟨8431, 8447, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_69 :
    b6r2az_00ba_evBoxOk 6 ⟨8447, 8463, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_70 :
    b6r2az_00ba_evBoxOk 6 ⟨8463, 8479, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_71 :
    b6r2az_00ba_evBoxOk 6 ⟨8479, 8495, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_72 :
    b6r2az_00ba_evBoxOk 6 ⟨8495, 8511, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_73 :
    b6r2az_00ba_evBoxOk 6 ⟨8511, 8527, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_74 :
    b6r2az_00ba_evBoxOk 6 ⟨8527, 8543, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_75 :
    b6r2az_00ba_evBoxOk 6 ⟨8543, 8559, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_76 :
    b6r2az_00ba_evBoxOk 6 ⟨8559, 8567, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_77 :
    b6r2az_00ba_evBoxOk 6 ⟨8567, 8575, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_78 :
    b6r2az_00ba_evBoxOk 6 ⟨8575, 8583, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_79 :
    b6r2az_00ba_evBoxOk 6 ⟨8583, 8591, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_80 :
    b6r2az_00ba_evBoxOk 6 ⟨8591, 8599, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_81 :
    b6r2az_00ba_evBoxOk 6 ⟨8599, 8607, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_82 :
    b6r2az_00ba_evBoxOk 6 ⟨8607, 8615, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_83 :
    b6r2az_00ba_evBoxOk 6 ⟨8615, 8623, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_84 :
    b6r2az_00ba_evBoxOk 6 ⟨8623, 8631, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_85 :
    b6r2az_00ba_evBoxOk 6 ⟨8631, 8639, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_86 :
    b6r2az_00ba_evBoxOk 6 ⟨8639, 8647, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_87 :
    b6r2az_00ba_evBoxOk 6 ⟨8647, 8655, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_88 :
    b6r2az_00ba_evBoxOk 6 ⟨8655, 8663, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_89 :
    b6r2az_00ba_evBoxOk 6 ⟨8663, 8671, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_90 :
    b6r2az_00ba_evBoxOk 6 ⟨8671, 8679, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_91 :
    b6r2az_00ba_evBoxOk 6 ⟨8679, 8687, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_92 :
    b6r2az_00ba_evBoxOk 6 ⟨8687, 8695, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_93 :
    b6r2az_00ba_evBoxOk 6 ⟨8695, 8703, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_94 :
    b6r2az_00ba_evBoxOk 6 ⟨8703, 8711, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_95 :
    b6r2az_00ba_evBoxOk 6 ⟨8711, 8719, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_96 :
    b6r2az_00ba_evBoxOk 6 ⟨8719, 8727, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_97 :
    b6r2az_00ba_evBoxOk 6 ⟨8727, 8735, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_98 :
    b6r2az_00ba_evBoxOk 6 ⟨8735, 8743, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_99 :
    b6r2az_00ba_evBoxOk 6 ⟨8743, 8751, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_100 :
    b6r2az_00ba_evBoxOk 6 ⟨8751, 8759, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_101 :
    b6r2az_00ba_evBoxOk 6 ⟨8759, 8767, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_102 :
    b6r2az_00ba_evBoxOk 6 ⟨8767, 8775, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_103 :
    b6r2az_00ba_evBoxOk 6 ⟨8775, 8783, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_104 :
    b6r2az_00ba_evBoxOk 6 ⟨8783, 8791, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_105 :
    b6r2az_00ba_evBoxOk 6 ⟨8791, 8799, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_106 :
    b6r2az_00ba_evBoxOk 6 ⟨8799, 8807, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_107 :
    b6r2az_00ba_evBoxOk 6 ⟨8807, 8815, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_108 :
    b6r2az_00ba_evBoxOk 6 ⟨8815, 8823, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_109 :
    b6r2az_00ba_evBoxOk 6 ⟨8823, 8839, 1024, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_110 :
    b6r2az_00ba_evBoxOk 6 ⟨8839, 8855, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_111 :
    b6r2az_00ba_evBoxOk 6 ⟨8855, 8871, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_112 :
    b6r2az_00ba_evBoxOk 6 ⟨8871, 8887, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_113 :
    b6r2az_00ba_evBoxOk 6 ⟨8887, 8903, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_114 :
    b6r2az_00ba_evBoxOk 6 ⟨8903, 8919, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_115 :
    b6r2az_00ba_evBoxOk 6 ⟨8919, 8935, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_116 :
    b6r2az_00ba_evBoxOk 6 ⟨8935, 8951, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_117 :
    b6r2az_00ba_evBoxOk 6 ⟨8951, 8967, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_118 :
    b6r2az_00ba_evBoxOk 6 ⟨8967, 8983, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_119 :
    b6r2az_00ba_evBoxOk 6 ⟨8983, 8999, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_120 :
    b6r2az_00ba_evBoxOk 6 ⟨8999, 9015, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_121 :
    b6r2az_00ba_evBoxOk 6 ⟨9015, 9031, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_122 :
    b6r2az_00ba_evBoxOk 6 ⟨9031, 9047, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_123 :
    b6r2az_00ba_evBoxOk 6 ⟨9047, 9063, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_124 :
    b6r2az_00ba_evBoxOk 6 ⟨9063, 9079, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_125 :
    b6r2az_00ba_evBoxOk 6 ⟨9079, 9111, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_126 :
    b6r2az_00ba_evBoxOk 6 ⟨9111, 9143, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_127 :
    b6r2az_00ba_evBoxOk 6 ⟨9143, 9175, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_128 :
    b6r2az_00ba_evBoxOk 6 ⟨9175, 9207, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_129 :
    b6r2az_00ba_evBoxOk 6 ⟨9207, 9239, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_130 :
    b6r2az_00ba_evBoxOk 6 ⟨9239, 9271, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_131 :
    b6r2az_00ba_evBoxOk 6 ⟨9271, 9303, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_132 :
    b6r2az_00ba_evBoxOk 6 ⟨9303, 9335, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_133 :
    b6r2az_00ba_evBoxOk 6 ⟨9335, 9367, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_134 :
    b6r2az_00ba_evBoxOk 6 ⟨9367, 9399, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_135 :
    b6r2az_00ba_evBoxOk 6 ⟨9399, 9431, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_136 :
    b6r2az_00ba_evBoxOk 6 ⟨9431, 9463, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_137 :
    b6r2az_00ba_evBoxOk 6 ⟨9463, 9495, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_138 :
    b6r2az_00ba_evBoxOk 6 ⟨9495, 9527, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_139 :
    b6r2az_00ba_evBoxOk 6 ⟨9527, 9559, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_140 :
    b6r2az_00ba_evBoxOk 6 ⟨9559, 9591, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_141 :
    b6r2az_00ba_evBoxOk 6 ⟨9591, 9623, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_142 :
    b6r2az_00ba_evBoxOk 6 ⟨9623, 9655, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_143 :
    b6r2az_00ba_evBoxOk 6 ⟨9655, 9687, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_144 :
    b6r2az_00ba_evBoxOk 6 ⟨9687, 9719, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_145 :
    b6r2az_00ba_evBoxOk 6 ⟨9719, 9751, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_146 :
    b6r2az_00ba_evBoxOk 6 ⟨9751, 9783, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_147 :
    b6r2az_00ba_evBoxOk 6 ⟨9783, 9815, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_148 :
    b6r2az_00ba_evBoxOk 6 ⟨9815, 9847, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_149 :
    b6r2az_00ba_evBoxOk 6 ⟨9847, 9879, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_150 :
    b6r2az_00ba_evBoxOk 6 ⟨9879, 9911, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_151 :
    b6r2az_00ba_evBoxOk 6 ⟨9911, 9943, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_152 :
    b6r2az_00ba_evBoxOk 6 ⟨9943, 9975, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_153 :
    b6r2az_00ba_evBoxOk 6 ⟨9975, 10007, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_154 :
    b6r2az_00ba_evBoxOk 6 ⟨10007, 10039, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_155 :
    b6r2az_00ba_evBoxOk 6 ⟨10039, 10071, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_156 :
    b6r2az_00ba_evBoxOk 6 ⟨10071, 10087, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_157 :
    b6r2az_00ba_evBoxOk 6 ⟨10087, 10103, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_158 :
    b6r2az_00ba_evBoxOk 6 ⟨10103, 10119, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_159 :
    b6r2az_00ba_evBoxOk 6 ⟨10119, 10135, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_160 :
    b6r2az_00ba_evBoxOk 6 ⟨10135, 10151, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_161 :
    b6r2az_00ba_evBoxOk 6 ⟨10151, 10167, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_162 :
    b6r2az_00ba_evBoxOk 6 ⟨10167, 10183, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_163 :
    b6r2az_00ba_evBoxOk 6 ⟨10183, 10199, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_164 :
    b6r2az_00ba_evBoxOk 6 ⟨10199, 10215, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_165 :
    b6r2az_00ba_evBoxOk 6 ⟨10215, 10231, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_166 :
    b6r2az_00ba_evBoxOk 6 ⟨10231, 10247, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_167 :
    b6r2az_00ba_evBoxOk 6 ⟨10247, 10263, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_168 :
    b6r2az_00ba_evBoxOk 6 ⟨10263, 10279, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_169 :
    b6r2az_00ba_evBoxOk 6 ⟨10279, 10295, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_170 :
    b6r2az_00ba_evBoxOk 6 ⟨10295, 10311, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_171 :
    b6r2az_00ba_evBoxOk 6 ⟨10311, 10319, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_172 :
    b6r2az_00ba_evBoxOk 6 ⟨10319, 10327, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_173 :
    b6r2az_00ba_evBoxOk 6 ⟨10327, 10335, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_174 :
    b6r2az_00ba_evBoxOk 6 ⟨10335, 10343, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_175 :
    b6r2az_00ba_evBoxOk 6 ⟨10343, 10351, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_176 :
    b6r2az_00ba_evBoxOk 6 ⟨10351, 10359, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_177 :
    b6r2az_00ba_evBoxOk 6 ⟨10359, 10367, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_178 :
    b6r2az_00ba_evBoxOk 6 ⟨10367, 10375, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_179 :
    b6r2az_00ba_evBoxOk 6 ⟨10375, 10383, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_180 :
    b6r2az_00ba_evBoxOk 6 ⟨10383, 10391, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_181 :
    b6r2az_00ba_evBoxOk 6 ⟨10391, 10399, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_182 :
    b6r2az_00ba_evBoxOk 6 ⟨10399, 10407, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_183 :
    b6r2az_00ba_evBoxOk 6 ⟨10407, 10415, 1024, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_184 :
    b6r2az_00ba_evBoxOk 6 ⟨10415, 10423, 1024, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_185 :
    b6r2az_00ba_evBoxOk 6 ⟨10423, 10431, 1024, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_186 :
    b6r2az_00ba_evBoxOk 6 ⟨10431, 10439, 1024, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_187 :
    b6r2az_00ba_evBoxOk 6 ⟨10439, 10447, 1024, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_188 :
    b6r2az_00ba_evBoxOk 6 ⟨10447, 10455, 1024, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_189 :
    b6r2az_00ba_evBoxOk 6 ⟨10455, 10463, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_190 :
    b6r2az_00ba_evBoxOk 6 ⟨10463, 10471, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_191 :
    b6r2az_00ba_evBoxOk 6 ⟨10471, 10479, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_192 :
    b6r2az_00ba_evBoxOk 6 ⟨10479, 10487, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_193 :
    b6r2az_00ba_evBoxOk 6 ⟨10487, 10495, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_194 :
    b6r2az_00ba_evBoxOk 6 ⟨10495, 10503, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_195 :
    b6r2az_00ba_evBoxOk 6 ⟨10503, 10511, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_196 :
    b6r2az_00ba_evBoxOk 6 ⟨10511, 10519, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_197 :
    b6r2az_00ba_evBoxOk 6 ⟨10519, 10527, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_198 :
    b6r2az_00ba_evBoxOk 6 ⟨10527, 10535, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_199 :
    b6r2az_00ba_evBoxOk 6 ⟨10535, 10543, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_200 :
    b6r2az_00ba_evBoxOk 6 ⟨10543, 10551, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_201 :
    b6r2az_00ba_evBoxOk 6 ⟨10551, 10567, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_202 :
    b6r2az_00ba_evBoxOk 6 ⟨10567, 10583, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_203 :
    b6r2az_00ba_evBoxOk 6 ⟨10583, 10599, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_204 :
    b6r2az_00ba_evBoxOk 6 ⟨10599, 10615, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_205 :
    b6r2az_00ba_evBoxOk 6 ⟨10615, 10631, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_206 :
    b6r2az_00ba_evBoxOk 6 ⟨10631, 10647, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_207 :
    b6r2az_00ba_evBoxOk 6 ⟨10647, 10663, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_208 :
    b6r2az_00ba_evBoxOk 6 ⟨10663, 10679, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_209 :
    b6r2az_00ba_evBoxOk 6 ⟨10679, 10695, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_210 :
    b6r2az_00ba_evBoxOk 6 ⟨10695, 10711, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_211 :
    b6r2az_00ba_evBoxOk 6 ⟨10711, 10727, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_212 :
    b6r2az_00ba_evBoxOk 6 ⟨10727, 10743, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_213 :
    b6r2az_00ba_evBoxOk 6 ⟨10743, 10759, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_214 :
    b6r2az_00ba_evBoxOk 6 ⟨10759, 10775, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_215 :
    b6r2az_00ba_evBoxOk 6 ⟨10775, 10791, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_216 :
    b6r2az_00ba_evBoxOk 6 ⟨10791, 10823, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_217 :
    b6r2az_00ba_evBoxOk 6 ⟨10823, 10855, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_218 :
    b6r2az_00ba_evBoxOk 6 ⟨10855, 10887, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_219 :
    b6r2az_00ba_evBoxOk 6 ⟨10887, 10919, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_220 :
    b6r2az_00ba_evBoxOk 6 ⟨10919, 10951, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_221 :
    b6r2az_00ba_evBoxOk 6 ⟨10951, 10983, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_222 :
    b6r2az_00ba_evBoxOk 6 ⟨10983, 11015, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_223 :
    b6r2az_00ba_evBoxOk 6 ⟨11015, 11047, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_224 :
    b6r2az_00ba_evBoxOk 6 ⟨11047, 11079, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_225 :
    b6r2az_00ba_evBoxOk 6 ⟨11079, 11111, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_226 :
    b6r2az_00ba_evBoxOk 6 ⟨11111, 11143, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_227 :
    b6r2az_00ba_evBoxOk 6 ⟨11143, 11175, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_228 :
    b6r2az_00ba_evBoxOk 6 ⟨11175, 11207, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_229 :
    b6r2az_00ba_evBoxOk 6 ⟨11207, 11239, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_230 :
    b6r2az_00ba_evBoxOk 6 ⟨11239, 11271, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_231 :
    b6r2az_00ba_evBoxOk 6 ⟨11271, 11303, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_232 :
    b6r2az_00ba_evBoxOk 6 ⟨11303, 11335, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_233 :
    b6r2az_00ba_evBoxOk 6 ⟨11335, 11367, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_234 :
    b6r2az_00ba_evBoxOk 6 ⟨11367, 11399, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_235 :
    b6r2az_00ba_evBoxOk 6 ⟨11399, 11431, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_236 :
    b6r2az_00ba_evBoxOk 6 ⟨11431, 11463, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_237 :
    b6r2az_00ba_evBoxOk 6 ⟨11463, 11495, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_238 :
    b6r2az_00ba_evBoxOk 6 ⟨11495, 11527, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_239 :
    b6r2az_00ba_evBoxOk 6 ⟨11527, 11591, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_240 :
    b6r2az_00ba_evBoxOk 6 ⟨11591, 11655, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_241 :
    b6r2az_00ba_evBoxOk 6 ⟨11655, 11719, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_242 :
    b6r2az_00ba_evBoxOk 6 ⟨11719, 11783, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_243 :
    b6r2az_00ba_evBoxOk 6 ⟨11783, 11847, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_244 :
    b6r2az_00ba_evBoxOk 6 ⟨11847, 11911, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_245 :
    b6r2az_00ba_evBoxOk 6 ⟨11911, 11975, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_246 :
    b6r2az_00ba_evBoxOk 6 ⟨11975, 12039, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_247 :
    b6r2az_00ba_evBoxOk 6 ⟨12039, 12103, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_248 :
    b6r2az_00ba_evBoxOk 6 ⟨12103, 12167, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_249 :
    b6r2az_00ba_evBoxOk 6 ⟨12167, 12231, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_250 :
    b6r2az_00ba_evBoxOk 6 ⟨12231, 12295, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_251 :
    b6r2az_00ba_evBoxOk 6 ⟨12295, 12359, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_252 :
    b6r2az_00ba_evBoxOk 6 ⟨12359, 12423, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_253 :
    b6r2az_00ba_evBoxOk 6 ⟨12423, 12487, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_254 :
    b6r2az_00ba_evBoxOk 6 ⟨12487, 12551, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_255 :
    b6r2az_00ba_evBoxOk 6 ⟨12551, 12615, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_256 :
    b6r2az_00ba_evBoxOk 6 ⟨12615, 12679, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_257 :
    b6r2az_00ba_evBoxOk 6 ⟨12679, 12743, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_258 :
    b6r2az_00ba_evBoxOk 6 ⟨12743, 12807, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_259 :
    b6r2az_00ba_evBoxOk 6 ⟨12807, 12871, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_260 :
    b6r2az_00ba_evBoxOk 6 ⟨12871, 12935, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_261 :
    b6r2az_00ba_evBoxOk 6 ⟨12935, 12999, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_262 :
    b6r2az_00ba_evBoxOk 6 ⟨12999, 13063, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_263 :
    b6r2az_00ba_evBoxOk 6 ⟨13063, 13127, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_264 :
    b6r2az_00ba_evBoxOk 6 ⟨13127, 13191, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_265 :
    b6r2az_00ba_evBoxOk 6 ⟨13191, 13255, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_266 :
    b6r2az_00ba_evBoxOk 6 ⟨13255, 13319, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_267 :
    b6r2az_00ba_evBoxOk 6 ⟨13319, 13383, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_268 :
    b6r2az_00ba_evBoxOk 6 ⟨13383, 13447, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_269 :
    b6r2az_00ba_evBoxOk 6 ⟨13447, 13511, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_270 :
    b6r2az_00ba_evBoxOk 6 ⟨13511, 13575, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_271 :
    b6r2az_00ba_evBoxOk 6 ⟨13575, 13703, 1024, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_272 :
    b6r2az_00ba_evBoxOk 6 ⟨13703, 13831, 1024, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_273 :
    b6r2az_00ba_evBoxOk 6 ⟨13831, 13959, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_274 :
    b6r2az_00ba_evBoxOk 6 ⟨13959, 14087, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_275 :
    b6r2az_00ba_evBoxOk 6 ⟨14087, 14215, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_276 :
    b6r2az_00ba_evBoxOk 6 ⟨14215, 14343, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_277 :
    b6r2az_00ba_evBoxOk 6 ⟨14343, 14471, 1024, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_278 :
    b6r2az_00ba_evBoxOk 6 ⟨14471, 14599, 1024, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_279 :
    b6r2az_00ba_evBoxOk 6 ⟨14599, 14727, 1024, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_280 :
    b6r2az_00ba_evBoxOk 6 ⟨14727, 14855, 1024, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_281 :
    b6r2az_00ba_evBoxOk 6 ⟨14855, 14983, 1024, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_282 :
    b6r2az_00ba_evBoxOk 6 ⟨14983, 15111, 1024, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_283 :
    b6r2az_00ba_evBoxOk 6 ⟨15111, 15239, 1024, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_284 :
    b6r2az_00ba_evBoxOk 6 ⟨15239, 15367, 1024, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_285 :
    b6r2az_00ba_evBoxOk 6 ⟨15367, 15495, 1024, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_286 :
    b6r2az_00ba_evBoxOk 6 ⟨15495, 15623, 1024, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_287 :
    b6r2az_00ba_evBoxOk 6 ⟨15623, 15751, 1024, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_288 :
    b6r2az_00ba_evBoxOk 6 ⟨15751, 15879, 1024, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_289 :
    b6r2az_00ba_evBoxOk 6 ⟨15879, 16007, 1024, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_290 :
    b6r2az_00ba_evBoxOk 6 ⟨16007, 16135, 1024, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_291 :
    b6r2az_00ba_evBoxOk 6 ⟨16135, 16263, 1024, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_292 :
    b6r2az_00ba_evBoxOk 6 ⟨16263, 16519, 1024, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_293 :
    b6r2az_00ba_evBoxOk 6 ⟨16519, 16775, 1024, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_294 :
    b6r2az_00ba_evBoxOk 6 ⟨16775, 17031, 1024, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_295 :
    b6r2az_00ba_evBoxOk 6 ⟨17031, 17287, 1024, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_296 :
    b6r2az_00ba_evBoxOk 6 ⟨17287, 17543, 1024, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_297 :
    b6r2az_00ba_evBoxOk 6 ⟨17543, 17799, 1024, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_298 :
    b6r2az_00ba_evBoxOk 6 ⟨17799, 18055, 1024, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_299 :
    b6r2az_00ba_evBoxOk 6 ⟨18055, 18311, 1024, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_300 :
    b6r2az_00ba_evBoxOk 6 ⟨18311, 18567, 1024, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_301 :
    b6r2az_00ba_evBoxOk 6 ⟨18567, 18823, 1024, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_302 :
    b6r2az_00ba_evBoxOk 6 ⟨18823, 19079, 1024, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_303 :
    b6r2az_00ba_evBoxOk 6 ⟨19079, 19335, 1024, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_304 :
    b6r2az_00ba_evBoxOk 6 ⟨19335, 19591, 1024, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_305 :
    b6r2az_00ba_evBoxOk 6 ⟨19591, 19847, 1024, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_306 :
    b6r2az_00ba_evBoxOk 6 ⟨19847, 20103, 1024, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_307 :
    b6r2az_00ba_evBoxOk 6 ⟨20103, 20359, 1024, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_308 :
    b6r2az_00ba_evBoxOk 6 ⟨20359, 20871, 1024, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_309 :
    b6r2az_00ba_evBoxOk 6 ⟨20871, 21383, 1024, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_310 :
    b6r2az_00ba_evBoxOk 6 ⟨21383, 21895, 1024, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_311 :
    b6r2az_00ba_evBoxOk 6 ⟨21895, 22407, 1024, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_312 :
    b6r2az_00ba_evBoxOk 6 ⟨22407, 22919, 1024, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_313 :
    b6r2az_00ba_evBoxOk 6 ⟨22919, 23431, 1024, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_314 :
    b6r2az_00ba_evBoxOk 6 ⟨23431, 23943, 1024, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_315 :
    b6r2az_00ba_evBoxOk 6 ⟨23943, 24455, 1024, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_316 :
    b6r2az_00ba_evBoxOk 6 ⟨24455, 24967, 1024, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_317 :
    b6r2az_00ba_evBoxOk 6 ⟨24967, 25479, 1024, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_318 :
    b6r2az_00ba_evBoxOk 6 ⟨25479, 25991, 1024, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_319 :
    b6r2az_00ba_evBoxOk 6 ⟨25991, 26503, 1024, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_320 :
    b6r2az_00ba_evBoxOk 6 ⟨26503, 27015, 1024, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_321 :
    b6r2az_00ba_evBoxOk 6 ⟨27015, 27527, 1024, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_322 :
    b6r2az_00ba_evBoxOk 6 ⟨27527, 28039, 1024, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_323 :
    b6r2az_00ba_evBoxOk 6 ⟨28039, 28551, 1024, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_324 :
    b6r2az_00ba_evBoxOk 6 ⟨28551, 29063, 1024, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_325 :
    b6r2az_00ba_evBoxOk 6 ⟨29063, 30087, 1024, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_326 :
    b6r2az_00ba_evBoxOk 6 ⟨30087, 31111, 1024, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_327 :
    b6r2az_00ba_evBoxOk 6 ⟨31111, 32135, 1024, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_328 :
    b6r2az_00ba_evBoxOk 6 ⟨32135, 33159, 1024, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_329 :
    b6r2az_00ba_evBoxOk 6 ⟨33159, 34183, 1024, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_330 :
    b6r2az_00ba_evBoxOk 6 ⟨34183, 35207, 1024, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_331 :
    b6r2az_00ba_evBoxOk 6 ⟨35207, 36231, 1024, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_332 :
    b6r2az_00ba_evBoxOk 6 ⟨36231, 37255, 1024, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_333 :
    b6r2az_00ba_evBoxOk 6 ⟨37255, 38279, 1024, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_334 :
    b6r2az_00ba_evBoxOk 6 ⟨38279, 39303, 1024, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_335 :
    b6r2az_00ba_evBoxOk 6 ⟨39303, 40327, 1024, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_336 :
    b6r2az_00ba_evBoxOk 6 ⟨40327, 41351, 1024, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_337 :
    b6r2az_00ba_evBoxOk 6 ⟨41351, 42375, 1024, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_338 :
    b6r2az_00ba_evBoxOk 6 ⟨42375, 43399, 1024, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_339 :
    b6r2az_00ba_evBoxOk 6 ⟨43399, 44423, 1024, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_340 :
    b6r2az_00ba_evBoxOk 6 ⟨44423, 45447, 1024, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_341 :
    b6r2az_00ba_evBoxOk 6 ⟨45447, 46471, 1024, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_342 :
    b6r2az_00ba_evBoxOk 6 ⟨46471, 47495, 1024, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_343 :
    b6r2az_00ba_evBoxOk 6 ⟨47495, 49152, 1024, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6r2az_00ba_ev6_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2az_00ba_m11 b6r2az_00ba_m12 b6r2az_00ba_m22
      b6r2az_00ba_m11Col b6r2az_00ba_m12Col b6r2az_00ba_m22Col
      b6r2az_00ba_hsI b6r2az_00ba_hσI b6r2az_00ba_heI
      6 48 1
      8303 1024 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2az_00ba_m11 b6r2az_00ba_m12 b6r2az_00ba_m22
      b6r2az_00ba_m11Col b6r2az_00ba_m12Col b6r2az_00ba_m22Col
      b6r2az_00ba_hsI b6r2az_00ba_hσI b6r2az_00ba_heI
      6 48 1
      7 1 (b6r2az_00ba_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_59 <|
  hr
private theorem b6r2az_00ba_ev6_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2az_00ba_m11 b6r2az_00ba_m12 b6r2az_00ba_m22
      b6r2az_00ba_m11Col b6r2az_00ba_m12Col b6r2az_00ba_m22Col
      b6r2az_00ba_hsI b6r2az_00ba_hσI b6r2az_00ba_heI
      6 48 1
      8999 1024 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2az_00ba_m11 b6r2az_00ba_m12 b6r2az_00ba_m22
      b6r2az_00ba_m11Col b6r2az_00ba_m12Col b6r2az_00ba_m22Col
      b6r2az_00ba_hsI b6r2az_00ba_hσI b6r2az_00ba_heI
      6 48 1
      8303 1024 (b6r2az_00ba_ev6_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_119 <|
  hr
private theorem b6r2az_00ba_ev6_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2az_00ba_m11 b6r2az_00ba_m12 b6r2az_00ba_m22
      b6r2az_00ba_m11Col b6r2az_00ba_m12Col b6r2az_00ba_m22Col
      b6r2az_00ba_hsI b6r2az_00ba_hσI b6r2az_00ba_heI
      6 48 1
      10383 1024 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2az_00ba_m11 b6r2az_00ba_m12 b6r2az_00ba_m22
      b6r2az_00ba_m11Col b6r2az_00ba_m12Col b6r2az_00ba_m22Col
      b6r2az_00ba_hsI b6r2az_00ba_hσI b6r2az_00ba_heI
      6 48 1
      8999 1024 (b6r2az_00ba_ev6_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_179 <|
  hr
private theorem b6r2az_00ba_ev6_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2az_00ba_m11 b6r2az_00ba_m12 b6r2az_00ba_m22
      b6r2az_00ba_m11Col b6r2az_00ba_m12Col b6r2az_00ba_m22Col
      b6r2az_00ba_hsI b6r2az_00ba_hσI b6r2az_00ba_heI
      6 48 1
      11591 1024 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2az_00ba_m11 b6r2az_00ba_m12 b6r2az_00ba_m22
      b6r2az_00ba_m11Col b6r2az_00ba_m12Col b6r2az_00ba_m22Col
      b6r2az_00ba_hsI b6r2az_00ba_hσI b6r2az_00ba_heI
      6 48 1
      10383 1024 (b6r2az_00ba_ev6_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_239 <|
  hr
private theorem b6r2az_00ba_ev6_ok_s4 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2az_00ba_m11 b6r2az_00ba_m12 b6r2az_00ba_m22
      b6r2az_00ba_m11Col b6r2az_00ba_m12Col b6r2az_00ba_m22Col
      b6r2az_00ba_hsI b6r2az_00ba_hσI b6r2az_00ba_heI
      6 48 1
      18311 1024 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2az_00ba_m11 b6r2az_00ba_m12 b6r2az_00ba_m22
      b6r2az_00ba_m11Col b6r2az_00ba_m12Col b6r2az_00ba_m22Col
      b6r2az_00ba_hsI b6r2az_00ba_hσI b6r2az_00ba_heI
      6 48 1
      11591 1024 (b6r2az_00ba_ev6_boxes_c4 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_284 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_285 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_286 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_287 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_288 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_289 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_290 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_291 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_292 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_293 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_294 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_295 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_296 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_297 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_298 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_299 <|
  hr
private theorem b6r2az_00ba_ev6_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2az_00ba_m11 b6r2az_00ba_m12 b6r2az_00ba_m22
      b6r2az_00ba_m11Col b6r2az_00ba_m12Col b6r2az_00ba_m22Col
      b6r2az_00ba_hsI b6r2az_00ba_hσI b6r2az_00ba_heI
      6 48 1
      18311 1024 b6r2az_00ba_ev6_boxes_c5 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_300 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_301 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_302 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_303 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_304 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_305 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_306 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_307 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_308 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_309 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_310 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_311 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_312 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_313 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_314 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_315 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_316 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_317 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_318 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_319 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_320 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_321 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_322 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_323 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_324 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_325 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_326 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_327 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_328 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_329 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_330 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_331 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_332 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_333 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_334 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_335 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_336 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_337 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_338 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_339 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_340 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_341 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_342 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r2az_00ba_ev6_343 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem b6r2az_00ba_ev6_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2az_00ba_m11 b6r2az_00ba_m12 b6r2az_00ba_m22
      b6r2az_00ba_m11Col b6r2az_00ba_m12Col b6r2az_00ba_m22Col
      b6r2az_00ba_hsI b6r2az_00ba_hσI b6r2az_00ba_heI
      6 48 1
      7 1 b6r2az_00ba_ev6_boxes = true :=
  b6r2az_00ba_ev6_ok_s0 <|
  b6r2az_00ba_ev6_ok_s1 <|
  b6r2az_00ba_ev6_ok_s2 <|
  b6r2az_00ba_ev6_ok_s3 <|
  b6r2az_00ba_ev6_ok_s4 <|
  b6r2az_00ba_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
