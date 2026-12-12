/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6TopCor00bCore

/-!
# Mixed Odd Chunk 4 for `[0.517044,0.517088]x[1.399938,1.4]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `b6tc_00b` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6tc_00b_od4_0 :
    b6tc_00b_odBoxOk 4
      ⟨640, 641, 128, 55, 16, 1, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_1 :
    b6tc_00b_odBoxOk 4
      ⟨641, 643, 128, 55, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_2 :
    b6tc_00b_odBoxOk 4
      ⟨643, 647, 128, 55, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_3 :
    b6tc_00b_odBoxOk 4
      ⟨647, 651, 128, 55, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_4 :
    b6tc_00b_odBoxOk 4
      ⟨651, 655, 128, 55, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_5 :
    b6tc_00b_odBoxOk 4
      ⟨655, 659, 128, 55, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_6 :
    b6tc_00b_odBoxOk 4
      ⟨659, 663, 128, 55, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_7 :
    b6tc_00b_odBoxOk 4
      ⟨663, 667, 128, 55, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_8 :
    b6tc_00b_odBoxOk 4
      ⟨667, 671, 128, 55, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_9 :
    b6tc_00b_odBoxOk 4
      ⟨671, 675, 128, 55, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_10 :
    b6tc_00b_odBoxOk 4
      ⟨675, 679, 128, 55, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_11 :
    b6tc_00b_odBoxOk 4
      ⟨679, 683, 128, 55, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_12 :
    b6tc_00b_odBoxOk 4
      ⟨683, 687, 128, 55, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_13 :
    b6tc_00b_odBoxOk 4
      ⟨687, 691, 128, 55, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_14 :
    b6tc_00b_odBoxOk 4
      ⟨691, 695, 128, 55, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_15 :
    b6tc_00b_odBoxOk 4
      ⟨695, 699, 128, 55, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_16 :
    b6tc_00b_odBoxOk 4
      ⟨699, 703, 128, 55, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_17 :
    b6tc_00b_odBoxOk 4
      ⟨703, 707, 128, 55, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_18 :
    b6tc_00b_odBoxOk 4
      ⟨707, 711, 128, 55, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_19 :
    b6tc_00b_odBoxOk 4
      ⟨711, 715, 128, 55, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_20 :
    b6tc_00b_odBoxOk 4
      ⟨715, 717, 128, 55, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_21 :
    b6tc_00b_odBoxOk 4
      ⟨717, 719, 128, 55, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_22 :
    b6tc_00b_odBoxOk 4
      ⟨719, 721, 128, 55, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_23 :
    b6tc_00b_odBoxOk 4
      ⟨721, 723, 128, 55, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_24 :
    b6tc_00b_odBoxOk 4
      ⟨723, 725, 128, 55, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_25 :
    b6tc_00b_odBoxOk 4
      ⟨725, 727, 128, 55, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_26 :
    b6tc_00b_odBoxOk 4
      ⟨727, 729, 128, 55, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_27 :
    b6tc_00b_odBoxOk 4
      ⟨729, 731, 128, 55, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_28 :
    b6tc_00b_odBoxOk 4
      ⟨731, 733, 128, 55, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_29 :
    b6tc_00b_odBoxOk 4
      ⟨733, 735, 128, 55, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_30 :
    b6tc_00b_odBoxOk 4
      ⟨735, 737, 128, 55, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_31 :
    b6tc_00b_odBoxOk 4
      ⟨737, 739, 128, 55, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_32 :
    b6tc_00b_odBoxOk 4
      ⟨739, 741, 128, 55, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_33 :
    b6tc_00b_odBoxOk 4
      ⟨741, 743, 128, 55, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_34 :
    b6tc_00b_odBoxOk 4
      ⟨743, 745, 128, 55, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_35 :
    b6tc_00b_odBoxOk 4
      ⟨745, 747, 128, 55, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_36 :
    b6tc_00b_odBoxOk 4
      ⟨747, 749, 128, 55, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_37 :
    b6tc_00b_odBoxOk 4
      ⟨749, 751, 128, 55, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_38 :
    b6tc_00b_odBoxOk 4
      ⟨751, 753, 128, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_39 :
    b6tc_00b_odBoxOk 4
      ⟨753, 755, 128, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_40 :
    b6tc_00b_odBoxOk 4
      ⟨755, 757, 128, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_41 :
    b6tc_00b_odBoxOk 4
      ⟨757, 759, 128, 55, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_42 :
    b6tc_00b_odBoxOk 4
      ⟨759, 761, 128, 55, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_43 :
    b6tc_00b_odBoxOk 4
      ⟨761, 762, 128, 55, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_44 :
    b6tc_00b_odBoxOk 4
      ⟨762, 763, 128, 55, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_45 :
    b6tc_00b_odBoxOk 4
      ⟨763, 764, 128, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_46 :
    b6tc_00b_odBoxOk 4
      ⟨764, 765, 128, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_47 :
    b6tc_00b_odBoxOk 4
      ⟨765, 766, 128, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_48 :
    b6tc_00b_odBoxOk 4
      ⟨766, 767, 128, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_49 :
    b6tc_00b_odBoxOk 4
      ⟨767, 768, 128, 55, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_50 :
    b6tc_00b_odBoxOk 4
      ⟨768, 769, 128, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_51 :
    b6tc_00b_odBoxOk 4
      ⟨769, 770, 128, 54, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_52 :
    b6tc_00b_odBoxOk 4
      ⟨770, 771, 128, 54, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_53 :
    b6tc_00b_odBoxOk 4
      ⟨771, 772, 128, 54, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_54 :
    b6tc_00b_odBoxOk 4
      ⟨772, 773, 128, 54, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_55 :
    b6tc_00b_odBoxOk 4
      ⟨1546, 1547, 256, 60, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_56 :
    b6tc_00b_odBoxOk 4
      ⟨1547, 1548, 256, 60, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_57 :
    b6tc_00b_odBoxOk 4
      ⟨1548, 1549, 256, 60, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_58 :
    b6tc_00b_odBoxOk 4
      ⟨1549, 1550, 256, 60, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_59 :
    b6tc_00b_odBoxOk 4
      ⟨1550, 1551, 256, 60, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_60 :
    b6tc_00b_odBoxOk 4
      ⟨1551, 1552, 256, 60, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_61 :
    b6tc_00b_odBoxOk 4
      ⟨1552, 1553, 256, 60, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_62 :
    b6tc_00b_odBoxOk 4
      ⟨1553, 1554, 256, 60, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_63 :
    b6tc_00b_odBoxOk 4
      ⟨1554, 1555, 256, 60, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_64 :
    b6tc_00b_odBoxOk 4
      ⟨1555, 1556, 256, 60, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_65 :
    b6tc_00b_odBoxOk 4
      ⟨1556, 1557, 256, 60, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_66 :
    b6tc_00b_odBoxOk 4
      ⟨1557, 1558, 256, 60, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_67 :
    b6tc_00b_odBoxOk 4
      ⟨1558, 1559, 256, 60, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_68 :
    b6tc_00b_odBoxOk 4
      ⟨1559, 1560, 256, 60, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_69 :
    b6tc_00b_odBoxOk 4
      ⟨1560, 1561, 256, 60, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_70 :
    b6tc_00b_odBoxOk 4
      ⟨1561, 1562, 256, 60, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_71 :
    b6tc_00b_odBoxOk 4
      ⟨1562, 1563, 256, 60, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_72 :
    b6tc_00b_odBoxOk 4
      ⟨1563, 1564, 256, 60, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_73 :
    b6tc_00b_odBoxOk 4
      ⟨1564, 1565, 256, 60, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_74 :
    b6tc_00b_odBoxOk 4
      ⟨1565, 1566, 256, 60, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_75 :
    b6tc_00b_odBoxOk 4
      ⟨1566, 1567, 256, 60, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_76 :
    b6tc_00b_odBoxOk 4
      ⟨1567, 1568, 256, 60, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_77 :
    b6tc_00b_odBoxOk 4
      ⟨1568, 1569, 256, 60, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_78 :
    b6tc_00b_odBoxOk 4
      ⟨1569, 1570, 256, 60, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_79 :
    b6tc_00b_odBoxOk 4
      ⟨1570, 1571, 256, 60, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_80 :
    b6tc_00b_odBoxOk 4
      ⟨1571, 1573, 256, 54, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_81 :
    b6tc_00b_odBoxOk 4
      ⟨1573, 1575, 256, 54, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_82 :
    b6tc_00b_odBoxOk 4
      ⟨1575, 1577, 256, 54, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_83 :
    b6tc_00b_odBoxOk 4
      ⟨1577, 1579, 256, 54, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_84 :
    b6tc_00b_odBoxOk 4
      ⟨1579, 1581, 256, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_85 :
    b6tc_00b_odBoxOk 4
      ⟨1581, 1583, 256, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_86 :
    b6tc_00b_odBoxOk 4
      ⟨1583, 1585, 256, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_87 :
    b6tc_00b_odBoxOk 4
      ⟨1585, 1587, 256, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_88 :
    b6tc_00b_odBoxOk 4
      ⟨1587, 1589, 256, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_89 :
    b6tc_00b_odBoxOk 4
      ⟨1589, 1591, 256, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_90 :
    b6tc_00b_odBoxOk 4
      ⟨1591, 1593, 256, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_91 :
    b6tc_00b_odBoxOk 4
      ⟨1593, 1595, 256, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_92 :
    b6tc_00b_odBoxOk 4
      ⟨1595, 1597, 256, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_93 :
    b6tc_00b_odBoxOk 4
      ⟨1597, 1599, 256, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_94 :
    b6tc_00b_odBoxOk 4
      ⟨1599, 1603, 256, 54, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_95 :
    b6tc_00b_odBoxOk 4
      ⟨1603, 1607, 256, 54, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_96 :
    b6tc_00b_odBoxOk 4
      ⟨1607, 1611, 256, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_97 :
    b6tc_00b_odBoxOk 4
      ⟨1611, 1615, 256, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_98 :
    b6tc_00b_odBoxOk 4
      ⟨1615, 1619, 256, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_99 :
    b6tc_00b_odBoxOk 4
      ⟨1619, 1623, 256, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_100 :
    b6tc_00b_odBoxOk 4
      ⟨1623, 1627, 256, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_101 :
    b6tc_00b_odBoxOk 4
      ⟨1627, 1631, 256, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_102 :
    b6tc_00b_odBoxOk 4
      ⟨1631, 1635, 256, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_103 :
    b6tc_00b_odBoxOk 4
      ⟨1635, 1639, 256, 54, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_104 :
    b6tc_00b_odBoxOk 4
      ⟨1639, 1643, 256, 54, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_105 :
    b6tc_00b_odBoxOk 4
      ⟨1643, 1647, 256, 54, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_106 :
    b6tc_00b_odBoxOk 4
      ⟨1647, 1651, 256, 54, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_107 :
    b6tc_00b_odBoxOk 4
      ⟨1651, 1655, 256, 54, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_108 :
    b6tc_00b_odBoxOk 4
      ⟨1655, 1659, 256, 54, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_109 :
    b6tc_00b_odBoxOk 4
      ⟨1659, 1663, 256, 54, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_110 :
    b6tc_00b_odBoxOk 4
      ⟨1663, 1667, 256, 54, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_111 :
    b6tc_00b_odBoxOk 4
      ⟨1667, 1671, 256, 54, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_112 :
    b6tc_00b_odBoxOk 4
      ⟨1671, 1675, 256, 54, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_113 :
    b6tc_00b_odBoxOk 4
      ⟨1675, 1679, 256, 54, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_114 :
    b6tc_00b_odBoxOk 4
      ⟨1679, 1683, 256, 54, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_115 :
    b6tc_00b_odBoxOk 4
      ⟨1683, 1687, 256, 54, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_116 :
    b6tc_00b_odBoxOk 4
      ⟨1687, 1691, 256, 54, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_117 :
    b6tc_00b_odBoxOk 4
      ⟨1691, 1695, 256, 54, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_118 :
    b6tc_00b_odBoxOk 4
      ⟨1695, 1703, 256, 54, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_119 :
    b6tc_00b_odBoxOk 4
      ⟨1703, 1711, 256, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_120 :
    b6tc_00b_odBoxOk 4
      ⟨1711, 1719, 256, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_121 :
    b6tc_00b_odBoxOk 4
      ⟨1719, 1727, 256, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_122 :
    b6tc_00b_odBoxOk 4
      ⟨1727, 1735, 256, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_123 :
    b6tc_00b_odBoxOk 4
      ⟨1735, 1743, 256, 54, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_124 :
    b6tc_00b_odBoxOk 4
      ⟨1743, 1751, 256, 54, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_125 :
    b6tc_00b_odBoxOk 4
      ⟨1751, 1759, 256, 54, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_126 :
    b6tc_00b_odBoxOk 4
      ⟨1759, 1767, 256, 54, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_127 :
    b6tc_00b_odBoxOk 4
      ⟨1767, 1775, 256, 54, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_128 :
    b6tc_00b_odBoxOk 4
      ⟨1775, 1783, 256, 54, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_129 :
    b6tc_00b_odBoxOk 4
      ⟨1783, 1791, 256, 54, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_130 :
    b6tc_00b_odBoxOk 4
      ⟨1791, 1799, 256, 54, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_131 :
    b6tc_00b_odBoxOk 4
      ⟨1799, 1807, 256, 53, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_132 :
    b6tc_00b_odBoxOk 4
      ⟨1807, 1815, 256, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_133 :
    b6tc_00b_odBoxOk 4
      ⟨1815, 1823, 256, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_134 :
    b6tc_00b_odBoxOk 4
      ⟨1823, 1831, 256, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_135 :
    b6tc_00b_odBoxOk 4
      ⟨1831, 1839, 256, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_136 :
    b6tc_00b_odBoxOk 4
      ⟨1839, 1847, 256, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_137 :
    b6tc_00b_odBoxOk 4
      ⟨1847, 1855, 256, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_138 :
    b6tc_00b_odBoxOk 4
      ⟨1855, 1863, 256, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_139 :
    b6tc_00b_odBoxOk 4
      ⟨1863, 1871, 256, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_140 :
    b6tc_00b_odBoxOk 4
      ⟨1871, 1879, 256, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_141 :
    b6tc_00b_odBoxOk 4
      ⟨1879, 1887, 256, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_142 :
    b6tc_00b_odBoxOk 4
      ⟨1887, 1895, 256, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_143 :
    b6tc_00b_odBoxOk 4
      ⟨1895, 1903, 256, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_144 :
    b6tc_00b_odBoxOk 4
      ⟨1903, 1911, 256, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_145 :
    b6tc_00b_odBoxOk 4
      ⟨1911, 1919, 256, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_146 :
    b6tc_00b_odBoxOk 4
      ⟨1919, 1927, 256, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_147 :
    b6tc_00b_odBoxOk 4
      ⟨1927, 1935, 256, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_148 :
    b6tc_00b_odBoxOk 4
      ⟨1935, 1943, 256, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_149 :
    b6tc_00b_odBoxOk 4
      ⟨1943, 1951, 256, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_150 :
    b6tc_00b_odBoxOk 4
      ⟨1951, 1959, 256, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_151 :
    b6tc_00b_odBoxOk 4
      ⟨1959, 1967, 256, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_152 :
    b6tc_00b_odBoxOk 4
      ⟨1967, 1975, 256, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_153 :
    b6tc_00b_odBoxOk 4
      ⟨1975, 1983, 256, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_154 :
    b6tc_00b_odBoxOk 4
      ⟨1983, 1991, 256, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_155 :
    b6tc_00b_odBoxOk 4
      ⟨1991, 1999, 256, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_156 :
    b6tc_00b_odBoxOk 4
      ⟨1999, 2007, 256, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_157 :
    b6tc_00b_odBoxOk 4
      ⟨2007, 2015, 256, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_158 :
    b6tc_00b_odBoxOk 4
      ⟨2015, 2023, 256, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_159 :
    b6tc_00b_odBoxOk 4
      ⟨2023, 2031, 256, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_160 :
    b6tc_00b_odBoxOk 4
      ⟨2031, 2039, 256, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_161 :
    b6tc_00b_odBoxOk 4
      ⟨2039, 2047, 256, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_162 :
    b6tc_00b_odBoxOk 4
      ⟨2047, 2055, 256, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_163 :
    b6tc_00b_odBoxOk 4
      ⟨2055, 2063, 256, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_164 :
    b6tc_00b_odBoxOk 4
      ⟨2063, 2071, 256, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_165 :
    b6tc_00b_odBoxOk 4
      ⟨2071, 2079, 256, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_166 :
    b6tc_00b_odBoxOk 4
      ⟨2079, 2087, 256, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_167 :
    b6tc_00b_odBoxOk 4
      ⟨2087, 2095, 256, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_168 :
    b6tc_00b_odBoxOk 4
      ⟨2095, 2103, 256, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_169 :
    b6tc_00b_odBoxOk 4
      ⟨2103, 2111, 256, 52, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_170 :
    b6tc_00b_odBoxOk 4
      ⟨2111, 2119, 256, 52, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_171 :
    b6tc_00b_odBoxOk 4
      ⟨2119, 2127, 256, 52, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_172 :
    b6tc_00b_odBoxOk 4
      ⟨2127, 2135, 256, 52, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_173 :
    b6tc_00b_odBoxOk 4
      ⟨2135, 2143, 256, 52, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_174 :
    b6tc_00b_odBoxOk 4
      ⟨2143, 2151, 256, 52, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_175 :
    b6tc_00b_odBoxOk 4
      ⟨2151, 2159, 256, 52, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_176 :
    b6tc_00b_odBoxOk 4
      ⟨2159, 2167, 256, 52, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_177 :
    b6tc_00b_odBoxOk 4
      ⟨2167, 2175, 256, 52, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_178 :
    b6tc_00b_odBoxOk 4
      ⟨2175, 2179, 256, 52, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_179 :
    b6tc_00b_odBoxOk 4
      ⟨2179, 2183, 256, 52, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_180 :
    b6tc_00b_odBoxOk 4
      ⟨2183, 2187, 256, 52, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_181 :
    b6tc_00b_odBoxOk 4
      ⟨2187, 2191, 256, 52, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_182 :
    b6tc_00b_odBoxOk 4
      ⟨2191, 2195, 256, 52, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_183 :
    b6tc_00b_odBoxOk 4
      ⟨2195, 2199, 256, 52, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_184 :
    b6tc_00b_odBoxOk 4
      ⟨2199, 2203, 256, 52, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_185 :
    b6tc_00b_odBoxOk 4
      ⟨2203, 2207, 256, 52, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_186 :
    b6tc_00b_odBoxOk 4
      ⟨2207, 2211, 256, 52, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_187 :
    b6tc_00b_odBoxOk 4
      ⟨2211, 2215, 256, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_188 :
    b6tc_00b_odBoxOk 4
      ⟨2215, 2219, 256, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_189 :
    b6tc_00b_odBoxOk 4
      ⟨2219, 2223, 256, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_190 :
    b6tc_00b_odBoxOk 4
      ⟨2223, 2227, 256, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_191 :
    b6tc_00b_odBoxOk 4
      ⟨2227, 2231, 256, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_192 :
    b6tc_00b_odBoxOk 4
      ⟨2231, 2235, 256, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_193 :
    b6tc_00b_odBoxOk 4
      ⟨2235, 2239, 256, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_194 :
    b6tc_00b_odBoxOk 4
      ⟨2239, 2243, 256, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_195 :
    b6tc_00b_odBoxOk 4
      ⟨2243, 2247, 256, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_196 :
    b6tc_00b_odBoxOk 4
      ⟨2247, 2251, 256, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_197 :
    b6tc_00b_odBoxOk 4
      ⟨2251, 2255, 256, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_198 :
    b6tc_00b_odBoxOk 4
      ⟨2255, 2259, 256, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_199 :
    b6tc_00b_odBoxOk 4
      ⟨2259, 2263, 256, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_200 :
    b6tc_00b_odBoxOk 4
      ⟨2263, 2267, 256, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_201 :
    b6tc_00b_odBoxOk 4
      ⟨2267, 2271, 256, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_202 :
    b6tc_00b_odBoxOk 4
      ⟨2271, 2275, 256, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_203 :
    b6tc_00b_odBoxOk 4
      ⟨2275, 2279, 256, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_204 :
    b6tc_00b_odBoxOk 4
      ⟨2279, 2283, 256, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_205 :
    b6tc_00b_odBoxOk 4
      ⟨2283, 2287, 256, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_206 :
    b6tc_00b_odBoxOk 4
      ⟨2287, 2291, 256, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_207 :
    b6tc_00b_odBoxOk 4
      ⟨2291, 2295, 256, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_208 :
    b6tc_00b_odBoxOk 4
      ⟨2295, 2299, 256, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_209 :
    b6tc_00b_odBoxOk 4
      ⟨2299, 2303, 256, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_210 :
    b6tc_00b_odBoxOk 4
      ⟨2303, 2307, 256, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_211 :
    b6tc_00b_odBoxOk 4
      ⟨2307, 2311, 256, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_212 :
    b6tc_00b_odBoxOk 4
      ⟨2311, 2315, 256, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_213 :
    b6tc_00b_odBoxOk 4
      ⟨2315, 2319, 256, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_214 :
    b6tc_00b_odBoxOk 4
      ⟨2319, 2323, 256, 51, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_215 :
    b6tc_00b_odBoxOk 4
      ⟨2323, 2327, 256, 51, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_216 :
    b6tc_00b_odBoxOk 4
      ⟨2327, 2331, 256, 51, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_217 :
    b6tc_00b_odBoxOk 4
      ⟨2331, 2335, 256, 51, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_218 :
    b6tc_00b_odBoxOk 4
      ⟨2335, 2339, 256, 51, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_219 :
    b6tc_00b_odBoxOk 4
      ⟨2339, 2343, 256, 51, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_220 :
    b6tc_00b_odBoxOk 4
      ⟨2343, 2347, 256, 51, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_221 :
    b6tc_00b_odBoxOk 4
      ⟨2347, 2351, 256, 51, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_222 :
    b6tc_00b_odBoxOk 4
      ⟨2351, 2355, 256, 51, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_223 :
    b6tc_00b_odBoxOk 4
      ⟨2355, 2359, 256, 51, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_224 :
    b6tc_00b_odBoxOk 4
      ⟨2359, 2363, 256, 51, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_225 :
    b6tc_00b_odBoxOk 4
      ⟨2363, 2367, 256, 51, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_226 :
    b6tc_00b_odBoxOk 4
      ⟨2367, 2369, 256, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_227 :
    b6tc_00b_odBoxOk 4
      ⟨2369, 2371, 256, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_228 :
    b6tc_00b_odBoxOk 4
      ⟨2371, 2373, 256, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_229 :
    b6tc_00b_odBoxOk 4
      ⟨2373, 2375, 256, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_230 :
    b6tc_00b_odBoxOk 4
      ⟨2375, 2377, 256, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_231 :
    b6tc_00b_odBoxOk 4
      ⟨2377, 2379, 256, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_232 :
    b6tc_00b_odBoxOk 4
      ⟨2379, 2381, 256, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_233 :
    b6tc_00b_odBoxOk 4
      ⟨2381, 2383, 256, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_234 :
    b6tc_00b_odBoxOk 4
      ⟨2383, 2385, 256, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_235 :
    b6tc_00b_odBoxOk 4
      ⟨2385, 2387, 256, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_236 :
    b6tc_00b_odBoxOk 4
      ⟨2387, 2389, 256, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_237 :
    b6tc_00b_odBoxOk 4
      ⟨2389, 2391, 256, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_238 :
    b6tc_00b_odBoxOk 4
      ⟨2391, 2393, 256, 51, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_239 :
    b6tc_00b_odBoxOk 4
      ⟨2393, 2395, 256, 51, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_240 :
    b6tc_00b_odBoxOk 4
      ⟨2395, 2397, 256, 51, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_241 :
    b6tc_00b_odBoxOk 4
      ⟨2397, 2399, 256, 51, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_242 :
    b6tc_00b_odBoxOk 4
      ⟨2399, 2401, 256, 51, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_243 :
    b6tc_00b_odBoxOk 4
      ⟨2401, 2403, 256, 51, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_244 :
    b6tc_00b_odBoxOk 4
      ⟨2403, 2405, 256, 51, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_245 :
    b6tc_00b_odBoxOk 4
      ⟨2405, 2407, 256, 51, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_246 :
    b6tc_00b_odBoxOk 4
      ⟨2407, 2409, 256, 51, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_247 :
    b6tc_00b_odBoxOk 4
      ⟨2409, 2411, 256, 51, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_248 :
    b6tc_00b_odBoxOk 4
      ⟨2411, 2413, 256, 51, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_249 :
    b6tc_00b_odBoxOk 4
      ⟨2413, 2415, 256, 51, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_250 :
    b6tc_00b_odBoxOk 4
      ⟨2415, 2417, 256, 51, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_251 :
    b6tc_00b_odBoxOk 4
      ⟨2417, 2419, 256, 51, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_252 :
    b6tc_00b_odBoxOk 4
      ⟨2419, 2421, 256, 51, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_253 :
    b6tc_00b_odBoxOk 4
      ⟨2421, 2423, 256, 51, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_254 :
    b6tc_00b_odBoxOk 4
      ⟨2423, 2425, 256, 51, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_255 :
    b6tc_00b_odBoxOk 4
      ⟨2425, 2427, 256, 51, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_256 :
    b6tc_00b_odBoxOk 4
      ⟨2427, 2429, 256, 51, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_257 :
    b6tc_00b_odBoxOk 4
      ⟨2429, 2431, 256, 51, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_258 :
    b6tc_00b_odBoxOk 4
      ⟨2431, 2433, 256, 51, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_259 :
    b6tc_00b_odBoxOk 4
      ⟨2433, 2435, 256, 51, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_260 :
    b6tc_00b_odBoxOk 4
      ⟨2435, 2437, 256, 51, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_261 :
    b6tc_00b_odBoxOk 4
      ⟨2437, 2439, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_262 :
    b6tc_00b_odBoxOk 4
      ⟨2439, 2440, 256, 57, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_263 :
    b6tc_00b_odBoxOk 4
      ⟨2440, 2441, 256, 57, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_264 :
    b6tc_00b_odBoxOk 4
      ⟨2441, 2442, 256, 57, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_265 :
    b6tc_00b_odBoxOk 4
      ⟨2442, 2443, 256, 57, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_266 :
    b6tc_00b_odBoxOk 4
      ⟨2443, 2444, 256, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_267 :
    b6tc_00b_odBoxOk 4
      ⟨2444, 2445, 256, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_268 :
    b6tc_00b_odBoxOk 4
      ⟨2445, 2446, 256, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_269 :
    b6tc_00b_odBoxOk 4
      ⟨2446, 2447, 256, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_270 :
    b6tc_00b_odBoxOk 4
      ⟨2447, 2448, 256, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_271 :
    b6tc_00b_odBoxOk 4
      ⟨2448, 2449, 256, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_272 :
    b6tc_00b_odBoxOk 4
      ⟨2449, 2450, 256, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_273 :
    b6tc_00b_odBoxOk 4
      ⟨2450, 2451, 256, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_274 :
    b6tc_00b_odBoxOk 4
      ⟨2451, 2452, 256, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_275 :
    b6tc_00b_odBoxOk 4
      ⟨2452, 2453, 256, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_276 :
    b6tc_00b_odBoxOk 4
      ⟨2453, 2454, 256, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_277 :
    b6tc_00b_odBoxOk 4
      ⟨2454, 2455, 256, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_278 :
    b6tc_00b_odBoxOk 4
      ⟨2455, 2456, 256, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_279 :
    b6tc_00b_odBoxOk 4
      ⟨2456, 2457, 256, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_280 :
    b6tc_00b_odBoxOk 4
      ⟨2457, 2458, 256, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_281 :
    b6tc_00b_odBoxOk 4
      ⟨2458, 2459, 256, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_282 :
    b6tc_00b_odBoxOk 4
      ⟨2459, 2460, 256, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_283 :
    b6tc_00b_odBoxOk 4
      ⟨2460, 2461, 256, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_284 :
    b6tc_00b_odBoxOk 4
      ⟨2461, 2462, 256, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_285 :
    b6tc_00b_odBoxOk 4
      ⟨2462, 2463, 256, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_286 :
    b6tc_00b_odBoxOk 4
      ⟨2463, 2464, 256, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_287 :
    b6tc_00b_odBoxOk 4
      ⟨2464, 2465, 256, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_288 :
    b6tc_00b_odBoxOk 4
      ⟨2465, 2466, 256, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_289 :
    b6tc_00b_odBoxOk 4
      ⟨2466, 2467, 256, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_290 :
    b6tc_00b_odBoxOk 4
      ⟨2467, 2468, 256, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_291 :
    b6tc_00b_odBoxOk 4
      ⟨2468, 2469, 256, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_292 :
    b6tc_00b_odBoxOk 4
      ⟨2469, 2470, 256, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_293 :
    b6tc_00b_odBoxOk 4
      ⟨2470, 2471, 256, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_294 :
    b6tc_00b_odBoxOk 4
      ⟨2471, 2472, 256, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_295 :
    b6tc_00b_odBoxOk 4
      ⟨2472, 2473, 256, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_296 :
    b6tc_00b_odBoxOk 4
      ⟨2473, 2474, 256, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_297 :
    b6tc_00b_odBoxOk 4
      ⟨2474, 2475, 256, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_298 :
    b6tc_00b_odBoxOk 4
      ⟨2475, 2476, 256, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_299 :
    b6tc_00b_odBoxOk 4
      ⟨2476, 2477, 256, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_300 :
    b6tc_00b_odBoxOk 4
      ⟨2477, 2478, 256, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_301 :
    b6tc_00b_odBoxOk 4
      ⟨2478, 2479, 256, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_302 :
    b6tc_00b_odBoxOk 4
      ⟨2479, 2480, 256, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_303 :
    b6tc_00b_odBoxOk 4
      ⟨2480, 2481, 256, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_304 :
    b6tc_00b_odBoxOk 4
      ⟨2481, 2482, 256, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_305 :
    b6tc_00b_odBoxOk 4
      ⟨2482, 2483, 256, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_306 :
    b6tc_00b_odBoxOk 4
      ⟨2483, 2484, 256, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_307 :
    b6tc_00b_odBoxOk 4
      ⟨2484, 2485, 256, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_308 :
    b6tc_00b_odBoxOk 4
      ⟨2485, 2486, 256, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_309 :
    b6tc_00b_odBoxOk 4
      ⟨2486, 2487, 256, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_310 :
    b6tc_00b_odBoxOk 4
      ⟨2487, 2488, 256, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_311 :
    b6tc_00b_odBoxOk 4
      ⟨2488, 2489, 256, 57, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_312 :
    b6tc_00b_odBoxOk 4
      ⟨2489, 2490, 256, 57, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_313 :
    b6tc_00b_odBoxOk 4
      ⟨2490, 2491, 256, 57, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_314 :
    b6tc_00b_odBoxOk 4
      ⟨2491, 2492, 256, 57, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_315 :
    b6tc_00b_odBoxOk 4
      ⟨2492, 2493, 256, 57, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_316 :
    b6tc_00b_odBoxOk 4
      ⟨2493, 2494, 256, 57, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_317 :
    b6tc_00b_odBoxOk 4
      ⟨1247, 1248, 128, 51, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_318 :
    b6tc_00b_odBoxOk 4
      ⟨1248, 1249, 128, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_319 :
    b6tc_00b_odBoxOk 4
      ⟨1249, 1250, 128, 51, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_320 :
    b6tc_00b_odBoxOk 4
      ⟨1250, 1251, 128, 51, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_321 :
    b6tc_00b_odBoxOk 4
      ⟨1251, 1252, 128, 51, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_322 :
    b6tc_00b_odBoxOk 4
      ⟨1252, 1253, 128, 51, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_323 :
    b6tc_00b_odBoxOk 4
      ⟨1253, 1254, 128, 51, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_324 :
    b6tc_00b_odBoxOk 4
      ⟨1254, 1255, 128, 51, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_325 :
    b6tc_00b_odBoxOk 4
      ⟨1255, 1256, 128, 51, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_326 :
    b6tc_00b_odBoxOk 4
      ⟨1256, 1257, 128, 51, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_327 :
    b6tc_00b_odBoxOk 4
      ⟨1257, 1258, 128, 51, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_328 :
    b6tc_00b_odBoxOk 4
      ⟨1258, 1259, 128, 51, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_329 :
    b6tc_00b_odBoxOk 4
      ⟨1259, 1260, 128, 51, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_330 :
    b6tc_00b_odBoxOk 4
      ⟨1260, 1261, 128, 51, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_331 :
    b6tc_00b_odBoxOk 4
      ⟨1261, 1262, 128, 51, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_332 :
    b6tc_00b_odBoxOk 4
      ⟨1262, 1263, 128, 51, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_333 :
    b6tc_00b_odBoxOk 4
      ⟨1263, 1264, 128, 51, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_334 :
    b6tc_00b_odBoxOk 4
      ⟨1264, 1265, 128, 51, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_335 :
    b6tc_00b_odBoxOk 4
      ⟨1265, 1266, 128, 51, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_336 :
    b6tc_00b_odBoxOk 4
      ⟨1266, 1267, 128, 51, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_337 :
    b6tc_00b_odBoxOk 4
      ⟨1267, 1268, 128, 51, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_338 :
    b6tc_00b_odBoxOk 4
      ⟨1268, 1269, 128, 51, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_339 :
    b6tc_00b_odBoxOk 4
      ⟨1269, 1270, 128, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_340 :
    b6tc_00b_odBoxOk 4
      ⟨1270, 1271, 128, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_341 :
    b6tc_00b_odBoxOk 4
      ⟨1271, 1272, 128, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_342 :
    b6tc_00b_odBoxOk 4
      ⟨1272, 1273, 128, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_343 :
    b6tc_00b_odBoxOk 4
      ⟨1273, 1274, 128, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_344 :
    b6tc_00b_odBoxOk 4
      ⟨1274, 1275, 128, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_345 :
    b6tc_00b_odBoxOk 4
      ⟨1275, 1276, 128, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_346 :
    b6tc_00b_odBoxOk 4
      ⟨1276, 1277, 128, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_347 :
    b6tc_00b_odBoxOk 4
      ⟨1277, 1278, 128, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_348 :
    b6tc_00b_odBoxOk 4
      ⟨1278, 1279, 128, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_349 :
    b6tc_00b_odBoxOk 4
      ⟨1279, 1280, 128, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_350 :
    b6tc_00b_odBoxOk 4
      ⟨1280, 1281, 128, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_351 :
    b6tc_00b_odBoxOk 4
      ⟨1281, 1282, 128, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_352 :
    b6tc_00b_odBoxOk 4
      ⟨1282, 1283, 128, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_353 :
    b6tc_00b_odBoxOk 4
      ⟨1283, 1284, 128, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_354 :
    b6tc_00b_odBoxOk 4
      ⟨1284, 1285, 128, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_355 :
    b6tc_00b_odBoxOk 4
      ⟨1285, 1286, 128, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_356 :
    b6tc_00b_odBoxOk 4
      ⟨643, 644, 64, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_357 :
    b6tc_00b_odBoxOk 4
      ⟨644, 645, 64, 50, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_358 :
    b6tc_00b_odBoxOk 4
      ⟨645, 646, 64, 50, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_359 :
    b6tc_00b_odBoxOk 4
      ⟨646, 647, 64, 50, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_360 :
    b6tc_00b_odBoxOk 4
      ⟨647, 648, 64, 50, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_361 :
    b6tc_00b_odBoxOk 4
      ⟨648, 649, 64, 50, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_362 :
    b6tc_00b_odBoxOk 4
      ⟨649, 650, 64, 50, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_363 :
    b6tc_00b_odBoxOk 4
      ⟨650, 651, 64, 50, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_364 :
    b6tc_00b_odBoxOk 4
      ⟨651, 652, 64, 50, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_365 :
    b6tc_00b_odBoxOk 4
      ⟨652, 653, 64, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_366 :
    b6tc_00b_odBoxOk 4
      ⟨653, 654, 64, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_367 :
    b6tc_00b_odBoxOk 4
      ⟨654, 655, 64, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_368 :
    b6tc_00b_odBoxOk 4
      ⟨655, 656, 64, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_369 :
    b6tc_00b_odBoxOk 4
      ⟨656, 657, 64, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_370 :
    b6tc_00b_odBoxOk 4
      ⟨657, 658, 64, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_371 :
    b6tc_00b_odBoxOk 4
      ⟨658, 659, 64, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_372 :
    b6tc_00b_odBoxOk 4
      ⟨659, 660, 64, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_373 :
    b6tc_00b_odBoxOk 4
      ⟨660, 661, 64, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_374 :
    b6tc_00b_odBoxOk 4
      ⟨661, 662, 64, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_375 :
    b6tc_00b_odBoxOk 4
      ⟨662, 663, 64, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_376 :
    b6tc_00b_odBoxOk 4
      ⟨663, 664, 64, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_377 :
    b6tc_00b_odBoxOk 4
      ⟨664, 665, 64, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_378 :
    b6tc_00b_odBoxOk 4
      ⟨665, 666, 64, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_379 :
    b6tc_00b_odBoxOk 4
      ⟨666, 667, 64, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_380 :
    b6tc_00b_odBoxOk 4
      ⟨667, 668, 64, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_381 :
    b6tc_00b_odBoxOk 4
      ⟨668, 669, 64, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_382 :
    b6tc_00b_odBoxOk 4
      ⟨669, 670, 64, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_383 :
    b6tc_00b_odBoxOk 4
      ⟨670, 671, 64, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_384 :
    b6tc_00b_odBoxOk 4
      ⟨671, 672, 64, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_385 :
    b6tc_00b_odBoxOk 4
      ⟨672, 673, 64, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_386 :
    b6tc_00b_odBoxOk 4
      ⟨673, 674, 64, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_387 :
    b6tc_00b_odBoxOk 4
      ⟨674, 675, 64, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_388 :
    b6tc_00b_odBoxOk 4
      ⟨675, 676, 64, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_389 :
    b6tc_00b_odBoxOk 4
      ⟨676, 677, 64, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_390 :
    b6tc_00b_odBoxOk 4
      ⟨677, 678, 64, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_391 :
    b6tc_00b_odBoxOk 4
      ⟨678, 679, 64, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_392 :
    b6tc_00b_odBoxOk 4
      ⟨679, 680, 64, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_393 :
    b6tc_00b_odBoxOk 4
      ⟨680, 681, 64, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_394 :
    b6tc_00b_odBoxOk 4
      ⟨681, 682, 64, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_395 :
    b6tc_00b_odBoxOk 4
      ⟨682, 683, 64, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_396 :
    b6tc_00b_odBoxOk 4
      ⟨683, 684, 64, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_397 :
    b6tc_00b_odBoxOk 4
      ⟨684, 685, 64, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_398 :
    b6tc_00b_odBoxOk 4
      ⟨685, 686, 64, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_399 :
    b6tc_00b_odBoxOk 4
      ⟨686, 687, 64, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_400 :
    b6tc_00b_odBoxOk 4
      ⟨687, 688, 64, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_401 :
    b6tc_00b_odBoxOk 4
      ⟨688, 689, 64, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_402 :
    b6tc_00b_odBoxOk 4
      ⟨689, 690, 64, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_403 :
    b6tc_00b_odBoxOk 4
      ⟨690, 691, 64, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_404 :
    b6tc_00b_odBoxOk 4
      ⟨691, 692, 64, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_405 :
    b6tc_00b_odBoxOk 4
      ⟨692, 693, 64, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_406 :
    b6tc_00b_odBoxOk 4
      ⟨693, 694, 64, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_407 :
    b6tc_00b_odBoxOk 4
      ⟨694, 695, 64, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_408 :
    b6tc_00b_odBoxOk 4
      ⟨695, 696, 64, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_409 :
    b6tc_00b_odBoxOk 4
      ⟨696, 697, 64, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_410 :
    b6tc_00b_odBoxOk 4
      ⟨697, 698, 64, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_411 :
    b6tc_00b_odBoxOk 4
      ⟨698, 699, 64, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_412 :
    b6tc_00b_odBoxOk 4
      ⟨699, 700, 64, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_413 :
    b6tc_00b_odBoxOk 4
      ⟨700, 701, 64, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_414 :
    b6tc_00b_odBoxOk 4
      ⟨701, 702, 64, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_415 :
    b6tc_00b_odBoxOk 4
      ⟨702, 703, 64, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_416 :
    b6tc_00b_odBoxOk 4
      ⟨703, 705, 64, 50, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_417 :
    b6tc_00b_odBoxOk 4
      ⟨705, 707, 64, 49, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_418 :
    b6tc_00b_odBoxOk 4
      ⟨707, 709, 64, 49, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_419 :
    b6tc_00b_odBoxOk 4
      ⟨709, 711, 64, 49, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_420 :
    b6tc_00b_odBoxOk 4
      ⟨711, 713, 64, 49, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_421 :
    b6tc_00b_odBoxOk 4
      ⟨713, 715, 64, 49, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_422 :
    b6tc_00b_odBoxOk 4
      ⟨715, 717, 64, 49, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_423 :
    b6tc_00b_odBoxOk 4
      ⟨717, 719, 64, 49, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_424 :
    b6tc_00b_odBoxOk 4
      ⟨719, 721, 64, 49, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_425 :
    b6tc_00b_odBoxOk 4
      ⟨721, 723, 64, 49, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_426 :
    b6tc_00b_odBoxOk 4
      ⟨723, 725, 64, 49, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_427 :
    b6tc_00b_odBoxOk 4
      ⟨725, 727, 64, 49, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_428 :
    b6tc_00b_odBoxOk 4
      ⟨727, 729, 64, 49, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_429 :
    b6tc_00b_odBoxOk 4
      ⟨729, 731, 64, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_430 :
    b6tc_00b_odBoxOk 4
      ⟨731, 733, 64, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_431 :
    b6tc_00b_odBoxOk 4
      ⟨733, 735, 64, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_432 :
    b6tc_00b_odBoxOk 4
      ⟨735, 737, 64, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_433 :
    b6tc_00b_odBoxOk 4
      ⟨737, 739, 64, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_434 :
    b6tc_00b_odBoxOk 4
      ⟨739, 741, 64, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_435 :
    b6tc_00b_odBoxOk 4
      ⟨741, 743, 64, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_436 :
    b6tc_00b_odBoxOk 4
      ⟨743, 745, 64, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_437 :
    b6tc_00b_odBoxOk 4
      ⟨745, 747, 64, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_438 :
    b6tc_00b_odBoxOk 4
      ⟨747, 749, 64, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_439 :
    b6tc_00b_odBoxOk 4
      ⟨749, 751, 64, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_440 :
    b6tc_00b_odBoxOk 4
      ⟨751, 753, 64, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_441 :
    b6tc_00b_odBoxOk 4
      ⟨753, 755, 64, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_442 :
    b6tc_00b_odBoxOk 4
      ⟨755, 757, 64, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_443 :
    b6tc_00b_odBoxOk 4
      ⟨757, 759, 64, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_444 :
    b6tc_00b_odBoxOk 4
      ⟨759, 761, 64, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_445 :
    b6tc_00b_odBoxOk 4
      ⟨761, 763, 64, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_446 :
    b6tc_00b_odBoxOk 4
      ⟨763, 765, 64, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_447 :
    b6tc_00b_odBoxOk 4
      ⟨765, 767, 64, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_448 :
    b6tc_00b_odBoxOk 4
      ⟨767, 769, 64, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_449 :
    b6tc_00b_odBoxOk 4
      ⟨769, 771, 64, 48, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_450 :
    b6tc_00b_odBoxOk 4
      ⟨771, 773, 64, 48, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_451 :
    b6tc_00b_odBoxOk 4
      ⟨773, 775, 64, 48, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_452 :
    b6tc_00b_odBoxOk 4
      ⟨775, 777, 64, 48, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_453 :
    b6tc_00b_odBoxOk 4
      ⟨777, 779, 64, 48, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_454 :
    b6tc_00b_odBoxOk 4
      ⟨779, 781, 64, 48, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_455 :
    b6tc_00b_odBoxOk 4
      ⟨781, 783, 64, 48, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_456 :
    b6tc_00b_odBoxOk 4
      ⟨783, 785, 64, 48, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_457 :
    b6tc_00b_odBoxOk 4
      ⟨785, 787, 64, 48, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_458 :
    b6tc_00b_odBoxOk 4
      ⟨787, 789, 64, 48, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_459 :
    b6tc_00b_odBoxOk 4
      ⟨789, 791, 64, 48, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_460 :
    b6tc_00b_odBoxOk 4
      ⟨791, 793, 64, 48, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_461 :
    b6tc_00b_odBoxOk 4
      ⟨793, 795, 64, 48, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_462 :
    b6tc_00b_odBoxOk 4
      ⟨795, 797, 64, 48, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_463 :
    b6tc_00b_odBoxOk 4
      ⟨797, 799, 64, 48, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_464 :
    b6tc_00b_odBoxOk 4
      ⟨799, 801, 64, 48, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_465 :
    b6tc_00b_odBoxOk 4
      ⟨801, 803, 64, 48, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_466 :
    b6tc_00b_odBoxOk 4
      ⟨803, 805, 64, 48, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_467 :
    b6tc_00b_odBoxOk 4
      ⟨805, 807, 64, 48, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_468 :
    b6tc_00b_odBoxOk 4
      ⟨807, 809, 64, 48, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_469 :
    b6tc_00b_odBoxOk 4
      ⟨809, 811, 64, 48, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_470 :
    b6tc_00b_odBoxOk 4
      ⟨811, 813, 64, 48, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_471 :
    b6tc_00b_odBoxOk 4
      ⟨813, 815, 64, 48, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_472 :
    b6tc_00b_odBoxOk 4
      ⟨815, 817, 64, 48, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_473 :
    b6tc_00b_odBoxOk 4
      ⟨817, 819, 64, 48, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_474 :
    b6tc_00b_odBoxOk 4
      ⟨819, 821, 64, 48, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_475 :
    b6tc_00b_odBoxOk 4
      ⟨821, 823, 64, 48, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_476 :
    b6tc_00b_odBoxOk 4
      ⟨823, 825, 64, 48, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_477 :
    b6tc_00b_odBoxOk 4
      ⟨825, 827, 64, 48, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_478 :
    b6tc_00b_odBoxOk 4
      ⟨827, 829, 64, 48, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_479 :
    b6tc_00b_odBoxOk 4
      ⟨829, 831, 64, 48, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_480 :
    b6tc_00b_odBoxOk 4
      ⟨831, 833, 64, 48, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_481 :
    b6tc_00b_odBoxOk 4
      ⟨833, 835, 64, 47, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_482 :
    b6tc_00b_odBoxOk 4
      ⟨835, 837, 64, 47, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_483 :
    b6tc_00b_odBoxOk 4
      ⟨837, 839, 64, 47, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_484 :
    b6tc_00b_odBoxOk 4
      ⟨839, 841, 64, 47, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_485 :
    b6tc_00b_odBoxOk 4
      ⟨841, 843, 64, 47, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_486 :
    b6tc_00b_odBoxOk 4
      ⟨843, 845, 64, 47, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_487 :
    b6tc_00b_odBoxOk 4
      ⟨845, 847, 64, 47, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_488 :
    b6tc_00b_odBoxOk 4
      ⟨847, 849, 64, 47, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_489 :
    b6tc_00b_odBoxOk 4
      ⟨849, 851, 64, 47, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_490 :
    b6tc_00b_odBoxOk 4
      ⟨851, 853, 64, 47, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_491 :
    b6tc_00b_odBoxOk 4
      ⟨853, 855, 64, 47, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_492 :
    b6tc_00b_odBoxOk 4
      ⟨855, 857, 64, 47, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_493 :
    b6tc_00b_odBoxOk 4
      ⟨857, 859, 64, 47, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_494 :
    b6tc_00b_odBoxOk 4
      ⟨859, 861, 64, 47, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_495 :
    b6tc_00b_odBoxOk 4
      ⟨861, 863, 64, 47, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_496 :
    b6tc_00b_odBoxOk 4
      ⟨863, 865, 64, 47, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_497 :
    b6tc_00b_odBoxOk 4
      ⟨865, 867, 64, 47, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_498 :
    b6tc_00b_odBoxOk 4
      ⟨867, 869, 64, 47, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_499 :
    b6tc_00b_odBoxOk 4
      ⟨869, 871, 64, 47, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_500 :
    b6tc_00b_odBoxOk 4
      ⟨871, 873, 64, 47, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_501 :
    b6tc_00b_odBoxOk 4
      ⟨873, 875, 64, 47, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_502 :
    b6tc_00b_odBoxOk 4
      ⟨875, 877, 64, 47, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_503 :
    b6tc_00b_odBoxOk 4
      ⟨877, 879, 64, 47, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_504 :
    b6tc_00b_odBoxOk 4
      ⟨879, 881, 64, 47, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_505 :
    b6tc_00b_odBoxOk 4
      ⟨881, 883, 64, 47, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_506 :
    b6tc_00b_odBoxOk 4
      ⟨883, 885, 64, 47, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_507 :
    b6tc_00b_odBoxOk 4
      ⟨885, 887, 64, 47, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_508 :
    b6tc_00b_odBoxOk 4
      ⟨887, 889, 64, 47, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_509 :
    b6tc_00b_odBoxOk 4
      ⟨889, 891, 64, 47, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_510 :
    b6tc_00b_odBoxOk 4
      ⟨891, 893, 64, 47, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_511 :
    b6tc_00b_odBoxOk 4
      ⟨893, 895, 64, 47, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_512 :
    b6tc_00b_odBoxOk 4
      ⟨895, 897, 64, 47, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_513 :
    b6tc_00b_odBoxOk 4
      ⟨897, 899, 64, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_514 :
    b6tc_00b_odBoxOk 4
      ⟨899, 901, 64, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_515 :
    b6tc_00b_odBoxOk 4
      ⟨901, 903, 64, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_516 :
    b6tc_00b_odBoxOk 4
      ⟨903, 905, 64, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_517 :
    b6tc_00b_odBoxOk 4
      ⟨905, 907, 64, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_518 :
    b6tc_00b_odBoxOk 4
      ⟨907, 909, 64, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_519 :
    b6tc_00b_odBoxOk 4
      ⟨909, 911, 64, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_520 :
    b6tc_00b_odBoxOk 4
      ⟨911, 913, 64, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_521 :
    b6tc_00b_odBoxOk 4
      ⟨913, 915, 64, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_522 :
    b6tc_00b_odBoxOk 4
      ⟨915, 917, 64, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_523 :
    b6tc_00b_odBoxOk 4
      ⟨917, 919, 64, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_524 :
    b6tc_00b_odBoxOk 4
      ⟨919, 921, 64, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_525 :
    b6tc_00b_odBoxOk 4
      ⟨921, 923, 64, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_526 :
    b6tc_00b_odBoxOk 4
      ⟨923, 925, 64, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_527 :
    b6tc_00b_odBoxOk 4
      ⟨925, 927, 64, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_528 :
    b6tc_00b_odBoxOk 4
      ⟨927, 929, 64, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_529 :
    b6tc_00b_odBoxOk 4
      ⟨929, 931, 64, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_530 :
    b6tc_00b_odBoxOk 4
      ⟨931, 933, 64, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_531 :
    b6tc_00b_odBoxOk 4
      ⟨933, 935, 64, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_532 :
    b6tc_00b_odBoxOk 4
      ⟨935, 937, 64, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_533 :
    b6tc_00b_odBoxOk 4
      ⟨937, 939, 64, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_534 :
    b6tc_00b_odBoxOk 4
      ⟨939, 941, 64, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_535 :
    b6tc_00b_odBoxOk 4
      ⟨941, 943, 64, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_536 :
    b6tc_00b_odBoxOk 4
      ⟨943, 945, 64, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_537 :
    b6tc_00b_odBoxOk 4
      ⟨945, 947, 64, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_538 :
    b6tc_00b_odBoxOk 4
      ⟨947, 949, 64, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_539 :
    b6tc_00b_odBoxOk 4
      ⟨949, 951, 64, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_540 :
    b6tc_00b_odBoxOk 4
      ⟨951, 953, 64, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_541 :
    b6tc_00b_odBoxOk 4
      ⟨953, 955, 64, 46, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_542 :
    b6tc_00b_odBoxOk 4
      ⟨955, 957, 64, 46, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_543 :
    b6tc_00b_odBoxOk 4
      ⟨957, 959, 64, 46, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_544 :
    b6tc_00b_odBoxOk 4
      ⟨959, 961, 64, 46, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_545 :
    b6tc_00b_odBoxOk 4
      ⟨961, 963, 64, 45, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_546 :
    b6tc_00b_odBoxOk 4
      ⟨963, 965, 64, 45, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_547 :
    b6tc_00b_odBoxOk 4
      ⟨965, 967, 64, 45, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_548 :
    b6tc_00b_odBoxOk 4
      ⟨967, 969, 64, 45, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_549 :
    b6tc_00b_odBoxOk 4
      ⟨969, 971, 64, 45, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_550 :
    b6tc_00b_odBoxOk 4
      ⟨971, 973, 64, 45, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_551 :
    b6tc_00b_odBoxOk 4
      ⟨973, 977, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_552 :
    b6tc_00b_odBoxOk 4
      ⟨977, 981, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_553 :
    b6tc_00b_odBoxOk 4
      ⟨981, 985, 64, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_554 :
    b6tc_00b_odBoxOk 4
      ⟨985, 989, 64, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_555 :
    b6tc_00b_odBoxOk 4
      ⟨989, 993, 64, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_556 :
    b6tc_00b_odBoxOk 4
      ⟨993, 997, 64, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_557 :
    b6tc_00b_odBoxOk 4
      ⟨997, 1001, 64, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_558 :
    b6tc_00b_odBoxOk 4
      ⟨1001, 1005, 64, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_559 :
    b6tc_00b_odBoxOk 4
      ⟨1005, 1009, 64, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_560 :
    b6tc_00b_odBoxOk 4
      ⟨1009, 1013, 64, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_561 :
    b6tc_00b_odBoxOk 4
      ⟨1013, 1017, 64, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_562 :
    b6tc_00b_odBoxOk 4
      ⟨1017, 1021, 64, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_563 :
    b6tc_00b_odBoxOk 4
      ⟨1021, 1025, 64, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_564 :
    b6tc_00b_odBoxOk 4
      ⟨1025, 1029, 64, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_565 :
    b6tc_00b_odBoxOk 4
      ⟨1029, 1033, 64, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_566 :
    b6tc_00b_odBoxOk 4
      ⟨1033, 1037, 64, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_567 :
    b6tc_00b_odBoxOk 4
      ⟨1037, 1041, 64, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_568 :
    b6tc_00b_odBoxOk 4
      ⟨1041, 1045, 64, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_569 :
    b6tc_00b_odBoxOk 4
      ⟨1045, 1049, 64, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_570 :
    b6tc_00b_odBoxOk 4
      ⟨1049, 1053, 64, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_571 :
    b6tc_00b_odBoxOk 4
      ⟨1053, 1057, 64, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_572 :
    b6tc_00b_odBoxOk 4
      ⟨1057, 1061, 64, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_573 :
    b6tc_00b_odBoxOk 4
      ⟨1061, 1065, 64, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_574 :
    b6tc_00b_odBoxOk 4
      ⟨1065, 1069, 64, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_575 :
    b6tc_00b_odBoxOk 4
      ⟨1069, 1073, 64, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_576 :
    b6tc_00b_odBoxOk 4
      ⟨1073, 1077, 64, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_577 :
    b6tc_00b_odBoxOk 4
      ⟨1077, 1081, 64, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_578 :
    b6tc_00b_odBoxOk 4
      ⟨1081, 1085, 64, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_579 :
    b6tc_00b_odBoxOk 4
      ⟨1085, 1089, 64, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_580 :
    b6tc_00b_odBoxOk 4
      ⟨1089, 1093, 64, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_581 :
    b6tc_00b_odBoxOk 4
      ⟨1093, 1097, 64, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_582 :
    b6tc_00b_odBoxOk 4
      ⟨1097, 1101, 64, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_583 :
    b6tc_00b_odBoxOk 4
      ⟨1101, 1105, 64, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_584 :
    b6tc_00b_odBoxOk 4
      ⟨1105, 1109, 64, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_585 :
    b6tc_00b_odBoxOk 4
      ⟨1109, 1113, 64, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_586 :
    b6tc_00b_odBoxOk 4
      ⟨1113, 1117, 64, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_587 :
    b6tc_00b_odBoxOk 4
      ⟨1117, 1121, 64, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_588 :
    b6tc_00b_odBoxOk 4
      ⟨1121, 1125, 64, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_589 :
    b6tc_00b_odBoxOk 4
      ⟨1125, 1129, 64, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_590 :
    b6tc_00b_odBoxOk 4
      ⟨1129, 1133, 64, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_591 :
    b6tc_00b_odBoxOk 4
      ⟨1133, 1137, 64, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_592 :
    b6tc_00b_odBoxOk 4
      ⟨1137, 1141, 64, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_593 :
    b6tc_00b_odBoxOk 4
      ⟨1141, 1145, 64, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_594 :
    b6tc_00b_odBoxOk 4
      ⟨1145, 1149, 64, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_595 :
    b6tc_00b_odBoxOk 4
      ⟨1149, 1153, 64, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_596 :
    b6tc_00b_odBoxOk 4
      ⟨1153, 1157, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_597 :
    b6tc_00b_odBoxOk 4
      ⟨1157, 1161, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_598 :
    b6tc_00b_odBoxOk 4
      ⟨1161, 1165, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_599 :
    b6tc_00b_odBoxOk 4
      ⟨1165, 1169, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_600 :
    b6tc_00b_odBoxOk 4
      ⟨1169, 1173, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_601 :
    b6tc_00b_odBoxOk 4
      ⟨1173, 1177, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_602 :
    b6tc_00b_odBoxOk 4
      ⟨1177, 1185, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_603 :
    b6tc_00b_odBoxOk 4
      ⟨1185, 1193, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_604 :
    b6tc_00b_odBoxOk 4
      ⟨1193, 1201, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_605 :
    b6tc_00b_odBoxOk 4
      ⟨1201, 1209, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_606 :
    b6tc_00b_odBoxOk 4
      ⟨1209, 1217, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_607 :
    b6tc_00b_odBoxOk 4
      ⟨1217, 1225, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_608 :
    b6tc_00b_odBoxOk 4
      ⟨1225, 1233, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_609 :
    b6tc_00b_odBoxOk 4
      ⟨1233, 1241, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_610 :
    b6tc_00b_odBoxOk 4
      ⟨1241, 1249, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_611 :
    b6tc_00b_odBoxOk 4
      ⟨1249, 1257, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_612 :
    b6tc_00b_odBoxOk 4
      ⟨1257, 1265, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_613 :
    b6tc_00b_odBoxOk 4
      ⟨1265, 1273, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_614 :
    b6tc_00b_odBoxOk 4
      ⟨1273, 1281, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_615 :
    b6tc_00b_odBoxOk 4
      ⟨1281, 1289, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_616 :
    b6tc_00b_odBoxOk 4
      ⟨1289, 1297, 64, 40, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_617 :
    b6tc_00b_odBoxOk 4
      ⟨1297, 1305, 64, 40, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_618 :
    b6tc_00b_odBoxOk 4
      ⟨1305, 1313, 64, 40, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_619 :
    b6tc_00b_odBoxOk 4
      ⟨1313, 1321, 64, 40, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_620 :
    b6tc_00b_odBoxOk 4
      ⟨1321, 1329, 64, 40, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_621 :
    b6tc_00b_odBoxOk 4
      ⟨1329, 1337, 64, 40, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_622 :
    b6tc_00b_odBoxOk 4
      ⟨1337, 1345, 64, 40, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_623 :
    b6tc_00b_odBoxOk 4
      ⟨1345, 1353, 64, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_624 :
    b6tc_00b_odBoxOk 4
      ⟨1353, 1361, 64, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_625 :
    b6tc_00b_odBoxOk 4
      ⟨1361, 1369, 64, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_626 :
    b6tc_00b_odBoxOk 4
      ⟨1369, 1377, 64, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_627 :
    b6tc_00b_odBoxOk 4
      ⟨1377, 1385, 64, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_628 :
    b6tc_00b_odBoxOk 4
      ⟨1385, 1393, 64, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_629 :
    b6tc_00b_odBoxOk 4
      ⟨1393, 1401, 64, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_630 :
    b6tc_00b_odBoxOk 4
      ⟨1401, 1409, 64, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_631 :
    b6tc_00b_odBoxOk 4
      ⟨1409, 1417, 64, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_632 :
    b6tc_00b_odBoxOk 4
      ⟨1417, 1425, 64, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_633 :
    b6tc_00b_odBoxOk 4
      ⟨1425, 1433, 64, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_634 :
    b6tc_00b_odBoxOk 4
      ⟨1433, 1441, 64, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_635 :
    b6tc_00b_odBoxOk 4
      ⟨1441, 1449, 64, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_636 :
    b6tc_00b_odBoxOk 4
      ⟨1449, 1457, 64, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_637 :
    b6tc_00b_odBoxOk 4
      ⟨1457, 1465, 64, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_638 :
    b6tc_00b_odBoxOk 4
      ⟨1465, 1473, 64, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_639 :
    b6tc_00b_odBoxOk 4
      ⟨1473, 1481, 64, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_640 :
    b6tc_00b_odBoxOk 4
      ⟨1481, 1489, 64, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_641 :
    b6tc_00b_odBoxOk 4
      ⟨1489, 1497, 64, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_642 :
    b6tc_00b_odBoxOk 4
      ⟨1497, 1513, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_643 :
    b6tc_00b_odBoxOk 4
      ⟨1513, 1529, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_644 :
    b6tc_00b_odBoxOk 4
      ⟨1529, 1545, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_645 :
    b6tc_00b_odBoxOk 4
      ⟨1545, 1561, 64, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_646 :
    b6tc_00b_odBoxOk 4
      ⟨1561, 1577, 64, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_647 :
    b6tc_00b_odBoxOk 4
      ⟨1577, 1593, 64, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_648 :
    b6tc_00b_odBoxOk 4
      ⟨1593, 1609, 64, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_649 :
    b6tc_00b_odBoxOk 4
      ⟨1609, 1625, 64, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_650 :
    b6tc_00b_odBoxOk 4
      ⟨1625, 1641, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_651 :
    b6tc_00b_odBoxOk 4
      ⟨1641, 1657, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_652 :
    b6tc_00b_odBoxOk 4
      ⟨1657, 1673, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_653 :
    b6tc_00b_odBoxOk 4
      ⟨1673, 1689, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_654 :
    b6tc_00b_odBoxOk 4
      ⟨1689, 1705, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_655 :
    b6tc_00b_odBoxOk 4
      ⟨1705, 1721, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_656 :
    b6tc_00b_odBoxOk 4
      ⟨1721, 1737, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_657 :
    b6tc_00b_odBoxOk 4
      ⟨1737, 1753, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_658 :
    b6tc_00b_odBoxOk 4
      ⟨1753, 1769, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_659 :
    b6tc_00b_odBoxOk 4
      ⟨1769, 1785, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_660 :
    b6tc_00b_odBoxOk 4
      ⟨1785, 1801, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_661 :
    b6tc_00b_odBoxOk 4
      ⟨1801, 1817, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_662 :
    b6tc_00b_odBoxOk 4
      ⟨1817, 1833, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_663 :
    b6tc_00b_odBoxOk 4
      ⟨1833, 1849, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_664 :
    b6tc_00b_odBoxOk 4
      ⟨1849, 1865, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_665 :
    b6tc_00b_odBoxOk 4
      ⟨1865, 1881, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_666 :
    b6tc_00b_odBoxOk 4
      ⟨1881, 1897, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_667 :
    b6tc_00b_odBoxOk 4
      ⟨1897, 1913, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_668 :
    b6tc_00b_odBoxOk 4
      ⟨1913, 1929, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_669 :
    b6tc_00b_odBoxOk 4
      ⟨1929, 1945, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_670 :
    b6tc_00b_odBoxOk 4
      ⟨1945, 1961, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_671 :
    b6tc_00b_odBoxOk 4
      ⟨1961, 1977, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_672 :
    b6tc_00b_odBoxOk 4
      ⟨1977, 1993, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_673 :
    b6tc_00b_odBoxOk 4
      ⟨1993, 2009, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_674 :
    b6tc_00b_odBoxOk 4
      ⟨2009, 2025, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_675 :
    b6tc_00b_odBoxOk 4
      ⟨2025, 2041, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_676 :
    b6tc_00b_odBoxOk 4
      ⟨2041, 2057, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_677 :
    b6tc_00b_odBoxOk 4
      ⟨2057, 2073, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_678 :
    b6tc_00b_odBoxOk 4
      ⟨2073, 2089, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_679 :
    b6tc_00b_odBoxOk 4
      ⟨2089, 2105, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_680 :
    b6tc_00b_odBoxOk 4
      ⟨2105, 2137, 64, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_681 :
    b6tc_00b_odBoxOk 4
      ⟨2137, 2169, 64, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_682 :
    b6tc_00b_odBoxOk 4
      ⟨2169, 2201, 64, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_683 :
    b6tc_00b_odBoxOk 4
      ⟨2201, 2233, 64, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_684 :
    b6tc_00b_odBoxOk 4
      ⟨2233, 2265, 64, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_685 :
    b6tc_00b_odBoxOk 4
      ⟨2265, 2297, 64, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_686 :
    b6tc_00b_odBoxOk 4
      ⟨2297, 2329, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_687 :
    b6tc_00b_odBoxOk 4
      ⟨2329, 2361, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_688 :
    b6tc_00b_odBoxOk 4
      ⟨2361, 2393, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_689 :
    b6tc_00b_odBoxOk 4
      ⟨2393, 2425, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_690 :
    b6tc_00b_odBoxOk 4
      ⟨2425, 2457, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_691 :
    b6tc_00b_odBoxOk 4
      ⟨2457, 2489, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_692 :
    b6tc_00b_odBoxOk 4
      ⟨2489, 2521, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_693 :
    b6tc_00b_odBoxOk 4
      ⟨2521, 2553, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_694 :
    b6tc_00b_odBoxOk 4
      ⟨2553, 2585, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_695 :
    b6tc_00b_odBoxOk 4
      ⟨2585, 2617, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_696 :
    b6tc_00b_odBoxOk 4
      ⟨2617, 2649, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_697 :
    b6tc_00b_odBoxOk 4
      ⟨2649, 2681, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_698 :
    b6tc_00b_odBoxOk 4
      ⟨2681, 2713, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_699 :
    b6tc_00b_odBoxOk 4
      ⟨2713, 2745, 64, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_700 :
    b6tc_00b_odBoxOk 4
      ⟨2745, 2777, 64, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_701 :
    b6tc_00b_odBoxOk 4
      ⟨2777, 2809, 64, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_702 :
    b6tc_00b_odBoxOk 4
      ⟨2809, 2841, 64, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_703 :
    b6tc_00b_odBoxOk 4
      ⟨2841, 2873, 64, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_704 :
    b6tc_00b_odBoxOk 4
      ⟨2873, 2905, 64, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_705 :
    b6tc_00b_odBoxOk 4
      ⟨2905, 2937, 64, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_706 :
    b6tc_00b_odBoxOk 4
      ⟨2937, 2969, 64, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_707 :
    b6tc_00b_odBoxOk 4
      ⟨2969, 3001, 64, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_708 :
    b6tc_00b_odBoxOk 4
      ⟨3001, 3033, 64, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_709 :
    b6tc_00b_odBoxOk 4
      ⟨3033, 3065, 64, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_710 :
    b6tc_00b_odBoxOk 4
      ⟨3065, 3097, 64, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_711 :
    b6tc_00b_odBoxOk 4
      ⟨3097, 3129, 64, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_712 :
    b6tc_00b_odBoxOk 4
      ⟨3129, 3161, 64, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_713 :
    b6tc_00b_odBoxOk 4
      ⟨3161, 3193, 64, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_714 :
    b6tc_00b_odBoxOk 4
      ⟨3193, 3225, 64, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_715 :
    b6tc_00b_odBoxOk 4
      ⟨3225, 3257, 64, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_716 :
    b6tc_00b_odBoxOk 4
      ⟨3257, 3289, 64, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_717 :
    b6tc_00b_odBoxOk 4
      ⟨3289, 3353, 64, 9, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_718 :
    b6tc_00b_odBoxOk 4
      ⟨3353, 3417, 64, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_719 :
    b6tc_00b_odBoxOk 4
      ⟨3417, 3481, 64, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_720 :
    b6tc_00b_odBoxOk 4
      ⟨3481, 3545, 64, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_721 :
    b6tc_00b_odBoxOk 4
      ⟨3545, 3609, 64, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_722 :
    b6tc_00b_odBoxOk 4
      ⟨3609, 3673, 64, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_723 :
    b6tc_00b_odBoxOk 4
      ⟨3673, 3737, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_724 :
    b6tc_00b_odBoxOk 4
      ⟨7474, 7577, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_725 :
    b6tc_00b_odBoxOk 4
      ⟨7577, 7680, 128, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tc_00b_pPos b6tc_00b_pNeg b6tc_00b_pPosCol b6tc_00b_pNegCol
      82727 82734 223990 224000 160000 4
      60 1
      1551 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tc_00b_pPos b6tc_00b_pNeg b6tc_00b_pPosCol b6tc_00b_pNegCol
      82727 82734 223990 224000 160000 4
      60 1
      5 1 (b6tc_00b_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_59 <|
  hr
private theorem b6tc_00b_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tc_00b_pPos b6tc_00b_pNeg b6tc_00b_pPosCol b6tc_00b_pNegCol
      82727 82734 223990 224000 160000 4
      60 1
      1711 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tc_00b_pPos b6tc_00b_pNeg b6tc_00b_pPosCol b6tc_00b_pNegCol
      82727 82734 223990 224000 160000 4
      60 1
      1551 256 (b6tc_00b_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_119 <|
  hr
private theorem b6tc_00b_od4_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tc_00b_pPos b6tc_00b_pNeg b6tc_00b_pPosCol b6tc_00b_pNegCol
      82727 82734 223990 224000 160000 4
      60 1
      2183 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tc_00b_pPos b6tc_00b_pNeg b6tc_00b_pPosCol b6tc_00b_pNegCol
      82727 82734 223990 224000 160000 4
      60 1
      1711 256 (b6tc_00b_od4_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_179 <|
  hr
private theorem b6tc_00b_od4_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tc_00b_pPos b6tc_00b_pNeg b6tc_00b_pPosCol b6tc_00b_pNegCol
      82727 82734 223990 224000 160000 4
      60 1
      2395 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tc_00b_pPos b6tc_00b_pNeg b6tc_00b_pPosCol b6tc_00b_pNegCol
      82727 82734 223990 224000 160000 4
      60 1
      2183 256 (b6tc_00b_od4_boxes_c3 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_239 <|
  hr
private theorem b6tc_00b_od4_ok_s4 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tc_00b_pPos b6tc_00b_pNeg b6tc_00b_pPosCol b6tc_00b_pNegCol
      82727 82734 223990 224000 160000 4
      60 1
      2477 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tc_00b_pPos b6tc_00b_pNeg b6tc_00b_pPosCol b6tc_00b_pNegCol
      82727 82734 223990 224000 160000 4
      60 1
      2395 256 (b6tc_00b_od4_boxes_c4 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_240 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_241 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_242 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_243 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_244 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_245 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_246 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_247 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_248 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_249 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_250 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_251 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_252 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_253 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_254 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_255 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_256 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_257 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_258 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_259 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_260 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_261 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_262 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_263 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_264 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_265 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_266 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_267 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_268 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_269 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_270 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_271 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_272 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_273 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_274 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_275 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_276 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_277 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_278 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_279 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_280 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_281 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_282 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_283 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_284 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_285 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_286 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_287 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_288 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_289 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_290 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_291 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_292 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_293 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_294 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_295 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_296 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_297 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_298 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_299 <|
  hr
private theorem b6tc_00b_od4_ok_s5 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tc_00b_pPos b6tc_00b_pNeg b6tc_00b_pPosCol b6tc_00b_pNegCol
      82727 82734 223990 224000 160000 4
      60 1
      647 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tc_00b_pPos b6tc_00b_pNeg b6tc_00b_pPosCol b6tc_00b_pNegCol
      82727 82734 223990 224000 160000 4
      60 1
      2477 256 (b6tc_00b_od4_boxes_c5 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_300 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_301 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_302 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_303 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_304 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_305 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_306 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_307 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_308 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_309 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_310 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_311 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_312 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_313 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_314 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_315 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_316 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_317 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_318 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_319 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_320 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_321 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_322 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_323 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_324 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_325 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_326 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_327 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_328 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_329 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_330 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_331 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_332 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_333 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_334 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_335 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_336 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_337 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_338 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_339 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_340 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_341 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_342 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_343 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_344 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_345 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_346 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_347 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_348 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_349 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_350 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_351 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_352 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_353 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_354 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_355 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_356 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_357 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_358 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_359 <|
  hr
private theorem b6tc_00b_od4_ok_s6 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tc_00b_pPos b6tc_00b_pNeg b6tc_00b_pPosCol b6tc_00b_pNegCol
      82727 82734 223990 224000 160000 4
      60 1
      711 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tc_00b_pPos b6tc_00b_pNeg b6tc_00b_pPosCol b6tc_00b_pNegCol
      82727 82734 223990 224000 160000 4
      60 1
      647 64 (b6tc_00b_od4_boxes_c6 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_360 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_361 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_362 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_363 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_364 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_365 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_366 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_367 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_368 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_369 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_370 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_371 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_372 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_373 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_374 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_375 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_376 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_377 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_378 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_379 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_380 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_381 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_382 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_383 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_384 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_385 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_386 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_387 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_388 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_389 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_390 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_391 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_392 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_393 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_394 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_395 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_396 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_397 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_398 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_399 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_400 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_401 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_402 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_403 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_404 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_405 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_406 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_407 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_408 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_409 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_410 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_411 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_412 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_413 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_414 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_415 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_416 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_417 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_418 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_419 <|
  hr
private theorem b6tc_00b_od4_ok_s7 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tc_00b_pPos b6tc_00b_pNeg b6tc_00b_pPosCol b6tc_00b_pNegCol
      82727 82734 223990 224000 160000 4
      60 1
      831 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tc_00b_pPos b6tc_00b_pNeg b6tc_00b_pPosCol b6tc_00b_pNegCol
      82727 82734 223990 224000 160000 4
      60 1
      711 64 (b6tc_00b_od4_boxes_c7 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_420 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_421 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_422 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_423 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_424 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_425 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_426 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_427 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_428 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_429 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_430 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_431 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_432 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_433 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_434 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_435 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_436 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_437 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_438 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_439 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_440 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_441 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_442 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_443 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_444 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_445 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_446 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_447 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_448 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_449 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_450 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_451 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_452 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_453 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_454 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_455 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_456 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_457 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_458 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_459 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_460 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_461 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_462 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_463 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_464 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_465 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_466 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_467 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_468 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_469 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_470 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_471 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_472 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_473 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_474 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_475 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_476 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_477 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_478 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_479 <|
  hr
private theorem b6tc_00b_od4_ok_s8 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tc_00b_pPos b6tc_00b_pNeg b6tc_00b_pPosCol b6tc_00b_pNegCol
      82727 82734 223990 224000 160000 4
      60 1
      951 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tc_00b_pPos b6tc_00b_pNeg b6tc_00b_pPosCol b6tc_00b_pNegCol
      82727 82734 223990 224000 160000 4
      60 1
      831 64 (b6tc_00b_od4_boxes_c8 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_480 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_481 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_482 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_483 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_484 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_485 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_486 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_487 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_488 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_489 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_490 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_491 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_492 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_493 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_494 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_495 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_496 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_497 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_498 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_499 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_500 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_501 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_502 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_503 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_504 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_505 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_506 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_507 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_508 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_509 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_510 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_511 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_512 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_513 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_514 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_515 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_516 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_517 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_518 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_519 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_520 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_521 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_522 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_523 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_524 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_525 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_526 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_527 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_528 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_529 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_530 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_531 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_532 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_533 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_534 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_535 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_536 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_537 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_538 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_539 <|
  hr
private theorem b6tc_00b_od4_ok_s9 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tc_00b_pPos b6tc_00b_pNeg b6tc_00b_pPosCol b6tc_00b_pNegCol
      82727 82734 223990 224000 160000 4
      60 1
      1169 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tc_00b_pPos b6tc_00b_pNeg b6tc_00b_pPosCol b6tc_00b_pNegCol
      82727 82734 223990 224000 160000 4
      60 1
      951 64 (b6tc_00b_od4_boxes_c9 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_540 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_541 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_542 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_543 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_544 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_545 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_546 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_547 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_548 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_549 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_550 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_551 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_552 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_553 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_554 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_555 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_556 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_557 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_558 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_559 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_560 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_561 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_562 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_563 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_564 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_565 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_566 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_567 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_568 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_569 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_570 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_571 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_572 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_573 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_574 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_575 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_576 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_577 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_578 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_579 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_580 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_581 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_582 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_583 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_584 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_585 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_586 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_587 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_588 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_589 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_590 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_591 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_592 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_593 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_594 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_595 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_596 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_597 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_598 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_599 <|
  hr
private theorem b6tc_00b_od4_ok_s10 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tc_00b_pPos b6tc_00b_pNeg b6tc_00b_pPosCol b6tc_00b_pNegCol
      82727 82734 223990 224000 160000 4
      60 1
      1785 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tc_00b_pPos b6tc_00b_pNeg b6tc_00b_pPosCol b6tc_00b_pNegCol
      82727 82734 223990 224000 160000 4
      60 1
      1169 64 (b6tc_00b_od4_boxes_c10 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_600 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_601 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_602 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_603 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_604 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_605 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_606 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_607 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_608 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_609 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_610 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_611 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_612 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_613 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_614 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_615 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_616 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_617 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_618 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_619 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_620 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_621 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_622 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_623 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_624 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_625 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_626 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_627 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_628 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_629 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_630 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_631 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_632 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_633 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_634 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_635 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_636 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_637 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_638 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_639 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_640 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_641 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_642 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_643 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_644 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_645 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_646 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_647 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_648 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_649 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_650 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_651 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_652 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_653 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_654 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_655 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_656 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_657 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_658 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_659 <|
  hr
private theorem b6tc_00b_od4_ok_s11 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tc_00b_pPos b6tc_00b_pNeg b6tc_00b_pPosCol b6tc_00b_pNegCol
      82727 82734 223990 224000 160000 4
      60 1
      3481 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tc_00b_pPos b6tc_00b_pNeg b6tc_00b_pPosCol b6tc_00b_pNegCol
      82727 82734 223990 224000 160000 4
      60 1
      1785 64 (b6tc_00b_od4_boxes_c11 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_660 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_661 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_662 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_663 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_664 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_665 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_666 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_667 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_668 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_669 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_670 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_671 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_672 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_673 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_674 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_675 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_676 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_677 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_678 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_679 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_680 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_681 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_682 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_683 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_684 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_685 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_686 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_687 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_688 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_689 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_690 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_691 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_692 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_693 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_694 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_695 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_696 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_697 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_698 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_699 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_700 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_701 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_702 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_703 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_704 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_705 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_706 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_707 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_708 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_709 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_710 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_711 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_712 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_713 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_714 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_715 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_716 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_717 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_718 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_719 <|
  hr
private theorem b6tc_00b_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tc_00b_pPos b6tc_00b_pNeg b6tc_00b_pPosCol b6tc_00b_pNegCol
      82727 82734 223990 224000 160000 4
      60 1
      3481 64 b6tc_00b_od4_boxes_c12 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_720 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_721 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_722 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_723 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_724 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od4_725 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6tc_00b_od4_ok :
    checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tc_00b_pPos b6tc_00b_pNeg b6tc_00b_pPosCol b6tc_00b_pNegCol
      82727 82734 223990 224000 160000 4
      60 1
      5 1 b6tc_00b_od4_boxes = true :=
  b6tc_00b_od4_ok_s0 <|
  b6tc_00b_od4_ok_s1 <|
  b6tc_00b_od4_ok_s2 <|
  b6tc_00b_od4_ok_s3 <|
  b6tc_00b_od4_ok_s4 <|
  b6tc_00b_od4_ok_s5 <|
  b6tc_00b_od4_ok_s6 <|
  b6tc_00b_od4_ok_s7 <|
  b6tc_00b_od4_ok_s8 <|
  b6tc_00b_od4_ok_s9 <|
  b6tc_00b_od4_ok_s10 <|
  b6tc_00b_od4_ok_s11 <|
  b6tc_00b_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
