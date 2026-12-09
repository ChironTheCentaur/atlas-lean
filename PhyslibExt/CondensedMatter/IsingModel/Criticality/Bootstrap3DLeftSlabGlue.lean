/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DFastDiagODECert
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DMixedIslandPDEBridge
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Cap00
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Cap01
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Cap02
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Cap03
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Cap04
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Cap05a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Cap05ba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Cap05bb
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1CapSl0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1CapSl1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1CapSl2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1CapSl3a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1CapSl3b
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi00
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi01a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi01ba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi01bba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi01bbb
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi02
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi03a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi03ba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi03bba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi03bbba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi03bbbb
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi03bbbca
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi03bbbcba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi03bbbd
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi03d0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi03d1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi10
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi11
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi12a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi12b
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi13aaa
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi13ab
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi13b
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1HiCapGap
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1LoAC0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1LoAC1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1LoAC2a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1LoAC2b
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1LoAM0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1LoAM1a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1LoAM1b
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1LoAS0a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1LoAS0b
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1LoAS1a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1LoAS1b
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1LoAT0a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1LoAT0b
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1LoAT1a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1LoAT1ba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1LoAT1bb
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1LoB00
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1LoB01
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1LoB02
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1LoB03
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1LoB04a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1LoB04ba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1LoB04bb
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1LoB10a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1LoB10b
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1LoB11
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1LoB12
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1LoB13a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1LoB13ba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1LoB13bba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1LoB13bbb
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM200
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM201
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM202
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM203
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM204
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM205
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM206
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM207a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM207ba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM207bb
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM210a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM210b
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM211
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM212
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM213
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM214
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM215
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM216a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM216b
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM217a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM217ba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM217bb
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiA00
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiA01a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiA01b
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiA10
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiA11a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiA11ba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiA11bb
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiB00a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiB00b
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiB01a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiB01ba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiB01bba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiB01bbba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiB01bbbb
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiB10a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiB10b
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiB11a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiB11ba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiB11bba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiB11bbba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiB11bbbb
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoAC0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoAC1a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoAC1b
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoAM0a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoAM0b
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoAM1a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoAM1b
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoAS0aaa
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoAS0aab
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoAS0aba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoAS0abb
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoAS0b
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoAS10
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoAS11
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoAS12
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoAS13
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoAS14
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoAT0a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoAT0ba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoAT0bba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoAT0bbb
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoAT1a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoAT1ba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoAT1bb
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoB00a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoB00b
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoB01a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoB01b
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoB02
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoB03a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoB03ba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoB03bb
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoB10
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoB11
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoB12
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoB13a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoB13ba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoB13bba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoB13bbb
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiA00
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiA01
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiA02a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiA02b
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiA10
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiA11
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiA12a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiA12ba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiA12bb
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiB00
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiB01
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiB02
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiB03a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiB03ba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiB03bba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiB03bbb
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiB10
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiB11
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiB12
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiB13a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiB13ba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiB13bba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiB13bbba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiB13bbbba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiB13c0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiB13c1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoAC0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoAC1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoAD0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoAD1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoAL20aa
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoAL20ab
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoAL20b
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoAL35
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoAM0aa
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoAM0ab
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoAM0ba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoAM0bb
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoAM1a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoAM1b
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoAR20
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoAR35a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoAR35b
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoAS00a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoAS00ba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoAS00bba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoAS00bbb
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoAT0a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoAT0b
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoAT1a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoAT1b
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoB00
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoB01
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoB02
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoB03a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoB03ba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoB03bb
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoB10
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoB11
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoB12
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoB13a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoB13ba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoB13bba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoB13bbb
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1aGap
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1aa
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1abba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1abbb
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1baa0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1baa1a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1baa1ba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1rem0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1rem1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1rem2a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1rem2b
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS20
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS21
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS210a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS210b
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS22
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS23
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS24
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS25
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS26
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS27
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS28
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS29
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS30
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS31
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS32
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS33
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS40
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS41
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS42
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS43
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS44
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS50
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS51
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS52
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS53
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS54
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS55
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS56
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS60
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS61
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS62
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS63
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS64
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS65
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS66

/-!
# `Left` slab tile gluing (`P46-C2B-SLAB-GLUING`)

Exact rational KD-tree covers, emitted by `emit_slab_gluing.py`, of the rectangles of
the `Left` slab that the landed pure-kernel tiles cover:
* `ising_left_c0_rect_excluded`: `[1/2, 253/500] × [1/2, 73/50]`
* `ising_left_c1_lo_rect_excluded`: `[253/500, 509/1000] × [1/2, 23/20]`
* `ising_left_c1_hi_rect_excluded`: `[253/500, 509/1000] × [127/100, 73/50]`
* `ising_left_c2_lo_rect_excluded`: `[509/1000, 64/125] × [1/2, 23/20]`
* `ising_left_c2_hi_rect_excluded`: `[509/1000, 64/125] × [133/100, 73/50]`
* `ising_left_c3_lo_rect_excluded`: `[64/125, 103/200] × [1/2, 6/5]`
* `ising_left_c3_hi_rect_excluded`: `[64/125, 103/200] × [69/50, 73/50]`
* `ising_left_c4_lo_rect_excluded`: `[103/200, 517/1000] × [1/2, 6/5]`
* `ising_left_c4_hi_rect_excluded`: `[103/200, 517/1000] × [141/100, 73/50]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

private lemma ising_left_c0_rect_excluded_sub0.{u, v} {ds de : ℝ}
    (hs0 : (1 : ℝ) / 2 ≤ ds) (hs1 : ds ≤ (253 : ℝ) / 500)
    (he0 : (1 : ℝ) / 2 ≤ de) (he1 : de ≤ (7 : ℝ) / 10)
    (hM : isingMixedODE.{u, v} 15 (by decide) ds de) : False := by
  rcases le_total de ((47 : ℝ) / 80) with he1 | he0
  ·
    rcases le_total ds ((503 : ℝ) / 1000) with hs1 | hs0
    ·
      rcases le_total de ((211 : ℝ) / 400) with he1 | he0
      ·
        rcases le_total ds ((501 : ℝ) / 1000) with hs1 | hs0
        ·
          rcases le_total de ((101 : ℝ) / 200) with he1 | he0
          ·
            exact lm1LoAC0_excluded.{u, v}
              ((by norm_num : (500 : ℝ) / 1000 ≤ (1 : ℝ) / 2).trans hs0)
              hs1
              ((by norm_num : (500 : ℝ) / 1000 ≤ (1 : ℝ) / 2).trans he0)
              (he1.trans (by norm_num : (101 : ℝ) / 200 ≤ (505 : ℝ) / 1000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          ·
            exact lm1LoAS0a_excluded.{u, v}
              ((by norm_num : (1000 : ℝ) / 2000 ≤ (1 : ℝ) / 2).trans hs0)
              (hs1.trans (by norm_num : (501 : ℝ) / 1000 ≤ (1006 : ℝ) / 2000))
              ((by norm_num : (1010 : ℝ) / 2000 ≤ (101 : ℝ) / 200).trans he0)
              (he1.trans (by norm_num : (211 : ℝ) / 400 ≤ (1055 : ℝ) / 2000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          rcases le_total de ((101 : ℝ) / 200) with he1 | he0
          ·
            exact lm1LoAC1_excluded.{u, v}
              hs0
              hs1
              ((by norm_num : (500 : ℝ) / 1000 ≤ (1 : ℝ) / 2).trans he0)
              (he1.trans (by norm_num : (101 : ℝ) / 200 ≤ (505 : ℝ) / 1000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          ·
            exact lm1LoAS0a_excluded.{u, v}
              ((by norm_num : (1000 : ℝ) / 2000 ≤ (501 : ℝ) / 1000).trans hs0)
              (hs1.trans (by norm_num : (503 : ℝ) / 1000 ≤ (1006 : ℝ) / 2000))
              ((by norm_num : (1010 : ℝ) / 2000 ≤ (101 : ℝ) / 200).trans he0)
              (he1.trans (by norm_num : (211 : ℝ) / 400 ≤ (1055 : ℝ) / 2000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      ·
        rcases le_total de ((11 : ℝ) / 20) with he1 | he0
        ·
          exact lm1LoAS0b_excluded.{u, v}
            ((by norm_num : (1000 : ℝ) / 2000 ≤ (1 : ℝ) / 2).trans hs0)
            (hs1.trans (by norm_num : (503 : ℝ) / 1000 ≤ (1006 : ℝ) / 2000))
            ((by norm_num : (1055 : ℝ) / 2000 ≤ (211 : ℝ) / 400).trans he0)
            (he1.trans (by norm_num : (11 : ℝ) / 20 ≤ (1100 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm1LoAM0_excluded.{u, v}
            ((by norm_num : (500 : ℝ) / 1000 ≤ (1 : ℝ) / 2).trans hs0)
            hs1
            ((by norm_num : (550 : ℝ) / 1000 ≤ (11 : ℝ) / 20).trans he0)
            (he1.trans (by norm_num : (47 : ℝ) / 80 ≤ (625 : ℝ) / 1000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    ·
      rcases le_total de ((211 : ℝ) / 400) with he1 | he0
      ·
        rcases le_total ds ((1009 : ℝ) / 2000) with hs1 | hs0
        ·
          rcases le_total de ((101 : ℝ) / 200) with he1 | he0
          ·
            exact lm1LoAC2a_excluded.{u, v}
              ((by norm_num : (1006 : ℝ) / 2000 ≤ (503 : ℝ) / 1000).trans hs0)
              hs1
              ((by norm_num : (1000 : ℝ) / 2000 ≤ (1 : ℝ) / 2).trans he0)
              (he1.trans (by norm_num : (101 : ℝ) / 200 ≤ (1010 : ℝ) / 2000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          ·
            exact lm1LoAS1a_excluded.{u, v}
              ((by norm_num : (1006 : ℝ) / 2000 ≤ (503 : ℝ) / 1000).trans hs0)
              (hs1.trans (by norm_num : (1009 : ℝ) / 2000 ≤ (1012 : ℝ) / 2000))
              ((by norm_num : (1010 : ℝ) / 2000 ≤ (101 : ℝ) / 200).trans he0)
              (he1.trans (by norm_num : (211 : ℝ) / 400 ≤ (1055 : ℝ) / 2000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          rcases le_total de ((101 : ℝ) / 200) with he1 | he0
          ·
            exact lm1LoAC2b_excluded.{u, v}
              hs0
              (hs1.trans (by norm_num : (253 : ℝ) / 500 ≤ (1012 : ℝ) / 2000))
              ((by norm_num : (1000 : ℝ) / 2000 ≤ (1 : ℝ) / 2).trans he0)
              (he1.trans (by norm_num : (101 : ℝ) / 200 ≤ (1010 : ℝ) / 2000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          ·
            exact lm1LoAS1a_excluded.{u, v}
              ((by norm_num : (1006 : ℝ) / 2000 ≤ (1009 : ℝ) / 2000).trans hs0)
              (hs1.trans (by norm_num : (253 : ℝ) / 500 ≤ (1012 : ℝ) / 2000))
              ((by norm_num : (1010 : ℝ) / 2000 ≤ (101 : ℝ) / 200).trans he0)
              (he1.trans (by norm_num : (211 : ℝ) / 400 ≤ (1055 : ℝ) / 2000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      ·
        rcases le_total de ((11 : ℝ) / 20) with he1 | he0
        ·
          exact lm1LoAS1b_excluded.{u, v}
            ((by norm_num : (1006 : ℝ) / 2000 ≤ (503 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (253 : ℝ) / 500 ≤ (1012 : ℝ) / 2000))
            ((by norm_num : (1055 : ℝ) / 2000 ≤ (211 : ℝ) / 400).trans he0)
            (he1.trans (by norm_num : (11 : ℝ) / 20 ≤ (1100 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm1LoAM1a_excluded.{u, v}
            ((by norm_num : (1006 : ℝ) / 2000 ≤ (503 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (253 : ℝ) / 500 ≤ (1012 : ℝ) / 2000))
            ((by norm_num : (1100 : ℝ) / 2000 ≤ (11 : ℝ) / 20).trans he0)
            (he1.trans (by norm_num : (47 : ℝ) / 80 ≤ (1175 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
  ·
    rcases le_total de ((53 : ℝ) / 80) with he1 | he0
    ·
      rcases le_total ds ((503 : ℝ) / 1000) with hs1 | hs0
      ·
        rcases le_total de ((5 : ℝ) / 8) with he1 | he0
        ·
          exact lm1LoAM0_excluded.{u, v}
            ((by norm_num : (500 : ℝ) / 1000 ≤ (1 : ℝ) / 2).trans hs0)
            hs1
            ((by norm_num : (550 : ℝ) / 1000 ≤ (47 : ℝ) / 80).trans he0)
            (he1.trans (by norm_num : (5 : ℝ) / 8 ≤ (625 : ℝ) / 1000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm1LoAT0a_excluded.{u, v}
            ((by norm_num : (1000 : ℝ) / 2000 ≤ (1 : ℝ) / 2).trans hs0)
            (hs1.trans (by norm_num : (503 : ℝ) / 1000 ≤ (1006 : ℝ) / 2000))
            ((by norm_num : (1250 : ℝ) / 2000 ≤ (5 : ℝ) / 8).trans he0)
            (he1.trans (by norm_num : (53 : ℝ) / 80 ≤ (1325 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      ·
        rcases le_total de ((5 : ℝ) / 8) with he1 | he0
        ·
          exact lm1LoAM1b_excluded.{u, v}
            ((by norm_num : (1006 : ℝ) / 2000 ≤ (503 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (253 : ℝ) / 500 ≤ (1012 : ℝ) / 2000))
            ((by norm_num : (1175 : ℝ) / 2000 ≤ (47 : ℝ) / 80).trans he0)
            (he1.trans (by norm_num : (5 : ℝ) / 8 ≤ (1250 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm1LoAT1a_excluded.{u, v}
            ((by norm_num : (1006 : ℝ) / 2000 ≤ (503 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (253 : ℝ) / 500 ≤ (1012 : ℝ) / 2000))
            ((by norm_num : (1250 : ℝ) / 2000 ≤ (5 : ℝ) / 8).trans he0)
            (he1.trans (by norm_num : (53 : ℝ) / 80 ≤ (1325 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    ·
      rcases le_total ds ((503 : ℝ) / 1000) with hs1 | hs0
      ·
        exact lm1LoAT0b_excluded.{u, v}
          ((by norm_num : (1000 : ℝ) / 2000 ≤ (1 : ℝ) / 2).trans hs0)
          (hs1.trans (by norm_num : (503 : ℝ) / 1000 ≤ (1006 : ℝ) / 2000))
          ((by norm_num : (1325 : ℝ) / 2000 ≤ (53 : ℝ) / 80).trans he0)
          (he1.trans (by norm_num : (7 : ℝ) / 10 ≤ (1400 : ℝ) / 2000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      ·
        rcases le_total de ((109 : ℝ) / 160) with he1 | he0
        ·
          exact lm1LoAT1ba_excluded.{u, v}
            ((by norm_num : (2012 : ℝ) / 4000 ≤ (503 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (253 : ℝ) / 500 ≤ (2024 : ℝ) / 4000))
            ((by norm_num : (2650 : ℝ) / 4000 ≤ (53 : ℝ) / 80).trans he0)
            (he1.trans (by norm_num : (109 : ℝ) / 160 ≤ (2725 : ℝ) / 4000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm1LoAT1bb_excluded.{u, v}
            ((by norm_num : (2012 : ℝ) / 4000 ≤ (503 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (253 : ℝ) / 500 ≤ (2024 : ℝ) / 4000))
            ((by norm_num : (2725 : ℝ) / 4000 ≤ (109 : ℝ) / 160).trans he0)
            (he1.trans (by norm_num : (7 : ℝ) / 10 ≤ (2800 : ℝ) / 4000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)

private lemma ising_left_c0_rect_excluded_sub1.{u, v} {ds de : ℝ}
    (hs0 : (1 : ℝ) / 2 ≤ ds) (hs1 : ds ≤ (253 : ℝ) / 500)
    (he0 : (7 : ℝ) / 10 ≤ de) (he1 : de ≤ (71 : ℝ) / 80)
    (hM : isingMixedODE.{u, v} 15 (by decide) ds de) : False := by
  rcases le_total de ((4 : ℝ) / 5) with he1 | he0
  ·
    rcases le_total de ((3 : ℝ) / 4) with he1 | he0
    ·
      rcases le_total ds ((503 : ℝ) / 1000) with hs1 | hs0
      ·
        rcases le_total de ((29 : ℝ) / 40) with he1 | he0
        ·
          exact lm1LoB00_excluded.{u, v}
            ((by norm_num : (500 : ℝ) / 1000 ≤ (1 : ℝ) / 2).trans hs0)
            hs1
            ((by norm_num : (700 : ℝ) / 1000 ≤ (7 : ℝ) / 10).trans he0)
            (he1.trans (by norm_num : (29 : ℝ) / 40 ≤ (725 : ℝ) / 1000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm1LoB01_excluded.{u, v}
            ((by norm_num : (1000 : ℝ) / 2000 ≤ (1 : ℝ) / 2).trans hs0)
            (hs1.trans (by norm_num : (503 : ℝ) / 1000 ≤ (1006 : ℝ) / 2000))
            ((by norm_num : (1450 : ℝ) / 2000 ≤ (29 : ℝ) / 40).trans he0)
            (he1.trans (by norm_num : (3 : ℝ) / 4 ≤ (1525 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      ·
        rcases le_total de ((29 : ℝ) / 40) with he1 | he0
        ·
          exact lm1LoB10a_excluded.{u, v}
            hs0
            (hs1.trans (by norm_num : (253 : ℝ) / 500 ≤ (506 : ℝ) / 1000))
            ((by norm_num : (700 : ℝ) / 1000 ≤ (7 : ℝ) / 10).trans he0)
            (he1.trans (by norm_num : (29 : ℝ) / 40 ≤ (725 : ℝ) / 1000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm1LoB10b_excluded.{u, v}
            hs0
            (hs1.trans (by norm_num : (253 : ℝ) / 500 ≤ (506 : ℝ) / 1000))
            ((by norm_num : (725 : ℝ) / 1000 ≤ (29 : ℝ) / 40).trans he0)
            (he1.trans (by norm_num : (3 : ℝ) / 4 ≤ (750 : ℝ) / 1000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    ·
      rcases le_total ds ((503 : ℝ) / 1000) with hs1 | hs0
      ·
        rcases le_total de ((61 : ℝ) / 80) with he1 | he0
        ·
          exact lm1LoB01_excluded.{u, v}
            ((by norm_num : (1000 : ℝ) / 2000 ≤ (1 : ℝ) / 2).trans hs0)
            (hs1.trans (by norm_num : (503 : ℝ) / 1000 ≤ (1006 : ℝ) / 2000))
            ((by norm_num : (1450 : ℝ) / 2000 ≤ (3 : ℝ) / 4).trans he0)
            (he1.trans (by norm_num : (61 : ℝ) / 80 ≤ (1525 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm1LoB02_excluded.{u, v}
            ((by norm_num : (1000 : ℝ) / 2000 ≤ (1 : ℝ) / 2).trans hs0)
            (hs1.trans (by norm_num : (503 : ℝ) / 1000 ≤ (1006 : ℝ) / 2000))
            ((by norm_num : (1525 : ℝ) / 2000 ≤ (61 : ℝ) / 80).trans he0)
            (he1.trans (by norm_num : (4 : ℝ) / 5 ≤ (1600 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      ·
        exact lm1LoB11_excluded.{u, v}
          hs0
          (hs1.trans (by norm_num : (253 : ℝ) / 500 ≤ (506 : ℝ) / 1000))
          ((by norm_num : (750 : ℝ) / 1000 ≤ (3 : ℝ) / 4).trans he0)
          (he1.trans (by norm_num : (4 : ℝ) / 5 ≤ (800 : ℝ) / 1000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
  ·
    rcases le_total ds ((503 : ℝ) / 1000) with hs1 | hs0
    ·
      rcases le_total de ((7 : ℝ) / 8) with he1 | he0
      ·
        rcases le_total de ((17 : ℝ) / 20) with he1 | he0
        ·
          exact lm1LoB03_excluded.{u, v}
            ((by norm_num : (500 : ℝ) / 1000 ≤ (1 : ℝ) / 2).trans hs0)
            hs1
            ((by norm_num : (800 : ℝ) / 1000 ≤ (4 : ℝ) / 5).trans he0)
            (he1.trans (by norm_num : (17 : ℝ) / 20 ≤ (850 : ℝ) / 1000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm1LoB04a_excluded.{u, v}
            ((by norm_num : (500 : ℝ) / 1000 ≤ (1 : ℝ) / 2).trans hs0)
            hs1
            ((by norm_num : (850 : ℝ) / 1000 ≤ (17 : ℝ) / 20).trans he0)
            (he1.trans (by norm_num : (7 : ℝ) / 8 ≤ (875 : ℝ) / 1000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      ·
        rcases le_total ds ((1003 : ℝ) / 2000) with hs1 | hs0
        ·
          exact lm1LoB04ba_excluded.{u, v}
            ((by norm_num : (1000 : ℝ) / 2000 ≤ (1 : ℝ) / 2).trans hs0)
            hs1
            ((by norm_num : (1750 : ℝ) / 2000 ≤ (7 : ℝ) / 8).trans he0)
            (he1.trans (by norm_num : (71 : ℝ) / 80 ≤ (1800 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm1LoB04bb_excluded.{u, v}
            hs0
            (hs1.trans (by norm_num : (503 : ℝ) / 1000 ≤ (1006 : ℝ) / 2000))
            ((by norm_num : (1750 : ℝ) / 2000 ≤ (7 : ℝ) / 8).trans he0)
            (he1.trans (by norm_num : (71 : ℝ) / 80 ≤ (1800 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    ·
      rcases le_total de ((7 : ℝ) / 8) with he1 | he0
      ·
        rcases le_total de ((17 : ℝ) / 20) with he1 | he0
        ·
          exact lm1LoB12_excluded.{u, v}
            hs0
            (hs1.trans (by norm_num : (253 : ℝ) / 500 ≤ (506 : ℝ) / 1000))
            ((by norm_num : (800 : ℝ) / 1000 ≤ (4 : ℝ) / 5).trans he0)
            (he1.trans (by norm_num : (17 : ℝ) / 20 ≤ (850 : ℝ) / 1000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm1LoB13a_excluded.{u, v}
            hs0
            (hs1.trans (by norm_num : (253 : ℝ) / 500 ≤ (506 : ℝ) / 1000))
            ((by norm_num : (850 : ℝ) / 1000 ≤ (17 : ℝ) / 20).trans he0)
            (he1.trans (by norm_num : (7 : ℝ) / 8 ≤ (875 : ℝ) / 1000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      ·
        rcases le_total ds ((1009 : ℝ) / 2000) with hs1 | hs0
        ·
          exact lm1LoB13ba_excluded.{u, v}
            ((by norm_num : (1006 : ℝ) / 2000 ≤ (503 : ℝ) / 1000).trans hs0)
            hs1
            ((by norm_num : (1750 : ℝ) / 2000 ≤ (7 : ℝ) / 8).trans he0)
            (he1.trans (by norm_num : (71 : ℝ) / 80 ≤ (1800 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm1LoB13bba_excluded.{u, v}
            hs0
            (hs1.trans (by norm_num : (253 : ℝ) / 500 ≤ (1012 : ℝ) / 2000))
            ((by norm_num : (1750 : ℝ) / 2000 ≤ (7 : ℝ) / 8).trans he0)
            (he1.trans (by norm_num : (71 : ℝ) / 80 ≤ (1775 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)

private lemma ising_left_c0_rect_excluded_sub2.{u, v} {ds de : ℝ}
    (hs0 : (1 : ℝ) / 2 ≤ ds) (hs1 : ds ≤ (253 : ℝ) / 500)
    (he0 : (71 : ℝ) / 80 ≤ de) (he1 : de ≤ (209 : ℝ) / 200)
    (hM : isingMixedODE.{u, v} 15 (by decide) ds de) : False := by
  rcases le_total de ((79 : ℝ) / 80) with he1 | he0
  ·
    rcases le_total ds ((503 : ℝ) / 1000) with hs1 | hs0
    ·
      rcases le_total de ((19 : ℝ) / 20) with he1 | he0
      ·
        rcases le_total ds ((1003 : ℝ) / 2000) with hs1 | hs0
        ·
          rcases le_total de ((9 : ℝ) / 10) with he1 | he0
          ·
            exact lm1LoB04ba_excluded.{u, v}
              ((by norm_num : (1000 : ℝ) / 2000 ≤ (1 : ℝ) / 2).trans hs0)
              hs1
              ((by norm_num : (1750 : ℝ) / 2000 ≤ (71 : ℝ) / 80).trans he0)
              (he1.trans (by norm_num : (9 : ℝ) / 10 ≤ (1800 : ℝ) / 2000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          ·
            exact lm1Hi00_excluded.{u, v}
              ((by norm_num : (500 : ℝ) / 1000 ≤ (1 : ℝ) / 2).trans hs0)
              (hs1.trans (by norm_num : (1003 : ℝ) / 2000 ≤ (503 : ℝ) / 1000))
              ((by norm_num : (900 : ℝ) / 1000 ≤ (9 : ℝ) / 10).trans he0)
              (he1.trans (by norm_num : (19 : ℝ) / 20 ≤ (950 : ℝ) / 1000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          rcases le_total de ((9 : ℝ) / 10) with he1 | he0
          ·
            exact lm1LoB04bb_excluded.{u, v}
              hs0
              (hs1.trans (by norm_num : (503 : ℝ) / 1000 ≤ (1006 : ℝ) / 2000))
              ((by norm_num : (1750 : ℝ) / 2000 ≤ (71 : ℝ) / 80).trans he0)
              (he1.trans (by norm_num : (9 : ℝ) / 10 ≤ (1800 : ℝ) / 2000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          ·
            exact lm1Hi00_excluded.{u, v}
              ((by norm_num : (500 : ℝ) / 1000 ≤ (1003 : ℝ) / 2000).trans hs0)
              hs1
              ((by norm_num : (900 : ℝ) / 1000 ≤ (9 : ℝ) / 10).trans he0)
              (he1.trans (by norm_num : (19 : ℝ) / 20 ≤ (950 : ℝ) / 1000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      ·
        rcases le_total de ((39 : ℝ) / 40) with he1 | he0
        ·
          exact lm1Hi01a_excluded.{u, v}
            ((by norm_num : (500 : ℝ) / 1000 ≤ (1 : ℝ) / 2).trans hs0)
            hs1
            ((by norm_num : (950 : ℝ) / 1000 ≤ (19 : ℝ) / 20).trans he0)
            (he1.trans (by norm_num : (39 : ℝ) / 40 ≤ (975 : ℝ) / 1000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm1Hi01ba_excluded.{u, v}
            ((by norm_num : (1000 : ℝ) / 2000 ≤ (1 : ℝ) / 2).trans hs0)
            (hs1.trans (by norm_num : (503 : ℝ) / 1000 ≤ (1006 : ℝ) / 2000))
            ((by norm_num : (1950 : ℝ) / 2000 ≤ (39 : ℝ) / 40).trans he0)
            (he1.trans (by norm_num : (79 : ℝ) / 80 ≤ (1975 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    ·
      rcases le_total de ((19 : ℝ) / 20) with he1 | he0
      ·
        rcases le_total ds ((1009 : ℝ) / 2000) with hs1 | hs0
        ·
          rcases le_total de ((9 : ℝ) / 10) with he1 | he0
          ·
            exact lm1LoB13ba_excluded.{u, v}
              ((by norm_num : (1006 : ℝ) / 2000 ≤ (503 : ℝ) / 1000).trans hs0)
              hs1
              ((by norm_num : (1750 : ℝ) / 2000 ≤ (71 : ℝ) / 80).trans he0)
              (he1.trans (by norm_num : (9 : ℝ) / 10 ≤ (1800 : ℝ) / 2000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          ·
            exact lm1Hi10_excluded.{u, v}
              hs0
              (hs1.trans (by norm_num : (1009 : ℝ) / 2000 ≤ (506 : ℝ) / 1000))
              ((by norm_num : (900 : ℝ) / 1000 ≤ (9 : ℝ) / 10).trans he0)
              (he1.trans (by norm_num : (19 : ℝ) / 20 ≤ (950 : ℝ) / 1000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          rcases le_total de ((9 : ℝ) / 10) with he1 | he0
          ·
            exact lm1LoB13bbb_excluded.{u, v}
              hs0
              (hs1.trans (by norm_num : (253 : ℝ) / 500 ≤ (1012 : ℝ) / 2000))
              ((by norm_num : (1775 : ℝ) / 2000 ≤ (71 : ℝ) / 80).trans he0)
              (he1.trans (by norm_num : (9 : ℝ) / 10 ≤ (1800 : ℝ) / 2000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          ·
            exact lm1Hi10_excluded.{u, v}
              ((by norm_num : (503 : ℝ) / 1000 ≤ (1009 : ℝ) / 2000).trans hs0)
              (hs1.trans (by norm_num : (253 : ℝ) / 500 ≤ (506 : ℝ) / 1000))
              ((by norm_num : (900 : ℝ) / 1000 ≤ (9 : ℝ) / 10).trans he0)
              (he1.trans (by norm_num : (19 : ℝ) / 20 ≤ (950 : ℝ) / 1000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      ·
        exact lm1Hi11_excluded.{u, v}
          hs0
          (hs1.trans (by norm_num : (253 : ℝ) / 500 ≤ (506 : ℝ) / 1000))
          ((by norm_num : (950 : ℝ) / 1000 ≤ (19 : ℝ) / 20).trans he0)
          (he1.trans (by norm_num : (79 : ℝ) / 80 ≤ (1000 : ℝ) / 1000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
  ·
    rcases le_total de ((1 : ℝ) / 1) with he1 | he0
    ·
      rcases le_total ds ((503 : ℝ) / 1000) with hs1 | hs0
      ·
        rcases le_total de ((159 : ℝ) / 160) with he1 | he0
        ·
          exact lm1Hi01bba_excluded.{u, v}
            ((by norm_num : (2000 : ℝ) / 4000 ≤ (1 : ℝ) / 2).trans hs0)
            (hs1.trans (by norm_num : (503 : ℝ) / 1000 ≤ (2012 : ℝ) / 4000))
            ((by norm_num : (3950 : ℝ) / 4000 ≤ (79 : ℝ) / 80).trans he0)
            (he1.trans (by norm_num : (159 : ℝ) / 160 ≤ (3975 : ℝ) / 4000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm1Hi01bbb_excluded.{u, v}
            ((by norm_num : (2000 : ℝ) / 4000 ≤ (1 : ℝ) / 2).trans hs0)
            (hs1.trans (by norm_num : (503 : ℝ) / 1000 ≤ (2012 : ℝ) / 4000))
            ((by norm_num : (3975 : ℝ) / 4000 ≤ (159 : ℝ) / 160).trans he0)
            (he1.trans (by norm_num : (1 : ℝ) / 1 ≤ (4000 : ℝ) / 4000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      ·
        exact lm1Hi11_excluded.{u, v}
          hs0
          (hs1.trans (by norm_num : (253 : ℝ) / 500 ≤ (506 : ℝ) / 1000))
          ((by norm_num : (950 : ℝ) / 1000 ≤ (79 : ℝ) / 80).trans he0)
          (he1.trans (by norm_num : (1 : ℝ) / 1 ≤ (1000 : ℝ) / 1000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    ·
      rcases le_total ds ((503 : ℝ) / 1000) with hs1 | hs0
      ·
        exact lm1Hi02_excluded.{u, v}
          ((by norm_num : (500 : ℝ) / 1000 ≤ (1 : ℝ) / 2).trans hs0)
          hs1
          ((by norm_num : (1000 : ℝ) / 1000 ≤ (1 : ℝ) / 1).trans he0)
          (he1.trans (by norm_num : (209 : ℝ) / 200 ≤ (1045 : ℝ) / 1000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      ·
        rcases le_total de ((409 : ℝ) / 400) with he1 | he0
        ·
          exact lm1Hi12a_excluded.{u, v}
            ((by norm_num : (1006 : ℝ) / 2000 ≤ (503 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (253 : ℝ) / 500 ≤ (1012 : ℝ) / 2000))
            ((by norm_num : (2000 : ℝ) / 2000 ≤ (1 : ℝ) / 1).trans he0)
            (he1.trans (by norm_num : (409 : ℝ) / 400 ≤ (2045 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm1Hi12b_excluded.{u, v}
            ((by norm_num : (1006 : ℝ) / 2000 ≤ (503 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (253 : ℝ) / 500 ≤ (1012 : ℝ) / 2000))
            ((by norm_num : (2045 : ℝ) / 2000 ≤ (409 : ℝ) / 400).trans he0)
            (he1.trans (by norm_num : (209 : ℝ) / 200 ≤ (2090 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)

private lemma ising_left_c0_rect_excluded_sub3.{u, v} {ds de : ℝ}
    (hs0 : (1 : ℝ) / 2 ≤ ds) (hs1 : ds ≤ (253 : ℝ) / 500)
    (he0 : (209 : ℝ) / 200 ≤ de) (he1 : de ≤ (2179 : ℝ) / 2000)
    (hM : isingMixedODE.{u, v} 15 (by decide) ds de) : False := by
  rcases le_total de ((347 : ℝ) / 320) with he1 | he0
  ·
    rcases le_total de ((427 : ℝ) / 400) with he1 | he0
    ·
      rcases le_total ds ((1009 : ℝ) / 2000) with hs1 | hs0
      ·
        rcases le_total ds ((503 : ℝ) / 1000) with hs1 | hs0
        ·
          exact lm1Hi03a_excluded.{u, v}
            ((by norm_num : (1000 : ℝ) / 2000 ≤ (1 : ℝ) / 2).trans hs0)
            (hs1.trans (by norm_num : (503 : ℝ) / 1000 ≤ (1006 : ℝ) / 2000))
            ((by norm_num : (2090 : ℝ) / 2000 ≤ (209 : ℝ) / 200).trans he0)
            (he1.trans (by norm_num : (427 : ℝ) / 400 ≤ (2135 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          rcases le_total de ((169 : ℝ) / 160) with he1 | he0
          ·
            exact lm1Hi13aaa_excluded.{u, v}
              ((by norm_num : (2012 : ℝ) / 4000 ≤ (503 : ℝ) / 1000).trans hs0)
              (hs1.trans (by norm_num : (1009 : ℝ) / 2000 ≤ (2018 : ℝ) / 4000))
              ((by norm_num : (4180 : ℝ) / 4000 ≤ (209 : ℝ) / 200).trans he0)
              (he1.trans (by norm_num : (169 : ℝ) / 160 ≤ (4225 : ℝ) / 4000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          ·
            exact lm1Hi13ab_excluded.{u, v}
              ((by norm_num : (2012 : ℝ) / 4000 ≤ (503 : ℝ) / 1000).trans hs0)
              (hs1.trans (by norm_num : (1009 : ℝ) / 2000 ≤ (2018 : ℝ) / 4000))
              ((by norm_num : (4225 : ℝ) / 4000 ≤ (169 : ℝ) / 160).trans he0)
              (he1.trans (by norm_num : (427 : ℝ) / 400 ≤ (4360 : ℝ) / 4000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      ·
        exact lm1Hi13b_excluded.{u, v}
          hs0
          (hs1.trans (by norm_num : (253 : ℝ) / 500 ≤ (1012 : ℝ) / 2000))
          ((by norm_num : (2090 : ℝ) / 2000 ≤ (209 : ℝ) / 200).trans he0)
          (he1.trans (by norm_num : (427 : ℝ) / 400 ≤ (2180 : ℝ) / 2000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    ·
      rcases le_total ds ((1009 : ℝ) / 2000) with hs1 | hs0
      ·
        rcases le_total ds ((503 : ℝ) / 1000) with hs1 | hs0
        ·
          rcases le_total de ((863 : ℝ) / 800) with he1 | he0
          ·
            exact lm1Hi03ba_excluded.{u, v}
              ((by norm_num : (2000 : ℝ) / 4000 ≤ (1 : ℝ) / 2).trans hs0)
              (hs1.trans (by norm_num : (503 : ℝ) / 1000 ≤ (2012 : ℝ) / 4000))
              ((by norm_num : (4270 : ℝ) / 4000 ≤ (427 : ℝ) / 400).trans he0)
              (he1.trans (by norm_num : (863 : ℝ) / 800 ≤ (4315 : ℝ) / 4000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          ·
            exact lm1Hi03bba_excluded.{u, v}
              ((by norm_num : (4000 : ℝ) / 8000 ≤ (1 : ℝ) / 2).trans hs0)
              (hs1.trans (by norm_num : (503 : ℝ) / 1000 ≤ (4024 : ℝ) / 8000))
              ((by norm_num : (8630 : ℝ) / 8000 ≤ (863 : ℝ) / 800).trans he0)
              (he1.trans (by norm_num : (347 : ℝ) / 320 ≤ (8675 : ℝ) / 8000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm1Hi13ab_excluded.{u, v}
            ((by norm_num : (2012 : ℝ) / 4000 ≤ (503 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (1009 : ℝ) / 2000 ≤ (2018 : ℝ) / 4000))
            ((by norm_num : (4225 : ℝ) / 4000 ≤ (427 : ℝ) / 400).trans he0)
            (he1.trans (by norm_num : (347 : ℝ) / 320 ≤ (4360 : ℝ) / 4000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      ·
        exact lm1Hi13b_excluded.{u, v}
          hs0
          (hs1.trans (by norm_num : (253 : ℝ) / 500 ≤ (1012 : ℝ) / 2000))
          ((by norm_num : (2090 : ℝ) / 2000 ≤ (427 : ℝ) / 400).trans he0)
          (he1.trans (by norm_num : (347 : ℝ) / 320 ≤ (2180 : ℝ) / 2000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
  ·
    rcases le_total ds ((503 : ℝ) / 1000) with hs1 | hs0
    ·
      rcases le_total ds ((1003 : ℝ) / 2000) with hs1 | hs0
      ·
        rcases le_total de ((6967 : ℝ) / 6400) with he1 | he0
        ·
          rcases le_total ds ((1001 : ℝ) / 2000) with hs1 | hs0
          ·
            exact lm1Hi03bbba_excluded.{u, v}
              ((by norm_num : (4000 : ℝ) / 8000 ≤ (1 : ℝ) / 2).trans hs0)
              (hs1.trans (by norm_num : (1001 : ℝ) / 2000 ≤ (4004 : ℝ) / 8000))
              ((by norm_num : (8675 : ℝ) / 8000 ≤ (347 : ℝ) / 320).trans he0)
              (he1.trans (by norm_num : (6967 : ℝ) / 6400 ≤ (8720 : ℝ) / 8000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          ·
            rcases le_total de ((3479 : ℝ) / 3200) with he1 | he0
            ·
              exact lm1Hi03bbbb_excluded.{u, v}
                ((by norm_num : (8008 : ℝ) / 16000 ≤ (1001 : ℝ) / 2000).trans hs0)
                (hs1.trans (by norm_num : (1003 : ℝ) / 2000 ≤ (8024 : ℝ) / 16000))
                ((by norm_num : (17350 : ℝ) / 16000 ≤ (347 : ℝ) / 320).trans he0)
                (he1.trans (by norm_num : (3479 : ℝ) / 3200 ≤ (17395 : ℝ) / 16000))
                (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
            ·
              exact lm1Hi03bbbca_excluded.{u, v}
                ((by norm_num : (16016 : ℝ) / 32000 ≤ (1001 : ℝ) / 2000).trans hs0)
                (hs1.trans (by norm_num : (1003 : ℝ) / 2000 ≤ (16048 : ℝ) / 32000))
                ((by norm_num : (34790 : ℝ) / 32000 ≤ (3479 : ℝ) / 3200).trans he0)
                (he1.trans (by norm_num : (6967 : ℝ) / 6400 ≤ (34835 : ℝ) / 32000))
                (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          rcases le_total ds ((1001 : ℝ) / 2000) with hs1 | hs0
          ·
            exact lm1Hi03bbba_excluded.{u, v}
              ((by norm_num : (4000 : ℝ) / 8000 ≤ (1 : ℝ) / 2).trans hs0)
              (hs1.trans (by norm_num : (1001 : ℝ) / 2000 ≤ (4004 : ℝ) / 8000))
              ((by norm_num : (8675 : ℝ) / 8000 ≤ (6967 : ℝ) / 6400).trans he0)
              (he1.trans (by norm_num : (2179 : ℝ) / 2000 ≤ (8720 : ℝ) / 8000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          ·
            exact lm1Hi03bbbcba_excluded.{u, v}
              ((by norm_num : (16016 : ℝ) / 32000 ≤ (1001 : ℝ) / 2000).trans hs0)
              (hs1.trans (by norm_num : (1003 : ℝ) / 2000 ≤ (16048 : ℝ) / 32000))
              ((by norm_num : (34835 : ℝ) / 32000 ≤ (6967 : ℝ) / 6400).trans he0)
              (he1.trans (by norm_num : (2179 : ℝ) / 2000 ≤ (34864 : ℝ) / 32000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      ·
        exact lm1Hi03bbbd_excluded.{u, v}
          ((by norm_num : (4012 : ℝ) / 8000 ≤ (1003 : ℝ) / 2000).trans hs0)
          (hs1.trans (by norm_num : (503 : ℝ) / 1000 ≤ (4024 : ℝ) / 8000))
          ((by norm_num : (8675 : ℝ) / 8000 ≤ (347 : ℝ) / 320).trans he0)
          (he1.trans (by norm_num : (2179 : ℝ) / 2000 ≤ (8720 : ℝ) / 8000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    ·
      rcases le_total ds ((1009 : ℝ) / 2000) with hs1 | hs0
      ·
        exact lm1Hi13ab_excluded.{u, v}
          ((by norm_num : (2012 : ℝ) / 4000 ≤ (503 : ℝ) / 1000).trans hs0)
          (hs1.trans (by norm_num : (1009 : ℝ) / 2000 ≤ (2018 : ℝ) / 4000))
          ((by norm_num : (4225 : ℝ) / 4000 ≤ (347 : ℝ) / 320).trans he0)
          (he1.trans (by norm_num : (2179 : ℝ) / 2000 ≤ (4360 : ℝ) / 4000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      ·
        exact lm1Hi13b_excluded.{u, v}
          hs0
          (hs1.trans (by norm_num : (253 : ℝ) / 500 ≤ (1012 : ℝ) / 2000))
          ((by norm_num : (2090 : ℝ) / 2000 ≤ (347 : ℝ) / 320).trans he0)
          (he1.trans (by norm_num : (2179 : ℝ) / 2000 ≤ (2180 : ℝ) / 2000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)

private lemma ising_left_c0_rect_excluded_sub4.{u, v} {ds de : ℝ}
    (hs0 : (1 : ℝ) / 2 ≤ ds) (hs1 : ds ≤ (8027 : ℝ) / 16000)
    (he0 : (2179 : ℝ) / 2000 ≤ de) (he1 : de ≤ (2211 : ℝ) / 2000)
    (hM : isingMixedODE.{u, v} 15 (by decide) ds de) : False := by
  rcases le_total ds ((4009 : ℝ) / 8000) with hs1 | hs0
  ·
    rcases le_total ds ((2003 : ℝ) / 4000) with hs1 | hs0
    ·
      rcases le_total de ((109 : ℝ) / 100) with he1 | he0
      ·
        rcases le_total ds ((1001 : ℝ) / 2000) with hs1 | hs0
        ·
          exact lm1Hi03bbba_excluded.{u, v}
            ((by norm_num : (4000 : ℝ) / 8000 ≤ (1 : ℝ) / 2).trans hs0)
            (hs1.trans (by norm_num : (1001 : ℝ) / 2000 ≤ (4004 : ℝ) / 8000))
            ((by norm_num : (8675 : ℝ) / 8000 ≤ (2179 : ℝ) / 2000).trans he0)
            (he1.trans (by norm_num : (109 : ℝ) / 100 ≤ (8720 : ℝ) / 8000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          rcases le_total de ((10897 : ℝ) / 10000) with he1 | he0
          ·
            exact lm1Hi03d0_excluded.{u, v}
              ((by norm_num : (20020 : ℝ) / 40000 ≤ (1001 : ℝ) / 2000).trans hs0)
              (hs1.trans (by norm_num : (2003 : ℝ) / 4000 ≤ (20045 : ℝ) / 40000))
              ((by norm_num : (43580 : ℝ) / 40000 ≤ (2179 : ℝ) / 2000).trans he0)
              (he1.trans (by norm_num : (10897 : ℝ) / 10000 ≤ (43588 : ℝ) / 40000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          ·
            exact ltS1aGap_excluded.{u, v}
              ((by norm_num : (4004 : ℝ) / 8000 ≤ (1001 : ℝ) / 2000).trans hs0)
              (hs1.trans (by norm_num : (2003 : ℝ) / 4000 ≤ (4009 : ℝ) / 8000))
              he0
              hM
      ·
        exact ltS1aa_excluded.{u, v}
          ((by norm_num : (2000 : ℝ) / 4000 ≤ (1 : ℝ) / 2).trans hs0)
          hs1
          he0
          hM
    ·
      rcases le_total de ((109 : ℝ) / 100) with he1 | he0
      ·
        rcases le_total de ((10897 : ℝ) / 10000) with he1 | he0
        ·
          exact lm1Hi03d0_excluded.{u, v}
            ((by norm_num : (20020 : ℝ) / 40000 ≤ (2003 : ℝ) / 4000).trans hs0)
            (hs1.trans (by norm_num : (4009 : ℝ) / 8000 ≤ (20045 : ℝ) / 40000))
            ((by norm_num : (43580 : ℝ) / 40000 ≤ (2179 : ℝ) / 2000).trans he0)
            (he1.trans (by norm_num : (10897 : ℝ) / 10000 ≤ (43588 : ℝ) / 40000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact ltS1aGap_excluded.{u, v}
            ((by norm_num : (4004 : ℝ) / 8000 ≤ (2003 : ℝ) / 4000).trans hs0)
            hs1
            he0
            hM
      ·
        exact ltS1aGap_excluded.{u, v}
          ((by norm_num : (4004 : ℝ) / 8000 ≤ (2003 : ℝ) / 4000).trans hs0)
          hs1
          ((by norm_num : (10897 : ℝ) / 10000 ≤ (109 : ℝ) / 100).trans he0)
          hM
  ·
    rcases le_total ds ((1003 : ℝ) / 2000) with hs1 | hs0
    ·
      rcases le_total de ((109 : ℝ) / 100) with he1 | he0
      ·
        exact lm1Hi03d1_excluded.{u, v}
          hs0
          (hs1.trans (by norm_num : (1003 : ℝ) / 2000 ≤ (4012 : ℝ) / 8000))
          ((by norm_num : (8716 : ℝ) / 8000 ≤ (2179 : ℝ) / 2000).trans he0)
          (he1.trans (by norm_num : (109 : ℝ) / 100 ≤ (8720 : ℝ) / 8000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      ·
        rcases le_total ds ((8021 : ℝ) / 16000) with hs1 | hs0
        ·
          exact ltS1abba_excluded.{u, v}
            ((by norm_num : (8018 : ℝ) / 16000 ≤ (4009 : ℝ) / 8000).trans hs0)
            hs1
            ((by norm_num : (10899 : ℝ) / 10000 ≤ (109 : ℝ) / 100).trans he0)
            hM
        ·
          exact ltS1abbb_excluded.{u, v}
            hs0
            (hs1.trans (by norm_num : (1003 : ℝ) / 2000 ≤ (8024 : ℝ) / 16000))
            he0
            hM
    ·
      rcases le_total de ((109 : ℝ) / 100) with he1 | he0
      ·
        exact lm1Hi03bbbd_excluded.{u, v}
          ((by norm_num : (4012 : ℝ) / 8000 ≤ (1003 : ℝ) / 2000).trans hs0)
          (hs1.trans (by norm_num : (8027 : ℝ) / 16000 ≤ (4024 : ℝ) / 8000))
          ((by norm_num : (8675 : ℝ) / 8000 ≤ (2179 : ℝ) / 2000).trans he0)
          (he1.trans (by norm_num : (109 : ℝ) / 100 ≤ (8720 : ℝ) / 8000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      ·
        exact ltS1baa0_excluded.{u, v}
          ((by norm_num : (8024 : ℝ) / 16000 ≤ (1003 : ℝ) / 2000).trans hs0)
          hs1
          he0
          hM

private lemma ising_left_c0_rect_excluded_sub5.{u, v} {ds de : ℝ}
    (hs0 : (8027 : ℝ) / 16000 ≤ ds) (hs1 : ds ≤ (253 : ℝ) / 500)
    (he0 : (2179 : ℝ) / 2000 ≤ de) (he1 : de ≤ (2211 : ℝ) / 2000)
    (hM : isingMixedODE.{u, v} 15 (by decide) ds de) : False := by
  rcases le_total ds ((803 : ℝ) / 1600) with hs1 | hs0
  ·
    rcases le_total ds ((32117 : ℝ) / 64000) with hs1 | hs0
    ·
      rcases le_total ds ((16057 : ℝ) / 32000) with hs1 | hs0
      ·
        rcases le_total de ((109 : ℝ) / 100) with he1 | he0
        ·
          exact lm1Hi03bbbd_excluded.{u, v}
            ((by norm_num : (4012 : ℝ) / 8000 ≤ (8027 : ℝ) / 16000).trans hs0)
            (hs1.trans (by norm_num : (16057 : ℝ) / 32000 ≤ (4024 : ℝ) / 8000))
            ((by norm_num : (8675 : ℝ) / 8000 ≤ (2179 : ℝ) / 2000).trans he0)
            (he1.trans (by norm_num : (109 : ℝ) / 100 ≤ (8720 : ℝ) / 8000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact ltS1baa1a_excluded.{u, v}
            ((by norm_num : (16054 : ℝ) / 32000 ≤ (8027 : ℝ) / 16000).trans hs0)
            hs1
            he0
            hM
      ·
        rcases le_total de ((109 : ℝ) / 100) with he1 | he0
        ·
          exact lm1Hi03bbbd_excluded.{u, v}
            ((by norm_num : (4012 : ℝ) / 8000 ≤ (16057 : ℝ) / 32000).trans hs0)
            (hs1.trans (by norm_num : (32117 : ℝ) / 64000 ≤ (4024 : ℝ) / 8000))
            ((by norm_num : (8675 : ℝ) / 8000 ≤ (2179 : ℝ) / 2000).trans he0)
            (he1.trans (by norm_num : (109 : ℝ) / 100 ≤ (8720 : ℝ) / 8000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact ltS1baa1ba_excluded.{u, v}
            ((by norm_num : (32114 : ℝ) / 64000 ≤ (16057 : ℝ) / 32000).trans hs0)
            hs1
            he0
            hM
    ·
      rcases le_total de ((2181 : ℝ) / 2000) with he1 | he0
      ·
        rcases le_total de ((109 : ℝ) / 100) with he1 | he0
        ·
          exact lm1Hi03bbbd_excluded.{u, v}
            ((by norm_num : (4012 : ℝ) / 8000 ≤ (32117 : ℝ) / 64000).trans hs0)
            (hs1.trans (by norm_num : (803 : ℝ) / 1600 ≤ (4024 : ℝ) / 8000))
            ((by norm_num : (8675 : ℝ) / 8000 ≤ (2179 : ℝ) / 2000).trans he0)
            (he1.trans (by norm_num : (109 : ℝ) / 100 ≤ (8720 : ℝ) / 8000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm1HiCapGap_excluded.{u, v}
            hs0
            (hs1.trans (by norm_num : (803 : ℝ) / 1600 ≤ (32120 : ℝ) / 64000))
            ((by norm_num : (69760 : ℝ) / 64000 ≤ (109 : ℝ) / 100).trans he0)
            (he1.trans (by norm_num : (2181 : ℝ) / 2000 ≤ (69792 : ℝ) / 64000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      ·
        exact lm1CapSl0_excluded.{u, v}
          hs0
          (hs1.trans (by norm_num : (803 : ℝ) / 1600 ≤ (32120 : ℝ) / 64000))
          ((by norm_num : (69792 : ℝ) / 64000 ≤ (2181 : ℝ) / 2000).trans he0)
          (he1.trans (by norm_num : (2211 : ℝ) / 2000 ≤ (70752 : ℝ) / 64000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
  ·
    rcases le_total de ((439 : ℝ) / 400) with he1 | he0
    ·
      rcases le_total ds ((1009 : ℝ) / 2000) with hs1 | hs0
      ·
        rcases le_total ds ((503 : ℝ) / 1000) with hs1 | hs0
        ·
          rcases le_total de ((109 : ℝ) / 100) with he1 | he0
          ·
            exact lm1Hi03bbbd_excluded.{u, v}
              ((by norm_num : (4012 : ℝ) / 8000 ≤ (803 : ℝ) / 1600).trans hs0)
              (hs1.trans (by norm_num : (503 : ℝ) / 1000 ≤ (4024 : ℝ) / 8000))
              ((by norm_num : (8675 : ℝ) / 8000 ≤ (2179 : ℝ) / 2000).trans he0)
              (he1.trans (by norm_num : (109 : ℝ) / 100 ≤ (8720 : ℝ) / 8000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          ·
            exact lm1Cap00_excluded.{u, v}
              ((by norm_num : (4015 : ℝ) / 8000 ≤ (803 : ℝ) / 1600).trans hs0)
              (hs1.trans (by norm_num : (503 : ℝ) / 1000 ≤ (4024 : ℝ) / 8000))
              ((by norm_num : (8720 : ℝ) / 8000 ≤ (109 : ℝ) / 100).trans he0)
              (he1.trans (by norm_num : (439 : ℝ) / 400 ≤ (8780 : ℝ) / 8000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          rcases le_total de ((109 : ℝ) / 100) with he1 | he0
          ·
            exact lm1Hi13ab_excluded.{u, v}
              ((by norm_num : (2012 : ℝ) / 4000 ≤ (503 : ℝ) / 1000).trans hs0)
              (hs1.trans (by norm_num : (1009 : ℝ) / 2000 ≤ (2018 : ℝ) / 4000))
              ((by norm_num : (4225 : ℝ) / 4000 ≤ (2179 : ℝ) / 2000).trans he0)
              (he1.trans (by norm_num : (109 : ℝ) / 100 ≤ (4360 : ℝ) / 4000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          ·
            exact lm200_excluded.{u, v}
              ((by norm_num : (1006 : ℝ) / 2000 ≤ (503 : ℝ) / 1000).trans hs0)
              hs1
              ((by norm_num : (2180 : ℝ) / 2000 ≤ (109 : ℝ) / 100).trans he0)
              (he1.trans (by norm_num : (439 : ℝ) / 400 ≤ (2205 : ℝ) / 2000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      ·
        rcases le_total de ((877 : ℝ) / 800) with he1 | he0
        ·
          rcases le_total de ((109 : ℝ) / 100) with he1 | he0
          ·
            exact lm1Hi13b_excluded.{u, v}
              hs0
              (hs1.trans (by norm_num : (253 : ℝ) / 500 ≤ (1012 : ℝ) / 2000))
              ((by norm_num : (2090 : ℝ) / 2000 ≤ (2179 : ℝ) / 2000).trans he0)
              (he1.trans (by norm_num : (109 : ℝ) / 100 ≤ (2180 : ℝ) / 2000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          ·
            exact lm210a_excluded.{u, v}
              ((by norm_num : (2018 : ℝ) / 4000 ≤ (1009 : ℝ) / 2000).trans hs0)
              (hs1.trans (by norm_num : (253 : ℝ) / 500 ≤ (2024 : ℝ) / 4000))
              ((by norm_num : (4360 : ℝ) / 4000 ≤ (109 : ℝ) / 100).trans he0)
              (he1.trans (by norm_num : (877 : ℝ) / 800 ≤ (4385 : ℝ) / 4000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm210b_excluded.{u, v}
            ((by norm_num : (2018 : ℝ) / 4000 ≤ (1009 : ℝ) / 2000).trans hs0)
            (hs1.trans (by norm_num : (253 : ℝ) / 500 ≤ (2024 : ℝ) / 4000))
            ((by norm_num : (4385 : ℝ) / 4000 ≤ (877 : ℝ) / 800).trans he0)
            (he1.trans (by norm_num : (439 : ℝ) / 400 ≤ (4410 : ℝ) / 4000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    ·
      rcases le_total ds ((1009 : ℝ) / 2000) with hs1 | hs0
      ·
        rcases le_total ds ((503 : ℝ) / 1000) with hs1 | hs0
        ·
          exact lm1Cap01_excluded.{u, v}
            ((by norm_num : (4015 : ℝ) / 8000 ≤ (803 : ℝ) / 1600).trans hs0)
            (hs1.trans (by norm_num : (503 : ℝ) / 1000 ≤ (4024 : ℝ) / 8000))
            ((by norm_num : (8780 : ℝ) / 8000 ≤ (439 : ℝ) / 400).trans he0)
            (he1.trans (by norm_num : (2211 : ℝ) / 2000 ≤ (8864 : ℝ) / 8000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          rcases le_total de ((441 : ℝ) / 400) with he1 | he0
          ·
            exact lm200_excluded.{u, v}
              ((by norm_num : (1006 : ℝ) / 2000 ≤ (503 : ℝ) / 1000).trans hs0)
              hs1
              ((by norm_num : (2180 : ℝ) / 2000 ≤ (439 : ℝ) / 400).trans he0)
              (he1.trans (by norm_num : (441 : ℝ) / 400 ≤ (2205 : ℝ) / 2000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          ·
            exact lm201_excluded.{u, v}
              ((by norm_num : (1006 : ℝ) / 2000 ≤ (503 : ℝ) / 1000).trans hs0)
              hs1
              ((by norm_num : (2205 : ℝ) / 2000 ≤ (441 : ℝ) / 400).trans he0)
              (he1.trans (by norm_num : (2211 : ℝ) / 2000 ≤ (2230 : ℝ) / 2000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      ·
        rcases le_total de ((441 : ℝ) / 400) with he1 | he0
        ·
          exact lm210b_excluded.{u, v}
            ((by norm_num : (2018 : ℝ) / 4000 ≤ (1009 : ℝ) / 2000).trans hs0)
            (hs1.trans (by norm_num : (253 : ℝ) / 500 ≤ (2024 : ℝ) / 4000))
            ((by norm_num : (4385 : ℝ) / 4000 ≤ (439 : ℝ) / 400).trans he0)
            (he1.trans (by norm_num : (441 : ℝ) / 400 ≤ (4410 : ℝ) / 4000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm211_excluded.{u, v}
            hs0
            (hs1.trans (by norm_num : (253 : ℝ) / 500 ≤ (1012 : ℝ) / 2000))
            ((by norm_num : (2205 : ℝ) / 2000 ≤ (441 : ℝ) / 400).trans he0)
            (he1.trans (by norm_num : (2211 : ℝ) / 2000 ≤ (2230 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)

private lemma ising_left_c0_rect_excluded_sub6.{u, v} {ds de : ℝ}
    (hs0 : (1 : ℝ) / 2 ≤ ds) (hs1 : ds ≤ (8027 : ℝ) / 16000)
    (he0 : (2211 : ℝ) / 2000 ≤ de) (he1 : de ≤ (2271 : ℝ) / 2000)
    (hM : isingMixedODE.{u, v} 15 (by decide) ds de) : False := by
  rcases le_total ds ((4009 : ℝ) / 8000) with hs1 | hs0
  ·
    rcases le_total ds ((2003 : ℝ) / 4000) with hs1 | hs0
    ·
      exact ltS1aa_excluded.{u, v}
        ((by norm_num : (2000 : ℝ) / 4000 ≤ (1 : ℝ) / 2).trans hs0)
        hs1
        ((by norm_num : (109 : ℝ) / 100 ≤ (2211 : ℝ) / 2000).trans he0)
        hM
    ·
      exact ltS1aGap_excluded.{u, v}
        ((by norm_num : (4004 : ℝ) / 8000 ≤ (2003 : ℝ) / 4000).trans hs0)
        hs1
        ((by norm_num : (10897 : ℝ) / 10000 ≤ (2211 : ℝ) / 2000).trans he0)
        hM
  ·
    rcases le_total ds ((1003 : ℝ) / 2000) with hs1 | hs0
    ·
      rcases le_total ds ((8021 : ℝ) / 16000) with hs1 | hs0
      ·
        exact ltS1abba_excluded.{u, v}
          ((by norm_num : (8018 : ℝ) / 16000 ≤ (4009 : ℝ) / 8000).trans hs0)
          hs1
          ((by norm_num : (10899 : ℝ) / 10000 ≤ (2211 : ℝ) / 2000).trans he0)
          hM
      ·
        exact ltS1abbb_excluded.{u, v}
          hs0
          (hs1.trans (by norm_num : (1003 : ℝ) / 2000 ≤ (8024 : ℝ) / 16000))
          ((by norm_num : (109 : ℝ) / 100 ≤ (2211 : ℝ) / 2000).trans he0)
          hM
    ·
      exact ltS1baa0_excluded.{u, v}
        ((by norm_num : (8024 : ℝ) / 16000 ≤ (1003 : ℝ) / 2000).trans hs0)
        hs1
        ((by norm_num : (109 : ℝ) / 100 ≤ (2211 : ℝ) / 2000).trans he0)
        hM

private lemma ising_left_c0_rect_excluded_sub7.{u, v} {ds de : ℝ}
    (hs0 : (8027 : ℝ) / 16000 ≤ ds) (hs1 : ds ≤ (253 : ℝ) / 500)
    (he0 : (2211 : ℝ) / 2000 ≤ de) (he1 : de ≤ (2271 : ℝ) / 2000)
    (hM : isingMixedODE.{u, v} 15 (by decide) ds de) : False := by
  rcases le_total de ((2241 : ℝ) / 2000) with he1 | he0
  ·
    rcases le_total ds ((803 : ℝ) / 1600) with hs1 | hs0
    ·
      rcases le_total ds ((32117 : ℝ) / 64000) with hs1 | hs0
      ·
        rcases le_total ds ((16057 : ℝ) / 32000) with hs1 | hs0
        ·
          exact ltS1baa1a_excluded.{u, v}
            ((by norm_num : (16054 : ℝ) / 32000 ≤ (8027 : ℝ) / 16000).trans hs0)
            hs1
            ((by norm_num : (109 : ℝ) / 100 ≤ (2211 : ℝ) / 2000).trans he0)
            hM
        ·
          exact ltS1baa1ba_excluded.{u, v}
            ((by norm_num : (32114 : ℝ) / 64000 ≤ (16057 : ℝ) / 32000).trans hs0)
            hs1
            ((by norm_num : (109 : ℝ) / 100 ≤ (2211 : ℝ) / 2000).trans he0)
            hM
      ·
        exact lm1CapSl1_excluded.{u, v}
          hs0
          (hs1.trans (by norm_num : (803 : ℝ) / 1600 ≤ (32120 : ℝ) / 64000))
          ((by norm_num : (70752 : ℝ) / 64000 ≤ (2211 : ℝ) / 2000).trans he0)
          (he1.trans (by norm_num : (2241 : ℝ) / 2000 ≤ (71712 : ℝ) / 64000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    ·
      rcases le_total de ((223 : ℝ) / 200) with he1 | he0
      ·
        rcases le_total ds ((1009 : ℝ) / 2000) with hs1 | hs0
        ·
          rcases le_total ds ((503 : ℝ) / 1000) with hs1 | hs0
          ·
            rcases le_total de ((277 : ℝ) / 250) with he1 | he0
            ·
              exact lm1Cap01_excluded.{u, v}
                ((by norm_num : (4015 : ℝ) / 8000 ≤ (803 : ℝ) / 1600).trans hs0)
                (hs1.trans (by norm_num : (503 : ℝ) / 1000 ≤ (4024 : ℝ) / 8000))
                ((by norm_num : (8780 : ℝ) / 8000 ≤ (2211 : ℝ) / 2000).trans he0)
                (he1.trans (by norm_num : (277 : ℝ) / 250 ≤ (8864 : ℝ) / 8000))
                (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
            ·
              exact lm1Cap02_excluded.{u, v}
                ((by norm_num : (4015 : ℝ) / 8000 ≤ (803 : ℝ) / 1600).trans hs0)
                (hs1.trans (by norm_num : (503 : ℝ) / 1000 ≤ (4024 : ℝ) / 8000))
                ((by norm_num : (8864 : ℝ) / 8000 ≤ (277 : ℝ) / 250).trans he0)
                (he1.trans (by norm_num : (223 : ℝ) / 200 ≤ (8948 : ℝ) / 8000))
                (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          ·
            exact lm201_excluded.{u, v}
              ((by norm_num : (1006 : ℝ) / 2000 ≤ (503 : ℝ) / 1000).trans hs0)
              hs1
              ((by norm_num : (2205 : ℝ) / 2000 ≤ (2211 : ℝ) / 2000).trans he0)
              (he1.trans (by norm_num : (223 : ℝ) / 200 ≤ (2230 : ℝ) / 2000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm211_excluded.{u, v}
            hs0
            (hs1.trans (by norm_num : (253 : ℝ) / 500 ≤ (1012 : ℝ) / 2000))
            ((by norm_num : (2205 : ℝ) / 2000 ≤ (2211 : ℝ) / 2000).trans he0)
            (he1.trans (by norm_num : (223 : ℝ) / 200 ≤ (2230 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      ·
        rcases le_total ds ((1009 : ℝ) / 2000) with hs1 | hs0
        ·
          rcases le_total ds ((503 : ℝ) / 1000) with hs1 | hs0
          ·
            rcases le_total de ((2237 : ℝ) / 2000) with he1 | he0
            ·
              exact lm1Cap02_excluded.{u, v}
                ((by norm_num : (4015 : ℝ) / 8000 ≤ (803 : ℝ) / 1600).trans hs0)
                (hs1.trans (by norm_num : (503 : ℝ) / 1000 ≤ (4024 : ℝ) / 8000))
                ((by norm_num : (8864 : ℝ) / 8000 ≤ (223 : ℝ) / 200).trans he0)
                (he1.trans (by norm_num : (2237 : ℝ) / 2000 ≤ (8948 : ℝ) / 8000))
                (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
            ·
              exact lm1Cap03_excluded.{u, v}
                ((by norm_num : (4015 : ℝ) / 8000 ≤ (803 : ℝ) / 1600).trans hs0)
                (hs1.trans (by norm_num : (503 : ℝ) / 1000 ≤ (4024 : ℝ) / 8000))
                ((by norm_num : (8948 : ℝ) / 8000 ≤ (2237 : ℝ) / 2000).trans he0)
                (he1.trans (by norm_num : (2241 : ℝ) / 2000 ≤ (9032 : ℝ) / 8000))
                (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          ·
            exact lm202_excluded.{u, v}
              ((by norm_num : (1006 : ℝ) / 2000 ≤ (503 : ℝ) / 1000).trans hs0)
              hs1
              ((by norm_num : (2230 : ℝ) / 2000 ≤ (223 : ℝ) / 200).trans he0)
              (he1.trans (by norm_num : (2241 : ℝ) / 2000 ≤ (2255 : ℝ) / 2000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm212_excluded.{u, v}
            hs0
            (hs1.trans (by norm_num : (253 : ℝ) / 500 ≤ (1012 : ℝ) / 2000))
            ((by norm_num : (2230 : ℝ) / 2000 ≤ (223 : ℝ) / 200).trans he0)
            (he1.trans (by norm_num : (2241 : ℝ) / 2000 ≤ (2255 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
  ·
    rcases le_total ds ((803 : ℝ) / 1600) with hs1 | hs0
    ·
      rcases le_total ds ((32117 : ℝ) / 64000) with hs1 | hs0
      ·
        rcases le_total ds ((16057 : ℝ) / 32000) with hs1 | hs0
        ·
          exact ltS1baa1a_excluded.{u, v}
            ((by norm_num : (16054 : ℝ) / 32000 ≤ (8027 : ℝ) / 16000).trans hs0)
            hs1
            ((by norm_num : (109 : ℝ) / 100 ≤ (2241 : ℝ) / 2000).trans he0)
            hM
        ·
          exact ltS1baa1ba_excluded.{u, v}
            ((by norm_num : (32114 : ℝ) / 64000 ≤ (16057 : ℝ) / 32000).trans hs0)
            hs1
            ((by norm_num : (109 : ℝ) / 100 ≤ (2241 : ℝ) / 2000).trans he0)
            hM
      ·
        exact lm1CapSl2_excluded.{u, v}
          hs0
          (hs1.trans (by norm_num : (803 : ℝ) / 1600 ≤ (32120 : ℝ) / 64000))
          ((by norm_num : (71712 : ℝ) / 64000 ≤ (2241 : ℝ) / 2000).trans he0)
          (he1.trans (by norm_num : (2271 : ℝ) / 2000 ≤ (72672 : ℝ) / 64000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    ·
      rcases le_total ds ((1009 : ℝ) / 2000) with hs1 | hs0
      ·
        rcases le_total de ((1129 : ℝ) / 1000) with he1 | he0
        ·
          rcases le_total ds ((503 : ℝ) / 1000) with hs1 | hs0
          ·
            exact lm1Cap03_excluded.{u, v}
              ((by norm_num : (4015 : ℝ) / 8000 ≤ (803 : ℝ) / 1600).trans hs0)
              (hs1.trans (by norm_num : (503 : ℝ) / 1000 ≤ (4024 : ℝ) / 8000))
              ((by norm_num : (8948 : ℝ) / 8000 ≤ (2241 : ℝ) / 2000).trans he0)
              (he1.trans (by norm_num : (1129 : ℝ) / 1000 ≤ (9032 : ℝ) / 8000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          ·
            rcases le_total de ((451 : ℝ) / 400) with he1 | he0
            ·
              exact lm202_excluded.{u, v}
                ((by norm_num : (1006 : ℝ) / 2000 ≤ (503 : ℝ) / 1000).trans hs0)
                hs1
                ((by norm_num : (2230 : ℝ) / 2000 ≤ (2241 : ℝ) / 2000).trans he0)
                (he1.trans (by norm_num : (451 : ℝ) / 400 ≤ (2255 : ℝ) / 2000))
                (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
            ·
              exact lm203_excluded.{u, v}
                ((by norm_num : (1006 : ℝ) / 2000 ≤ (503 : ℝ) / 1000).trans hs0)
                hs1
                ((by norm_num : (2255 : ℝ) / 2000 ≤ (451 : ℝ) / 400).trans he0)
                (he1.trans (by norm_num : (1129 : ℝ) / 1000 ≤ (2280 : ℝ) / 2000))
                (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          rcases le_total ds ((503 : ℝ) / 1000) with hs1 | hs0
          ·
            exact lm1Cap04_excluded.{u, v}
              ((by norm_num : (4015 : ℝ) / 8000 ≤ (803 : ℝ) / 1600).trans hs0)
              (hs1.trans (by norm_num : (503 : ℝ) / 1000 ≤ (4024 : ℝ) / 8000))
              ((by norm_num : (9032 : ℝ) / 8000 ≤ (1129 : ℝ) / 1000).trans he0)
              (he1.trans (by norm_num : (2271 : ℝ) / 2000 ≤ (9116 : ℝ) / 8000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          ·
            exact lm203_excluded.{u, v}
              ((by norm_num : (1006 : ℝ) / 2000 ≤ (503 : ℝ) / 1000).trans hs0)
              hs1
              ((by norm_num : (2255 : ℝ) / 2000 ≤ (1129 : ℝ) / 1000).trans he0)
              (he1.trans (by norm_num : (2271 : ℝ) / 2000 ≤ (2280 : ℝ) / 2000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      ·
        rcases le_total de ((451 : ℝ) / 400) with he1 | he0
        ·
          exact lm212_excluded.{u, v}
            hs0
            (hs1.trans (by norm_num : (253 : ℝ) / 500 ≤ (1012 : ℝ) / 2000))
            ((by norm_num : (2230 : ℝ) / 2000 ≤ (2241 : ℝ) / 2000).trans he0)
            (he1.trans (by norm_num : (451 : ℝ) / 400 ≤ (2255 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm213_excluded.{u, v}
            hs0
            (hs1.trans (by norm_num : (253 : ℝ) / 500 ≤ (1012 : ℝ) / 2000))
            ((by norm_num : (2255 : ℝ) / 2000 ≤ (451 : ℝ) / 400).trans he0)
            (he1.trans (by norm_num : (2271 : ℝ) / 2000 ≤ (2280 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)

private lemma ising_left_c0_rect_excluded_sub8.{u, v} {ds de : ℝ}
    (hs0 : (1 : ℝ) / 2 ≤ ds) (hs1 : ds ≤ (16057 : ℝ) / 32000)
    (he0 : (2271 : ℝ) / 2000 ≤ de) (he1 : de ≤ (73 : ℝ) / 50)
    (hM : isingMixedODE.{u, v} 15 (by decide) ds de) : False := by
  rcases le_total ds ((8021 : ℝ) / 16000) with hs1 | hs0
  ·
    rcases le_total ds ((2003 : ℝ) / 4000) with hs1 | hs0
    ·
      exact ltS1aa_excluded.{u, v}
        ((by norm_num : (2000 : ℝ) / 4000 ≤ (1 : ℝ) / 2).trans hs0)
        hs1
        ((by norm_num : (109 : ℝ) / 100 ≤ (2271 : ℝ) / 2000).trans he0)
        hM
    ·
      rcases le_total ds ((4009 : ℝ) / 8000) with hs1 | hs0
      ·
        exact ltS1aGap_excluded.{u, v}
          ((by norm_num : (4004 : ℝ) / 8000 ≤ (2003 : ℝ) / 4000).trans hs0)
          hs1
          ((by norm_num : (10897 : ℝ) / 10000 ≤ (2271 : ℝ) / 2000).trans he0)
          hM
      ·
        exact ltS1abba_excluded.{u, v}
          ((by norm_num : (8018 : ℝ) / 16000 ≤ (4009 : ℝ) / 8000).trans hs0)
          hs1
          ((by norm_num : (10899 : ℝ) / 10000 ≤ (2271 : ℝ) / 2000).trans he0)
          hM
  ·
    rcases le_total ds ((8027 : ℝ) / 16000) with hs1 | hs0
    ·
      rcases le_total ds ((1003 : ℝ) / 2000) with hs1 | hs0
      ·
        exact ltS1abbb_excluded.{u, v}
          hs0
          (hs1.trans (by norm_num : (1003 : ℝ) / 2000 ≤ (8024 : ℝ) / 16000))
          ((by norm_num : (109 : ℝ) / 100 ≤ (2271 : ℝ) / 2000).trans he0)
          hM
      ·
        exact ltS1baa0_excluded.{u, v}
          ((by norm_num : (8024 : ℝ) / 16000 ≤ (1003 : ℝ) / 2000).trans hs0)
          hs1
          ((by norm_num : (109 : ℝ) / 100 ≤ (2271 : ℝ) / 2000).trans he0)
          hM
    ·
      exact ltS1baa1a_excluded.{u, v}
        ((by norm_num : (16054 : ℝ) / 32000 ≤ (8027 : ℝ) / 16000).trans hs0)
        hs1
        ((by norm_num : (109 : ℝ) / 100 ≤ (2271 : ℝ) / 2000).trans he0)
        hM

private lemma ising_left_c0_rect_excluded_sub9.{u, v} {ds de : ℝ}
    (hs0 : (16057 : ℝ) / 32000 ≤ ds) (hs1 : ds ≤ (503 : ℝ) / 1000)
    (he0 : (2271 : ℝ) / 2000 ≤ de) (he1 : de ≤ (73 : ℝ) / 50)
    (hM : isingMixedODE.{u, v} 15 (by decide) ds de) : False := by
  rcases le_total ds ((2009 : ℝ) / 4000) with hs1 | hs0
  ·
    rcases le_total de ((229 : ℝ) / 200) with he1 | he0
    ·
      rcases le_total ds ((803 : ℝ) / 1600) with hs1 | hs0
      ·
        rcases le_total ds ((32117 : ℝ) / 64000) with hs1 | hs0
        ·
          exact ltS1baa1ba_excluded.{u, v}
            ((by norm_num : (32114 : ℝ) / 64000 ≤ (16057 : ℝ) / 32000).trans hs0)
            hs1
            ((by norm_num : (109 : ℝ) / 100 ≤ (2271 : ℝ) / 2000).trans he0)
            hM
        ·
          exact lm1CapSl3a_excluded.{u, v}
            hs0
            (hs1.trans (by norm_num : (803 : ℝ) / 1600 ≤ (32120 : ℝ) / 64000))
            ((by norm_num : (72672 : ℝ) / 64000 ≤ (2271 : ℝ) / 2000).trans he0)
            (he1.trans (by norm_num : (229 : ℝ) / 200 ≤ (73280 : ℝ) / 64000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      ·
        rcases le_total de ((4579 : ℝ) / 4000) with he1 | he0
        ·
          rcases le_total de ((2279 : ℝ) / 2000) with he1 | he0
          ·
            exact lm1Cap04_excluded.{u, v}
              ((by norm_num : (4015 : ℝ) / 8000 ≤ (803 : ℝ) / 1600).trans hs0)
              (hs1.trans (by norm_num : (2009 : ℝ) / 4000 ≤ (4024 : ℝ) / 8000))
              ((by norm_num : (9032 : ℝ) / 8000 ≤ (2271 : ℝ) / 2000).trans he0)
              (he1.trans (by norm_num : (2279 : ℝ) / 2000 ≤ (9116 : ℝ) / 8000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          ·
            exact lm1Cap05a_excluded.{u, v}
              ((by norm_num : (4015 : ℝ) / 8000 ≤ (803 : ℝ) / 1600).trans hs0)
              (hs1.trans (by norm_num : (2009 : ℝ) / 4000 ≤ (4024 : ℝ) / 8000))
              ((by norm_num : (9116 : ℝ) / 8000 ≤ (2279 : ℝ) / 2000).trans he0)
              (he1.trans (by norm_num : (4579 : ℝ) / 4000 ≤ (9158 : ℝ) / 8000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm1Cap05ba_excluded.{u, v}
            ((by norm_num : (4015 : ℝ) / 8000 ≤ (803 : ℝ) / 1600).trans hs0)
            (hs1.trans (by norm_num : (2009 : ℝ) / 4000 ≤ (4024 : ℝ) / 8000))
            ((by norm_num : (9158 : ℝ) / 8000 ≤ (4579 : ℝ) / 4000).trans he0)
            (he1.trans (by norm_num : (229 : ℝ) / 200 ≤ (9179 : ℝ) / 8000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    ·
      rcases le_total ds ((803 : ℝ) / 1600) with hs1 | hs0
      ·
        rcases le_total ds ((32117 : ℝ) / 64000) with hs1 | hs0
        ·
          exact ltS1baa1ba_excluded.{u, v}
            ((by norm_num : (32114 : ℝ) / 64000 ≤ (16057 : ℝ) / 32000).trans hs0)
            hs1
            ((by norm_num : (109 : ℝ) / 100 ≤ (229 : ℝ) / 200).trans he0)
            hM
        ·
          rcases le_total de ((23 : ℝ) / 20) with he1 | he0
          ·
            exact lm1CapSl3b_excluded.{u, v}
              hs0
              (hs1.trans (by norm_num : (803 : ℝ) / 1600 ≤ (32120 : ℝ) / 64000))
              ((by norm_num : (73280 : ℝ) / 64000 ≤ (229 : ℝ) / 200).trans he0)
              (he1.trans (by norm_num : (23 : ℝ) / 20 ≤ (73600 : ℝ) / 64000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          ·
            exact ltS1rem0_excluded.{u, v}
              hs0
              (hs1.trans (by norm_num : (803 : ℝ) / 1600 ≤ (32144 : ℝ) / 64000))
              he0
              hM
      ·
        rcases le_total de ((23 : ℝ) / 20) with he1 | he0
        ·
          rcases le_total de ((9179 : ℝ) / 8000) with he1 | he0
          ·
            exact lm1Cap05ba_excluded.{u, v}
              ((by norm_num : (4015 : ℝ) / 8000 ≤ (803 : ℝ) / 1600).trans hs0)
              (hs1.trans (by norm_num : (2009 : ℝ) / 4000 ≤ (4024 : ℝ) / 8000))
              ((by norm_num : (9158 : ℝ) / 8000 ≤ (229 : ℝ) / 200).trans he0)
              he1
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          ·
            exact lm1Cap05bb_excluded.{u, v}
              ((by norm_num : (4015 : ℝ) / 8000 ≤ (803 : ℝ) / 1600).trans hs0)
              (hs1.trans (by norm_num : (2009 : ℝ) / 4000 ≤ (4024 : ℝ) / 8000))
              he0
              (he1.trans (by norm_num : (23 : ℝ) / 20 ≤ (9200 : ℝ) / 8000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact ltS1rem0_excluded.{u, v}
            ((by norm_num : (32117 : ℝ) / 64000 ≤ (803 : ℝ) / 1600).trans hs0)
            (hs1.trans (by norm_num : (2009 : ℝ) / 4000 ≤ (32144 : ℝ) / 64000))
            he0
            hM
  ·
    rcases le_total de ((9179 : ℝ) / 8000) with he1 | he0
    ·
      rcases le_total de ((4579 : ℝ) / 4000) with he1 | he0
      ·
        rcases le_total de ((2279 : ℝ) / 2000) with he1 | he0
        ·
          exact lm1Cap04_excluded.{u, v}
            ((by norm_num : (4015 : ℝ) / 8000 ≤ (2009 : ℝ) / 4000).trans hs0)
            (hs1.trans (by norm_num : (503 : ℝ) / 1000 ≤ (4024 : ℝ) / 8000))
            ((by norm_num : (9032 : ℝ) / 8000 ≤ (2271 : ℝ) / 2000).trans he0)
            (he1.trans (by norm_num : (2279 : ℝ) / 2000 ≤ (9116 : ℝ) / 8000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm1Cap05a_excluded.{u, v}
            ((by norm_num : (4015 : ℝ) / 8000 ≤ (2009 : ℝ) / 4000).trans hs0)
            (hs1.trans (by norm_num : (503 : ℝ) / 1000 ≤ (4024 : ℝ) / 8000))
            ((by norm_num : (9116 : ℝ) / 8000 ≤ (2279 : ℝ) / 2000).trans he0)
            (he1.trans (by norm_num : (4579 : ℝ) / 4000 ≤ (9158 : ℝ) / 8000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      ·
        exact lm1Cap05ba_excluded.{u, v}
          ((by norm_num : (4015 : ℝ) / 8000 ≤ (2009 : ℝ) / 4000).trans hs0)
          (hs1.trans (by norm_num : (503 : ℝ) / 1000 ≤ (4024 : ℝ) / 8000))
          ((by norm_num : (9158 : ℝ) / 8000 ≤ (4579 : ℝ) / 4000).trans he0)
          he1
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    ·
      rcases le_total ds ((1609 : ℝ) / 3200) with hs1 | hs0
      ·
        rcases le_total ds ((4021 : ℝ) / 8000) with hs1 | hs0
        ·
          rcases le_total de ((23 : ℝ) / 20) with he1 | he0
          ·
            exact lm1Cap05bb_excluded.{u, v}
              ((by norm_num : (4015 : ℝ) / 8000 ≤ (2009 : ℝ) / 4000).trans hs0)
              (hs1.trans (by norm_num : (4021 : ℝ) / 8000 ≤ (4024 : ℝ) / 8000))
              he0
              (he1.trans (by norm_num : (23 : ℝ) / 20 ≤ (9200 : ℝ) / 8000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          ·
            exact ltS1rem1_excluded.{u, v}
              ((by norm_num : (4018 : ℝ) / 8000 ≤ (2009 : ℝ) / 4000).trans hs0)
              hs1
              he0
              hM
        ·
          rcases le_total de ((23 : ℝ) / 20) with he1 | he0
          ·
            exact lm1Cap05bb_excluded.{u, v}
              ((by norm_num : (4015 : ℝ) / 8000 ≤ (4021 : ℝ) / 8000).trans hs0)
              (hs1.trans (by norm_num : (1609 : ℝ) / 3200 ≤ (4024 : ℝ) / 8000))
              he0
              (he1.trans (by norm_num : (23 : ℝ) / 20 ≤ (9200 : ℝ) / 8000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          ·
            exact ltS1rem2a_excluded.{u, v}
              ((by norm_num : (8042 : ℝ) / 16000 ≤ (4021 : ℝ) / 8000).trans hs0)
              (hs1.trans (by norm_num : (1609 : ℝ) / 3200 ≤ (8045 : ℝ) / 16000))
              he0
              hM
      ·
        rcases le_total de ((23 : ℝ) / 20) with he1 | he0
        ·
          exact lm1Cap05bb_excluded.{u, v}
            ((by norm_num : (4015 : ℝ) / 8000 ≤ (1609 : ℝ) / 3200).trans hs0)
            (hs1.trans (by norm_num : (503 : ℝ) / 1000 ≤ (4024 : ℝ) / 8000))
            he0
            (he1.trans (by norm_num : (23 : ℝ) / 20 ≤ (9200 : ℝ) / 8000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact ltS1rem2b_excluded.{u, v}
            ((by norm_num : (8045 : ℝ) / 16000 ≤ (1609 : ℝ) / 3200).trans hs0)
            (hs1.trans (by norm_num : (503 : ℝ) / 1000 ≤ (8048 : ℝ) / 16000))
            he0
            hM

private lemma ising_left_c0_rect_excluded_sub10.{u, v} {ds de : ℝ}
    (hs0 : (503 : ℝ) / 1000 ≤ ds) (hs1 : ds ≤ (20213 : ℝ) / 40000)
    (he0 : (2271 : ℝ) / 2000 ≤ de) (he1 : de ≤ (471 : ℝ) / 400)
    (hM : isingMixedODE.{u, v} 15 (by decide) ds de) : False := by
  rcases le_total de ((233 : ℝ) / 200) with he1 | he0
  ·
    rcases le_total de ((461 : ℝ) / 400) with he1 | he0
    ·
      rcases le_total ds ((1009 : ℝ) / 2000) with hs1 | hs0
      ·
        rcases le_total de ((57 : ℝ) / 50) with he1 | he0
        ·
          exact lm203_excluded.{u, v}
            ((by norm_num : (1006 : ℝ) / 2000 ≤ (503 : ℝ) / 1000).trans hs0)
            hs1
            ((by norm_num : (2255 : ℝ) / 2000 ≤ (2271 : ℝ) / 2000).trans he0)
            (he1.trans (by norm_num : (57 : ℝ) / 50 ≤ (2280 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm204_excluded.{u, v}
            ((by norm_num : (1006 : ℝ) / 2000 ≤ (503 : ℝ) / 1000).trans hs0)
            hs1
            ((by norm_num : (2280 : ℝ) / 2000 ≤ (57 : ℝ) / 50).trans he0)
            (he1.trans (by norm_num : (461 : ℝ) / 400 ≤ (2305 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      ·
        rcases le_total de ((57 : ℝ) / 50) with he1 | he0
        ·
          exact lm213_excluded.{u, v}
            hs0
            (hs1.trans (by norm_num : (20213 : ℝ) / 40000 ≤ (1012 : ℝ) / 2000))
            ((by norm_num : (2255 : ℝ) / 2000 ≤ (2271 : ℝ) / 2000).trans he0)
            (he1.trans (by norm_num : (57 : ℝ) / 50 ≤ (2280 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm214_excluded.{u, v}
            hs0
            (hs1.trans (by norm_num : (20213 : ℝ) / 40000 ≤ (1012 : ℝ) / 2000))
            ((by norm_num : (2280 : ℝ) / 2000 ≤ (57 : ℝ) / 50).trans he0)
            (he1.trans (by norm_num : (461 : ℝ) / 400 ≤ (2305 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    ·
      rcases le_total ds ((1009 : ℝ) / 2000) with hs1 | hs0
      ·
        exact lm205_excluded.{u, v}
          ((by norm_num : (1006 : ℝ) / 2000 ≤ (503 : ℝ) / 1000).trans hs0)
          hs1
          ((by norm_num : (2305 : ℝ) / 2000 ≤ (461 : ℝ) / 400).trans he0)
          (he1.trans (by norm_num : (233 : ℝ) / 200 ≤ (2330 : ℝ) / 2000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      ·
        exact lm215_excluded.{u, v}
          hs0
          (hs1.trans (by norm_num : (20213 : ℝ) / 40000 ≤ (1012 : ℝ) / 2000))
          ((by norm_num : (2305 : ℝ) / 2000 ≤ (461 : ℝ) / 400).trans he0)
          (he1.trans (by norm_num : (233 : ℝ) / 200 ≤ (2330 : ℝ) / 2000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
  ·
    rcases le_total ds ((1009 : ℝ) / 2000) with hs1 | hs0
    ·
      exact lm206_excluded.{u, v}
        ((by norm_num : (1006 : ℝ) / 2000 ≤ (503 : ℝ) / 1000).trans hs0)
        hs1
        ((by norm_num : (2330 : ℝ) / 2000 ≤ (233 : ℝ) / 200).trans he0)
        (he1.trans (by norm_num : (471 : ℝ) / 400 ≤ (2355 : ℝ) / 2000))
        (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    ·
      rcases le_total de ((937 : ℝ) / 800) with he1 | he0
      ·
        exact lm216a_excluded.{u, v}
          ((by norm_num : (2018 : ℝ) / 4000 ≤ (1009 : ℝ) / 2000).trans hs0)
          (hs1.trans (by norm_num : (20213 : ℝ) / 40000 ≤ (2024 : ℝ) / 4000))
          ((by norm_num : (4660 : ℝ) / 4000 ≤ (233 : ℝ) / 200).trans he0)
          (he1.trans (by norm_num : (937 : ℝ) / 800 ≤ (4685 : ℝ) / 4000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      ·
        exact lm216b_excluded.{u, v}
          ((by norm_num : (2018 : ℝ) / 4000 ≤ (1009 : ℝ) / 2000).trans hs0)
          (hs1.trans (by norm_num : (20213 : ℝ) / 40000 ≤ (2024 : ℝ) / 4000))
          ((by norm_num : (4685 : ℝ) / 4000 ≤ (937 : ℝ) / 800).trans he0)
          (he1.trans (by norm_num : (471 : ℝ) / 400 ≤ (4710 : ℝ) / 4000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)

private lemma ising_left_c0_rect_excluded_sub11.{u, v} {ds de : ℝ}
    (hs0 : (503 : ℝ) / 1000 ≤ ds) (hs1 : ds ≤ (20213 : ℝ) / 40000)
    (he0 : (471 : ℝ) / 400 ≤ de) (he1 : de ≤ (73 : ℝ) / 50)
    (hM : isingMixedODE.{u, v} 15 (by decide) ds de) : False := by
  rcases le_total ds ((1009 : ℝ) / 2000) with hs1 | hs0
  ·
    rcases le_total ds ((63 : ℝ) / 125) with hs1 | hs0
    ·
      rcases le_total de ((1899 : ℝ) / 1600) with he1 | he0
      ·
        rcases le_total de ((947 : ℝ) / 800) with he1 | he0
        ·
          exact lm207a_excluded.{u, v}
            ((by norm_num : (2012 : ℝ) / 4000 ≤ (503 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (63 : ℝ) / 125 ≤ (2018 : ℝ) / 4000))
            ((by norm_num : (4710 : ℝ) / 4000 ≤ (471 : ℝ) / 400).trans he0)
            (he1.trans (by norm_num : (947 : ℝ) / 800 ≤ (4735 : ℝ) / 4000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm207ba_excluded.{u, v}
            ((by norm_num : (4024 : ℝ) / 8000 ≤ (503 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (63 : ℝ) / 125 ≤ (4036 : ℝ) / 8000))
            ((by norm_num : (9470 : ℝ) / 8000 ≤ (947 : ℝ) / 800).trans he0)
            (he1.trans (by norm_num : (1899 : ℝ) / 1600 ≤ (9495 : ℝ) / 8000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      ·
        rcases le_total ds ((1007 : ℝ) / 2000) with hs1 | hs0
        ·
          rcases le_total de ((119 : ℝ) / 100) with he1 | he0
          ·
            exact lm207bb_excluded.{u, v}
              ((by norm_num : (4024 : ℝ) / 8000 ≤ (503 : ℝ) / 1000).trans hs0)
              (hs1.trans (by norm_num : (1007 : ℝ) / 2000 ≤ (4036 : ℝ) / 8000))
              ((by norm_num : (9495 : ℝ) / 8000 ≤ (1899 : ℝ) / 1600).trans he0)
              (he1.trans (by norm_num : (119 : ℝ) / 100 ≤ (9520 : ℝ) / 8000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          ·
            exact ltS20_excluded.{u, v}
              ((by norm_num : (1006 : ℝ) / 2000 ≤ (503 : ℝ) / 1000).trans hs0)
              hs1
              he0
              hM
        ·
          rcases le_total de ((119 : ℝ) / 100) with he1 | he0
          ·
            exact lm207bb_excluded.{u, v}
              ((by norm_num : (4024 : ℝ) / 8000 ≤ (1007 : ℝ) / 2000).trans hs0)
              (hs1.trans (by norm_num : (63 : ℝ) / 125 ≤ (4036 : ℝ) / 8000))
              ((by norm_num : (9495 : ℝ) / 8000 ≤ (1899 : ℝ) / 1600).trans he0)
              (he1.trans (by norm_num : (119 : ℝ) / 100 ≤ (9520 : ℝ) / 8000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          ·
            exact ltS21_excluded.{u, v}
              hs0
              (hs1.trans (by norm_num : (63 : ℝ) / 125 ≤ (1008 : ℝ) / 2000))
              he0
              hM
    ·
      rcases le_total de ((1899 : ℝ) / 1600) with he1 | he0
      ·
        rcases le_total de ((947 : ℝ) / 800) with he1 | he0
        ·
          exact lm207a_excluded.{u, v}
            ((by norm_num : (2012 : ℝ) / 4000 ≤ (63 : ℝ) / 125).trans hs0)
            (hs1.trans (by norm_num : (1009 : ℝ) / 2000 ≤ (2018 : ℝ) / 4000))
            ((by norm_num : (4710 : ℝ) / 4000 ≤ (471 : ℝ) / 400).trans he0)
            (he1.trans (by norm_num : (947 : ℝ) / 800 ≤ (4735 : ℝ) / 4000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm207ba_excluded.{u, v}
            ((by norm_num : (4024 : ℝ) / 8000 ≤ (63 : ℝ) / 125).trans hs0)
            (hs1.trans (by norm_num : (1009 : ℝ) / 2000 ≤ (4036 : ℝ) / 8000))
            ((by norm_num : (9470 : ℝ) / 8000 ≤ (947 : ℝ) / 800).trans he0)
            (he1.trans (by norm_num : (1899 : ℝ) / 1600 ≤ (9495 : ℝ) / 8000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      ·
        rcases le_total ds ((1261 : ℝ) / 2500) with hs1 | hs0
        ·
          rcases le_total de ((119 : ℝ) / 100) with he1 | he0
          ·
            exact lm207bb_excluded.{u, v}
              ((by norm_num : (4024 : ℝ) / 8000 ≤ (63 : ℝ) / 125).trans hs0)
              (hs1.trans (by norm_num : (1261 : ℝ) / 2500 ≤ (4036 : ℝ) / 8000))
              ((by norm_num : (9495 : ℝ) / 8000 ≤ (1899 : ℝ) / 1600).trans he0)
              (he1.trans (by norm_num : (119 : ℝ) / 100 ≤ (9520 : ℝ) / 8000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          ·
            exact ltS22_excluded.{u, v}
              ((by norm_num : (1260 : ℝ) / 2500 ≤ (63 : ℝ) / 125).trans hs0)
              hs1
              he0
              hM
        ·
          rcases le_total de ((119 : ℝ) / 100) with he1 | he0
          ·
            exact lm207bb_excluded.{u, v}
              ((by norm_num : (4024 : ℝ) / 8000 ≤ (1261 : ℝ) / 2500).trans hs0)
              (hs1.trans (by norm_num : (1009 : ℝ) / 2000 ≤ (4036 : ℝ) / 8000))
              ((by norm_num : (9495 : ℝ) / 8000 ≤ (1899 : ℝ) / 1600).trans he0)
              (he1.trans (by norm_num : (119 : ℝ) / 100 ≤ (9520 : ℝ) / 8000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          ·
            exact ltS23_excluded.{u, v}
              hs0
              (hs1.trans (by norm_num : (1009 : ℝ) / 2000 ≤ (1262 : ℝ) / 2500))
              he0
              hM
  ·
    rcases le_total de ((1899 : ℝ) / 1600) with he1 | he0
    ·
      rcases le_total de ((947 : ℝ) / 800) with he1 | he0
      ·
        exact lm217a_excluded.{u, v}
          ((by norm_num : (2018 : ℝ) / 4000 ≤ (1009 : ℝ) / 2000).trans hs0)
          (hs1.trans (by norm_num : (20213 : ℝ) / 40000 ≤ (2024 : ℝ) / 4000))
          ((by norm_num : (4710 : ℝ) / 4000 ≤ (471 : ℝ) / 400).trans he0)
          (he1.trans (by norm_num : (947 : ℝ) / 800 ≤ (4735 : ℝ) / 4000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      ·
        exact lm217ba_excluded.{u, v}
          ((by norm_num : (4036 : ℝ) / 8000 ≤ (1009 : ℝ) / 2000).trans hs0)
          (hs1.trans (by norm_num : (20213 : ℝ) / 40000 ≤ (4048 : ℝ) / 8000))
          ((by norm_num : (9470 : ℝ) / 8000 ≤ (947 : ℝ) / 800).trans he0)
          (he1.trans (by norm_num : (1899 : ℝ) / 1600 ≤ (9495 : ℝ) / 8000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    ·
      rcases le_total ds ((5051 : ℝ) / 10000) with hs1 | hs0
      ·
        rcases le_total ds ((631 : ℝ) / 1250) with hs1 | hs0
        ·
          rcases le_total de ((119 : ℝ) / 100) with he1 | he0
          ·
            exact lm217bb_excluded.{u, v}
              ((by norm_num : (4036 : ℝ) / 8000 ≤ (1009 : ℝ) / 2000).trans hs0)
              (hs1.trans (by norm_num : (631 : ℝ) / 1250 ≤ (4048 : ℝ) / 8000))
              ((by norm_num : (9495 : ℝ) / 8000 ≤ (1899 : ℝ) / 1600).trans he0)
              (he1.trans (by norm_num : (119 : ℝ) / 100 ≤ (9520 : ℝ) / 8000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          ·
            exact ltS23_excluded.{u, v}
              ((by norm_num : (1261 : ℝ) / 2500 ≤ (1009 : ℝ) / 2000).trans hs0)
              (hs1.trans (by norm_num : (631 : ℝ) / 1250 ≤ (1262 : ℝ) / 2500))
              he0
              hM
        ·
          rcases le_total de ((119 : ℝ) / 100) with he1 | he0
          ·
            exact lm217bb_excluded.{u, v}
              ((by norm_num : (4036 : ℝ) / 8000 ≤ (631 : ℝ) / 1250).trans hs0)
              (hs1.trans (by norm_num : (5051 : ℝ) / 10000 ≤ (4048 : ℝ) / 8000))
              ((by norm_num : (9495 : ℝ) / 8000 ≤ (1899 : ℝ) / 1600).trans he0)
              (he1.trans (by norm_num : (119 : ℝ) / 100 ≤ (9520 : ℝ) / 8000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          ·
            exact ltS24_excluded.{u, v}
              ((by norm_num : (5048 : ℝ) / 10000 ≤ (631 : ℝ) / 1250).trans hs0)
              hs1
              he0
              hM
      ·
        rcases le_total de ((119 : ℝ) / 100) with he1 | he0
        ·
          exact lm217bb_excluded.{u, v}
            ((by norm_num : (4036 : ℝ) / 8000 ≤ (5051 : ℝ) / 10000).trans hs0)
            (hs1.trans (by norm_num : (20213 : ℝ) / 40000 ≤ (4048 : ℝ) / 8000))
            ((by norm_num : (9495 : ℝ) / 8000 ≤ (1899 : ℝ) / 1600).trans he0)
            (he1.trans (by norm_num : (119 : ℝ) / 100 ≤ (9520 : ℝ) / 8000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact ltS25_excluded.{u, v}
            ((by norm_num : (20204 : ℝ) / 40000 ≤ (5051 : ℝ) / 10000).trans hs0)
            hs1
            he0
            hM

private lemma ising_left_c0_rect_excluded_sub12.{u, v} {ds de : ℝ}
    (hs0 : (1 : ℝ) / 2 ≤ ds) (hs1 : ds ≤ (503 : ℝ) / 1000)
    (he0 : (2271 : ℝ) / 2000 ≤ de) (he1 : de ≤ (73 : ℝ) / 50)
    (hM : isingMixedODE.{u, v} 15 (by decide) ds de) : False := by
  rcases le_total ds ((16057 : ℝ) / 32000) with hs1 | hs0
  ·
    exact ising_left_c0_rect_excluded_sub8.{u, v}
      hs0
      hs1
      he0
      he1
      hM
  ·
    exact ising_left_c0_rect_excluded_sub9.{u, v}
      hs0
      hs1
      he0
      he1
      hM

private lemma ising_left_c0_rect_excluded_sub13.{u, v} {ds de : ℝ}
    (hs0 : (503 : ℝ) / 1000 ≤ ds) (hs1 : ds ≤ (253 : ℝ) / 500)
    (he0 : (2271 : ℝ) / 2000 ≤ de) (he1 : de ≤ (73 : ℝ) / 50)
    (hM : isingMixedODE.{u, v} 15 (by decide) ds de) : False := by
  rcases le_total ds ((20213 : ℝ) / 40000) with hs1 | hs0
  ·
    rcases le_total de ((471 : ℝ) / 400) with he1 | he0
    ·
      exact ising_left_c0_rect_excluded_sub10.{u, v}
        hs0
        hs1
        he0
        he1
        hM
    ·
      exact ising_left_c0_rect_excluded_sub11.{u, v}
        hs0
        hs1
        he0
        he1
        hM
  ·
    rcases le_total de ((471 : ℝ) / 400) with he1 | he0
    ·
      rcases le_total de ((233 : ℝ) / 200) with he1 | he0
      ·
        rcases le_total de ((461 : ℝ) / 400) with he1 | he0
        ·
          rcases le_total de ((57 : ℝ) / 50) with he1 | he0
          ·
            exact lm213_excluded.{u, v}
              ((by norm_num : (1009 : ℝ) / 2000 ≤ (20213 : ℝ) / 40000).trans hs0)
              (hs1.trans (by norm_num : (253 : ℝ) / 500 ≤ (1012 : ℝ) / 2000))
              ((by norm_num : (2255 : ℝ) / 2000 ≤ (2271 : ℝ) / 2000).trans he0)
              (he1.trans (by norm_num : (57 : ℝ) / 50 ≤ (2280 : ℝ) / 2000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          ·
            exact lm214_excluded.{u, v}
              ((by norm_num : (1009 : ℝ) / 2000 ≤ (20213 : ℝ) / 40000).trans hs0)
              (hs1.trans (by norm_num : (253 : ℝ) / 500 ≤ (1012 : ℝ) / 2000))
              ((by norm_num : (2280 : ℝ) / 2000 ≤ (57 : ℝ) / 50).trans he0)
              (he1.trans (by norm_num : (461 : ℝ) / 400 ≤ (2305 : ℝ) / 2000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm215_excluded.{u, v}
            ((by norm_num : (1009 : ℝ) / 2000 ≤ (20213 : ℝ) / 40000).trans hs0)
            (hs1.trans (by norm_num : (253 : ℝ) / 500 ≤ (1012 : ℝ) / 2000))
            ((by norm_num : (2305 : ℝ) / 2000 ≤ (461 : ℝ) / 400).trans he0)
            (he1.trans (by norm_num : (233 : ℝ) / 200 ≤ (2330 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      ·
        rcases le_total de ((937 : ℝ) / 800) with he1 | he0
        ·
          exact lm216a_excluded.{u, v}
            ((by norm_num : (2018 : ℝ) / 4000 ≤ (20213 : ℝ) / 40000).trans hs0)
            (hs1.trans (by norm_num : (253 : ℝ) / 500 ≤ (2024 : ℝ) / 4000))
            ((by norm_num : (4660 : ℝ) / 4000 ≤ (233 : ℝ) / 200).trans he0)
            (he1.trans (by norm_num : (937 : ℝ) / 800 ≤ (4685 : ℝ) / 4000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm216b_excluded.{u, v}
            ((by norm_num : (2018 : ℝ) / 4000 ≤ (20213 : ℝ) / 40000).trans hs0)
            (hs1.trans (by norm_num : (253 : ℝ) / 500 ≤ (2024 : ℝ) / 4000))
            ((by norm_num : (4685 : ℝ) / 4000 ≤ (937 : ℝ) / 800).trans he0)
            (he1.trans (by norm_num : (471 : ℝ) / 400 ≤ (4710 : ℝ) / 4000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    ·
      rcases le_total ds ((10117 : ℝ) / 20000) with hs1 | hs0
      ·
        rcases le_total de ((1899 : ℝ) / 1600) with he1 | he0
        ·
          rcases le_total de ((947 : ℝ) / 800) with he1 | he0
          ·
            exact lm217a_excluded.{u, v}
              ((by norm_num : (2018 : ℝ) / 4000 ≤ (20213 : ℝ) / 40000).trans hs0)
              (hs1.trans (by norm_num : (10117 : ℝ) / 20000 ≤ (2024 : ℝ) / 4000))
              ((by norm_num : (4710 : ℝ) / 4000 ≤ (471 : ℝ) / 400).trans he0)
              (he1.trans (by norm_num : (947 : ℝ) / 800 ≤ (4735 : ℝ) / 4000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          ·
            exact lm217ba_excluded.{u, v}
              ((by norm_num : (4036 : ℝ) / 8000 ≤ (20213 : ℝ) / 40000).trans hs0)
              (hs1.trans (by norm_num : (10117 : ℝ) / 20000 ≤ (4048 : ℝ) / 8000))
              ((by norm_num : (9470 : ℝ) / 8000 ≤ (947 : ℝ) / 800).trans he0)
              (he1.trans (by norm_num : (1899 : ℝ) / 1600 ≤ (9495 : ℝ) / 8000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          rcases le_total ds ((5057 : ℝ) / 10000) with hs1 | hs0
          ·
            rcases le_total ds ((10111 : ℝ) / 20000) with hs1 | hs0
            ·
              rcases le_total de ((119 : ℝ) / 100) with he1 | he0
              ·
                exact lm217bb_excluded.{u, v}
                  ((by norm_num : (4036 : ℝ) / 8000 ≤ (20213 : ℝ) / 40000).trans hs0)
                  (hs1.trans (by norm_num : (10111 : ℝ) / 20000 ≤ (4048 : ℝ) / 8000))
                  ((by norm_num : (9495 : ℝ) / 8000 ≤ (1899 : ℝ) / 1600).trans he0)
                  (he1.trans (by norm_num : (119 : ℝ) / 100 ≤ (9520 : ℝ) / 8000))
                  (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
              ·
                exact ltS26_excluded.{u, v}
                  hs0
                  (hs1.trans (by norm_num : (10111 : ℝ) / 20000 ≤ (20222 : ℝ) / 40000))
                  he0
                  hM
            ·
              rcases le_total de ((119 : ℝ) / 100) with he1 | he0
              ·
                exact lm217bb_excluded.{u, v}
                  ((by norm_num : (4036 : ℝ) / 8000 ≤ (10111 : ℝ) / 20000).trans hs0)
                  (hs1.trans (by norm_num : (5057 : ℝ) / 10000 ≤ (4048 : ℝ) / 8000))
                  ((by norm_num : (9495 : ℝ) / 8000 ≤ (1899 : ℝ) / 1600).trans he0)
                  (he1.trans (by norm_num : (119 : ℝ) / 100 ≤ (9520 : ℝ) / 8000))
                  (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
              ·
                exact ltS27_excluded.{u, v}
                  hs0
                  (hs1.trans (by norm_num : (5057 : ℝ) / 10000 ≤ (10114 : ℝ) / 20000))
                  he0
                  hM
          ·
            rcases le_total de ((119 : ℝ) / 100) with he1 | he0
            ·
              exact lm217bb_excluded.{u, v}
                ((by norm_num : (4036 : ℝ) / 8000 ≤ (5057 : ℝ) / 10000).trans hs0)
                (hs1.trans (by norm_num : (10117 : ℝ) / 20000 ≤ (4048 : ℝ) / 8000))
                ((by norm_num : (9495 : ℝ) / 8000 ≤ (1899 : ℝ) / 1600).trans he0)
                (he1.trans (by norm_num : (119 : ℝ) / 100 ≤ (9520 : ℝ) / 8000))
                (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
            ·
              exact ltS28_excluded.{u, v}
                ((by norm_num : (10114 : ℝ) / 20000 ≤ (5057 : ℝ) / 10000).trans hs0)
                hs1
                he0
                hM
      ·
        rcases le_total de ((1899 : ℝ) / 1600) with he1 | he0
        ·
          rcases le_total de ((947 : ℝ) / 800) with he1 | he0
          ·
            exact lm217a_excluded.{u, v}
              ((by norm_num : (2018 : ℝ) / 4000 ≤ (10117 : ℝ) / 20000).trans hs0)
              (hs1.trans (by norm_num : (253 : ℝ) / 500 ≤ (2024 : ℝ) / 4000))
              ((by norm_num : (4710 : ℝ) / 4000 ≤ (471 : ℝ) / 400).trans he0)
              (he1.trans (by norm_num : (947 : ℝ) / 800 ≤ (4735 : ℝ) / 4000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          ·
            exact lm217ba_excluded.{u, v}
              ((by norm_num : (4036 : ℝ) / 8000 ≤ (10117 : ℝ) / 20000).trans hs0)
              (hs1.trans (by norm_num : (253 : ℝ) / 500 ≤ (4048 : ℝ) / 8000))
              ((by norm_num : (9470 : ℝ) / 8000 ≤ (947 : ℝ) / 800).trans he0)
              (he1.trans (by norm_num : (1899 : ℝ) / 1600 ≤ (9495 : ℝ) / 8000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          rcases le_total ds ((25299 : ℝ) / 50000) with hs1 | hs0
          ·
            rcases le_total ds ((25297 : ℝ) / 50000) with hs1 | hs0
            ·
              rcases le_total de ((119 : ℝ) / 100) with he1 | he0
              ·
                exact lm217bb_excluded.{u, v}
                  ((by norm_num : (4036 : ℝ) / 8000 ≤ (10117 : ℝ) / 20000).trans hs0)
                  (hs1.trans (by norm_num : (25297 : ℝ) / 50000 ≤ (4048 : ℝ) / 8000))
                  ((by norm_num : (9495 : ℝ) / 8000 ≤ (1899 : ℝ) / 1600).trans he0)
                  (he1.trans (by norm_num : (119 : ℝ) / 100 ≤ (9520 : ℝ) / 8000))
                  (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
              ·
                exact ltS29_excluded.{u, v}
                  ((by norm_num : (50585 : ℝ) / 100000 ≤ (10117 : ℝ) / 20000).trans hs0)
                  (hs1.trans (by norm_num : (25297 : ℝ) / 50000 ≤ (50594 : ℝ) / 100000))
                  he0
                  hM
            ·
              rcases le_total de ((119 : ℝ) / 100) with he1 | he0
              ·
                exact lm217bb_excluded.{u, v}
                  ((by norm_num : (4036 : ℝ) / 8000 ≤ (25297 : ℝ) / 50000).trans hs0)
                  (hs1.trans (by norm_num : (25299 : ℝ) / 50000 ≤ (4048 : ℝ) / 8000))
                  ((by norm_num : (9495 : ℝ) / 8000 ≤ (1899 : ℝ) / 1600).trans he0)
                  (he1.trans (by norm_num : (119 : ℝ) / 100 ≤ (9520 : ℝ) / 8000))
                  (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
              ·
                exact ltS210a_excluded.{u, v}
                  hs0
                  hs1
                  he0
                  hM
          ·
            rcases le_total de ((119 : ℝ) / 100) with he1 | he0
            ·
              exact lm217bb_excluded.{u, v}
                ((by norm_num : (4036 : ℝ) / 8000 ≤ (25299 : ℝ) / 50000).trans hs0)
                (hs1.trans (by norm_num : (253 : ℝ) / 500 ≤ (4048 : ℝ) / 8000))
                ((by norm_num : (9495 : ℝ) / 8000 ≤ (1899 : ℝ) / 1600).trans he0)
                (he1.trans (by norm_num : (119 : ℝ) / 100 ≤ (9520 : ℝ) / 8000))
                (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
            ·
              exact ltS210b_excluded.{u, v}
                hs0
                (hs1.trans (by norm_num : (253 : ℝ) / 500 ≤ (25300 : ℝ) / 50000))
                he0
                hM

/-- Exact 2D rational tile exclusion of the `left_c0` slab `[1/2, 253/500] × [1/2, 73/50]`
for the `Λ = 15` PDE-route 3D Ising island system. -/
theorem ising_left_c0_rect_excluded.{u, v} :
    SlabExcluded (isingIslandSysPDE (isingMixedODE.{u, v} 15 (by decide)))
      (1 / 2) (253 / 500) (1 / 2) (73 / 50) := by
  intro ds de hs0 hs1 he0 he1 hSys
  have hM := hSys.2.2.2
  rcases le_total de ((2179 : ℝ) / 2000) with he1 | he0
  ·
    rcases le_total de ((71 : ℝ) / 80) with he1 | he0
    ·
      rcases le_total de ((7 : ℝ) / 10) with he1 | he0
      ·
        exact ising_left_c0_rect_excluded_sub0.{u, v}
          hs0
          hs1
          he0
          he1
          hM
      ·
        exact ising_left_c0_rect_excluded_sub1.{u, v}
          hs0
          hs1
          he0
          he1
          hM
    ·
      rcases le_total de ((209 : ℝ) / 200) with he1 | he0
      ·
        exact ising_left_c0_rect_excluded_sub2.{u, v}
          hs0
          hs1
          he0
          he1
          hM
      ·
        exact ising_left_c0_rect_excluded_sub3.{u, v}
          hs0
          hs1
          he0
          he1
          hM
  ·
    rcases le_total de ((2271 : ℝ) / 2000) with he1 | he0
    ·
      rcases le_total de ((2211 : ℝ) / 2000) with he1 | he0
      ·
        rcases le_total ds ((8027 : ℝ) / 16000) with hs1 | hs0
        ·
          exact ising_left_c0_rect_excluded_sub4.{u, v}
            hs0
            hs1
            he0
            he1
            hM
        ·
          exact ising_left_c0_rect_excluded_sub5.{u, v}
            hs0
            hs1
            he0
            he1
            hM
      ·
        rcases le_total ds ((8027 : ℝ) / 16000) with hs1 | hs0
        ·
          exact ising_left_c0_rect_excluded_sub6.{u, v}
            hs0
            hs1
            he0
            he1
            hM
        ·
          exact ising_left_c0_rect_excluded_sub7.{u, v}
            hs0
            hs1
            he0
            he1
            hM
    ·
      rcases le_total ds ((503 : ℝ) / 1000) with hs1 | hs0
      ·
        exact ising_left_c0_rect_excluded_sub12.{u, v}
          hs0
          hs1
          he0
          he1
          hM
      ·
        exact ising_left_c0_rect_excluded_sub13.{u, v}
          hs0
          hs1
          he0
          he1
          hM

private lemma ising_left_c1_lo_rect_excluded_sub0.{u, v} {ds de : ℝ}
    (hs0 : (253 : ℝ) / 500 ≤ ds) (hs1 : ds ≤ (509 : ℝ) / 1000)
    (he0 : (1 : ℝ) / 2 ≤ de) (he1 : de ≤ (4 : ℝ) / 5)
    (hM : isingMixedODE.{u, v} 15 (by decide) ds de) : False := by
  rcases le_total de ((53 : ℝ) / 80) with he1 | he0
  ·
    rcases le_total de ((11 : ℝ) / 20) with he1 | he0
    ·
      rcases le_total de ((413 : ℝ) / 800) with he1 | he0
      ·
        rcases le_total ds ((203 : ℝ) / 400) with hs1 | hs0
        ·
          rcases le_total de ((101 : ℝ) / 200) with he1 | he0
          ·
            exact lm3LoAC0_excluded.{u, v}
              ((by norm_num : (506 : ℝ) / 1000 ≤ (253 : ℝ) / 500).trans hs0)
              (hs1.trans (by norm_num : (203 : ℝ) / 400 ≤ (509 : ℝ) / 1000))
              ((by norm_num : (500 : ℝ) / 1000 ≤ (1 : ℝ) / 2).trans he0)
              (he1.trans (by norm_num : (101 : ℝ) / 200 ≤ (505 : ℝ) / 1000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          ·
            exact lm3LoAS0aaa_excluded.{u, v}
              ((by norm_num : (2024 : ℝ) / 4000 ≤ (253 : ℝ) / 500).trans hs0)
              (hs1.trans (by norm_num : (203 : ℝ) / 400 ≤ (2030 : ℝ) / 4000))
              ((by norm_num : (2020 : ℝ) / 4000 ≤ (101 : ℝ) / 200).trans he0)
              (he1.trans (by norm_num : (413 : ℝ) / 800 ≤ (2065 : ℝ) / 4000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          rcases le_total de ((101 : ℝ) / 200) with he1 | he0
          ·
            exact lm3LoAC0_excluded.{u, v}
              ((by norm_num : (506 : ℝ) / 1000 ≤ (203 : ℝ) / 400).trans hs0)
              hs1
              ((by norm_num : (500 : ℝ) / 1000 ≤ (1 : ℝ) / 2).trans he0)
              (he1.trans (by norm_num : (101 : ℝ) / 200 ≤ (505 : ℝ) / 1000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          ·
            exact lm3LoAS0aba_excluded.{u, v}
              ((by norm_num : (2030 : ℝ) / 4000 ≤ (203 : ℝ) / 400).trans hs0)
              (hs1.trans (by norm_num : (509 : ℝ) / 1000 ≤ (2036 : ℝ) / 4000))
              ((by norm_num : (2020 : ℝ) / 4000 ≤ (101 : ℝ) / 200).trans he0)
              (he1.trans (by norm_num : (413 : ℝ) / 800 ≤ (2065 : ℝ) / 4000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      ·
        rcases le_total ds ((203 : ℝ) / 400) with hs1 | hs0
        ·
          rcases le_total de ((211 : ℝ) / 400) with he1 | he0
          ·
            exact lm3LoAS0aab_excluded.{u, v}
              ((by norm_num : (2024 : ℝ) / 4000 ≤ (253 : ℝ) / 500).trans hs0)
              (hs1.trans (by norm_num : (203 : ℝ) / 400 ≤ (2030 : ℝ) / 4000))
              ((by norm_num : (2065 : ℝ) / 4000 ≤ (413 : ℝ) / 800).trans he0)
              (he1.trans (by norm_num : (211 : ℝ) / 400 ≤ (2110 : ℝ) / 4000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          ·
            exact lm3LoAS0b_excluded.{u, v}
              ((by norm_num : (1012 : ℝ) / 2000 ≤ (253 : ℝ) / 500).trans hs0)
              (hs1.trans (by norm_num : (203 : ℝ) / 400 ≤ (1018 : ℝ) / 2000))
              ((by norm_num : (1055 : ℝ) / 2000 ≤ (211 : ℝ) / 400).trans he0)
              (he1.trans (by norm_num : (11 : ℝ) / 20 ≤ (1100 : ℝ) / 2000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          rcases le_total de ((211 : ℝ) / 400) with he1 | he0
          ·
            exact lm3LoAS0abb_excluded.{u, v}
              ((by norm_num : (2030 : ℝ) / 4000 ≤ (203 : ℝ) / 400).trans hs0)
              (hs1.trans (by norm_num : (509 : ℝ) / 1000 ≤ (2036 : ℝ) / 4000))
              ((by norm_num : (2065 : ℝ) / 4000 ≤ (413 : ℝ) / 800).trans he0)
              (he1.trans (by norm_num : (211 : ℝ) / 400 ≤ (2110 : ℝ) / 4000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          ·
            exact lm3LoAS0b_excluded.{u, v}
              ((by norm_num : (1012 : ℝ) / 2000 ≤ (203 : ℝ) / 400).trans hs0)
              (hs1.trans (by norm_num : (509 : ℝ) / 1000 ≤ (1018 : ℝ) / 2000))
              ((by norm_num : (1055 : ℝ) / 2000 ≤ (211 : ℝ) / 400).trans he0)
              (he1.trans (by norm_num : (11 : ℝ) / 20 ≤ (1100 : ℝ) / 2000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    ·
      rcases le_total de ((5 : ℝ) / 8) with he1 | he0
      ·
        rcases le_total de ((47 : ℝ) / 80) with he1 | he0
        ·
          exact lm3LoAM0a_excluded.{u, v}
            ((by norm_num : (1012 : ℝ) / 2000 ≤ (253 : ℝ) / 500).trans hs0)
            (hs1.trans (by norm_num : (509 : ℝ) / 1000 ≤ (1018 : ℝ) / 2000))
            ((by norm_num : (1100 : ℝ) / 2000 ≤ (11 : ℝ) / 20).trans he0)
            (he1.trans (by norm_num : (47 : ℝ) / 80 ≤ (1175 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm3LoAM0b_excluded.{u, v}
            ((by norm_num : (1012 : ℝ) / 2000 ≤ (253 : ℝ) / 500).trans hs0)
            (hs1.trans (by norm_num : (509 : ℝ) / 1000 ≤ (1018 : ℝ) / 2000))
            ((by norm_num : (1175 : ℝ) / 2000 ≤ (47 : ℝ) / 80).trans he0)
            (he1.trans (by norm_num : (5 : ℝ) / 8 ≤ (1250 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      ·
        exact lm3LoAT0a_excluded.{u, v}
          ((by norm_num : (1012 : ℝ) / 2000 ≤ (253 : ℝ) / 500).trans hs0)
          (hs1.trans (by norm_num : (509 : ℝ) / 1000 ≤ (1018 : ℝ) / 2000))
          ((by norm_num : (1250 : ℝ) / 2000 ≤ (5 : ℝ) / 8).trans he0)
          (he1.trans (by norm_num : (53 : ℝ) / 80 ≤ (1325 : ℝ) / 2000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
  ·
    rcases le_total de ((29 : ℝ) / 40) with he1 | he0
    ·
      rcases le_total de ((221 : ℝ) / 320) with he1 | he0
      ·
        rcases le_total de ((109 : ℝ) / 160) with he1 | he0
        ·
          exact lm3LoAT0ba_excluded.{u, v}
            ((by norm_num : (2024 : ℝ) / 4000 ≤ (253 : ℝ) / 500).trans hs0)
            (hs1.trans (by norm_num : (509 : ℝ) / 1000 ≤ (2036 : ℝ) / 4000))
            ((by norm_num : (2650 : ℝ) / 4000 ≤ (53 : ℝ) / 80).trans he0)
            (he1.trans (by norm_num : (109 : ℝ) / 160 ≤ (2725 : ℝ) / 4000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm3LoAT0bba_excluded.{u, v}
            ((by norm_num : (4048 : ℝ) / 8000 ≤ (253 : ℝ) / 500).trans hs0)
            (hs1.trans (by norm_num : (509 : ℝ) / 1000 ≤ (4072 : ℝ) / 8000))
            ((by norm_num : (5450 : ℝ) / 8000 ≤ (109 : ℝ) / 160).trans he0)
            (he1.trans (by norm_num : (221 : ℝ) / 320 ≤ (5525 : ℝ) / 8000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      ·
        rcases le_total de ((7 : ℝ) / 10) with he1 | he0
        ·
          exact lm3LoAT0bbb_excluded.{u, v}
            ((by norm_num : (4048 : ℝ) / 8000 ≤ (253 : ℝ) / 500).trans hs0)
            (hs1.trans (by norm_num : (509 : ℝ) / 1000 ≤ (4072 : ℝ) / 8000))
            ((by norm_num : (5525 : ℝ) / 8000 ≤ (221 : ℝ) / 320).trans he0)
            (he1.trans (by norm_num : (7 : ℝ) / 10 ≤ (5600 : ℝ) / 8000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm3LoB00a_excluded.{u, v}
            ((by norm_num : (506 : ℝ) / 1000 ≤ (253 : ℝ) / 500).trans hs0)
            hs1
            ((by norm_num : (700 : ℝ) / 1000 ≤ (7 : ℝ) / 10).trans he0)
            (he1.trans (by norm_num : (29 : ℝ) / 40 ≤ (725 : ℝ) / 1000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    ·
      rcases le_total de ((31 : ℝ) / 40) with he1 | he0
      ·
        rcases le_total de ((3 : ℝ) / 4) with he1 | he0
        ·
          exact lm3LoB00b_excluded.{u, v}
            ((by norm_num : (506 : ℝ) / 1000 ≤ (253 : ℝ) / 500).trans hs0)
            hs1
            ((by norm_num : (725 : ℝ) / 1000 ≤ (29 : ℝ) / 40).trans he0)
            (he1.trans (by norm_num : (3 : ℝ) / 4 ≤ (750 : ℝ) / 1000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm3LoB01a_excluded.{u, v}
            ((by norm_num : (506 : ℝ) / 1000 ≤ (253 : ℝ) / 500).trans hs0)
            hs1
            ((by norm_num : (750 : ℝ) / 1000 ≤ (3 : ℝ) / 4).trans he0)
            (he1.trans (by norm_num : (31 : ℝ) / 40 ≤ (775 : ℝ) / 1000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      ·
        exact lm3LoB01b_excluded.{u, v}
          ((by norm_num : (506 : ℝ) / 1000 ≤ (253 : ℝ) / 500).trans hs0)
          hs1
          ((by norm_num : (775 : ℝ) / 1000 ≤ (31 : ℝ) / 40).trans he0)
          (he1.trans (by norm_num : (4 : ℝ) / 5 ≤ (800 : ℝ) / 1000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)

private lemma ising_left_c1_lo_rect_excluded_sub1.{u, v} {ds de : ℝ}
    (hs0 : (253 : ℝ) / 500 ≤ ds) (hs1 : ds ≤ (509 : ℝ) / 1000)
    (he0 : (4 : ℝ) / 5 ≤ de) (he1 : de ≤ (23 : ℝ) / 20)
    (hM : isingMixedODE.{u, v} 15 (by decide) ds de) : False := by
  rcases le_total de ((41 : ℝ) / 40) with he1 | he0
  ·
    rcases le_total de ((9 : ℝ) / 10) with he1 | he0
    ·
      rcases le_total de ((7 : ℝ) / 8) with he1 | he0
      ·
        rcases le_total de ((17 : ℝ) / 20) with he1 | he0
        ·
          exact lm3LoB02_excluded.{u, v}
            ((by norm_num : (506 : ℝ) / 1000 ≤ (253 : ℝ) / 500).trans hs0)
            hs1
            ((by norm_num : (800 : ℝ) / 1000 ≤ (4 : ℝ) / 5).trans he0)
            (he1.trans (by norm_num : (17 : ℝ) / 20 ≤ (850 : ℝ) / 1000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm3LoB03a_excluded.{u, v}
            ((by norm_num : (506 : ℝ) / 1000 ≤ (253 : ℝ) / 500).trans hs0)
            hs1
            ((by norm_num : (850 : ℝ) / 1000 ≤ (17 : ℝ) / 20).trans he0)
            (he1.trans (by norm_num : (7 : ℝ) / 8 ≤ (875 : ℝ) / 1000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      ·
        rcases le_total de ((71 : ℝ) / 80) with he1 | he0
        ·
          exact lm3LoB03ba_excluded.{u, v}
            ((by norm_num : (1012 : ℝ) / 2000 ≤ (253 : ℝ) / 500).trans hs0)
            (hs1.trans (by norm_num : (509 : ℝ) / 1000 ≤ (1018 : ℝ) / 2000))
            ((by norm_num : (1750 : ℝ) / 2000 ≤ (7 : ℝ) / 8).trans he0)
            (he1.trans (by norm_num : (71 : ℝ) / 80 ≤ (1775 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm3LoB03bb_excluded.{u, v}
            ((by norm_num : (1012 : ℝ) / 2000 ≤ (253 : ℝ) / 500).trans hs0)
            (hs1.trans (by norm_num : (509 : ℝ) / 1000 ≤ (1018 : ℝ) / 2000))
            ((by norm_num : (1775 : ℝ) / 2000 ≤ (71 : ℝ) / 80).trans he0)
            (he1.trans (by norm_num : (9 : ℝ) / 10 ≤ (1800 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    ·
      rcases le_total de ((159 : ℝ) / 160) with he1 | he0
      ·
        rcases le_total de ((77 : ℝ) / 80) with he1 | he0
        ·
          exact lm3HiA00_excluded.{u, v}
            ((by norm_num : (1012 : ℝ) / 2000 ≤ (253 : ℝ) / 500).trans hs0)
            (hs1.trans (by norm_num : (509 : ℝ) / 1000 ≤ (1018 : ℝ) / 2000))
            ((by norm_num : (1800 : ℝ) / 2000 ≤ (9 : ℝ) / 10).trans he0)
            (he1.trans (by norm_num : (77 : ℝ) / 80 ≤ (1925 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm3HiA01a_excluded.{u, v}
            ((by norm_num : (2024 : ℝ) / 4000 ≤ (253 : ℝ) / 500).trans hs0)
            (hs1.trans (by norm_num : (509 : ℝ) / 1000 ≤ (2036 : ℝ) / 4000))
            ((by norm_num : (3850 : ℝ) / 4000 ≤ (77 : ℝ) / 80).trans he0)
            (he1.trans (by norm_num : (159 : ℝ) / 160 ≤ (3975 : ℝ) / 4000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      ·
        exact lm3HiA01b_excluded.{u, v}
          ((by norm_num : (2024 : ℝ) / 4000 ≤ (253 : ℝ) / 500).trans hs0)
          (hs1.trans (by norm_num : (509 : ℝ) / 1000 ≤ (2036 : ℝ) / 4000))
          ((by norm_num : (3975 : ℝ) / 4000 ≤ (159 : ℝ) / 160).trans he0)
          (he1.trans (by norm_num : (41 : ℝ) / 40 ≤ (4100 : ℝ) / 4000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
  ·
    rcases le_total de ((179 : ℝ) / 160) with he1 | he0
    ·
      rcases le_total de ((87 : ℝ) / 80) with he1 | he0
      ·
        rcases le_total de ((169 : ℝ) / 160) with he1 | he0
        ·
          exact lm3HiB00a_excluded.{u, v}
            ((by norm_num : (2024 : ℝ) / 4000 ≤ (253 : ℝ) / 500).trans hs0)
            (hs1.trans (by norm_num : (509 : ℝ) / 1000 ≤ (2036 : ℝ) / 4000))
            ((by norm_num : (4100 : ℝ) / 4000 ≤ (41 : ℝ) / 40).trans he0)
            (he1.trans (by norm_num : (169 : ℝ) / 160 ≤ (4225 : ℝ) / 4000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm3HiB00b_excluded.{u, v}
            ((by norm_num : (2024 : ℝ) / 4000 ≤ (253 : ℝ) / 500).trans hs0)
            (hs1.trans (by norm_num : (509 : ℝ) / 1000 ≤ (2036 : ℝ) / 4000))
            ((by norm_num : (4225 : ℝ) / 4000 ≤ (169 : ℝ) / 160).trans he0)
            (he1.trans (by norm_num : (87 : ℝ) / 80 ≤ (4350 : ℝ) / 4000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      ·
        exact lm3HiB01a_excluded.{u, v}
          ((by norm_num : (2024 : ℝ) / 4000 ≤ (253 : ℝ) / 500).trans hs0)
          (hs1.trans (by norm_num : (509 : ℝ) / 1000 ≤ (2036 : ℝ) / 4000))
          ((by norm_num : (4350 : ℝ) / 4000 ≤ (87 : ℝ) / 80).trans he0)
          (he1.trans (by norm_num : (179 : ℝ) / 160 ≤ (4475 : ℝ) / 4000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    ·
      rcases le_total de ((731 : ℝ) / 640) with he1 | he0
      ·
        rcases le_total de ((363 : ℝ) / 320) with he1 | he0
        ·
          exact lm3HiB01ba_excluded.{u, v}
            ((by norm_num : (4048 : ℝ) / 8000 ≤ (253 : ℝ) / 500).trans hs0)
            (hs1.trans (by norm_num : (509 : ℝ) / 1000 ≤ (4072 : ℝ) / 8000))
            ((by norm_num : (8950 : ℝ) / 8000 ≤ (179 : ℝ) / 160).trans he0)
            (he1.trans (by norm_num : (363 : ℝ) / 320 ≤ (9075 : ℝ) / 8000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm3HiB01bba_excluded.{u, v}
            ((by norm_num : (8096 : ℝ) / 16000 ≤ (253 : ℝ) / 500).trans hs0)
            (hs1.trans (by norm_num : (509 : ℝ) / 1000 ≤ (8144 : ℝ) / 16000))
            ((by norm_num : (18150 : ℝ) / 16000 ≤ (363 : ℝ) / 320).trans he0)
            (he1.trans (by norm_num : (731 : ℝ) / 640 ≤ (18275 : ℝ) / 16000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      ·
        rcases le_total ds ((203 : ℝ) / 400) with hs1 | hs0
        ·
          exact lm3HiB01bbba_excluded.{u, v}
            ((by norm_num : (8096 : ℝ) / 16000 ≤ (253 : ℝ) / 500).trans hs0)
            (hs1.trans (by norm_num : (203 : ℝ) / 400 ≤ (8120 : ℝ) / 16000))
            ((by norm_num : (18275 : ℝ) / 16000 ≤ (731 : ℝ) / 640).trans he0)
            (he1.trans (by norm_num : (23 : ℝ) / 20 ≤ (18400 : ℝ) / 16000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm3HiB01bbbb_excluded.{u, v}
            ((by norm_num : (8120 : ℝ) / 16000 ≤ (203 : ℝ) / 400).trans hs0)
            (hs1.trans (by norm_num : (509 : ℝ) / 1000 ≤ (8144 : ℝ) / 16000))
            ((by norm_num : (18275 : ℝ) / 16000 ≤ (731 : ℝ) / 640).trans he0)
            (he1.trans (by norm_num : (23 : ℝ) / 20 ≤ (18400 : ℝ) / 16000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)

/-- Exact 2D rational tile exclusion of the `left_c1_lo` slab `[253/500, 509/1000] × [1/2, 23/20]`
for the `Λ = 15` PDE-route 3D Ising island system. -/
theorem ising_left_c1_lo_rect_excluded.{u, v} :
    SlabExcluded (isingIslandSysPDE (isingMixedODE.{u, v} 15 (by decide)))
      (253 / 500) (509 / 1000) (1 / 2) (23 / 20) := by
  intro ds de hs0 hs1 he0 he1 hSys
  have hM := hSys.2.2.2
  rcases le_total de ((4 : ℝ) / 5) with he1 | he0
  ·
    exact ising_left_c1_lo_rect_excluded_sub0.{u, v}
      hs0
      hs1
      he0
      he1
      hM
  ·
    exact ising_left_c1_lo_rect_excluded_sub1.{u, v}
      hs0
      hs1
      he0
      he1
      hM

/-- Exact 2D rational tile exclusion of the `left_c1_hi` slab
`[253/500, 509/1000] × [127/100, 73/50]`
for the `Λ = 15` PDE-route 3D Ising island system. -/
theorem ising_left_c1_hi_rect_excluded.{u, v} :
    SlabExcluded (isingIslandSysPDE (isingMixedODE.{u, v} 15 (by decide)))
      (253 / 500) (509 / 1000) (127 / 100) (73 / 50) := by
  intro ds de hs0 hs1 he0 he1 hSys
  have hM := hSys.2.2.2
  rcases le_total ds ((1017 : ℝ) / 2000) with hs1 | hs0
  ·
    rcases le_total ds ((203 : ℝ) / 400) with hs1 | hs0
    ·
      exact ltS30_excluded.{u, v}
        ((by norm_num : (1012 : ℝ) / 2000 ≤ (253 : ℝ) / 500).trans hs0)
        (hs1.trans (by norm_num : (203 : ℝ) / 400 ≤ (1015 : ℝ) / 2000))
        he0
        (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    ·
      exact ltS31_excluded.{u, v}
        ((by norm_num : (1015 : ℝ) / 2000 ≤ (203 : ℝ) / 400).trans hs0)
        hs1
        he0
        (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
  ·
    rcases le_total ds ((5089 : ℝ) / 10000) with hs1 | hs0
    ·
      exact ltS32_excluded.{u, v}
        ((by norm_num : (5085 : ℝ) / 10000 ≤ (1017 : ℝ) / 2000).trans hs0)
        hs1
        he0
        (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    ·
      exact ltS33_excluded.{u, v}
        hs0
        (hs1.trans (by norm_num : (509 : ℝ) / 1000 ≤ (5090 : ℝ) / 10000))
        he0
        (isingMixedODE_mono (by decide) (by decide) (by decide) hM)

private lemma ising_left_c2_lo_rect_excluded_sub0.{u, v} {ds de : ℝ}
    (hs0 : (509 : ℝ) / 1000 ≤ ds) (hs1 : ds ≤ (64 : ℝ) / 125)
    (he0 : (1 : ℝ) / 2 ≤ de) (he1 : de ≤ (17 : ℝ) / 20)
    (hM : isingMixedODE.{u, v} 15 (by decide) ds de) : False := by
  rcases le_total de ((47 : ℝ) / 80) with he1 | he0
  ·
    rcases le_total de ((129 : ℝ) / 250) with he1 | he0
    ·
      rcases le_total de ((51 : ℝ) / 100) with he1 | he0
      ·
        rcases le_total ds ((1021 : ℝ) / 2000) with hs1 | hs0
        ·
          rcases le_total de ((101 : ℝ) / 200) with he1 | he0
          ·
            exact lm3LoAC1a_excluded.{u, v}
              ((by norm_num : (1018 : ℝ) / 2000 ≤ (509 : ℝ) / 1000).trans hs0)
              hs1
              ((by norm_num : (1000 : ℝ) / 2000 ≤ (1 : ℝ) / 2).trans he0)
              (he1.trans (by norm_num : (101 : ℝ) / 200 ≤ (1010 : ℝ) / 2000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          ·
            exact lm3LoAS10_excluded.{u, v}
              hs0
              (hs1.trans (by norm_num : (1021 : ℝ) / 2000 ≤ (512 : ℝ) / 1000))
              ((by norm_num : (505 : ℝ) / 1000 ≤ (101 : ℝ) / 200).trans he0)
              (he1.trans (by norm_num : (51 : ℝ) / 100 ≤ (510 : ℝ) / 1000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          rcases le_total de ((101 : ℝ) / 200) with he1 | he0
          ·
            exact lm3LoAC1b_excluded.{u, v}
              hs0
              (hs1.trans (by norm_num : (64 : ℝ) / 125 ≤ (1024 : ℝ) / 2000))
              ((by norm_num : (1000 : ℝ) / 2000 ≤ (1 : ℝ) / 2).trans he0)
              (he1.trans (by norm_num : (101 : ℝ) / 200 ≤ (1010 : ℝ) / 2000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          ·
            exact lm3LoAS10_excluded.{u, v}
              ((by norm_num : (509 : ℝ) / 1000 ≤ (1021 : ℝ) / 2000).trans hs0)
              (hs1.trans (by norm_num : (64 : ℝ) / 125 ≤ (512 : ℝ) / 1000))
              ((by norm_num : (505 : ℝ) / 1000 ≤ (101 : ℝ) / 200).trans he0)
              (he1.trans (by norm_num : (51 : ℝ) / 100 ≤ (510 : ℝ) / 1000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      ·
        rcases le_total de ((513 : ℝ) / 1000) with he1 | he0
        ·
          exact lm3LoAS11_excluded.{u, v}
            hs0
            (hs1.trans (by norm_num : (64 : ℝ) / 125 ≤ (512 : ℝ) / 1000))
            ((by norm_num : (510 : ℝ) / 1000 ≤ (51 : ℝ) / 100).trans he0)
            he1
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm3LoAS12_excluded.{u, v}
            hs0
            (hs1.trans (by norm_num : (64 : ℝ) / 125 ≤ (512 : ℝ) / 1000))
            he0
            (he1.trans (by norm_num : (129 : ℝ) / 250 ≤ (516 : ℝ) / 1000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    ·
      rcases le_total de ((11 : ℝ) / 20) with he1 | he0
      ·
        rcases le_total de ((211 : ℝ) / 400) with he1 | he0
        ·
          exact lm3LoAS13_excluded.{u, v}
            ((by norm_num : (1018 : ℝ) / 2000 ≤ (509 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (64 : ℝ) / 125 ≤ (1024 : ℝ) / 2000))
            ((by norm_num : (1032 : ℝ) / 2000 ≤ (129 : ℝ) / 250).trans he0)
            (he1.trans (by norm_num : (211 : ℝ) / 400 ≤ (1055 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm3LoAS14_excluded.{u, v}
            ((by norm_num : (1018 : ℝ) / 2000 ≤ (509 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (64 : ℝ) / 125 ≤ (1024 : ℝ) / 2000))
            ((by norm_num : (1055 : ℝ) / 2000 ≤ (211 : ℝ) / 400).trans he0)
            (he1.trans (by norm_num : (11 : ℝ) / 20 ≤ (1100 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      ·
        exact lm3LoAM1a_excluded.{u, v}
          ((by norm_num : (1018 : ℝ) / 2000 ≤ (509 : ℝ) / 1000).trans hs0)
          (hs1.trans (by norm_num : (64 : ℝ) / 125 ≤ (1024 : ℝ) / 2000))
          ((by norm_num : (1100 : ℝ) / 2000 ≤ (11 : ℝ) / 20).trans he0)
          (he1.trans (by norm_num : (47 : ℝ) / 80 ≤ (1175 : ℝ) / 2000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
  ·
    rcases le_total de ((7 : ℝ) / 10) with he1 | he0
    ·
      rcases le_total de ((53 : ℝ) / 80) with he1 | he0
      ·
        rcases le_total de ((5 : ℝ) / 8) with he1 | he0
        ·
          exact lm3LoAM1b_excluded.{u, v}
            ((by norm_num : (1018 : ℝ) / 2000 ≤ (509 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (64 : ℝ) / 125 ≤ (1024 : ℝ) / 2000))
            ((by norm_num : (1175 : ℝ) / 2000 ≤ (47 : ℝ) / 80).trans he0)
            (he1.trans (by norm_num : (5 : ℝ) / 8 ≤ (1250 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm3LoAT1a_excluded.{u, v}
            ((by norm_num : (1018 : ℝ) / 2000 ≤ (509 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (64 : ℝ) / 125 ≤ (1024 : ℝ) / 2000))
            ((by norm_num : (1250 : ℝ) / 2000 ≤ (5 : ℝ) / 8).trans he0)
            (he1.trans (by norm_num : (53 : ℝ) / 80 ≤ (1325 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      ·
        rcases le_total de ((109 : ℝ) / 160) with he1 | he0
        ·
          exact lm3LoAT1ba_excluded.{u, v}
            ((by norm_num : (2036 : ℝ) / 4000 ≤ (509 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (64 : ℝ) / 125 ≤ (2048 : ℝ) / 4000))
            ((by norm_num : (2650 : ℝ) / 4000 ≤ (53 : ℝ) / 80).trans he0)
            (he1.trans (by norm_num : (109 : ℝ) / 160 ≤ (2725 : ℝ) / 4000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm3LoAT1bb_excluded.{u, v}
            ((by norm_num : (2036 : ℝ) / 4000 ≤ (509 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (64 : ℝ) / 125 ≤ (2048 : ℝ) / 4000))
            ((by norm_num : (2725 : ℝ) / 4000 ≤ (109 : ℝ) / 160).trans he0)
            (he1.trans (by norm_num : (7 : ℝ) / 10 ≤ (2800 : ℝ) / 4000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    ·
      rcases le_total de ((4 : ℝ) / 5) with he1 | he0
      ·
        rcases le_total de ((3 : ℝ) / 4) with he1 | he0
        ·
          exact lm3LoB10_excluded.{u, v}
            hs0
            (hs1.trans (by norm_num : (64 : ℝ) / 125 ≤ (512 : ℝ) / 1000))
            ((by norm_num : (700 : ℝ) / 1000 ≤ (7 : ℝ) / 10).trans he0)
            (he1.trans (by norm_num : (3 : ℝ) / 4 ≤ (750 : ℝ) / 1000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm3LoB11_excluded.{u, v}
            hs0
            (hs1.trans (by norm_num : (64 : ℝ) / 125 ≤ (512 : ℝ) / 1000))
            ((by norm_num : (750 : ℝ) / 1000 ≤ (3 : ℝ) / 4).trans he0)
            (he1.trans (by norm_num : (4 : ℝ) / 5 ≤ (800 : ℝ) / 1000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      ·
        exact lm3LoB12_excluded.{u, v}
          hs0
          (hs1.trans (by norm_num : (64 : ℝ) / 125 ≤ (512 : ℝ) / 1000))
          ((by norm_num : (800 : ℝ) / 1000 ≤ (4 : ℝ) / 5).trans he0)
          (he1.trans (by norm_num : (17 : ℝ) / 20 ≤ (850 : ℝ) / 1000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)

private lemma ising_left_c2_lo_rect_excluded_sub1.{u, v} {ds de : ℝ}
    (hs0 : (509 : ℝ) / 1000 ≤ ds) (hs1 : ds ≤ (64 : ℝ) / 125)
    (he0 : (17 : ℝ) / 20 ≤ de) (he1 : de ≤ (23 : ℝ) / 20)
    (hM : isingMixedODE.{u, v} 15 (by decide) ds de) : False := by
  rcases le_total de ((323 : ℝ) / 320) with he1 | he0
  ·
    rcases le_total de ((9 : ℝ) / 10) with he1 | he0
    ·
      rcases le_total de ((71 : ℝ) / 80) with he1 | he0
      ·
        rcases le_total de ((7 : ℝ) / 8) with he1 | he0
        ·
          exact lm3LoB13a_excluded.{u, v}
            hs0
            (hs1.trans (by norm_num : (64 : ℝ) / 125 ≤ (512 : ℝ) / 1000))
            ((by norm_num : (850 : ℝ) / 1000 ≤ (17 : ℝ) / 20).trans he0)
            (he1.trans (by norm_num : (7 : ℝ) / 8 ≤ (875 : ℝ) / 1000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm3LoB13ba_excluded.{u, v}
            ((by norm_num : (1018 : ℝ) / 2000 ≤ (509 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (64 : ℝ) / 125 ≤ (1024 : ℝ) / 2000))
            ((by norm_num : (1750 : ℝ) / 2000 ≤ (7 : ℝ) / 8).trans he0)
            (he1.trans (by norm_num : (71 : ℝ) / 80 ≤ (1775 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      ·
        rcases le_total de ((143 : ℝ) / 160) with he1 | he0
        ·
          exact lm3LoB13bba_excluded.{u, v}
            ((by norm_num : (2036 : ℝ) / 4000 ≤ (509 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (64 : ℝ) / 125 ≤ (2048 : ℝ) / 4000))
            ((by norm_num : (3550 : ℝ) / 4000 ≤ (71 : ℝ) / 80).trans he0)
            (he1.trans (by norm_num : (143 : ℝ) / 160 ≤ (3575 : ℝ) / 4000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm3LoB13bbb_excluded.{u, v}
            ((by norm_num : (2036 : ℝ) / 4000 ≤ (509 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (64 : ℝ) / 125 ≤ (2048 : ℝ) / 4000))
            ((by norm_num : (3575 : ℝ) / 4000 ≤ (143 : ℝ) / 160).trans he0)
            (he1.trans (by norm_num : (9 : ℝ) / 10 ≤ (3600 : ℝ) / 4000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    ·
      rcases le_total de ((159 : ℝ) / 160) with he1 | he0
      ·
        rcases le_total de ((77 : ℝ) / 80) with he1 | he0
        ·
          exact lm3HiA10_excluded.{u, v}
            ((by norm_num : (1018 : ℝ) / 2000 ≤ (509 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (64 : ℝ) / 125 ≤ (1024 : ℝ) / 2000))
            ((by norm_num : (1800 : ℝ) / 2000 ≤ (9 : ℝ) / 10).trans he0)
            (he1.trans (by norm_num : (77 : ℝ) / 80 ≤ (1925 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm3HiA11a_excluded.{u, v}
            ((by norm_num : (2036 : ℝ) / 4000 ≤ (509 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (64 : ℝ) / 125 ≤ (2048 : ℝ) / 4000))
            ((by norm_num : (3850 : ℝ) / 4000 ≤ (77 : ℝ) / 80).trans he0)
            (he1.trans (by norm_num : (159 : ℝ) / 160 ≤ (3975 : ℝ) / 4000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      ·
        exact lm3HiA11ba_excluded.{u, v}
          ((by norm_num : (4072 : ℝ) / 8000 ≤ (509 : ℝ) / 1000).trans hs0)
          (hs1.trans (by norm_num : (64 : ℝ) / 125 ≤ (4096 : ℝ) / 8000))
          ((by norm_num : (7950 : ℝ) / 8000 ≤ (159 : ℝ) / 160).trans he0)
          (he1.trans (by norm_num : (323 : ℝ) / 320 ≤ (8075 : ℝ) / 8000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
  ·
    rcases le_total de ((179 : ℝ) / 160) with he1 | he0
    ·
      rcases le_total de ((169 : ℝ) / 160) with he1 | he0
      ·
        rcases le_total de ((41 : ℝ) / 40) with he1 | he0
        ·
          exact lm3HiA11bb_excluded.{u, v}
            ((by norm_num : (4072 : ℝ) / 8000 ≤ (509 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (64 : ℝ) / 125 ≤ (4096 : ℝ) / 8000))
            ((by norm_num : (8075 : ℝ) / 8000 ≤ (323 : ℝ) / 320).trans he0)
            (he1.trans (by norm_num : (41 : ℝ) / 40 ≤ (8200 : ℝ) / 8000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm3HiB10a_excluded.{u, v}
            ((by norm_num : (2036 : ℝ) / 4000 ≤ (509 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (64 : ℝ) / 125 ≤ (2048 : ℝ) / 4000))
            ((by norm_num : (4100 : ℝ) / 4000 ≤ (41 : ℝ) / 40).trans he0)
            (he1.trans (by norm_num : (169 : ℝ) / 160 ≤ (4225 : ℝ) / 4000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      ·
        rcases le_total de ((87 : ℝ) / 80) with he1 | he0
        ·
          exact lm3HiB10b_excluded.{u, v}
            ((by norm_num : (2036 : ℝ) / 4000 ≤ (509 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (64 : ℝ) / 125 ≤ (2048 : ℝ) / 4000))
            ((by norm_num : (4225 : ℝ) / 4000 ≤ (169 : ℝ) / 160).trans he0)
            (he1.trans (by norm_num : (87 : ℝ) / 80 ≤ (4350 : ℝ) / 4000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm3HiB11a_excluded.{u, v}
            ((by norm_num : (2036 : ℝ) / 4000 ≤ (509 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (64 : ℝ) / 125 ≤ (2048 : ℝ) / 4000))
            ((by norm_num : (4350 : ℝ) / 4000 ≤ (87 : ℝ) / 80).trans he0)
            (he1.trans (by norm_num : (179 : ℝ) / 160 ≤ (4475 : ℝ) / 4000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    ·
      rcases le_total de ((731 : ℝ) / 640) with he1 | he0
      ·
        rcases le_total de ((363 : ℝ) / 320) with he1 | he0
        ·
          exact lm3HiB11ba_excluded.{u, v}
            ((by norm_num : (4072 : ℝ) / 8000 ≤ (509 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (64 : ℝ) / 125 ≤ (4096 : ℝ) / 8000))
            ((by norm_num : (8950 : ℝ) / 8000 ≤ (179 : ℝ) / 160).trans he0)
            (he1.trans (by norm_num : (363 : ℝ) / 320 ≤ (9075 : ℝ) / 8000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm3HiB11bba_excluded.{u, v}
            ((by norm_num : (8144 : ℝ) / 16000 ≤ (509 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (64 : ℝ) / 125 ≤ (8192 : ℝ) / 16000))
            ((by norm_num : (18150 : ℝ) / 16000 ≤ (363 : ℝ) / 320).trans he0)
            (he1.trans (by norm_num : (731 : ℝ) / 640 ≤ (18275 : ℝ) / 16000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      ·
        rcases le_total ds ((1021 : ℝ) / 2000) with hs1 | hs0
        ·
          exact lm3HiB11bbba_excluded.{u, v}
            ((by norm_num : (8144 : ℝ) / 16000 ≤ (509 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (1021 : ℝ) / 2000 ≤ (8168 : ℝ) / 16000))
            ((by norm_num : (18275 : ℝ) / 16000 ≤ (731 : ℝ) / 640).trans he0)
            (he1.trans (by norm_num : (23 : ℝ) / 20 ≤ (18400 : ℝ) / 16000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm3HiB11bbbb_excluded.{u, v}
            ((by norm_num : (8168 : ℝ) / 16000 ≤ (1021 : ℝ) / 2000).trans hs0)
            (hs1.trans (by norm_num : (64 : ℝ) / 125 ≤ (8192 : ℝ) / 16000))
            ((by norm_num : (18275 : ℝ) / 16000 ≤ (731 : ℝ) / 640).trans he0)
            (he1.trans (by norm_num : (23 : ℝ) / 20 ≤ (18400 : ℝ) / 16000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)

/-- Exact 2D rational tile exclusion of the `left_c2_lo` slab `[509/1000, 64/125] × [1/2, 23/20]`
for the `Λ = 15` PDE-route 3D Ising island system. -/
theorem ising_left_c2_lo_rect_excluded.{u, v} :
    SlabExcluded (isingIslandSysPDE (isingMixedODE.{u, v} 15 (by decide)))
      (509 / 1000) (64 / 125) (1 / 2) (23 / 20) := by
  intro ds de hs0 hs1 he0 he1 hSys
  have hM := hSys.2.2.2
  rcases le_total de ((17 : ℝ) / 20) with he1 | he0
  ·
    exact ising_left_c2_lo_rect_excluded_sub0.{u, v}
      hs0
      hs1
      he0
      he1
      hM
  ·
    exact ising_left_c2_lo_rect_excluded_sub1.{u, v}
      hs0
      hs1
      he0
      he1
      hM

/-- Exact 2D rational tile exclusion of the `left_c2_hi` slab
`[509/1000, 64/125] × [133/100, 73/50]`
for the `Λ = 15` PDE-route 3D Ising island system. -/
theorem ising_left_c2_hi_rect_excluded.{u, v} :
    SlabExcluded (isingIslandSysPDE (isingMixedODE.{u, v} 15 (by decide)))
      (509 / 1000) (64 / 125) (133 / 100) (73 / 50) := by
  intro ds de hs0 hs1 he0 he1 hSys
  have hM := hSys.2.2.2
  rcases le_total ds ((409 : ℝ) / 800) with hs1 | hs0
  ·
    rcases le_total ds ((1021 : ℝ) / 2000) with hs1 | hs0
    ·
      rcases le_total ds ((2039 : ℝ) / 4000) with hs1 | hs0
      ·
        exact ltS40_excluded.{u, v}
          ((by norm_num : (2036 : ℝ) / 4000 ≤ (509 : ℝ) / 1000).trans hs0)
          hs1
          he0
          hM
      ·
        exact ltS41_excluded.{u, v}
          hs0
          (hs1.trans (by norm_num : (1021 : ℝ) / 2000 ≤ (2042 : ℝ) / 4000))
          he0
          hM
    ·
      exact ltS42_excluded.{u, v}
        ((by norm_num : (2042 : ℝ) / 4000 ≤ (1021 : ℝ) / 2000).trans hs0)
        (hs1.trans (by norm_num : (409 : ℝ) / 800 ≤ (2045 : ℝ) / 4000))
        he0
        hM
  ·
    rcases le_total ds ((10237 : ℝ) / 20000) with hs1 | hs0
    ·
      exact ltS43_excluded.{u, v}
        ((by norm_num : (10225 : ℝ) / 20000 ≤ (409 : ℝ) / 800).trans hs0)
        hs1
        he0
        hM
    ·
      exact ltS44_excluded.{u, v}
        hs0
        (hs1.trans (by norm_num : (64 : ℝ) / 125 ≤ (10240 : ℝ) / 20000))
        he0
        hM

private lemma ising_left_c3_lo_rect_excluded_sub0.{u, v} {ds de : ℝ}
    (hs0 : (64 : ℝ) / 125 ≤ ds) (hs1 : ds ≤ (103 : ℝ) / 200)
    (he0 : (1 : ℝ) / 2 ≤ de) (he1 : de ≤ (11 : ℝ) / 20)
    (hM : isingMixedODE.{u, v} 15 (by decide) ds de) : False := by
  rcases le_total de ((13 : ℝ) / 25) with he1 | he0
  ·
    rcases le_total de ((2041 : ℝ) / 4000) with he1 | he0
    ·
      rcases le_total de ((1017 : ℝ) / 2000) with he1 | he0
      ·
        rcases le_total ds ((1029 : ℝ) / 2000) with hs1 | hs0
        ·
          rcases le_total de ((101 : ℝ) / 200) with he1 | he0
          ·
            exact lm6LoAC0_excluded.{u, v}
              ((by norm_num : (1024 : ℝ) / 2000 ≤ (64 : ℝ) / 125).trans hs0)
              hs1
              ((by norm_num : (1000 : ℝ) / 2000 ≤ (1 : ℝ) / 2).trans he0)
              (he1.trans (by norm_num : (101 : ℝ) / 200 ≤ (1010 : ℝ) / 2000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          ·
            exact lm6LoAS00a_excluded.{u, v}
              ((by norm_num : (1024 : ℝ) / 2000 ≤ (64 : ℝ) / 125).trans hs0)
              hs1
              ((by norm_num : (1010 : ℝ) / 2000 ≤ (101 : ℝ) / 200).trans he0)
              he1
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          rcases le_total de ((101 : ℝ) / 200) with he1 | he0
          ·
            exact lm6LoAC1_excluded.{u, v}
              hs0
              (hs1.trans (by norm_num : (103 : ℝ) / 200 ≤ (1034 : ℝ) / 2000))
              ((by norm_num : (1000 : ℝ) / 2000 ≤ (1 : ℝ) / 2).trans he0)
              (he1.trans (by norm_num : (101 : ℝ) / 200 ≤ (1010 : ℝ) / 2000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          ·
            exact lm6LoAD1_excluded.{u, v}
              hs0
              (hs1.trans (by norm_num : (103 : ℝ) / 200 ≤ (1034 : ℝ) / 2000))
              ((by norm_num : (1010 : ℝ) / 2000 ≤ (101 : ℝ) / 200).trans he0)
              (he1.trans (by norm_num : (1017 : ℝ) / 2000 ≤ (1040 : ℝ) / 2000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      ·
        rcases le_total ds ((1029 : ℝ) / 2000) with hs1 | hs0
        ·
          exact lm6LoAS00ba_excluded.{u, v}
            ((by norm_num : (2048 : ℝ) / 4000 ≤ (64 : ℝ) / 125).trans hs0)
            (hs1.trans (by norm_num : (1029 : ℝ) / 2000 ≤ (2058 : ℝ) / 4000))
            ((by norm_num : (2034 : ℝ) / 4000 ≤ (1017 : ℝ) / 2000).trans he0)
            he1
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm6LoAD1_excluded.{u, v}
            hs0
            (hs1.trans (by norm_num : (103 : ℝ) / 200 ≤ (1034 : ℝ) / 2000))
            ((by norm_num : (1010 : ℝ) / 2000 ≤ (1017 : ℝ) / 2000).trans he0)
            (he1.trans (by norm_num : (2041 : ℝ) / 4000 ≤ (1040 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    ·
      rcases le_total ds ((1029 : ℝ) / 2000) with hs1 | hs0
      ·
        rcases le_total ds ((2053 : ℝ) / 4000) with hs1 | hs0
        ·
          rcases le_total de ((64 : ℝ) / 125) with he1 | he0
          ·
            exact lm6LoAS00bba_excluded.{u, v}
              ((by norm_num : (2048 : ℝ) / 4000 ≤ (64 : ℝ) / 125).trans hs0)
              hs1
              he0
              (he1.trans (by norm_num : (64 : ℝ) / 125 ≤ (2048 : ℝ) / 4000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          ·
            exact lm6LoAD0_excluded.{u, v}
              ((by norm_num : (1024 : ℝ) / 2000 ≤ (64 : ℝ) / 125).trans hs0)
              (hs1.trans (by norm_num : (2053 : ℝ) / 4000 ≤ (1029 : ℝ) / 2000))
              ((by norm_num : (1024 : ℝ) / 2000 ≤ (64 : ℝ) / 125).trans he0)
              (he1.trans (by norm_num : (13 : ℝ) / 25 ≤ (1040 : ℝ) / 2000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          rcases le_total de ((64 : ℝ) / 125) with he1 | he0
          ·
            exact lm6LoAS00bbb_excluded.{u, v}
              hs0
              (hs1.trans (by norm_num : (1029 : ℝ) / 2000 ≤ (2058 : ℝ) / 4000))
              he0
              (he1.trans (by norm_num : (64 : ℝ) / 125 ≤ (2048 : ℝ) / 4000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          ·
            exact lm6LoAD0_excluded.{u, v}
              ((by norm_num : (1024 : ℝ) / 2000 ≤ (2053 : ℝ) / 4000).trans hs0)
              hs1
              ((by norm_num : (1024 : ℝ) / 2000 ≤ (64 : ℝ) / 125).trans he0)
              (he1.trans (by norm_num : (13 : ℝ) / 25 ≤ (1040 : ℝ) / 2000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      ·
        exact lm6LoAD1_excluded.{u, v}
          hs0
          (hs1.trans (by norm_num : (103 : ℝ) / 200 ≤ (1034 : ℝ) / 2000))
          ((by norm_num : (1010 : ℝ) / 2000 ≤ (2041 : ℝ) / 4000).trans he0)
          (he1.trans (by norm_num : (13 : ℝ) / 25 ≤ (1040 : ℝ) / 2000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
  ·
    rcases le_total de ((107 : ℝ) / 200) with he1 | he0
    ·
      rcases le_total ds ((1029 : ℝ) / 2000) with hs1 | hs0
      ·
        rcases le_total ds ((2053 : ℝ) / 4000) with hs1 | hs0
        ·
          rcases le_total de ((211 : ℝ) / 400) with he1 | he0
          ·
            exact lm6LoAL20aa_excluded.{u, v}
              ((by norm_num : (2048 : ℝ) / 4000 ≤ (64 : ℝ) / 125).trans hs0)
              hs1
              ((by norm_num : (2080 : ℝ) / 4000 ≤ (13 : ℝ) / 25).trans he0)
              (he1.trans (by norm_num : (211 : ℝ) / 400 ≤ (2110 : ℝ) / 4000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          ·
            exact lm6LoAL20b_excluded.{u, v}
              ((by norm_num : (1024 : ℝ) / 2000 ≤ (64 : ℝ) / 125).trans hs0)
              (hs1.trans (by norm_num : (2053 : ℝ) / 4000 ≤ (1029 : ℝ) / 2000))
              ((by norm_num : (1055 : ℝ) / 2000 ≤ (211 : ℝ) / 400).trans he0)
              (he1.trans (by norm_num : (107 : ℝ) / 200 ≤ (1070 : ℝ) / 2000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          rcases le_total de ((211 : ℝ) / 400) with he1 | he0
          ·
            exact lm6LoAL20ab_excluded.{u, v}
              hs0
              (hs1.trans (by norm_num : (1029 : ℝ) / 2000 ≤ (2058 : ℝ) / 4000))
              ((by norm_num : (2080 : ℝ) / 4000 ≤ (13 : ℝ) / 25).trans he0)
              (he1.trans (by norm_num : (211 : ℝ) / 400 ≤ (2110 : ℝ) / 4000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          ·
            exact lm6LoAL20b_excluded.{u, v}
              ((by norm_num : (1024 : ℝ) / 2000 ≤ (2053 : ℝ) / 4000).trans hs0)
              hs1
              ((by norm_num : (1055 : ℝ) / 2000 ≤ (211 : ℝ) / 400).trans he0)
              (he1.trans (by norm_num : (107 : ℝ) / 200 ≤ (1070 : ℝ) / 2000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      ·
        exact lm6LoAR20_excluded.{u, v}
          hs0
          (hs1.trans (by norm_num : (103 : ℝ) / 200 ≤ (1034 : ℝ) / 2000))
          ((by norm_num : (1040 : ℝ) / 2000 ≤ (13 : ℝ) / 25).trans he0)
          (he1.trans (by norm_num : (107 : ℝ) / 200 ≤ (1070 : ℝ) / 2000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    ·
      rcases le_total ds ((1029 : ℝ) / 2000) with hs1 | hs0
      ·
        exact lm6LoAL35_excluded.{u, v}
          ((by norm_num : (1024 : ℝ) / 2000 ≤ (64 : ℝ) / 125).trans hs0)
          hs1
          ((by norm_num : (1070 : ℝ) / 2000 ≤ (107 : ℝ) / 200).trans he0)
          (he1.trans (by norm_num : (11 : ℝ) / 20 ≤ (1100 : ℝ) / 2000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      ·
        rcases le_total de ((217 : ℝ) / 400) with he1 | he0
        ·
          exact lm6LoAR35a_excluded.{u, v}
            hs0
            (hs1.trans (by norm_num : (103 : ℝ) / 200 ≤ (1034 : ℝ) / 2000))
            ((by norm_num : (1070 : ℝ) / 2000 ≤ (107 : ℝ) / 200).trans he0)
            (he1.trans (by norm_num : (217 : ℝ) / 400 ≤ (1085 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm6LoAR35b_excluded.{u, v}
            hs0
            (hs1.trans (by norm_num : (103 : ℝ) / 200 ≤ (1034 : ℝ) / 2000))
            ((by norm_num : (1085 : ℝ) / 2000 ≤ (217 : ℝ) / 400).trans he0)
            (he1.trans (by norm_num : (11 : ℝ) / 20 ≤ (1100 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)

private lemma ising_left_c3_lo_rect_excluded_sub1.{u, v} {ds de : ℝ}
    (hs0 : (64 : ℝ) / 125 ≤ ds) (hs1 : ds ≤ (103 : ℝ) / 200)
    (he0 : (11 : ℝ) / 20 ≤ de) (he1 : de ≤ (4 : ℝ) / 5)
    (hM : isingMixedODE.{u, v} 15 (by decide) ds de) : False := by
  rcases le_total de ((5 : ℝ) / 8) with he1 | he0
  ·
    rcases le_total de ((47 : ℝ) / 80) with he1 | he0
    ·
      rcases le_total ds ((1029 : ℝ) / 2000) with hs1 | hs0
      ·
        rcases le_total de ((91 : ℝ) / 160) with he1 | he0
        ·
          exact lm6LoAM0aa_excluded.{u, v}
            ((by norm_num : (2048 : ℝ) / 4000 ≤ (64 : ℝ) / 125).trans hs0)
            (hs1.trans (by norm_num : (1029 : ℝ) / 2000 ≤ (2058 : ℝ) / 4000))
            ((by norm_num : (2200 : ℝ) / 4000 ≤ (11 : ℝ) / 20).trans he0)
            (he1.trans (by norm_num : (91 : ℝ) / 160 ≤ (2275 : ℝ) / 4000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm6LoAM0ab_excluded.{u, v}
            ((by norm_num : (2048 : ℝ) / 4000 ≤ (64 : ℝ) / 125).trans hs0)
            (hs1.trans (by norm_num : (1029 : ℝ) / 2000 ≤ (2058 : ℝ) / 4000))
            ((by norm_num : (2275 : ℝ) / 4000 ≤ (91 : ℝ) / 160).trans he0)
            (he1.trans (by norm_num : (47 : ℝ) / 80 ≤ (2350 : ℝ) / 4000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      ·
        exact lm6LoAM1a_excluded.{u, v}
          hs0
          (hs1.trans (by norm_num : (103 : ℝ) / 200 ≤ (1034 : ℝ) / 2000))
          ((by norm_num : (1100 : ℝ) / 2000 ≤ (11 : ℝ) / 20).trans he0)
          (he1.trans (by norm_num : (47 : ℝ) / 80 ≤ (1175 : ℝ) / 2000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    ·
      rcases le_total ds ((1029 : ℝ) / 2000) with hs1 | hs0
      ·
        rcases le_total de ((97 : ℝ) / 160) with he1 | he0
        ·
          exact lm6LoAM0ba_excluded.{u, v}
            ((by norm_num : (2048 : ℝ) / 4000 ≤ (64 : ℝ) / 125).trans hs0)
            (hs1.trans (by norm_num : (1029 : ℝ) / 2000 ≤ (2058 : ℝ) / 4000))
            ((by norm_num : (2350 : ℝ) / 4000 ≤ (47 : ℝ) / 80).trans he0)
            (he1.trans (by norm_num : (97 : ℝ) / 160 ≤ (2425 : ℝ) / 4000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm6LoAM0bb_excluded.{u, v}
            ((by norm_num : (2048 : ℝ) / 4000 ≤ (64 : ℝ) / 125).trans hs0)
            (hs1.trans (by norm_num : (1029 : ℝ) / 2000 ≤ (2058 : ℝ) / 4000))
            ((by norm_num : (2425 : ℝ) / 4000 ≤ (97 : ℝ) / 160).trans he0)
            (he1.trans (by norm_num : (5 : ℝ) / 8 ≤ (2500 : ℝ) / 4000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      ·
        exact lm6LoAM1b_excluded.{u, v}
          hs0
          (hs1.trans (by norm_num : (103 : ℝ) / 200 ≤ (1034 : ℝ) / 2000))
          ((by norm_num : (1175 : ℝ) / 2000 ≤ (47 : ℝ) / 80).trans he0)
          (he1.trans (by norm_num : (5 : ℝ) / 8 ≤ (1250 : ℝ) / 2000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
  ·
    rcases le_total de ((7 : ℝ) / 10) with he1 | he0
    ·
      rcases le_total ds ((1029 : ℝ) / 2000) with hs1 | hs0
      ·
        rcases le_total de ((27 : ℝ) / 40) with he1 | he0
        ·
          exact lm6LoAT0a_excluded.{u, v}
            ((by norm_num : (1024 : ℝ) / 2000 ≤ (64 : ℝ) / 125).trans hs0)
            hs1
            ((by norm_num : (1250 : ℝ) / 2000 ≤ (5 : ℝ) / 8).trans he0)
            (he1.trans (by norm_num : (27 : ℝ) / 40 ≤ (1350 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm6LoAT0b_excluded.{u, v}
            ((by norm_num : (1024 : ℝ) / 2000 ≤ (64 : ℝ) / 125).trans hs0)
            hs1
            ((by norm_num : (1350 : ℝ) / 2000 ≤ (27 : ℝ) / 40).trans he0)
            (he1.trans (by norm_num : (7 : ℝ) / 10 ≤ (1400 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      ·
        rcases le_total de ((27 : ℝ) / 40) with he1 | he0
        ·
          exact lm6LoAT1a_excluded.{u, v}
            hs0
            (hs1.trans (by norm_num : (103 : ℝ) / 200 ≤ (1034 : ℝ) / 2000))
            ((by norm_num : (1250 : ℝ) / 2000 ≤ (5 : ℝ) / 8).trans he0)
            (he1.trans (by norm_num : (27 : ℝ) / 40 ≤ (1350 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm6LoAT1b_excluded.{u, v}
            hs0
            (hs1.trans (by norm_num : (103 : ℝ) / 200 ≤ (1034 : ℝ) / 2000))
            ((by norm_num : (1350 : ℝ) / 2000 ≤ (27 : ℝ) / 40).trans he0)
            (he1.trans (by norm_num : (7 : ℝ) / 10 ≤ (1400 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    ·
      rcases le_total ds ((1029 : ℝ) / 2000) with hs1 | hs0
      ·
        rcases le_total de ((3 : ℝ) / 4) with he1 | he0
        ·
          exact lm6LoB00_excluded.{u, v}
            ((by norm_num : (1024 : ℝ) / 2000 ≤ (64 : ℝ) / 125).trans hs0)
            hs1
            ((by norm_num : (1400 : ℝ) / 2000 ≤ (7 : ℝ) / 10).trans he0)
            (he1.trans (by norm_num : (3 : ℝ) / 4 ≤ (1500 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm6LoB01_excluded.{u, v}
            ((by norm_num : (1024 : ℝ) / 2000 ≤ (64 : ℝ) / 125).trans hs0)
            hs1
            ((by norm_num : (1500 : ℝ) / 2000 ≤ (3 : ℝ) / 4).trans he0)
            (he1.trans (by norm_num : (4 : ℝ) / 5 ≤ (1600 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      ·
        rcases le_total de ((3 : ℝ) / 4) with he1 | he0
        ·
          exact lm6LoB10_excluded.{u, v}
            hs0
            (hs1.trans (by norm_num : (103 : ℝ) / 200 ≤ (1034 : ℝ) / 2000))
            ((by norm_num : (1400 : ℝ) / 2000 ≤ (7 : ℝ) / 10).trans he0)
            (he1.trans (by norm_num : (3 : ℝ) / 4 ≤ (1500 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm6LoB11_excluded.{u, v}
            hs0
            (hs1.trans (by norm_num : (103 : ℝ) / 200 ≤ (1034 : ℝ) / 2000))
            ((by norm_num : (1500 : ℝ) / 2000 ≤ (3 : ℝ) / 4).trans he0)
            (he1.trans (by norm_num : (4 : ℝ) / 5 ≤ (1600 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)

private lemma ising_left_c3_lo_rect_excluded_sub2.{u, v} {ds de : ℝ}
    (hs0 : (64 : ℝ) / 125 ≤ ds) (hs1 : ds ≤ (103 : ℝ) / 200)
    (he0 : (4 : ℝ) / 5 ≤ de) (he1 : de ≤ (41 : ℝ) / 40)
    (hM : isingMixedODE.{u, v} 15 (by decide) ds de) : False := by
  rcases le_total de ((143 : ℝ) / 160) with he1 | he0
  ·
    rcases le_total de ((7 : ℝ) / 8) with he1 | he0
    ·
      rcases le_total ds ((1029 : ℝ) / 2000) with hs1 | hs0
      ·
        rcases le_total de ((17 : ℝ) / 20) with he1 | he0
        ·
          exact lm6LoB02_excluded.{u, v}
            ((by norm_num : (1024 : ℝ) / 2000 ≤ (64 : ℝ) / 125).trans hs0)
            hs1
            ((by norm_num : (1600 : ℝ) / 2000 ≤ (4 : ℝ) / 5).trans he0)
            (he1.trans (by norm_num : (17 : ℝ) / 20 ≤ (1700 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm6LoB03a_excluded.{u, v}
            ((by norm_num : (1024 : ℝ) / 2000 ≤ (64 : ℝ) / 125).trans hs0)
            hs1
            ((by norm_num : (1700 : ℝ) / 2000 ≤ (17 : ℝ) / 20).trans he0)
            (he1.trans (by norm_num : (7 : ℝ) / 8 ≤ (1750 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      ·
        rcases le_total de ((17 : ℝ) / 20) with he1 | he0
        ·
          exact lm6LoB12_excluded.{u, v}
            hs0
            (hs1.trans (by norm_num : (103 : ℝ) / 200 ≤ (1034 : ℝ) / 2000))
            ((by norm_num : (1600 : ℝ) / 2000 ≤ (4 : ℝ) / 5).trans he0)
            (he1.trans (by norm_num : (17 : ℝ) / 20 ≤ (1700 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm6LoB13a_excluded.{u, v}
            hs0
            (hs1.trans (by norm_num : (103 : ℝ) / 200 ≤ (1034 : ℝ) / 2000))
            ((by norm_num : (1700 : ℝ) / 2000 ≤ (17 : ℝ) / 20).trans he0)
            (he1.trans (by norm_num : (7 : ℝ) / 8 ≤ (1750 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    ·
      rcases le_total ds ((1029 : ℝ) / 2000) with hs1 | hs0
      ·
        rcases le_total de ((71 : ℝ) / 80) with he1 | he0
        ·
          exact lm6LoB03ba_excluded.{u, v}
            ((by norm_num : (1024 : ℝ) / 2000 ≤ (64 : ℝ) / 125).trans hs0)
            hs1
            ((by norm_num : (1750 : ℝ) / 2000 ≤ (7 : ℝ) / 8).trans he0)
            (he1.trans (by norm_num : (71 : ℝ) / 80 ≤ (1775 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm6LoB03bb_excluded.{u, v}
            ((by norm_num : (1024 : ℝ) / 2000 ≤ (64 : ℝ) / 125).trans hs0)
            hs1
            ((by norm_num : (1775 : ℝ) / 2000 ≤ (71 : ℝ) / 80).trans he0)
            (he1.trans (by norm_num : (143 : ℝ) / 160 ≤ (1800 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      ·
        rcases le_total de ((71 : ℝ) / 80) with he1 | he0
        ·
          exact lm6LoB13ba_excluded.{u, v}
            hs0
            (hs1.trans (by norm_num : (103 : ℝ) / 200 ≤ (1034 : ℝ) / 2000))
            ((by norm_num : (1750 : ℝ) / 2000 ≤ (7 : ℝ) / 8).trans he0)
            (he1.trans (by norm_num : (71 : ℝ) / 80 ≤ (1775 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm6LoB13bba_excluded.{u, v}
            ((by norm_num : (2058 : ℝ) / 4000 ≤ (1029 : ℝ) / 2000).trans hs0)
            (hs1.trans (by norm_num : (103 : ℝ) / 200 ≤ (2068 : ℝ) / 4000))
            ((by norm_num : (3550 : ℝ) / 4000 ≤ (71 : ℝ) / 80).trans he0)
            (he1.trans (by norm_num : (143 : ℝ) / 160 ≤ (3575 : ℝ) / 4000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
  ·
    rcases le_total de ((19 : ℝ) / 20) with he1 | he0
    ·
      rcases le_total ds ((1029 : ℝ) / 2000) with hs1 | hs0
      ·
        rcases le_total de ((9 : ℝ) / 10) with he1 | he0
        ·
          exact lm6LoB03bb_excluded.{u, v}
            ((by norm_num : (1024 : ℝ) / 2000 ≤ (64 : ℝ) / 125).trans hs0)
            hs1
            ((by norm_num : (1775 : ℝ) / 2000 ≤ (143 : ℝ) / 160).trans he0)
            (he1.trans (by norm_num : (9 : ℝ) / 10 ≤ (1800 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm6HiA00_excluded.{u, v}
            ((by norm_num : (1024 : ℝ) / 2000 ≤ (64 : ℝ) / 125).trans hs0)
            hs1
            ((by norm_num : (1800 : ℝ) / 2000 ≤ (9 : ℝ) / 10).trans he0)
            (he1.trans (by norm_num : (19 : ℝ) / 20 ≤ (1900 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      ·
        rcases le_total de ((9 : ℝ) / 10) with he1 | he0
        ·
          exact lm6LoB13bbb_excluded.{u, v}
            ((by norm_num : (2058 : ℝ) / 4000 ≤ (1029 : ℝ) / 2000).trans hs0)
            (hs1.trans (by norm_num : (103 : ℝ) / 200 ≤ (2068 : ℝ) / 4000))
            ((by norm_num : (3575 : ℝ) / 4000 ≤ (143 : ℝ) / 160).trans he0)
            (he1.trans (by norm_num : (9 : ℝ) / 10 ≤ (3600 : ℝ) / 4000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm6HiA10_excluded.{u, v}
            hs0
            (hs1.trans (by norm_num : (103 : ℝ) / 200 ≤ (1034 : ℝ) / 2000))
            ((by norm_num : (1800 : ℝ) / 2000 ≤ (9 : ℝ) / 10).trans he0)
            (he1.trans (by norm_num : (19 : ℝ) / 20 ≤ (1900 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    ·
      rcases le_total ds ((1029 : ℝ) / 2000) with hs1 | hs0
      ·
        rcases le_total de ((1 : ℝ) / 1) with he1 | he0
        ·
          exact lm6HiA01_excluded.{u, v}
            ((by norm_num : (1024 : ℝ) / 2000 ≤ (64 : ℝ) / 125).trans hs0)
            hs1
            ((by norm_num : (1900 : ℝ) / 2000 ≤ (19 : ℝ) / 20).trans he0)
            (he1.trans (by norm_num : (1 : ℝ) / 1 ≤ (2000 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm6HiA02a_excluded.{u, v}
            ((by norm_num : (1024 : ℝ) / 2000 ≤ (64 : ℝ) / 125).trans hs0)
            hs1
            ((by norm_num : (2000 : ℝ) / 2000 ≤ (1 : ℝ) / 1).trans he0)
            (he1.trans (by norm_num : (41 : ℝ) / 40 ≤ (2050 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      ·
        rcases le_total de ((1 : ℝ) / 1) with he1 | he0
        ·
          exact lm6HiA11_excluded.{u, v}
            hs0
            (hs1.trans (by norm_num : (103 : ℝ) / 200 ≤ (1034 : ℝ) / 2000))
            ((by norm_num : (1900 : ℝ) / 2000 ≤ (19 : ℝ) / 20).trans he0)
            (he1.trans (by norm_num : (1 : ℝ) / 1 ≤ (2000 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm6HiA12a_excluded.{u, v}
            hs0
            (hs1.trans (by norm_num : (103 : ℝ) / 200 ≤ (1034 : ℝ) / 2000))
            ((by norm_num : (2000 : ℝ) / 2000 ≤ (1 : ℝ) / 1).trans he0)
            (he1.trans (by norm_num : (41 : ℝ) / 40 ≤ (2050 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)

private lemma ising_left_c3_lo_rect_excluded_sub3.{u, v} {ds de : ℝ}
    (hs0 : (64 : ℝ) / 125 ≤ ds) (hs1 : ds ≤ (103 : ℝ) / 200)
    (he0 : (41 : ℝ) / 40 ≤ de) (he1 : de ≤ (6 : ℝ) / 5)
    (hM : isingMixedODE.{u, v} 15 (by decide) ds de) : False := by
  rcases le_total de ((9 : ℝ) / 8) with he1 | he0
  ·
    rcases le_total de ((21 : ℝ) / 20) with he1 | he0
    ·
      rcases le_total ds ((1029 : ℝ) / 2000) with hs1 | hs0
      ·
        exact lm6HiA02b_excluded.{u, v}
          ((by norm_num : (1024 : ℝ) / 2000 ≤ (64 : ℝ) / 125).trans hs0)
          hs1
          ((by norm_num : (2050 : ℝ) / 2000 ≤ (41 : ℝ) / 40).trans he0)
          (he1.trans (by norm_num : (21 : ℝ) / 20 ≤ (2100 : ℝ) / 2000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      ·
        rcases le_total de ((83 : ℝ) / 80) with he1 | he0
        ·
          exact lm6HiA12ba_excluded.{u, v}
            hs0
            (hs1.trans (by norm_num : (103 : ℝ) / 200 ≤ (1034 : ℝ) / 2000))
            ((by norm_num : (2050 : ℝ) / 2000 ≤ (41 : ℝ) / 40).trans he0)
            (he1.trans (by norm_num : (83 : ℝ) / 80 ≤ (2075 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm6HiA12bb_excluded.{u, v}
            hs0
            (hs1.trans (by norm_num : (103 : ℝ) / 200 ≤ (1034 : ℝ) / 2000))
            ((by norm_num : (2075 : ℝ) / 2000 ≤ (83 : ℝ) / 80).trans he0)
            (he1.trans (by norm_num : (21 : ℝ) / 20 ≤ (2100 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    ·
      rcases le_total ds ((1029 : ℝ) / 2000) with hs1 | hs0
      ·
        rcases le_total de ((87 : ℝ) / 80) with he1 | he0
        ·
          exact lm6HiB00_excluded.{u, v}
            ((by norm_num : (1024 : ℝ) / 2000 ≤ (64 : ℝ) / 125).trans hs0)
            hs1
            ((by norm_num : (2100 : ℝ) / 2000 ≤ (21 : ℝ) / 20).trans he0)
            (he1.trans (by norm_num : (87 : ℝ) / 80 ≤ (2175 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm6HiB01_excluded.{u, v}
            ((by norm_num : (1024 : ℝ) / 2000 ≤ (64 : ℝ) / 125).trans hs0)
            hs1
            ((by norm_num : (2175 : ℝ) / 2000 ≤ (87 : ℝ) / 80).trans he0)
            (he1.trans (by norm_num : (9 : ℝ) / 8 ≤ (2250 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      ·
        rcases le_total de ((87 : ℝ) / 80) with he1 | he0
        ·
          exact lm6HiB10_excluded.{u, v}
            hs0
            (hs1.trans (by norm_num : (103 : ℝ) / 200 ≤ (1034 : ℝ) / 2000))
            ((by norm_num : (2100 : ℝ) / 2000 ≤ (21 : ℝ) / 20).trans he0)
            (he1.trans (by norm_num : (87 : ℝ) / 80 ≤ (2175 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm6HiB11_excluded.{u, v}
            hs0
            (hs1.trans (by norm_num : (103 : ℝ) / 200 ≤ (1034 : ℝ) / 2000))
            ((by norm_num : (2175 : ℝ) / 2000 ≤ (87 : ℝ) / 80).trans he0)
            (he1.trans (by norm_num : (9 : ℝ) / 8 ≤ (2250 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
  ·
    rcases le_total de ((189 : ℝ) / 160) with he1 | he0
    ·
      rcases le_total ds ((1029 : ℝ) / 2000) with hs1 | hs0
      ·
        rcases le_total de ((93 : ℝ) / 80) with he1 | he0
        ·
          exact lm6HiB02_excluded.{u, v}
            ((by norm_num : (1024 : ℝ) / 2000 ≤ (64 : ℝ) / 125).trans hs0)
            hs1
            ((by norm_num : (2250 : ℝ) / 2000 ≤ (9 : ℝ) / 8).trans he0)
            (he1.trans (by norm_num : (93 : ℝ) / 80 ≤ (2325 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm6HiB03a_excluded.{u, v}
            ((by norm_num : (2048 : ℝ) / 4000 ≤ (64 : ℝ) / 125).trans hs0)
            (hs1.trans (by norm_num : (1029 : ℝ) / 2000 ≤ (2058 : ℝ) / 4000))
            ((by norm_num : (4650 : ℝ) / 4000 ≤ (93 : ℝ) / 80).trans he0)
            (he1.trans (by norm_num : (189 : ℝ) / 160 ≤ (4725 : ℝ) / 4000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      ·
        rcases le_total de ((93 : ℝ) / 80) with he1 | he0
        ·
          exact lm6HiB12_excluded.{u, v}
            hs0
            (hs1.trans (by norm_num : (103 : ℝ) / 200 ≤ (1034 : ℝ) / 2000))
            ((by norm_num : (2250 : ℝ) / 2000 ≤ (9 : ℝ) / 8).trans he0)
            (he1.trans (by norm_num : (93 : ℝ) / 80 ≤ (2325 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm6HiB13a_excluded.{u, v}
            ((by norm_num : (2058 : ℝ) / 4000 ≤ (1029 : ℝ) / 2000).trans hs0)
            (hs1.trans (by norm_num : (103 : ℝ) / 200 ≤ (2068 : ℝ) / 4000))
            ((by norm_num : (4650 : ℝ) / 4000 ≤ (93 : ℝ) / 80).trans he0)
            (he1.trans (by norm_num : (189 : ℝ) / 160 ≤ (4725 : ℝ) / 4000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    ·
      rcases le_total ds ((1029 : ℝ) / 2000) with hs1 | hs0
      ·
        rcases le_total ds ((2053 : ℝ) / 4000) with hs1 | hs0
        ·
          rcases le_total de ((381 : ℝ) / 320) with he1 | he0
          ·
            exact lm6HiB03ba_excluded.{u, v}
              ((by norm_num : (4096 : ℝ) / 8000 ≤ (64 : ℝ) / 125).trans hs0)
              (hs1.trans (by norm_num : (2053 : ℝ) / 4000 ≤ (4116 : ℝ) / 8000))
              ((by norm_num : (9450 : ℝ) / 8000 ≤ (189 : ℝ) / 160).trans he0)
              (he1.trans (by norm_num : (381 : ℝ) / 320 ≤ (9525 : ℝ) / 8000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          ·
            exact lm6HiB03bba_excluded.{u, v}
              ((by norm_num : (4096 : ℝ) / 8000 ≤ (64 : ℝ) / 125).trans hs0)
              (hs1.trans (by norm_num : (2053 : ℝ) / 4000 ≤ (4106 : ℝ) / 8000))
              ((by norm_num : (9525 : ℝ) / 8000 ≤ (381 : ℝ) / 320).trans he0)
              (he1.trans (by norm_num : (6 : ℝ) / 5 ≤ (9600 : ℝ) / 8000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          rcases le_total de ((381 : ℝ) / 320) with he1 | he0
          ·
            exact lm6HiB03ba_excluded.{u, v}
              ((by norm_num : (4096 : ℝ) / 8000 ≤ (2053 : ℝ) / 4000).trans hs0)
              (hs1.trans (by norm_num : (1029 : ℝ) / 2000 ≤ (4116 : ℝ) / 8000))
              ((by norm_num : (9450 : ℝ) / 8000 ≤ (189 : ℝ) / 160).trans he0)
              (he1.trans (by norm_num : (381 : ℝ) / 320 ≤ (9525 : ℝ) / 8000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          ·
            exact lm6HiB03bbb_excluded.{u, v}
              ((by norm_num : (4106 : ℝ) / 8000 ≤ (2053 : ℝ) / 4000).trans hs0)
              (hs1.trans (by norm_num : (1029 : ℝ) / 2000 ≤ (4116 : ℝ) / 8000))
              ((by norm_num : (9525 : ℝ) / 8000 ≤ (381 : ℝ) / 320).trans he0)
              (he1.trans (by norm_num : (6 : ℝ) / 5 ≤ (9600 : ℝ) / 8000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      ·
        rcases le_total de ((381 : ℝ) / 320) with he1 | he0
        ·
          exact lm6HiB13ba_excluded.{u, v}
            ((by norm_num : (4116 : ℝ) / 8000 ≤ (1029 : ℝ) / 2000).trans hs0)
            (hs1.trans (by norm_num : (103 : ℝ) / 200 ≤ (4136 : ℝ) / 8000))
            ((by norm_num : (9450 : ℝ) / 8000 ≤ (189 : ℝ) / 160).trans he0)
            (he1.trans (by norm_num : (381 : ℝ) / 320 ≤ (9525 : ℝ) / 8000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm6HiB13bba_excluded.{u, v}
            ((by norm_num : (4116 : ℝ) / 8000 ≤ (1029 : ℝ) / 2000).trans hs0)
            (hs1.trans (by norm_num : (103 : ℝ) / 200 ≤ (4126 : ℝ) / 8000))
            ((by norm_num : (9525 : ℝ) / 8000 ≤ (381 : ℝ) / 320).trans he0)
            (he1.trans (by norm_num : (6 : ℝ) / 5 ≤ (9600 : ℝ) / 8000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)

/-- Exact 2D rational tile exclusion of the `left_c3_lo` slab `[64/125, 103/200] × [1/2, 6/5]`
for the `Λ = 15` PDE-route 3D Ising island system. -/
theorem ising_left_c3_lo_rect_excluded.{u, v} :
    SlabExcluded (isingIslandSysPDE (isingMixedODE.{u, v} 15 (by decide)))
      (64 / 125) (103 / 200) (1 / 2) (6 / 5) := by
  intro ds de hs0 hs1 he0 he1 hSys
  have hM := hSys.2.2.2
  rcases le_total de ((4 : ℝ) / 5) with he1 | he0
  ·
    rcases le_total de ((11 : ℝ) / 20) with he1 | he0
    ·
      exact ising_left_c3_lo_rect_excluded_sub0.{u, v}
        hs0
        hs1
        he0
        he1
        hM
    ·
      exact ising_left_c3_lo_rect_excluded_sub1.{u, v}
        hs0
        hs1
        he0
        he1
        hM
  ·
    rcases le_total de ((41 : ℝ) / 40) with he1 | he0
    ·
      exact ising_left_c3_lo_rect_excluded_sub2.{u, v}
        hs0
        hs1
        he0
        he1
        hM
    ·
      exact ising_left_c3_lo_rect_excluded_sub3.{u, v}
        hs0
        hs1
        he0
        he1
        hM

/-- Exact 2D rational tile exclusion of the `left_c3_hi` slab `[64/125, 103/200] × [69/50, 73/50]`
for the `Λ = 15` PDE-route 3D Ising island system. -/
theorem ising_left_c3_hi_rect_excluded.{u, v} :
    SlabExcluded (isingIslandSysPDE (isingMixedODE.{u, v} 15 (by decide)))
      (64 / 125) (103 / 200) (69 / 50) (73 / 50) := by
  intro ds de hs0 hs1 he0 he1 hSys
  have hM := hSys.2.2.2
  rcases le_total ds ((257 : ℝ) / 500) with hs1 | hs0
  ·
    rcases le_total ds ((513 : ℝ) / 1000) with hs1 | hs0
    ·
      rcases le_total ds ((41 : ℝ) / 80) with hs1 | hs0
      ·
        exact ltS50_excluded.{u, v}
          ((by norm_num : (1024 : ℝ) / 2000 ≤ (64 : ℝ) / 125).trans hs0)
          (hs1.trans (by norm_num : (41 : ℝ) / 80 ≤ (1025 : ℝ) / 2000))
          he0
          hM
      ·
        exact ltS51_excluded.{u, v}
          ((by norm_num : (1025 : ℝ) / 2000 ≤ (41 : ℝ) / 80).trans hs0)
          (hs1.trans (by norm_num : (513 : ℝ) / 1000 ≤ (1026 : ℝ) / 2000))
          he0
          hM
    ·
      rcases le_total ds ((1027 : ℝ) / 2000) with hs1 | hs0
      ·
        exact ltS52_excluded.{u, v}
          ((by norm_num : (1026 : ℝ) / 2000 ≤ (513 : ℝ) / 1000).trans hs0)
          hs1
          he0
          hM
      ·
        exact ltS53_excluded.{u, v}
          hs0
          (hs1.trans (by norm_num : (257 : ℝ) / 500 ≤ (1028 : ℝ) / 2000))
          he0
          hM
  ·
    rcases le_total ds ((10297 : ℝ) / 20000) with hs1 | hs0
    ·
      rcases le_total ds ((1029 : ℝ) / 2000) with hs1 | hs0
      ·
        exact ltS54_excluded.{u, v}
          ((by norm_num : (1028 : ℝ) / 2000 ≤ (257 : ℝ) / 500).trans hs0)
          hs1
          he0
          hM
      ·
        exact ltS55_excluded.{u, v}
          ((by norm_num : (10290 : ℝ) / 20000 ≤ (1029 : ℝ) / 2000).trans hs0)
          hs1
          he0
          hM
    ·
      exact ltS56_excluded.{u, v}
        hs0
        (hs1.trans (by norm_num : (103 : ℝ) / 200 ≤ (10300 : ℝ) / 20000))
        he0
        hM

private lemma ising_left_c4_lo_rect_excluded_sub0.{u, v} {ds de : ℝ}
    (hs0 : (103 : ℝ) / 200 ≤ ds) (hs1 : ds ≤ (517 : ℝ) / 1000)
    (he0 : (1 : ℝ) / 2 ≤ de) (he1 : de ≤ (143 : ℝ) / 160)
    (hM : isingMixedODE.{u, v} 15 (by decide) ds de) : False := by
  rcases le_total de ((27 : ℝ) / 40) with he1 | he0
  ·
    rcases le_total de ((217 : ℝ) / 400) with he1 | he0
    ·
      rcases le_total de ((13 : ℝ) / 25) with he1 | he0
      ·
        rcases le_total de ((101 : ℝ) / 200) with he1 | he0
        ·
          exact lm6LoAC1_excluded.{u, v}
            ((by norm_num : (1029 : ℝ) / 2000 ≤ (103 : ℝ) / 200).trans hs0)
            (hs1.trans (by norm_num : (517 : ℝ) / 1000 ≤ (1034 : ℝ) / 2000))
            ((by norm_num : (1000 : ℝ) / 2000 ≤ (1 : ℝ) / 2).trans he0)
            (he1.trans (by norm_num : (101 : ℝ) / 200 ≤ (1010 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm6LoAD1_excluded.{u, v}
            ((by norm_num : (1029 : ℝ) / 2000 ≤ (103 : ℝ) / 200).trans hs0)
            (hs1.trans (by norm_num : (517 : ℝ) / 1000 ≤ (1034 : ℝ) / 2000))
            ((by norm_num : (1010 : ℝ) / 2000 ≤ (101 : ℝ) / 200).trans he0)
            (he1.trans (by norm_num : (13 : ℝ) / 25 ≤ (1040 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      ·
        rcases le_total de ((107 : ℝ) / 200) with he1 | he0
        ·
          exact lm6LoAR20_excluded.{u, v}
            ((by norm_num : (1029 : ℝ) / 2000 ≤ (103 : ℝ) / 200).trans hs0)
            (hs1.trans (by norm_num : (517 : ℝ) / 1000 ≤ (1034 : ℝ) / 2000))
            ((by norm_num : (1040 : ℝ) / 2000 ≤ (13 : ℝ) / 25).trans he0)
            (he1.trans (by norm_num : (107 : ℝ) / 200 ≤ (1070 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm6LoAR35a_excluded.{u, v}
            ((by norm_num : (1029 : ℝ) / 2000 ≤ (103 : ℝ) / 200).trans hs0)
            (hs1.trans (by norm_num : (517 : ℝ) / 1000 ≤ (1034 : ℝ) / 2000))
            ((by norm_num : (1070 : ℝ) / 2000 ≤ (107 : ℝ) / 200).trans he0)
            (he1.trans (by norm_num : (217 : ℝ) / 400 ≤ (1085 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    ·
      rcases le_total de ((47 : ℝ) / 80) with he1 | he0
      ·
        rcases le_total de ((11 : ℝ) / 20) with he1 | he0
        ·
          exact lm6LoAR35b_excluded.{u, v}
            ((by norm_num : (1029 : ℝ) / 2000 ≤ (103 : ℝ) / 200).trans hs0)
            (hs1.trans (by norm_num : (517 : ℝ) / 1000 ≤ (1034 : ℝ) / 2000))
            ((by norm_num : (1085 : ℝ) / 2000 ≤ (217 : ℝ) / 400).trans he0)
            (he1.trans (by norm_num : (11 : ℝ) / 20 ≤ (1100 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm6LoAM1a_excluded.{u, v}
            ((by norm_num : (1029 : ℝ) / 2000 ≤ (103 : ℝ) / 200).trans hs0)
            (hs1.trans (by norm_num : (517 : ℝ) / 1000 ≤ (1034 : ℝ) / 2000))
            ((by norm_num : (1100 : ℝ) / 2000 ≤ (11 : ℝ) / 20).trans he0)
            (he1.trans (by norm_num : (47 : ℝ) / 80 ≤ (1175 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      ·
        rcases le_total de ((5 : ℝ) / 8) with he1 | he0
        ·
          exact lm6LoAM1b_excluded.{u, v}
            ((by norm_num : (1029 : ℝ) / 2000 ≤ (103 : ℝ) / 200).trans hs0)
            (hs1.trans (by norm_num : (517 : ℝ) / 1000 ≤ (1034 : ℝ) / 2000))
            ((by norm_num : (1175 : ℝ) / 2000 ≤ (47 : ℝ) / 80).trans he0)
            (he1.trans (by norm_num : (5 : ℝ) / 8 ≤ (1250 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm6LoAT1a_excluded.{u, v}
            ((by norm_num : (1029 : ℝ) / 2000 ≤ (103 : ℝ) / 200).trans hs0)
            (hs1.trans (by norm_num : (517 : ℝ) / 1000 ≤ (1034 : ℝ) / 2000))
            ((by norm_num : (1250 : ℝ) / 2000 ≤ (5 : ℝ) / 8).trans he0)
            (he1.trans (by norm_num : (27 : ℝ) / 40 ≤ (1350 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
  ·
    rcases le_total de ((17 : ℝ) / 20) with he1 | he0
    ·
      rcases le_total de ((3 : ℝ) / 4) with he1 | he0
      ·
        rcases le_total de ((7 : ℝ) / 10) with he1 | he0
        ·
          exact lm6LoAT1b_excluded.{u, v}
            ((by norm_num : (1029 : ℝ) / 2000 ≤ (103 : ℝ) / 200).trans hs0)
            (hs1.trans (by norm_num : (517 : ℝ) / 1000 ≤ (1034 : ℝ) / 2000))
            ((by norm_num : (1350 : ℝ) / 2000 ≤ (27 : ℝ) / 40).trans he0)
            (he1.trans (by norm_num : (7 : ℝ) / 10 ≤ (1400 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm6LoB10_excluded.{u, v}
            ((by norm_num : (1029 : ℝ) / 2000 ≤ (103 : ℝ) / 200).trans hs0)
            (hs1.trans (by norm_num : (517 : ℝ) / 1000 ≤ (1034 : ℝ) / 2000))
            ((by norm_num : (1400 : ℝ) / 2000 ≤ (7 : ℝ) / 10).trans he0)
            (he1.trans (by norm_num : (3 : ℝ) / 4 ≤ (1500 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      ·
        rcases le_total de ((4 : ℝ) / 5) with he1 | he0
        ·
          exact lm6LoB11_excluded.{u, v}
            ((by norm_num : (1029 : ℝ) / 2000 ≤ (103 : ℝ) / 200).trans hs0)
            (hs1.trans (by norm_num : (517 : ℝ) / 1000 ≤ (1034 : ℝ) / 2000))
            ((by norm_num : (1500 : ℝ) / 2000 ≤ (3 : ℝ) / 4).trans he0)
            (he1.trans (by norm_num : (4 : ℝ) / 5 ≤ (1600 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm6LoB12_excluded.{u, v}
            ((by norm_num : (1029 : ℝ) / 2000 ≤ (103 : ℝ) / 200).trans hs0)
            (hs1.trans (by norm_num : (517 : ℝ) / 1000 ≤ (1034 : ℝ) / 2000))
            ((by norm_num : (1600 : ℝ) / 2000 ≤ (4 : ℝ) / 5).trans he0)
            (he1.trans (by norm_num : (17 : ℝ) / 20 ≤ (1700 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    ·
      rcases le_total de ((71 : ℝ) / 80) with he1 | he0
      ·
        rcases le_total de ((7 : ℝ) / 8) with he1 | he0
        ·
          exact lm6LoB13a_excluded.{u, v}
            ((by norm_num : (1029 : ℝ) / 2000 ≤ (103 : ℝ) / 200).trans hs0)
            (hs1.trans (by norm_num : (517 : ℝ) / 1000 ≤ (1034 : ℝ) / 2000))
            ((by norm_num : (1700 : ℝ) / 2000 ≤ (17 : ℝ) / 20).trans he0)
            (he1.trans (by norm_num : (7 : ℝ) / 8 ≤ (1750 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm6LoB13ba_excluded.{u, v}
            ((by norm_num : (1029 : ℝ) / 2000 ≤ (103 : ℝ) / 200).trans hs0)
            (hs1.trans (by norm_num : (517 : ℝ) / 1000 ≤ (1034 : ℝ) / 2000))
            ((by norm_num : (1750 : ℝ) / 2000 ≤ (7 : ℝ) / 8).trans he0)
            (he1.trans (by norm_num : (71 : ℝ) / 80 ≤ (1775 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      ·
        exact lm6LoB13bba_excluded.{u, v}
          ((by norm_num : (2058 : ℝ) / 4000 ≤ (103 : ℝ) / 200).trans hs0)
          (hs1.trans (by norm_num : (517 : ℝ) / 1000 ≤ (2068 : ℝ) / 4000))
          ((by norm_num : (3550 : ℝ) / 4000 ≤ (71 : ℝ) / 80).trans he0)
          (he1.trans (by norm_num : (143 : ℝ) / 160 ≤ (3575 : ℝ) / 4000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)

private lemma ising_left_c4_lo_rect_excluded_sub1.{u, v} {ds de : ℝ}
    (hs0 : (103 : ℝ) / 200 ≤ ds) (hs1 : ds ≤ (517 : ℝ) / 1000)
    (he0 : (143 : ℝ) / 160 ≤ de) (he1 : de ≤ (6 : ℝ) / 5)
    (hM : isingMixedODE.{u, v} 15 (by decide) ds de) : False := by
  rcases le_total de ((87 : ℝ) / 80) with he1 | he0
  ·
    rcases le_total de ((41 : ℝ) / 40) with he1 | he0
    ·
      rcases le_total de ((19 : ℝ) / 20) with he1 | he0
      ·
        rcases le_total de ((9 : ℝ) / 10) with he1 | he0
        ·
          exact lm6LoB13bbb_excluded.{u, v}
            ((by norm_num : (2058 : ℝ) / 4000 ≤ (103 : ℝ) / 200).trans hs0)
            (hs1.trans (by norm_num : (517 : ℝ) / 1000 ≤ (2068 : ℝ) / 4000))
            ((by norm_num : (3575 : ℝ) / 4000 ≤ (143 : ℝ) / 160).trans he0)
            (he1.trans (by norm_num : (9 : ℝ) / 10 ≤ (3600 : ℝ) / 4000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm6HiA10_excluded.{u, v}
            ((by norm_num : (1029 : ℝ) / 2000 ≤ (103 : ℝ) / 200).trans hs0)
            (hs1.trans (by norm_num : (517 : ℝ) / 1000 ≤ (1034 : ℝ) / 2000))
            ((by norm_num : (1800 : ℝ) / 2000 ≤ (9 : ℝ) / 10).trans he0)
            (he1.trans (by norm_num : (19 : ℝ) / 20 ≤ (1900 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      ·
        rcases le_total de ((1 : ℝ) / 1) with he1 | he0
        ·
          exact lm6HiA11_excluded.{u, v}
            ((by norm_num : (1029 : ℝ) / 2000 ≤ (103 : ℝ) / 200).trans hs0)
            (hs1.trans (by norm_num : (517 : ℝ) / 1000 ≤ (1034 : ℝ) / 2000))
            ((by norm_num : (1900 : ℝ) / 2000 ≤ (19 : ℝ) / 20).trans he0)
            (he1.trans (by norm_num : (1 : ℝ) / 1 ≤ (2000 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm6HiA12a_excluded.{u, v}
            ((by norm_num : (1029 : ℝ) / 2000 ≤ (103 : ℝ) / 200).trans hs0)
            (hs1.trans (by norm_num : (517 : ℝ) / 1000 ≤ (1034 : ℝ) / 2000))
            ((by norm_num : (2000 : ℝ) / 2000 ≤ (1 : ℝ) / 1).trans he0)
            (he1.trans (by norm_num : (41 : ℝ) / 40 ≤ (2050 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    ·
      rcases le_total de ((21 : ℝ) / 20) with he1 | he0
      ·
        rcases le_total de ((83 : ℝ) / 80) with he1 | he0
        ·
          exact lm6HiA12ba_excluded.{u, v}
            ((by norm_num : (1029 : ℝ) / 2000 ≤ (103 : ℝ) / 200).trans hs0)
            (hs1.trans (by norm_num : (517 : ℝ) / 1000 ≤ (1034 : ℝ) / 2000))
            ((by norm_num : (2050 : ℝ) / 2000 ≤ (41 : ℝ) / 40).trans he0)
            (he1.trans (by norm_num : (83 : ℝ) / 80 ≤ (2075 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm6HiA12bb_excluded.{u, v}
            ((by norm_num : (1029 : ℝ) / 2000 ≤ (103 : ℝ) / 200).trans hs0)
            (hs1.trans (by norm_num : (517 : ℝ) / 1000 ≤ (1034 : ℝ) / 2000))
            ((by norm_num : (2075 : ℝ) / 2000 ≤ (83 : ℝ) / 80).trans he0)
            (he1.trans (by norm_num : (21 : ℝ) / 20 ≤ (2100 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      ·
        exact lm6HiB10_excluded.{u, v}
          ((by norm_num : (1029 : ℝ) / 2000 ≤ (103 : ℝ) / 200).trans hs0)
          (hs1.trans (by norm_num : (517 : ℝ) / 1000 ≤ (1034 : ℝ) / 2000))
          ((by norm_num : (2100 : ℝ) / 2000 ≤ (21 : ℝ) / 20).trans he0)
          (he1.trans (by norm_num : (87 : ℝ) / 80 ≤ (2175 : ℝ) / 2000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
  ·
    rcases le_total de ((381 : ℝ) / 320) with he1 | he0
    ·
      rcases le_total de ((93 : ℝ) / 80) with he1 | he0
      ·
        rcases le_total de ((9 : ℝ) / 8) with he1 | he0
        ·
          exact lm6HiB11_excluded.{u, v}
            ((by norm_num : (1029 : ℝ) / 2000 ≤ (103 : ℝ) / 200).trans hs0)
            (hs1.trans (by norm_num : (517 : ℝ) / 1000 ≤ (1034 : ℝ) / 2000))
            ((by norm_num : (2175 : ℝ) / 2000 ≤ (87 : ℝ) / 80).trans he0)
            (he1.trans (by norm_num : (9 : ℝ) / 8 ≤ (2250 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm6HiB12_excluded.{u, v}
            ((by norm_num : (1029 : ℝ) / 2000 ≤ (103 : ℝ) / 200).trans hs0)
            (hs1.trans (by norm_num : (517 : ℝ) / 1000 ≤ (1034 : ℝ) / 2000))
            ((by norm_num : (2250 : ℝ) / 2000 ≤ (9 : ℝ) / 8).trans he0)
            (he1.trans (by norm_num : (93 : ℝ) / 80 ≤ (2325 : ℝ) / 2000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      ·
        rcases le_total de ((189 : ℝ) / 160) with he1 | he0
        ·
          exact lm6HiB13a_excluded.{u, v}
            ((by norm_num : (2058 : ℝ) / 4000 ≤ (103 : ℝ) / 200).trans hs0)
            (hs1.trans (by norm_num : (517 : ℝ) / 1000 ≤ (2068 : ℝ) / 4000))
            ((by norm_num : (4650 : ℝ) / 4000 ≤ (93 : ℝ) / 80).trans he0)
            (he1.trans (by norm_num : (189 : ℝ) / 160 ≤ (4725 : ℝ) / 4000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm6HiB13ba_excluded.{u, v}
            ((by norm_num : (4116 : ℝ) / 8000 ≤ (103 : ℝ) / 200).trans hs0)
            (hs1.trans (by norm_num : (517 : ℝ) / 1000 ≤ (4136 : ℝ) / 8000))
            ((by norm_num : (9450 : ℝ) / 8000 ≤ (189 : ℝ) / 160).trans he0)
            (he1.trans (by norm_num : (381 : ℝ) / 320 ≤ (9525 : ℝ) / 8000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    ·
      rcases le_total ds ((4131 : ℝ) / 8000) with hs1 | hs0
      ·
        rcases le_total de ((1533 : ℝ) / 1280) with he1 | he0
        ·
          rcases le_total ds ((2063 : ℝ) / 4000) with hs1 | hs0
          ·
            exact lm6HiB13bba_excluded.{u, v}
              ((by norm_num : (4116 : ℝ) / 8000 ≤ (103 : ℝ) / 200).trans hs0)
              (hs1.trans (by norm_num : (2063 : ℝ) / 4000 ≤ (4126 : ℝ) / 8000))
              ((by norm_num : (9525 : ℝ) / 8000 ≤ (381 : ℝ) / 320).trans he0)
              (he1.trans (by norm_num : (1533 : ℝ) / 1280 ≤ (9600 : ℝ) / 8000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          ·
            rcases le_total de ((153 : ℝ) / 128) with he1 | he0
            ·
              exact lm6HiB13bbba_excluded.{u, v}
                ((by norm_num : (8252 : ℝ) / 16000 ≤ (2063 : ℝ) / 4000).trans hs0)
                (hs1.trans (by norm_num : (4131 : ℝ) / 8000 ≤ (8272 : ℝ) / 16000))
                ((by norm_num : (19050 : ℝ) / 16000 ≤ (381 : ℝ) / 320).trans he0)
                (he1.trans (by norm_num : (153 : ℝ) / 128 ≤ (19125 : ℝ) / 16000))
                (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
            ·
              exact lm6HiB13bbbba_excluded.{u, v}
                ((by norm_num : (16504 : ℝ) / 32000 ≤ (2063 : ℝ) / 4000).trans hs0)
                (hs1.trans (by norm_num : (4131 : ℝ) / 8000 ≤ (16544 : ℝ) / 32000))
                ((by norm_num : (38250 : ℝ) / 32000 ≤ (153 : ℝ) / 128).trans he0)
                (he1.trans (by norm_num : (1533 : ℝ) / 1280 ≤ (38325 : ℝ) / 32000))
                (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          rcases le_total ds ((2063 : ℝ) / 4000) with hs1 | hs0
          ·
            exact lm6HiB13bba_excluded.{u, v}
              ((by norm_num : (4116 : ℝ) / 8000 ≤ (103 : ℝ) / 200).trans hs0)
              (hs1.trans (by norm_num : (2063 : ℝ) / 4000 ≤ (4126 : ℝ) / 8000))
              ((by norm_num : (9525 : ℝ) / 8000 ≤ (1533 : ℝ) / 1280).trans he0)
              (he1.trans (by norm_num : (6 : ℝ) / 5 ≤ (9600 : ℝ) / 8000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          ·
            exact lm6HiB13c0_excluded.{u, v}
              ((by norm_num : (16504 : ℝ) / 32000 ≤ (2063 : ℝ) / 4000).trans hs0)
              (hs1.trans (by norm_num : (4131 : ℝ) / 8000 ≤ (16524 : ℝ) / 32000))
              ((by norm_num : (38325 : ℝ) / 32000 ≤ (1533 : ℝ) / 1280).trans he0)
              (he1.trans (by norm_num : (6 : ℝ) / 5 ≤ (38400 : ℝ) / 32000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      ·
        rcases le_total de ((1533 : ℝ) / 1280) with he1 | he0
        ·
          rcases le_total de ((153 : ℝ) / 128) with he1 | he0
          ·
            exact lm6HiB13bbba_excluded.{u, v}
              ((by norm_num : (8252 : ℝ) / 16000 ≤ (4131 : ℝ) / 8000).trans hs0)
              (hs1.trans (by norm_num : (517 : ℝ) / 1000 ≤ (8272 : ℝ) / 16000))
              ((by norm_num : (19050 : ℝ) / 16000 ≤ (381 : ℝ) / 320).trans he0)
              (he1.trans (by norm_num : (153 : ℝ) / 128 ≤ (19125 : ℝ) / 16000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          ·
            exact lm6HiB13bbbba_excluded.{u, v}
              ((by norm_num : (16504 : ℝ) / 32000 ≤ (4131 : ℝ) / 8000).trans hs0)
              (hs1.trans (by norm_num : (517 : ℝ) / 1000 ≤ (16544 : ℝ) / 32000))
              ((by norm_num : (38250 : ℝ) / 32000 ≤ (153 : ℝ) / 128).trans he0)
              (he1.trans (by norm_num : (1533 : ℝ) / 1280 ≤ (38325 : ℝ) / 32000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        ·
          exact lm6HiB13c1_excluded.{u, v}
            ((by norm_num : (16524 : ℝ) / 32000 ≤ (4131 : ℝ) / 8000).trans hs0)
            (hs1.trans (by norm_num : (517 : ℝ) / 1000 ≤ (16544 : ℝ) / 32000))
            ((by norm_num : (38325 : ℝ) / 32000 ≤ (1533 : ℝ) / 1280).trans he0)
            (he1.trans (by norm_num : (6 : ℝ) / 5 ≤ (38400 : ℝ) / 32000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)

/-- Exact 2D rational tile exclusion of the `left_c4_lo` slab `[103/200, 517/1000] × [1/2, 6/5]`
for the `Λ = 15` PDE-route 3D Ising island system. -/
theorem ising_left_c4_lo_rect_excluded.{u, v} :
    SlabExcluded (isingIslandSysPDE (isingMixedODE.{u, v} 15 (by decide)))
      (103 / 200) (517 / 1000) (1 / 2) (6 / 5) := by
  intro ds de hs0 hs1 he0 he1 hSys
  have hM := hSys.2.2.2
  rcases le_total de ((143 : ℝ) / 160) with he1 | he0
  ·
    exact ising_left_c4_lo_rect_excluded_sub0.{u, v}
      hs0
      hs1
      he0
      he1
      hM
  ·
    exact ising_left_c4_lo_rect_excluded_sub1.{u, v}
      hs0
      hs1
      he0
      he1
      hM

/-- Exact 2D rational tile exclusion of the `left_c4_hi` slab
`[103/200, 517/1000] × [141/100, 73/50]`
for the `Λ = 15` PDE-route 3D Ising island system. -/
theorem ising_left_c4_hi_rect_excluded.{u, v} :
    SlabExcluded (isingIslandSysPDE (isingMixedODE.{u, v} 15 (by decide)))
      (103 / 200) (517 / 1000) (141 / 100) (73 / 50) := by
  intro ds de hs0 hs1 he0 he1 hSys
  have hM := hSys.2.2.2
  rcases le_total ds ((2581 : ℝ) / 5000) with hs1 | hs0
  ·
    rcases le_total ds ((1289 : ℝ) / 2500) with hs1 | hs0
    ·
      rcases le_total ds ((5153 : ℝ) / 10000) with hs1 | hs0
      ·
        exact ltS60_excluded.{u, v}
          ((by norm_num : (5150 : ℝ) / 10000 ≤ (103 : ℝ) / 200).trans hs0)
          hs1
          he0
          hM
      ·
        exact ltS61_excluded.{u, v}
          hs0
          (hs1.trans (by norm_num : (1289 : ℝ) / 2500 ≤ (5156 : ℝ) / 10000))
          he0
          hM
    ·
      rcases le_total ds ((5159 : ℝ) / 10000) with hs1 | hs0
      ·
        exact ltS62_excluded.{u, v}
          ((by norm_num : (5156 : ℝ) / 10000 ≤ (1289 : ℝ) / 2500).trans hs0)
          hs1
          he0
          hM
      ·
        exact ltS63_excluded.{u, v}
          hs0
          (hs1.trans (by norm_num : (2581 : ℝ) / 5000 ≤ (5162 : ℝ) / 10000))
          he0
          hM
  ·
    rcases le_total ds ((323 : ℝ) / 625) with hs1 | hs0
    ·
      rcases le_total ds ((1033 : ℝ) / 2000) with hs1 | hs0
      ·
        exact ltS64_excluded.{u, v}
          ((by norm_num : (5162 : ℝ) / 10000 ≤ (2581 : ℝ) / 5000).trans hs0)
          (hs1.trans (by norm_num : (1033 : ℝ) / 2000 ≤ (5165 : ℝ) / 10000))
          he0
          hM
      ·
        exact ltS65_excluded.{u, v}
          ((by norm_num : (5165 : ℝ) / 10000 ≤ (1033 : ℝ) / 2000).trans hs0)
          (hs1.trans (by norm_num : (323 : ℝ) / 625 ≤ (5168 : ℝ) / 10000))
          he0
          hM
    ·
      exact ltS66_excluded.{u, v}
        ((by norm_num : (2584 : ℝ) / 5000 ≤ (323 : ℝ) / 625).trans hs0)
        (hs1.trans (by norm_num : (517 : ℝ) / 1000 ≤ (2585 : ℝ) / 5000))
        he0
        hM

end Bootstrap3D
end Criticality
end Ising
end StatMech
