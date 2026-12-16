/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DMixedIslandPDEBridge
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DFastDiagODECert
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5A5R00
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5A5SH00
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5A5SH01
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BH00
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BH01
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BH02
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BH03
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BH04a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BH04b
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BH05
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BH06a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BH06b
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BH07a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BH07ba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BH07bb
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BL00
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BL01
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BL02
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BL03
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BL04a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BL04baa
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BL04bab
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BL04bb
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BL05a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BL05b
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BL06a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BL06b
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BL07a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BL07b
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BM00
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BM01a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BM01ba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BM01bb
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BS00
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BS01
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB6AS00a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB6AS00ba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB6AS00bbaa
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB6AS00bbaba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB6AS00bbabb
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB6AS00bbb
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A00a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A00b
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A01a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A01b
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A02a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A02b
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A03a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A03b
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A04a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A04b
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A05a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A05b
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A06aa
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A06ab
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A06ba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A06bb
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A07aa
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A07ab
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A07ba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A07bb
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A08aa
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A08ab
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A08ba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A08bb
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A09aa
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A09ab
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A09ba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A09bbaa
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A09bbaba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A09bbabb
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A09bbb
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B00aa
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B00ab
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B00ba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B00bb
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B01aa
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B01ab
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B01ba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B01bb
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B02aa
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B02ab
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B02ba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B02bb
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B03aa
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B03ab
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B03ba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B03bb
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B04aa
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B04ab
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B04ba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B04bb
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B05aa
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B05ab
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B05ba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B05bb
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B06aa
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B06ab
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B06ba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B06bb
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B07aa
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B07ab
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B07ba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B07bba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B07bbb
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B08aaa
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B08aab
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B08aba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B08abb
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B08baa
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B08bab
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B08bba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B08bbb
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B09aaa
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B09aab
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B09aba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B09abb
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B09baa
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B09bab
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B09bbaa
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B09bbaba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B09bbabb
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B09bbba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B09bbbba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B09bbbbb
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB400aaa
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB400aab
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB400abaa
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB400ababa
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB400ababb
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB400abba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB400abbb
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB400baa
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB400bab
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB400bba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB400bbb
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB401aaa
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB401aab
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB401aba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB401abb
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB401ba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB401bba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB401bbb
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB402aa
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB402ab
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB402ba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB402bb
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB403aa
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB403ab
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB403b
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB404a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB404b
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB405aa
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB405ab
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB405ba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB405bb
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB406aa
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB406ab
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB406ba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB406bb
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB407aa
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB407ab
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB407ba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB407bba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB407bbb
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB408aa
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB408aba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB408abb
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB408ba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB408bba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB408bbb
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB409aa
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB409aba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB409abb
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB409ba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB409bba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB409bbb
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB410aa
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB410aba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB410abb
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB410baa
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB410babaa
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB410babab
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB410babb
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB410bbaa
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB410bbab
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB410bbba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB410bbbba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB410bbbbb
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5A00
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5A01
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5A02
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5A03
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5A04
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5AR00aa
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5AR00aba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5AR00abb
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5AR00b
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5AR01a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5AR01b
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5AR02
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5AR03
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5AR04a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5AR04b
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5ART0500a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5ART0500ba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5ART0500bba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5ART0500bbb
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6P100
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6P103a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6P103ba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6P103bb
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6P1D00a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6P1D00ba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6P1D00bbb
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6Q100
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6Q103a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6Q103ba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6Q103bba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6Q103bbb
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R100
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R101aaa
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R102a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R102ba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R102bbaa
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R103a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R103ba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R103bba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R103bbba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R103bbbba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R103bbbbb
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R1X00
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R2A00
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R2A01aa
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R2A02a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R2A02baa
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R2A02babaa
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R2A03a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R2A03baa
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R2A03bab
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R2A03bba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R2A03bbba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R2AX00
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R2AZ00a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R2AZ00ba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R2AZ00bb
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R2B00
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R2B01aa
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R2B01abaa
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R2B01ababa
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R2B01ababb
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R2B01abb
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R2B01b
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R2B02a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R2B02ba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R2B02bb
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R2B03a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R2B03b
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R3A01
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R3A02
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R3A05b
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R3A06a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R3A06b
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R3A07a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R3A07ba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R3A07bba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R3B02
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R3B03aaa
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R3B03aaba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R3B03aabb
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R3B03ab
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R3B03b
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R3B06
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R3B07
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R4B02
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R4B03
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R4B04aaa
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R4B04aab
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R4B04ab
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R4B04b
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R4B07
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R4B08
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R4B09
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R4C00a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R4C00b
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R4C01a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R4C01b
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R4C04
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R4CZ00
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R5B01aaa
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R5B01aabb
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R5B01ab
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R5B01b
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R5B03
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R5C00a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R5C00b
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R5C01aaa
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R5C01aabaa
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R5C02a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R5C02ba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R5C03a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R5C03ba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R5C03bba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R5CX00a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R5CX00b
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R5CY00
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R6B01aab
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R6B01ab
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R6B01b
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R6B03
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R7B00
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R7B01aa
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R7B01ab
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R7B01b
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R7B02a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R7B02b
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R7B03
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6RQ01
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6RQ02
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6RQ03
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6RQ06a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6RQ06b
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6RQ07a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6RQ07b
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6RQ08a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6RQ08b
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6RSM00
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6RSM01
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6RSM02aa
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6RSM02aba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6RSM02abb
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6RSM02b
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6RSM03
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6RSM04
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6RSM05
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6S100
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6S101
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6S102
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6S105
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6S106
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6S107bb
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6S200
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6S201
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6S202
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6S205a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6S205b
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6S206
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6S2T0700a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6S2T0700ba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6S2T0700bba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6S2T0700bbb
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6SH00
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6SH01
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6SH05
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6SH06
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6SL02
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6SL03
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB1aaa0a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB1aaa0b
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB1aaa0c
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB1aaa1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB1aab0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB1aab1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB1ab0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB1ab1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB1ab2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB1ab3a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB1ab3b
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB1b0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB1b1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB1b2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB1b3a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB1b3ba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB1b3bb
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2a0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2a1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2a2a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2a2ba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2a2bb
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2ba0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2ba1a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2ba1ba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2ba1bba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2ba1bbb
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2bb0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2bb1a
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2bb1ba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2bb1bba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2bb1bbba
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2bb1bbbb

/-!
# `Bottom` slab tile gluing with named holes (`P46-C2B-SLAB-GLUING`)

Exact rational KD-tree cover (emitted by `emit_slab_gluing.py`) of the `Bottom` slab
`[517/1000, 324/625] × [1/2, 7/5]` by `390` landed pure-kernel tiles and the `7`
cells no landed tile covers yet (`0.0005` of the slab's area). Each such cell
is one field of `BottomSlabHoles`; the slab exclusion
`ising_bottom_slab_excluded_of_holes` assumes only `BottomSlabHoles`.
A tile push shrinks or removes fields when the module is re-emitted.

| field | `Δ_σ` | `Δ_ε` |
| --- | --- | --- |
| `hole0` | `[517/1000, 82727/160000]` | `[27987/20000, 7/5]` |
| `hole1` | `[82727/160000, 10347/20000]` | `[13993/10000, 7/5]` |
| `hole2` | `[10347/20000, 207/400]` | `[6997/5000, 7/5]` |
| `hole3` | `[10347/20000, 5177/10000]` | `[33187/24000, 2767/2000]` |
| `hole4` | `[207/400, 4141/8000]` | `[13999/10000, 7/5]` |
| `hole5` | `[4141/8000, 5177/10000]` | `[13999/10000, 69999/50000]` |
| `hole6` | `[4141/8000, 324/625]` | `[69999/50000, 7/5]` |
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

universe u v

/-- The cells of the `Bottom` slab that no landed tile covers yet, each as the statement
that the `Λ = 15` mixed system has no solution there. -/
structure BottomSlabHoles : Prop where
  hole0 : ∀ {ds de : ℝ}, (517 : ℝ) / 1000 ≤ ds → ds ≤ (82727 : ℝ) / 160000 →
    (27987 : ℝ) / 20000 ≤ de → de ≤ (7 : ℝ) / 5 →
    ¬ isingMixedODE.{u, v} 15 (by decide) ds de
  hole1 : ∀ {ds de : ℝ}, (82727 : ℝ) / 160000 ≤ ds → ds ≤ (10347 : ℝ) / 20000 →
    (13993 : ℝ) / 10000 ≤ de → de ≤ (7 : ℝ) / 5 →
    ¬ isingMixedODE.{u, v} 15 (by decide) ds de
  hole2 : ∀ {ds de : ℝ}, (10347 : ℝ) / 20000 ≤ ds → ds ≤ (207 : ℝ) / 400 →
    (6997 : ℝ) / 5000 ≤ de → de ≤ (7 : ℝ) / 5 →
    ¬ isingMixedODE.{u, v} 15 (by decide) ds de
  hole3 : ∀ {ds de : ℝ}, (10347 : ℝ) / 20000 ≤ ds → ds ≤ (5177 : ℝ) / 10000 →
    (33187 : ℝ) / 24000 ≤ de → de ≤ (2767 : ℝ) / 2000 →
    ¬ isingMixedODE.{u, v} 15 (by decide) ds de
  hole4 : ∀ {ds de : ℝ}, (207 : ℝ) / 400 ≤ ds → ds ≤ (4141 : ℝ) / 8000 →
    (13999 : ℝ) / 10000 ≤ de → de ≤ (7 : ℝ) / 5 →
    ¬ isingMixedODE.{u, v} 15 (by decide) ds de
  hole5 : ∀ {ds de : ℝ}, (4141 : ℝ) / 8000 ≤ ds → ds ≤ (5177 : ℝ) / 10000 →
    (13999 : ℝ) / 10000 ≤ de → de ≤ (69999 : ℝ) / 50000 →
    ¬ isingMixedODE.{u, v} 15 (by decide) ds de
  hole6 : ∀ {ds de : ℝ}, (4141 : ℝ) / 8000 ≤ ds → ds ≤ (324 : ℝ) / 625 →
    (69999 : ℝ) / 50000 ≤ de → de ≤ (7 : ℝ) / 5 →
    ¬ isingMixedODE.{u, v} 15 (by decide) ds de

private lemma ising_bottom_slab_excluded_of_holes_sub0 {ds de : ℝ}
    (hs0 : (517 : ℝ) / 1000 ≤ ds) (hs1 : ds ≤ (324 : ℝ) / 625)
    (he0 : (1 : ℝ) / 2 ≤ de) (he1 : de ≤ (17 : ℝ) / 20)
    (hM : isingMixedODE.{u, v} 15 (by decide) ds de) : False := by
  rcases le_total de ((5 : ℝ) / 8) with he1 | he0
  · rcases le_total de ((11 : ℝ) / 20) with he1 | he0
    · rcases le_total de ((103 : ℝ) / 200) with he1 | he0
      · rcases le_total de ((101 : ℝ) / 200) with he1 | he0
        · exact b1aaa_0a_excluded.{u, v}
            ((by norm_num : (2585 : ℝ) / 5000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (2592 : ℝ) / 5000))
            ((by norm_num : (2500 : ℝ) / 5000 ≤ (1 : ℝ) / 2).trans he0)
            (he1.trans (by norm_num : (101 : ℝ) / 200 ≤ (2525 : ℝ) / 5000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact botB1aaa0b_excluded.{u, v}
            ((by norm_num : (2585 : ℝ) / 5000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (2592 : ℝ) / 5000))
            ((by norm_num : (2525 : ℝ) / 5000 ≤ (101 : ℝ) / 200).trans he0)
            (he1.trans (by norm_num : (103 : ℝ) / 200 ≤ (2575 : ℝ) / 5000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · rcases le_total de ((21 : ℝ) / 40) with he1 | he0
        · exact botB1aaa0c_excluded.{u, v}
            ((by norm_num : (2585 : ℝ) / 5000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (2592 : ℝ) / 5000))
            ((by norm_num : (2575 : ℝ) / 5000 ≤ (103 : ℝ) / 200).trans he0)
            (he1.trans (by norm_num : (21 : ℝ) / 40 ≤ (2625 : ℝ) / 5000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact botB1aaa1_excluded.{u, v}
            ((by norm_num : (2585 : ℝ) / 5000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (2592 : ℝ) / 5000))
            ((by norm_num : (2625 : ℝ) / 5000 ≤ (21 : ℝ) / 40).trans he0)
            (he1.trans (by norm_num : (11 : ℝ) / 20 ≤ (2750 : ℝ) / 5000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    · rcases le_total de ((3 : ℝ) / 5) with he1 | he0
      · rcases le_total de ((23 : ℝ) / 40) with he1 | he0
        · exact b1aab_0_excluded.{u, v}
            ((by norm_num : (2585 : ℝ) / 5000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (2592 : ℝ) / 5000))
            ((by norm_num : (2750 : ℝ) / 5000 ≤ (11 : ℝ) / 20).trans he0)
            (he1.trans (by norm_num : (23 : ℝ) / 40 ≤ (2875 : ℝ) / 5000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b1aab_1_excluded.{u, v}
            ((by norm_num : (2585 : ℝ) / 5000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (2592 : ℝ) / 5000))
            ((by norm_num : (2875 : ℝ) / 5000 ≤ (23 : ℝ) / 40).trans he0)
            (he1.trans (by norm_num : (3 : ℝ) / 5 ≤ (3000 : ℝ) / 5000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · exact b1ab_0_excluded.{u, v}
          ((by norm_num : (2585 : ℝ) / 5000 ≤ (517 : ℝ) / 1000).trans hs0)
          (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (2592 : ℝ) / 5000))
          ((by norm_num : (3000 : ℝ) / 5000 ≤ (3 : ℝ) / 5).trans he0)
          (he1.trans (by norm_num : (5 : ℝ) / 8 ≤ (3125 : ℝ) / 5000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
  · rcases le_total de ((7 : ℝ) / 10) with he1 | he0
    · rcases le_total de ((27 : ℝ) / 40) with he1 | he0
      · rcases le_total de ((13 : ℝ) / 20) with he1 | he0
        · exact b1ab_1_excluded.{u, v}
            ((by norm_num : (2585 : ℝ) / 5000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (2592 : ℝ) / 5000))
            ((by norm_num : (3125 : ℝ) / 5000 ≤ (5 : ℝ) / 8).trans he0)
            (he1.trans (by norm_num : (13 : ℝ) / 20 ≤ (3250 : ℝ) / 5000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b1ab_2_excluded.{u, v}
            ((by norm_num : (2585 : ℝ) / 5000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (2592 : ℝ) / 5000))
            ((by norm_num : (3250 : ℝ) / 5000 ≤ (13 : ℝ) / 20).trans he0)
            (he1.trans (by norm_num : (27 : ℝ) / 40 ≤ (3375 : ℝ) / 5000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · rcases le_total de ((11 : ℝ) / 16) with he1 | he0
        · exact b1ab_3a_excluded.{u, v}
            ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (5184 : ℝ) / 10000))
            ((by norm_num : (6750 : ℝ) / 10000 ≤ (27 : ℝ) / 40).trans he0)
            (he1.trans (by norm_num : (11 : ℝ) / 16 ≤ (6875 : ℝ) / 10000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b1ab_3b_excluded.{u, v}
            ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (5184 : ℝ) / 10000))
            ((by norm_num : (6875 : ℝ) / 10000 ≤ (11 : ℝ) / 16).trans he0)
            (he1.trans (by norm_num : (7 : ℝ) / 10 ≤ (7000 : ℝ) / 10000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    · rcases le_total de ((4 : ℝ) / 5) with he1 | he0
      · rcases le_total de ((3 : ℝ) / 4) with he1 | he0
        · exact botB1b0_excluded.{u, v}
            ((by norm_num : (2585 : ℝ) / 5000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (2592 : ℝ) / 5000))
            ((by norm_num : (3500 : ℝ) / 5000 ≤ (7 : ℝ) / 10).trans he0)
            (he1.trans (by norm_num : (3 : ℝ) / 4 ≤ (3750 : ℝ) / 5000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact botB1b1_excluded.{u, v}
            ((by norm_num : (2585 : ℝ) / 5000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (2592 : ℝ) / 5000))
            ((by norm_num : (3750 : ℝ) / 5000 ≤ (3 : ℝ) / 4).trans he0)
            (he1.trans (by norm_num : (4 : ℝ) / 5 ≤ (4000 : ℝ) / 5000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · exact botB1b2_excluded.{u, v}
          ((by norm_num : (2585 : ℝ) / 5000 ≤ (517 : ℝ) / 1000).trans hs0)
          (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (2592 : ℝ) / 5000))
          ((by norm_num : (4000 : ℝ) / 5000 ≤ (4 : ℝ) / 5).trans he0)
          (he1.trans (by norm_num : (17 : ℝ) / 20 ≤ (4250 : ℝ) / 5000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)

private lemma ising_bottom_slab_excluded_of_holes_sub1 {ds de : ℝ}
    (hs0 : (517 : ℝ) / 1000 ≤ ds) (hs1 : ds ≤ (324 : ℝ) / 625)
    (he0 : (17 : ℝ) / 20 ≤ de) (he1 : de ≤ (9 : ℝ) / 8)
    (hM : isingMixedODE.{u, v} 15 (by decide) ds de) : False := by
  rcases le_total de ((83 : ℝ) / 80) with he1 | he0
  · rcases le_total de ((19 : ℝ) / 20) with he1 | he0
    · rcases le_total de ((71 : ℝ) / 80) with he1 | he0
      · rcases le_total de ((7 : ℝ) / 8) with he1 | he0
        · exact botB1b3a_excluded.{u, v}
            ((by norm_num : (2585 : ℝ) / 5000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (2592 : ℝ) / 5000))
            ((by norm_num : (4250 : ℝ) / 5000 ≤ (17 : ℝ) / 20).trans he0)
            (he1.trans (by norm_num : (7 : ℝ) / 8 ≤ (4375 : ℝ) / 5000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact botB1b3ba_excluded.{u, v}
            ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (5184 : ℝ) / 10000))
            ((by norm_num : (8750 : ℝ) / 10000 ≤ (7 : ℝ) / 8).trans he0)
            (he1.trans (by norm_num : (71 : ℝ) / 80 ≤ (8875 : ℝ) / 10000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · rcases le_total de ((9 : ℝ) / 10) with he1 | he0
        · exact botB1b3bb_excluded.{u, v}
            ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (5184 : ℝ) / 10000))
            ((by norm_num : (8875 : ℝ) / 10000 ≤ (71 : ℝ) / 80).trans he0)
            (he1.trans (by norm_num : (9 : ℝ) / 10 ≤ (9000 : ℝ) / 10000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact botB2a0_excluded.{u, v}
            ((by norm_num : (2585 : ℝ) / 5000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (2592 : ℝ) / 5000))
            ((by norm_num : (4500 : ℝ) / 5000 ≤ (9 : ℝ) / 10).trans he0)
            (he1.trans (by norm_num : (19 : ℝ) / 20 ≤ (4750 : ℝ) / 5000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    · rcases le_total de ((41 : ℝ) / 40) with he1 | he0
      · rcases le_total de ((1 : ℝ) / 1) with he1 | he0
        · exact botB2a1_excluded.{u, v}
            ((by norm_num : (2585 : ℝ) / 5000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (2592 : ℝ) / 5000))
            ((by norm_num : (4750 : ℝ) / 5000 ≤ (19 : ℝ) / 20).trans he0)
            (he1.trans (by norm_num : (1 : ℝ) / 1 ≤ (5000 : ℝ) / 5000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact botB2a2a_excluded.{u, v}
            ((by norm_num : (2585 : ℝ) / 5000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (2592 : ℝ) / 5000))
            ((by norm_num : (5000 : ℝ) / 5000 ≤ (1 : ℝ) / 1).trans he0)
            (he1.trans (by norm_num : (41 : ℝ) / 40 ≤ (5125 : ℝ) / 5000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · exact botB2a2ba_excluded.{u, v}
          ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
          (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (5184 : ℝ) / 10000))
          ((by norm_num : (10250 : ℝ) / 10000 ≤ (41 : ℝ) / 40).trans he0)
          (he1.trans (by norm_num : (83 : ℝ) / 80 ≤ (10375 : ℝ) / 10000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
  · rcases le_total de ((177 : ℝ) / 160) with he1 | he0
    · rcases le_total de ((87 : ℝ) / 80) with he1 | he0
      · rcases le_total de ((21 : ℝ) / 20) with he1 | he0
        · exact botB2a2bb_excluded.{u, v}
            ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (5184 : ℝ) / 10000))
            ((by norm_num : (10375 : ℝ) / 10000 ≤ (83 : ℝ) / 80).trans he0)
            (he1.trans (by norm_num : (21 : ℝ) / 20 ≤ (10500 : ℝ) / 10000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact botB2ba0_excluded.{u, v}
            ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (5184 : ℝ) / 10000))
            ((by norm_num : (10500 : ℝ) / 10000 ≤ (21 : ℝ) / 20).trans he0)
            (he1.trans (by norm_num : (87 : ℝ) / 80 ≤ (10875 : ℝ) / 10000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · exact botB2ba1a_excluded.{u, v}
          ((by norm_num : (10340 : ℝ) / 20000 ≤ (517 : ℝ) / 1000).trans hs0)
          (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (10368 : ℝ) / 20000))
          ((by norm_num : (21750 : ℝ) / 20000 ≤ (87 : ℝ) / 80).trans he0)
          (he1.trans (by norm_num : (177 : ℝ) / 160 ≤ (22125 : ℝ) / 20000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    · rcases le_total de ((717 : ℝ) / 640) with he1 | he0
      · rcases le_total de ((357 : ℝ) / 320) with he1 | he0
        · exact botB2ba1ba_excluded.{u, v}
            ((by norm_num : (20680 : ℝ) / 40000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (20736 : ℝ) / 40000))
            ((by norm_num : (44250 : ℝ) / 40000 ≤ (177 : ℝ) / 160).trans he0)
            (he1.trans (by norm_num : (357 : ℝ) / 320 ≤ (44625 : ℝ) / 40000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact botB2ba1bba_excluded.{u, v}
            ((by norm_num : (41360 : ℝ) / 80000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (41472 : ℝ) / 80000))
            ((by norm_num : (89250 : ℝ) / 80000 ≤ (357 : ℝ) / 320).trans he0)
            (he1.trans (by norm_num : (717 : ℝ) / 640 ≤ (89625 : ℝ) / 80000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · exact botB2ba1bbb_excluded.{u, v}
          ((by norm_num : (41360 : ℝ) / 80000 ≤ (517 : ℝ) / 1000).trans hs0)
          (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (41472 : ℝ) / 80000))
          ((by norm_num : (89625 : ℝ) / 80000 ≤ (717 : ℝ) / 640).trans he0)
          (he1.trans (by norm_num : (9 : ℝ) / 8 ≤ (90000 : ℝ) / 80000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)

private lemma ising_bottom_slab_excluded_of_holes_sub2 {ds de : ℝ}
    (hs0 : (517 : ℝ) / 1000 ≤ ds) (hs1 : ds ≤ (324 : ℝ) / 625)
    (he0 : (9 : ℝ) / 8 ≤ de) (he1 : de ≤ (153 : ℝ) / 125)
    (hM : isingMixedODE.{u, v} 15 (by decide) ds de) : False := by
  rcases le_total de ((1203 : ℝ) / 1000) with he1 | he0
  · rcases le_total de ((153 : ℝ) / 128) with he1 | he0
    · rcases le_total de ((189 : ℝ) / 160) with he1 | he0
      · rcases le_total de ((93 : ℝ) / 80) with he1 | he0
        · exact botB2bb0_excluded.{u, v}
            ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (5184 : ℝ) / 10000))
            ((by norm_num : (11250 : ℝ) / 10000 ≤ (9 : ℝ) / 8).trans he0)
            (he1.trans (by norm_num : (93 : ℝ) / 80 ≤ (11625 : ℝ) / 10000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact botB2bb1a_excluded.{u, v}
            ((by norm_num : (10340 : ℝ) / 20000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (10368 : ℝ) / 20000))
            ((by norm_num : (23250 : ℝ) / 20000 ≤ (93 : ℝ) / 80).trans he0)
            (he1.trans (by norm_num : (189 : ℝ) / 160 ≤ (23625 : ℝ) / 20000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · rcases le_total de ((381 : ℝ) / 320) with he1 | he0
        · exact botB2bb1ba_excluded.{u, v}
            ((by norm_num : (20680 : ℝ) / 40000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (20736 : ℝ) / 40000))
            ((by norm_num : (47250 : ℝ) / 40000 ≤ (189 : ℝ) / 160).trans he0)
            (he1.trans (by norm_num : (381 : ℝ) / 320 ≤ (47625 : ℝ) / 40000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact botB2bb1bba_excluded.{u, v}
            ((by norm_num : (41360 : ℝ) / 80000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (41472 : ℝ) / 80000))
            ((by norm_num : (95250 : ℝ) / 80000 ≤ (381 : ℝ) / 320).trans he0)
            (he1.trans (by norm_num : (153 : ℝ) / 128 ≤ (95625 : ℝ) / 80000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    · rcases le_total de ((6 : ℝ) / 5) with he1 | he0
      · rcases le_total de ((1533 : ℝ) / 1280) with he1 | he0
        · exact botB2bb1bbba_excluded.{u, v}
            ((by norm_num : (82720 : ℝ) / 160000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (82944 : ℝ) / 160000))
            ((by norm_num : (191250 : ℝ) / 160000 ≤ (153 : ℝ) / 128).trans he0)
            (he1.trans (by norm_num : (1533 : ℝ) / 1280 ≤ (191625 : ℝ) / 160000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact botB2bb1bbbb_excluded.{u, v}
            ((by norm_num : (82720 : ℝ) / 160000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (82944 : ℝ) / 160000))
            ((by norm_num : (191625 : ℝ) / 160000 ≤ (1533 : ℝ) / 1280).trans he0)
            (he1.trans (by norm_num : (6 : ℝ) / 5 ≤ (192000 : ℝ) / 160000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · exact b3a_00a_excluded.{u, v}
          ((by norm_num : (2585 : ℝ) / 5000 ≤ (517 : ℝ) / 1000).trans hs0)
          (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (2592 : ℝ) / 5000))
          ((by norm_num : (6000 : ℝ) / 5000 ≤ (6 : ℝ) / 5).trans he0)
          (he1.trans (by norm_num : (1203 : ℝ) / 1000 ≤ (6015 : ℝ) / 5000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
  · rcases le_total de ((243 : ℝ) / 200) with he1 | he0
    · rcases le_total de ((1209 : ℝ) / 1000) with he1 | he0
      · rcases le_total de ((603 : ℝ) / 500) with he1 | he0
        · exact b3a_00b_excluded.{u, v}
            ((by norm_num : (2585 : ℝ) / 5000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (2592 : ℝ) / 5000))
            ((by norm_num : (6015 : ℝ) / 5000 ≤ (1203 : ℝ) / 1000).trans he0)
            (he1.trans (by norm_num : (603 : ℝ) / 500 ≤ (6030 : ℝ) / 5000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b3a_01a_excluded.{u, v}
            ((by norm_num : (2585 : ℝ) / 5000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (2592 : ℝ) / 5000))
            ((by norm_num : (6030 : ℝ) / 5000 ≤ (603 : ℝ) / 500).trans he0)
            (he1.trans (by norm_num : (1209 : ℝ) / 1000 ≤ (6045 : ℝ) / 5000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · rcases le_total de ((303 : ℝ) / 250) with he1 | he0
        · exact b3a_01b_excluded.{u, v}
            ((by norm_num : (2585 : ℝ) / 5000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (2592 : ℝ) / 5000))
            ((by norm_num : (6045 : ℝ) / 5000 ≤ (1209 : ℝ) / 1000).trans he0)
            (he1.trans (by norm_num : (303 : ℝ) / 250 ≤ (6060 : ℝ) / 5000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b3a_02a_excluded.{u, v}
            ((by norm_num : (2585 : ℝ) / 5000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (2592 : ℝ) / 5000))
            ((by norm_num : (6060 : ℝ) / 5000 ≤ (303 : ℝ) / 250).trans he0)
            (he1.trans (by norm_num : (243 : ℝ) / 200 ≤ (6075 : ℝ) / 5000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    · rcases le_total de ((1221 : ℝ) / 1000) with he1 | he0
      · rcases le_total de ((609 : ℝ) / 500) with he1 | he0
        · exact b3a_02b_excluded.{u, v}
            ((by norm_num : (2585 : ℝ) / 5000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (2592 : ℝ) / 5000))
            ((by norm_num : (6075 : ℝ) / 5000 ≤ (243 : ℝ) / 200).trans he0)
            (he1.trans (by norm_num : (609 : ℝ) / 500 ≤ (6090 : ℝ) / 5000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b3a_03a_excluded.{u, v}
            ((by norm_num : (2585 : ℝ) / 5000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (2592 : ℝ) / 5000))
            ((by norm_num : (6090 : ℝ) / 5000 ≤ (609 : ℝ) / 500).trans he0)
            (he1.trans (by norm_num : (1221 : ℝ) / 1000 ≤ (6105 : ℝ) / 5000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · exact b3a_03b_excluded.{u, v}
          ((by norm_num : (2585 : ℝ) / 5000 ≤ (517 : ℝ) / 1000).trans hs0)
          (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (2592 : ℝ) / 5000))
          ((by norm_num : (6105 : ℝ) / 5000 ≤ (1221 : ℝ) / 1000).trans he0)
          (he1.trans (by norm_num : (153 : ℝ) / 125 ≤ (6120 : ℝ) / 5000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)

private lemma ising_bottom_slab_excluded_of_holes_sub3 {ds de : ℝ}
    (hs0 : (517 : ℝ) / 1000 ≤ ds) (hs1 : ds ≤ (324 : ℝ) / 625)
    (he0 : (153 : ℝ) / 125 ≤ de) (he1 : de ≤ (2499 : ℝ) / 2000)
    (hM : isingMixedODE.{u, v} 15 (by decide) ds de) : False := by
  rcases le_total de ((2481 : ℝ) / 2000) with he1 | he0
  · rcases le_total de ((309 : ℝ) / 250) with he1 | he0
    · rcases le_total de ((123 : ℝ) / 100) with he1 | he0
      · rcases le_total de ((1227 : ℝ) / 1000) with he1 | he0
        · exact b3a_04a_excluded.{u, v}
            ((by norm_num : (2585 : ℝ) / 5000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (2592 : ℝ) / 5000))
            ((by norm_num : (6120 : ℝ) / 5000 ≤ (153 : ℝ) / 125).trans he0)
            (he1.trans (by norm_num : (1227 : ℝ) / 1000 ≤ (6135 : ℝ) / 5000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b3a_04b_excluded.{u, v}
            ((by norm_num : (2585 : ℝ) / 5000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (2592 : ℝ) / 5000))
            ((by norm_num : (6135 : ℝ) / 5000 ≤ (1227 : ℝ) / 1000).trans he0)
            (he1.trans (by norm_num : (123 : ℝ) / 100 ≤ (6150 : ℝ) / 5000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · rcases le_total de ((1233 : ℝ) / 1000) with he1 | he0
        · exact b3a_05a_excluded.{u, v}
            ((by norm_num : (2585 : ℝ) / 5000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (2592 : ℝ) / 5000))
            ((by norm_num : (6150 : ℝ) / 5000 ≤ (123 : ℝ) / 100).trans he0)
            (he1.trans (by norm_num : (1233 : ℝ) / 1000 ≤ (6165 : ℝ) / 5000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b3a_05b_excluded.{u, v}
            ((by norm_num : (2585 : ℝ) / 5000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (2592 : ℝ) / 5000))
            ((by norm_num : (6165 : ℝ) / 5000 ≤ (1233 : ℝ) / 1000).trans he0)
            (he1.trans (by norm_num : (309 : ℝ) / 250 ≤ (6180 : ℝ) / 5000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    · rcases le_total de ((1239 : ℝ) / 1000) with he1 | he0
      · rcases le_total de ((99 : ℝ) / 80) with he1 | he0
        · exact b3a_06aa_excluded.{u, v}
            ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (5184 : ℝ) / 10000))
            ((by norm_num : (12360 : ℝ) / 10000 ≤ (309 : ℝ) / 250).trans he0)
            (he1.trans (by norm_num : (99 : ℝ) / 80 ≤ (12375 : ℝ) / 10000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b3a_06ab_excluded.{u, v}
            ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (5184 : ℝ) / 10000))
            ((by norm_num : (12375 : ℝ) / 10000 ≤ (99 : ℝ) / 80).trans he0)
            (he1.trans (by norm_num : (1239 : ℝ) / 1000 ≤ (12390 : ℝ) / 10000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · exact b3a_06ba_excluded.{u, v}
          ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
          (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (5184 : ℝ) / 10000))
          ((by norm_num : (12390 : ℝ) / 10000 ≤ (1239 : ℝ) / 1000).trans he0)
          (he1.trans (by norm_num : (2481 : ℝ) / 2000 ≤ (12405 : ℝ) / 10000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
  · rcases le_total de ((249 : ℝ) / 200) with he1 | he0
    · rcases le_total de ((2487 : ℝ) / 2000) with he1 | he0
      · rcases le_total de ((621 : ℝ) / 500) with he1 | he0
        · exact b3a_06bb_excluded.{u, v}
            ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (5184 : ℝ) / 10000))
            ((by norm_num : (12405 : ℝ) / 10000 ≤ (2481 : ℝ) / 2000).trans he0)
            (he1.trans (by norm_num : (621 : ℝ) / 500 ≤ (12420 : ℝ) / 10000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b3a_07aa_excluded.{u, v}
            ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (5184 : ℝ) / 10000))
            ((by norm_num : (12420 : ℝ) / 10000 ≤ (621 : ℝ) / 500).trans he0)
            (he1.trans (by norm_num : (2487 : ℝ) / 2000 ≤ (12435 : ℝ) / 10000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · exact b3a_07ab_excluded.{u, v}
          ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
          (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (5184 : ℝ) / 10000))
          ((by norm_num : (12435 : ℝ) / 10000 ≤ (2487 : ℝ) / 2000).trans he0)
          (he1.trans (by norm_num : (249 : ℝ) / 200 ≤ (12450 : ℝ) / 10000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    · rcases le_total de ((156 : ℝ) / 125) with he1 | he0
      · rcases le_total de ((2493 : ℝ) / 2000) with he1 | he0
        · exact b3a_07ba_excluded.{u, v}
            ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (5184 : ℝ) / 10000))
            ((by norm_num : (12450 : ℝ) / 10000 ≤ (249 : ℝ) / 200).trans he0)
            (he1.trans (by norm_num : (2493 : ℝ) / 2000 ≤ (12465 : ℝ) / 10000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b3a_07bb_excluded.{u, v}
            ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (5184 : ℝ) / 10000))
            ((by norm_num : (12465 : ℝ) / 10000 ≤ (2493 : ℝ) / 2000).trans he0)
            (he1.trans (by norm_num : (156 : ℝ) / 125 ≤ (12480 : ℝ) / 10000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · exact b3a_08aa_excluded.{u, v}
          ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
          (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (5184 : ℝ) / 10000))
          ((by norm_num : (12480 : ℝ) / 10000 ≤ (156 : ℝ) / 125).trans he0)
          (he1.trans (by norm_num : (2499 : ℝ) / 2000 ≤ (12495 : ℝ) / 10000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)

private lemma ising_bottom_slab_excluded_of_holes_sub4 {ds de : ℝ}
    (hs0 : (517 : ℝ) / 1000 ≤ ds) (hs1 : ds ≤ (324 : ℝ) / 625)
    (he0 : (2499 : ℝ) / 2000 ≤ de) (he1 : de ≤ (1269 : ℝ) / 1000)
    (hM : isingMixedODE.{u, v} 15 (by decide) ds de) : False := by
  rcases le_total de ((5037 : ℝ) / 4000) with he1 | he0
  · rcases le_total de ((2511 : ℝ) / 2000) with he1 | he0
    · rcases le_total de ((501 : ℝ) / 400) with he1 | he0
      · rcases le_total de ((1251 : ℝ) / 1000) with he1 | he0
        · exact b3a_08ab_excluded.{u, v}
            ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (5184 : ℝ) / 10000))
            ((by norm_num : (12495 : ℝ) / 10000 ≤ (2499 : ℝ) / 2000).trans he0)
            (he1.trans (by norm_num : (1251 : ℝ) / 1000 ≤ (12510 : ℝ) / 10000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b3a_08ba_excluded.{u, v}
            ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (5184 : ℝ) / 10000))
            ((by norm_num : (12510 : ℝ) / 10000 ≤ (1251 : ℝ) / 1000).trans he0)
            (he1.trans (by norm_num : (501 : ℝ) / 400 ≤ (12525 : ℝ) / 10000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · rcases le_total de ((627 : ℝ) / 500) with he1 | he0
        · exact b3a_08bb_excluded.{u, v}
            ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (5184 : ℝ) / 10000))
            ((by norm_num : (12525 : ℝ) / 10000 ≤ (501 : ℝ) / 400).trans he0)
            (he1.trans (by norm_num : (627 : ℝ) / 500 ≤ (12540 : ℝ) / 10000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b3a_09aa_excluded.{u, v}
            ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (5184 : ℝ) / 10000))
            ((by norm_num : (12540 : ℝ) / 10000 ≤ (627 : ℝ) / 500).trans he0)
            (he1.trans (by norm_num : (2511 : ℝ) / 2000 ≤ (12555 : ℝ) / 10000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    · rcases le_total de ((2517 : ℝ) / 2000) with he1 | he0
      · rcases le_total de ((1257 : ℝ) / 1000) with he1 | he0
        · exact b3a_09ab_excluded.{u, v}
            ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (5184 : ℝ) / 10000))
            ((by norm_num : (12555 : ℝ) / 10000 ≤ (2511 : ℝ) / 2000).trans he0)
            (he1.trans (by norm_num : (1257 : ℝ) / 1000 ≤ (12570 : ℝ) / 10000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b3a_09ba_excluded.{u, v}
            ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (5184 : ℝ) / 10000))
            ((by norm_num : (12570 : ℝ) / 10000 ≤ (1257 : ℝ) / 1000).trans he0)
            (he1.trans (by norm_num : (2517 : ℝ) / 2000 ≤ (12585 : ℝ) / 10000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · rcases le_total ds ((5177 : ℝ) / 10000) with hs1 | hs0
        · exact b3a_09bbaa_excluded.{u, v}
            ((by norm_num : (10340 : ℝ) / 20000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (5177 : ℝ) / 10000 ≤ (10354 : ℝ) / 20000))
            ((by norm_num : (25170 : ℝ) / 20000 ≤ (2517 : ℝ) / 2000).trans he0)
            (he1.trans (by norm_num : (5037 : ℝ) / 4000 ≤ (25185 : ℝ) / 20000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b3a_09bbb_excluded.{u, v}
            hs0
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (5184 : ℝ) / 10000))
            ((by norm_num : (12585 : ℝ) / 10000 ≤ (2517 : ℝ) / 2000).trans he0)
            (he1.trans (by norm_num : (5037 : ℝ) / 4000 ≤ (12600 : ℝ) / 10000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
  · rcases le_total de ((2529 : ℝ) / 2000) with he1 | he0
    · rcases le_total de ((2523 : ℝ) / 2000) with he1 | he0
      · rcases le_total ds ((5177 : ℝ) / 10000) with hs1 | hs0
        · rcases le_total ds ((10347 : ℝ) / 20000) with hs1 | hs0
          · rcases le_total de ((63 : ℝ) / 50) with he1 | he0
            · exact b3a_09bbaba_excluded.{u, v}
                ((by norm_num : (10340 : ℝ) / 20000 ≤ (517 : ℝ) / 1000).trans hs0)
                hs1
                ((by norm_num : (25185 : ℝ) / 20000 ≤ (5037 : ℝ) / 4000).trans he0)
                (he1.trans (by norm_num : (63 : ℝ) / 50 ≤ (25200 : ℝ) / 20000))
                (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
            · exact b3b_00aa_excluded.{u, v}
                ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
                (hs1.trans (by norm_num : (10347 : ℝ) / 20000 ≤ (5184 : ℝ) / 10000))
                ((by norm_num : (12600 : ℝ) / 10000 ≤ (63 : ℝ) / 50).trans he0)
                (he1.trans (by norm_num : (2523 : ℝ) / 2000 ≤ (12615 : ℝ) / 10000))
                (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          · rcases le_total de ((63 : ℝ) / 50) with he1 | he0
            · exact b3a_09bbabb_excluded.{u, v}
                hs0
                (hs1.trans (by norm_num : (5177 : ℝ) / 10000 ≤ (10354 : ℝ) / 20000))
                ((by norm_num : (25185 : ℝ) / 20000 ≤ (5037 : ℝ) / 4000).trans he0)
                (he1.trans (by norm_num : (63 : ℝ) / 50 ≤ (25200 : ℝ) / 20000))
                (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
            · exact b3b_00aa_excluded.{u, v}
                ((by norm_num : (5170 : ℝ) / 10000 ≤ (10347 : ℝ) / 20000).trans hs0)
                (hs1.trans (by norm_num : (5177 : ℝ) / 10000 ≤ (5184 : ℝ) / 10000))
                ((by norm_num : (12600 : ℝ) / 10000 ≤ (63 : ℝ) / 50).trans he0)
                (he1.trans (by norm_num : (2523 : ℝ) / 2000 ≤ (12615 : ℝ) / 10000))
                (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · rcases le_total de ((63 : ℝ) / 50) with he1 | he0
          · exact b3a_09bbb_excluded.{u, v}
              hs0
              (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (5184 : ℝ) / 10000))
              ((by norm_num : (12585 : ℝ) / 10000 ≤ (5037 : ℝ) / 4000).trans he0)
              (he1.trans (by norm_num : (63 : ℝ) / 50 ≤ (12600 : ℝ) / 10000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          · exact b3b_00aa_excluded.{u, v}
              ((by norm_num : (5170 : ℝ) / 10000 ≤ (5177 : ℝ) / 10000).trans hs0)
              (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (5184 : ℝ) / 10000))
              ((by norm_num : (12600 : ℝ) / 10000 ≤ (63 : ℝ) / 50).trans he0)
              (he1.trans (by norm_num : (2523 : ℝ) / 2000 ≤ (12615 : ℝ) / 10000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · rcases le_total de ((1263 : ℝ) / 1000) with he1 | he0
        · exact b3b_00ab_excluded.{u, v}
            ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (5184 : ℝ) / 10000))
            ((by norm_num : (12615 : ℝ) / 10000 ≤ (2523 : ℝ) / 2000).trans he0)
            (he1.trans (by norm_num : (1263 : ℝ) / 1000 ≤ (12630 : ℝ) / 10000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b3b_00ba_excluded.{u, v}
            ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (5184 : ℝ) / 10000))
            ((by norm_num : (12630 : ℝ) / 10000 ≤ (1263 : ℝ) / 1000).trans he0)
            (he1.trans (by norm_num : (2529 : ℝ) / 2000 ≤ (12645 : ℝ) / 10000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    · rcases le_total de ((507 : ℝ) / 400) with he1 | he0
      · rcases le_total de ((633 : ℝ) / 500) with he1 | he0
        · exact b3b_00bb_excluded.{u, v}
            ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (5184 : ℝ) / 10000))
            ((by norm_num : (12645 : ℝ) / 10000 ≤ (2529 : ℝ) / 2000).trans he0)
            (he1.trans (by norm_num : (633 : ℝ) / 500 ≤ (12660 : ℝ) / 10000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b3b_01aa_excluded.{u, v}
            ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (5184 : ℝ) / 10000))
            ((by norm_num : (12660 : ℝ) / 10000 ≤ (633 : ℝ) / 500).trans he0)
            (he1.trans (by norm_num : (507 : ℝ) / 400 ≤ (12675 : ℝ) / 10000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · exact b3b_01ab_excluded.{u, v}
          ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
          (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (5184 : ℝ) / 10000))
          ((by norm_num : (12675 : ℝ) / 10000 ≤ (507 : ℝ) / 400).trans he0)
          (he1.trans (by norm_num : (1269 : ℝ) / 1000 ≤ (12690 : ℝ) / 10000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)

private lemma ising_bottom_slab_excluded_of_holes_sub5 {ds de : ℝ}
    (hs0 : (517 : ℝ) / 1000 ≤ ds) (hs1 : ds ≤ (324 : ℝ) / 625)
    (he0 : (1269 : ℝ) / 1000 ≤ de) (he1 : de ≤ (2577 : ℝ) / 2000)
    (hM : isingMixedODE.{u, v} 15 (by decide) ds de) : False := by
  rcases le_total de ((2559 : ℝ) / 2000) with he1 | he0
  · rcases le_total de ((51 : ℝ) / 40) with he1 | he0
    · rcases le_total de ((159 : ℝ) / 125) with he1 | he0
      · rcases le_total de ((2541 : ℝ) / 2000) with he1 | he0
        · exact b3b_01ba_excluded.{u, v}
            ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (5184 : ℝ) / 10000))
            ((by norm_num : (12690 : ℝ) / 10000 ≤ (1269 : ℝ) / 1000).trans he0)
            (he1.trans (by norm_num : (2541 : ℝ) / 2000 ≤ (12705 : ℝ) / 10000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b3b_01bb_excluded.{u, v}
            ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (5184 : ℝ) / 10000))
            ((by norm_num : (12705 : ℝ) / 10000 ≤ (2541 : ℝ) / 2000).trans he0)
            (he1.trans (by norm_num : (159 : ℝ) / 125 ≤ (12720 : ℝ) / 10000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · rcases le_total de ((2547 : ℝ) / 2000) with he1 | he0
        · exact b3b_02aa_excluded.{u, v}
            ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (5184 : ℝ) / 10000))
            ((by norm_num : (12720 : ℝ) / 10000 ≤ (159 : ℝ) / 125).trans he0)
            (he1.trans (by norm_num : (2547 : ℝ) / 2000 ≤ (12735 : ℝ) / 10000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b3b_02ab_excluded.{u, v}
            ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (5184 : ℝ) / 10000))
            ((by norm_num : (12735 : ℝ) / 10000 ≤ (2547 : ℝ) / 2000).trans he0)
            (he1.trans (by norm_num : (51 : ℝ) / 40 ≤ (12750 : ℝ) / 10000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    · rcases le_total de ((639 : ℝ) / 500) with he1 | he0
      · rcases le_total de ((2553 : ℝ) / 2000) with he1 | he0
        · exact b3b_02ba_excluded.{u, v}
            ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (5184 : ℝ) / 10000))
            ((by norm_num : (12750 : ℝ) / 10000 ≤ (51 : ℝ) / 40).trans he0)
            (he1.trans (by norm_num : (2553 : ℝ) / 2000 ≤ (12765 : ℝ) / 10000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b3b_02bb_excluded.{u, v}
            ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (5184 : ℝ) / 10000))
            ((by norm_num : (12765 : ℝ) / 10000 ≤ (2553 : ℝ) / 2000).trans he0)
            (he1.trans (by norm_num : (639 : ℝ) / 500 ≤ (12780 : ℝ) / 10000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · exact b3b_03aa_excluded.{u, v}
          ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
          (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (5184 : ℝ) / 10000))
          ((by norm_num : (12780 : ℝ) / 10000 ≤ (639 : ℝ) / 500).trans he0)
          (he1.trans (by norm_num : (2559 : ℝ) / 2000 ≤ (12795 : ℝ) / 10000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
  · rcases le_total de ((321 : ℝ) / 250) with he1 | he0
    · rcases le_total de ((513 : ℝ) / 400) with he1 | he0
      · rcases le_total de ((1281 : ℝ) / 1000) with he1 | he0
        · exact b3b_03ab_excluded.{u, v}
            ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (5184 : ℝ) / 10000))
            ((by norm_num : (12795 : ℝ) / 10000 ≤ (2559 : ℝ) / 2000).trans he0)
            (he1.trans (by norm_num : (1281 : ℝ) / 1000 ≤ (12810 : ℝ) / 10000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b3b_03ba_excluded.{u, v}
            ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (5184 : ℝ) / 10000))
            ((by norm_num : (12810 : ℝ) / 10000 ≤ (1281 : ℝ) / 1000).trans he0)
            (he1.trans (by norm_num : (513 : ℝ) / 400 ≤ (12825 : ℝ) / 10000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · exact b3b_03bb_excluded.{u, v}
          ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
          (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (5184 : ℝ) / 10000))
          ((by norm_num : (12825 : ℝ) / 10000 ≤ (513 : ℝ) / 400).trans he0)
          (he1.trans (by norm_num : (321 : ℝ) / 250 ≤ (12840 : ℝ) / 10000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    · rcases le_total de ((1287 : ℝ) / 1000) with he1 | he0
      · rcases le_total de ((2571 : ℝ) / 2000) with he1 | he0
        · exact b3b_04aa_excluded.{u, v}
            ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (5184 : ℝ) / 10000))
            ((by norm_num : (12840 : ℝ) / 10000 ≤ (321 : ℝ) / 250).trans he0)
            (he1.trans (by norm_num : (2571 : ℝ) / 2000 ≤ (12855 : ℝ) / 10000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b3b_04ab_excluded.{u, v}
            ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (5184 : ℝ) / 10000))
            ((by norm_num : (12855 : ℝ) / 10000 ≤ (2571 : ℝ) / 2000).trans he0)
            (he1.trans (by norm_num : (1287 : ℝ) / 1000 ≤ (12870 : ℝ) / 10000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · exact b3b_04ba_excluded.{u, v}
          ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
          (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (5184 : ℝ) / 10000))
          ((by norm_num : (12870 : ℝ) / 10000 ≤ (1287 : ℝ) / 1000).trans he0)
          (he1.trans (by norm_num : (2577 : ℝ) / 2000 ≤ (12885 : ℝ) / 10000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)

private lemma ising_bottom_slab_excluded_of_holes_sub6 {ds de : ℝ}
    (hs0 : (517 : ℝ) / 1000 ≤ ds) (hs1 : ds ≤ (324 : ℝ) / 625)
    (he0 : (2619 : ℝ) / 2000 ≤ de) (he1 : de ≤ (5277 : ℝ) / 4000)
    (hM : isingMixedODE.{u, v} 15 (by decide) ds de) : False := by
  rcases le_total de ((2631 : ℝ) / 2000) with he1 | he0
  · rcases le_total de ((21 : ℝ) / 16) with he1 | he0
    · rcases le_total ds ((5177 : ℝ) / 10000) with hs1 | hs0
      · rcases le_total de ((1311 : ℝ) / 1000) with he1 | he0
        · exact b3b_08aba_excluded.{u, v}
            ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
            hs1
            ((by norm_num : (13095 : ℝ) / 10000 ≤ (2619 : ℝ) / 2000).trans he0)
            (he1.trans (by norm_num : (1311 : ℝ) / 1000 ≤ (13110 : ℝ) / 10000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b3b_08baa_excluded.{u, v}
            ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
            hs1
            ((by norm_num : (13110 : ℝ) / 10000 ≤ (1311 : ℝ) / 1000).trans he0)
            (he1.trans (by norm_num : (21 : ℝ) / 16 ≤ (13125 : ℝ) / 10000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · rcases le_total de ((1311 : ℝ) / 1000) with he1 | he0
        · exact b3b_08abb_excluded.{u, v}
            hs0
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (5184 : ℝ) / 10000))
            ((by norm_num : (13095 : ℝ) / 10000 ≤ (2619 : ℝ) / 2000).trans he0)
            (he1.trans (by norm_num : (1311 : ℝ) / 1000 ≤ (13110 : ℝ) / 10000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b3b_08bab_excluded.{u, v}
            hs0
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (5184 : ℝ) / 10000))
            ((by norm_num : (13110 : ℝ) / 10000 ≤ (1311 : ℝ) / 1000).trans he0)
            (he1.trans (by norm_num : (21 : ℝ) / 16 ≤ (13125 : ℝ) / 10000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    · rcases le_total ds ((5177 : ℝ) / 10000) with hs1 | hs0
      · rcases le_total de ((657 : ℝ) / 500) with he1 | he0
        · exact b3b_08bba_excluded.{u, v}
            ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
            hs1
            ((by norm_num : (13125 : ℝ) / 10000 ≤ (21 : ℝ) / 16).trans he0)
            (he1.trans (by norm_num : (657 : ℝ) / 500 ≤ (13140 : ℝ) / 10000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b3b_09aaa_excluded.{u, v}
            ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
            hs1
            ((by norm_num : (13140 : ℝ) / 10000 ≤ (657 : ℝ) / 500).trans he0)
            (he1.trans (by norm_num : (2631 : ℝ) / 2000 ≤ (13155 : ℝ) / 10000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · rcases le_total de ((657 : ℝ) / 500) with he1 | he0
        · exact b3b_08bbb_excluded.{u, v}
            hs0
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (5184 : ℝ) / 10000))
            ((by norm_num : (13125 : ℝ) / 10000 ≤ (21 : ℝ) / 16).trans he0)
            (he1.trans (by norm_num : (657 : ℝ) / 500 ≤ (13140 : ℝ) / 10000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b3b_09aab_excluded.{u, v}
            hs0
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (5184 : ℝ) / 10000))
            ((by norm_num : (13140 : ℝ) / 10000 ≤ (657 : ℝ) / 500).trans he0)
            (he1.trans (by norm_num : (2631 : ℝ) / 2000 ≤ (13155 : ℝ) / 10000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
  · rcases le_total de ((2637 : ℝ) / 2000) with he1 | he0
    · rcases le_total ds ((5177 : ℝ) / 10000) with hs1 | hs0
      · rcases le_total de ((1317 : ℝ) / 1000) with he1 | he0
        · exact b3b_09aba_excluded.{u, v}
            ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
            hs1
            ((by norm_num : (13155 : ℝ) / 10000 ≤ (2631 : ℝ) / 2000).trans he0)
            (he1.trans (by norm_num : (1317 : ℝ) / 1000 ≤ (13170 : ℝ) / 10000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b3b_09baa_excluded.{u, v}
            ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
            hs1
            ((by norm_num : (13170 : ℝ) / 10000 ≤ (1317 : ℝ) / 1000).trans he0)
            (he1.trans (by norm_num : (2637 : ℝ) / 2000 ≤ (13185 : ℝ) / 10000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · rcases le_total de ((1317 : ℝ) / 1000) with he1 | he0
        · exact b3b_09abb_excluded.{u, v}
            hs0
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (5184 : ℝ) / 10000))
            ((by norm_num : (13155 : ℝ) / 10000 ≤ (2631 : ℝ) / 2000).trans he0)
            (he1.trans (by norm_num : (1317 : ℝ) / 1000 ≤ (13170 : ℝ) / 10000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b3b_09bab_excluded.{u, v}
            hs0
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (5184 : ℝ) / 10000))
            ((by norm_num : (13170 : ℝ) / 10000 ≤ (1317 : ℝ) / 1000).trans he0)
            (he1.trans (by norm_num : (2637 : ℝ) / 2000 ≤ (13185 : ℝ) / 10000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    · rcases le_total ds ((5177 : ℝ) / 10000) with hs1 | hs0
      · exact b3b_09bbaa_excluded.{u, v}
          ((by norm_num : (10340 : ℝ) / 20000 ≤ (517 : ℝ) / 1000).trans hs0)
          (hs1.trans (by norm_num : (5177 : ℝ) / 10000 ≤ (10354 : ℝ) / 20000))
          ((by norm_num : (26370 : ℝ) / 20000 ≤ (2637 : ℝ) / 2000).trans he0)
          (he1.trans (by norm_num : (5277 : ℝ) / 4000 ≤ (26385 : ℝ) / 20000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · exact b3b_09bbba_excluded.{u, v}
          ((by norm_num : (10354 : ℝ) / 20000 ≤ (5177 : ℝ) / 10000).trans hs0)
          (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (10368 : ℝ) / 20000))
          ((by norm_num : (26370 : ℝ) / 20000 ≤ (2637 : ℝ) / 2000).trans he0)
          (he1.trans (by norm_num : (5277 : ℝ) / 4000 ≤ (26385 : ℝ) / 20000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)

private lemma ising_bottom_slab_excluded_of_holes_sub7 {ds de : ℝ}
    (hs0 : (517 : ℝ) / 1000 ≤ ds) (hs1 : ds ≤ (324 : ℝ) / 625)
    (he0 : (5277 : ℝ) / 4000 ≤ de) (he1 : de ≤ (53 : ℝ) / 40)
    (hM : isingMixedODE.{u, v} 15 (by decide) ds de) : False := by
  rcases le_total de ((1057 : ℝ) / 800) with he1 | he0
  · rcases le_total ds ((5177 : ℝ) / 10000) with hs1 | hs0
    · rcases le_total ds ((10347 : ℝ) / 20000) with hs1 | hs0
      · rcases le_total de ((33 : ℝ) / 25) with he1 | he0
        · exact b3b_09bbaba_excluded.{u, v}
            ((by norm_num : (10340 : ℝ) / 20000 ≤ (517 : ℝ) / 1000).trans hs0)
            hs1
            ((by norm_num : (26385 : ℝ) / 20000 ≤ (5277 : ℝ) / 4000).trans he0)
            (he1.trans (by norm_num : (33 : ℝ) / 25 ≤ (26400 : ℝ) / 20000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b4_00aaa_excluded.{u, v}
            ((by norm_num : (10340 : ℝ) / 20000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (10347 : ℝ) / 20000 ≤ (10354 : ℝ) / 20000))
            ((by norm_num : (26400 : ℝ) / 20000 ≤ (33 : ℝ) / 25).trans he0)
            (he1.trans (by norm_num : (1057 : ℝ) / 800 ≤ (26425 : ℝ) / 20000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · rcases le_total de ((33 : ℝ) / 25) with he1 | he0
        · exact b3b_09bbabb_excluded.{u, v}
            hs0
            (hs1.trans (by norm_num : (5177 : ℝ) / 10000 ≤ (10354 : ℝ) / 20000))
            ((by norm_num : (26385 : ℝ) / 20000 ≤ (5277 : ℝ) / 4000).trans he0)
            (he1.trans (by norm_num : (33 : ℝ) / 25 ≤ (26400 : ℝ) / 20000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b4_00aaa_excluded.{u, v}
            ((by norm_num : (10340 : ℝ) / 20000 ≤ (10347 : ℝ) / 20000).trans hs0)
            (hs1.trans (by norm_num : (5177 : ℝ) / 10000 ≤ (10354 : ℝ) / 20000))
            ((by norm_num : (26400 : ℝ) / 20000 ≤ (33 : ℝ) / 25).trans he0)
            (he1.trans (by norm_num : (1057 : ℝ) / 800 ≤ (26425 : ℝ) / 20000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    · rcases le_total de ((2113 : ℝ) / 1600) with he1 | he0
      · rcases le_total ds ((10361 : ℝ) / 20000) with hs1 | hs0
        · rcases le_total de ((33 : ℝ) / 25) with he1 | he0
          · exact b3b_09bbbba_excluded.{u, v}
              ((by norm_num : (10354 : ℝ) / 20000 ≤ (5177 : ℝ) / 10000).trans hs0)
              hs1
              ((by norm_num : (26385 : ℝ) / 20000 ≤ (5277 : ℝ) / 4000).trans he0)
              (he1.trans (by norm_num : (33 : ℝ) / 25 ≤ (26400 : ℝ) / 20000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          · exact b4_00abaa_excluded.{u, v}
              ((by norm_num : (10354 : ℝ) / 20000 ≤ (5177 : ℝ) / 10000).trans hs0)
              hs1
              ((by norm_num : (26400 : ℝ) / 20000 ≤ (33 : ℝ) / 25).trans he0)
              (he1.trans (by norm_num : (2113 : ℝ) / 1600 ≤ (26425 : ℝ) / 20000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · rcases le_total de ((33 : ℝ) / 25) with he1 | he0
          · exact b3b_09bbbbb_excluded.{u, v}
              hs0
              (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (10368 : ℝ) / 20000))
              ((by norm_num : (26385 : ℝ) / 20000 ≤ (5277 : ℝ) / 4000).trans he0)
              (he1.trans (by norm_num : (33 : ℝ) / 25 ≤ (26400 : ℝ) / 20000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          · exact b4_00ababa_excluded.{u, v}
              ((by norm_num : (20722 : ℝ) / 40000 ≤ (10361 : ℝ) / 20000).trans hs0)
              (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (20736 : ℝ) / 40000))
              ((by norm_num : (52800 : ℝ) / 40000 ≤ (33 : ℝ) / 25).trans he0)
              (he1.trans (by norm_num : (2113 : ℝ) / 1600 ≤ (52825 : ℝ) / 40000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · rcases le_total ds ((10361 : ℝ) / 20000) with hs1 | hs0
        · exact b4_00abaa_excluded.{u, v}
            ((by norm_num : (10354 : ℝ) / 20000 ≤ (5177 : ℝ) / 10000).trans hs0)
            hs1
            ((by norm_num : (26400 : ℝ) / 20000 ≤ (2113 : ℝ) / 1600).trans he0)
            (he1.trans (by norm_num : (1057 : ℝ) / 800 ≤ (26425 : ℝ) / 20000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b4_00ababb_excluded.{u, v}
            ((by norm_num : (20722 : ℝ) / 40000 ≤ (10361 : ℝ) / 20000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (20736 : ℝ) / 40000))
            ((by norm_num : (52825 : ℝ) / 40000 ≤ (2113 : ℝ) / 1600).trans he0)
            (he1.trans (by norm_num : (1057 : ℝ) / 800 ≤ (52850 : ℝ) / 40000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
  · rcases le_total ds ((10361 : ℝ) / 20000) with hs1 | hs0
    · rcases le_total de ((1059 : ℝ) / 800) with he1 | he0
      · rcases le_total ds ((5177 : ℝ) / 10000) with hs1 | hs0
        · rcases le_total de ((529 : ℝ) / 400) with he1 | he0
          · exact b4_00aab_excluded.{u, v}
              ((by norm_num : (10340 : ℝ) / 20000 ≤ (517 : ℝ) / 1000).trans hs0)
              (hs1.trans (by norm_num : (5177 : ℝ) / 10000 ≤ (10354 : ℝ) / 20000))
              ((by norm_num : (26425 : ℝ) / 20000 ≤ (1057 : ℝ) / 800).trans he0)
              (he1.trans (by norm_num : (529 : ℝ) / 400 ≤ (26450 : ℝ) / 20000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          · exact b4_00baa_excluded.{u, v}
              ((by norm_num : (10340 : ℝ) / 20000 ≤ (517 : ℝ) / 1000).trans hs0)
              (hs1.trans (by norm_num : (5177 : ℝ) / 10000 ≤ (10354 : ℝ) / 20000))
              ((by norm_num : (26450 : ℝ) / 20000 ≤ (529 : ℝ) / 400).trans he0)
              (he1.trans (by norm_num : (1059 : ℝ) / 800 ≤ (26475 : ℝ) / 20000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · rcases le_total de ((529 : ℝ) / 400) with he1 | he0
          · exact b4_00abba_excluded.{u, v}
              ((by norm_num : (10354 : ℝ) / 20000 ≤ (5177 : ℝ) / 10000).trans hs0)
              hs1
              ((by norm_num : (26425 : ℝ) / 20000 ≤ (1057 : ℝ) / 800).trans he0)
              (he1.trans (by norm_num : (529 : ℝ) / 400 ≤ (26450 : ℝ) / 20000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          · exact b4_00bba_excluded.{u, v}
              ((by norm_num : (10354 : ℝ) / 20000 ≤ (5177 : ℝ) / 10000).trans hs0)
              (hs1.trans (by norm_num : (10361 : ℝ) / 20000 ≤ (10368 : ℝ) / 20000))
              ((by norm_num : (26450 : ℝ) / 20000 ≤ (529 : ℝ) / 400).trans he0)
              (he1.trans (by norm_num : (1059 : ℝ) / 800 ≤ (26475 : ℝ) / 20000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · rcases le_total ds ((5177 : ℝ) / 10000) with hs1 | hs0
        · exact b4_00bab_excluded.{u, v}
            ((by norm_num : (10340 : ℝ) / 20000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (5177 : ℝ) / 10000 ≤ (10354 : ℝ) / 20000))
            ((by norm_num : (26475 : ℝ) / 20000 ≤ (1059 : ℝ) / 800).trans he0)
            (he1.trans (by norm_num : (53 : ℝ) / 40 ≤ (26500 : ℝ) / 20000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b4_00bbb_excluded.{u, v}
            ((by norm_num : (10354 : ℝ) / 20000 ≤ (5177 : ℝ) / 10000).trans hs0)
            (hs1.trans (by norm_num : (10361 : ℝ) / 20000 ≤ (10368 : ℝ) / 20000))
            ((by norm_num : (26475 : ℝ) / 20000 ≤ (1059 : ℝ) / 800).trans he0)
            (he1.trans (by norm_num : (53 : ℝ) / 40 ≤ (26500 : ℝ) / 20000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    · rcases le_total de ((1059 : ℝ) / 800) with he1 | he0
      · rcases le_total de ((529 : ℝ) / 400) with he1 | he0
        · exact b4_00abbb_excluded.{u, v}
            hs0
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (10368 : ℝ) / 20000))
            ((by norm_num : (26425 : ℝ) / 20000 ≤ (1057 : ℝ) / 800).trans he0)
            (he1.trans (by norm_num : (529 : ℝ) / 400 ≤ (26450 : ℝ) / 20000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b4_00bba_excluded.{u, v}
            ((by norm_num : (10354 : ℝ) / 20000 ≤ (10361 : ℝ) / 20000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (10368 : ℝ) / 20000))
            ((by norm_num : (26450 : ℝ) / 20000 ≤ (529 : ℝ) / 400).trans he0)
            (he1.trans (by norm_num : (1059 : ℝ) / 800 ≤ (26475 : ℝ) / 20000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · exact b4_00bbb_excluded.{u, v}
          ((by norm_num : (10354 : ℝ) / 20000 ≤ (10361 : ℝ) / 20000).trans hs0)
          (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (10368 : ℝ) / 20000))
          ((by norm_num : (26475 : ℝ) / 20000 ≤ (1059 : ℝ) / 800).trans he0)
          (he1.trans (by norm_num : (53 : ℝ) / 40 ≤ (26500 : ℝ) / 20000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)

private lemma ising_bottom_slab_excluded_of_holes_sub8 {ds de : ℝ}
    (hs0 : (517 : ℝ) / 1000 ≤ ds) (hs1 : ds ≤ (324 : ℝ) / 625)
    (he0 : (1 : ℝ) / 2 ≤ de) (he1 : de ≤ (2499 : ℝ) / 2000)
    (hM : isingMixedODE.{u, v} 15 (by decide) ds de) : False := by
  rcases le_total de ((9 : ℝ) / 8) with he1 | he0
  · rcases le_total de ((17 : ℝ) / 20) with he1 | he0
    · exact ising_bottom_slab_excluded_of_holes_sub0.{u, v}
        hs0
        hs1
        he0
        he1
        hM
    · exact ising_bottom_slab_excluded_of_holes_sub1.{u, v}
        hs0
        hs1
        he0
        he1
        hM
  · rcases le_total de ((153 : ℝ) / 125) with he1 | he0
    · exact ising_bottom_slab_excluded_of_holes_sub2.{u, v}
        hs0
        hs1
        he0
        he1
        hM
    · exact ising_bottom_slab_excluded_of_holes_sub3.{u, v}
        hs0
        hs1
        he0
        he1
        hM

private lemma ising_bottom_slab_excluded_of_holes_sub9 {ds de : ℝ}
    (hs0 : (517 : ℝ) / 1000 ≤ ds) (hs1 : ds ≤ (324 : ℝ) / 625)
    (he0 : (2499 : ℝ) / 2000 ≤ de) (he1 : de ≤ (53 : ℝ) / 40)
    (hM : isingMixedODE.{u, v} 15 (by decide) ds de) : False := by
  rcases le_total de ((2577 : ℝ) / 2000) with he1 | he0
  · rcases le_total de ((1269 : ℝ) / 1000) with he1 | he0
    · exact ising_bottom_slab_excluded_of_holes_sub4.{u, v}
        hs0
        hs1
        he0
        he1
        hM
    · exact ising_bottom_slab_excluded_of_holes_sub5.{u, v}
        hs0
        hs1
        he0
        he1
        hM
  · rcases le_total de ((2619 : ℝ) / 2000) with he1 | he0
    · rcases le_total de ((1299 : ℝ) / 1000) with he1 | he0
      · rcases le_total de ((2589 : ℝ) / 2000) with he1 | he0
        · rcases le_total de ((2583 : ℝ) / 2000) with he1 | he0
          · rcases le_total de ((129 : ℝ) / 100) with he1 | he0
            · exact b3b_04bb_excluded.{u, v}
                ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
                (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (5184 : ℝ) / 10000))
                ((by norm_num : (12885 : ℝ) / 10000 ≤ (2577 : ℝ) / 2000).trans he0)
                (he1.trans (by norm_num : (129 : ℝ) / 100 ≤ (12900 : ℝ) / 10000))
                (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
            · exact b3b_05aa_excluded.{u, v}
                ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
                (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (5184 : ℝ) / 10000))
                ((by norm_num : (12900 : ℝ) / 10000 ≤ (129 : ℝ) / 100).trans he0)
                (he1.trans (by norm_num : (2583 : ℝ) / 2000 ≤ (12915 : ℝ) / 10000))
                (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          · rcases le_total de ((1293 : ℝ) / 1000) with he1 | he0
            · exact b3b_05ab_excluded.{u, v}
                ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
                (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (5184 : ℝ) / 10000))
                ((by norm_num : (12915 : ℝ) / 10000 ≤ (2583 : ℝ) / 2000).trans he0)
                (he1.trans (by norm_num : (1293 : ℝ) / 1000 ≤ (12930 : ℝ) / 10000))
                (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
            · exact b3b_05ba_excluded.{u, v}
                ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
                (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (5184 : ℝ) / 10000))
                ((by norm_num : (12930 : ℝ) / 10000 ≤ (1293 : ℝ) / 1000).trans he0)
                (he1.trans (by norm_num : (2589 : ℝ) / 2000 ≤ (12945 : ℝ) / 10000))
                (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · rcases le_total de ((519 : ℝ) / 400) with he1 | he0
          · rcases le_total de ((162 : ℝ) / 125) with he1 | he0
            · exact b3b_05bb_excluded.{u, v}
                ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
                (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (5184 : ℝ) / 10000))
                ((by norm_num : (12945 : ℝ) / 10000 ≤ (2589 : ℝ) / 2000).trans he0)
                (he1.trans (by norm_num : (162 : ℝ) / 125 ≤ (12960 : ℝ) / 10000))
                (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
            · exact b3b_06aa_excluded.{u, v}
                ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
                (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (5184 : ℝ) / 10000))
                ((by norm_num : (12960 : ℝ) / 10000 ≤ (162 : ℝ) / 125).trans he0)
                (he1.trans (by norm_num : (519 : ℝ) / 400 ≤ (12975 : ℝ) / 10000))
                (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          · exact b3b_06ab_excluded.{u, v}
              ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
              (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (5184 : ℝ) / 10000))
              ((by norm_num : (12975 : ℝ) / 10000 ≤ (519 : ℝ) / 400).trans he0)
              (he1.trans (by norm_num : (1299 : ℝ) / 1000 ≤ (12990 : ℝ) / 10000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · rcases le_total de ((261 : ℝ) / 200) with he1 | he0
        · rcases le_total de ((651 : ℝ) / 500) with he1 | he0
          · rcases le_total de ((2601 : ℝ) / 2000) with he1 | he0
            · exact b3b_06ba_excluded.{u, v}
                ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
                (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (5184 : ℝ) / 10000))
                ((by norm_num : (12990 : ℝ) / 10000 ≤ (1299 : ℝ) / 1000).trans he0)
                (he1.trans (by norm_num : (2601 : ℝ) / 2000 ≤ (13005 : ℝ) / 10000))
                (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
            · exact b3b_06bb_excluded.{u, v}
                ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
                (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (5184 : ℝ) / 10000))
                ((by norm_num : (13005 : ℝ) / 10000 ≤ (2601 : ℝ) / 2000).trans he0)
                (he1.trans (by norm_num : (651 : ℝ) / 500 ≤ (13020 : ℝ) / 10000))
                (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          · rcases le_total de ((2607 : ℝ) / 2000) with he1 | he0
            · exact b3b_07aa_excluded.{u, v}
                ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
                (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (5184 : ℝ) / 10000))
                ((by norm_num : (13020 : ℝ) / 10000 ≤ (651 : ℝ) / 500).trans he0)
                (he1.trans (by norm_num : (2607 : ℝ) / 2000 ≤ (13035 : ℝ) / 10000))
                (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
            · exact b3b_07ab_excluded.{u, v}
                ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
                (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (5184 : ℝ) / 10000))
                ((by norm_num : (13035 : ℝ) / 10000 ≤ (2607 : ℝ) / 2000).trans he0)
                (he1.trans (by norm_num : (261 : ℝ) / 200 ≤ (13050 : ℝ) / 10000))
                (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · rcases le_total de ((327 : ℝ) / 250) with he1 | he0
          · rcases le_total ds ((5177 : ℝ) / 10000) with hs1 | hs0
            · rcases le_total de ((2613 : ℝ) / 2000) with he1 | he0
              · exact b3b_07ba_excluded.{u, v}
                  ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
                  (hs1.trans (by norm_num : (5177 : ℝ) / 10000 ≤ (5184 : ℝ) / 10000))
                  ((by norm_num : (13050 : ℝ) / 10000 ≤ (261 : ℝ) / 200).trans he0)
                  (he1.trans (by norm_num : (2613 : ℝ) / 2000 ≤ (13065 : ℝ) / 10000))
                  (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
              · exact b3b_07bba_excluded.{u, v}
                  ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
                  hs1
                  ((by norm_num : (13065 : ℝ) / 10000 ≤ (2613 : ℝ) / 2000).trans he0)
                  (he1.trans (by norm_num : (327 : ℝ) / 250 ≤ (13080 : ℝ) / 10000))
                  (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
            · rcases le_total de ((2613 : ℝ) / 2000) with he1 | he0
              · exact b3b_07ba_excluded.{u, v}
                  ((by norm_num : (5170 : ℝ) / 10000 ≤ (5177 : ℝ) / 10000).trans hs0)
                  (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (5184 : ℝ) / 10000))
                  ((by norm_num : (13050 : ℝ) / 10000 ≤ (261 : ℝ) / 200).trans he0)
                  (he1.trans (by norm_num : (2613 : ℝ) / 2000 ≤ (13065 : ℝ) / 10000))
                  (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
              · exact b3b_07bbb_excluded.{u, v}
                  hs0
                  (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (5184 : ℝ) / 10000))
                  ((by norm_num : (13065 : ℝ) / 10000 ≤ (2613 : ℝ) / 2000).trans he0)
                  (he1.trans (by norm_num : (327 : ℝ) / 250 ≤ (13080 : ℝ) / 10000))
                  (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          · rcases le_total ds ((5177 : ℝ) / 10000) with hs1 | hs0
            · exact b3b_08aaa_excluded.{u, v}
                ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
                hs1
                ((by norm_num : (13080 : ℝ) / 10000 ≤ (327 : ℝ) / 250).trans he0)
                (he1.trans (by norm_num : (2619 : ℝ) / 2000 ≤ (13095 : ℝ) / 10000))
                (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
            · exact b3b_08aab_excluded.{u, v}
                hs0
                (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (5184 : ℝ) / 10000))
                ((by norm_num : (13080 : ℝ) / 10000 ≤ (327 : ℝ) / 250).trans he0)
                (he1.trans (by norm_num : (2619 : ℝ) / 2000 ≤ (13095 : ℝ) / 10000))
                (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    · rcases le_total de ((5277 : ℝ) / 4000) with he1 | he0
      · exact ising_bottom_slab_excluded_of_holes_sub6.{u, v}
          hs0
          hs1
          he0
          he1
          hM
      · exact ising_bottom_slab_excluded_of_holes_sub7.{u, v}
          hs0
          hs1
          he0
          he1
          hM

private lemma ising_bottom_slab_excluded_of_holes_sub10 {ds de : ℝ}
    (hs0 : (517 : ℝ) / 1000 ≤ ds) (hs1 : ds ≤ (324 : ℝ) / 625)
    (he0 : (53 : ℝ) / 40 ≤ de) (he1 : de ≤ (107 : ℝ) / 80)
    (hM : isingMixedODE.{u, v} 15 (by decide) ds de) : False := by
  rcases le_total de ((133 : ℝ) / 100) with he1 | he0
  · rcases le_total de ((531 : ℝ) / 400) with he1 | he0
    · rcases le_total ds ((5177 : ℝ) / 10000) with hs1 | hs0
      · rcases le_total de ((1061 : ℝ) / 800) with he1 | he0
        · exact b4_01aaa_excluded.{u, v}
            ((by norm_num : (10340 : ℝ) / 20000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (5177 : ℝ) / 10000 ≤ (10354 : ℝ) / 20000))
            ((by norm_num : (26500 : ℝ) / 20000 ≤ (53 : ℝ) / 40).trans he0)
            (he1.trans (by norm_num : (1061 : ℝ) / 800 ≤ (26525 : ℝ) / 20000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b4_01aab_excluded.{u, v}
            ((by norm_num : (10340 : ℝ) / 20000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (5177 : ℝ) / 10000 ≤ (10354 : ℝ) / 20000))
            ((by norm_num : (26525 : ℝ) / 20000 ≤ (1061 : ℝ) / 800).trans he0)
            (he1.trans (by norm_num : (531 : ℝ) / 400 ≤ (26550 : ℝ) / 20000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · rcases le_total de ((1061 : ℝ) / 800) with he1 | he0
        · exact b4_01aba_excluded.{u, v}
            ((by norm_num : (10354 : ℝ) / 20000 ≤ (5177 : ℝ) / 10000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (10368 : ℝ) / 20000))
            ((by norm_num : (26500 : ℝ) / 20000 ≤ (53 : ℝ) / 40).trans he0)
            (he1.trans (by norm_num : (1061 : ℝ) / 800 ≤ (26525 : ℝ) / 20000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b4_01abb_excluded.{u, v}
            ((by norm_num : (10354 : ℝ) / 20000 ≤ (5177 : ℝ) / 10000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (10368 : ℝ) / 20000))
            ((by norm_num : (26525 : ℝ) / 20000 ≤ (1061 : ℝ) / 800).trans he0)
            (he1.trans (by norm_num : (531 : ℝ) / 400 ≤ (26550 : ℝ) / 20000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    · rcases le_total ds ((5177 : ℝ) / 10000) with hs1 | hs0
      · exact b4_01ba_excluded.{u, v}
          ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
          hs1
          ((by norm_num : (13275 : ℝ) / 10000 ≤ (531 : ℝ) / 400).trans he0)
          (he1.trans (by norm_num : (133 : ℝ) / 100 ≤ (13300 : ℝ) / 10000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · rcases le_total de ((1063 : ℝ) / 800) with he1 | he0
        · exact b4_01bba_excluded.{u, v}
            ((by norm_num : (10354 : ℝ) / 20000 ≤ (5177 : ℝ) / 10000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (10368 : ℝ) / 20000))
            ((by norm_num : (26550 : ℝ) / 20000 ≤ (531 : ℝ) / 400).trans he0)
            (he1.trans (by norm_num : (1063 : ℝ) / 800 ≤ (26575 : ℝ) / 20000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b4_01bbb_excluded.{u, v}
            ((by norm_num : (10354 : ℝ) / 20000 ≤ (5177 : ℝ) / 10000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (10368 : ℝ) / 20000))
            ((by norm_num : (26575 : ℝ) / 20000 ≤ (1063 : ℝ) / 800).trans he0)
            (he1.trans (by norm_num : (133 : ℝ) / 100 ≤ (26600 : ℝ) / 20000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
  · rcases le_total de ((267 : ℝ) / 200) with he1 | he0
    · rcases le_total ds ((5177 : ℝ) / 10000) with hs1 | hs0
      · rcases le_total de ((533 : ℝ) / 400) with he1 | he0
        · exact b4_02aa_excluded.{u, v}
            ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
            hs1
            ((by norm_num : (13300 : ℝ) / 10000 ≤ (133 : ℝ) / 100).trans he0)
            (he1.trans (by norm_num : (533 : ℝ) / 400 ≤ (13325 : ℝ) / 10000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b4_02ba_excluded.{u, v}
            ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
            hs1
            ((by norm_num : (13325 : ℝ) / 10000 ≤ (533 : ℝ) / 400).trans he0)
            (he1.trans (by norm_num : (267 : ℝ) / 200 ≤ (13350 : ℝ) / 10000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · rcases le_total de ((533 : ℝ) / 400) with he1 | he0
        · exact b4_02ab_excluded.{u, v}
            hs0
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (5184 : ℝ) / 10000))
            ((by norm_num : (13300 : ℝ) / 10000 ≤ (133 : ℝ) / 100).trans he0)
            (he1.trans (by norm_num : (533 : ℝ) / 400 ≤ (13325 : ℝ) / 10000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b4_02bb_excluded.{u, v}
            hs0
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (5184 : ℝ) / 10000))
            ((by norm_num : (13325 : ℝ) / 10000 ≤ (533 : ℝ) / 400).trans he0)
            (he1.trans (by norm_num : (267 : ℝ) / 200 ≤ (13350 : ℝ) / 10000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    · rcases le_total ds ((5177 : ℝ) / 10000) with hs1 | hs0
      · exact b4_03aa_excluded.{u, v}
          ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
          hs1
          ((by norm_num : (13350 : ℝ) / 10000 ≤ (267 : ℝ) / 200).trans he0)
          (he1.trans (by norm_num : (107 : ℝ) / 80 ≤ (13375 : ℝ) / 10000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · exact b4_03ab_excluded.{u, v}
          hs0
          (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (5184 : ℝ) / 10000))
          ((by norm_num : (13350 : ℝ) / 10000 ≤ (267 : ℝ) / 200).trans he0)
          (he1.trans (by norm_num : (107 : ℝ) / 80 ≤ (13375 : ℝ) / 10000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)

private lemma ising_bottom_slab_excluded_of_holes_sub11 {ds de : ℝ}
    (hs0 : (517 : ℝ) / 1000 ≤ ds) (hs1 : ds ≤ (324 : ℝ) / 625)
    (he0 : (107 : ℝ) / 80 ≤ de) (he1 : de ≤ (271 : ℝ) / 200)
    (hM : isingMixedODE.{u, v} 15 (by decide) ds de) : False := by
  rcases le_total de ((539 : ℝ) / 400) with he1 | he0
  · rcases le_total de ((537 : ℝ) / 400) with he1 | he0
    · rcases le_total de ((67 : ℝ) / 50) with he1 | he0
      · exact b4_03b_excluded.{u, v}
          ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
          (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (5184 : ℝ) / 10000))
          ((by norm_num : (13375 : ℝ) / 10000 ≤ (107 : ℝ) / 80).trans he0)
          (he1.trans (by norm_num : (67 : ℝ) / 50 ≤ (13400 : ℝ) / 10000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · exact b4_04a_excluded.{u, v}
          ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
          (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (5184 : ℝ) / 10000))
          ((by norm_num : (13400 : ℝ) / 10000 ≤ (67 : ℝ) / 50).trans he0)
          (he1.trans (by norm_num : (537 : ℝ) / 400 ≤ (13425 : ℝ) / 10000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    · rcases le_total ds ((5177 : ℝ) / 10000) with hs1 | hs0
      · rcases le_total de ((269 : ℝ) / 200) with he1 | he0
        · exact b4_04b_excluded.{u, v}
            ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (5177 : ℝ) / 10000 ≤ (5184 : ℝ) / 10000))
            ((by norm_num : (13425 : ℝ) / 10000 ≤ (537 : ℝ) / 400).trans he0)
            (he1.trans (by norm_num : (269 : ℝ) / 200 ≤ (13450 : ℝ) / 10000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b4_05aa_excluded.{u, v}
            ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
            hs1
            ((by norm_num : (13450 : ℝ) / 10000 ≤ (269 : ℝ) / 200).trans he0)
            (he1.trans (by norm_num : (539 : ℝ) / 400 ≤ (13475 : ℝ) / 10000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · rcases le_total de ((269 : ℝ) / 200) with he1 | he0
        · exact b4_04b_excluded.{u, v}
            ((by norm_num : (5170 : ℝ) / 10000 ≤ (5177 : ℝ) / 10000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (5184 : ℝ) / 10000))
            ((by norm_num : (13425 : ℝ) / 10000 ≤ (537 : ℝ) / 400).trans he0)
            (he1.trans (by norm_num : (269 : ℝ) / 200 ≤ (13450 : ℝ) / 10000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b4_05ab_excluded.{u, v}
            hs0
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (5184 : ℝ) / 10000))
            ((by norm_num : (13450 : ℝ) / 10000 ≤ (269 : ℝ) / 200).trans he0)
            (he1.trans (by norm_num : (539 : ℝ) / 400 ≤ (13475 : ℝ) / 10000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
  · rcases le_total de ((541 : ℝ) / 400) with he1 | he0
    · rcases le_total ds ((5177 : ℝ) / 10000) with hs1 | hs0
      · rcases le_total de ((27 : ℝ) / 20) with he1 | he0
        · exact b4_05ba_excluded.{u, v}
            ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
            hs1
            ((by norm_num : (13475 : ℝ) / 10000 ≤ (539 : ℝ) / 400).trans he0)
            (he1.trans (by norm_num : (27 : ℝ) / 20 ≤ (13500 : ℝ) / 10000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b4_06aa_excluded.{u, v}
            ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
            hs1
            ((by norm_num : (13500 : ℝ) / 10000 ≤ (27 : ℝ) / 20).trans he0)
            (he1.trans (by norm_num : (541 : ℝ) / 400 ≤ (13525 : ℝ) / 10000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · rcases le_total de ((27 : ℝ) / 20) with he1 | he0
        · exact b4_05bb_excluded.{u, v}
            hs0
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (5184 : ℝ) / 10000))
            ((by norm_num : (13475 : ℝ) / 10000 ≤ (539 : ℝ) / 400).trans he0)
            (he1.trans (by norm_num : (27 : ℝ) / 20 ≤ (13500 : ℝ) / 10000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b4_06ab_excluded.{u, v}
            hs0
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (5184 : ℝ) / 10000))
            ((by norm_num : (13500 : ℝ) / 10000 ≤ (27 : ℝ) / 20).trans he0)
            (he1.trans (by norm_num : (541 : ℝ) / 400 ≤ (13525 : ℝ) / 10000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    · rcases le_total ds ((5177 : ℝ) / 10000) with hs1 | hs0
      · exact b4_06ba_excluded.{u, v}
          ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
          hs1
          ((by norm_num : (13525 : ℝ) / 10000 ≤ (541 : ℝ) / 400).trans he0)
          (he1.trans (by norm_num : (271 : ℝ) / 200 ≤ (13550 : ℝ) / 10000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · exact b4_06bb_excluded.{u, v}
          hs0
          (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (5184 : ℝ) / 10000))
          ((by norm_num : (13525 : ℝ) / 10000 ≤ (541 : ℝ) / 400).trans he0)
          (he1.trans (by norm_num : (271 : ℝ) / 200 ≤ (13550 : ℝ) / 10000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)

private lemma ising_bottom_slab_excluded_of_holes_sub12 {ds de : ℝ}
    (hs0 : (517 : ℝ) / 1000 ≤ ds) (hs1 : ds ≤ (324 : ℝ) / 625)
    (he0 : (271 : ℝ) / 200 ≤ de) (he1 : de ≤ (273 : ℝ) / 200)
    (hM : isingMixedODE.{u, v} 15 (by decide) ds de) : False := by
  rcases le_total de ((1089 : ℝ) / 800) with he1 | he0
  · rcases le_total de ((1087 : ℝ) / 800) with he1 | he0
    · rcases le_total ds ((5177 : ℝ) / 10000) with hs1 | hs0
      · rcases le_total de ((543 : ℝ) / 400) with he1 | he0
        · exact b4_07aa_excluded.{u, v}
            ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
            hs1
            ((by norm_num : (13550 : ℝ) / 10000 ≤ (271 : ℝ) / 200).trans he0)
            (he1.trans (by norm_num : (543 : ℝ) / 400 ≤ (13575 : ℝ) / 10000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b4_07ba_excluded.{u, v}
            ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
            hs1
            ((by norm_num : (13575 : ℝ) / 10000 ≤ (543 : ℝ) / 400).trans he0)
            (he1.trans (by norm_num : (1087 : ℝ) / 800 ≤ (13600 : ℝ) / 10000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · rcases le_total de ((543 : ℝ) / 400) with he1 | he0
        · exact b4_07ab_excluded.{u, v}
            hs0
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (5184 : ℝ) / 10000))
            ((by norm_num : (13550 : ℝ) / 10000 ≤ (271 : ℝ) / 200).trans he0)
            (he1.trans (by norm_num : (543 : ℝ) / 400 ≤ (13575 : ℝ) / 10000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b4_07bba_excluded.{u, v}
            ((by norm_num : (10354 : ℝ) / 20000 ≤ (5177 : ℝ) / 10000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (10368 : ℝ) / 20000))
            ((by norm_num : (27150 : ℝ) / 20000 ≤ (543 : ℝ) / 400).trans he0)
            (he1.trans (by norm_num : (1087 : ℝ) / 800 ≤ (27175 : ℝ) / 20000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    · rcases le_total ds ((5177 : ℝ) / 10000) with hs1 | hs0
      · rcases le_total de ((34 : ℝ) / 25) with he1 | he0
        · exact b4_07ba_excluded.{u, v}
            ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
            hs1
            ((by norm_num : (13575 : ℝ) / 10000 ≤ (1087 : ℝ) / 800).trans he0)
            (he1.trans (by norm_num : (34 : ℝ) / 25 ≤ (13600 : ℝ) / 10000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b4_08aa_excluded.{u, v}
            ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
            hs1
            ((by norm_num : (13600 : ℝ) / 10000 ≤ (34 : ℝ) / 25).trans he0)
            (he1.trans (by norm_num : (1089 : ℝ) / 800 ≤ (13625 : ℝ) / 10000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · rcases le_total de ((34 : ℝ) / 25) with he1 | he0
        · exact b4_07bbb_excluded.{u, v}
            ((by norm_num : (10354 : ℝ) / 20000 ≤ (5177 : ℝ) / 10000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (10368 : ℝ) / 20000))
            ((by norm_num : (27175 : ℝ) / 20000 ≤ (1087 : ℝ) / 800).trans he0)
            (he1.trans (by norm_num : (34 : ℝ) / 25 ≤ (27200 : ℝ) / 20000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b4_08aba_excluded.{u, v}
            ((by norm_num : (10354 : ℝ) / 20000 ≤ (5177 : ℝ) / 10000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (10368 : ℝ) / 20000))
            ((by norm_num : (27200 : ℝ) / 20000 ≤ (34 : ℝ) / 25).trans he0)
            (he1.trans (by norm_num : (1089 : ℝ) / 800 ≤ (27225 : ℝ) / 20000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
  · rcases le_total de ((1091 : ℝ) / 800) with he1 | he0
    · rcases le_total ds ((5177 : ℝ) / 10000) with hs1 | hs0
      · rcases le_total de ((109 : ℝ) / 80) with he1 | he0
        · exact b4_08aa_excluded.{u, v}
            ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
            hs1
            ((by norm_num : (13600 : ℝ) / 10000 ≤ (1089 : ℝ) / 800).trans he0)
            (he1.trans (by norm_num : (109 : ℝ) / 80 ≤ (13625 : ℝ) / 10000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b4_08ba_excluded.{u, v}
            ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
            hs1
            ((by norm_num : (13625 : ℝ) / 10000 ≤ (109 : ℝ) / 80).trans he0)
            (he1.trans (by norm_num : (1091 : ℝ) / 800 ≤ (13650 : ℝ) / 10000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · rcases le_total de ((109 : ℝ) / 80) with he1 | he0
        · exact b4_08abb_excluded.{u, v}
            ((by norm_num : (10354 : ℝ) / 20000 ≤ (5177 : ℝ) / 10000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (10368 : ℝ) / 20000))
            ((by norm_num : (27225 : ℝ) / 20000 ≤ (1089 : ℝ) / 800).trans he0)
            (he1.trans (by norm_num : (109 : ℝ) / 80 ≤ (27250 : ℝ) / 20000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b4_08bba_excluded.{u, v}
            ((by norm_num : (10354 : ℝ) / 20000 ≤ (5177 : ℝ) / 10000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (10368 : ℝ) / 20000))
            ((by norm_num : (27250 : ℝ) / 20000 ≤ (109 : ℝ) / 80).trans he0)
            (he1.trans (by norm_num : (1091 : ℝ) / 800 ≤ (27275 : ℝ) / 20000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    · rcases le_total ds ((5177 : ℝ) / 10000) with hs1 | hs0
      · exact b4_08ba_excluded.{u, v}
          ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
          hs1
          ((by norm_num : (13625 : ℝ) / 10000 ≤ (1091 : ℝ) / 800).trans he0)
          (he1.trans (by norm_num : (273 : ℝ) / 200 ≤ (13650 : ℝ) / 10000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · exact b4_08bbb_excluded.{u, v}
          ((by norm_num : (10354 : ℝ) / 20000 ≤ (5177 : ℝ) / 10000).trans hs0)
          (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (10368 : ℝ) / 20000))
          ((by norm_num : (27275 : ℝ) / 20000 ≤ (1091 : ℝ) / 800).trans he0)
          (he1.trans (by norm_num : (273 : ℝ) / 200 ≤ (27300 : ℝ) / 20000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)

private lemma ising_bottom_slab_excluded_of_holes_sub13 {ds de : ℝ}
    (hs0 : (517 : ℝ) / 1000 ≤ ds) (hs1 : ds ≤ (324 : ℝ) / 625)
    (he0 : (273 : ℝ) / 200 ≤ de) (he1 : de ≤ (549 : ℝ) / 400)
    (hM : isingMixedODE.{u, v} 15 (by decide) ds de) : False := by
  rcases le_total de ((219 : ℝ) / 160) with he1 | he0
  · rcases le_total de ((547 : ℝ) / 400) with he1 | he0
    · rcases le_total ds ((5177 : ℝ) / 10000) with hs1 | hs0
      · exact b4_09aa_excluded.{u, v}
          ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
          hs1
          ((by norm_num : (13650 : ℝ) / 10000 ≤ (273 : ℝ) / 200).trans he0)
          (he1.trans (by norm_num : (547 : ℝ) / 400 ≤ (13675 : ℝ) / 10000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · rcases le_total de ((1093 : ℝ) / 800) with he1 | he0
        · exact b4_09aba_excluded.{u, v}
            ((by norm_num : (10354 : ℝ) / 20000 ≤ (5177 : ℝ) / 10000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (10368 : ℝ) / 20000))
            ((by norm_num : (27300 : ℝ) / 20000 ≤ (273 : ℝ) / 200).trans he0)
            (he1.trans (by norm_num : (1093 : ℝ) / 800 ≤ (27325 : ℝ) / 20000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b4_09abb_excluded.{u, v}
            ((by norm_num : (10354 : ℝ) / 20000 ≤ (5177 : ℝ) / 10000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (10368 : ℝ) / 20000))
            ((by norm_num : (27325 : ℝ) / 20000 ≤ (1093 : ℝ) / 800).trans he0)
            (he1.trans (by norm_num : (547 : ℝ) / 400 ≤ (27350 : ℝ) / 20000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    · rcases le_total ds ((5177 : ℝ) / 10000) with hs1 | hs0
      · exact b4_09ba_excluded.{u, v}
          ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
          hs1
          ((by norm_num : (13675 : ℝ) / 10000 ≤ (547 : ℝ) / 400).trans he0)
          (he1.trans (by norm_num : (219 : ℝ) / 160 ≤ (13700 : ℝ) / 10000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · exact b4_09bba_excluded.{u, v}
          ((by norm_num : (10354 : ℝ) / 20000 ≤ (5177 : ℝ) / 10000).trans hs0)
          (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (10368 : ℝ) / 20000))
          ((by norm_num : (27350 : ℝ) / 20000 ≤ (547 : ℝ) / 400).trans he0)
          (he1.trans (by norm_num : (219 : ℝ) / 160 ≤ (27375 : ℝ) / 20000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
  · rcases le_total de ((1097 : ℝ) / 800) with he1 | he0
    · rcases le_total ds ((5177 : ℝ) / 10000) with hs1 | hs0
      · rcases le_total de ((137 : ℝ) / 100) with he1 | he0
        · exact b4_09ba_excluded.{u, v}
            ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
            hs1
            ((by norm_num : (13675 : ℝ) / 10000 ≤ (219 : ℝ) / 160).trans he0)
            (he1.trans (by norm_num : (137 : ℝ) / 100 ≤ (13700 : ℝ) / 10000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b4_10aa_excluded.{u, v}
            ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
            hs1
            ((by norm_num : (13700 : ℝ) / 10000 ≤ (137 : ℝ) / 100).trans he0)
            (he1.trans (by norm_num : (1097 : ℝ) / 800 ≤ (13725 : ℝ) / 10000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · rcases le_total de ((137 : ℝ) / 100) with he1 | he0
        · exact b4_09bbb_excluded.{u, v}
            ((by norm_num : (10354 : ℝ) / 20000 ≤ (5177 : ℝ) / 10000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (10368 : ℝ) / 20000))
            ((by norm_num : (27375 : ℝ) / 20000 ≤ (219 : ℝ) / 160).trans he0)
            (he1.trans (by norm_num : (137 : ℝ) / 100 ≤ (27400 : ℝ) / 20000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b4_10aba_excluded.{u, v}
            ((by norm_num : (10354 : ℝ) / 20000 ≤ (5177 : ℝ) / 10000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (10368 : ℝ) / 20000))
            ((by norm_num : (27400 : ℝ) / 20000 ≤ (137 : ℝ) / 100).trans he0)
            (he1.trans (by norm_num : (1097 : ℝ) / 800 ≤ (27425 : ℝ) / 20000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    · rcases le_total ds ((5177 : ℝ) / 10000) with hs1 | hs0
      · exact b4_10aa_excluded.{u, v}
          ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
          hs1
          ((by norm_num : (13700 : ℝ) / 10000 ≤ (1097 : ℝ) / 800).trans he0)
          (he1.trans (by norm_num : (549 : ℝ) / 400 ≤ (13725 : ℝ) / 10000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · exact b4_10abb_excluded.{u, v}
          ((by norm_num : (10354 : ℝ) / 20000 ≤ (5177 : ℝ) / 10000).trans hs0)
          (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (10368 : ℝ) / 20000))
          ((by norm_num : (27425 : ℝ) / 20000 ≤ (1097 : ℝ) / 800).trans he0)
          (he1.trans (by norm_num : (549 : ℝ) / 400 ≤ (27450 : ℝ) / 20000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)

private lemma ising_bottom_slab_excluded_of_holes_sub14 {ds de : ℝ}
    (hs0 : (517 : ℝ) / 1000 ≤ ds) (hs1 : ds ≤ (324 : ℝ) / 625)
    (he0 : (549 : ℝ) / 400 ≤ de) (he1 : de ≤ (11017 : ℝ) / 8000)
    (hM : isingMixedODE.{u, v} 15 (by decide) ds de) : False := by
  rcases le_total de ((66017 : ℝ) / 48000) with he1 | he0
  · rcases le_total ds ((5177 : ℝ) / 10000) with hs1 | hs0
    · rcases le_total de ((2199 : ℝ) / 1600) with he1 | he0
      · rcases le_total ds ((10347 : ℝ) / 20000) with hs1 | hs0
        · rcases le_total de ((1099 : ℝ) / 800) with he1 | he0
          · exact b4_10baa_excluded.{u, v}
              ((by norm_num : (10340 : ℝ) / 20000 ≤ (517 : ℝ) / 1000).trans hs0)
              (hs1.trans (by norm_num : (10347 : ℝ) / 20000 ≤ (10354 : ℝ) / 20000))
              ((by norm_num : (27450 : ℝ) / 20000 ≤ (549 : ℝ) / 400).trans he0)
              (he1.trans (by norm_num : (1099 : ℝ) / 800 ≤ (27475 : ℝ) / 20000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          · exact b4_10babaa_excluded.{u, v}
              ((by norm_num : (20680 : ℝ) / 40000 ≤ (517 : ℝ) / 1000).trans hs0)
              (hs1.trans (by norm_num : (10347 : ℝ) / 20000 ≤ (20694 : ℝ) / 40000))
              ((by norm_num : (54950 : ℝ) / 40000 ≤ (1099 : ℝ) / 800).trans he0)
              (he1.trans (by norm_num : (2199 : ℝ) / 1600 ≤ (54975 : ℝ) / 40000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · rcases le_total de ((1099 : ℝ) / 800) with he1 | he0
          · exact b4_10baa_excluded.{u, v}
              ((by norm_num : (10340 : ℝ) / 20000 ≤ (10347 : ℝ) / 20000).trans hs0)
              (hs1.trans (by norm_num : (5177 : ℝ) / 10000 ≤ (10354 : ℝ) / 20000))
              ((by norm_num : (27450 : ℝ) / 20000 ≤ (549 : ℝ) / 400).trans he0)
              (he1.trans (by norm_num : (1099 : ℝ) / 800 ≤ (27475 : ℝ) / 20000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          · exact b4_10babb_excluded.{u, v}
              hs0
              (hs1.trans (by norm_num : (5177 : ℝ) / 10000 ≤ (10354 : ℝ) / 20000))
              ((by norm_num : (27475 : ℝ) / 20000 ≤ (1099 : ℝ) / 800).trans he0)
              (he1.trans (by norm_num : (2199 : ℝ) / 1600 ≤ (27500 : ℝ) / 20000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · rcases le_total ds ((10347 : ℝ) / 20000) with hs1 | hs0
        · rcases le_total de ((11 : ℝ) / 8) with he1 | he0
          · exact b4_10babab_excluded.{u, v}
              ((by norm_num : (20680 : ℝ) / 40000 ≤ (517 : ℝ) / 1000).trans hs0)
              (hs1.trans (by norm_num : (10347 : ℝ) / 20000 ≤ (20694 : ℝ) / 40000))
              ((by norm_num : (54975 : ℝ) / 40000 ≤ (2199 : ℝ) / 1600).trans he0)
              (he1.trans (by norm_num : (11 : ℝ) / 8 ≤ (55000 : ℝ) / 40000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          · exact b5a_00_excluded.{u, v}
              ((by norm_num : (31020 : ℝ) / 60000 ≤ (517 : ℝ) / 1000).trans hs0)
              (hs1.trans (by norm_num : (10347 : ℝ) / 20000 ≤ (31062 : ℝ) / 60000))
              ((by norm_num : (82500 : ℝ) / 60000 ≤ (11 : ℝ) / 8).trans he0)
              (he1.trans (by norm_num : (66017 : ℝ) / 48000 ≤ (82585 : ℝ) / 60000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · rcases le_total de ((11 : ℝ) / 8) with he1 | he0
          · exact b4_10babb_excluded.{u, v}
              hs0
              (hs1.trans (by norm_num : (5177 : ℝ) / 10000 ≤ (10354 : ℝ) / 20000))
              ((by norm_num : (27475 : ℝ) / 20000 ≤ (2199 : ℝ) / 1600).trans he0)
              (he1.trans (by norm_num : (11 : ℝ) / 8 ≤ (27500 : ℝ) / 20000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          · exact b5a_00_excluded.{u, v}
              ((by norm_num : (31020 : ℝ) / 60000 ≤ (10347 : ℝ) / 20000).trans hs0)
              (hs1.trans (by norm_num : (5177 : ℝ) / 10000 ≤ (31062 : ℝ) / 60000))
              ((by norm_num : (82500 : ℝ) / 60000 ≤ (11 : ℝ) / 8).trans he0)
              (he1.trans (by norm_num : (66017 : ℝ) / 48000 ≤ (82585 : ℝ) / 60000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    · rcases le_total de ((2199 : ℝ) / 1600) with he1 | he0
      · rcases le_total ds ((10361 : ℝ) / 20000) with hs1 | hs0
        · rcases le_total de ((1099 : ℝ) / 800) with he1 | he0
          · exact b4_10bbaa_excluded.{u, v}
              ((by norm_num : (10354 : ℝ) / 20000 ≤ (5177 : ℝ) / 10000).trans hs0)
              hs1
              ((by norm_num : (27450 : ℝ) / 20000 ≤ (549 : ℝ) / 400).trans he0)
              (he1.trans (by norm_num : (1099 : ℝ) / 800 ≤ (27475 : ℝ) / 20000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          · exact b4_10bbba_excluded.{u, v}
              ((by norm_num : (10354 : ℝ) / 20000 ≤ (5177 : ℝ) / 10000).trans hs0)
              hs1
              ((by norm_num : (27475 : ℝ) / 20000 ≤ (1099 : ℝ) / 800).trans he0)
              (he1.trans (by norm_num : (2199 : ℝ) / 1600 ≤ (27500 : ℝ) / 20000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · rcases le_total de ((1099 : ℝ) / 800) with he1 | he0
          · exact b4_10bbab_excluded.{u, v}
              hs0
              (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (10368 : ℝ) / 20000))
              ((by norm_num : (27450 : ℝ) / 20000 ≤ (549 : ℝ) / 400).trans he0)
              (he1.trans (by norm_num : (1099 : ℝ) / 800 ≤ (27475 : ℝ) / 20000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          · exact b4_10bbbba_excluded.{u, v}
              ((by norm_num : (20722 : ℝ) / 40000 ≤ (10361 : ℝ) / 20000).trans hs0)
              (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (20736 : ℝ) / 40000))
              ((by norm_num : (54950 : ℝ) / 40000 ≤ (1099 : ℝ) / 800).trans he0)
              (he1.trans (by norm_num : (2199 : ℝ) / 1600 ≤ (54975 : ℝ) / 40000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · rcases le_total ds ((10361 : ℝ) / 20000) with hs1 | hs0
        · rcases le_total de ((11 : ℝ) / 8) with he1 | he0
          · exact b4_10bbba_excluded.{u, v}
              ((by norm_num : (10354 : ℝ) / 20000 ≤ (5177 : ℝ) / 10000).trans hs0)
              hs1
              ((by norm_num : (27475 : ℝ) / 20000 ≤ (2199 : ℝ) / 1600).trans he0)
              (he1.trans (by norm_num : (11 : ℝ) / 8 ≤ (27500 : ℝ) / 20000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          · exact b5ar_00aa_excluded.{u, v}
              ((by norm_num : (62124 : ℝ) / 120000 ≤ (5177 : ℝ) / 10000).trans hs0)
              (hs1.trans (by norm_num : (10361 : ℝ) / 20000 ≤ (62166 : ℝ) / 120000))
              ((by norm_num : (165000 : ℝ) / 120000 ≤ (11 : ℝ) / 8).trans he0)
              (he1.trans (by norm_num : (66017 : ℝ) / 48000 ≤ (165085 : ℝ) / 120000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · rcases le_total de ((11 : ℝ) / 8) with he1 | he0
          · exact b4_10bbbbb_excluded.{u, v}
              ((by norm_num : (20722 : ℝ) / 40000 ≤ (10361 : ℝ) / 20000).trans hs0)
              (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (20736 : ℝ) / 40000))
              ((by norm_num : (54975 : ℝ) / 40000 ≤ (2199 : ℝ) / 1600).trans he0)
              (he1.trans (by norm_num : (11 : ℝ) / 8 ≤ (55000 : ℝ) / 40000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          · exact b5ar_00aba_excluded.{u, v}
              ((by norm_num : (124332 : ℝ) / 240000 ≤ (10361 : ℝ) / 20000).trans hs0)
              (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (124416 : ℝ) / 240000))
              ((by norm_num : (330000 : ℝ) / 240000 ≤ (11 : ℝ) / 8).trans he0)
              (he1.trans (by norm_num : (66017 : ℝ) / 48000 ≤ (330085 : ℝ) / 240000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
  · rcases le_total ds ((10361 : ℝ) / 20000) with hs1 | hs0
    · rcases le_total de ((16517 : ℝ) / 12000) with he1 | he0
      · rcases le_total ds ((5177 : ℝ) / 10000) with hs1 | hs0
        · exact b5a_00_excluded.{u, v}
            ((by norm_num : (31020 : ℝ) / 60000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (5177 : ℝ) / 10000 ≤ (31062 : ℝ) / 60000))
            ((by norm_num : (82500 : ℝ) / 60000 ≤ (66017 : ℝ) / 48000).trans he0)
            (he1.trans (by norm_num : (16517 : ℝ) / 12000 ≤ (82585 : ℝ) / 60000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · rcases le_total de ((33017 : ℝ) / 24000) with he1 | he0
          · exact b5ar_00aa_excluded.{u, v}
              ((by norm_num : (62124 : ℝ) / 120000 ≤ (5177 : ℝ) / 10000).trans hs0)
              (hs1.trans (by norm_num : (10361 : ℝ) / 20000 ≤ (62166 : ℝ) / 120000))
              ((by norm_num : (165000 : ℝ) / 120000 ≤ (66017 : ℝ) / 48000).trans he0)
              (he1.trans (by norm_num : (33017 : ℝ) / 24000 ≤ (165085 : ℝ) / 120000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          · exact b5ar_00b_excluded.{u, v}
              ((by norm_num : (62124 : ℝ) / 120000 ≤ (5177 : ℝ) / 10000).trans hs0)
              (hs1.trans (by norm_num : (10361 : ℝ) / 20000 ≤ (62208 : ℝ) / 120000))
              ((by norm_num : (165085 : ℝ) / 120000 ≤ (33017 : ℝ) / 24000).trans he0)
              (he1.trans (by norm_num : (16517 : ℝ) / 12000 ≤ (165170 : ℝ) / 120000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · rcases le_total ds ((5177 : ℝ) / 10000) with hs1 | hs0
        · exact b5a_01_excluded.{u, v}
            ((by norm_num : (31020 : ℝ) / 60000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (5177 : ℝ) / 10000 ≤ (31062 : ℝ) / 60000))
            ((by norm_num : (82585 : ℝ) / 60000 ≤ (16517 : ℝ) / 12000).trans he0)
            (he1.trans (by norm_num : (11017 : ℝ) / 8000 ≤ (82670 : ℝ) / 60000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b5ar_01a_excluded.{u, v}
            ((by norm_num : (62124 : ℝ) / 120000 ≤ (5177 : ℝ) / 10000).trans hs0)
            (hs1.trans (by norm_num : (10361 : ℝ) / 20000 ≤ (62208 : ℝ) / 120000))
            ((by norm_num : (165170 : ℝ) / 120000 ≤ (16517 : ℝ) / 12000).trans he0)
            (he1.trans (by norm_num : (11017 : ℝ) / 8000 ≤ (165255 : ℝ) / 120000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    · rcases le_total de ((16517 : ℝ) / 12000) with he1 | he0
      · rcases le_total de ((33017 : ℝ) / 24000) with he1 | he0
        · exact b5ar_00abb_excluded.{u, v}
            ((by norm_num : (124332 : ℝ) / 240000 ≤ (10361 : ℝ) / 20000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (124416 : ℝ) / 240000))
            ((by norm_num : (330085 : ℝ) / 240000 ≤ (66017 : ℝ) / 48000).trans he0)
            (he1.trans (by norm_num : (33017 : ℝ) / 24000 ≤ (330170 : ℝ) / 240000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b5ar_00b_excluded.{u, v}
            ((by norm_num : (62124 : ℝ) / 120000 ≤ (10361 : ℝ) / 20000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (62208 : ℝ) / 120000))
            ((by norm_num : (165085 : ℝ) / 120000 ≤ (33017 : ℝ) / 24000).trans he0)
            (he1.trans (by norm_num : (16517 : ℝ) / 12000 ≤ (165170 : ℝ) / 120000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · exact b5ar_01a_excluded.{u, v}
          ((by norm_num : (62124 : ℝ) / 120000 ≤ (10361 : ℝ) / 20000).trans hs0)
          (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (62208 : ℝ) / 120000))
          ((by norm_num : (165170 : ℝ) / 120000 ≤ (16517 : ℝ) / 12000).trans he0)
          (he1.trans (by norm_num : (11017 : ℝ) / 8000 ≤ (165255 : ℝ) / 120000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)

private lemma ising_bottom_slab_excluded_of_holes_sub15 (P : BottomSlabHoles.{u, v}) {ds de : ℝ}
    (hs0 : (517 : ℝ) / 1000 ≤ ds) (hs1 : ds ≤ (324 : ℝ) / 625)
    (he0 : (11017 : ℝ) / 8000 ≤ de) (he1 : de ≤ (66391 : ℝ) / 48000)
    (hM : isingMixedODE.{u, v} 15 (by decide) ds de) : False := by
  rcases le_total de ((11051 : ℝ) / 8000) with he1 | he0
  · rcases le_total de ((5517 : ℝ) / 4000) with he1 | he0
    · rcases le_total ds ((5177 : ℝ) / 10000) with hs1 | hs0
      · rcases le_total de ((8267 : ℝ) / 6000) with he1 | he0
        · exact b5a_01_excluded.{u, v}
            ((by norm_num : (31020 : ℝ) / 60000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (5177 : ℝ) / 10000 ≤ (31062 : ℝ) / 60000))
            ((by norm_num : (82585 : ℝ) / 60000 ≤ (11017 : ℝ) / 8000).trans he0)
            (he1.trans (by norm_num : (8267 : ℝ) / 6000 ≤ (82670 : ℝ) / 60000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b5a_02_excluded.{u, v}
            ((by norm_num : (31020 : ℝ) / 60000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (5177 : ℝ) / 10000 ≤ (31062 : ℝ) / 60000))
            ((by norm_num : (82670 : ℝ) / 60000 ≤ (8267 : ℝ) / 6000).trans he0)
            (he1.trans (by norm_num : (5517 : ℝ) / 4000 ≤ (82755 : ℝ) / 60000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · rcases le_total de ((8267 : ℝ) / 6000) with he1 | he0
        · exact b5ar_01b_excluded.{u, v}
            ((by norm_num : (62124 : ℝ) / 120000 ≤ (5177 : ℝ) / 10000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (62208 : ℝ) / 120000))
            ((by norm_num : (165255 : ℝ) / 120000 ≤ (11017 : ℝ) / 8000).trans he0)
            (he1.trans (by norm_num : (8267 : ℝ) / 6000 ≤ (165340 : ℝ) / 120000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b5ar_02_excluded.{u, v}
            ((by norm_num : (31062 : ℝ) / 60000 ≤ (5177 : ℝ) / 10000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (31104 : ℝ) / 60000))
            ((by norm_num : (82670 : ℝ) / 60000 ≤ (8267 : ℝ) / 6000).trans he0)
            (he1.trans (by norm_num : (5517 : ℝ) / 4000 ≤ (82755 : ℝ) / 60000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    · rcases le_total ds ((5177 : ℝ) / 10000) with hs1 | hs0
      · rcases le_total de ((2071 : ℝ) / 1500) with he1 | he0
        · exact b5a_03_excluded.{u, v}
            ((by norm_num : (31020 : ℝ) / 60000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (5177 : ℝ) / 10000 ≤ (31062 : ℝ) / 60000))
            ((by norm_num : (82755 : ℝ) / 60000 ≤ (5517 : ℝ) / 4000).trans he0)
            (he1.trans (by norm_num : (2071 : ℝ) / 1500 ≤ (82840 : ℝ) / 60000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b5a_04_excluded.{u, v}
            ((by norm_num : (31020 : ℝ) / 60000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (5177 : ℝ) / 10000 ≤ (31062 : ℝ) / 60000))
            ((by norm_num : (82840 : ℝ) / 60000 ≤ (2071 : ℝ) / 1500).trans he0)
            (he1.trans (by norm_num : (11051 : ℝ) / 8000 ≤ (82925 : ℝ) / 60000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · rcases le_total de ((2071 : ℝ) / 1500) with he1 | he0
        · exact b5ar_03_excluded.{u, v}
            ((by norm_num : (31062 : ℝ) / 60000 ≤ (5177 : ℝ) / 10000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (31104 : ℝ) / 60000))
            ((by norm_num : (82755 : ℝ) / 60000 ≤ (5517 : ℝ) / 4000).trans he0)
            (he1.trans (by norm_num : (2071 : ℝ) / 1500 ≤ (82840 : ℝ) / 60000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b5ar_04a_excluded.{u, v}
            ((by norm_num : (62124 : ℝ) / 120000 ≤ (5177 : ℝ) / 10000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (62208 : ℝ) / 120000))
            ((by norm_num : (165680 : ℝ) / 120000 ≤ (2071 : ℝ) / 1500).trans he0)
            (he1.trans (by norm_num : (11051 : ℝ) / 8000 ≤ (165765 : ℝ) / 120000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
  · rcases le_total ds ((5177 : ℝ) / 10000) with hs1 | hs0
    · rcases le_total de ((33187 : ℝ) / 24000) with he1 | he0
      · rcases le_total ds ((10347 : ℝ) / 20000) with hs1 | hs0
        · rcases le_total de ((3317 : ℝ) / 2400) with he1 | he0
          · exact b5a_04_excluded.{u, v}
              ((by norm_num : (31020 : ℝ) / 60000 ≤ (517 : ℝ) / 1000).trans hs0)
              (hs1.trans (by norm_num : (10347 : ℝ) / 20000 ≤ (31062 : ℝ) / 60000))
              ((by norm_num : (82840 : ℝ) / 60000 ≤ (11051 : ℝ) / 8000).trans he0)
              (he1.trans (by norm_num : (3317 : ℝ) / 2400 ≤ (82925 : ℝ) / 60000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          · exact b5a5sh_00_excluded.{u, v}
              ((by norm_num : (62040 : ℝ) / 120000 ≤ (517 : ℝ) / 1000).trans hs0)
              (hs1.trans (by norm_num : (10347 : ℝ) / 20000 ≤ (62082 : ℝ) / 120000))
              ((by norm_num : (165850 : ℝ) / 120000 ≤ (3317 : ℝ) / 2400).trans he0)
              (he1.trans (by norm_num : (33187 : ℝ) / 24000 ≤ (165935 : ℝ) / 120000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · rcases le_total de ((3317 : ℝ) / 2400) with he1 | he0
          · exact b5a_04_excluded.{u, v}
              ((by norm_num : (31020 : ℝ) / 60000 ≤ (10347 : ℝ) / 20000).trans hs0)
              (hs1.trans (by norm_num : (5177 : ℝ) / 10000 ≤ (31062 : ℝ) / 60000))
              ((by norm_num : (82840 : ℝ) / 60000 ≤ (11051 : ℝ) / 8000).trans he0)
              (he1.trans (by norm_num : (3317 : ℝ) / 2400 ≤ (82925 : ℝ) / 60000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          · exact b5a5r_00_excluded.{u, v}
              ((by norm_num : (62082 : ℝ) / 120000 ≤ (10347 : ℝ) / 20000).trans hs0)
              (hs1.trans (by norm_num : (5177 : ℝ) / 10000 ≤ (62124 : ℝ) / 120000))
              ((by norm_num : (165850 : ℝ) / 120000 ≤ (3317 : ℝ) / 2400).trans he0)
              (he1.trans (by norm_num : (33187 : ℝ) / 24000 ≤ (165935 : ℝ) / 120000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · rcases le_total ds ((10347 : ℝ) / 20000) with hs1 | hs0
        · exact b5a5sh_01_excluded.{u, v}
            ((by norm_num : (62040 : ℝ) / 120000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (10347 : ℝ) / 20000 ≤ (62082 : ℝ) / 120000))
            ((by norm_num : (165935 : ℝ) / 120000 ≤ (33187 : ℝ) / 24000).trans he0)
            (he1.trans (by norm_num : (66391 : ℝ) / 48000 ≤ (166020 : ℝ) / 120000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact P.hole3
            hs0
            hs1
            he0
            (he1.trans (by norm_num : (66391 : ℝ) / 48000 ≤ (2767 : ℝ) / 2000))
            hM
    · rcases le_total de ((33187 : ℝ) / 24000) with he1 | he0
      · rcases le_total de ((3317 : ℝ) / 2400) with he1 | he0
        · exact b5ar_04b_excluded.{u, v}
            ((by norm_num : (62124 : ℝ) / 120000 ≤ (5177 : ℝ) / 10000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (62208 : ℝ) / 120000))
            ((by norm_num : (165765 : ℝ) / 120000 ≤ (11051 : ℝ) / 8000).trans he0)
            (he1.trans (by norm_num : (3317 : ℝ) / 2400 ≤ (165850 : ℝ) / 120000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b5art5_00a_excluded.{u, v}
            ((by norm_num : (62124 : ℝ) / 120000 ≤ (5177 : ℝ) / 10000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (62208 : ℝ) / 120000))
            ((by norm_num : (165850 : ℝ) / 120000 ≤ (3317 : ℝ) / 2400).trans he0)
            (he1.trans (by norm_num : (33187 : ℝ) / 24000 ≤ (165935 : ℝ) / 120000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · rcases le_total ds ((10361 : ℝ) / 20000) with hs1 | hs0
        · exact b5art5_00ba_excluded.{u, v}
            ((by norm_num : (62124 : ℝ) / 120000 ≤ (5177 : ℝ) / 10000).trans hs0)
            (hs1.trans (by norm_num : (10361 : ℝ) / 20000 ≤ (62166 : ℝ) / 120000))
            ((by norm_num : (165935 : ℝ) / 120000 ≤ (33187 : ℝ) / 24000).trans he0)
            (he1.trans (by norm_num : (66391 : ℝ) / 48000 ≤ (166020 : ℝ) / 120000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b5art5_00bba_excluded.{u, v}
            ((by norm_num : (124332 : ℝ) / 240000 ≤ (10361 : ℝ) / 20000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (124416 : ℝ) / 240000))
            ((by norm_num : (331870 : ℝ) / 240000 ≤ (33187 : ℝ) / 24000).trans he0)
            (he1.trans (by norm_num : (66391 : ℝ) / 48000 ≤ (331955 : ℝ) / 240000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)

private lemma ising_bottom_slab_excluded_of_holes_sub16 (P : BottomSlabHoles.{u, v}) {ds de : ℝ}
    (hs0 : (517 : ℝ) / 1000 ≤ ds) (hs1 : ds ≤ (324 : ℝ) / 625)
    (he0 : (66391 : ℝ) / 48000 ≤ de) (he1 : de ≤ (5551 : ℝ) / 4000)
    (hM : isingMixedODE.{u, v} 15 (by decide) ds de) : False := by
  rcases le_total de ((11083 : ℝ) / 8000) with he1 | he0
  · rcases le_total ds ((10361 : ℝ) / 20000) with hs1 | hs0
    · rcases le_total ds ((5177 : ℝ) / 10000) with hs1 | hs0
      · rcases le_total de ((22151 : ℝ) / 16000) with he1 | he0
        · rcases le_total ds ((10347 : ℝ) / 20000) with hs1 | hs0
          · rcases le_total de ((2767 : ℝ) / 2000) with he1 | he0
            · exact b5a5sh_01_excluded.{u, v}
                ((by norm_num : (62040 : ℝ) / 120000 ≤ (517 : ℝ) / 1000).trans hs0)
                (hs1.trans (by norm_num : (10347 : ℝ) / 20000 ≤ (62082 : ℝ) / 120000))
                ((by norm_num : (165935 : ℝ) / 120000 ≤ (66391 : ℝ) / 48000).trans he0)
                (he1.trans (by norm_num : (2767 : ℝ) / 2000 ≤ (166020 : ℝ) / 120000))
                (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
            · exact b5bl_00_excluded.{u, v}
                ((by norm_num : (41360 : ℝ) / 80000 ≤ (517 : ℝ) / 1000).trans hs0)
                (hs1.trans (by norm_num : (10347 : ℝ) / 20000 ≤ (41416 : ℝ) / 80000))
                ((by norm_num : (110680 : ℝ) / 80000 ≤ (2767 : ℝ) / 2000).trans he0)
                (he1.trans (by norm_num : (22151 : ℝ) / 16000 ≤ (110755 : ℝ) / 80000))
                (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          · rcases le_total de ((2767 : ℝ) / 2000) with he1 | he0
            · exact P.hole3
                hs0
                hs1
                ((by norm_num : (33187 : ℝ) / 24000 ≤ (66391 : ℝ) / 48000).trans he0)
                he1
                hM
            · exact b5bl_00_excluded.{u, v}
                ((by norm_num : (41360 : ℝ) / 80000 ≤ (10347 : ℝ) / 20000).trans hs0)
                (hs1.trans (by norm_num : (5177 : ℝ) / 10000 ≤ (41416 : ℝ) / 80000))
                ((by norm_num : (110680 : ℝ) / 80000 ≤ (2767 : ℝ) / 2000).trans he0)
                (he1.trans (by norm_num : (22151 : ℝ) / 16000 ≤ (110755 : ℝ) / 80000))
                (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b5bl_01_excluded.{u, v}
            ((by norm_num : (41360 : ℝ) / 80000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (5177 : ℝ) / 10000 ≤ (41416 : ℝ) / 80000))
            ((by norm_num : (110755 : ℝ) / 80000 ≤ (22151 : ℝ) / 16000).trans he0)
            (he1.trans (by norm_num : (11083 : ℝ) / 8000 ≤ (110830 : ℝ) / 80000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · rcases le_total de ((22151 : ℝ) / 16000) with he1 | he0
        · rcases le_total de ((2767 : ℝ) / 2000) with he1 | he0
          · exact b5art5_00ba_excluded.{u, v}
              ((by norm_num : (62124 : ℝ) / 120000 ≤ (5177 : ℝ) / 10000).trans hs0)
              (hs1.trans (by norm_num : (10361 : ℝ) / 20000 ≤ (62166 : ℝ) / 120000))
              ((by norm_num : (165935 : ℝ) / 120000 ≤ (66391 : ℝ) / 48000).trans he0)
              (he1.trans (by norm_num : (2767 : ℝ) / 2000 ≤ (166020 : ℝ) / 120000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          · exact b5bl_04a_excluded.{u, v}
              ((by norm_num : (41416 : ℝ) / 80000 ≤ (5177 : ℝ) / 10000).trans hs0)
              (hs1.trans (by norm_num : (10361 : ℝ) / 20000 ≤ (41444 : ℝ) / 80000))
              ((by norm_num : (110680 : ℝ) / 80000 ≤ (2767 : ℝ) / 2000).trans he0)
              (he1.trans (by norm_num : (22151 : ℝ) / 16000 ≤ (110755 : ℝ) / 80000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b5bl_05a_excluded.{u, v}
            ((by norm_num : (41416 : ℝ) / 80000 ≤ (5177 : ℝ) / 10000).trans hs0)
            (hs1.trans (by norm_num : (10361 : ℝ) / 20000 ≤ (41444 : ℝ) / 80000))
            ((by norm_num : (110755 : ℝ) / 80000 ≤ (22151 : ℝ) / 16000).trans he0)
            (he1.trans (by norm_num : (11083 : ℝ) / 8000 ≤ (110830 : ℝ) / 80000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    · rcases le_total de ((44287 : ℝ) / 32000) with he1 | he0
      · rcases le_total ds ((20729 : ℝ) / 40000) with hs1 | hs0
        · rcases le_total de ((2767 : ℝ) / 2000) with he1 | he0
          · exact b5art5_00bbb_excluded.{u, v}
              ((by norm_num : (124332 : ℝ) / 240000 ≤ (10361 : ℝ) / 20000).trans hs0)
              (hs1.trans (by norm_num : (20729 : ℝ) / 40000 ≤ (124416 : ℝ) / 240000))
              ((by norm_num : (331955 : ℝ) / 240000 ≤ (66391 : ℝ) / 48000).trans he0)
              (he1.trans (by norm_num : (2767 : ℝ) / 2000 ≤ (332040 : ℝ) / 240000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          · exact b5bl_04baa_excluded.{u, v}
              ((by norm_num : (82888 : ℝ) / 160000 ≤ (10361 : ℝ) / 20000).trans hs0)
              (hs1.trans (by norm_num : (20729 : ℝ) / 40000 ≤ (82916 : ℝ) / 160000))
              ((by norm_num : (221360 : ℝ) / 160000 ≤ (2767 : ℝ) / 2000).trans he0)
              (he1.trans (by norm_num : (44287 : ℝ) / 32000 ≤ (221435 : ℝ) / 160000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · rcases le_total de ((2767 : ℝ) / 2000) with he1 | he0
          · exact b5art5_00bbb_excluded.{u, v}
              ((by norm_num : (124332 : ℝ) / 240000 ≤ (20729 : ℝ) / 40000).trans hs0)
              (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (124416 : ℝ) / 240000))
              ((by norm_num : (331955 : ℝ) / 240000 ≤ (66391 : ℝ) / 48000).trans he0)
              (he1.trans (by norm_num : (2767 : ℝ) / 2000 ≤ (332040 : ℝ) / 240000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          · exact b5bl_04bab_excluded.{u, v}
              ((by norm_num : (82916 : ℝ) / 160000 ≤ (20729 : ℝ) / 40000).trans hs0)
              (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (82944 : ℝ) / 160000))
              ((by norm_num : (221360 : ℝ) / 160000 ≤ (2767 : ℝ) / 2000).trans he0)
              (he1.trans (by norm_num : (44287 : ℝ) / 32000 ≤ (221435 : ℝ) / 160000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · rcases le_total de ((22151 : ℝ) / 16000) with he1 | he0
        · exact b5bl_04bb_excluded.{u, v}
            ((by norm_num : (82888 : ℝ) / 160000 ≤ (10361 : ℝ) / 20000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (82944 : ℝ) / 160000))
            ((by norm_num : (221435 : ℝ) / 160000 ≤ (44287 : ℝ) / 32000).trans he0)
            (he1.trans (by norm_num : (22151 : ℝ) / 16000 ≤ (221510 : ℝ) / 160000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b5bl_05b_excluded.{u, v}
            ((by norm_num : (41444 : ℝ) / 80000 ≤ (10361 : ℝ) / 20000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (41472 : ℝ) / 80000))
            ((by norm_num : (110755 : ℝ) / 80000 ≤ (22151 : ℝ) / 16000).trans he0)
            (he1.trans (by norm_num : (11083 : ℝ) / 8000 ≤ (110830 : ℝ) / 80000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
  · rcases le_total ds ((10361 : ℝ) / 20000) with hs1 | hs0
    · rcases le_total de ((5549 : ℝ) / 4000) with he1 | he0
      · rcases le_total ds ((5177 : ℝ) / 10000) with hs1 | hs0
        · rcases le_total de ((22181 : ℝ) / 16000) with he1 | he0
          · exact b5bl_02_excluded.{u, v}
              ((by norm_num : (41360 : ℝ) / 80000 ≤ (517 : ℝ) / 1000).trans hs0)
              (hs1.trans (by norm_num : (5177 : ℝ) / 10000 ≤ (41416 : ℝ) / 80000))
              ((by norm_num : (110830 : ℝ) / 80000 ≤ (11083 : ℝ) / 8000).trans he0)
              (he1.trans (by norm_num : (22181 : ℝ) / 16000 ≤ (110905 : ℝ) / 80000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          · exact b5bl_03_excluded.{u, v}
              ((by norm_num : (41360 : ℝ) / 80000 ≤ (517 : ℝ) / 1000).trans hs0)
              (hs1.trans (by norm_num : (5177 : ℝ) / 10000 ≤ (41416 : ℝ) / 80000))
              ((by norm_num : (110905 : ℝ) / 80000 ≤ (22181 : ℝ) / 16000).trans he0)
              (he1.trans (by norm_num : (5549 : ℝ) / 4000 ≤ (110980 : ℝ) / 80000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · rcases le_total de ((22181 : ℝ) / 16000) with he1 | he0
          · exact b5bl_06a_excluded.{u, v}
              ((by norm_num : (41416 : ℝ) / 80000 ≤ (5177 : ℝ) / 10000).trans hs0)
              (hs1.trans (by norm_num : (10361 : ℝ) / 20000 ≤ (41444 : ℝ) / 80000))
              ((by norm_num : (110830 : ℝ) / 80000 ≤ (11083 : ℝ) / 8000).trans he0)
              (he1.trans (by norm_num : (22181 : ℝ) / 16000 ≤ (110905 : ℝ) / 80000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          · exact b5bl_07a_excluded.{u, v}
              ((by norm_num : (41416 : ℝ) / 80000 ≤ (5177 : ℝ) / 10000).trans hs0)
              (hs1.trans (by norm_num : (10361 : ℝ) / 20000 ≤ (41444 : ℝ) / 80000))
              ((by norm_num : (110905 : ℝ) / 80000 ≤ (22181 : ℝ) / 16000).trans he0)
              (he1.trans (by norm_num : (5549 : ℝ) / 4000 ≤ (110980 : ℝ) / 80000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · rcases le_total ds ((5177 : ℝ) / 10000) with hs1 | hs0
        · exact b5bm_00_excluded.{u, v}
            ((by norm_num : (10340 : ℝ) / 20000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (5177 : ℝ) / 10000 ≤ (10354 : ℝ) / 20000))
            ((by norm_num : (27745 : ℝ) / 20000 ≤ (5549 : ℝ) / 4000).trans he0)
            (he1.trans (by norm_num : (5551 : ℝ) / 4000 ≤ (27765 : ℝ) / 20000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b5bm_01a_excluded.{u, v}
            ((by norm_num : (10354 : ℝ) / 20000 ≤ (5177 : ℝ) / 10000).trans hs0)
            hs1
            ((by norm_num : (27745 : ℝ) / 20000 ≤ (5549 : ℝ) / 4000).trans he0)
            (he1.trans (by norm_num : (5551 : ℝ) / 4000 ≤ (27765 : ℝ) / 20000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    · rcases le_total de ((5549 : ℝ) / 4000) with he1 | he0
      · rcases le_total de ((22181 : ℝ) / 16000) with he1 | he0
        · exact b5bl_06b_excluded.{u, v}
            ((by norm_num : (41444 : ℝ) / 80000 ≤ (10361 : ℝ) / 20000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (41472 : ℝ) / 80000))
            ((by norm_num : (110830 : ℝ) / 80000 ≤ (11083 : ℝ) / 8000).trans he0)
            (he1.trans (by norm_num : (22181 : ℝ) / 16000 ≤ (110905 : ℝ) / 80000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b5bl_07b_excluded.{u, v}
            ((by norm_num : (41444 : ℝ) / 80000 ≤ (10361 : ℝ) / 20000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (41472 : ℝ) / 80000))
            ((by norm_num : (110905 : ℝ) / 80000 ≤ (22181 : ℝ) / 16000).trans he0)
            (he1.trans (by norm_num : (5549 : ℝ) / 4000 ≤ (110980 : ℝ) / 80000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · exact b5bm_01ba_excluded.{u, v}
          hs0
          (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (10368 : ℝ) / 20000))
          ((by norm_num : (27745 : ℝ) / 20000 ≤ (5549 : ℝ) / 4000).trans he0)
          (he1.trans (by norm_num : (5551 : ℝ) / 4000 ≤ (27755 : ℝ) / 20000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)

private lemma ising_bottom_slab_excluded_of_holes_sub17 {ds de : ℝ}
    (hs0 : (517 : ℝ) / 1000 ≤ ds) (hs1 : ds ≤ (324 : ℝ) / 625)
    (he0 : (5551 : ℝ) / 4000 ≤ de) (he1 : de ≤ (2783 : ℝ) / 2000)
    (hM : isingMixedODE.{u, v} 15 (by decide) ds de) : False := by
  rcases le_total de ((11119 : ℝ) / 8000) with he1 | he0
  · rcases le_total ds ((10361 : ℝ) / 20000) with hs1 | hs0
    · rcases le_total de ((889 : ℝ) / 640) with he1 | he0
      · rcases le_total ds ((5177 : ℝ) / 10000) with hs1 | hs0
        · rcases le_total de ((5553 : ℝ) / 4000) with he1 | he0
          · exact b5bm_00_excluded.{u, v}
              ((by norm_num : (10340 : ℝ) / 20000 ≤ (517 : ℝ) / 1000).trans hs0)
              (hs1.trans (by norm_num : (5177 : ℝ) / 10000 ≤ (10354 : ℝ) / 20000))
              ((by norm_num : (27745 : ℝ) / 20000 ≤ (5551 : ℝ) / 4000).trans he0)
              (he1.trans (by norm_num : (5553 : ℝ) / 4000 ≤ (27765 : ℝ) / 20000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          · exact b5bh_00_excluded.{u, v}
              ((by norm_num : (41360 : ℝ) / 80000 ≤ (517 : ℝ) / 1000).trans hs0)
              (hs1.trans (by norm_num : (5177 : ℝ) / 10000 ≤ (41416 : ℝ) / 80000))
              ((by norm_num : (111060 : ℝ) / 80000 ≤ (5553 : ℝ) / 4000).trans he0)
              (he1.trans (by norm_num : (889 : ℝ) / 640 ≤ (111125 : ℝ) / 80000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · rcases le_total de ((5553 : ℝ) / 4000) with he1 | he0
          · exact b5bm_01a_excluded.{u, v}
              ((by norm_num : (10354 : ℝ) / 20000 ≤ (5177 : ℝ) / 10000).trans hs0)
              hs1
              ((by norm_num : (27745 : ℝ) / 20000 ≤ (5551 : ℝ) / 4000).trans he0)
              (he1.trans (by norm_num : (5553 : ℝ) / 4000 ≤ (27765 : ℝ) / 20000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          · exact b5bh_04a_excluded.{u, v}
              ((by norm_num : (41416 : ℝ) / 80000 ≤ (5177 : ℝ) / 10000).trans hs0)
              (hs1.trans (by norm_num : (10361 : ℝ) / 20000 ≤ (41444 : ℝ) / 80000))
              ((by norm_num : (111060 : ℝ) / 80000 ≤ (5553 : ℝ) / 4000).trans he0)
              (he1.trans (by norm_num : (889 : ℝ) / 640 ≤ (111125 : ℝ) / 80000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · rcases le_total ds ((5177 : ℝ) / 10000) with hs1 | hs0
        · exact b5bh_01_excluded.{u, v}
            ((by norm_num : (41360 : ℝ) / 80000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (5177 : ℝ) / 10000 ≤ (41416 : ℝ) / 80000))
            ((by norm_num : (111125 : ℝ) / 80000 ≤ (889 : ℝ) / 640).trans he0)
            (he1.trans (by norm_num : (11119 : ℝ) / 8000 ≤ (111190 : ℝ) / 80000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b5bh_05_excluded.{u, v}
            ((by norm_num : (41416 : ℝ) / 80000 ≤ (5177 : ℝ) / 10000).trans hs0)
            (hs1.trans (by norm_num : (10361 : ℝ) / 20000 ≤ (41472 : ℝ) / 80000))
            ((by norm_num : (111125 : ℝ) / 80000 ≤ (889 : ℝ) / 640).trans he0)
            (he1.trans (by norm_num : (11119 : ℝ) / 8000 ≤ (111190 : ℝ) / 80000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    · rcases le_total de ((889 : ℝ) / 640) with he1 | he0
      · rcases le_total de ((5553 : ℝ) / 4000) with he1 | he0
        · exact b5bm_01bb_excluded.{u, v}
            hs0
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (10368 : ℝ) / 20000))
            ((by norm_num : (27755 : ℝ) / 20000 ≤ (5551 : ℝ) / 4000).trans he0)
            (he1.trans (by norm_num : (5553 : ℝ) / 4000 ≤ (27765 : ℝ) / 20000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b5bh_04b_excluded.{u, v}
            ((by norm_num : (41444 : ℝ) / 80000 ≤ (10361 : ℝ) / 20000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (41472 : ℝ) / 80000))
            ((by norm_num : (111060 : ℝ) / 80000 ≤ (5553 : ℝ) / 4000).trans he0)
            (he1.trans (by norm_num : (889 : ℝ) / 640 ≤ (111125 : ℝ) / 80000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · exact b5bh_05_excluded.{u, v}
          ((by norm_num : (41416 : ℝ) / 80000 ≤ (10361 : ℝ) / 20000).trans hs0)
          (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (41472 : ℝ) / 80000))
          ((by norm_num : (111125 : ℝ) / 80000 ≤ (889 : ℝ) / 640).trans he0)
          (he1.trans (by norm_num : (11119 : ℝ) / 8000 ≤ (111190 : ℝ) / 80000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
  · rcases le_total ds ((10361 : ℝ) / 20000) with hs1 | hs0
    · rcases le_total ds ((5177 : ℝ) / 10000) with hs1 | hs0
      · rcases le_total de ((22251 : ℝ) / 16000) with he1 | he0
        · exact b5bh_02_excluded.{u, v}
            ((by norm_num : (41360 : ℝ) / 80000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (5177 : ℝ) / 10000 ≤ (41416 : ℝ) / 80000))
            ((by norm_num : (111190 : ℝ) / 80000 ≤ (11119 : ℝ) / 8000).trans he0)
            (he1.trans (by norm_num : (22251 : ℝ) / 16000 ≤ (111255 : ℝ) / 80000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b5bh_03_excluded.{u, v}
            ((by norm_num : (41360 : ℝ) / 80000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (5177 : ℝ) / 10000 ≤ (41416 : ℝ) / 80000))
            ((by norm_num : (111255 : ℝ) / 80000 ≤ (22251 : ℝ) / 16000).trans he0)
            (he1.trans (by norm_num : (2783 : ℝ) / 2000 ≤ (111320 : ℝ) / 80000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · rcases le_total de ((22251 : ℝ) / 16000) with he1 | he0
        · exact b5bh_06a_excluded.{u, v}
            ((by norm_num : (41416 : ℝ) / 80000 ≤ (5177 : ℝ) / 10000).trans hs0)
            (hs1.trans (by norm_num : (10361 : ℝ) / 20000 ≤ (41444 : ℝ) / 80000))
            ((by norm_num : (111190 : ℝ) / 80000 ≤ (11119 : ℝ) / 8000).trans he0)
            (he1.trans (by norm_num : (22251 : ℝ) / 16000 ≤ (111255 : ℝ) / 80000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b5bh_07a_excluded.{u, v}
            ((by norm_num : (41416 : ℝ) / 80000 ≤ (5177 : ℝ) / 10000).trans hs0)
            (hs1.trans (by norm_num : (10361 : ℝ) / 20000 ≤ (41444 : ℝ) / 80000))
            ((by norm_num : (111255 : ℝ) / 80000 ≤ (22251 : ℝ) / 16000).trans he0)
            (he1.trans (by norm_num : (2783 : ℝ) / 2000 ≤ (111320 : ℝ) / 80000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    · rcases le_total de ((8903 : ℝ) / 6400) with he1 | he0
      · rcases le_total de ((22251 : ℝ) / 16000) with he1 | he0
        · exact b5bh_06b_excluded.{u, v}
            ((by norm_num : (41444 : ℝ) / 80000 ≤ (10361 : ℝ) / 20000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (41472 : ℝ) / 80000))
            ((by norm_num : (111190 : ℝ) / 80000 ≤ (11119 : ℝ) / 8000).trans he0)
            (he1.trans (by norm_num : (22251 : ℝ) / 16000 ≤ (111255 : ℝ) / 80000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b5bh_07ba_excluded.{u, v}
            ((by norm_num : (82888 : ℝ) / 160000 ≤ (10361 : ℝ) / 20000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (82944 : ℝ) / 160000))
            ((by norm_num : (222510 : ℝ) / 160000 ≤ (22251 : ℝ) / 16000).trans he0)
            (he1.trans (by norm_num : (8903 : ℝ) / 6400 ≤ (222575 : ℝ) / 160000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · exact b5bh_07bb_excluded.{u, v}
          ((by norm_num : (82888 : ℝ) / 160000 ≤ (10361 : ℝ) / 20000).trans hs0)
          (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (82944 : ℝ) / 160000))
          ((by norm_num : (222575 : ℝ) / 160000 ≤ (8903 : ℝ) / 6400).trans he0)
          (he1.trans (by norm_num : (2783 : ℝ) / 2000 ≤ (222640 : ℝ) / 160000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)

private lemma ising_bottom_slab_excluded_of_holes_sub18 {ds de : ℝ}
    (hs0 : (517 : ℝ) / 1000 ≤ ds) (hs1 : ds ≤ (324 : ℝ) / 625)
    (he0 : (2783 : ℝ) / 2000 ≤ de) (he1 : de ≤ (557 : ℝ) / 400)
    (hM : isingMixedODE.{u, v} 15 (by decide) ds de) : False := by
  rcases le_total ds ((20729 : ℝ) / 40000) with hs1 | hs0
  · rcases le_total ds ((10361 : ℝ) / 20000) with hs1 | hs0
    · rcases le_total ds ((5177 : ℝ) / 10000) with hs1 | hs0
      · rcases le_total de ((174 : ℝ) / 125) with he1 | he0
        · exact b5bs_00_excluded.{u, v}
            ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
            hs1
            ((by norm_num : (13915 : ℝ) / 10000 ≤ (2783 : ℝ) / 2000).trans he0)
            (he1.trans (by norm_num : (174 : ℝ) / 125 ≤ (13920 : ℝ) / 10000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b6s1_00_excluded.{u, v}
            ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
            hs1
            ((by norm_num : (13920 : ℝ) / 10000 ≤ (174 : ℝ) / 125).trans he0)
            (he1.trans (by norm_num : (557 : ℝ) / 400 ≤ (13925 : ℝ) / 10000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · rcases le_total de ((174 : ℝ) / 125) with he1 | he0
        · exact b5bs_01_excluded.{u, v}
            hs0
            (hs1.trans (by norm_num : (10361 : ℝ) / 20000 ≤ (5184 : ℝ) / 10000))
            ((by norm_num : (13915 : ℝ) / 10000 ≤ (2783 : ℝ) / 2000).trans he0)
            (he1.trans (by norm_num : (174 : ℝ) / 125 ≤ (13920 : ℝ) / 10000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b6as_00a_excluded.{u, v}
            ((by norm_num : (10354 : ℝ) / 20000 ≤ (5177 : ℝ) / 10000).trans hs0)
            hs1
            ((by norm_num : (27840 : ℝ) / 20000 ≤ (174 : ℝ) / 125).trans he0)
            (he1.trans (by norm_num : (557 : ℝ) / 400 ≤ (27850 : ℝ) / 20000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    · rcases le_total de ((174 : ℝ) / 125) with he1 | he0
      · exact b5bs_01_excluded.{u, v}
          ((by norm_num : (5177 : ℝ) / 10000 ≤ (10361 : ℝ) / 20000).trans hs0)
          (hs1.trans (by norm_num : (20729 : ℝ) / 40000 ≤ (5184 : ℝ) / 10000))
          ((by norm_num : (13915 : ℝ) / 10000 ≤ (2783 : ℝ) / 2000).trans he0)
          (he1.trans (by norm_num : (174 : ℝ) / 125 ≤ (13920 : ℝ) / 10000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · exact b6as_00ba_excluded.{u, v}
          ((by norm_num : (20722 : ℝ) / 40000 ≤ (10361 : ℝ) / 20000).trans hs0)
          hs1
          ((by norm_num : (55680 : ℝ) / 40000 ≤ (174 : ℝ) / 125).trans he0)
          (he1.trans (by norm_num : (557 : ℝ) / 400 ≤ (55700 : ℝ) / 40000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
  · rcases le_total de ((11137 : ℝ) / 8000) with he1 | he0
    · rcases le_total ds ((8293 : ℝ) / 16000) with hs1 | hs0
      · rcases le_total de ((174 : ℝ) / 125) with he1 | he0
        · exact b5bs_01_excluded.{u, v}
            ((by norm_num : (5177 : ℝ) / 10000 ≤ (20729 : ℝ) / 40000).trans hs0)
            (hs1.trans (by norm_num : (8293 : ℝ) / 16000 ≤ (5184 : ℝ) / 10000))
            ((by norm_num : (13915 : ℝ) / 10000 ≤ (2783 : ℝ) / 2000).trans he0)
            (he1.trans (by norm_num : (174 : ℝ) / 125 ≤ (13920 : ℝ) / 10000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b6as_00bbaa_excluded.{u, v}
            ((by norm_num : (41458 : ℝ) / 80000 ≤ (20729 : ℝ) / 40000).trans hs0)
            (hs1.trans (by norm_num : (8293 : ℝ) / 16000 ≤ (41465 : ℝ) / 80000))
            ((by norm_num : (111360 : ℝ) / 80000 ≤ (174 : ℝ) / 125).trans he0)
            (he1.trans (by norm_num : (11137 : ℝ) / 8000 ≤ (111380 : ℝ) / 80000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · rcases le_total de ((174 : ℝ) / 125) with he1 | he0
        · exact b5bs_01_excluded.{u, v}
            ((by norm_num : (5177 : ℝ) / 10000 ≤ (8293 : ℝ) / 16000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (5184 : ℝ) / 10000))
            ((by norm_num : (13915 : ℝ) / 10000 ≤ (2783 : ℝ) / 2000).trans he0)
            (he1.trans (by norm_num : (174 : ℝ) / 125 ≤ (13920 : ℝ) / 10000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b6as_00bbaba_excluded.{u, v}
            ((by norm_num : (41465 : ℝ) / 80000 ≤ (8293 : ℝ) / 16000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (41472 : ℝ) / 80000))
            ((by norm_num : (111360 : ℝ) / 80000 ≤ (174 : ℝ) / 125).trans he0)
            (he1.trans (by norm_num : (11137 : ℝ) / 8000 ≤ (111370 : ℝ) / 80000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    · rcases le_total ds ((8293 : ℝ) / 16000) with hs1 | hs0
      · rcases le_total de ((5569 : ℝ) / 4000) with he1 | he0
        · exact b6as_00bbaa_excluded.{u, v}
            ((by norm_num : (41458 : ℝ) / 80000 ≤ (20729 : ℝ) / 40000).trans hs0)
            (hs1.trans (by norm_num : (8293 : ℝ) / 16000 ≤ (41465 : ℝ) / 80000))
            ((by norm_num : (111360 : ℝ) / 80000 ≤ (11137 : ℝ) / 8000).trans he0)
            (he1.trans (by norm_num : (5569 : ℝ) / 4000 ≤ (111380 : ℝ) / 80000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b6as_00bbb_excluded.{u, v}
            hs0
            (hs1.trans (by norm_num : (8293 : ℝ) / 16000 ≤ (20736 : ℝ) / 40000))
            ((by norm_num : (55690 : ℝ) / 40000 ≤ (5569 : ℝ) / 4000).trans he0)
            (he1.trans (by norm_num : (557 : ℝ) / 400 ≤ (55700 : ℝ) / 40000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · rcases le_total de ((5569 : ℝ) / 4000) with he1 | he0
        · exact b6as_00bbabb_excluded.{u, v}
            ((by norm_num : (41465 : ℝ) / 80000 ≤ (8293 : ℝ) / 16000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (41472 : ℝ) / 80000))
            ((by norm_num : (111370 : ℝ) / 80000 ≤ (11137 : ℝ) / 8000).trans he0)
            (he1.trans (by norm_num : (5569 : ℝ) / 4000 ≤ (111380 : ℝ) / 80000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b6as_00bbb_excluded.{u, v}
            ((by norm_num : (20729 : ℝ) / 40000 ≤ (8293 : ℝ) / 16000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (20736 : ℝ) / 40000))
            ((by norm_num : (55690 : ℝ) / 40000 ≤ (5569 : ℝ) / 4000).trans he0)
            (he1.trans (by norm_num : (557 : ℝ) / 400 ≤ (55700 : ℝ) / 40000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)

private lemma ising_bottom_slab_excluded_of_holes_sub19 {ds de : ℝ}
    (hs0 : (517 : ℝ) / 1000 ≤ ds) (hs1 : ds ≤ (324 : ℝ) / 625)
    (he0 : (557 : ℝ) / 400 ≤ de) (he1 : de ≤ (223 : ℝ) / 160)
    (hM : isingMixedODE.{u, v} 15 (by decide) ds de) : False := by
  rcases le_total ds ((20729 : ℝ) / 40000) with hs1 | hs0
  · rcases le_total ds ((10361 : ℝ) / 20000) with hs1 | hs0
    · rcases le_total de ((2787 : ℝ) / 2000) with he1 | he0
      · rcases le_total ds ((5177 : ℝ) / 10000) with hs1 | hs0
        · rcases le_total de ((1393 : ℝ) / 1000) with he1 | he0
          · exact b6s1_01_excluded.{u, v}
              ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
              hs1
              ((by norm_num : (13925 : ℝ) / 10000 ≤ (557 : ℝ) / 400).trans he0)
              (he1.trans (by norm_num : (1393 : ℝ) / 1000 ≤ (13930 : ℝ) / 10000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          · exact b6s1_02_excluded.{u, v}
              ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
              hs1
              ((by norm_num : (13930 : ℝ) / 10000 ≤ (1393 : ℝ) / 1000).trans he0)
              (he1.trans (by norm_num : (2787 : ℝ) / 2000 ≤ (13935 : ℝ) / 10000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · rcases le_total de ((1393 : ℝ) / 1000) with he1 | he0
          · exact b6s1_05_excluded.{u, v}
              hs0
              (hs1.trans (by norm_num : (10361 : ℝ) / 20000 ≤ (5184 : ℝ) / 10000))
              ((by norm_num : (13925 : ℝ) / 10000 ≤ (557 : ℝ) / 400).trans he0)
              (he1.trans (by norm_num : (1393 : ℝ) / 1000 ≤ (13930 : ℝ) / 10000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          · exact b6s1_06_excluded.{u, v}
              hs0
              (hs1.trans (by norm_num : (10361 : ℝ) / 20000 ≤ (5184 : ℝ) / 10000))
              ((by norm_num : (13930 : ℝ) / 10000 ≤ (1393 : ℝ) / 1000).trans he0)
              (he1.trans (by norm_num : (2787 : ℝ) / 2000 ≤ (13935 : ℝ) / 10000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · rcases le_total ds ((5177 : ℝ) / 10000) with hs1 | hs0
        · exact b6p1_00_excluded.{u, v}
            ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
            hs1
            ((by norm_num : (13935 : ℝ) / 10000 ≤ (2787 : ℝ) / 2000).trans he0)
            (he1.trans (by norm_num : (223 : ℝ) / 160 ≤ (13940 : ℝ) / 10000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b6p1d_00a_excluded.{u, v}
            ((by norm_num : (10354 : ℝ) / 20000 ≤ (5177 : ℝ) / 10000).trans hs0)
            hs1
            ((by norm_num : (27870 : ℝ) / 20000 ≤ (2787 : ℝ) / 2000).trans he0)
            (he1.trans (by norm_num : (223 : ℝ) / 160 ≤ (27880 : ℝ) / 20000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    · rcases le_total de ((2787 : ℝ) / 2000) with he1 | he0
      · rcases le_total de ((1393 : ℝ) / 1000) with he1 | he0
        · exact b6s1_05_excluded.{u, v}
            ((by norm_num : (5177 : ℝ) / 10000 ≤ (10361 : ℝ) / 20000).trans hs0)
            (hs1.trans (by norm_num : (20729 : ℝ) / 40000 ≤ (5184 : ℝ) / 10000))
            ((by norm_num : (13925 : ℝ) / 10000 ≤ (557 : ℝ) / 400).trans he0)
            (he1.trans (by norm_num : (1393 : ℝ) / 1000 ≤ (13930 : ℝ) / 10000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b6s1_06_excluded.{u, v}
            ((by norm_num : (5177 : ℝ) / 10000 ≤ (10361 : ℝ) / 20000).trans hs0)
            (hs1.trans (by norm_num : (20729 : ℝ) / 40000 ≤ (5184 : ℝ) / 10000))
            ((by norm_num : (13930 : ℝ) / 10000 ≤ (1393 : ℝ) / 1000).trans he0)
            (he1.trans (by norm_num : (2787 : ℝ) / 2000 ≤ (13935 : ℝ) / 10000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · exact b6p1d_00ba_excluded.{u, v}
          ((by norm_num : (20722 : ℝ) / 40000 ≤ (10361 : ℝ) / 20000).trans hs0)
          hs1
          ((by norm_num : (55740 : ℝ) / 40000 ≤ (2787 : ℝ) / 2000).trans he0)
          (he1.trans (by norm_num : (223 : ℝ) / 160 ≤ (55760 : ℝ) / 40000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
  · rcases le_total de ((2787 : ℝ) / 2000) with he1 | he0
    · rcases le_total de ((1393 : ℝ) / 1000) with he1 | he0
      · exact b6s1_05_excluded.{u, v}
          ((by norm_num : (5177 : ℝ) / 10000 ≤ (20729 : ℝ) / 40000).trans hs0)
          (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (5184 : ℝ) / 10000))
          ((by norm_num : (13925 : ℝ) / 10000 ≤ (557 : ℝ) / 400).trans he0)
          (he1.trans (by norm_num : (1393 : ℝ) / 1000 ≤ (13930 : ℝ) / 10000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · exact b6s1_06_excluded.{u, v}
          ((by norm_num : (5177 : ℝ) / 10000 ≤ (20729 : ℝ) / 40000).trans hs0)
          (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (5184 : ℝ) / 10000))
          ((by norm_num : (13930 : ℝ) / 10000 ≤ (1393 : ℝ) / 1000).trans he0)
          (he1.trans (by norm_num : (2787 : ℝ) / 2000 ≤ (13935 : ℝ) / 10000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    · exact b6s1_07bb_excluded.{u, v}
        hs0
        (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (20736 : ℝ) / 40000))
        ((by norm_num : (55740 : ℝ) / 40000 ≤ (2787 : ℝ) / 2000).trans he0)
        (he1.trans (by norm_num : (223 : ℝ) / 160 ≤ (55760 : ℝ) / 40000))
        (isingMixedODE_mono (by decide) (by decide) (by decide) hM)

private lemma ising_bottom_slab_excluded_of_holes_sub20 {ds de : ℝ}
    (hs0 : (517 : ℝ) / 1000 ≤ ds) (hs1 : ds ≤ (324 : ℝ) / 625)
    (he0 : (223 : ℝ) / 160 ≤ de) (he1 : de ≤ (2791 : ℝ) / 2000)
    (hM : isingMixedODE.{u, v} 15 (by decide) ds de) : False := by
  rcases le_total ds ((10361 : ℝ) / 20000) with hs1 | hs0
  · rcases le_total de ((2789 : ℝ) / 2000) with he1 | he0
    · rcases le_total ds ((5177 : ℝ) / 10000) with hs1 | hs0
      · rcases le_total de ((697 : ℝ) / 500) with he1 | he0
        · exact b6p1_00_excluded.{u, v}
            ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
            hs1
            ((by norm_num : (13935 : ℝ) / 10000 ≤ (223 : ℝ) / 160).trans he0)
            (he1.trans (by norm_num : (697 : ℝ) / 500 ≤ (13940 : ℝ) / 10000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b6s2_00_excluded.{u, v}
            ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
            hs1
            ((by norm_num : (13940 : ℝ) / 10000 ≤ (697 : ℝ) / 500).trans he0)
            (he1.trans (by norm_num : (2789 : ℝ) / 2000 ≤ (13945 : ℝ) / 10000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · rcases le_total de ((697 : ℝ) / 500) with he1 | he0
        · exact b6p1d_00a_excluded.{u, v}
            ((by norm_num : (10354 : ℝ) / 20000 ≤ (5177 : ℝ) / 10000).trans hs0)
            hs1
            ((by norm_num : (27870 : ℝ) / 20000 ≤ (223 : ℝ) / 160).trans he0)
            (he1.trans (by norm_num : (697 : ℝ) / 500 ≤ (27880 : ℝ) / 20000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b6p1_03a_excluded.{u, v}
            ((by norm_num : (10354 : ℝ) / 20000 ≤ (5177 : ℝ) / 10000).trans hs0)
            hs1
            ((by norm_num : (27880 : ℝ) / 20000 ≤ (697 : ℝ) / 500).trans he0)
            (he1.trans (by norm_num : (2789 : ℝ) / 2000 ≤ (27890 : ℝ) / 20000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    · rcases le_total ds ((5177 : ℝ) / 10000) with hs1 | hs0
      · rcases le_total de ((279 : ℝ) / 200) with he1 | he0
        · exact b6s2_01_excluded.{u, v}
            ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
            hs1
            ((by norm_num : (13945 : ℝ) / 10000 ≤ (2789 : ℝ) / 2000).trans he0)
            (he1.trans (by norm_num : (279 : ℝ) / 200 ≤ (13950 : ℝ) / 10000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b6s2_02_excluded.{u, v}
            ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
            hs1
            ((by norm_num : (13950 : ℝ) / 10000 ≤ (279 : ℝ) / 200).trans he0)
            (he1.trans (by norm_num : (2791 : ℝ) / 2000 ≤ (13955 : ℝ) / 10000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · rcases le_total de ((279 : ℝ) / 200) with he1 | he0
        · exact b6s2_05a_excluded.{u, v}
            ((by norm_num : (10354 : ℝ) / 20000 ≤ (5177 : ℝ) / 10000).trans hs0)
            hs1
            ((by norm_num : (27890 : ℝ) / 20000 ≤ (2789 : ℝ) / 2000).trans he0)
            (he1.trans (by norm_num : (279 : ℝ) / 200 ≤ (27900 : ℝ) / 20000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b6s2_06_excluded.{u, v}
            hs0
            (hs1.trans (by norm_num : (10361 : ℝ) / 20000 ≤ (5184 : ℝ) / 10000))
            ((by norm_num : (13950 : ℝ) / 10000 ≤ (279 : ℝ) / 200).trans he0)
            (he1.trans (by norm_num : (2791 : ℝ) / 2000 ≤ (13955 : ℝ) / 10000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
  · rcases le_total de ((2789 : ℝ) / 2000) with he1 | he0
    · rcases le_total ds ((20729 : ℝ) / 40000) with hs1 | hs0
      · rcases le_total de ((697 : ℝ) / 500) with he1 | he0
        · exact b6p1d_00ba_excluded.{u, v}
            ((by norm_num : (20722 : ℝ) / 40000 ≤ (10361 : ℝ) / 20000).trans hs0)
            hs1
            ((by norm_num : (55740 : ℝ) / 40000 ≤ (223 : ℝ) / 160).trans he0)
            (he1.trans (by norm_num : (697 : ℝ) / 500 ≤ (55760 : ℝ) / 40000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b6p1_03ba_excluded.{u, v}
            ((by norm_num : (20722 : ℝ) / 40000 ≤ (10361 : ℝ) / 20000).trans hs0)
            hs1
            ((by norm_num : (55760 : ℝ) / 40000 ≤ (697 : ℝ) / 500).trans he0)
            (he1.trans (by norm_num : (2789 : ℝ) / 2000 ≤ (55780 : ℝ) / 40000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · rcases le_total de ((697 : ℝ) / 500) with he1 | he0
        · exact b6p1d_00bbb_excluded.{u, v}
            hs0
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (20736 : ℝ) / 40000))
            ((by norm_num : (55750 : ℝ) / 40000 ≤ (223 : ℝ) / 160).trans he0)
            (he1.trans (by norm_num : (697 : ℝ) / 500 ≤ (55760 : ℝ) / 40000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b6p1_03bb_excluded.{u, v}
            hs0
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (20736 : ℝ) / 40000))
            ((by norm_num : (55760 : ℝ) / 40000 ≤ (697 : ℝ) / 500).trans he0)
            (he1.trans (by norm_num : (2789 : ℝ) / 2000 ≤ (55780 : ℝ) / 40000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    · rcases le_total de ((279 : ℝ) / 200) with he1 | he0
      · exact b6s2_05b_excluded.{u, v}
          hs0
          (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (10368 : ℝ) / 20000))
          ((by norm_num : (27890 : ℝ) / 20000 ≤ (2789 : ℝ) / 2000).trans he0)
          (he1.trans (by norm_num : (279 : ℝ) / 200 ≤ (27900 : ℝ) / 20000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · exact b6s2_06_excluded.{u, v}
          ((by norm_num : (5177 : ℝ) / 10000 ≤ (10361 : ℝ) / 20000).trans hs0)
          (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (5184 : ℝ) / 10000))
          ((by norm_num : (13950 : ℝ) / 10000 ≤ (279 : ℝ) / 200).trans he0)
          (he1.trans (by norm_num : (2791 : ℝ) / 2000 ≤ (13955 : ℝ) / 10000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)

private lemma ising_bottom_slab_excluded_of_holes_sub21 {ds de : ℝ}
    (hs0 : (517 : ℝ) / 1000 ≤ ds) (hs1 : ds ≤ (324 : ℝ) / 625)
    (he0 : (2791 : ℝ) / 2000 ≤ de) (he1 : de ≤ (6981 : ℝ) / 5000)
    (hM : isingMixedODE.{u, v} 15 (by decide) ds de) : False := by
  rcases le_total ds ((5177 : ℝ) / 10000) with hs1 | hs0
  · rcases le_total ds ((20701 : ℝ) / 40000) with hs1 | hs0
    · rcases le_total ds ((10347 : ℝ) / 20000) with hs1 | hs0
      · rcases le_total de ((349 : ℝ) / 250) with he1 | he0
        · exact b6q1_00_excluded.{u, v}
            ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (10347 : ℝ) / 20000 ≤ (5177 : ℝ) / 10000))
            ((by norm_num : (13955 : ℝ) / 10000 ≤ (2791 : ℝ) / 2000).trans he0)
            (he1.trans (by norm_num : (349 : ℝ) / 250 ≤ (13960 : ℝ) / 10000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b6rq_01_excluded.{u, v}
            ((by norm_num : (10340 : ℝ) / 20000 ≤ (517 : ℝ) / 1000).trans hs0)
            hs1
            ((by norm_num : (27920 : ℝ) / 20000 ≤ (349 : ℝ) / 250).trans he0)
            (he1.trans (by norm_num : (6981 : ℝ) / 5000 ≤ (27924 : ℝ) / 20000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · rcases le_total de ((349 : ℝ) / 250) with he1 | he0
        · exact b6q1_00_excluded.{u, v}
            ((by norm_num : (5170 : ℝ) / 10000 ≤ (10347 : ℝ) / 20000).trans hs0)
            (hs1.trans (by norm_num : (20701 : ℝ) / 40000 ≤ (5177 : ℝ) / 10000))
            ((by norm_num : (13955 : ℝ) / 10000 ≤ (2791 : ℝ) / 2000).trans he0)
            (he1.trans (by norm_num : (349 : ℝ) / 250 ≤ (13960 : ℝ) / 10000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b6rq_06a_excluded.{u, v}
            ((by norm_num : (20694 : ℝ) / 40000 ≤ (10347 : ℝ) / 20000).trans hs0)
            hs1
            ((by norm_num : (55840 : ℝ) / 40000 ≤ (349 : ℝ) / 250).trans he0)
            (he1.trans (by norm_num : (6981 : ℝ) / 5000 ≤ (55848 : ℝ) / 40000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    · rcases le_total de ((349 : ℝ) / 250) with he1 | he0
      · exact b6q1_00_excluded.{u, v}
          ((by norm_num : (5170 : ℝ) / 10000 ≤ (20701 : ℝ) / 40000).trans hs0)
          hs1
          ((by norm_num : (13955 : ℝ) / 10000 ≤ (2791 : ℝ) / 2000).trans he0)
          (he1.trans (by norm_num : (349 : ℝ) / 250 ≤ (13960 : ℝ) / 10000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · exact b6rq_06b_excluded.{u, v}
          hs0
          (hs1.trans (by norm_num : (5177 : ℝ) / 10000 ≤ (20708 : ℝ) / 40000))
          ((by norm_num : (55840 : ℝ) / 40000 ≤ (349 : ℝ) / 250).trans he0)
          (he1.trans (by norm_num : (6981 : ℝ) / 5000 ≤ (55848 : ℝ) / 40000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
  · rcases le_total ds ((20729 : ℝ) / 40000) with hs1 | hs0
    · rcases le_total ds ((10361 : ℝ) / 20000) with hs1 | hs0
      · rcases le_total de ((349 : ℝ) / 250) with he1 | he0
        · exact b6s2t7_00a_excluded.{u, v}
            ((by norm_num : (10354 : ℝ) / 20000 ≤ (5177 : ℝ) / 10000).trans hs0)
            hs1
            ((by norm_num : (27910 : ℝ) / 20000 ≤ (2791 : ℝ) / 2000).trans he0)
            (he1.trans (by norm_num : (349 : ℝ) / 250 ≤ (27920 : ℝ) / 20000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b6q1_03a_excluded.{u, v}
            ((by norm_num : (10354 : ℝ) / 20000 ≤ (5177 : ℝ) / 10000).trans hs0)
            hs1
            ((by norm_num : (27920 : ℝ) / 20000 ≤ (349 : ℝ) / 250).trans he0)
            (he1.trans (by norm_num : (6981 : ℝ) / 5000 ≤ (27930 : ℝ) / 20000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · rcases le_total de ((349 : ℝ) / 250) with he1 | he0
        · exact b6s2t7_00ba_excluded.{u, v}
            ((by norm_num : (20722 : ℝ) / 40000 ≤ (10361 : ℝ) / 20000).trans hs0)
            hs1
            ((by norm_num : (55820 : ℝ) / 40000 ≤ (2791 : ℝ) / 2000).trans he0)
            (he1.trans (by norm_num : (349 : ℝ) / 250 ≤ (55840 : ℝ) / 40000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b6q1_03ba_excluded.{u, v}
            ((by norm_num : (20722 : ℝ) / 40000 ≤ (10361 : ℝ) / 20000).trans hs0)
            hs1
            ((by norm_num : (55840 : ℝ) / 40000 ≤ (349 : ℝ) / 250).trans he0)
            (he1.trans (by norm_num : (6981 : ℝ) / 5000 ≤ (55860 : ℝ) / 40000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    · rcases le_total de ((349 : ℝ) / 250) with he1 | he0
      · rcases le_total de ((5583 : ℝ) / 4000) with he1 | he0
        · exact b6s2t7_00bba_excluded.{u, v}
            hs0
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (20736 : ℝ) / 40000))
            ((by norm_num : (55820 : ℝ) / 40000 ≤ (2791 : ℝ) / 2000).trans he0)
            (he1.trans (by norm_num : (5583 : ℝ) / 4000 ≤ (55830 : ℝ) / 40000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b6s2t7_00bbb_excluded.{u, v}
            hs0
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (20736 : ℝ) / 40000))
            ((by norm_num : (55830 : ℝ) / 40000 ≤ (5583 : ℝ) / 4000).trans he0)
            (he1.trans (by norm_num : (349 : ℝ) / 250 ≤ (55840 : ℝ) / 40000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · exact b6q1_03bba_excluded.{u, v}
          hs0
          (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (20736 : ℝ) / 40000))
          ((by norm_num : (55840 : ℝ) / 40000 ≤ (349 : ℝ) / 250).trans he0)
          (he1.trans (by norm_num : (6981 : ℝ) / 5000 ≤ (55850 : ℝ) / 40000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)

private lemma ising_bottom_slab_excluded_of_holes_sub22 {ds de : ℝ}
    (hs0 : (517 : ℝ) / 1000 ≤ ds) (hs1 : ds ≤ (5177 : ℝ) / 10000)
    (he0 : (6981 : ℝ) / 5000 ≤ de) (he1 : de ≤ (5589 : ℝ) / 4000)
    (hM : isingMixedODE.{u, v} 15 (by decide) ds de) : False := by
  rcases le_total de ((6983 : ℝ) / 5000) with he1 | he0
  · rcases le_total ds ((20701 : ℝ) / 40000) with hs1 | hs0
    · rcases le_total de ((2793 : ℝ) / 2000) with he1 | he0
      · rcases le_total ds ((10347 : ℝ) / 20000) with hs1 | hs0
        · rcases le_total de ((3491 : ℝ) / 2500) with he1 | he0
          · exact b6rq_02_excluded.{u, v}
              ((by norm_num : (10340 : ℝ) / 20000 ≤ (517 : ℝ) / 1000).trans hs0)
              hs1
              ((by norm_num : (27924 : ℝ) / 20000 ≤ (6981 : ℝ) / 5000).trans he0)
              (he1.trans (by norm_num : (3491 : ℝ) / 2500 ≤ (27928 : ℝ) / 20000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          · exact b6rq_03_excluded.{u, v}
              ((by norm_num : (10340 : ℝ) / 20000 ≤ (517 : ℝ) / 1000).trans hs0)
              hs1
              ((by norm_num : (27928 : ℝ) / 20000 ≤ (3491 : ℝ) / 2500).trans he0)
              (he1.trans (by norm_num : (2793 : ℝ) / 2000 ≤ (27932 : ℝ) / 20000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · rcases le_total de ((3491 : ℝ) / 2500) with he1 | he0
          · exact b6rq_07a_excluded.{u, v}
              ((by norm_num : (20694 : ℝ) / 40000 ≤ (10347 : ℝ) / 20000).trans hs0)
              hs1
              ((by norm_num : (55848 : ℝ) / 40000 ≤ (6981 : ℝ) / 5000).trans he0)
              (he1.trans (by norm_num : (3491 : ℝ) / 2500 ≤ (55856 : ℝ) / 40000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          · exact b6rq_08a_excluded.{u, v}
              ((by norm_num : (20694 : ℝ) / 40000 ≤ (10347 : ℝ) / 20000).trans hs0)
              hs1
              ((by norm_num : (55856 : ℝ) / 40000 ≤ (3491 : ℝ) / 2500).trans he0)
              (he1.trans (by norm_num : (2793 : ℝ) / 2000 ≤ (55864 : ℝ) / 40000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · exact b6r1_00_excluded.{u, v}
          ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
          (hs1.trans (by norm_num : (20701 : ℝ) / 40000 ≤ (5177 : ℝ) / 10000))
          ((by norm_num : (13965 : ℝ) / 10000 ≤ (2793 : ℝ) / 2000).trans he0)
          (he1.trans (by norm_num : (6983 : ℝ) / 5000 ≤ (13970 : ℝ) / 10000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    · rcases le_total de ((2793 : ℝ) / 2000) with he1 | he0
      · rcases le_total de ((3491 : ℝ) / 2500) with he1 | he0
        · exact b6rq_07b_excluded.{u, v}
            hs0
            (hs1.trans (by norm_num : (5177 : ℝ) / 10000 ≤ (20708 : ℝ) / 40000))
            ((by norm_num : (55848 : ℝ) / 40000 ≤ (6981 : ℝ) / 5000).trans he0)
            (he1.trans (by norm_num : (3491 : ℝ) / 2500 ≤ (55856 : ℝ) / 40000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b6rq_08b_excluded.{u, v}
            hs0
            (hs1.trans (by norm_num : (5177 : ℝ) / 10000 ≤ (20708 : ℝ) / 40000))
            ((by norm_num : (55856 : ℝ) / 40000 ≤ (3491 : ℝ) / 2500).trans he0)
            (he1.trans (by norm_num : (2793 : ℝ) / 2000 ≤ (55864 : ℝ) / 40000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · exact b6r1_00_excluded.{u, v}
          ((by norm_num : (5170 : ℝ) / 10000 ≤ (20701 : ℝ) / 40000).trans hs0)
          hs1
          ((by norm_num : (13965 : ℝ) / 10000 ≤ (2793 : ℝ) / 2000).trans he0)
          (he1.trans (by norm_num : (6983 : ℝ) / 5000 ≤ (13970 : ℝ) / 10000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
  · rcases le_total ds ((10347 : ℝ) / 20000) with hs1 | hs0
    · rcases le_total ds ((20687 : ℝ) / 40000) with hs1 | hs0
      · rcases le_total de ((1397 : ℝ) / 1000) with he1 | he0
        · exact b6r1_00_excluded.{u, v}
            ((by norm_num : (5170 : ℝ) / 10000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (20687 : ℝ) / 40000 ≤ (5177 : ℝ) / 10000))
            ((by norm_num : (13965 : ℝ) / 10000 ≤ (6983 : ℝ) / 5000).trans he0)
            (he1.trans (by norm_num : (1397 : ℝ) / 1000 ≤ (13970 : ℝ) / 10000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b6r1_01aaa_excluded.{u, v}
            ((by norm_num : (20680 : ℝ) / 40000 ≤ (517 : ℝ) / 1000).trans hs0)
            hs1
            ((by norm_num : (55880 : ℝ) / 40000 ≤ (1397 : ℝ) / 1000).trans he0)
            (he1.trans (by norm_num : (5589 : ℝ) / 4000 ≤ (55890 : ℝ) / 40000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · rcases le_total de ((1397 : ℝ) / 1000) with he1 | he0
        · exact b6r1_00_excluded.{u, v}
            ((by norm_num : (5170 : ℝ) / 10000 ≤ (20687 : ℝ) / 40000).trans hs0)
            (hs1.trans (by norm_num : (10347 : ℝ) / 20000 ≤ (5177 : ℝ) / 10000))
            ((by norm_num : (13965 : ℝ) / 10000 ≤ (6983 : ℝ) / 5000).trans he0)
            (he1.trans (by norm_num : (1397 : ℝ) / 1000 ≤ (13970 : ℝ) / 10000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b6sh_00_excluded.{u, v}
            ((by norm_num : (10340 : ℝ) / 20000 ≤ (20687 : ℝ) / 40000).trans hs0)
            hs1
            ((by norm_num : (27940 : ℝ) / 20000 ≤ (1397 : ℝ) / 1000).trans he0)
            (he1.trans (by norm_num : (5589 : ℝ) / 4000 ≤ (27945 : ℝ) / 20000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    · rcases le_total de ((1397 : ℝ) / 1000) with he1 | he0
      · exact b6r1_00_excluded.{u, v}
          ((by norm_num : (5170 : ℝ) / 10000 ≤ (10347 : ℝ) / 20000).trans hs0)
          hs1
          ((by norm_num : (13965 : ℝ) / 10000 ≤ (6983 : ℝ) / 5000).trans he0)
          (he1.trans (by norm_num : (1397 : ℝ) / 1000 ≤ (13970 : ℝ) / 10000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · exact b6r1x_00_excluded.{u, v}
          hs0
          (hs1.trans (by norm_num : (5177 : ℝ) / 10000 ≤ (10354 : ℝ) / 20000))
          ((by norm_num : (27940 : ℝ) / 20000 ≤ (1397 : ℝ) / 1000).trans he0)
          (he1.trans (by norm_num : (5589 : ℝ) / 4000 ≤ (27945 : ℝ) / 20000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)

private lemma ising_bottom_slab_excluded_of_holes_sub23 {ds de : ℝ}
    (hs0 : (517 : ℝ) / 1000 ≤ ds) (hs1 : ds ≤ (5177 : ℝ) / 10000)
    (he0 : (5589 : ℝ) / 4000 ≤ de) (he1 : de ≤ (11181 : ℝ) / 8000)
    (hM : isingMixedODE.{u, v} 15 (by decide) ds de) : False := by
  rcases le_total ds ((20701 : ℝ) / 40000) with hs1 | hs0
  · rcases le_total ds ((41367 : ℝ) / 80000) with hs1 | hs0
    · rcases le_total de ((22359 : ℝ) / 16000) with he1 | he0
      · exact b6sh_01_excluded.{u, v}
          ((by norm_num : (10340 : ℝ) / 20000 ≤ (517 : ℝ) / 1000).trans hs0)
          (hs1.trans (by norm_num : (41367 : ℝ) / 80000 ≤ (10347 : ℝ) / 20000))
          ((by norm_num : (27945 : ℝ) / 20000 ≤ (5589 : ℝ) / 4000).trans he0)
          (he1.trans (by norm_num : (22359 : ℝ) / 16000 ≤ (27950 : ℝ) / 20000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · rcases le_total de ((559 : ℝ) / 400) with he1 | he0
        · exact b6sh_01_excluded.{u, v}
            ((by norm_num : (10340 : ℝ) / 20000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (41367 : ℝ) / 80000 ≤ (10347 : ℝ) / 20000))
            ((by norm_num : (27945 : ℝ) / 20000 ≤ (22359 : ℝ) / 16000).trans he0)
            (he1.trans (by norm_num : (559 : ℝ) / 400 ≤ (27950 : ℝ) / 20000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b6r2a_00_excluded.{u, v}
            ((by norm_num : (10340 : ℝ) / 20000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (41367 : ℝ) / 80000 ≤ (10347 : ℝ) / 20000))
            ((by norm_num : (27950 : ℝ) / 20000 ≤ (559 : ℝ) / 400).trans he0)
            (he1.trans (by norm_num : (11181 : ℝ) / 8000 ≤ (27960 : ℝ) / 20000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    · rcases le_total ds ((10347 : ℝ) / 20000) with hs1 | hs0
      · rcases le_total de ((559 : ℝ) / 400) with he1 | he0
        · exact b6sh_01_excluded.{u, v}
            ((by norm_num : (10340 : ℝ) / 20000 ≤ (41367 : ℝ) / 80000).trans hs0)
            hs1
            ((by norm_num : (27945 : ℝ) / 20000 ≤ (5589 : ℝ) / 4000).trans he0)
            (he1.trans (by norm_num : (559 : ℝ) / 400 ≤ (27950 : ℝ) / 20000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b6r2a_00_excluded.{u, v}
            ((by norm_num : (10340 : ℝ) / 20000 ≤ (41367 : ℝ) / 80000).trans hs0)
            hs1
            ((by norm_num : (27950 : ℝ) / 20000 ≤ (559 : ℝ) / 400).trans he0)
            (he1.trans (by norm_num : (11181 : ℝ) / 8000 ≤ (27960 : ℝ) / 20000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · rcases le_total de ((559 : ℝ) / 400) with he1 | he0
        · exact b6sh_05_excluded.{u, v}
            hs0
            (hs1.trans (by norm_num : (20701 : ℝ) / 40000 ≤ (10354 : ℝ) / 20000))
            ((by norm_num : (27945 : ℝ) / 20000 ≤ (5589 : ℝ) / 4000).trans he0)
            (he1.trans (by norm_num : (559 : ℝ) / 400 ≤ (27950 : ℝ) / 20000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b6r2a_02a_excluded.{u, v}
            ((by norm_num : (20694 : ℝ) / 40000 ≤ (10347 : ℝ) / 20000).trans hs0)
            hs1
            ((by norm_num : (55900 : ℝ) / 40000 ≤ (559 : ℝ) / 400).trans he0)
            (he1.trans (by norm_num : (11181 : ℝ) / 8000 ≤ (55920 : ℝ) / 40000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
  · rcases le_total ds ((3313 : ℝ) / 6400) with hs1 | hs0
    · rcases le_total ds ((41409 : ℝ) / 80000) with hs1 | hs0
      · rcases le_total de ((559 : ℝ) / 400) with he1 | he0
        · exact b6sh_05_excluded.{u, v}
            ((by norm_num : (10347 : ℝ) / 20000 ≤ (20701 : ℝ) / 40000).trans hs0)
            (hs1.trans (by norm_num : (41409 : ℝ) / 80000 ≤ (10354 : ℝ) / 20000))
            ((by norm_num : (27945 : ℝ) / 20000 ≤ (5589 : ℝ) / 4000).trans he0)
            (he1.trans (by norm_num : (559 : ℝ) / 400 ≤ (27950 : ℝ) / 20000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b6r2a_02baa_excluded.{u, v}
            ((by norm_num : (41402 : ℝ) / 80000 ≤ (20701 : ℝ) / 40000).trans hs0)
            hs1
            ((by norm_num : (111800 : ℝ) / 80000 ≤ (559 : ℝ) / 400).trans he0)
            (he1.trans (by norm_num : (11181 : ℝ) / 8000 ≤ (111820 : ℝ) / 80000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · rcases le_total de ((559 : ℝ) / 400) with he1 | he0
        · exact b6sh_05_excluded.{u, v}
            ((by norm_num : (10347 : ℝ) / 20000 ≤ (41409 : ℝ) / 80000).trans hs0)
            (hs1.trans (by norm_num : (3313 : ℝ) / 6400 ≤ (10354 : ℝ) / 20000))
            ((by norm_num : (27945 : ℝ) / 20000 ≤ (5589 : ℝ) / 4000).trans he0)
            (he1.trans (by norm_num : (559 : ℝ) / 400 ≤ (27950 : ℝ) / 20000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b6r2a_02babaa_excluded.{u, v}
            ((by norm_num : (82818 : ℝ) / 160000 ≤ (41409 : ℝ) / 80000).trans hs0)
            (hs1.trans (by norm_num : (3313 : ℝ) / 6400 ≤ (82825 : ℝ) / 160000))
            ((by norm_num : (223600 : ℝ) / 160000 ≤ (559 : ℝ) / 400).trans he0)
            (he1.trans (by norm_num : (11181 : ℝ) / 8000 ≤ (223620 : ℝ) / 160000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    · rcases le_total de ((559 : ℝ) / 400) with he1 | he0
      · exact b6sh_05_excluded.{u, v}
          ((by norm_num : (10347 : ℝ) / 20000 ≤ (3313 : ℝ) / 6400).trans hs0)
          (hs1.trans (by norm_num : (5177 : ℝ) / 10000 ≤ (10354 : ℝ) / 20000))
          ((by norm_num : (27945 : ℝ) / 20000 ≤ (5589 : ℝ) / 4000).trans he0)
          (he1.trans (by norm_num : (559 : ℝ) / 400 ≤ (27950 : ℝ) / 20000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · exact b6sh_06_excluded.{u, v}
          ((by norm_num : (10347 : ℝ) / 20000 ≤ (3313 : ℝ) / 6400).trans hs0)
          (hs1.trans (by norm_num : (5177 : ℝ) / 10000 ≤ (10354 : ℝ) / 20000))
          ((by norm_num : (27950 : ℝ) / 20000 ≤ (559 : ℝ) / 400).trans he0)
          (he1.trans (by norm_num : (11181 : ℝ) / 8000 ≤ (27955 : ℝ) / 20000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)

private lemma ising_bottom_slab_excluded_of_holes_sub24 {ds de : ℝ}
    (hs0 : (5177 : ℝ) / 10000 ≤ ds) (hs1 : ds ≤ (10361 : ℝ) / 20000)
    (he0 : (447 : ℝ) / 320 ≤ de) (he1 : de ≤ (11181 : ℝ) / 8000)
    (hM : isingMixedODE.{u, v} 15 (by decide) ds de) : False := by
  rcases le_total ds ((41423 : ℝ) / 80000) with hs1 | hs0
  · rcases le_total de ((559 : ℝ) / 400) with he1 | he0
    · rcases le_total ds ((82839 : ℝ) / 160000) with hs1 | hs0
      · rcases le_total de ((1397 : ℝ) / 1000) with he1 | he0
        · exact b6r1_02a_excluded.{u, v}
            ((by norm_num : (10354 : ℝ) / 20000 ≤ (5177 : ℝ) / 10000).trans hs0)
            (hs1.trans (by norm_num : (82839 : ℝ) / 160000 ≤ (10361 : ℝ) / 20000))
            ((by norm_num : (27930 : ℝ) / 20000 ≤ (447 : ℝ) / 320).trans he0)
            (he1.trans (by norm_num : (1397 : ℝ) / 1000 ≤ (27940 : ℝ) / 20000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b6r1_03a_excluded.{u, v}
            ((by norm_num : (10354 : ℝ) / 20000 ≤ (5177 : ℝ) / 10000).trans hs0)
            (hs1.trans (by norm_num : (82839 : ℝ) / 160000 ≤ (10361 : ℝ) / 20000))
            ((by norm_num : (27940 : ℝ) / 20000 ≤ (1397 : ℝ) / 1000).trans he0)
            (he1.trans (by norm_num : (559 : ℝ) / 400 ≤ (27950 : ℝ) / 20000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · rcases le_total de ((1397 : ℝ) / 1000) with he1 | he0
        · exact b6r1_02a_excluded.{u, v}
            ((by norm_num : (10354 : ℝ) / 20000 ≤ (82839 : ℝ) / 160000).trans hs0)
            (hs1.trans (by norm_num : (41423 : ℝ) / 80000 ≤ (10361 : ℝ) / 20000))
            ((by norm_num : (27930 : ℝ) / 20000 ≤ (447 : ℝ) / 320).trans he0)
            (he1.trans (by norm_num : (1397 : ℝ) / 1000 ≤ (27940 : ℝ) / 20000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b6r1_03a_excluded.{u, v}
            ((by norm_num : (10354 : ℝ) / 20000 ≤ (82839 : ℝ) / 160000).trans hs0)
            (hs1.trans (by norm_num : (41423 : ℝ) / 80000 ≤ (10361 : ℝ) / 20000))
            ((by norm_num : (27940 : ℝ) / 20000 ≤ (1397 : ℝ) / 1000).trans he0)
            (he1.trans (by norm_num : (559 : ℝ) / 400 ≤ (27950 : ℝ) / 20000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    · exact b6r2b_00_excluded.{u, v}
        ((by norm_num : (10354 : ℝ) / 20000 ≤ (5177 : ℝ) / 10000).trans hs0)
        (hs1.trans (by norm_num : (41423 : ℝ) / 80000 ≤ (10361 : ℝ) / 20000))
        ((by norm_num : (27950 : ℝ) / 20000 ≤ (559 : ℝ) / 400).trans he0)
        (he1.trans (by norm_num : (11181 : ℝ) / 8000 ≤ (27960 : ℝ) / 20000))
        (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
  · rcases le_total de ((559 : ℝ) / 400) with he1 | he0
    · rcases le_total ds ((4143 : ℝ) / 8000) with hs1 | hs0
      · rcases le_total de ((1397 : ℝ) / 1000) with he1 | he0
        · exact b6r1_02a_excluded.{u, v}
            ((by norm_num : (10354 : ℝ) / 20000 ≤ (41423 : ℝ) / 80000).trans hs0)
            (hs1.trans (by norm_num : (4143 : ℝ) / 8000 ≤ (10361 : ℝ) / 20000))
            ((by norm_num : (27930 : ℝ) / 20000 ≤ (447 : ℝ) / 320).trans he0)
            (he1.trans (by norm_num : (1397 : ℝ) / 1000 ≤ (27940 : ℝ) / 20000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b6r1_03a_excluded.{u, v}
            ((by norm_num : (10354 : ℝ) / 20000 ≤ (41423 : ℝ) / 80000).trans hs0)
            (hs1.trans (by norm_num : (4143 : ℝ) / 8000 ≤ (10361 : ℝ) / 20000))
            ((by norm_num : (27940 : ℝ) / 20000 ≤ (1397 : ℝ) / 1000).trans he0)
            (he1.trans (by norm_num : (559 : ℝ) / 400 ≤ (27950 : ℝ) / 20000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · rcases le_total de ((1397 : ℝ) / 1000) with he1 | he0
        · exact b6r1_02a_excluded.{u, v}
            ((by norm_num : (10354 : ℝ) / 20000 ≤ (4143 : ℝ) / 8000).trans hs0)
            hs1
            ((by norm_num : (27930 : ℝ) / 20000 ≤ (447 : ℝ) / 320).trans he0)
            (he1.trans (by norm_num : (1397 : ℝ) / 1000 ≤ (27940 : ℝ) / 20000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b6r1_03a_excluded.{u, v}
            ((by norm_num : (10354 : ℝ) / 20000 ≤ (4143 : ℝ) / 8000).trans hs0)
            hs1
            ((by norm_num : (27940 : ℝ) / 20000 ≤ (1397 : ℝ) / 1000).trans he0)
            (he1.trans (by norm_num : (559 : ℝ) / 400 ≤ (27950 : ℝ) / 20000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    · exact b6r2b_00_excluded.{u, v}
        ((by norm_num : (10354 : ℝ) / 20000 ≤ (41423 : ℝ) / 80000).trans hs0)
        hs1
        ((by norm_num : (27950 : ℝ) / 20000 ≤ (559 : ℝ) / 400).trans he0)
        (he1.trans (by norm_num : (11181 : ℝ) / 8000 ≤ (27960 : ℝ) / 20000))
        (isingMixedODE_mono (by decide) (by decide) (by decide) hM)

private lemma ising_bottom_slab_excluded_of_holes_sub25 {ds de : ℝ}
    (hs0 : (10361 : ℝ) / 20000 ≤ ds) (hs1 : ds ≤ (324 : ℝ) / 625)
    (he0 : (447 : ℝ) / 320 ≤ de) (he1 : de ≤ (11181 : ℝ) / 8000)
    (hM : isingMixedODE.{u, v} 15 (by decide) ds de) : False := by
  rcases le_total de ((11179 : ℝ) / 8000) with he1 | he0
  · rcases le_total ds ((8293 : ℝ) / 16000) with hs1 | hs0
    · rcases le_total de ((5589 : ℝ) / 4000) with he1 | he0
      · rcases le_total ds ((20729 : ℝ) / 40000) with hs1 | hs0
        · rcases le_total de ((1397 : ℝ) / 1000) with he1 | he0
          · exact b6r1_02ba_excluded.{u, v}
              ((by norm_num : (20722 : ℝ) / 40000 ≤ (10361 : ℝ) / 20000).trans hs0)
              hs1
              ((by norm_num : (55860 : ℝ) / 40000 ≤ (447 : ℝ) / 320).trans he0)
              (he1.trans (by norm_num : (1397 : ℝ) / 1000 ≤ (55880 : ℝ) / 40000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          · exact b6r1_03ba_excluded.{u, v}
              ((by norm_num : (20722 : ℝ) / 40000 ≤ (10361 : ℝ) / 20000).trans hs0)
              hs1
              ((by norm_num : (55880 : ℝ) / 40000 ≤ (1397 : ℝ) / 1000).trans he0)
              (he1.trans (by norm_num : (5589 : ℝ) / 4000 ≤ (55900 : ℝ) / 40000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · rcases le_total de ((1397 : ℝ) / 1000) with he1 | he0
          · exact b6sl_03_excluded.{u, v}
              ((by norm_num : (10361 : ℝ) / 20000 ≤ (20729 : ℝ) / 40000).trans hs0)
              (hs1.trans (by norm_num : (8293 : ℝ) / 16000 ≤ (10368 : ℝ) / 20000))
              ((by norm_num : (27935 : ℝ) / 20000 ≤ (447 : ℝ) / 320).trans he0)
              (he1.trans (by norm_num : (1397 : ℝ) / 1000 ≤ (27940 : ℝ) / 20000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          · exact b6r1_03bba_excluded.{u, v}
              hs0
              (hs1.trans (by norm_num : (8293 : ℝ) / 16000 ≤ (20736 : ℝ) / 40000))
              ((by norm_num : (55880 : ℝ) / 40000 ≤ (1397 : ℝ) / 1000).trans he0)
              (he1.trans (by norm_num : (5589 : ℝ) / 4000 ≤ (55890 : ℝ) / 40000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · rcases le_total ds ((20729 : ℝ) / 40000) with hs1 | hs0
        · exact b6r1_03ba_excluded.{u, v}
            ((by norm_num : (20722 : ℝ) / 40000 ≤ (10361 : ℝ) / 20000).trans hs0)
            hs1
            ((by norm_num : (55880 : ℝ) / 40000 ≤ (5589 : ℝ) / 4000).trans he0)
            (he1.trans (by norm_num : (11179 : ℝ) / 8000 ≤ (55900 : ℝ) / 40000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b6r1_03bbba_excluded.{u, v}
            ((by norm_num : (41458 : ℝ) / 80000 ≤ (20729 : ℝ) / 40000).trans hs0)
            (hs1.trans (by norm_num : (8293 : ℝ) / 16000 ≤ (41465 : ℝ) / 80000))
            ((by norm_num : (111780 : ℝ) / 80000 ≤ (5589 : ℝ) / 4000).trans he0)
            (he1.trans (by norm_num : (11179 : ℝ) / 8000 ≤ (111800 : ℝ) / 80000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    · rcases le_total de ((5589 : ℝ) / 4000) with he1 | he0
      · rcases le_total de ((1397 : ℝ) / 1000) with he1 | he0
        · exact b6sl_03_excluded.{u, v}
            ((by norm_num : (10361 : ℝ) / 20000 ≤ (8293 : ℝ) / 16000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (10368 : ℝ) / 20000))
            ((by norm_num : (27935 : ℝ) / 20000 ≤ (447 : ℝ) / 320).trans he0)
            (he1.trans (by norm_num : (1397 : ℝ) / 1000 ≤ (27940 : ℝ) / 20000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b6r1_03bba_excluded.{u, v}
            ((by norm_num : (20729 : ℝ) / 40000 ≤ (8293 : ℝ) / 16000).trans hs0)
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (20736 : ℝ) / 40000))
            ((by norm_num : (55880 : ℝ) / 40000 ≤ (1397 : ℝ) / 1000).trans he0)
            (he1.trans (by norm_num : (5589 : ℝ) / 4000 ≤ (55890 : ℝ) / 40000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · exact b6r1_03bbbba_excluded.{u, v}
          ((by norm_num : (41465 : ℝ) / 80000 ≤ (8293 : ℝ) / 16000).trans hs0)
          (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (41472 : ℝ) / 80000))
          ((by norm_num : (111780 : ℝ) / 80000 ≤ (5589 : ℝ) / 4000).trans he0)
          (he1.trans (by norm_num : (11179 : ℝ) / 8000 ≤ (111790 : ℝ) / 80000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
  · rcases le_total ds ((8293 : ℝ) / 16000) with hs1 | hs0
    · rcases le_total ds ((20729 : ℝ) / 40000) with hs1 | hs0
      · rcases le_total de ((559 : ℝ) / 400) with he1 | he0
        · exact b6r1_03ba_excluded.{u, v}
            ((by norm_num : (20722 : ℝ) / 40000 ≤ (10361 : ℝ) / 20000).trans hs0)
            hs1
            ((by norm_num : (55880 : ℝ) / 40000 ≤ (11179 : ℝ) / 8000).trans he0)
            (he1.trans (by norm_num : (559 : ℝ) / 400 ≤ (55900 : ℝ) / 40000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b6r2b_02a_excluded.{u, v}
            ((by norm_num : (20722 : ℝ) / 40000 ≤ (10361 : ℝ) / 20000).trans hs0)
            hs1
            ((by norm_num : (55900 : ℝ) / 40000 ≤ (559 : ℝ) / 400).trans he0)
            (he1.trans (by norm_num : (11181 : ℝ) / 8000 ≤ (55920 : ℝ) / 40000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · rcases le_total de ((559 : ℝ) / 400) with he1 | he0
        · exact b6r1_03bbba_excluded.{u, v}
            ((by norm_num : (41458 : ℝ) / 80000 ≤ (20729 : ℝ) / 40000).trans hs0)
            (hs1.trans (by norm_num : (8293 : ℝ) / 16000 ≤ (41465 : ℝ) / 80000))
            ((by norm_num : (111780 : ℝ) / 80000 ≤ (11179 : ℝ) / 8000).trans he0)
            (he1.trans (by norm_num : (559 : ℝ) / 400 ≤ (111800 : ℝ) / 80000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b6r2b_02ba_excluded.{u, v}
            hs0
            (hs1.trans (by norm_num : (8293 : ℝ) / 16000 ≤ (20736 : ℝ) / 40000))
            ((by norm_num : (55900 : ℝ) / 40000 ≤ (559 : ℝ) / 400).trans he0)
            (he1.trans (by norm_num : (11181 : ℝ) / 8000 ≤ (55910 : ℝ) / 40000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    · rcases le_total de ((559 : ℝ) / 400) with he1 | he0
      · exact b6r1_03bbbbb_excluded.{u, v}
          ((by norm_num : (41465 : ℝ) / 80000 ≤ (8293 : ℝ) / 16000).trans hs0)
          (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (41472 : ℝ) / 80000))
          ((by norm_num : (111790 : ℝ) / 80000 ≤ (11179 : ℝ) / 8000).trans he0)
          (he1.trans (by norm_num : (559 : ℝ) / 400 ≤ (111800 : ℝ) / 80000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · exact b6r2b_02ba_excluded.{u, v}
          ((by norm_num : (20729 : ℝ) / 40000 ≤ (8293 : ℝ) / 16000).trans hs0)
          (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (20736 : ℝ) / 40000))
          ((by norm_num : (55900 : ℝ) / 40000 ≤ (559 : ℝ) / 400).trans he0)
          (he1.trans (by norm_num : (11181 : ℝ) / 8000 ≤ (55910 : ℝ) / 40000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)

private lemma ising_bottom_slab_excluded_of_holes_sub26 {ds de : ℝ}
    (hs0 : (517 : ℝ) / 1000 ≤ ds) (hs1 : ds ≤ (324 : ℝ) / 625)
    (he0 : (2783 : ℝ) / 2000 ≤ de) (he1 : de ≤ (6981 : ℝ) / 5000)
    (hM : isingMixedODE.{u, v} 15 (by decide) ds de) : False := by
  rcases le_total de ((223 : ℝ) / 160) with he1 | he0
  · rcases le_total de ((557 : ℝ) / 400) with he1 | he0
    · exact ising_bottom_slab_excluded_of_holes_sub18.{u, v}
        hs0
        hs1
        he0
        he1
        hM
    · exact ising_bottom_slab_excluded_of_holes_sub19.{u, v}
        hs0
        hs1
        he0
        he1
        hM
  · rcases le_total de ((2791 : ℝ) / 2000) with he1 | he0
    · exact ising_bottom_slab_excluded_of_holes_sub20.{u, v}
        hs0
        hs1
        he0
        he1
        hM
    · exact ising_bottom_slab_excluded_of_holes_sub21.{u, v}
        hs0
        hs1
        he0
        he1
        hM

private lemma ising_bottom_slab_excluded_of_holes_sub27 {ds de : ℝ}
    (hs0 : (517 : ℝ) / 1000 ≤ ds) (hs1 : ds ≤ (324 : ℝ) / 625)
    (he0 : (6981 : ℝ) / 5000 ≤ de) (he1 : de ≤ (11181 : ℝ) / 8000)
    (hM : isingMixedODE.{u, v} 15 (by decide) ds de) : False := by
  rcases le_total ds ((5177 : ℝ) / 10000) with hs1 | hs0
  · rcases le_total de ((5589 : ℝ) / 4000) with he1 | he0
    · exact ising_bottom_slab_excluded_of_holes_sub22.{u, v}
        hs0
        hs1
        he0
        he1
        hM
    · exact ising_bottom_slab_excluded_of_holes_sub23.{u, v}
        hs0
        hs1
        he0
        he1
        hM
  · rcases le_total de ((447 : ℝ) / 320) with he1 | he0
    · rcases le_total ds ((20729 : ℝ) / 40000) with hs1 | hs0
      · rcases le_total ds ((4143 : ℝ) / 8000) with hs1 | hs0
        · rcases le_total de ((5587 : ℝ) / 4000) with he1 | he0
          · rcases le_total de ((2793 : ℝ) / 2000) with he1 | he0
            · exact b6q1_03a_excluded.{u, v}
                ((by norm_num : (10354 : ℝ) / 20000 ≤ (5177 : ℝ) / 10000).trans hs0)
                (hs1.trans (by norm_num : (4143 : ℝ) / 8000 ≤ (10361 : ℝ) / 20000))
                ((by norm_num : (27920 : ℝ) / 20000 ≤ (6981 : ℝ) / 5000).trans he0)
                (he1.trans (by norm_num : (2793 : ℝ) / 2000 ≤ (27930 : ℝ) / 20000))
                (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
            · exact b6r1_02a_excluded.{u, v}
                ((by norm_num : (10354 : ℝ) / 20000 ≤ (5177 : ℝ) / 10000).trans hs0)
                (hs1.trans (by norm_num : (4143 : ℝ) / 8000 ≤ (10361 : ℝ) / 20000))
                ((by norm_num : (27930 : ℝ) / 20000 ≤ (2793 : ℝ) / 2000).trans he0)
                (he1.trans (by norm_num : (5587 : ℝ) / 4000 ≤ (27940 : ℝ) / 20000))
                (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          · exact b6r1_02a_excluded.{u, v}
              ((by norm_num : (10354 : ℝ) / 20000 ≤ (5177 : ℝ) / 10000).trans hs0)
              (hs1.trans (by norm_num : (4143 : ℝ) / 8000 ≤ (10361 : ℝ) / 20000))
              ((by norm_num : (27930 : ℝ) / 20000 ≤ (5587 : ℝ) / 4000).trans he0)
              (he1.trans (by norm_num : (447 : ℝ) / 320 ≤ (27940 : ℝ) / 20000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · rcases le_total de ((5587 : ℝ) / 4000) with he1 | he0
          · rcases le_total ds ((10361 : ℝ) / 20000) with hs1 | hs0
            · rcases le_total de ((2793 : ℝ) / 2000) with he1 | he0
              · exact b6q1_03a_excluded.{u, v}
                  ((by norm_num : (10354 : ℝ) / 20000 ≤ (4143 : ℝ) / 8000).trans hs0)
                  hs1
                  ((by norm_num : (27920 : ℝ) / 20000 ≤ (6981 : ℝ) / 5000).trans he0)
                  (he1.trans (by norm_num : (2793 : ℝ) / 2000 ≤ (27930 : ℝ) / 20000))
                  (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
              · exact b6r1_02a_excluded.{u, v}
                  ((by norm_num : (10354 : ℝ) / 20000 ≤ (4143 : ℝ) / 8000).trans hs0)
                  hs1
                  ((by norm_num : (27930 : ℝ) / 20000 ≤ (2793 : ℝ) / 2000).trans he0)
                  (he1.trans (by norm_num : (5587 : ℝ) / 4000 ≤ (27940 : ℝ) / 20000))
                  (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
            · rcases le_total de ((2793 : ℝ) / 2000) with he1 | he0
              · exact b6q1_03ba_excluded.{u, v}
                  ((by norm_num : (20722 : ℝ) / 40000 ≤ (10361 : ℝ) / 20000).trans hs0)
                  hs1
                  ((by norm_num : (55840 : ℝ) / 40000 ≤ (6981 : ℝ) / 5000).trans he0)
                  (he1.trans (by norm_num : (2793 : ℝ) / 2000 ≤ (55860 : ℝ) / 40000))
                  (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
              · exact b6r1_02ba_excluded.{u, v}
                  ((by norm_num : (20722 : ℝ) / 40000 ≤ (10361 : ℝ) / 20000).trans hs0)
                  hs1
                  ((by norm_num : (55860 : ℝ) / 40000 ≤ (2793 : ℝ) / 2000).trans he0)
                  (he1.trans (by norm_num : (5587 : ℝ) / 4000 ≤ (55880 : ℝ) / 40000))
                  (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          · rcases le_total ds ((10361 : ℝ) / 20000) with hs1 | hs0
            · exact b6r1_02a_excluded.{u, v}
                ((by norm_num : (10354 : ℝ) / 20000 ≤ (4143 : ℝ) / 8000).trans hs0)
                hs1
                ((by norm_num : (27930 : ℝ) / 20000 ≤ (5587 : ℝ) / 4000).trans he0)
                (he1.trans (by norm_num : (447 : ℝ) / 320 ≤ (27940 : ℝ) / 20000))
                (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
            · exact b6r1_02ba_excluded.{u, v}
                ((by norm_num : (20722 : ℝ) / 40000 ≤ (10361 : ℝ) / 20000).trans hs0)
                hs1
                ((by norm_num : (55860 : ℝ) / 40000 ≤ (5587 : ℝ) / 4000).trans he0)
                (he1.trans (by norm_num : (447 : ℝ) / 320 ≤ (55880 : ℝ) / 40000))
                (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · rcases le_total de ((11173 : ℝ) / 8000) with he1 | he0
        · rcases le_total ds ((82937 : ℝ) / 160000) with hs1 | hs0
          · rcases le_total de ((2793 : ℝ) / 2000) with he1 | he0
            · rcases le_total de ((1117 : ℝ) / 800) with he1 | he0
              · exact b6q1_03bba_excluded.{u, v}
                  hs0
                  (hs1.trans (by norm_num : (82937 : ℝ) / 160000 ≤ (20736 : ℝ) / 40000))
                  ((by norm_num : (55840 : ℝ) / 40000 ≤ (6981 : ℝ) / 5000).trans he0)
                  (he1.trans (by norm_num : (1117 : ℝ) / 800 ≤ (55850 : ℝ) / 40000))
                  (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
              · exact b6q1_03bbb_excluded.{u, v}
                  hs0
                  (hs1.trans (by norm_num : (82937 : ℝ) / 160000 ≤ (20736 : ℝ) / 40000))
                  ((by norm_num : (55850 : ℝ) / 40000 ≤ (1117 : ℝ) / 800).trans he0)
                  (he1.trans (by norm_num : (2793 : ℝ) / 2000 ≤ (55860 : ℝ) / 40000))
                  (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
            · exact b6sl_02_excluded.{u, v}
                ((by norm_num : (10361 : ℝ) / 20000 ≤ (20729 : ℝ) / 40000).trans hs0)
                (hs1.trans (by norm_num : (82937 : ℝ) / 160000 ≤ (10368 : ℝ) / 20000))
                ((by norm_num : (27930 : ℝ) / 20000 ≤ (2793 : ℝ) / 2000).trans he0)
                (he1.trans (by norm_num : (11173 : ℝ) / 8000 ≤ (27935 : ℝ) / 20000))
                (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          · rcases le_total de ((2793 : ℝ) / 2000) with he1 | he0
            · rcases le_total de ((1117 : ℝ) / 800) with he1 | he0
              · exact b6q1_03bba_excluded.{u, v}
                  ((by norm_num : (20729 : ℝ) / 40000 ≤ (82937 : ℝ) / 160000).trans hs0)
                  (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (20736 : ℝ) / 40000))
                  ((by norm_num : (55840 : ℝ) / 40000 ≤ (6981 : ℝ) / 5000).trans he0)
                  (he1.trans (by norm_num : (1117 : ℝ) / 800 ≤ (55850 : ℝ) / 40000))
                  (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
              · exact b6q1_03bbb_excluded.{u, v}
                  ((by norm_num : (20729 : ℝ) / 40000 ≤ (82937 : ℝ) / 160000).trans hs0)
                  (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (20736 : ℝ) / 40000))
                  ((by norm_num : (55850 : ℝ) / 40000 ≤ (1117 : ℝ) / 800).trans he0)
                  (he1.trans (by norm_num : (2793 : ℝ) / 2000 ≤ (55860 : ℝ) / 40000))
                  (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
            · exact b6sl_02_excluded.{u, v}
                ((by norm_num : (10361 : ℝ) / 20000 ≤ (82937 : ℝ) / 160000).trans hs0)
                (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (10368 : ℝ) / 20000))
                ((by norm_num : (27930 : ℝ) / 20000 ≤ (2793 : ℝ) / 2000).trans he0)
                (he1.trans (by norm_num : (11173 : ℝ) / 8000 ≤ (27935 : ℝ) / 20000))
                (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · rcases le_total ds ((8293 : ℝ) / 16000) with hs1 | hs0
          · rcases le_total de ((5587 : ℝ) / 4000) with he1 | he0
            · exact b6r1_02bbaa_excluded.{u, v}
                ((by norm_num : (41458 : ℝ) / 80000 ≤ (20729 : ℝ) / 40000).trans hs0)
                (hs1.trans (by norm_num : (8293 : ℝ) / 16000 ≤ (41465 : ℝ) / 80000))
                ((by norm_num : (111720 : ℝ) / 80000 ≤ (11173 : ℝ) / 8000).trans he0)
                (he1.trans (by norm_num : (5587 : ℝ) / 4000 ≤ (111740 : ℝ) / 80000))
                (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
            · exact b6sl_03_excluded.{u, v}
                ((by norm_num : (10361 : ℝ) / 20000 ≤ (20729 : ℝ) / 40000).trans hs0)
                (hs1.trans (by norm_num : (8293 : ℝ) / 16000 ≤ (10368 : ℝ) / 20000))
                ((by norm_num : (27935 : ℝ) / 20000 ≤ (5587 : ℝ) / 4000).trans he0)
                (he1.trans (by norm_num : (447 : ℝ) / 320 ≤ (27940 : ℝ) / 20000))
                (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          · rcases le_total de ((5587 : ℝ) / 4000) with he1 | he0
            · exact b6sl_02_excluded.{u, v}
                ((by norm_num : (10361 : ℝ) / 20000 ≤ (8293 : ℝ) / 16000).trans hs0)
                (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (10368 : ℝ) / 20000))
                ((by norm_num : (27930 : ℝ) / 20000 ≤ (11173 : ℝ) / 8000).trans he0)
                (he1.trans (by norm_num : (5587 : ℝ) / 4000 ≤ (27935 : ℝ) / 20000))
                (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
            · exact b6sl_03_excluded.{u, v}
                ((by norm_num : (10361 : ℝ) / 20000 ≤ (8293 : ℝ) / 16000).trans hs0)
                (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (10368 : ℝ) / 20000))
                ((by norm_num : (27935 : ℝ) / 20000 ≤ (5587 : ℝ) / 4000).trans he0)
                (he1.trans (by norm_num : (447 : ℝ) / 320 ≤ (27940 : ℝ) / 20000))
                (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    · rcases le_total ds ((10361 : ℝ) / 20000) with hs1 | hs0
      · exact ising_bottom_slab_excluded_of_holes_sub24.{u, v}
          hs0
          hs1
          he0
          he1
          hM
      · exact ising_bottom_slab_excluded_of_holes_sub25.{u, v}
          hs0
          hs1
          he0
          he1
          hM

private lemma ising_bottom_slab_excluded_of_holes_sub28 {ds de : ℝ}
    (hs0 : (517 : ℝ) / 1000 ≤ ds) (hs1 : ds ≤ (41409 : ℝ) / 80000)
    (he0 : (11181 : ℝ) / 8000 ≤ de) (he1 : de ≤ (6993 : ℝ) / 5000)
    (hM : isingMixedODE.{u, v} 15 (by decide) ds de) : False := by
  rcases le_total ds ((207 : ℝ) / 400) with hs1 | hs0
  · rcases le_total de ((5593 : ℝ) / 4000) with he1 | he0
    · rcases le_total ds ((20687 : ℝ) / 40000) with hs1 | hs0
      · rcases le_total ds ((41367 : ℝ) / 80000) with hs1 | hs0
        · rcases le_total de ((699 : ℝ) / 500) with he1 | he0
          · exact b6r2a_00_excluded.{u, v}
              ((by norm_num : (10340 : ℝ) / 20000 ≤ (517 : ℝ) / 1000).trans hs0)
              (hs1.trans (by norm_num : (41367 : ℝ) / 80000 ≤ (10347 : ℝ) / 20000))
              ((by norm_num : (27950 : ℝ) / 20000 ≤ (11181 : ℝ) / 8000).trans he0)
              (he1.trans (by norm_num : (699 : ℝ) / 500 ≤ (27960 : ℝ) / 20000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          · exact b6r2a_01aa_excluded.{u, v}
              ((by norm_num : (20680 : ℝ) / 40000 ≤ (517 : ℝ) / 1000).trans hs0)
              (hs1.trans (by norm_num : (41367 : ℝ) / 80000 ≤ (20687 : ℝ) / 40000))
              ((by norm_num : (55920 : ℝ) / 40000 ≤ (699 : ℝ) / 500).trans he0)
              (he1.trans (by norm_num : (5593 : ℝ) / 4000 ≤ (55930 : ℝ) / 40000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · rcases le_total de ((699 : ℝ) / 500) with he1 | he0
          · exact b6r2a_00_excluded.{u, v}
              ((by norm_num : (10340 : ℝ) / 20000 ≤ (41367 : ℝ) / 80000).trans hs0)
              (hs1.trans (by norm_num : (20687 : ℝ) / 40000 ≤ (10347 : ℝ) / 20000))
              ((by norm_num : (27950 : ℝ) / 20000 ≤ (11181 : ℝ) / 8000).trans he0)
              (he1.trans (by norm_num : (699 : ℝ) / 500 ≤ (27960 : ℝ) / 20000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          · exact b6r2a_01aa_excluded.{u, v}
              ((by norm_num : (20680 : ℝ) / 40000 ≤ (41367 : ℝ) / 80000).trans hs0)
              hs1
              ((by norm_num : (55920 : ℝ) / 40000 ≤ (699 : ℝ) / 500).trans he0)
              (he1.trans (by norm_num : (5593 : ℝ) / 4000 ≤ (55930 : ℝ) / 40000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · rcases le_total de ((699 : ℝ) / 500) with he1 | he0
        · rcases le_total ds ((10347 : ℝ) / 20000) with hs1 | hs0
          · exact b6r2a_00_excluded.{u, v}
              ((by norm_num : (10340 : ℝ) / 20000 ≤ (20687 : ℝ) / 40000).trans hs0)
              hs1
              ((by norm_num : (27950 : ℝ) / 20000 ≤ (11181 : ℝ) / 8000).trans he0)
              (he1.trans (by norm_num : (699 : ℝ) / 500 ≤ (27960 : ℝ) / 20000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          · exact b6r2a_02a_excluded.{u, v}
              ((by norm_num : (20694 : ℝ) / 40000 ≤ (10347 : ℝ) / 20000).trans hs0)
              (hs1.trans (by norm_num : (207 : ℝ) / 400 ≤ (20701 : ℝ) / 40000))
              ((by norm_num : (55900 : ℝ) / 40000 ≤ (11181 : ℝ) / 8000).trans he0)
              (he1.trans (by norm_num : (699 : ℝ) / 500 ≤ (55920 : ℝ) / 40000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · rcases le_total ds ((10347 : ℝ) / 20000) with hs1 | hs0
          · exact b6r2ax_00_excluded.{u, v}
              ((by norm_num : (41367 : ℝ) / 80000 ≤ (20687 : ℝ) / 40000).trans hs0)
              (hs1.trans (by norm_num : (10347 : ℝ) / 20000 ≤ (41388 : ℝ) / 80000))
              ((by norm_num : (111840 : ℝ) / 80000 ≤ (699 : ℝ) / 500).trans he0)
              (he1.trans (by norm_num : (5593 : ℝ) / 4000 ≤ (111860 : ℝ) / 80000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          · exact b6r2a_03a_excluded.{u, v}
              ((by norm_num : (20694 : ℝ) / 40000 ≤ (10347 : ℝ) / 20000).trans hs0)
              (hs1.trans (by norm_num : (207 : ℝ) / 400 ≤ (20701 : ℝ) / 40000))
              ((by norm_num : (55920 : ℝ) / 40000 ≤ (699 : ℝ) / 500).trans he0)
              (he1.trans (by norm_num : (5593 : ℝ) / 4000 ≤ (55940 : ℝ) / 40000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    · rcases le_total ds ((10347 : ℝ) / 20000) with hs1 | hs0
      · rcases le_total de ((2797 : ℝ) / 2000) with he1 | he0
        · exact b6r3a_01_excluded.{u, v}
            ((by norm_num : (10340 : ℝ) / 20000 ≤ (517 : ℝ) / 1000).trans hs0)
            hs1
            ((by norm_num : (27965 : ℝ) / 20000 ≤ (5593 : ℝ) / 4000).trans he0)
            (he1.trans (by norm_num : (2797 : ℝ) / 2000 ≤ (27970 : ℝ) / 20000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b6r3a_02_excluded.{u, v}
            ((by norm_num : (10340 : ℝ) / 20000 ≤ (517 : ℝ) / 1000).trans hs0)
            hs1
            ((by norm_num : (27970 : ℝ) / 20000 ≤ (2797 : ℝ) / 2000).trans he0)
            (he1.trans (by norm_num : (6993 : ℝ) / 5000 ≤ (27975 : ℝ) / 20000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · rcases le_total de ((2797 : ℝ) / 2000) with he1 | he0
        · exact b6r2a_03a_excluded.{u, v}
            ((by norm_num : (20694 : ℝ) / 40000 ≤ (10347 : ℝ) / 20000).trans hs0)
            (hs1.trans (by norm_num : (207 : ℝ) / 400 ≤ (20701 : ℝ) / 40000))
            ((by norm_num : (55920 : ℝ) / 40000 ≤ (5593 : ℝ) / 4000).trans he0)
            (he1.trans (by norm_num : (2797 : ℝ) / 2000 ≤ (55940 : ℝ) / 40000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b6r3a_06a_excluded.{u, v}
            ((by norm_num : (20694 : ℝ) / 40000 ≤ (10347 : ℝ) / 20000).trans hs0)
            (hs1.trans (by norm_num : (207 : ℝ) / 400 ≤ (20701 : ℝ) / 40000))
            ((by norm_num : (55940 : ℝ) / 40000 ≤ (2797 : ℝ) / 2000).trans he0)
            (he1.trans (by norm_num : (6993 : ℝ) / 5000 ≤ (55950 : ℝ) / 40000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
  · rcases le_total de ((699 : ℝ) / 500) with he1 | he0
    · rcases le_total ds ((647 : ℝ) / 1250) with hs1 | hs0
      · rcases le_total ds ((20701 : ℝ) / 40000) with hs1 | hs0
        · exact b6r2a_02a_excluded.{u, v}
            ((by norm_num : (20694 : ℝ) / 40000 ≤ (207 : ℝ) / 400).trans hs0)
            hs1
            ((by norm_num : (55900 : ℝ) / 40000 ≤ (11181 : ℝ) / 8000).trans he0)
            (he1.trans (by norm_num : (699 : ℝ) / 500 ≤ (55920 : ℝ) / 40000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · rcases le_total de ((5591 : ℝ) / 4000) with he1 | he0
          · exact b6r2a_02baa_excluded.{u, v}
              ((by norm_num : (41402 : ℝ) / 80000 ≤ (20701 : ℝ) / 40000).trans hs0)
              (hs1.trans (by norm_num : (647 : ℝ) / 1250 ≤ (41409 : ℝ) / 80000))
              ((by norm_num : (111800 : ℝ) / 80000 ≤ (11181 : ℝ) / 8000).trans he0)
              (he1.trans (by norm_num : (5591 : ℝ) / 4000 ≤ (111820 : ℝ) / 80000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          · exact b6r2az_00a_excluded.{u, v}
              ((by norm_num : (10350 : ℝ) / 20000 ≤ (20701 : ℝ) / 40000).trans hs0)
              (hs1.trans (by norm_num : (647 : ℝ) / 1250 ≤ (10352 : ℝ) / 20000))
              ((by norm_num : (27955 : ℝ) / 20000 ≤ (5591 : ℝ) / 4000).trans he0)
              (he1.trans (by norm_num : (699 : ℝ) / 500 ≤ (27960 : ℝ) / 20000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · rcases le_total de ((11183 : ℝ) / 8000) with he1 | he0
        · rcases le_total de ((5591 : ℝ) / 4000) with he1 | he0
          · exact b6r2a_02baa_excluded.{u, v}
              ((by norm_num : (41402 : ℝ) / 80000 ≤ (647 : ℝ) / 1250).trans hs0)
              hs1
              ((by norm_num : (111800 : ℝ) / 80000 ≤ (11181 : ℝ) / 8000).trans he0)
              (he1.trans (by norm_num : (5591 : ℝ) / 4000 ≤ (111820 : ℝ) / 80000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          · exact b6r2az_00ba_excluded.{u, v}
              ((by norm_num : (20704 : ℝ) / 40000 ≤ (647 : ℝ) / 1250).trans hs0)
              (hs1.trans (by norm_num : (41409 : ℝ) / 80000 ≤ (20708 : ℝ) / 40000))
              ((by norm_num : (55910 : ℝ) / 40000 ≤ (5591 : ℝ) / 4000).trans he0)
              (he1.trans (by norm_num : (11183 : ℝ) / 8000 ≤ (55915 : ℝ) / 40000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b6r2az_00bb_excluded.{u, v}
            ((by norm_num : (20704 : ℝ) / 40000 ≤ (647 : ℝ) / 1250).trans hs0)
            (hs1.trans (by norm_num : (41409 : ℝ) / 80000 ≤ (20708 : ℝ) / 40000))
            ((by norm_num : (55915 : ℝ) / 40000 ≤ (11183 : ℝ) / 8000).trans he0)
            (he1.trans (by norm_num : (699 : ℝ) / 500 ≤ (55920 : ℝ) / 40000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    · rcases le_total de ((2797 : ℝ) / 2000) with he1 | he0
      · rcases le_total ds ((20701 : ℝ) / 40000) with hs1 | hs0
        · exact b6r2a_03a_excluded.{u, v}
            ((by norm_num : (20694 : ℝ) / 40000 ≤ (207 : ℝ) / 400).trans hs0)
            hs1
            ((by norm_num : (55920 : ℝ) / 40000 ≤ (699 : ℝ) / 500).trans he0)
            (he1.trans (by norm_num : (2797 : ℝ) / 2000 ≤ (55940 : ℝ) / 40000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · rcases le_total de ((5593 : ℝ) / 4000) with he1 | he0
          · exact b6r2a_03baa_excluded.{u, v}
              ((by norm_num : (41402 : ℝ) / 80000 ≤ (20701 : ℝ) / 40000).trans hs0)
              hs1
              ((by norm_num : (111840 : ℝ) / 80000 ≤ (699 : ℝ) / 500).trans he0)
              (he1.trans (by norm_num : (5593 : ℝ) / 4000 ≤ (111860 : ℝ) / 80000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          · exact b6r2a_03bba_excluded.{u, v}
              ((by norm_num : (41402 : ℝ) / 80000 ≤ (20701 : ℝ) / 40000).trans hs0)
              hs1
              ((by norm_num : (111860 : ℝ) / 80000 ≤ (5593 : ℝ) / 4000).trans he0)
              (he1.trans (by norm_num : (2797 : ℝ) / 2000 ≤ (111880 : ℝ) / 80000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · rcases le_total ds ((20701 : ℝ) / 40000) with hs1 | hs0
        · exact b6r3a_06a_excluded.{u, v}
            ((by norm_num : (20694 : ℝ) / 40000 ≤ (207 : ℝ) / 400).trans hs0)
            hs1
            ((by norm_num : (55940 : ℝ) / 40000 ≤ (2797 : ℝ) / 2000).trans he0)
            (he1.trans (by norm_num : (6993 : ℝ) / 5000 ≤ (55950 : ℝ) / 40000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b6r3a_06b_excluded.{u, v}
            hs0
            (hs1.trans (by norm_num : (41409 : ℝ) / 80000 ≤ (20708 : ℝ) / 40000))
            ((by norm_num : (55940 : ℝ) / 40000 ≤ (2797 : ℝ) / 2000).trans he0)
            (he1.trans (by norm_num : (6993 : ℝ) / 5000 ≤ (55950 : ℝ) / 40000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)

private lemma ising_bottom_slab_excluded_of_holes_sub29 {ds de : ℝ}
    (hs0 : (517 : ℝ) / 1000 ≤ ds) (hs1 : ds ≤ (41409 : ℝ) / 80000)
    (he0 : (6993 : ℝ) / 5000 ≤ de) (he1 : de ≤ (13991 : ℝ) / 10000)
    (hM : isingMixedODE.{u, v} 15 (by decide) ds de) : False := by
  rcases le_total ds ((20687 : ℝ) / 40000) with hs1 | hs0
  · rcases le_total de ((11191 : ℝ) / 8000) with he1 | he0
    · rcases le_total de ((3497 : ℝ) / 2500) with he1 | he0
      · exact b6r4c_00a_excluded.{u, v}
          ((by norm_num : (20680 : ℝ) / 40000 ≤ (517 : ℝ) / 1000).trans hs0)
          hs1
          ((by norm_num : (55944 : ℝ) / 40000 ≤ (6993 : ℝ) / 5000).trans he0)
          (he1.trans (by norm_num : (3497 : ℝ) / 2500 ≤ (55952 : ℝ) / 40000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · exact b6r4c_01a_excluded.{u, v}
          ((by norm_num : (20680 : ℝ) / 40000 ≤ (517 : ℝ) / 1000).trans hs0)
          hs1
          ((by norm_num : (55952 : ℝ) / 40000 ≤ (3497 : ℝ) / 2500).trans he0)
          (he1.trans (by norm_num : (11191 : ℝ) / 8000 ≤ (55960 : ℝ) / 40000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    · rcases le_total de ((1399 : ℝ) / 1000) with he1 | he0
      · exact b6r4c_01a_excluded.{u, v}
          ((by norm_num : (20680 : ℝ) / 40000 ≤ (517 : ℝ) / 1000).trans hs0)
          hs1
          ((by norm_num : (55952 : ℝ) / 40000 ≤ (11191 : ℝ) / 8000).trans he0)
          (he1.trans (by norm_num : (1399 : ℝ) / 1000 ≤ (55960 : ℝ) / 40000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · exact b6r5c_00a_excluded.{u, v}
          ((by norm_num : (20680 : ℝ) / 40000 ≤ (517 : ℝ) / 1000).trans hs0)
          hs1
          ((by norm_num : (55960 : ℝ) / 40000 ≤ (1399 : ℝ) / 1000).trans he0)
          (he1.trans (by norm_num : (13991 : ℝ) / 10000 ≤ (55968 : ℝ) / 40000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
  · rcases le_total de ((3497 : ℝ) / 2500) with he1 | he0
    · rcases le_total ds ((20701 : ℝ) / 40000) with hs1 | hs0
      · rcases le_total ds ((10347 : ℝ) / 20000) with hs1 | hs0
        · exact b6r4c_00b_excluded.{u, v}
            hs0
            (hs1.trans (by norm_num : (10347 : ℝ) / 20000 ≤ (20694 : ℝ) / 40000))
            ((by norm_num : (55944 : ℝ) / 40000 ≤ (6993 : ℝ) / 5000).trans he0)
            (he1.trans (by norm_num : (3497 : ℝ) / 2500 ≤ (55952 : ℝ) / 40000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · rcases le_total de ((1119 : ℝ) / 800) with he1 | he0
          · exact b6r3a_06a_excluded.{u, v}
              ((by norm_num : (20694 : ℝ) / 40000 ≤ (10347 : ℝ) / 20000).trans hs0)
              hs1
              ((by norm_num : (55940 : ℝ) / 40000 ≤ (6993 : ℝ) / 5000).trans he0)
              (he1.trans (by norm_num : (1119 : ℝ) / 800 ≤ (55950 : ℝ) / 40000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          · exact b6r3a_07a_excluded.{u, v}
              ((by norm_num : (20694 : ℝ) / 40000 ≤ (10347 : ℝ) / 20000).trans hs0)
              hs1
              ((by norm_num : (55950 : ℝ) / 40000 ≤ (1119 : ℝ) / 800).trans he0)
              (he1.trans (by norm_num : (3497 : ℝ) / 2500 ≤ (55960 : ℝ) / 40000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · rcases le_total de ((1119 : ℝ) / 800) with he1 | he0
        · exact b6r3a_06b_excluded.{u, v}
            hs0
            (hs1.trans (by norm_num : (41409 : ℝ) / 80000 ≤ (20708 : ℝ) / 40000))
            ((by norm_num : (55940 : ℝ) / 40000 ≤ (6993 : ℝ) / 5000).trans he0)
            (he1.trans (by norm_num : (1119 : ℝ) / 800 ≤ (55950 : ℝ) / 40000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b6r3a_07ba_excluded.{u, v}
            ((by norm_num : (41402 : ℝ) / 80000 ≤ (20701 : ℝ) / 40000).trans hs0)
            hs1
            ((by norm_num : (111900 : ℝ) / 80000 ≤ (1119 : ℝ) / 800).trans he0)
            (he1.trans (by norm_num : (3497 : ℝ) / 2500 ≤ (111920 : ℝ) / 80000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    · rcases le_total ds ((20701 : ℝ) / 40000) with hs1 | hs0
      · rcases le_total ds ((10347 : ℝ) / 20000) with hs1 | hs0
        · rcases le_total de ((1399 : ℝ) / 1000) with he1 | he0
          · exact b6r4c_01b_excluded.{u, v}
              hs0
              (hs1.trans (by norm_num : (10347 : ℝ) / 20000 ≤ (20694 : ℝ) / 40000))
              ((by norm_num : (55952 : ℝ) / 40000 ≤ (3497 : ℝ) / 2500).trans he0)
              (he1.trans (by norm_num : (1399 : ℝ) / 1000 ≤ (55960 : ℝ) / 40000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          · exact b6r5c_00b_excluded.{u, v}
              hs0
              (hs1.trans (by norm_num : (10347 : ℝ) / 20000 ≤ (20694 : ℝ) / 40000))
              ((by norm_num : (55960 : ℝ) / 40000 ≤ (1399 : ℝ) / 1000).trans he0)
              (he1.trans (by norm_num : (13991 : ℝ) / 10000 ≤ (55968 : ℝ) / 40000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · rcases le_total de ((1399 : ℝ) / 1000) with he1 | he0
          · exact b6r3a_07a_excluded.{u, v}
              ((by norm_num : (20694 : ℝ) / 40000 ≤ (10347 : ℝ) / 20000).trans hs0)
              hs1
              ((by norm_num : (55950 : ℝ) / 40000 ≤ (3497 : ℝ) / 2500).trans he0)
              (he1.trans (by norm_num : (1399 : ℝ) / 1000 ≤ (55960 : ℝ) / 40000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          · exact b6r4cz_00_excluded.{u, v}
              hs0
              (hs1.trans (by norm_num : (20701 : ℝ) / 40000 ≤ (10354 : ℝ) / 20000))
              ((by norm_num : (27980 : ℝ) / 20000 ≤ (1399 : ℝ) / 1000).trans he0)
              (he1.trans (by norm_num : (13991 : ℝ) / 10000 ≤ (27982 : ℝ) / 20000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · rcases le_total de ((1399 : ℝ) / 1000) with he1 | he0
        · exact b6r3a_07ba_excluded.{u, v}
            ((by norm_num : (41402 : ℝ) / 80000 ≤ (20701 : ℝ) / 40000).trans hs0)
            hs1
            ((by norm_num : (111900 : ℝ) / 80000 ≤ (3497 : ℝ) / 2500).trans he0)
            (he1.trans (by norm_num : (1399 : ℝ) / 1000 ≤ (111920 : ℝ) / 80000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b6r4cz_00_excluded.{u, v}
            ((by norm_num : (10347 : ℝ) / 20000 ≤ (20701 : ℝ) / 40000).trans hs0)
            (hs1.trans (by norm_num : (41409 : ℝ) / 80000 ≤ (10354 : ℝ) / 20000))
            ((by norm_num : (27980 : ℝ) / 20000 ≤ (1399 : ℝ) / 1000).trans he0)
            (he1.trans (by norm_num : (13991 : ℝ) / 10000 ≤ (27982 : ℝ) / 20000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)

private lemma ising_bottom_slab_excluded_of_holes_sub30 {ds de : ℝ}
    (hs0 : (41409 : ℝ) / 80000 ≤ ds) (hs1 : ds ≤ (324 : ℝ) / 625)
    (he0 : (11181 : ℝ) / 8000 ≤ de) (he1 : de ≤ (2797 : ℝ) / 2000)
    (hM : isingMixedODE.{u, v} 15 (by decide) ds de) : False := by
  rcases le_total ds ((41423 : ℝ) / 80000) with hs1 | hs0
  · rcases le_total de ((699 : ℝ) / 500) with he1 | he0
    · rcases le_total de ((11183 : ℝ) / 8000) with he1 | he0
      · rcases le_total ds ((5177 : ℝ) / 10000) with hs1 | hs0
        · rcases le_total de ((5591 : ℝ) / 4000) with he1 | he0
          · exact b6sh_06_excluded.{u, v}
              ((by norm_num : (10347 : ℝ) / 20000 ≤ (41409 : ℝ) / 80000).trans hs0)
              (hs1.trans (by norm_num : (5177 : ℝ) / 10000 ≤ (10354 : ℝ) / 20000))
              ((by norm_num : (27950 : ℝ) / 20000 ≤ (11181 : ℝ) / 8000).trans he0)
              (he1.trans (by norm_num : (5591 : ℝ) / 4000 ≤ (27955 : ℝ) / 20000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          · exact b6r2az_00ba_excluded.{u, v}
              ((by norm_num : (20704 : ℝ) / 40000 ≤ (41409 : ℝ) / 80000).trans hs0)
              (hs1.trans (by norm_num : (5177 : ℝ) / 10000 ≤ (20708 : ℝ) / 40000))
              ((by norm_num : (55910 : ℝ) / 40000 ≤ (5591 : ℝ) / 4000).trans he0)
              (he1.trans (by norm_num : (11183 : ℝ) / 8000 ≤ (55915 : ℝ) / 40000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b6r2b_00_excluded.{u, v}
            ((by norm_num : (10354 : ℝ) / 20000 ≤ (5177 : ℝ) / 10000).trans hs0)
            (hs1.trans (by norm_num : (41423 : ℝ) / 80000 ≤ (10361 : ℝ) / 20000))
            ((by norm_num : (27950 : ℝ) / 20000 ≤ (11181 : ℝ) / 8000).trans he0)
            (he1.trans (by norm_num : (11183 : ℝ) / 8000 ≤ (27960 : ℝ) / 20000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · rcases le_total ds ((5177 : ℝ) / 10000) with hs1 | hs0
        · exact b6r2az_00bb_excluded.{u, v}
            ((by norm_num : (20704 : ℝ) / 40000 ≤ (41409 : ℝ) / 80000).trans hs0)
            (hs1.trans (by norm_num : (5177 : ℝ) / 10000 ≤ (20708 : ℝ) / 40000))
            ((by norm_num : (55915 : ℝ) / 40000 ≤ (11183 : ℝ) / 8000).trans he0)
            (he1.trans (by norm_num : (699 : ℝ) / 500 ≤ (55920 : ℝ) / 40000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b6r2b_00_excluded.{u, v}
            ((by norm_num : (10354 : ℝ) / 20000 ≤ (5177 : ℝ) / 10000).trans hs0)
            (hs1.trans (by norm_num : (41423 : ℝ) / 80000 ≤ (10361 : ℝ) / 20000))
            ((by norm_num : (27950 : ℝ) / 20000 ≤ (11183 : ℝ) / 8000).trans he0)
            (he1.trans (by norm_num : (699 : ℝ) / 500 ≤ (27960 : ℝ) / 20000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    · rcases le_total ds ((5177 : ℝ) / 10000) with hs1 | hs0
      · rcases le_total de ((11187 : ℝ) / 8000) with he1 | he0
        · rcases le_total de ((5593 : ℝ) / 4000) with he1 | he0
          · exact b6r2a_03bab_excluded.{u, v}
              hs0
              (hs1.trans (by norm_num : (5177 : ℝ) / 10000 ≤ (41416 : ℝ) / 80000))
              ((by norm_num : (111840 : ℝ) / 80000 ≤ (699 : ℝ) / 500).trans he0)
              (he1.trans (by norm_num : (5593 : ℝ) / 4000 ≤ (111860 : ℝ) / 80000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          · exact b6r2a_03bbba_excluded.{u, v}
              hs0
              (hs1.trans (by norm_num : (5177 : ℝ) / 10000 ≤ (41416 : ℝ) / 80000))
              ((by norm_num : (111860 : ℝ) / 80000 ≤ (5593 : ℝ) / 4000).trans he0)
              (he1.trans (by norm_num : (11187 : ℝ) / 8000 ≤ (111870 : ℝ) / 80000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b6r3a_05b_excluded.{u, v}
            ((by norm_num : (20701 : ℝ) / 40000 ≤ (41409 : ℝ) / 80000).trans hs0)
            (hs1.trans (by norm_num : (5177 : ℝ) / 10000 ≤ (20708 : ℝ) / 40000))
            ((by norm_num : (55930 : ℝ) / 40000 ≤ (11187 : ℝ) / 8000).trans he0)
            (he1.trans (by norm_num : (2797 : ℝ) / 2000 ≤ (55940 : ℝ) / 40000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · rcases le_total de ((11187 : ℝ) / 8000) with he1 | he0
        · rcases le_total de ((5593 : ℝ) / 4000) with he1 | he0
          · exact b6r2b_01aa_excluded.{u, v}
              ((by norm_num : (20708 : ℝ) / 40000 ≤ (5177 : ℝ) / 10000).trans hs0)
              (hs1.trans (by norm_num : (41423 : ℝ) / 80000 ≤ (20715 : ℝ) / 40000))
              ((by norm_num : (55920 : ℝ) / 40000 ≤ (699 : ℝ) / 500).trans he0)
              (he1.trans (by norm_num : (5593 : ℝ) / 4000 ≤ (55930 : ℝ) / 40000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          · exact b6r2b_01abaa_excluded.{u, v}
              ((by norm_num : (41416 : ℝ) / 80000 ≤ (5177 : ℝ) / 10000).trans hs0)
              hs1
              ((by norm_num : (111860 : ℝ) / 80000 ≤ (5593 : ℝ) / 4000).trans he0)
              (he1.trans (by norm_num : (11187 : ℝ) / 8000 ≤ (111870 : ℝ) / 80000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · rcases le_total ds ((82839 : ℝ) / 160000) with hs1 | hs0
          · exact b6r2b_01ababa_excluded.{u, v}
              ((by norm_num : (82832 : ℝ) / 160000 ≤ (5177 : ℝ) / 10000).trans hs0)
              hs1
              ((by norm_num : (223740 : ℝ) / 160000 ≤ (11187 : ℝ) / 8000).trans he0)
              (he1.trans (by norm_num : (2797 : ℝ) / 2000 ≤ (223760 : ℝ) / 160000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          · exact b6r2b_01ababb_excluded.{u, v}
              hs0
              (hs1.trans (by norm_num : (41423 : ℝ) / 80000 ≤ (82846 : ℝ) / 160000))
              ((by norm_num : (223740 : ℝ) / 160000 ≤ (11187 : ℝ) / 8000).trans he0)
              (he1.trans (by norm_num : (2797 : ℝ) / 2000 ≤ (223760 : ℝ) / 160000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
  · rcases le_total ds ((10361 : ℝ) / 20000) with hs1 | hs0
    · rcases le_total de ((5593 : ℝ) / 4000) with he1 | he0
      · rcases le_total ds ((4143 : ℝ) / 8000) with hs1 | hs0
        · rcases le_total de ((699 : ℝ) / 500) with he1 | he0
          · exact b6r2b_00_excluded.{u, v}
              ((by norm_num : (10354 : ℝ) / 20000 ≤ (41423 : ℝ) / 80000).trans hs0)
              (hs1.trans (by norm_num : (4143 : ℝ) / 8000 ≤ (10361 : ℝ) / 20000))
              ((by norm_num : (27950 : ℝ) / 20000 ≤ (11181 : ℝ) / 8000).trans he0)
              (he1.trans (by norm_num : (699 : ℝ) / 500 ≤ (27960 : ℝ) / 20000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          · exact b6r2b_01aa_excluded.{u, v}
              ((by norm_num : (20708 : ℝ) / 40000 ≤ (41423 : ℝ) / 80000).trans hs0)
              (hs1.trans (by norm_num : (4143 : ℝ) / 8000 ≤ (20715 : ℝ) / 40000))
              ((by norm_num : (55920 : ℝ) / 40000 ≤ (699 : ℝ) / 500).trans he0)
              (he1.trans (by norm_num : (5593 : ℝ) / 4000 ≤ (55930 : ℝ) / 40000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · rcases le_total de ((699 : ℝ) / 500) with he1 | he0
          · exact b6r2b_00_excluded.{u, v}
              ((by norm_num : (10354 : ℝ) / 20000 ≤ (4143 : ℝ) / 8000).trans hs0)
              hs1
              ((by norm_num : (27950 : ℝ) / 20000 ≤ (11181 : ℝ) / 8000).trans he0)
              (he1.trans (by norm_num : (699 : ℝ) / 500 ≤ (27960 : ℝ) / 20000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          · exact b6r2b_01b_excluded.{u, v}
              ((by norm_num : (20715 : ℝ) / 40000 ≤ (4143 : ℝ) / 8000).trans hs0)
              (hs1.trans (by norm_num : (10361 : ℝ) / 20000 ≤ (20722 : ℝ) / 40000))
              ((by norm_num : (55920 : ℝ) / 40000 ≤ (699 : ℝ) / 500).trans he0)
              (he1.trans (by norm_num : (5593 : ℝ) / 4000 ≤ (55940 : ℝ) / 40000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · rcases le_total ds ((4143 : ℝ) / 8000) with hs1 | hs0
        · exact b6r2b_01abb_excluded.{u, v}
            hs0
            (hs1.trans (by norm_num : (4143 : ℝ) / 8000 ≤ (41430 : ℝ) / 80000))
            ((by norm_num : (111860 : ℝ) / 80000 ≤ (5593 : ℝ) / 4000).trans he0)
            (he1.trans (by norm_num : (2797 : ℝ) / 2000 ≤ (111880 : ℝ) / 80000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b6r2b_01b_excluded.{u, v}
            ((by norm_num : (20715 : ℝ) / 40000 ≤ (4143 : ℝ) / 8000).trans hs0)
            (hs1.trans (by norm_num : (10361 : ℝ) / 20000 ≤ (20722 : ℝ) / 40000))
            ((by norm_num : (55920 : ℝ) / 40000 ≤ (5593 : ℝ) / 4000).trans he0)
            (he1.trans (by norm_num : (2797 : ℝ) / 2000 ≤ (55940 : ℝ) / 40000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    · rcases le_total de ((699 : ℝ) / 500) with he1 | he0
      · rcases le_total ds ((20729 : ℝ) / 40000) with hs1 | hs0
        · exact b6r2b_02a_excluded.{u, v}
            ((by norm_num : (20722 : ℝ) / 40000 ≤ (10361 : ℝ) / 20000).trans hs0)
            hs1
            ((by norm_num : (55900 : ℝ) / 40000 ≤ (11181 : ℝ) / 8000).trans he0)
            (he1.trans (by norm_num : (699 : ℝ) / 500 ≤ (55920 : ℝ) / 40000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · rcases le_total de ((5591 : ℝ) / 4000) with he1 | he0
          · exact b6r2b_02ba_excluded.{u, v}
              hs0
              (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (20736 : ℝ) / 40000))
              ((by norm_num : (55900 : ℝ) / 40000 ≤ (11181 : ℝ) / 8000).trans he0)
              (he1.trans (by norm_num : (5591 : ℝ) / 4000 ≤ (55910 : ℝ) / 40000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          · exact b6r2b_02bb_excluded.{u, v}
              hs0
              (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (20736 : ℝ) / 40000))
              ((by norm_num : (55910 : ℝ) / 40000 ≤ (5591 : ℝ) / 4000).trans he0)
              (he1.trans (by norm_num : (699 : ℝ) / 500 ≤ (55920 : ℝ) / 40000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · rcases le_total ds ((20729 : ℝ) / 40000) with hs1 | hs0
        · exact b6r2b_03a_excluded.{u, v}
            ((by norm_num : (20722 : ℝ) / 40000 ≤ (10361 : ℝ) / 20000).trans hs0)
            hs1
            ((by norm_num : (55920 : ℝ) / 40000 ≤ (699 : ℝ) / 500).trans he0)
            (he1.trans (by norm_num : (2797 : ℝ) / 2000 ≤ (55940 : ℝ) / 40000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b6r2b_03b_excluded.{u, v}
            hs0
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (20736 : ℝ) / 40000))
            ((by norm_num : (55920 : ℝ) / 40000 ≤ (699 : ℝ) / 500).trans he0)
            (he1.trans (by norm_num : (2797 : ℝ) / 2000 ≤ (55940 : ℝ) / 40000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)

private lemma ising_bottom_slab_excluded_of_holes_sub31 {ds de : ℝ}
    (hs0 : (41409 : ℝ) / 80000 ≤ ds) (hs1 : ds ≤ (324 : ℝ) / 625)
    (he0 : (2797 : ℝ) / 2000 ≤ de) (he1 : de ≤ (13991 : ℝ) / 10000)
    (hM : isingMixedODE.{u, v} 15 (by decide) ds de) : False := by
  rcases le_total ds ((41423 : ℝ) / 80000) with hs1 | hs0
  · rcases le_total de ((11191 : ℝ) / 8000) with he1 | he0
    · rcases le_total de ((3497 : ℝ) / 2500) with he1 | he0
      · rcases le_total ds ((5177 : ℝ) / 10000) with hs1 | hs0
        · rcases le_total de ((1119 : ℝ) / 800) with he1 | he0
          · exact b6r3a_06b_excluded.{u, v}
              ((by norm_num : (20701 : ℝ) / 40000 ≤ (41409 : ℝ) / 80000).trans hs0)
              (hs1.trans (by norm_num : (5177 : ℝ) / 10000 ≤ (20708 : ℝ) / 40000))
              ((by norm_num : (55940 : ℝ) / 40000 ≤ (2797 : ℝ) / 2000).trans he0)
              (he1.trans (by norm_num : (1119 : ℝ) / 800 ≤ (55950 : ℝ) / 40000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          · exact b6r3a_07bba_excluded.{u, v}
              hs0
              (hs1.trans (by norm_num : (5177 : ℝ) / 10000 ≤ (41416 : ℝ) / 80000))
              ((by norm_num : (111900 : ℝ) / 80000 ≤ (1119 : ℝ) / 800).trans he0)
              (he1.trans (by norm_num : (3497 : ℝ) / 2500 ≤ (111910 : ℝ) / 80000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · rcases le_total de ((1119 : ℝ) / 800) with he1 | he0
          · exact b6r3b_02_excluded.{u, v}
              ((by norm_num : (10354 : ℝ) / 20000 ≤ (5177 : ℝ) / 10000).trans hs0)
              (hs1.trans (by norm_num : (41423 : ℝ) / 80000 ≤ (10361 : ℝ) / 20000))
              ((by norm_num : (27970 : ℝ) / 20000 ≤ (2797 : ℝ) / 2000).trans he0)
              (he1.trans (by norm_num : (1119 : ℝ) / 800 ≤ (27975 : ℝ) / 20000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          · exact b6r3b_03aaa_excluded.{u, v}
              ((by norm_num : (41416 : ℝ) / 80000 ≤ (5177 : ℝ) / 10000).trans hs0)
              hs1
              ((by norm_num : (111900 : ℝ) / 80000 ≤ (1119 : ℝ) / 800).trans he0)
              (he1.trans (by norm_num : (3497 : ℝ) / 2500 ≤ (111910 : ℝ) / 80000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · rcases le_total ds ((5177 : ℝ) / 10000) with hs1 | hs0
        · exact b6r3a_07bba_excluded.{u, v}
            hs0
            (hs1.trans (by norm_num : (5177 : ℝ) / 10000 ≤ (41416 : ℝ) / 80000))
            ((by norm_num : (111900 : ℝ) / 80000 ≤ (3497 : ℝ) / 2500).trans he0)
            (he1.trans (by norm_num : (11191 : ℝ) / 8000 ≤ (111910 : ℝ) / 80000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b6r3b_03aaa_excluded.{u, v}
            ((by norm_num : (41416 : ℝ) / 80000 ≤ (5177 : ℝ) / 10000).trans hs0)
            hs1
            ((by norm_num : (111900 : ℝ) / 80000 ≤ (3497 : ℝ) / 2500).trans he0)
            (he1.trans (by norm_num : (11191 : ℝ) / 8000 ≤ (111910 : ℝ) / 80000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    · rcases le_total ds ((5177 : ℝ) / 10000) with hs1 | hs0
      · rcases le_total de ((1399 : ℝ) / 1000) with he1 | he0
        · exact b6r4c_04_excluded.{u, v}
            ((by norm_num : (10347 : ℝ) / 20000 ≤ (41409 : ℝ) / 80000).trans hs0)
            (hs1.trans (by norm_num : (5177 : ℝ) / 10000 ≤ (10354 : ℝ) / 20000))
            ((by norm_num : (27976 : ℝ) / 20000 ≤ (11191 : ℝ) / 8000).trans he0)
            (he1.trans (by norm_num : (1399 : ℝ) / 1000 ≤ (27980 : ℝ) / 20000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b6r4cz_00_excluded.{u, v}
            ((by norm_num : (10347 : ℝ) / 20000 ≤ (41409 : ℝ) / 80000).trans hs0)
            (hs1.trans (by norm_num : (5177 : ℝ) / 10000 ≤ (10354 : ℝ) / 20000))
            ((by norm_num : (27980 : ℝ) / 20000 ≤ (1399 : ℝ) / 1000).trans he0)
            (he1.trans (by norm_num : (13991 : ℝ) / 10000 ≤ (27982 : ℝ) / 20000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · rcases le_total ds ((82839 : ℝ) / 160000) with hs1 | hs0
        · rcases le_total de ((1399 : ℝ) / 1000) with he1 | he0
          · exact b6r3b_03aaba_excluded.{u, v}
              ((by norm_num : (82832 : ℝ) / 160000 ≤ (5177 : ℝ) / 10000).trans hs0)
              hs1
              ((by norm_num : (223820 : ℝ) / 160000 ≤ (11191 : ℝ) / 8000).trans he0)
              (he1.trans (by norm_num : (1399 : ℝ) / 1000 ≤ (223840 : ℝ) / 160000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          · exact b6r4b_02_excluded.{u, v}
              ((by norm_num : (10354 : ℝ) / 20000 ≤ (5177 : ℝ) / 10000).trans hs0)
              (hs1.trans (by norm_num : (82839 : ℝ) / 160000 ≤ (10361 : ℝ) / 20000))
              ((by norm_num : (27980 : ℝ) / 20000 ≤ (1399 : ℝ) / 1000).trans he0)
              (he1.trans (by norm_num : (13991 : ℝ) / 10000 ≤ (27984 : ℝ) / 20000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · rcases le_total de ((1399 : ℝ) / 1000) with he1 | he0
          · exact b6r3b_03aabb_excluded.{u, v}
              hs0
              (hs1.trans (by norm_num : (41423 : ℝ) / 80000 ≤ (82846 : ℝ) / 160000))
              ((by norm_num : (223820 : ℝ) / 160000 ≤ (11191 : ℝ) / 8000).trans he0)
              (he1.trans (by norm_num : (1399 : ℝ) / 1000 ≤ (223840 : ℝ) / 160000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          · exact b6r4b_02_excluded.{u, v}
              ((by norm_num : (10354 : ℝ) / 20000 ≤ (82839 : ℝ) / 160000).trans hs0)
              (hs1.trans (by norm_num : (41423 : ℝ) / 80000 ≤ (10361 : ℝ) / 20000))
              ((by norm_num : (27980 : ℝ) / 20000 ≤ (1399 : ℝ) / 1000).trans he0)
              (he1.trans (by norm_num : (13991 : ℝ) / 10000 ≤ (27984 : ℝ) / 20000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
  · rcases le_total ds ((10361 : ℝ) / 20000) with hs1 | hs0
    · rcases le_total de ((1399 : ℝ) / 1000) with he1 | he0
      · rcases le_total ds ((4143 : ℝ) / 8000) with hs1 | hs0
        · rcases le_total de ((1119 : ℝ) / 800) with he1 | he0
          · exact b6r3b_02_excluded.{u, v}
              ((by norm_num : (10354 : ℝ) / 20000 ≤ (41423 : ℝ) / 80000).trans hs0)
              (hs1.trans (by norm_num : (4143 : ℝ) / 8000 ≤ (10361 : ℝ) / 20000))
              ((by norm_num : (27970 : ℝ) / 20000 ≤ (2797 : ℝ) / 2000).trans he0)
              (he1.trans (by norm_num : (1119 : ℝ) / 800 ≤ (27975 : ℝ) / 20000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          · exact b6r3b_03ab_excluded.{u, v}
              hs0
              (hs1.trans (by norm_num : (4143 : ℝ) / 8000 ≤ (41430 : ℝ) / 80000))
              ((by norm_num : (111900 : ℝ) / 80000 ≤ (1119 : ℝ) / 800).trans he0)
              (he1.trans (by norm_num : (1399 : ℝ) / 1000 ≤ (111920 : ℝ) / 80000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · rcases le_total de ((1119 : ℝ) / 800) with he1 | he0
          · exact b6r3b_02_excluded.{u, v}
              ((by norm_num : (10354 : ℝ) / 20000 ≤ (4143 : ℝ) / 8000).trans hs0)
              hs1
              ((by norm_num : (27970 : ℝ) / 20000 ≤ (2797 : ℝ) / 2000).trans he0)
              (he1.trans (by norm_num : (1119 : ℝ) / 800 ≤ (27975 : ℝ) / 20000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          · exact b6r3b_03b_excluded.{u, v}
              ((by norm_num : (20715 : ℝ) / 40000 ≤ (4143 : ℝ) / 8000).trans hs0)
              (hs1.trans (by norm_num : (10361 : ℝ) / 20000 ≤ (20722 : ℝ) / 40000))
              ((by norm_num : (55950 : ℝ) / 40000 ≤ (1119 : ℝ) / 800).trans he0)
              (he1.trans (by norm_num : (1399 : ℝ) / 1000 ≤ (55960 : ℝ) / 40000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · exact b6r4b_02_excluded.{u, v}
          ((by norm_num : (10354 : ℝ) / 20000 ≤ (41423 : ℝ) / 80000).trans hs0)
          hs1
          ((by norm_num : (27980 : ℝ) / 20000 ≤ (1399 : ℝ) / 1000).trans he0)
          (he1.trans (by norm_num : (13991 : ℝ) / 10000 ≤ (27984 : ℝ) / 20000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    · rcases le_total de ((1399 : ℝ) / 1000) with he1 | he0
      · rcases le_total de ((1119 : ℝ) / 800) with he1 | he0
        · exact b6r3b_06_excluded.{u, v}
            hs0
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (10368 : ℝ) / 20000))
            ((by norm_num : (27970 : ℝ) / 20000 ≤ (2797 : ℝ) / 2000).trans he0)
            (he1.trans (by norm_num : (1119 : ℝ) / 800 ≤ (27975 : ℝ) / 20000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b6r3b_07_excluded.{u, v}
            hs0
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (10368 : ℝ) / 20000))
            ((by norm_num : (27975 : ℝ) / 20000 ≤ (1119 : ℝ) / 800).trans he0)
            (he1.trans (by norm_num : (1399 : ℝ) / 1000 ≤ (27980 : ℝ) / 20000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · exact b6r4b_07_excluded.{u, v}
          hs0
          (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (10368 : ℝ) / 20000))
          ((by norm_num : (27980 : ℝ) / 20000 ≤ (1399 : ℝ) / 1000).trans he0)
          (he1.trans (by norm_num : (13991 : ℝ) / 10000 ≤ (27984 : ℝ) / 20000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)

private lemma ising_bottom_slab_excluded_of_holes_sub32 (P : BottomSlabHoles.{u, v}) {ds de : ℝ}
    (hs0 : (517 : ℝ) / 1000 ≤ ds) (hs1 : ds ≤ (207 : ℝ) / 400)
    (he0 : (13991 : ℝ) / 10000 ≤ de) (he1 : de ≤ (7 : ℝ) / 5)
    (hM : isingMixedODE.{u, v} 15 (by decide) ds de) : False := by
  rcases le_total ds ((20687 : ℝ) / 40000) with hs1 | hs0
  · rcases le_total de ((13993 : ℝ) / 10000) with he1 | he0
    · rcases le_total ds ((41367 : ℝ) / 80000) with hs1 | hs0
      · rcases le_total de ((1749 : ℝ) / 1250) with he1 | he0
        · exact b6r5c_00a_excluded.{u, v}
            ((by norm_num : (20680 : ℝ) / 40000 ≤ (517 : ℝ) / 1000).trans hs0)
            (hs1.trans (by norm_num : (41367 : ℝ) / 80000 ≤ (20687 : ℝ) / 40000))
            ((by norm_num : (55960 : ℝ) / 40000 ≤ (13991 : ℝ) / 10000).trans he0)
            (he1.trans (by norm_num : (1749 : ℝ) / 1250 ≤ (55968 : ℝ) / 40000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b6r5c_01aaa_excluded.{u, v}
            ((by norm_num : (41360 : ℝ) / 80000 ≤ (517 : ℝ) / 1000).trans hs0)
            hs1
            ((by norm_num : (111936 : ℝ) / 80000 ≤ (1749 : ℝ) / 1250).trans he0)
            (he1.trans (by norm_num : (13993 : ℝ) / 10000 ≤ (111944 : ℝ) / 80000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · rcases le_total de ((1749 : ℝ) / 1250) with he1 | he0
        · exact b6r5c_00a_excluded.{u, v}
            ((by norm_num : (20680 : ℝ) / 40000 ≤ (41367 : ℝ) / 80000).trans hs0)
            hs1
            ((by norm_num : (55960 : ℝ) / 40000 ≤ (13991 : ℝ) / 10000).trans he0)
            (he1.trans (by norm_num : (1749 : ℝ) / 1250 ≤ (55968 : ℝ) / 40000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b6r5cx_00a_excluded.{u, v}
            ((by norm_num : (20680 : ℝ) / 40000 ≤ (41367 : ℝ) / 80000).trans hs0)
            hs1
            ((by norm_num : (55968 : ℝ) / 40000 ≤ (1749 : ℝ) / 1250).trans he0)
            (he1.trans (by norm_num : (13993 : ℝ) / 10000 ≤ (55972 : ℝ) / 40000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    · rcases le_total ds ((82727 : ℝ) / 160000) with hs1 | hs0
      · rcases le_total de ((27987 : ℝ) / 20000) with he1 | he0
        · exact b6r5c_01aabaa_excluded.{u, v}
            ((by norm_num : (82720 : ℝ) / 160000 ≤ (517 : ℝ) / 1000).trans hs0)
            hs1
            ((by norm_num : (223888 : ℝ) / 160000 ≤ (13993 : ℝ) / 10000).trans he0)
            (he1.trans (by norm_num : (27987 : ℝ) / 20000 ≤ (223896 : ℝ) / 160000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact P.hole0
            hs0
            hs1
            he0
            he1
            hM
      · exact P.hole1
          hs0
          (hs1.trans (by norm_num : (20687 : ℝ) / 40000 ≤ (10347 : ℝ) / 20000))
          he0
          he1
          hM
  · rcases le_total de ((13993 : ℝ) / 10000) with he1 | he0
    · rcases le_total ds ((10347 : ℝ) / 20000) with hs1 | hs0
      · rcases le_total de ((1749 : ℝ) / 1250) with he1 | he0
        · exact b6r5c_00b_excluded.{u, v}
            hs0
            (hs1.trans (by norm_num : (10347 : ℝ) / 20000 ≤ (20694 : ℝ) / 40000))
            ((by norm_num : (55960 : ℝ) / 40000 ≤ (13991 : ℝ) / 10000).trans he0)
            (he1.trans (by norm_num : (1749 : ℝ) / 1250 ≤ (55968 : ℝ) / 40000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b6r5cx_00b_excluded.{u, v}
            hs0
            (hs1.trans (by norm_num : (10347 : ℝ) / 20000 ≤ (20694 : ℝ) / 40000))
            ((by norm_num : (55968 : ℝ) / 40000 ≤ (1749 : ℝ) / 1250).trans he0)
            (he1.trans (by norm_num : (13993 : ℝ) / 10000 ≤ (55972 : ℝ) / 40000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · rcases le_total de ((1749 : ℝ) / 1250) with he1 | he0
        · exact b6r5c_02a_excluded.{u, v}
            ((by norm_num : (20694 : ℝ) / 40000 ≤ (10347 : ℝ) / 20000).trans hs0)
            (hs1.trans (by norm_num : (207 : ℝ) / 400 ≤ (20701 : ℝ) / 40000))
            ((by norm_num : (55960 : ℝ) / 40000 ≤ (13991 : ℝ) / 10000).trans he0)
            (he1.trans (by norm_num : (1749 : ℝ) / 1250 ≤ (55968 : ℝ) / 40000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b6r5c_03a_excluded.{u, v}
            ((by norm_num : (20694 : ℝ) / 40000 ≤ (10347 : ℝ) / 20000).trans hs0)
            (hs1.trans (by norm_num : (207 : ℝ) / 400 ≤ (20701 : ℝ) / 40000))
            ((by norm_num : (55968 : ℝ) / 40000 ≤ (1749 : ℝ) / 1250).trans he0)
            (he1.trans (by norm_num : (13993 : ℝ) / 10000 ≤ (55976 : ℝ) / 40000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    · rcases le_total ds ((10347 : ℝ) / 20000) with hs1 | hs0
      · exact P.hole1
          ((by norm_num : (82727 : ℝ) / 160000 ≤ (20687 : ℝ) / 40000).trans hs0)
          hs1
          he0
          he1
          hM
      · rcases le_total de ((6997 : ℝ) / 5000) with he1 | he0
        · exact b6r5c_03a_excluded.{u, v}
            ((by norm_num : (20694 : ℝ) / 40000 ≤ (10347 : ℝ) / 20000).trans hs0)
            (hs1.trans (by norm_num : (207 : ℝ) / 400 ≤ (20701 : ℝ) / 40000))
            ((by norm_num : (55968 : ℝ) / 40000 ≤ (13993 : ℝ) / 10000).trans he0)
            (he1.trans (by norm_num : (6997 : ℝ) / 5000 ≤ (55976 : ℝ) / 40000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact P.hole2
            hs0
            hs1
            he0
            he1
            hM

private lemma ising_bottom_slab_excluded_of_holes_sub33 (P : BottomSlabHoles.{u, v}) {ds de : ℝ}
    (hs0 : (207 : ℝ) / 400 ≤ ds) (hs1 : ds ≤ (4141 : ℝ) / 8000)
    (he0 : (13991 : ℝ) / 10000 ≤ de) (he1 : de ≤ (7 : ℝ) / 5)
    (hM : isingMixedODE.{u, v} 15 (by decide) ds de) : False := by
  rcases le_total de ((2799 : ℝ) / 2000) with he1 | he0
  · rcases le_total de ((13993 : ℝ) / 10000) with he1 | he0
    · rcases le_total ds ((41409 : ℝ) / 80000) with hs1 | hs0
      · rcases le_total ds ((20701 : ℝ) / 40000) with hs1 | hs0
        · rcases le_total de ((1749 : ℝ) / 1250) with he1 | he0
          · exact b6r5c_02a_excluded.{u, v}
              ((by norm_num : (20694 : ℝ) / 40000 ≤ (207 : ℝ) / 400).trans hs0)
              hs1
              ((by norm_num : (55960 : ℝ) / 40000 ≤ (13991 : ℝ) / 10000).trans he0)
              (he1.trans (by norm_num : (1749 : ℝ) / 1250 ≤ (55968 : ℝ) / 40000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          · exact b6r5c_03a_excluded.{u, v}
              ((by norm_num : (20694 : ℝ) / 40000 ≤ (207 : ℝ) / 400).trans hs0)
              hs1
              ((by norm_num : (55968 : ℝ) / 40000 ≤ (1749 : ℝ) / 1250).trans he0)
              (he1.trans (by norm_num : (13993 : ℝ) / 10000 ≤ (55976 : ℝ) / 40000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · rcases le_total de ((1749 : ℝ) / 1250) with he1 | he0
          · exact b6r5c_02ba_excluded.{u, v}
              ((by norm_num : (41402 : ℝ) / 80000 ≤ (20701 : ℝ) / 40000).trans hs0)
              hs1
              ((by norm_num : (111920 : ℝ) / 80000 ≤ (13991 : ℝ) / 10000).trans he0)
              (he1.trans (by norm_num : (1749 : ℝ) / 1250 ≤ (111936 : ℝ) / 80000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          · exact b6r5c_03ba_excluded.{u, v}
              ((by norm_num : (41402 : ℝ) / 80000 ≤ (20701 : ℝ) / 40000).trans hs0)
              hs1
              ((by norm_num : (111936 : ℝ) / 80000 ≤ (1749 : ℝ) / 1250).trans he0)
              (he1.trans (by norm_num : (13993 : ℝ) / 10000 ≤ (111952 : ℝ) / 80000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · rcases le_total de ((1749 : ℝ) / 1250) with he1 | he0
        · exact b6r5cy_00_excluded.{u, v}
            ((by norm_num : (10347 : ℝ) / 20000 ≤ (41409 : ℝ) / 80000).trans hs0)
            (hs1.trans (by norm_num : (4141 : ℝ) / 8000 ≤ (10354 : ℝ) / 20000))
            ((by norm_num : (27982 : ℝ) / 20000 ≤ (13991 : ℝ) / 10000).trans he0)
            (he1.trans (by norm_num : (1749 : ℝ) / 1250 ≤ (27984 : ℝ) / 20000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b6r5c_03bba_excluded.{u, v}
            hs0
            (hs1.trans (by norm_num : (4141 : ℝ) / 8000 ≤ (41416 : ℝ) / 80000))
            ((by norm_num : (111936 : ℝ) / 80000 ≤ (1749 : ℝ) / 1250).trans he0)
            (he1.trans (by norm_num : (13993 : ℝ) / 10000 ≤ (111944 : ℝ) / 80000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    · exact b6rsm_00_excluded.{u, v}
        ((by norm_num : (20700 : ℝ) / 40000 ≤ (207 : ℝ) / 400).trans hs0)
        (hs1.trans (by norm_num : (4141 : ℝ) / 8000 ≤ (20705 : ℝ) / 40000))
        ((by norm_num : (55972 : ℝ) / 40000 ≤ (13993 : ℝ) / 10000).trans he0)
        (he1.trans (by norm_num : (2799 : ℝ) / 2000 ≤ (55980 : ℝ) / 40000))
        (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
  · rcases le_total de ((6999 : ℝ) / 5000) with he1 | he0
    · rcases le_total ds ((8281 : ℝ) / 16000) with hs1 | hs0
      · rcases le_total de ((13997 : ℝ) / 10000) with he1 | he0
        · exact b6rsm_01_excluded.{u, v}
            ((by norm_num : (20700 : ℝ) / 40000 ≤ (207 : ℝ) / 400).trans hs0)
            (hs1.trans (by norm_num : (8281 : ℝ) / 16000 ≤ (20705 : ℝ) / 40000))
            ((by norm_num : (55980 : ℝ) / 40000 ≤ (2799 : ℝ) / 2000).trans he0)
            (he1.trans (by norm_num : (13997 : ℝ) / 10000 ≤ (55988 : ℝ) / 40000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b6rsm_02aa_excluded.{u, v}
            ((by norm_num : (41400 : ℝ) / 80000 ≤ (207 : ℝ) / 400).trans hs0)
            (hs1.trans (by norm_num : (8281 : ℝ) / 16000 ≤ (41405 : ℝ) / 80000))
            ((by norm_num : (111976 : ℝ) / 80000 ≤ (13997 : ℝ) / 10000).trans he0)
            (he1.trans (by norm_num : (6999 : ℝ) / 5000 ≤ (111984 : ℝ) / 80000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · rcases le_total de ((13997 : ℝ) / 10000) with he1 | he0
        · exact b6rsm_01_excluded.{u, v}
            ((by norm_num : (20700 : ℝ) / 40000 ≤ (8281 : ℝ) / 16000).trans hs0)
            (hs1.trans (by norm_num : (4141 : ℝ) / 8000 ≤ (20705 : ℝ) / 40000))
            ((by norm_num : (55980 : ℝ) / 40000 ≤ (2799 : ℝ) / 2000).trans he0)
            (he1.trans (by norm_num : (13997 : ℝ) / 10000 ≤ (55988 : ℝ) / 40000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b6rsm_02b_excluded.{u, v}
            ((by norm_num : (41405 : ℝ) / 80000 ≤ (8281 : ℝ) / 16000).trans hs0)
            (hs1.trans (by norm_num : (4141 : ℝ) / 8000 ≤ (41410 : ℝ) / 80000))
            ((by norm_num : (111976 : ℝ) / 80000 ≤ (13997 : ℝ) / 10000).trans he0)
            (he1.trans (by norm_num : (6999 : ℝ) / 5000 ≤ (111992 : ℝ) / 80000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    · rcases le_total ds ((8281 : ℝ) / 16000) with hs1 | hs0
      · rcases le_total ds ((16561 : ℝ) / 32000) with hs1 | hs0
        · rcases le_total de ((13999 : ℝ) / 10000) with he1 | he0
          · exact b6rsm_02aba_excluded.{u, v}
              ((by norm_num : (82800 : ℝ) / 160000 ≤ (207 : ℝ) / 400).trans hs0)
              (hs1.trans (by norm_num : (16561 : ℝ) / 32000 ≤ (82805 : ℝ) / 160000))
              ((by norm_num : (223968 : ℝ) / 160000 ≤ (6999 : ℝ) / 5000).trans he0)
              (he1.trans (by norm_num : (13999 : ℝ) / 10000 ≤ (223984 : ℝ) / 160000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          · exact P.hole4
              hs0
              (hs1.trans (by norm_num : (16561 : ℝ) / 32000 ≤ (4141 : ℝ) / 8000))
              he0
              he1
              hM
        · rcases le_total de ((13999 : ℝ) / 10000) with he1 | he0
          · exact b6rsm_02abb_excluded.{u, v}
              ((by norm_num : (82805 : ℝ) / 160000 ≤ (16561 : ℝ) / 32000).trans hs0)
              (hs1.trans (by norm_num : (8281 : ℝ) / 16000 ≤ (82810 : ℝ) / 160000))
              ((by norm_num : (223968 : ℝ) / 160000 ≤ (6999 : ℝ) / 5000).trans he0)
              (he1.trans (by norm_num : (13999 : ℝ) / 10000 ≤ (223984 : ℝ) / 160000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          · exact P.hole4
              ((by norm_num : (207 : ℝ) / 400 ≤ (16561 : ℝ) / 32000).trans hs0)
              (hs1.trans (by norm_num : (8281 : ℝ) / 16000 ≤ (4141 : ℝ) / 8000))
              he0
              he1
              hM
      · rcases le_total de ((13999 : ℝ) / 10000) with he1 | he0
        · exact b6rsm_02b_excluded.{u, v}
            ((by norm_num : (41405 : ℝ) / 80000 ≤ (8281 : ℝ) / 16000).trans hs0)
            (hs1.trans (by norm_num : (4141 : ℝ) / 8000 ≤ (41410 : ℝ) / 80000))
            ((by norm_num : (111976 : ℝ) / 80000 ≤ (6999 : ℝ) / 5000).trans he0)
            (he1.trans (by norm_num : (13999 : ℝ) / 10000 ≤ (111992 : ℝ) / 80000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact P.hole4
            ((by norm_num : (207 : ℝ) / 400 ≤ (8281 : ℝ) / 16000).trans hs0)
            hs1
            he0
            he1
            hM

private lemma ising_bottom_slab_excluded_of_holes_sub34 (P : BottomSlabHoles.{u, v}) {ds de : ℝ}
    (hs0 : (4141 : ℝ) / 8000 ≤ ds) (hs1 : ds ≤ (41423 : ℝ) / 80000)
    (he0 : (13997 : ℝ) / 10000 ≤ de) (he1 : de ≤ (7 : ℝ) / 5)
    (hM : isingMixedODE.{u, v} 15 (by decide) ds de) : False := by
  rcases le_total de ((13999 : ℝ) / 10000) with he1 | he0
  · rcases le_total ds ((82839 : ℝ) / 160000) with hs1 | hs0
    · exact b6rsm_05_excluded.{u, v}
        ((by norm_num : (20705 : ℝ) / 40000 ≤ (4141 : ℝ) / 8000).trans hs0)
        (hs1.trans (by norm_num : (82839 : ℝ) / 160000 ≤ (20710 : ℝ) / 40000))
        ((by norm_num : (55988 : ℝ) / 40000 ≤ (13997 : ℝ) / 10000).trans he0)
        (he1.trans (by norm_num : (13999 : ℝ) / 10000 ≤ (55996 : ℝ) / 40000))
        (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    · rcases le_total de ((27997 : ℝ) / 20000) with he1 | he0
      · rcases le_total ds ((2071 : ℝ) / 4000) with hs1 | hs0
        · exact b6rsm_05_excluded.{u, v}
            ((by norm_num : (20705 : ℝ) / 40000 ≤ (82839 : ℝ) / 160000).trans hs0)
            (hs1.trans (by norm_num : (2071 : ℝ) / 4000 ≤ (20710 : ℝ) / 40000))
            ((by norm_num : (55988 : ℝ) / 40000 ≤ (13997 : ℝ) / 10000).trans he0)
            (he1.trans (by norm_num : (27997 : ℝ) / 20000 ≤ (55996 : ℝ) / 40000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · rcases le_total de ((6999 : ℝ) / 5000) with he1 | he0
          · exact b6r5b_01aabb_excluded.{u, v}
              ((by norm_num : (82839 : ℝ) / 160000 ≤ (2071 : ℝ) / 4000).trans hs0)
              (hs1.trans (by norm_num : (41423 : ℝ) / 80000 ≤ (82846 : ℝ) / 160000))
              ((by norm_num : (223952 : ℝ) / 160000 ≤ (13997 : ℝ) / 10000).trans he0)
              (he1.trans (by norm_num : (6999 : ℝ) / 5000 ≤ (223968 : ℝ) / 160000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          · exact b6r6b_01aab_excluded.{u, v}
              ((by norm_num : (82839 : ℝ) / 160000 ≤ (2071 : ℝ) / 4000).trans hs0)
              (hs1.trans (by norm_num : (41423 : ℝ) / 80000 ≤ (82846 : ℝ) / 160000))
              ((by norm_num : (223968 : ℝ) / 160000 ≤ (6999 : ℝ) / 5000).trans he0)
              (he1.trans (by norm_num : (27997 : ℝ) / 20000 ≤ (223984 : ℝ) / 160000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · exact b6r6b_01aab_excluded.{u, v}
          hs0
          (hs1.trans (by norm_num : (41423 : ℝ) / 80000 ≤ (82846 : ℝ) / 160000))
          ((by norm_num : (223968 : ℝ) / 160000 ≤ (27997 : ℝ) / 20000).trans he0)
          (he1.trans (by norm_num : (13999 : ℝ) / 10000 ≤ (223984 : ℝ) / 160000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
  · rcases le_total de ((69999 : ℝ) / 50000) with he1 | he0
    · rcases le_total ds ((5177 : ℝ) / 10000) with hs1 | hs0
      · exact P.hole5
          hs0
          hs1
          he0
          he1
          hM
      · rcases le_total de ((279983 : ℝ) / 200000) with he1 | he0
        · exact b6r7b_00_excluded.{u, v}
            ((by norm_num : (103540 : ℝ) / 200000 ≤ (5177 : ℝ) / 10000).trans hs0)
            (hs1.trans (by norm_num : (41423 : ℝ) / 80000 ≤ (103610 : ℝ) / 200000))
            ((by norm_num : (279970 : ℝ) / 200000 ≤ (13999 : ℝ) / 10000).trans he0)
            he1
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b6r7b_01aa_excluded.{u, v}
            ((by norm_num : (207080 : ℝ) / 400000 ≤ (5177 : ℝ) / 10000).trans hs0)
            (hs1.trans (by norm_num : (41423 : ℝ) / 80000 ≤ (207115 : ℝ) / 400000))
            ((by norm_num : (559966 : ℝ) / 400000 ≤ (279983 : ℝ) / 200000).trans he0)
            (he1.trans (by norm_num : (69999 : ℝ) / 50000 ≤ (559992 : ℝ) / 400000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    · exact P.hole6
        hs0
        (hs1.trans (by norm_num : (41423 : ℝ) / 80000 ≤ (324 : ℝ) / 625))
        he0
        he1
        hM

private lemma ising_bottom_slab_excluded_of_holes_sub35 (P : BottomSlabHoles.{u, v}) {ds de : ℝ}
    (hs0 : (41423 : ℝ) / 80000 ≤ ds) (hs1 : ds ≤ (324 : ℝ) / 625)
    (he0 : (13997 : ℝ) / 10000 ≤ de) (he1 : de ≤ (7 : ℝ) / 5)
    (hM : isingMixedODE.{u, v} 15 (by decide) ds de) : False := by
  rcases le_total de ((13999 : ℝ) / 10000) with he1 | he0
  · rcases le_total ds ((10361 : ℝ) / 20000) with hs1 | hs0
    · rcases le_total de ((27997 : ℝ) / 20000) with he1 | he0
      · rcases le_total ds ((4143 : ℝ) / 8000) with hs1 | hs0
        · rcases le_total de ((6999 : ℝ) / 5000) with he1 | he0
          · exact b6r5b_01ab_excluded.{u, v}
              hs0
              (hs1.trans (by norm_num : (4143 : ℝ) / 8000 ≤ (41430 : ℝ) / 80000))
              ((by norm_num : (111968 : ℝ) / 80000 ≤ (13997 : ℝ) / 10000).trans he0)
              (he1.trans (by norm_num : (6999 : ℝ) / 5000 ≤ (111984 : ℝ) / 80000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          · exact b6r6b_01ab_excluded.{u, v}
              hs0
              (hs1.trans (by norm_num : (4143 : ℝ) / 8000 ≤ (41430 : ℝ) / 80000))
              ((by norm_num : (111984 : ℝ) / 80000 ≤ (6999 : ℝ) / 5000).trans he0)
              (he1.trans (by norm_num : (27997 : ℝ) / 20000 ≤ (111992 : ℝ) / 80000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · rcases le_total de ((6999 : ℝ) / 5000) with he1 | he0
          · exact b6r5b_01b_excluded.{u, v}
              ((by norm_num : (20715 : ℝ) / 40000 ≤ (4143 : ℝ) / 8000).trans hs0)
              (hs1.trans (by norm_num : (10361 : ℝ) / 20000 ≤ (20722 : ℝ) / 40000))
              ((by norm_num : (55984 : ℝ) / 40000 ≤ (13997 : ℝ) / 10000).trans he0)
              (he1.trans (by norm_num : (6999 : ℝ) / 5000 ≤ (55992 : ℝ) / 40000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          · exact b6r6b_01b_excluded.{u, v}
              ((by norm_num : (20715 : ℝ) / 40000 ≤ (4143 : ℝ) / 8000).trans hs0)
              (hs1.trans (by norm_num : (10361 : ℝ) / 20000 ≤ (20722 : ℝ) / 40000))
              ((by norm_num : (55992 : ℝ) / 40000 ≤ (6999 : ℝ) / 5000).trans he0)
              (he1.trans (by norm_num : (27997 : ℝ) / 20000 ≤ (55996 : ℝ) / 40000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · exact b6r7b_00_excluded.{u, v}
          ((by norm_num : (103540 : ℝ) / 200000 ≤ (41423 : ℝ) / 80000).trans hs0)
          (hs1.trans (by norm_num : (10361 : ℝ) / 20000 ≤ (103610 : ℝ) / 200000))
          ((by norm_num : (279970 : ℝ) / 200000 ≤ (27997 : ℝ) / 20000).trans he0)
          (he1.trans (by norm_num : (13999 : ℝ) / 10000 ≤ (279983 : ℝ) / 200000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    · rcases le_total de ((27997 : ℝ) / 20000) with he1 | he0
      · rcases le_total de ((6999 : ℝ) / 5000) with he1 | he0
        · exact b6r5b_03_excluded.{u, v}
            hs0
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (10368 : ℝ) / 20000))
            ((by norm_num : (27992 : ℝ) / 20000 ≤ (13997 : ℝ) / 10000).trans he0)
            (he1.trans (by norm_num : (6999 : ℝ) / 5000 ≤ (27996 : ℝ) / 20000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b6r6b_03_excluded.{u, v}
            hs0
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (10368 : ℝ) / 20000))
            ((by norm_num : (27996 : ℝ) / 20000 ≤ (6999 : ℝ) / 5000).trans he0)
            (he1.trans (by norm_num : (27997 : ℝ) / 20000 ≤ (27998 : ℝ) / 20000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · exact b6r6b_03_excluded.{u, v}
          hs0
          (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (10368 : ℝ) / 20000))
          ((by norm_num : (27996 : ℝ) / 20000 ≤ (27997 : ℝ) / 20000).trans he0)
          (he1.trans (by norm_num : (13999 : ℝ) / 10000 ≤ (27998 : ℝ) / 20000))
          (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
  · rcases le_total ds ((10361 : ℝ) / 20000) with hs1 | hs0
    · rcases le_total de ((69999 : ℝ) / 50000) with he1 | he0
      · rcases le_total ds ((4143 : ℝ) / 8000) with hs1 | hs0
        · rcases le_total de ((279983 : ℝ) / 200000) with he1 | he0
          · exact b6r7b_00_excluded.{u, v}
              ((by norm_num : (103540 : ℝ) / 200000 ≤ (41423 : ℝ) / 80000).trans hs0)
              (hs1.trans (by norm_num : (4143 : ℝ) / 8000 ≤ (103610 : ℝ) / 200000))
              ((by norm_num : (279970 : ℝ) / 200000 ≤ (13999 : ℝ) / 10000).trans he0)
              he1
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          · exact b6r7b_01ab_excluded.{u, v}
              ((by norm_num : (207115 : ℝ) / 400000 ≤ (41423 : ℝ) / 80000).trans hs0)
              (hs1.trans (by norm_num : (4143 : ℝ) / 8000 ≤ (207150 : ℝ) / 400000))
              ((by norm_num : (559966 : ℝ) / 400000 ≤ (279983 : ℝ) / 200000).trans he0)
              (he1.trans (by norm_num : (69999 : ℝ) / 50000 ≤ (559992 : ℝ) / 400000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · rcases le_total de ((279983 : ℝ) / 200000) with he1 | he0
          · exact b6r7b_00_excluded.{u, v}
              ((by norm_num : (103540 : ℝ) / 200000 ≤ (4143 : ℝ) / 8000).trans hs0)
              (hs1.trans (by norm_num : (10361 : ℝ) / 20000 ≤ (103610 : ℝ) / 200000))
              ((by norm_num : (279970 : ℝ) / 200000 ≤ (13999 : ℝ) / 10000).trans he0)
              he1
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          · exact b6r7b_01b_excluded.{u, v}
              ((by norm_num : (103575 : ℝ) / 200000 ≤ (4143 : ℝ) / 8000).trans hs0)
              (hs1.trans (by norm_num : (10361 : ℝ) / 20000 ≤ (103610 : ℝ) / 200000))
              he0
              (he1.trans (by norm_num : (69999 : ℝ) / 50000 ≤ (279996 : ℝ) / 200000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · exact P.hole6
          ((by norm_num : (4141 : ℝ) / 8000 ≤ (41423 : ℝ) / 80000).trans hs0)
          (hs1.trans (by norm_num : (10361 : ℝ) / 20000 ≤ (324 : ℝ) / 625))
          he0
          he1
          hM
    · rcases le_total de ((69999 : ℝ) / 50000) with he1 | he0
      · rcases le_total ds ((20729 : ℝ) / 40000) with hs1 | hs0
        · rcases le_total de ((279983 : ℝ) / 200000) with he1 | he0
          · exact b6r7b_02a_excluded.{u, v}
              ((by norm_num : (103610 : ℝ) / 200000 ≤ (10361 : ℝ) / 20000).trans hs0)
              (hs1.trans (by norm_num : (20729 : ℝ) / 40000 ≤ (103645 : ℝ) / 200000))
              ((by norm_num : (279970 : ℝ) / 200000 ≤ (13999 : ℝ) / 10000).trans he0)
              he1
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          · exact b6r7b_03_excluded.{u, v}
              ((by norm_num : (103610 : ℝ) / 200000 ≤ (10361 : ℝ) / 20000).trans hs0)
              (hs1.trans (by norm_num : (20729 : ℝ) / 40000 ≤ (103680 : ℝ) / 200000))
              he0
              (he1.trans (by norm_num : (69999 : ℝ) / 50000 ≤ (279996 : ℝ) / 200000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · rcases le_total de ((279983 : ℝ) / 200000) with he1 | he0
          · exact b6r7b_02b_excluded.{u, v}
              ((by norm_num : (103645 : ℝ) / 200000 ≤ (20729 : ℝ) / 40000).trans hs0)
              (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (103680 : ℝ) / 200000))
              ((by norm_num : (279970 : ℝ) / 200000 ≤ (13999 : ℝ) / 10000).trans he0)
              he1
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          · exact b6r7b_03_excluded.{u, v}
              ((by norm_num : (103610 : ℝ) / 200000 ≤ (20729 : ℝ) / 40000).trans hs0)
              (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (103680 : ℝ) / 200000))
              he0
              (he1.trans (by norm_num : (69999 : ℝ) / 50000 ≤ (279996 : ℝ) / 200000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · exact P.hole6
          ((by norm_num : (4141 : ℝ) / 8000 ≤ (10361 : ℝ) / 20000).trans hs0)
          hs1
          he0
          he1
          hM

private lemma ising_bottom_slab_excluded_of_holes_sub36 {ds de : ℝ}
    (hs0 : (4141 : ℝ) / 8000 ≤ ds) (hs1 : ds ≤ (324 : ℝ) / 625)
    (he0 : (13991 : ℝ) / 10000 ≤ de) (he1 : de ≤ (13997 : ℝ) / 10000)
    (hM : isingMixedODE.{u, v} 15 (by decide) ds de) : False := by
  rcases le_total ds ((41423 : ℝ) / 80000) with hs1 | hs0
  · rcases le_total de ((6997 : ℝ) / 5000) with he1 | he0
    · rcases le_total ds ((5177 : ℝ) / 10000) with hs1 | hs0
      · rcases le_total de ((13993 : ℝ) / 10000) with he1 | he0
        · rcases le_total de ((1749 : ℝ) / 1250) with he1 | he0
          · exact b6r5cy_00_excluded.{u, v}
              ((by norm_num : (10347 : ℝ) / 20000 ≤ (4141 : ℝ) / 8000).trans hs0)
              (hs1.trans (by norm_num : (5177 : ℝ) / 10000 ≤ (10354 : ℝ) / 20000))
              ((by norm_num : (27982 : ℝ) / 20000 ≤ (13991 : ℝ) / 10000).trans he0)
              (he1.trans (by norm_num : (1749 : ℝ) / 1250 ≤ (27984 : ℝ) / 20000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          · exact b6r5c_03bba_excluded.{u, v}
              ((by norm_num : (41409 : ℝ) / 80000 ≤ (4141 : ℝ) / 8000).trans hs0)
              (hs1.trans (by norm_num : (5177 : ℝ) / 10000 ≤ (41416 : ℝ) / 80000))
              ((by norm_num : (111936 : ℝ) / 80000 ≤ (1749 : ℝ) / 1250).trans he0)
              (he1.trans (by norm_num : (13993 : ℝ) / 10000 ≤ (111944 : ℝ) / 80000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b6rsm_03_excluded.{u, v}
            ((by norm_num : (20705 : ℝ) / 40000 ≤ (4141 : ℝ) / 8000).trans hs0)
            (hs1.trans (by norm_num : (5177 : ℝ) / 10000 ≤ (20710 : ℝ) / 40000))
            ((by norm_num : (55972 : ℝ) / 40000 ≤ (13993 : ℝ) / 10000).trans he0)
            (he1.trans (by norm_num : (6997 : ℝ) / 5000 ≤ (55980 : ℝ) / 40000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · rcases le_total de ((13993 : ℝ) / 10000) with he1 | he0
        · rcases le_total de ((1749 : ℝ) / 1250) with he1 | he0
          · exact b6r4b_02_excluded.{u, v}
              ((by norm_num : (10354 : ℝ) / 20000 ≤ (5177 : ℝ) / 10000).trans hs0)
              (hs1.trans (by norm_num : (41423 : ℝ) / 80000 ≤ (10361 : ℝ) / 20000))
              ((by norm_num : (27980 : ℝ) / 20000 ≤ (13991 : ℝ) / 10000).trans he0)
              (he1.trans (by norm_num : (1749 : ℝ) / 1250 ≤ (27984 : ℝ) / 20000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          · exact b6r4b_03_excluded.{u, v}
              ((by norm_num : (10354 : ℝ) / 20000 ≤ (5177 : ℝ) / 10000).trans hs0)
              (hs1.trans (by norm_num : (41423 : ℝ) / 80000 ≤ (10361 : ℝ) / 20000))
              ((by norm_num : (27984 : ℝ) / 20000 ≤ (1749 : ℝ) / 1250).trans he0)
              (he1.trans (by norm_num : (13993 : ℝ) / 10000 ≤ (27988 : ℝ) / 20000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b6r4b_03_excluded.{u, v}
            ((by norm_num : (10354 : ℝ) / 20000 ≤ (5177 : ℝ) / 10000).trans hs0)
            (hs1.trans (by norm_num : (41423 : ℝ) / 80000 ≤ (10361 : ℝ) / 20000))
            ((by norm_num : (27984 : ℝ) / 20000 ≤ (13993 : ℝ) / 10000).trans he0)
            (he1.trans (by norm_num : (6997 : ℝ) / 5000 ≤ (27988 : ℝ) / 20000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    · rcases le_total ds ((2071 : ℝ) / 4000) with hs1 | hs0
      · rcases le_total de ((3499 : ℝ) / 2500) with he1 | he0
        · rcases le_total ds ((5177 : ℝ) / 10000) with hs1 | hs0
          · rcases le_total de ((2799 : ℝ) / 2000) with he1 | he0
            · exact b6rsm_03_excluded.{u, v}
                ((by norm_num : (20705 : ℝ) / 40000 ≤ (4141 : ℝ) / 8000).trans hs0)
                (hs1.trans (by norm_num : (5177 : ℝ) / 10000 ≤ (20710 : ℝ) / 40000))
                ((by norm_num : (55972 : ℝ) / 40000 ≤ (6997 : ℝ) / 5000).trans he0)
                (he1.trans (by norm_num : (2799 : ℝ) / 2000 ≤ (55980 : ℝ) / 40000))
                (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
            · exact b6rsm_04_excluded.{u, v}
                ((by norm_num : (20705 : ℝ) / 40000 ≤ (4141 : ℝ) / 8000).trans hs0)
                (hs1.trans (by norm_num : (5177 : ℝ) / 10000 ≤ (20710 : ℝ) / 40000))
                ((by norm_num : (55980 : ℝ) / 40000 ≤ (2799 : ℝ) / 2000).trans he0)
                (he1.trans (by norm_num : (3499 : ℝ) / 2500 ≤ (55988 : ℝ) / 40000))
                (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          · rcases le_total de ((2799 : ℝ) / 2000) with he1 | he0
            · exact b6r4b_04aaa_excluded.{u, v}
                ((by norm_num : (41416 : ℝ) / 80000 ≤ (5177 : ℝ) / 10000).trans hs0)
                (hs1.trans (by norm_num : (2071 : ℝ) / 4000 ≤ (41423 : ℝ) / 80000))
                ((by norm_num : (111952 : ℝ) / 80000 ≤ (6997 : ℝ) / 5000).trans he0)
                (he1.trans (by norm_num : (2799 : ℝ) / 2000 ≤ (111960 : ℝ) / 80000))
                (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
            · exact b6r4b_04aab_excluded.{u, v}
                ((by norm_num : (41416 : ℝ) / 80000 ≤ (5177 : ℝ) / 10000).trans hs0)
                (hs1.trans (by norm_num : (2071 : ℝ) / 4000 ≤ (41423 : ℝ) / 80000))
                ((by norm_num : (111960 : ℝ) / 80000 ≤ (2799 : ℝ) / 2000).trans he0)
                (he1.trans (by norm_num : (3499 : ℝ) / 2500 ≤ (111968 : ℝ) / 80000))
                (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b6rsm_04_excluded.{u, v}
            ((by norm_num : (20705 : ℝ) / 40000 ≤ (4141 : ℝ) / 8000).trans hs0)
            (hs1.trans (by norm_num : (2071 : ℝ) / 4000 ≤ (20710 : ℝ) / 40000))
            ((by norm_num : (55980 : ℝ) / 40000 ≤ (3499 : ℝ) / 2500).trans he0)
            (he1.trans (by norm_num : (13997 : ℝ) / 10000 ≤ (55988 : ℝ) / 40000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · rcases le_total de ((3499 : ℝ) / 2500) with he1 | he0
        · rcases le_total de ((2799 : ℝ) / 2000) with he1 | he0
          · exact b6r4b_04aaa_excluded.{u, v}
              ((by norm_num : (41416 : ℝ) / 80000 ≤ (2071 : ℝ) / 4000).trans hs0)
              hs1
              ((by norm_num : (111952 : ℝ) / 80000 ≤ (6997 : ℝ) / 5000).trans he0)
              (he1.trans (by norm_num : (2799 : ℝ) / 2000 ≤ (111960 : ℝ) / 80000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          · exact b6r4b_04aab_excluded.{u, v}
              ((by norm_num : (41416 : ℝ) / 80000 ≤ (2071 : ℝ) / 4000).trans hs0)
              hs1
              ((by norm_num : (111960 : ℝ) / 80000 ≤ (2799 : ℝ) / 2000).trans he0)
              (he1.trans (by norm_num : (3499 : ℝ) / 2500 ≤ (111968 : ℝ) / 80000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b6r5b_01aaa_excluded.{u, v}
            ((by norm_num : (41416 : ℝ) / 80000 ≤ (2071 : ℝ) / 4000).trans hs0)
            hs1
            ((by norm_num : (111968 : ℝ) / 80000 ≤ (3499 : ℝ) / 2500).trans he0)
            (he1.trans (by norm_num : (13997 : ℝ) / 10000 ≤ (111976 : ℝ) / 80000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
  · rcases le_total de ((6997 : ℝ) / 5000) with he1 | he0
    · rcases le_total ds ((10361 : ℝ) / 20000) with hs1 | hs0
      · rcases le_total de ((1749 : ℝ) / 1250) with he1 | he0
        · exact b6r4b_02_excluded.{u, v}
            ((by norm_num : (10354 : ℝ) / 20000 ≤ (41423 : ℝ) / 80000).trans hs0)
            hs1
            ((by norm_num : (27980 : ℝ) / 20000 ≤ (13991 : ℝ) / 10000).trans he0)
            (he1.trans (by norm_num : (1749 : ℝ) / 1250 ≤ (27984 : ℝ) / 20000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b6r4b_03_excluded.{u, v}
            ((by norm_num : (10354 : ℝ) / 20000 ≤ (41423 : ℝ) / 80000).trans hs0)
            hs1
            ((by norm_num : (27984 : ℝ) / 20000 ≤ (1749 : ℝ) / 1250).trans he0)
            (he1.trans (by norm_num : (6997 : ℝ) / 5000 ≤ (27988 : ℝ) / 20000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · rcases le_total de ((1749 : ℝ) / 1250) with he1 | he0
        · exact b6r4b_07_excluded.{u, v}
            hs0
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (10368 : ℝ) / 20000))
            ((by norm_num : (27980 : ℝ) / 20000 ≤ (13991 : ℝ) / 10000).trans he0)
            (he1.trans (by norm_num : (1749 : ℝ) / 1250 ≤ (27984 : ℝ) / 20000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b6r4b_08_excluded.{u, v}
            hs0
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (10368 : ℝ) / 20000))
            ((by norm_num : (27984 : ℝ) / 20000 ≤ (1749 : ℝ) / 1250).trans he0)
            (he1.trans (by norm_num : (6997 : ℝ) / 5000 ≤ (27988 : ℝ) / 20000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
    · rcases le_total ds ((10361 : ℝ) / 20000) with hs1 | hs0
      · rcases le_total ds ((4143 : ℝ) / 8000) with hs1 | hs0
        · rcases le_total de ((3499 : ℝ) / 2500) with he1 | he0
          · exact b6r4b_04ab_excluded.{u, v}
              hs0
              (hs1.trans (by norm_num : (4143 : ℝ) / 8000 ≤ (41430 : ℝ) / 80000))
              ((by norm_num : (111952 : ℝ) / 80000 ≤ (6997 : ℝ) / 5000).trans he0)
              (he1.trans (by norm_num : (3499 : ℝ) / 2500 ≤ (111968 : ℝ) / 80000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          · exact b6r5b_01ab_excluded.{u, v}
              hs0
              (hs1.trans (by norm_num : (4143 : ℝ) / 8000 ≤ (41430 : ℝ) / 80000))
              ((by norm_num : (111968 : ℝ) / 80000 ≤ (3499 : ℝ) / 2500).trans he0)
              (he1.trans (by norm_num : (13997 : ℝ) / 10000 ≤ (111984 : ℝ) / 80000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · rcases le_total de ((3499 : ℝ) / 2500) with he1 | he0
          · exact b6r4b_04b_excluded.{u, v}
              ((by norm_num : (20715 : ℝ) / 40000 ≤ (4143 : ℝ) / 8000).trans hs0)
              (hs1.trans (by norm_num : (10361 : ℝ) / 20000 ≤ (20722 : ℝ) / 40000))
              ((by norm_num : (55976 : ℝ) / 40000 ≤ (6997 : ℝ) / 5000).trans he0)
              (he1.trans (by norm_num : (3499 : ℝ) / 2500 ≤ (55984 : ℝ) / 40000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
          · exact b6r5b_01b_excluded.{u, v}
              ((by norm_num : (20715 : ℝ) / 40000 ≤ (4143 : ℝ) / 8000).trans hs0)
              (hs1.trans (by norm_num : (10361 : ℝ) / 20000 ≤ (20722 : ℝ) / 40000))
              ((by norm_num : (55984 : ℝ) / 40000 ≤ (3499 : ℝ) / 2500).trans he0)
              (he1.trans (by norm_num : (13997 : ℝ) / 10000 ≤ (55992 : ℝ) / 40000))
              (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
      · rcases le_total de ((3499 : ℝ) / 2500) with he1 | he0
        · exact b6r4b_09_excluded.{u, v}
            hs0
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (10368 : ℝ) / 20000))
            ((by norm_num : (27988 : ℝ) / 20000 ≤ (6997 : ℝ) / 5000).trans he0)
            (he1.trans (by norm_num : (3499 : ℝ) / 2500 ≤ (27992 : ℝ) / 20000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)
        · exact b6r5b_03_excluded.{u, v}
            hs0
            (hs1.trans (by norm_num : (324 : ℝ) / 625 ≤ (10368 : ℝ) / 20000))
            ((by norm_num : (27992 : ℝ) / 20000 ≤ (3499 : ℝ) / 2500).trans he0)
            (he1.trans (by norm_num : (13997 : ℝ) / 10000 ≤ (27996 : ℝ) / 20000))
            (isingMixedODE_mono (by decide) (by decide) (by decide) hM)

private lemma ising_bottom_slab_excluded_of_holes_sub37 (P : BottomSlabHoles.{u, v}) {ds de : ℝ}
    (hs0 : (4141 : ℝ) / 8000 ≤ ds) (hs1 : ds ≤ (324 : ℝ) / 625)
    (he0 : (13997 : ℝ) / 10000 ≤ de) (he1 : de ≤ (7 : ℝ) / 5)
    (hM : isingMixedODE.{u, v} 15 (by decide) ds de) : False := by
  rcases le_total ds ((41423 : ℝ) / 80000) with hs1 | hs0
  · exact ising_bottom_slab_excluded_of_holes_sub34 P
      hs0
      hs1
      he0
      he1
      hM
  · exact ising_bottom_slab_excluded_of_holes_sub35 P
      hs0
      hs1
      he0
      he1
      hM

/-- The `Bottom` slab `[517/1000, 324/625] × [1/2, 7/5]` is excluded for the `Λ = 15` PDE-route
island system, given only the uncovered cells `BottomSlabHoles`. -/
theorem ising_bottom_slab_excluded_of_holes (P : BottomSlabHoles.{u, v}) :
    SlabExcluded (isingIslandSysPDE (isingMixedODE.{u, v} 15 (by decide)))
      (517 / 1000) (324 / 625) (1 / 2) (7 / 5) := by
  intro ds de hs0 hs1 he0 he1 hSys
  have hM := hSys.2.2.2
  rcases le_total de ((53 : ℝ) / 40) with he1 | he0
  · rcases le_total de ((2499 : ℝ) / 2000) with he1 | he0
    · exact ising_bottom_slab_excluded_of_holes_sub8.{u, v}
        hs0
        hs1
        he0
        he1
        hM
    · exact ising_bottom_slab_excluded_of_holes_sub9.{u, v}
        hs0
        hs1
        he0
        he1
        hM
  · rcases le_total de ((2783 : ℝ) / 2000) with he1 | he0
    · rcases le_total de ((549 : ℝ) / 400) with he1 | he0
      · rcases le_total de ((271 : ℝ) / 200) with he1 | he0
        · rcases le_total de ((107 : ℝ) / 80) with he1 | he0
          · exact ising_bottom_slab_excluded_of_holes_sub10.{u, v}
              hs0
              hs1
              he0
              he1
              hM
          · exact ising_bottom_slab_excluded_of_holes_sub11.{u, v}
              hs0
              hs1
              he0
              he1
              hM
        · rcases le_total de ((273 : ℝ) / 200) with he1 | he0
          · exact ising_bottom_slab_excluded_of_holes_sub12.{u, v}
              hs0
              hs1
              he0
              he1
              hM
          · exact ising_bottom_slab_excluded_of_holes_sub13.{u, v}
              hs0
              hs1
              he0
              he1
              hM
      · rcases le_total de ((66391 : ℝ) / 48000) with he1 | he0
        · rcases le_total de ((11017 : ℝ) / 8000) with he1 | he0
          · exact ising_bottom_slab_excluded_of_holes_sub14.{u, v}
              hs0
              hs1
              he0
              he1
              hM
          · exact ising_bottom_slab_excluded_of_holes_sub15 P
              hs0
              hs1
              he0
              he1
              hM
        · rcases le_total de ((5551 : ℝ) / 4000) with he1 | he0
          · exact ising_bottom_slab_excluded_of_holes_sub16 P
              hs0
              hs1
              he0
              he1
              hM
          · exact ising_bottom_slab_excluded_of_holes_sub17.{u, v}
              hs0
              hs1
              he0
              he1
              hM
    · rcases le_total de ((11181 : ℝ) / 8000) with he1 | he0
      · rcases le_total de ((6981 : ℝ) / 5000) with he1 | he0
        · exact ising_bottom_slab_excluded_of_holes_sub26.{u, v}
            hs0
            hs1
            he0
            he1
            hM
        · exact ising_bottom_slab_excluded_of_holes_sub27.{u, v}
            hs0
            hs1
            he0
            he1
            hM
      · rcases le_total de ((13991 : ℝ) / 10000) with he1 | he0
        · rcases le_total ds ((41409 : ℝ) / 80000) with hs1 | hs0
          · rcases le_total de ((6993 : ℝ) / 5000) with he1 | he0
            · exact ising_bottom_slab_excluded_of_holes_sub28.{u, v}
                hs0
                hs1
                he0
                he1
                hM
            · exact ising_bottom_slab_excluded_of_holes_sub29.{u, v}
                hs0
                hs1
                he0
                he1
                hM
          · rcases le_total de ((2797 : ℝ) / 2000) with he1 | he0
            · exact ising_bottom_slab_excluded_of_holes_sub30.{u, v}
                hs0
                hs1
                he0
                he1
                hM
            · exact ising_bottom_slab_excluded_of_holes_sub31.{u, v}
                hs0
                hs1
                he0
                he1
                hM
        · rcases le_total ds ((4141 : ℝ) / 8000) with hs1 | hs0
          · rcases le_total ds ((207 : ℝ) / 400) with hs1 | hs0
            · exact ising_bottom_slab_excluded_of_holes_sub32 P
                hs0
                hs1
                he0
                he1
                hM
            · exact ising_bottom_slab_excluded_of_holes_sub33 P
                hs0
                hs1
                he0
                he1
                hM
          · rcases le_total de ((13997 : ℝ) / 10000) with he1 | he0
            · exact ising_bottom_slab_excluded_of_holes_sub36.{u, v}
                hs0
                hs1
                he0
                he1
                hM
            · exact ising_bottom_slab_excluded_of_holes_sub37 P
                hs0
                hs1
                he0
                he1
                hM

end Bootstrap3D
end Criticality
end Ising
end StatMech
