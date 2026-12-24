/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-
Generated from M. Jaswal, "The sphere packing problem in dimension 4" (2026),
certificate deposit doi:10.5281/zenodo.25255648 (CC BY 4.0) and Lean package
doi:10.5281/zenodo.25255650 (Apache-2.0).
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.Tab
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.FastCut
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_P
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S1
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S2
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S3
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S4
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S5
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S6
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S7
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S8
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S9
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S10
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S11
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S12
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S13
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S14
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S15
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S16
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S17
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S18
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S19
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S20
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S21
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S22
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S23
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S24
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S25
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S26
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S27
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S28
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S29
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S30
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S31
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S32
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S33
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S34
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S35
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S36
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S37
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S38
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S39
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S40
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S41
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S42
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S43
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S44
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S45
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S46
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S47
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S48
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S49
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S50
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S51
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S52
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S53
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S54
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S55
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S56
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S57
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S58
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S59
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S60
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S61
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S62
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S63
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S64
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S65
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S66
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S67
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S68
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S69
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S70
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S71
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S72
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S73
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S74
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S75
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S76
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S77
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S78
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S79
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S80
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S81
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S82
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S83
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S84
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S85
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S86
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S87
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S88
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S89
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S90
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S91
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S92
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S93
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S94
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S95
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S96
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S97
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S98
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S99
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S100
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S101
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S102
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S103
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S104
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S105
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S106
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S107
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S108
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S109
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S110
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S111
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S112
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S113
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S114
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S115
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S116
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S117
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S118
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S119
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S120
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S121
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S122
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S123
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S124
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S125
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S126
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S127
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S128
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S129
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S130
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S131
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S132
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S133
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S134
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S135
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S136
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S137
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S138
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S139
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S140
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S141
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S142
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S143
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S144
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S145
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S146
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S147
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S148
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S149
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S150
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S151
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S152
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S153
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S154
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S155
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S156
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S157
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S158
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S159
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S160
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S161
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S162
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S163
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S164
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S165
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S166
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S167
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S168
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S169
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S170
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S171
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S172
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S173
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S174
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S175
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S176
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S177
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S178
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S179
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S180
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S181
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S182
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S183
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S184
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S185
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S186
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S187
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S188
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S189
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S190
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S191
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S192
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S193
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S194
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S195
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S196
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S197
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S198
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S199
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S200
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S201
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S202
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S203
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S204
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S205
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S206
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S207
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S208
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S209
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S210
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S211
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S212
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S213
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S214
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S215
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S216
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S217
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S218
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S219
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S220
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S221
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S222
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S223
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S224
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S225
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S226
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S227
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S228
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S229
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S230
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S231
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S232
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S233
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S234
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S235
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S236
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S237
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S238
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S239
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S240
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S241
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S242
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S243
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S244
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S245
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S246
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S247
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S248
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S249
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S250
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S251
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S252
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S253
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S254
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S255
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S256
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S257
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S258
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S259
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S260
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S261
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S262
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S263
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S264
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S265
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S266
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S267
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S268
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S269
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S270
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S271
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S272
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S273
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S274
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S275
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S276
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S277
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S278
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S279
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S280
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S281
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S282
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S283
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S284
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S285
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S286
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S287
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S288
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S289
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S290
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S291
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S292
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S293
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S294
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S295
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S296
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S297
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S298
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S299
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S300
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S301
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S302
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S303
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S304
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S305
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S306
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S307
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S308
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S309
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S310
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S311
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S312
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S313
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S314
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S315
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S316
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S317
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S318
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S319
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S320
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S321
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S322
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S323
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S324
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S325
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S326
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S327
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S328
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S329
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S330
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S331
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S332
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S333
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S334
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S335
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S336
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S337
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S338
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S339
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S340
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S341
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S342
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S343
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S344
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S345
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S346
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S347
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S348
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S349
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S350
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S351
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S352
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S353
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S354
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S355
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S356
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S357
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S358
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S359
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S360
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S361
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S362
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S363
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S364
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S365
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S366
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S367
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S368
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S369
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S370
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S371
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S372
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S373
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S374
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S375
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S376
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S377
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S378
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S379
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S380
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S381
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S382
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S383
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S384
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S385
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S386
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S387
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S388
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S389
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S390
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S391
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S392
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S393
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S394
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S395
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S396
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S397
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S398
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S399
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S400
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S401
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S402
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S403
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S404
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S405
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S406
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S407
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S408
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S409
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S410
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S411
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S412
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S413
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S414
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S415
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S416
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S417
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S418
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S419
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S420
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S421
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S422
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S423
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S424
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S425
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S426
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S427
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S428
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S429
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S430
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S431
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S432
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S433
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S434
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S435
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S436
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S437
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S438
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S439
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S440
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S441
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S442
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S443
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S444
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S445
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S446
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S447
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S448
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S449
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S450
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S451
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S452
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S453
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S454
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S455
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S456
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S457
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S458
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S459
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S460
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S461
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S462
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S463
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S464
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S465
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S466
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S467
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S468
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S469
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S470
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S471
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S472
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S473
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S474
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S475
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S476
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S477
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S478
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S479
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S480
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S481
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S482
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S483
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S484
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S485
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S486
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S487
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S488
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S489
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S490
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S491
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S492
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S493
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S494
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S495
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S496
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S497
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S498
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S499
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S500
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S501
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S502
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S503
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S504
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S505
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S506
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S507
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S508
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S509
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S510
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S511
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S512
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S513
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S514
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S515
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S516
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S517
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S518
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S519
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S520
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S521
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S522
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S523
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S524
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S525
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S526
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S527
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S528
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S529
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S530
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S531
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S532
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S533
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S534
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S535
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_S536
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_QhFEx
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_QhkOK
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_Qhelev
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_Qhx
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_Qhy
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_QhGOK
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_QhG
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_QhbG
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_Qhcut_tr_ch
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_Qhcut_tr_ch_0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_Qhcut_tr_ch_1
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_Qhcut_tr_ch_2
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_Qhcut_tr_ch_3
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_Qhcut_tr_ch_4
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_Qhcut_tr_ch_5
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_Qhcut_tr_ch_6
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_Qhcut_tr_ch_7
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_Qhcut_tr_ch_9
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_Qhcut_tr_ch_10
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_Qhcut_tr_ch_11
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_Qhcut_tr_ch_14
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_Qhcut_tr_ch_15
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_Qhcut_tr_ch_16
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_Qhcut_tr_ch_17
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_Qhcut_tr_ch_18
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_Qhcut_tr_ch_21
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_Qhcut_tr_ch_22
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_Qhcut_tr_ch_23
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_Qhcut_tr_ch_25
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_Qhcut_tr_ch_26
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_Qhcut_tr_ch_27
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_Qhcut_tr_ch_30
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_Qhcut_tr_ch_31
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_Qhcut_tr_ch_32
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_Qhcut_tr_ch_33
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_Qhcut_tr_ch_36
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_Qhcut_tr_ch_37
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_Qhcut_tr_ch_38
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_Qhcut_tr_ch_39
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_Qhcut_tr_ch_42
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_Qhcut_tr_ch_43
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_Qhcut_tr_ch_46
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_Qhcut_tr_ch_47
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_Qhcut_tr_ch_48
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_Qhcut_tr_ch_49
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_Qhcut_tr_ch_50
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_Qhcut_tr_ch_53
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_Qhcut_tr_ch_54
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_Qhcut_tr_ch_55
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_Qhcut_tr_ch_56
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_Qhcut_tr_ch_58
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_Qhcut_tr_ch_59
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_Qhcut_tr_ch_60
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_Qhcut_tr_ch_61
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_Qhcut_tr_ch_62
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c12_Qhcut_tr_ch_63

/-!
# Piece-split canonical chart `c12` (`F = ['n', '0', '0']`, `J = [2]`) of triple `t000`

Deposit file: `pairs/26-24/slice_2.115246-2.25.json`
sha256: `77c0600007ac82b1707ed0cdbdef222746443bd3e18a19c9e7319dea5cebed09`

Generated by `gen_chart_fex.py` (all data read from Lean by `#eval`; nothing typed).
Grid 30x15x15, 53521 boxes.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false

namespace D4Packing.CasePairs.T2f.S2115.T000_c12

open PackedBernstein D4Packing.MarkedBridge D4Packing.MarkedBridge.Charts
open D4Packing.CasePairs.Ordinary D4Packing.CasePairs.Ordinary.TripleEx
open D4Packing.CasePairs.T2a D4Packing.CasePairs.T2a.FastFEx
open D4Packing.CasePairs.T2a.FastFExPieces D4Packing.CasePairs.T2a.FExBridge
open D4Packing.CasePairs.T2f.Kappa D4Packing.CasePairs.T2a.FastCut D4Packing.CasePairs.T2f.S2115 D4Packing.CasePairs.T2f.Quad D4Packing.CasePairs.T2f.Kappa

theorem hJ : J_ch.card = nfree F_ch := by decide

theorem hc : cfg.Good := by decide

theorem hps :
    ps.map Prod.fst = chartFExPieces Tab.P Tab.fastTab Tab.t000 Tab.L000 F_ch J_ch ++
      kapPieces Tab.P (fun k => D4Packing.CasePairs.T2f.S2115.ubar (![Tab.t000.1, Tab.t000.2.1, Tab.t000.2.2] k)) D4Packing.CasePairs.T2f.S2115.kap Tab.t000 F_ch := by
  rfl

theorem hp : ∀ q ∈ ps,
    bindFExScaled q.2.1 Tab.P 0 q.1 q.2.2.1 q.2.2.2.1 (0 + 16) 148 q.2.2.2.2 = true := by
  intro q hq
  simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hp_0
  · exact hp_1
  · exact hp_2
  · exact hp_3
  · exact hp_4
  · exact hp_5
  · exact hp_6
  · exact hp_7

theorem hqB : ∀ q ∈ ps, okBFast q.2.1 q.2.2.2.2 = true := by
  intro q hq
  simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hqB_0
  · exact hqB_1
  · exact hqB_2
  · exact hqB_3
  · exact hqB_4
  · exact hqB_5
  · exact hqB_6
  · exact hqB_7

theorem hS_cons {c : Cfg} {a : Tree} {x y : ℕ} {l : List (Tree × ℕ × ℕ)}
    (h : check c a x y = true) (hl : ∀ p ∈ l, check c p.1 p.2.1 p.2.2 = true) :
    ∀ p ∈ (a, x, y) :: l, check c p.1 p.2.1 p.2.2 = true := by
  intro p hp
  rcases List.mem_cons.1 hp with rfl | hp
  exacts [h, hl p hp]

set_option maxHeartbeats 0 in

theorem hS_tr_ch_0 : ∀ p ∈ HS_tr_ch_0, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_0_0
    (hS_cons hsub_tr_ch_0_1
    (hS_cons hsub_tr_ch_0_2
    (hS_cons hsub_tr_ch_0_3
    (hS_cons hsub_tr_ch_0_4
    (hS_cons hsub_tr_ch_0_5
    (hS_cons hsub_tr_ch_0_6
    (hS_cons hsub_tr_ch_0_7
    (hS_cons hsub_tr_ch_0_8
    (hS_cons hsub_tr_ch_0_9
    (hS_cons hsub_tr_ch_0_10
    (fun _ h => nomatch h)))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_1 : ∀ p ∈ HS_tr_ch_1, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_1_0
    (hS_cons hsub_tr_ch_1_1
    (hS_cons hsub_tr_ch_1_2
    (hS_cons hsub_tr_ch_1_3
    (hS_cons hsub_tr_ch_1_4
    (hS_cons hsub_tr_ch_1_5
    (hS_cons hsub_tr_ch_1_6
    (hS_cons hsub_tr_ch_1_7
    (hS_cons hsub_tr_ch_1_8
    (hS_cons hsub_tr_ch_1_9
    (hS_cons hsub_tr_ch_1_10
    (hS_cons hsub_tr_ch_1_11
    (hS_cons hsub_tr_ch_1_12
    (hS_cons hsub_tr_ch_1_13
    (hS_cons hsub_tr_ch_1_14
    (fun _ h => nomatch h)))))))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_2 : ∀ p ∈ HS_tr_ch_2, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_2_0
    (hS_cons hsub_tr_ch_2_1
    (hS_cons hsub_tr_ch_2_2
    (hS_cons hsub_tr_ch_2_3
    (hS_cons hsub_tr_ch_2_4
    (hS_cons hsub_tr_ch_2_5
    (hS_cons hsub_tr_ch_2_6
    (hS_cons hsub_tr_ch_2_7
    (fun _ h => nomatch h))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_3 : ∀ p ∈ HS_tr_ch_3, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_3_0
    (hS_cons hsub_tr_ch_3_1
    (hS_cons hsub_tr_ch_3_2
    (hS_cons hsub_tr_ch_3_3
    (hS_cons hsub_tr_ch_3_4
    (hS_cons hsub_tr_ch_3_5
    (hS_cons hsub_tr_ch_3_6
    (hS_cons hsub_tr_ch_3_7
    (hS_cons hsub_tr_ch_3_8
    (hS_cons hsub_tr_ch_3_9
    (hS_cons hsub_tr_ch_3_10
    (hS_cons hsub_tr_ch_3_11
    (hS_cons hsub_tr_ch_3_12
    (fun _ h => nomatch h)))))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_4 : ∀ p ∈ HS_tr_ch_4, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_4_0
    (hS_cons hsub_tr_ch_4_1
    (hS_cons hsub_tr_ch_4_2
    (hS_cons hsub_tr_ch_4_3
    (hS_cons hsub_tr_ch_4_4
    (hS_cons hsub_tr_ch_4_5
    (hS_cons hsub_tr_ch_4_6
    (hS_cons hsub_tr_ch_4_7
    (hS_cons hsub_tr_ch_4_8
    (hS_cons hsub_tr_ch_4_9
    (fun _ h => nomatch h))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_5 : ∀ p ∈ HS_tr_ch_5, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_5_0
    (hS_cons hsub_tr_ch_5_1
    (hS_cons hsub_tr_ch_5_2
    (hS_cons hsub_tr_ch_5_3
    (hS_cons hsub_tr_ch_5_4
    (hS_cons hsub_tr_ch_5_5
    (hS_cons hsub_tr_ch_5_6
    (hS_cons hsub_tr_ch_5_7
    (hS_cons hsub_tr_ch_5_8
    (hS_cons hsub_tr_ch_5_9
    (hS_cons hsub_tr_ch_5_10
    (hS_cons hsub_tr_ch_5_11
    (hS_cons hsub_tr_ch_5_12
    (hS_cons hsub_tr_ch_5_13
    (hS_cons hsub_tr_ch_5_14
    (fun _ h => nomatch h)))))))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_6 : ∀ p ∈ HS_tr_ch_6, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_6_0
    (hS_cons hsub_tr_ch_6_1
    (hS_cons hsub_tr_ch_6_2
    (hS_cons hsub_tr_ch_6_3
    (hS_cons hsub_tr_ch_6_4
    (hS_cons hsub_tr_ch_6_5
    (hS_cons hsub_tr_ch_6_6
    (hS_cons hsub_tr_ch_6_7
    (hS_cons hsub_tr_ch_6_8
    (hS_cons hsub_tr_ch_6_9
    (hS_cons hsub_tr_ch_6_10
    (fun _ h => nomatch h)))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_7 : ∀ p ∈ HS_tr_ch_7, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_7_0
    (hS_cons hsub_tr_ch_7_1
    (hS_cons hsub_tr_ch_7_2
    (hS_cons hsub_tr_ch_7_3
    (hS_cons hsub_tr_ch_7_4
    (hS_cons hsub_tr_ch_7_5
    (hS_cons hsub_tr_ch_7_6
    (hS_cons hsub_tr_ch_7_7
    (hS_cons hsub_tr_ch_7_8
    (hS_cons hsub_tr_ch_7_9
    (hS_cons hsub_tr_ch_7_10
    (fun _ h => nomatch h)))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_9 : ∀ p ∈ HS_tr_ch_9, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_9_0
    (hS_cons hsub_tr_ch_9_1
    (fun _ h => nomatch h))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_10 : ∀ p ∈ HS_tr_ch_10, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_10_0
    (hS_cons hsub_tr_ch_10_1
    (hS_cons hsub_tr_ch_10_2
    (hS_cons hsub_tr_ch_10_3
    (hS_cons hsub_tr_ch_10_4
    (hS_cons hsub_tr_ch_10_5
    (hS_cons hsub_tr_ch_10_6
    (hS_cons hsub_tr_ch_10_7
    (hS_cons hsub_tr_ch_10_8
    (hS_cons hsub_tr_ch_10_9
    (hS_cons hsub_tr_ch_10_10
    (hS_cons hsub_tr_ch_10_11
    (fun _ h => nomatch h))))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_11 : ∀ p ∈ HS_tr_ch_11, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_11_0
    (hS_cons hsub_tr_ch_11_1
    (hS_cons hsub_tr_ch_11_2
    (hS_cons hsub_tr_ch_11_3
    (hS_cons hsub_tr_ch_11_4
    (hS_cons hsub_tr_ch_11_5
    (hS_cons hsub_tr_ch_11_6
    (hS_cons hsub_tr_ch_11_7
    (hS_cons hsub_tr_ch_11_8
    (hS_cons hsub_tr_ch_11_9
    (hS_cons hsub_tr_ch_11_10
    (hS_cons hsub_tr_ch_11_11
    (fun _ h => nomatch h))))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_14 : ∀ p ∈ HS_tr_ch_14, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_14_0
    (hS_cons hsub_tr_ch_14_1
    (hS_cons hsub_tr_ch_14_2
    (hS_cons hsub_tr_ch_14_3
    (hS_cons hsub_tr_ch_14_4
    (hS_cons hsub_tr_ch_14_5
    (hS_cons hsub_tr_ch_14_6
    (hS_cons hsub_tr_ch_14_7
    (hS_cons hsub_tr_ch_14_8
    (hS_cons hsub_tr_ch_14_9
    (hS_cons hsub_tr_ch_14_10
    (hS_cons hsub_tr_ch_14_11
    (fun _ h => nomatch h))))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_15 : ∀ p ∈ HS_tr_ch_15, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_15_0
    (hS_cons hsub_tr_ch_15_1
    (hS_cons hsub_tr_ch_15_2
    (hS_cons hsub_tr_ch_15_3
    (hS_cons hsub_tr_ch_15_4
    (hS_cons hsub_tr_ch_15_5
    (hS_cons hsub_tr_ch_15_6
    (hS_cons hsub_tr_ch_15_7
    (hS_cons hsub_tr_ch_15_8
    (hS_cons hsub_tr_ch_15_9
    (hS_cons hsub_tr_ch_15_10
    (hS_cons hsub_tr_ch_15_11
    (hS_cons hsub_tr_ch_15_12
    (hS_cons hsub_tr_ch_15_13
    (hS_cons hsub_tr_ch_15_14
    (hS_cons hsub_tr_ch_15_15
    (fun _ h => nomatch h))))))))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_16 : ∀ p ∈ HS_tr_ch_16, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_16_0
    (hS_cons hsub_tr_ch_16_1
    (hS_cons hsub_tr_ch_16_2
    (fun _ h => nomatch h)))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_17 : ∀ p ∈ HS_tr_ch_17, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_17_0
    (hS_cons hsub_tr_ch_17_1
    (hS_cons hsub_tr_ch_17_2
    (hS_cons hsub_tr_ch_17_3
    (hS_cons hsub_tr_ch_17_4
    (hS_cons hsub_tr_ch_17_5
    (hS_cons hsub_tr_ch_17_6
    (hS_cons hsub_tr_ch_17_7
    (hS_cons hsub_tr_ch_17_8
    (hS_cons hsub_tr_ch_17_9
    (hS_cons hsub_tr_ch_17_10
    (hS_cons hsub_tr_ch_17_11
    (hS_cons hsub_tr_ch_17_12
    (hS_cons hsub_tr_ch_17_13
    (hS_cons hsub_tr_ch_17_14
    (hS_cons hsub_tr_ch_17_15
    (fun _ h => nomatch h))))))))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_18 : ∀ p ∈ HS_tr_ch_18, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_18_0
    (hS_cons hsub_tr_ch_18_1
    (hS_cons hsub_tr_ch_18_2
    (hS_cons hsub_tr_ch_18_3
    (hS_cons hsub_tr_ch_18_4
    (hS_cons hsub_tr_ch_18_5
    (hS_cons hsub_tr_ch_18_6
    (hS_cons hsub_tr_ch_18_7
    (hS_cons hsub_tr_ch_18_8
    (hS_cons hsub_tr_ch_18_9
    (hS_cons hsub_tr_ch_18_10
    (hS_cons hsub_tr_ch_18_11
    (hS_cons hsub_tr_ch_18_12
    (hS_cons hsub_tr_ch_18_13
    (hS_cons hsub_tr_ch_18_14
    (hS_cons hsub_tr_ch_18_15
    (fun _ h => nomatch h))))))))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_21 : ∀ p ∈ HS_tr_ch_21, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_21_0
    (hS_cons hsub_tr_ch_21_1
    (hS_cons hsub_tr_ch_21_2
    (hS_cons hsub_tr_ch_21_3
    (hS_cons hsub_tr_ch_21_4
    (hS_cons hsub_tr_ch_21_5
    (hS_cons hsub_tr_ch_21_6
    (hS_cons hsub_tr_ch_21_7
    (hS_cons hsub_tr_ch_21_8
    (hS_cons hsub_tr_ch_21_9
    (fun _ h => nomatch h))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_22 : ∀ p ∈ HS_tr_ch_22, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_22_0
    (hS_cons hsub_tr_ch_22_1
    (hS_cons hsub_tr_ch_22_2
    (hS_cons hsub_tr_ch_22_3
    (hS_cons hsub_tr_ch_22_4
    (hS_cons hsub_tr_ch_22_5
    (hS_cons hsub_tr_ch_22_6
    (hS_cons hsub_tr_ch_22_7
    (hS_cons hsub_tr_ch_22_8
    (fun _ h => nomatch h)))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_23 : ∀ p ∈ HS_tr_ch_23, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_23_0
    (hS_cons hsub_tr_ch_23_1
    (hS_cons hsub_tr_ch_23_2
    (hS_cons hsub_tr_ch_23_3
    (hS_cons hsub_tr_ch_23_4
    (hS_cons hsub_tr_ch_23_5
    (hS_cons hsub_tr_ch_23_6
    (hS_cons hsub_tr_ch_23_7
    (hS_cons hsub_tr_ch_23_8
    (hS_cons hsub_tr_ch_23_9
    (hS_cons hsub_tr_ch_23_10
    (fun _ h => nomatch h)))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_25 : ∀ p ∈ HS_tr_ch_25, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_25_0
    (hS_cons hsub_tr_ch_25_1
    (hS_cons hsub_tr_ch_25_2
    (hS_cons hsub_tr_ch_25_3
    (hS_cons hsub_tr_ch_25_4
    (hS_cons hsub_tr_ch_25_5
    (hS_cons hsub_tr_ch_25_6
    (hS_cons hsub_tr_ch_25_7
    (hS_cons hsub_tr_ch_25_8
    (hS_cons hsub_tr_ch_25_9
    (hS_cons hsub_tr_ch_25_10
    (hS_cons hsub_tr_ch_25_11
    (hS_cons hsub_tr_ch_25_12
    (hS_cons hsub_tr_ch_25_13
    (hS_cons hsub_tr_ch_25_14
    (fun _ h => nomatch h)))))))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_26 : ∀ p ∈ HS_tr_ch_26, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_26_0
    (hS_cons hsub_tr_ch_26_1
    (hS_cons hsub_tr_ch_26_2
    (hS_cons hsub_tr_ch_26_3
    (hS_cons hsub_tr_ch_26_4
    (hS_cons hsub_tr_ch_26_5
    (hS_cons hsub_tr_ch_26_6
    (hS_cons hsub_tr_ch_26_7
    (hS_cons hsub_tr_ch_26_8
    (hS_cons hsub_tr_ch_26_9
    (hS_cons hsub_tr_ch_26_10
    (fun _ h => nomatch h)))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_27 : ∀ p ∈ HS_tr_ch_27, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_27_0
    (hS_cons hsub_tr_ch_27_1
    (hS_cons hsub_tr_ch_27_2
    (hS_cons hsub_tr_ch_27_3
    (hS_cons hsub_tr_ch_27_4
    (hS_cons hsub_tr_ch_27_5
    (hS_cons hsub_tr_ch_27_6
    (hS_cons hsub_tr_ch_27_7
    (hS_cons hsub_tr_ch_27_8
    (hS_cons hsub_tr_ch_27_9
    (hS_cons hsub_tr_ch_27_10
    (fun _ h => nomatch h)))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_30 : ∀ p ∈ HS_tr_ch_30, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_30_0
    (hS_cons hsub_tr_ch_30_1
    (hS_cons hsub_tr_ch_30_2
    (hS_cons hsub_tr_ch_30_3
    (hS_cons hsub_tr_ch_30_4
    (hS_cons hsub_tr_ch_30_5
    (hS_cons hsub_tr_ch_30_6
    (fun _ h => nomatch h)))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_31 : ∀ p ∈ HS_tr_ch_31, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_31_0
    (hS_cons hsub_tr_ch_31_1
    (hS_cons hsub_tr_ch_31_2
    (hS_cons hsub_tr_ch_31_3
    (hS_cons hsub_tr_ch_31_4
    (hS_cons hsub_tr_ch_31_5
    (hS_cons hsub_tr_ch_31_6
    (fun _ h => nomatch h)))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_32 : ∀ p ∈ HS_tr_ch_32, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_32_0
    (hS_cons hsub_tr_ch_32_1
    (hS_cons hsub_tr_ch_32_2
    (hS_cons hsub_tr_ch_32_3
    (hS_cons hsub_tr_ch_32_4
    (hS_cons hsub_tr_ch_32_5
    (hS_cons hsub_tr_ch_32_6
    (hS_cons hsub_tr_ch_32_7
    (hS_cons hsub_tr_ch_32_8
    (hS_cons hsub_tr_ch_32_9
    (hS_cons hsub_tr_ch_32_10
    (hS_cons hsub_tr_ch_32_11
    (hS_cons hsub_tr_ch_32_12
    (hS_cons hsub_tr_ch_32_13
    (hS_cons hsub_tr_ch_32_14
    (fun _ h => nomatch h)))))))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_33 : ∀ p ∈ HS_tr_ch_33, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_33_0
    (hS_cons hsub_tr_ch_33_1
    (hS_cons hsub_tr_ch_33_2
    (hS_cons hsub_tr_ch_33_3
    (hS_cons hsub_tr_ch_33_4
    (hS_cons hsub_tr_ch_33_5
    (hS_cons hsub_tr_ch_33_6
    (hS_cons hsub_tr_ch_33_7
    (hS_cons hsub_tr_ch_33_8
    (hS_cons hsub_tr_ch_33_9
    (hS_cons hsub_tr_ch_33_10
    (hS_cons hsub_tr_ch_33_11
    (hS_cons hsub_tr_ch_33_12
    (hS_cons hsub_tr_ch_33_13
    (hS_cons hsub_tr_ch_33_14
    (fun _ h => nomatch h)))))))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_36 : ∀ p ∈ HS_tr_ch_36, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_36_0
    (hS_cons hsub_tr_ch_36_1
    (hS_cons hsub_tr_ch_36_2
    (hS_cons hsub_tr_ch_36_3
    (hS_cons hsub_tr_ch_36_4
    (hS_cons hsub_tr_ch_36_5
    (hS_cons hsub_tr_ch_36_6
    (fun _ h => nomatch h)))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_37 : ∀ p ∈ HS_tr_ch_37, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_37_0
    (hS_cons hsub_tr_ch_37_1
    (hS_cons hsub_tr_ch_37_2
    (hS_cons hsub_tr_ch_37_3
    (hS_cons hsub_tr_ch_37_4
    (hS_cons hsub_tr_ch_37_5
    (hS_cons hsub_tr_ch_37_6
    (hS_cons hsub_tr_ch_37_7
    (hS_cons hsub_tr_ch_37_8
    (hS_cons hsub_tr_ch_37_9
    (fun _ h => nomatch h))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_38 : ∀ p ∈ HS_tr_ch_38, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_38_0
    (hS_cons hsub_tr_ch_38_1
    (hS_cons hsub_tr_ch_38_2
    (hS_cons hsub_tr_ch_38_3
    (hS_cons hsub_tr_ch_38_4
    (hS_cons hsub_tr_ch_38_5
    (hS_cons hsub_tr_ch_38_6
    (hS_cons hsub_tr_ch_38_7
    (hS_cons hsub_tr_ch_38_8
    (hS_cons hsub_tr_ch_38_9
    (hS_cons hsub_tr_ch_38_10
    (hS_cons hsub_tr_ch_38_11
    (hS_cons hsub_tr_ch_38_12
    (hS_cons hsub_tr_ch_38_13
    (hS_cons hsub_tr_ch_38_14
    (fun _ h => nomatch h)))))))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_39 : ∀ p ∈ HS_tr_ch_39, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_39_0
    (hS_cons hsub_tr_ch_39_1
    (hS_cons hsub_tr_ch_39_2
    (hS_cons hsub_tr_ch_39_3
    (hS_cons hsub_tr_ch_39_4
    (hS_cons hsub_tr_ch_39_5
    (hS_cons hsub_tr_ch_39_6
    (hS_cons hsub_tr_ch_39_7
    (hS_cons hsub_tr_ch_39_8
    (hS_cons hsub_tr_ch_39_9
    (hS_cons hsub_tr_ch_39_10
    (hS_cons hsub_tr_ch_39_11
    (hS_cons hsub_tr_ch_39_12
    (hS_cons hsub_tr_ch_39_13
    (fun _ h => nomatch h))))))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_42 : ∀ p ∈ HS_tr_ch_42, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_42_0
    (hS_cons hsub_tr_ch_42_1
    (hS_cons hsub_tr_ch_42_2
    (hS_cons hsub_tr_ch_42_3
    (hS_cons hsub_tr_ch_42_4
    (hS_cons hsub_tr_ch_42_5
    (hS_cons hsub_tr_ch_42_6
    (hS_cons hsub_tr_ch_42_7
    (hS_cons hsub_tr_ch_42_8
    (hS_cons hsub_tr_ch_42_9
    (hS_cons hsub_tr_ch_42_10
    (hS_cons hsub_tr_ch_42_11
    (hS_cons hsub_tr_ch_42_12
    (hS_cons hsub_tr_ch_42_13
    (fun _ h => nomatch h))))))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_43 : ∀ p ∈ HS_tr_ch_43, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_43_0
    (hS_cons hsub_tr_ch_43_1
    (hS_cons hsub_tr_ch_43_2
    (hS_cons hsub_tr_ch_43_3
    (hS_cons hsub_tr_ch_43_4
    (hS_cons hsub_tr_ch_43_5
    (hS_cons hsub_tr_ch_43_6
    (hS_cons hsub_tr_ch_43_7
    (hS_cons hsub_tr_ch_43_8
    (hS_cons hsub_tr_ch_43_9
    (hS_cons hsub_tr_ch_43_10
    (hS_cons hsub_tr_ch_43_11
    (hS_cons hsub_tr_ch_43_12
    (hS_cons hsub_tr_ch_43_13
    (hS_cons hsub_tr_ch_43_14
    (hS_cons hsub_tr_ch_43_15
    (hS_cons hsub_tr_ch_43_16
    (hS_cons hsub_tr_ch_43_17
    (fun _ h => nomatch h))))))))))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_46 : ∀ p ∈ HS_tr_ch_46, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_46_0
    (hS_cons hsub_tr_ch_46_1
    (hS_cons hsub_tr_ch_46_2
    (hS_cons hsub_tr_ch_46_3
    (hS_cons hsub_tr_ch_46_4
    (fun _ h => nomatch h)))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_47 : ∀ p ∈ HS_tr_ch_47, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_47_0
    (hS_cons hsub_tr_ch_47_1
    (hS_cons hsub_tr_ch_47_2
    (hS_cons hsub_tr_ch_47_3
    (hS_cons hsub_tr_ch_47_4
    (hS_cons hsub_tr_ch_47_5
    (hS_cons hsub_tr_ch_47_6
    (hS_cons hsub_tr_ch_47_7
    (hS_cons hsub_tr_ch_47_8
    (hS_cons hsub_tr_ch_47_9
    (hS_cons hsub_tr_ch_47_10
    (hS_cons hsub_tr_ch_47_11
    (hS_cons hsub_tr_ch_47_12
    (hS_cons hsub_tr_ch_47_13
    (hS_cons hsub_tr_ch_47_14
    (hS_cons hsub_tr_ch_47_15
    (fun _ h => nomatch h))))))))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_48 : ∀ p ∈ HS_tr_ch_48, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_48_0
    (hS_cons hsub_tr_ch_48_1
    (hS_cons hsub_tr_ch_48_2
    (hS_cons hsub_tr_ch_48_3
    (hS_cons hsub_tr_ch_48_4
    (hS_cons hsub_tr_ch_48_5
    (hS_cons hsub_tr_ch_48_6
    (hS_cons hsub_tr_ch_48_7
    (fun _ h => nomatch h))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_49 : ∀ p ∈ HS_tr_ch_49, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_49_0
    (hS_cons hsub_tr_ch_49_1
    (hS_cons hsub_tr_ch_49_2
    (hS_cons hsub_tr_ch_49_3
    (hS_cons hsub_tr_ch_49_4
    (hS_cons hsub_tr_ch_49_5
    (hS_cons hsub_tr_ch_49_6
    (hS_cons hsub_tr_ch_49_7
    (hS_cons hsub_tr_ch_49_8
    (fun _ h => nomatch h)))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_50 : ∀ p ∈ HS_tr_ch_50, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_50_0
    (hS_cons hsub_tr_ch_50_1
    (hS_cons hsub_tr_ch_50_2
    (hS_cons hsub_tr_ch_50_3
    (hS_cons hsub_tr_ch_50_4
    (hS_cons hsub_tr_ch_50_5
    (hS_cons hsub_tr_ch_50_6
    (hS_cons hsub_tr_ch_50_7
    (hS_cons hsub_tr_ch_50_8
    (hS_cons hsub_tr_ch_50_9
    (hS_cons hsub_tr_ch_50_10
    (hS_cons hsub_tr_ch_50_11
    (hS_cons hsub_tr_ch_50_12
    (fun _ h => nomatch h)))))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_53 : ∀ p ∈ HS_tr_ch_53, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_53_0
    (hS_cons hsub_tr_ch_53_1
    (hS_cons hsub_tr_ch_53_2
    (fun _ h => nomatch h)))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_54 : ∀ p ∈ HS_tr_ch_54, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_54_0
    (hS_cons hsub_tr_ch_54_1
    (hS_cons hsub_tr_ch_54_2
    (hS_cons hsub_tr_ch_54_3
    (hS_cons hsub_tr_ch_54_4
    (hS_cons hsub_tr_ch_54_5
    (hS_cons hsub_tr_ch_54_6
    (hS_cons hsub_tr_ch_54_7
    (hS_cons hsub_tr_ch_54_8
    (hS_cons hsub_tr_ch_54_9
    (hS_cons hsub_tr_ch_54_10
    (hS_cons hsub_tr_ch_54_11
    (hS_cons hsub_tr_ch_54_12
    (hS_cons hsub_tr_ch_54_13
    (fun _ h => nomatch h))))))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_55 : ∀ p ∈ HS_tr_ch_55, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_55_0
    (hS_cons hsub_tr_ch_55_1
    (hS_cons hsub_tr_ch_55_2
    (hS_cons hsub_tr_ch_55_3
    (fun _ h => nomatch h))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_56 : ∀ p ∈ HS_tr_ch_56, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_56_0
    (hS_cons hsub_tr_ch_56_1
    (hS_cons hsub_tr_ch_56_2
    (hS_cons hsub_tr_ch_56_3
    (hS_cons hsub_tr_ch_56_4
    (hS_cons hsub_tr_ch_56_5
    (hS_cons hsub_tr_ch_56_6
    (hS_cons hsub_tr_ch_56_7
    (hS_cons hsub_tr_ch_56_8
    (hS_cons hsub_tr_ch_56_9
    (hS_cons hsub_tr_ch_56_10
    (hS_cons hsub_tr_ch_56_11
    (hS_cons hsub_tr_ch_56_12
    (hS_cons hsub_tr_ch_56_13
    (hS_cons hsub_tr_ch_56_14
    (fun _ h => nomatch h)))))))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_58 : ∀ p ∈ HS_tr_ch_58, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_58_0
    (hS_cons hsub_tr_ch_58_1
    (hS_cons hsub_tr_ch_58_2
    (hS_cons hsub_tr_ch_58_3
    (hS_cons hsub_tr_ch_58_4
    (fun _ h => nomatch h)))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_59 : ∀ p ∈ HS_tr_ch_59, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_59_0
    (hS_cons hsub_tr_ch_59_1
    (hS_cons hsub_tr_ch_59_2
    (hS_cons hsub_tr_ch_59_3
    (hS_cons hsub_tr_ch_59_4
    (hS_cons hsub_tr_ch_59_5
    (hS_cons hsub_tr_ch_59_6
    (fun _ h => nomatch h)))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_60 : ∀ p ∈ HS_tr_ch_60, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_60_0
    (hS_cons hsub_tr_ch_60_1
    (hS_cons hsub_tr_ch_60_2
    (hS_cons hsub_tr_ch_60_3
    (hS_cons hsub_tr_ch_60_4
    (hS_cons hsub_tr_ch_60_5
    (hS_cons hsub_tr_ch_60_6
    (hS_cons hsub_tr_ch_60_7
    (fun _ h => nomatch h))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_61 : ∀ p ∈ HS_tr_ch_61, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_61_0
    (hS_cons hsub_tr_ch_61_1
    (hS_cons hsub_tr_ch_61_2
    (hS_cons hsub_tr_ch_61_3
    (hS_cons hsub_tr_ch_61_4
    (hS_cons hsub_tr_ch_61_5
    (hS_cons hsub_tr_ch_61_6
    (hS_cons hsub_tr_ch_61_7
    (hS_cons hsub_tr_ch_61_8
    (hS_cons hsub_tr_ch_61_9
    (hS_cons hsub_tr_ch_61_10
    (hS_cons hsub_tr_ch_61_11
    (fun _ h => nomatch h))))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_62 : ∀ p ∈ HS_tr_ch_62, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_62_0
    (hS_cons hsub_tr_ch_62_1
    (hS_cons hsub_tr_ch_62_2
    (hS_cons hsub_tr_ch_62_3
    (hS_cons hsub_tr_ch_62_4
    (hS_cons hsub_tr_ch_62_5
    (hS_cons hsub_tr_ch_62_6
    (hS_cons hsub_tr_ch_62_7
    (hS_cons hsub_tr_ch_62_8
    (hS_cons hsub_tr_ch_62_9
    (hS_cons hsub_tr_ch_62_10
    (fun _ h => nomatch h)))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_63 : ∀ p ∈ HS_tr_ch_63, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_63_0
    (hS_cons hsub_tr_ch_63_1
    (hS_cons hsub_tr_ch_63_2
    (hS_cons hsub_tr_ch_63_3
    (hS_cons hsub_tr_ch_63_4
    (hS_cons hsub_tr_ch_63_5
    (hS_cons hsub_tr_ch_63_6
    (hS_cons hsub_tr_ch_63_7
    (hS_cons hsub_tr_ch_63_8
    (hS_cons hsub_tr_ch_63_9
    (hS_cons hsub_tr_ch_63_10
    (hS_cons hsub_tr_ch_63_11
    (hS_cons hsub_tr_ch_63_12
    (hS_cons hsub_tr_ch_63_13
    (hS_cons hsub_tr_ch_63_14
    (fun _ h => nomatch h)))))))))))))))

theorem hsub_tr_ch_0 : check cfg (fillT HS_tr_ch_0 stub_tr_ch_0) hx_tr_ch_0 hy_tr_ch_0 = true :=
  check_fill hS_tr_ch_0 stub_tr_ch_0 hx_tr_ch_0 hy_tr_ch_0 hcut_tr_ch_0

theorem hsub_tr_ch_1 : check cfg (fillT HS_tr_ch_1 stub_tr_ch_1) hx_tr_ch_1 hy_tr_ch_1 = true :=
  check_fill hS_tr_ch_1 stub_tr_ch_1 hx_tr_ch_1 hy_tr_ch_1 hcut_tr_ch_1

theorem hsub_tr_ch_2 : check cfg (fillT HS_tr_ch_2 stub_tr_ch_2) hx_tr_ch_2 hy_tr_ch_2 = true :=
  check_fill hS_tr_ch_2 stub_tr_ch_2 hx_tr_ch_2 hy_tr_ch_2 hcut_tr_ch_2

theorem hsub_tr_ch_3 : check cfg (fillT HS_tr_ch_3 stub_tr_ch_3) hx_tr_ch_3 hy_tr_ch_3 = true :=
  check_fill hS_tr_ch_3 stub_tr_ch_3 hx_tr_ch_3 hy_tr_ch_3 hcut_tr_ch_3

theorem hsub_tr_ch_4 : check cfg (fillT HS_tr_ch_4 stub_tr_ch_4) hx_tr_ch_4 hy_tr_ch_4 = true :=
  check_fill hS_tr_ch_4 stub_tr_ch_4 hx_tr_ch_4 hy_tr_ch_4 hcut_tr_ch_4

theorem hsub_tr_ch_5 : check cfg (fillT HS_tr_ch_5 stub_tr_ch_5) hx_tr_ch_5 hy_tr_ch_5 = true :=
  check_fill hS_tr_ch_5 stub_tr_ch_5 hx_tr_ch_5 hy_tr_ch_5 hcut_tr_ch_5

theorem hsub_tr_ch_6 : check cfg (fillT HS_tr_ch_6 stub_tr_ch_6) hx_tr_ch_6 hy_tr_ch_6 = true :=
  check_fill hS_tr_ch_6 stub_tr_ch_6 hx_tr_ch_6 hy_tr_ch_6 hcut_tr_ch_6

theorem hsub_tr_ch_7 : check cfg (fillT HS_tr_ch_7 stub_tr_ch_7) hx_tr_ch_7 hy_tr_ch_7 = true :=
  check_fill hS_tr_ch_7 stub_tr_ch_7 hx_tr_ch_7 hy_tr_ch_7 hcut_tr_ch_7

theorem hsub_tr_ch_9 : check cfg (fillT HS_tr_ch_9 stub_tr_ch_9) hx_tr_ch_9 hy_tr_ch_9 = true :=
  check_fill hS_tr_ch_9 stub_tr_ch_9 hx_tr_ch_9 hy_tr_ch_9 hcut_tr_ch_9

theorem hsub_tr_ch_10 : check cfg (fillT HS_tr_ch_10 stub_tr_ch_10) hx_tr_ch_10 hy_tr_ch_10 = true :=
  check_fill hS_tr_ch_10 stub_tr_ch_10 hx_tr_ch_10 hy_tr_ch_10 hcut_tr_ch_10

theorem hsub_tr_ch_11 : check cfg (fillT HS_tr_ch_11 stub_tr_ch_11) hx_tr_ch_11 hy_tr_ch_11 = true :=
  check_fill hS_tr_ch_11 stub_tr_ch_11 hx_tr_ch_11 hy_tr_ch_11 hcut_tr_ch_11

theorem hsub_tr_ch_14 : check cfg (fillT HS_tr_ch_14 stub_tr_ch_14) hx_tr_ch_14 hy_tr_ch_14 = true :=
  check_fill hS_tr_ch_14 stub_tr_ch_14 hx_tr_ch_14 hy_tr_ch_14 hcut_tr_ch_14

theorem hsub_tr_ch_15 : check cfg (fillT HS_tr_ch_15 stub_tr_ch_15) hx_tr_ch_15 hy_tr_ch_15 = true :=
  check_fill hS_tr_ch_15 stub_tr_ch_15 hx_tr_ch_15 hy_tr_ch_15 hcut_tr_ch_15

theorem hsub_tr_ch_16 : check cfg (fillT HS_tr_ch_16 stub_tr_ch_16) hx_tr_ch_16 hy_tr_ch_16 = true :=
  check_fill hS_tr_ch_16 stub_tr_ch_16 hx_tr_ch_16 hy_tr_ch_16 hcut_tr_ch_16

theorem hsub_tr_ch_17 : check cfg (fillT HS_tr_ch_17 stub_tr_ch_17) hx_tr_ch_17 hy_tr_ch_17 = true :=
  check_fill hS_tr_ch_17 stub_tr_ch_17 hx_tr_ch_17 hy_tr_ch_17 hcut_tr_ch_17

theorem hsub_tr_ch_18 : check cfg (fillT HS_tr_ch_18 stub_tr_ch_18) hx_tr_ch_18 hy_tr_ch_18 = true :=
  check_fill hS_tr_ch_18 stub_tr_ch_18 hx_tr_ch_18 hy_tr_ch_18 hcut_tr_ch_18

theorem hsub_tr_ch_21 : check cfg (fillT HS_tr_ch_21 stub_tr_ch_21) hx_tr_ch_21 hy_tr_ch_21 = true :=
  check_fill hS_tr_ch_21 stub_tr_ch_21 hx_tr_ch_21 hy_tr_ch_21 hcut_tr_ch_21

theorem hsub_tr_ch_22 : check cfg (fillT HS_tr_ch_22 stub_tr_ch_22) hx_tr_ch_22 hy_tr_ch_22 = true :=
  check_fill hS_tr_ch_22 stub_tr_ch_22 hx_tr_ch_22 hy_tr_ch_22 hcut_tr_ch_22

theorem hsub_tr_ch_23 : check cfg (fillT HS_tr_ch_23 stub_tr_ch_23) hx_tr_ch_23 hy_tr_ch_23 = true :=
  check_fill hS_tr_ch_23 stub_tr_ch_23 hx_tr_ch_23 hy_tr_ch_23 hcut_tr_ch_23

theorem hsub_tr_ch_25 : check cfg (fillT HS_tr_ch_25 stub_tr_ch_25) hx_tr_ch_25 hy_tr_ch_25 = true :=
  check_fill hS_tr_ch_25 stub_tr_ch_25 hx_tr_ch_25 hy_tr_ch_25 hcut_tr_ch_25

theorem hsub_tr_ch_26 : check cfg (fillT HS_tr_ch_26 stub_tr_ch_26) hx_tr_ch_26 hy_tr_ch_26 = true :=
  check_fill hS_tr_ch_26 stub_tr_ch_26 hx_tr_ch_26 hy_tr_ch_26 hcut_tr_ch_26

theorem hsub_tr_ch_27 : check cfg (fillT HS_tr_ch_27 stub_tr_ch_27) hx_tr_ch_27 hy_tr_ch_27 = true :=
  check_fill hS_tr_ch_27 stub_tr_ch_27 hx_tr_ch_27 hy_tr_ch_27 hcut_tr_ch_27

theorem hsub_tr_ch_30 : check cfg (fillT HS_tr_ch_30 stub_tr_ch_30) hx_tr_ch_30 hy_tr_ch_30 = true :=
  check_fill hS_tr_ch_30 stub_tr_ch_30 hx_tr_ch_30 hy_tr_ch_30 hcut_tr_ch_30

theorem hsub_tr_ch_31 : check cfg (fillT HS_tr_ch_31 stub_tr_ch_31) hx_tr_ch_31 hy_tr_ch_31 = true :=
  check_fill hS_tr_ch_31 stub_tr_ch_31 hx_tr_ch_31 hy_tr_ch_31 hcut_tr_ch_31

theorem hsub_tr_ch_32 : check cfg (fillT HS_tr_ch_32 stub_tr_ch_32) hx_tr_ch_32 hy_tr_ch_32 = true :=
  check_fill hS_tr_ch_32 stub_tr_ch_32 hx_tr_ch_32 hy_tr_ch_32 hcut_tr_ch_32

theorem hsub_tr_ch_33 : check cfg (fillT HS_tr_ch_33 stub_tr_ch_33) hx_tr_ch_33 hy_tr_ch_33 = true :=
  check_fill hS_tr_ch_33 stub_tr_ch_33 hx_tr_ch_33 hy_tr_ch_33 hcut_tr_ch_33

theorem hsub_tr_ch_36 : check cfg (fillT HS_tr_ch_36 stub_tr_ch_36) hx_tr_ch_36 hy_tr_ch_36 = true :=
  check_fill hS_tr_ch_36 stub_tr_ch_36 hx_tr_ch_36 hy_tr_ch_36 hcut_tr_ch_36

theorem hsub_tr_ch_37 : check cfg (fillT HS_tr_ch_37 stub_tr_ch_37) hx_tr_ch_37 hy_tr_ch_37 = true :=
  check_fill hS_tr_ch_37 stub_tr_ch_37 hx_tr_ch_37 hy_tr_ch_37 hcut_tr_ch_37

theorem hsub_tr_ch_38 : check cfg (fillT HS_tr_ch_38 stub_tr_ch_38) hx_tr_ch_38 hy_tr_ch_38 = true :=
  check_fill hS_tr_ch_38 stub_tr_ch_38 hx_tr_ch_38 hy_tr_ch_38 hcut_tr_ch_38

theorem hsub_tr_ch_39 : check cfg (fillT HS_tr_ch_39 stub_tr_ch_39) hx_tr_ch_39 hy_tr_ch_39 = true :=
  check_fill hS_tr_ch_39 stub_tr_ch_39 hx_tr_ch_39 hy_tr_ch_39 hcut_tr_ch_39

theorem hsub_tr_ch_42 : check cfg (fillT HS_tr_ch_42 stub_tr_ch_42) hx_tr_ch_42 hy_tr_ch_42 = true :=
  check_fill hS_tr_ch_42 stub_tr_ch_42 hx_tr_ch_42 hy_tr_ch_42 hcut_tr_ch_42

theorem hsub_tr_ch_43 : check cfg (fillT HS_tr_ch_43 stub_tr_ch_43) hx_tr_ch_43 hy_tr_ch_43 = true :=
  check_fill hS_tr_ch_43 stub_tr_ch_43 hx_tr_ch_43 hy_tr_ch_43 hcut_tr_ch_43

theorem hsub_tr_ch_46 : check cfg (fillT HS_tr_ch_46 stub_tr_ch_46) hx_tr_ch_46 hy_tr_ch_46 = true :=
  check_fill hS_tr_ch_46 stub_tr_ch_46 hx_tr_ch_46 hy_tr_ch_46 hcut_tr_ch_46

theorem hsub_tr_ch_47 : check cfg (fillT HS_tr_ch_47 stub_tr_ch_47) hx_tr_ch_47 hy_tr_ch_47 = true :=
  check_fill hS_tr_ch_47 stub_tr_ch_47 hx_tr_ch_47 hy_tr_ch_47 hcut_tr_ch_47

theorem hsub_tr_ch_48 : check cfg (fillT HS_tr_ch_48 stub_tr_ch_48) hx_tr_ch_48 hy_tr_ch_48 = true :=
  check_fill hS_tr_ch_48 stub_tr_ch_48 hx_tr_ch_48 hy_tr_ch_48 hcut_tr_ch_48

theorem hsub_tr_ch_49 : check cfg (fillT HS_tr_ch_49 stub_tr_ch_49) hx_tr_ch_49 hy_tr_ch_49 = true :=
  check_fill hS_tr_ch_49 stub_tr_ch_49 hx_tr_ch_49 hy_tr_ch_49 hcut_tr_ch_49

theorem hsub_tr_ch_50 : check cfg (fillT HS_tr_ch_50 stub_tr_ch_50) hx_tr_ch_50 hy_tr_ch_50 = true :=
  check_fill hS_tr_ch_50 stub_tr_ch_50 hx_tr_ch_50 hy_tr_ch_50 hcut_tr_ch_50

theorem hsub_tr_ch_53 : check cfg (fillT HS_tr_ch_53 stub_tr_ch_53) hx_tr_ch_53 hy_tr_ch_53 = true :=
  check_fill hS_tr_ch_53 stub_tr_ch_53 hx_tr_ch_53 hy_tr_ch_53 hcut_tr_ch_53

theorem hsub_tr_ch_54 : check cfg (fillT HS_tr_ch_54 stub_tr_ch_54) hx_tr_ch_54 hy_tr_ch_54 = true :=
  check_fill hS_tr_ch_54 stub_tr_ch_54 hx_tr_ch_54 hy_tr_ch_54 hcut_tr_ch_54

theorem hsub_tr_ch_55 : check cfg (fillT HS_tr_ch_55 stub_tr_ch_55) hx_tr_ch_55 hy_tr_ch_55 = true :=
  check_fill hS_tr_ch_55 stub_tr_ch_55 hx_tr_ch_55 hy_tr_ch_55 hcut_tr_ch_55

theorem hsub_tr_ch_56 : check cfg (fillT HS_tr_ch_56 stub_tr_ch_56) hx_tr_ch_56 hy_tr_ch_56 = true :=
  check_fill hS_tr_ch_56 stub_tr_ch_56 hx_tr_ch_56 hy_tr_ch_56 hcut_tr_ch_56

theorem hsub_tr_ch_58 : check cfg (fillT HS_tr_ch_58 stub_tr_ch_58) hx_tr_ch_58 hy_tr_ch_58 = true :=
  check_fill hS_tr_ch_58 stub_tr_ch_58 hx_tr_ch_58 hy_tr_ch_58 hcut_tr_ch_58

theorem hsub_tr_ch_59 : check cfg (fillT HS_tr_ch_59 stub_tr_ch_59) hx_tr_ch_59 hy_tr_ch_59 = true :=
  check_fill hS_tr_ch_59 stub_tr_ch_59 hx_tr_ch_59 hy_tr_ch_59 hcut_tr_ch_59

theorem hsub_tr_ch_60 : check cfg (fillT HS_tr_ch_60 stub_tr_ch_60) hx_tr_ch_60 hy_tr_ch_60 = true :=
  check_fill hS_tr_ch_60 stub_tr_ch_60 hx_tr_ch_60 hy_tr_ch_60 hcut_tr_ch_60

theorem hsub_tr_ch_61 : check cfg (fillT HS_tr_ch_61 stub_tr_ch_61) hx_tr_ch_61 hy_tr_ch_61 = true :=
  check_fill hS_tr_ch_61 stub_tr_ch_61 hx_tr_ch_61 hy_tr_ch_61 hcut_tr_ch_61

theorem hsub_tr_ch_62 : check cfg (fillT HS_tr_ch_62 stub_tr_ch_62) hx_tr_ch_62 hy_tr_ch_62 = true :=
  check_fill hS_tr_ch_62 stub_tr_ch_62 hx_tr_ch_62 hy_tr_ch_62 hcut_tr_ch_62

theorem hsub_tr_ch_63 : check cfg (fillT HS_tr_ch_63 stub_tr_ch_63) hx_tr_ch_63 hy_tr_ch_63 = true :=
  check_fill hS_tr_ch_63 stub_tr_ch_63 hx_tr_ch_63 hy_tr_ch_63 hcut_tr_ch_63

set_option maxHeartbeats 0 in

theorem hS_tr_ch : ∀ p ∈ HS_tr_ch, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_0
    (hS_cons hsub_tr_ch_1
    (hS_cons hsub_tr_ch_2
    (hS_cons hsub_tr_ch_3
    (hS_cons hsub_tr_ch_4
    (hS_cons hsub_tr_ch_5
    (hS_cons hsub_tr_ch_6
    (hS_cons hsub_tr_ch_7
    (hS_cons hsub_tr_ch_8
    (hS_cons hsub_tr_ch_9
    (hS_cons hsub_tr_ch_10
    (hS_cons hsub_tr_ch_11
    (hS_cons hsub_tr_ch_12
    (hS_cons hsub_tr_ch_13
    (hS_cons hsub_tr_ch_14
    (hS_cons hsub_tr_ch_15
    (hS_cons hsub_tr_ch_16
    (hS_cons hsub_tr_ch_17
    (hS_cons hsub_tr_ch_18
    (hS_cons hsub_tr_ch_19
    (hS_cons hsub_tr_ch_20
    (hS_cons hsub_tr_ch_21
    (hS_cons hsub_tr_ch_22
    (hS_cons hsub_tr_ch_23
    (hS_cons hsub_tr_ch_24
    (hS_cons hsub_tr_ch_25
    (hS_cons hsub_tr_ch_26
    (hS_cons hsub_tr_ch_27
    (hS_cons hsub_tr_ch_28
    (hS_cons hsub_tr_ch_29
    (hS_cons hsub_tr_ch_30
    (hS_cons hsub_tr_ch_31
    (hS_cons hsub_tr_ch_32
    (hS_cons hsub_tr_ch_33
    (hS_cons hsub_tr_ch_34
    (hS_cons hsub_tr_ch_35
    (hS_cons hsub_tr_ch_36
    (hS_cons hsub_tr_ch_37
    (hS_cons hsub_tr_ch_38
    (hS_cons hsub_tr_ch_39
    (hS_cons hsub_tr_ch_40
    (hS_cons hsub_tr_ch_41
    (hS_cons hsub_tr_ch_42
    (hS_cons hsub_tr_ch_43
    (hS_cons hsub_tr_ch_44
    (hS_cons hsub_tr_ch_45
    (hS_cons hsub_tr_ch_46
    (hS_cons hsub_tr_ch_47
    (hS_cons hsub_tr_ch_48
    (hS_cons hsub_tr_ch_49
    (hS_cons hsub_tr_ch_50
    (hS_cons hsub_tr_ch_51
    (hS_cons hsub_tr_ch_52
    (hS_cons hsub_tr_ch_53
    (hS_cons hsub_tr_ch_54
    (hS_cons hsub_tr_ch_55
    (hS_cons hsub_tr_ch_56
    (hS_cons hsub_tr_ch_57
    (hS_cons hsub_tr_ch_58
    (hS_cons hsub_tr_ch_59
    (hS_cons hsub_tr_ch_60
    (hS_cons hsub_tr_ch_61
    (hS_cons hsub_tr_ch_62
    (hS_cons hsub_tr_ch_63
    (hS_cons hsub_tr_ch_64
    (hS_cons hsub_tr_ch_65
    (hS_cons hsub_tr_ch_66
    (fun _ h => nomatch h)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem hchk : check cfg (fillT HS_tr_ch stub_tr_ch) x_tot y_tot = true :=
  check_fill hS_tr_ch stub_tr_ch x_tot y_tot hcut_tr_ch

theorem c12 :
ChartOK
  ![(D4Packing.CasePairs.T2f.S2115.ubar Tab.t000.1 : ℝ), (D4Packing.CasePairs.T2f.S2115.ubar Tab.t000.2.1 : ℝ),
    (D4Packing.CasePairs.T2f.S2115.ubar Tab.t000.2.2 : ℝ)]
  ![(Tab.bQ Tab.t000.1 Tab.t000.2.1 : ℝ), (Tab.bQ Tab.t000.1 Tab.t000.2.2 : ℝ),
    (Tab.bQ Tab.t000.2.1 Tab.t000.2.2 : ℝ)]
  (triW (Tab.wQ Tab.t000.1 Tab.t000.2.1 : ℝ) (Tab.wQ Tab.t000.2.1 Tab.t000.1 : ℝ)
    (Tab.wQ Tab.t000.1 Tab.t000.2.2 : ℝ) (Tab.wQ Tab.t000.2.2 Tab.t000.1 : ℝ)
    (Tab.wQ Tab.t000.2.1 Tab.t000.2.2 : ℝ) (Tab.wQ Tab.t000.2.2 Tab.t000.2.1 : ℝ))
  (Tab.L000 : ℝ) (trow D4Packing.CasePairs.T2f.S2115.sys (D4Packing.CasePairs.T2f.S2115.tab.fd.G3 D4Packing.CasePairs.T2f.S2115.sys) (mdK D4Packing.CasePairs.T2f.S2115.tab D4Packing.CasePairs.T2f.S2115.kap) Tab.t000)
  ![none, some false, some false] {2} :=
  chartOK_of_FEx_piecesK Tab.fastTab D4Packing.CasePairs.T2f.S2115.tab D4Packing.CasePairs.T2f.S2115.ubar Tab.bQ Tab.wQ D4Packing.CasePairs.T2f.S2115.kap D4Packing.CasePairs.T2f.S2115.sys
    Tab.hh_sys Tab.hn_sys Tab.fastTab_matches Tab.t000 Tab.t000_mem Tab.L000
    F_ch J_ch hJ Tab.hP (by rfl) (by decide) hFEx hkOK hc ps hps hp hqB helev hx hy hGOK hG hbG
    (fillT HS_tr_ch stub_tr_ch) hchk

end D4Packing.CasePairs.T2f.S2115.T000_c12
