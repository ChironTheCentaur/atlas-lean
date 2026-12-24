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
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_P
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S1
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S2
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S3
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S4
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S5
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S6
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S7
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S8
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S9
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S10
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S11
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S12
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S13
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S14
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S15
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S16
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S17
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S18
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S19
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S20
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S21
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S22
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S23
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S24
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S25
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S26
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S27
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S28
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S29
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S30
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S31
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S32
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S33
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S34
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S35
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S36
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S37
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S38
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S39
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S40
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S41
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S42
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S43
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S44
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S45
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S46
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S47
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S48
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S49
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S50
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S51
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S52
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S53
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S54
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S55
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S56
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S57
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S58
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S59
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S60
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S61
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S62
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S63
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S64
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S65
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S66
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S67
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S68
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S69
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S70
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S71
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S72
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S73
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S74
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S75
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S76
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S77
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S78
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S79
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S80
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S81
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S82
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S83
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S84
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S85
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S86
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S87
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S88
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S89
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S90
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S91
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S92
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S93
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S94
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S95
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S96
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S97
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S98
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S99
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S100
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S101
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S102
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S103
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S104
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S105
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S106
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S107
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S108
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S109
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S110
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S111
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S112
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S113
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S114
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S115
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S116
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S117
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S118
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S119
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S120
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S121
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S122
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S123
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S124
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S125
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S126
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S127
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S128
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S129
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S130
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S131
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S132
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S133
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S134
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S135
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S136
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S137
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S138
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S139
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S140
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S141
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S142
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S143
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S144
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S145
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S146
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S147
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S148
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S149
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S150
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S151
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S152
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S153
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S154
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S155
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S156
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S157
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S158
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S159
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S160
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S161
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S162
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S163
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S164
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S165
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S166
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S167
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S168
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S169
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S170
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S171
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S172
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S173
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S174
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S175
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S176
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S177
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S178
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S179
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S180
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S181
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S182
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S183
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S184
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S185
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S186
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S187
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S188
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S189
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S190
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S191
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S192
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S193
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S194
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S195
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S196
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S197
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S198
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S199
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S200
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S201
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S202
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S203
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S204
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S205
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S206
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S207
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S208
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S209
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S210
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S211
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S212
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S213
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S214
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S215
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S216
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S217
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S218
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S219
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S220
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S221
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S222
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S223
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S224
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S225
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S226
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S227
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S228
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S229
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S230
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S231
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S232
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S233
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S234
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S235
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S236
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S237
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S238
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S239
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S240
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S241
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S242
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S243
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S244
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S245
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S246
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S247
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S248
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S249
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S250
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S251
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S252
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S253
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S254
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S255
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S256
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S257
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S258
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S259
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S260
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S261
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S262
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S263
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S264
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S265
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S266
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S267
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S268
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S269
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S270
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S271
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S272
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S273
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S274
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S275
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S276
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S277
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S278
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S279
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S280
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S281
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S282
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S283
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S284
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S285
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S286
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S287
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S288
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S289
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S290
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S291
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S292
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S293
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S294
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S295
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S296
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S297
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S298
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S299
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S300
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S301
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S302
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S303
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S304
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S305
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S306
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S307
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S308
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S309
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S310
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S311
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S312
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S313
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S314
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S315
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S316
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S317
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S318
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S319
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S320
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S321
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S322
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S323
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S324
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S325
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S326
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S327
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S328
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S329
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S330
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S331
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S332
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S333
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S334
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S335
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S336
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S337
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S338
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S339
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S340
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S341
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S342
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S343
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S344
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S345
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S346
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S347
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S348
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S349
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S350
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S351
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S352
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S353
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S354
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S355
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S356
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S357
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S358
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S359
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S360
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S361
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S362
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S363
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S364
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S365
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S366
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S367
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S368
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S369
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S370
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S371
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S372
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S373
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S374
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S375
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S376
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S377
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S378
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S379
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S380
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S381
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S382
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S383
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S384
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S385
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S386
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S387
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S388
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S389
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S390
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S391
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S392
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S393
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S394
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S395
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S396
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S397
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S398
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S399
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S400
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S401
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S402
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S403
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S404
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S405
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S406
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S407
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S408
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S409
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S410
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S411
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S412
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S413
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S414
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S415
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S416
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S417
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S418
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S419
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S420
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S421
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S422
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S423
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S424
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S425
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S426
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S427
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S428
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S429
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S430
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S431
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S432
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S433
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S434
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S435
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S436
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S437
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S438
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S439
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S440
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S441
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S442
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S443
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S444
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S445
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S446
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S447
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S448
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S449
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S450
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S451
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S452
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S453
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S454
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S455
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S456
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S457
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S458
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S459
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S460
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S461
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S462
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S463
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S464
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S465
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S466
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S467
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S468
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S469
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S470
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S471
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S472
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S473
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S474
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S475
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S476
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S477
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S478
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S479
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S480
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S481
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S482
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S483
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S484
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S485
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S486
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S487
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S488
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S489
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S490
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S491
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S492
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S493
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S494
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S495
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S496
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S497
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S498
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S499
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S500
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S501
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S502
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S503
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S504
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S505
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S506
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S507
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S508
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S509
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S510
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S511
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S512
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S513
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S514
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S515
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S516
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S517
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S518
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S519
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S520
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S521
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S522
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S523
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S524
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S525
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S526
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S527
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S528
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S529
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S530
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S531
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S532
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S533
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S534
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S535
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S536
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S537
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S538
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S539
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S540
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S541
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S542
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S543
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S544
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S545
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S546
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S547
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S548
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S549
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S550
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S551
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S552
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S553
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S554
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S555
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S556
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S557
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S558
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S559
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S560
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S561
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S562
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S563
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S564
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S565
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S566
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S567
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S568
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S569
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S570
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S571
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S572
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S573
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S574
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S575
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S576
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S577
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S578
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S579
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S580
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S581
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S582
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S583
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S584
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S585
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S586
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S587
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S588
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S589
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S590
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S591
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S592
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S593
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S594
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S595
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S596
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S597
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S598
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S599
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S600
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S601
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S602
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S603
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S604
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S605
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S606
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S607
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S608
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S609
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S610
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S611
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S612
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S613
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S614
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S615
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S616
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S617
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S618
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S619
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S620
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S621
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S622
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S623
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S624
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S625
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S626
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S627
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S628
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S629
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S630
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S631
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S632
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S633
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S634
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S635
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S636
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_S637
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_QhFEx
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_QhkOK
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_Qhelev
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_Qhx
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_Qhy
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_QhGOK
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_QhG
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_QhbG
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_Qhcut_tr_ch
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_Qhcut_tr_ch_4
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_Qhcut_tr_ch_5
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_Qhcut_tr_ch_6
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_Qhcut_tr_ch_7
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_Qhcut_tr_ch_8
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_Qhcut_tr_ch_9
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_Qhcut_tr_ch_10
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_Qhcut_tr_ch_11
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_Qhcut_tr_ch_12
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_Qhcut_tr_ch_13
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_Qhcut_tr_ch_14
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_Qhcut_tr_ch_15
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_Qhcut_tr_ch_23
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_Qhcut_tr_ch_24
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_Qhcut_tr_ch_25
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_Qhcut_tr_ch_26
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_Qhcut_tr_ch_27
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_Qhcut_tr_ch_28
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_Qhcut_tr_ch_29
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_Qhcut_tr_ch_30
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_Qhcut_tr_ch_31
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_Qhcut_tr_ch_32
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_Qhcut_tr_ch_33
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_Qhcut_tr_ch_36
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_Qhcut_tr_ch_42
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_Qhcut_tr_ch_44
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_Qhcut_tr_ch_45
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_Qhcut_tr_ch_46
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_Qhcut_tr_ch_47
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_Qhcut_tr_ch_48
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_Qhcut_tr_ch_49
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_Qhcut_tr_ch_50
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_Qhcut_tr_ch_51
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_Qhcut_tr_ch_52
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_Qhcut_tr_ch_55
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_Qhcut_tr_ch_56
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_Qhcut_tr_ch_57
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_Qhcut_tr_ch_58
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_Qhcut_tr_ch_59
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_Qhcut_tr_ch_62
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_Qhcut_tr_ch_65
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_Qhcut_tr_ch_66
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_Qhcut_tr_ch_67
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_Qhcut_tr_ch_68
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_Qhcut_tr_ch_70
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_Qhcut_tr_ch_71
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_Qhcut_tr_ch_73
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_Qhcut_tr_ch_74
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_Qhcut_tr_ch_75
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_Qhcut_tr_ch_76
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_Qhcut_tr_ch_78
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_Qhcut_tr_ch_79
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_Qhcut_tr_ch_80
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_Qhcut_tr_ch_83
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_Qhcut_tr_ch_84
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_Qhcut_tr_ch_85
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_Qhcut_tr_ch_86
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_Qhcut_tr_ch_87
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_Qhcut_tr_ch_88
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_Qhcut_tr_ch_89
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c37_Qhcut_tr_ch_90

/-!
# Piece-split canonical chart `c37` (`F = ['0', '0', '0']`, `J = []`) of triple `t000`

Deposit file: `pairs/26-24/slice_2.115246-2.25.json`
sha256: `77c0600007ac82b1707ed0cdbdef222746443bd3e18a19c9e7319dea5cebed09`

Generated by `gen_chart_fex.py` (all data read from Lean by `#eval`; nothing typed).
Grid 15x15x15, 63553 boxes.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false

namespace D4Packing.CasePairs.T2f.S2115.T000_c37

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
    bindFExScaled q.2.1 Tab.P 0 q.1 q.2.2.1 q.2.2.2.1 (0 + 16) 159 q.2.2.2.2 = true := by
  intro q hq
  simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hp_0
  · exact hp_1
  · exact hp_2
  · exact hp_3
  · exact hp_4
  · exact hp_5
  · exact hp_6

theorem hqB : ∀ q ∈ ps, okBFast q.2.1 q.2.2.2.2 = true := by
  intro q hq
  simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hqB_0
  · exact hqB_1
  · exact hqB_2
  · exact hqB_3
  · exact hqB_4
  · exact hqB_5
  · exact hqB_6

theorem hS_cons {c : Cfg} {a : Tree} {x y : ℕ} {l : List (Tree × ℕ × ℕ)}
    (h : check c a x y = true) (hl : ∀ p ∈ l, check c p.1 p.2.1 p.2.2 = true) :
    ∀ p ∈ (a, x, y) :: l, check c p.1 p.2.1 p.2.2 = true := by
  intro p hp
  rcases List.mem_cons.1 hp with rfl | hp
  exacts [h, hl p hp]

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
    (fun _ h => nomatch h)))))))))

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
    (fun _ h => nomatch h))))))))))))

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
    (hS_cons hsub_tr_ch_6_11
    (hS_cons hsub_tr_ch_6_12
    (hS_cons hsub_tr_ch_6_13
    (fun _ h => nomatch h))))))))))))))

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
    (hS_cons hsub_tr_ch_7_11
    (hS_cons hsub_tr_ch_7_12
    (hS_cons hsub_tr_ch_7_13
    (hS_cons hsub_tr_ch_7_14
    (fun _ h => nomatch h)))))))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_8 : ∀ p ∈ HS_tr_ch_8, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_8_0
    (hS_cons hsub_tr_ch_8_1
    (hS_cons hsub_tr_ch_8_2
    (fun _ h => nomatch h)))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_9 : ∀ p ∈ HS_tr_ch_9, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_9_0
    (hS_cons hsub_tr_ch_9_1
    (hS_cons hsub_tr_ch_9_2
    (hS_cons hsub_tr_ch_9_3
    (hS_cons hsub_tr_ch_9_4
    (hS_cons hsub_tr_ch_9_5
    (hS_cons hsub_tr_ch_9_6
    (hS_cons hsub_tr_ch_9_7
    (hS_cons hsub_tr_ch_9_8
    (hS_cons hsub_tr_ch_9_9
    (hS_cons hsub_tr_ch_9_10
    (fun _ h => nomatch h)))))))))))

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
    (fun _ h => nomatch h)))))))))))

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
    (fun _ h => nomatch h))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_12 : ∀ p ∈ HS_tr_ch_12, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_12_0
    (hS_cons hsub_tr_ch_12_1
    (hS_cons hsub_tr_ch_12_2
    (hS_cons hsub_tr_ch_12_3
    (hS_cons hsub_tr_ch_12_4
    (hS_cons hsub_tr_ch_12_5
    (hS_cons hsub_tr_ch_12_6
    (hS_cons hsub_tr_ch_12_7
    (fun _ h => nomatch h))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_13 : ∀ p ∈ HS_tr_ch_13, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_13_0
    (hS_cons hsub_tr_ch_13_1
    (hS_cons hsub_tr_ch_13_2
    (hS_cons hsub_tr_ch_13_3
    (hS_cons hsub_tr_ch_13_4
    (hS_cons hsub_tr_ch_13_5
    (hS_cons hsub_tr_ch_13_6
    (hS_cons hsub_tr_ch_13_7
    (hS_cons hsub_tr_ch_13_8
    (hS_cons hsub_tr_ch_13_9
    (hS_cons hsub_tr_ch_13_10
    (hS_cons hsub_tr_ch_13_11
    (hS_cons hsub_tr_ch_13_12
    (hS_cons hsub_tr_ch_13_13
    (fun _ h => nomatch h))))))))))))))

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
    (fun _ h => nomatch h)))))))))))))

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
    (hS_cons hsub_tr_ch_23_11
    (fun _ h => nomatch h))))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_24 : ∀ p ∈ HS_tr_ch_24, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_24_0
    (hS_cons hsub_tr_ch_24_1
    (hS_cons hsub_tr_ch_24_2
    (hS_cons hsub_tr_ch_24_3
    (hS_cons hsub_tr_ch_24_4
    (hS_cons hsub_tr_ch_24_5
    (hS_cons hsub_tr_ch_24_6
    (hS_cons hsub_tr_ch_24_7
    (hS_cons hsub_tr_ch_24_8
    (hS_cons hsub_tr_ch_24_9
    (hS_cons hsub_tr_ch_24_10
    (hS_cons hsub_tr_ch_24_11
    (hS_cons hsub_tr_ch_24_12
    (hS_cons hsub_tr_ch_24_13
    (fun _ h => nomatch h))))))))))))))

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
    (fun _ h => nomatch h))))))))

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
    (hS_cons hsub_tr_ch_26_11
    (hS_cons hsub_tr_ch_26_12
    (hS_cons hsub_tr_ch_26_13
    (hS_cons hsub_tr_ch_26_14
    (hS_cons hsub_tr_ch_26_15
    (fun _ h => nomatch h))))))))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_27 : ∀ p ∈ HS_tr_ch_27, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_27_0
    (hS_cons hsub_tr_ch_27_1
    (hS_cons hsub_tr_ch_27_2
    (fun _ h => nomatch h)))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_28 : ∀ p ∈ HS_tr_ch_28, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_28_0
    (hS_cons hsub_tr_ch_28_1
    (hS_cons hsub_tr_ch_28_2
    (hS_cons hsub_tr_ch_28_3
    (hS_cons hsub_tr_ch_28_4
    (hS_cons hsub_tr_ch_28_5
    (hS_cons hsub_tr_ch_28_6
    (hS_cons hsub_tr_ch_28_7
    (hS_cons hsub_tr_ch_28_8
    (hS_cons hsub_tr_ch_28_9
    (hS_cons hsub_tr_ch_28_10
    (hS_cons hsub_tr_ch_28_11
    (hS_cons hsub_tr_ch_28_12
    (fun _ h => nomatch h)))))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_29 : ∀ p ∈ HS_tr_ch_29, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_29_0
    (hS_cons hsub_tr_ch_29_1
    (hS_cons hsub_tr_ch_29_2
    (hS_cons hsub_tr_ch_29_3
    (hS_cons hsub_tr_ch_29_4
    (hS_cons hsub_tr_ch_29_5
    (hS_cons hsub_tr_ch_29_6
    (hS_cons hsub_tr_ch_29_7
    (hS_cons hsub_tr_ch_29_8
    (hS_cons hsub_tr_ch_29_9
    (fun _ h => nomatch h))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_30 : ∀ p ∈ HS_tr_ch_30, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_30_0
    (hS_cons hsub_tr_ch_30_1
    (hS_cons hsub_tr_ch_30_2
    (hS_cons hsub_tr_ch_30_3
    (hS_cons hsub_tr_ch_30_4
    (hS_cons hsub_tr_ch_30_5
    (hS_cons hsub_tr_ch_30_6
    (hS_cons hsub_tr_ch_30_7
    (hS_cons hsub_tr_ch_30_8
    (fun _ h => nomatch h)))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_31 : ∀ p ∈ HS_tr_ch_31, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_31_0
    (hS_cons hsub_tr_ch_31_1
    (hS_cons hsub_tr_ch_31_2
    (hS_cons hsub_tr_ch_31_3
    (hS_cons hsub_tr_ch_31_4
    (hS_cons hsub_tr_ch_31_5
    (hS_cons hsub_tr_ch_31_6
    (hS_cons hsub_tr_ch_31_7
    (hS_cons hsub_tr_ch_31_8
    (hS_cons hsub_tr_ch_31_9
    (hS_cons hsub_tr_ch_31_10
    (hS_cons hsub_tr_ch_31_11
    (hS_cons hsub_tr_ch_31_12
    (hS_cons hsub_tr_ch_31_13
    (hS_cons hsub_tr_ch_31_14
    (fun _ h => nomatch h)))))))))))))))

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
    (fun _ h => nomatch h)))))))))))))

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
    (fun _ h => nomatch h))))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_36 : ∀ p ∈ HS_tr_ch_36, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_36_0
    (hS_cons hsub_tr_ch_36_1
    (hS_cons hsub_tr_ch_36_2
    (hS_cons hsub_tr_ch_36_3
    (hS_cons hsub_tr_ch_36_4
    (hS_cons hsub_tr_ch_36_5
    (hS_cons hsub_tr_ch_36_6
    (hS_cons hsub_tr_ch_36_7
    (hS_cons hsub_tr_ch_36_8
    (hS_cons hsub_tr_ch_36_9
    (hS_cons hsub_tr_ch_36_10
    (hS_cons hsub_tr_ch_36_11
    (hS_cons hsub_tr_ch_36_12
    (hS_cons hsub_tr_ch_36_13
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
    (fun _ h => nomatch h))))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_44 : ∀ p ∈ HS_tr_ch_44, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_44_0
    (hS_cons hsub_tr_ch_44_1
    (hS_cons hsub_tr_ch_44_2
    (hS_cons hsub_tr_ch_44_3
    (hS_cons hsub_tr_ch_44_4
    (hS_cons hsub_tr_ch_44_5
    (hS_cons hsub_tr_ch_44_6
    (hS_cons hsub_tr_ch_44_7
    (hS_cons hsub_tr_ch_44_8
    (hS_cons hsub_tr_ch_44_9
    (hS_cons hsub_tr_ch_44_10
    (hS_cons hsub_tr_ch_44_11
    (hS_cons hsub_tr_ch_44_12
    (hS_cons hsub_tr_ch_44_13
    (hS_cons hsub_tr_ch_44_14
    (hS_cons hsub_tr_ch_44_15
    (fun _ h => nomatch h))))))))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_45 : ∀ p ∈ HS_tr_ch_45, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_45_0
    (hS_cons hsub_tr_ch_45_1
    (hS_cons hsub_tr_ch_45_2
    (hS_cons hsub_tr_ch_45_3
    (hS_cons hsub_tr_ch_45_4
    (hS_cons hsub_tr_ch_45_5
    (hS_cons hsub_tr_ch_45_6
    (hS_cons hsub_tr_ch_45_7
    (hS_cons hsub_tr_ch_45_8
    (hS_cons hsub_tr_ch_45_9
    (hS_cons hsub_tr_ch_45_10
    (hS_cons hsub_tr_ch_45_11
    (hS_cons hsub_tr_ch_45_12
    (hS_cons hsub_tr_ch_45_13
    (hS_cons hsub_tr_ch_45_14
    (hS_cons hsub_tr_ch_45_15
    (hS_cons hsub_tr_ch_45_16
    (hS_cons hsub_tr_ch_45_17
    (fun _ h => nomatch h))))))))))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_46 : ∀ p ∈ HS_tr_ch_46, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_46_0
    (hS_cons hsub_tr_ch_46_1
    (hS_cons hsub_tr_ch_46_2
    (hS_cons hsub_tr_ch_46_3
    (hS_cons hsub_tr_ch_46_4
    (hS_cons hsub_tr_ch_46_5
    (hS_cons hsub_tr_ch_46_6
    (hS_cons hsub_tr_ch_46_7
    (hS_cons hsub_tr_ch_46_8
    (fun _ h => nomatch h)))))))))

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
    (fun _ h => nomatch h)))))))))))))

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
    (hS_cons hsub_tr_ch_48_8
    (hS_cons hsub_tr_ch_48_9
    (hS_cons hsub_tr_ch_48_10
    (hS_cons hsub_tr_ch_48_11
    (hS_cons hsub_tr_ch_48_12
    (fun _ h => nomatch h)))))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_49 : ∀ p ∈ HS_tr_ch_49, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_49_0
    (hS_cons hsub_tr_ch_49_1
    (hS_cons hsub_tr_ch_49_2
    (hS_cons hsub_tr_ch_49_3
    (hS_cons hsub_tr_ch_49_4
    (hS_cons hsub_tr_ch_49_5
    (fun _ h => nomatch h))))))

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

theorem hS_tr_ch_51 : ∀ p ∈ HS_tr_ch_51, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_51_0
    (hS_cons hsub_tr_ch_51_1
    (hS_cons hsub_tr_ch_51_2
    (hS_cons hsub_tr_ch_51_3
    (hS_cons hsub_tr_ch_51_4
    (hS_cons hsub_tr_ch_51_5
    (hS_cons hsub_tr_ch_51_6
    (hS_cons hsub_tr_ch_51_7
    (hS_cons hsub_tr_ch_51_8
    (hS_cons hsub_tr_ch_51_9
    (hS_cons hsub_tr_ch_51_10
    (fun _ h => nomatch h)))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_52 : ∀ p ∈ HS_tr_ch_52, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_52_0
    (hS_cons hsub_tr_ch_52_1
    (hS_cons hsub_tr_ch_52_2
    (hS_cons hsub_tr_ch_52_3
    (hS_cons hsub_tr_ch_52_4
    (hS_cons hsub_tr_ch_52_5
    (hS_cons hsub_tr_ch_52_6
    (hS_cons hsub_tr_ch_52_7
    (hS_cons hsub_tr_ch_52_8
    (hS_cons hsub_tr_ch_52_9
    (hS_cons hsub_tr_ch_52_10
    (hS_cons hsub_tr_ch_52_11
    (fun _ h => nomatch h))))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_55 : ∀ p ∈ HS_tr_ch_55, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_55_0
    (hS_cons hsub_tr_ch_55_1
    (hS_cons hsub_tr_ch_55_2
    (hS_cons hsub_tr_ch_55_3
    (hS_cons hsub_tr_ch_55_4
    (hS_cons hsub_tr_ch_55_5
    (hS_cons hsub_tr_ch_55_6
    (hS_cons hsub_tr_ch_55_7
    (hS_cons hsub_tr_ch_55_8
    (hS_cons hsub_tr_ch_55_9
    (hS_cons hsub_tr_ch_55_10
    (hS_cons hsub_tr_ch_55_11
    (fun _ h => nomatch h))))))))))))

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
    (hS_cons hsub_tr_ch_56_15
    (fun _ h => nomatch h))))))))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_57 : ∀ p ∈ HS_tr_ch_57, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_57_0
    (hS_cons hsub_tr_ch_57_1
    (hS_cons hsub_tr_ch_57_2
    (hS_cons hsub_tr_ch_57_3
    (hS_cons hsub_tr_ch_57_4
    (fun _ h => nomatch h)))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_58 : ∀ p ∈ HS_tr_ch_58, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_58_0
    (hS_cons hsub_tr_ch_58_1
    (fun _ h => nomatch h))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_59 : ∀ p ∈ HS_tr_ch_59, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_59_0
    (hS_cons hsub_tr_ch_59_1
    (hS_cons hsub_tr_ch_59_2
    (hS_cons hsub_tr_ch_59_3
    (hS_cons hsub_tr_ch_59_4
    (hS_cons hsub_tr_ch_59_5
    (hS_cons hsub_tr_ch_59_6
    (hS_cons hsub_tr_ch_59_7
    (hS_cons hsub_tr_ch_59_8
    (hS_cons hsub_tr_ch_59_9
    (hS_cons hsub_tr_ch_59_10
    (hS_cons hsub_tr_ch_59_11
    (hS_cons hsub_tr_ch_59_12
    (hS_cons hsub_tr_ch_59_13
    (fun _ h => nomatch h))))))))))))))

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
    (hS_cons hsub_tr_ch_62_11
    (hS_cons hsub_tr_ch_62_12
    (hS_cons hsub_tr_ch_62_13
    (fun _ h => nomatch h))))))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_65 : ∀ p ∈ HS_tr_ch_65, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_65_0
    (hS_cons hsub_tr_ch_65_1
    (fun _ h => nomatch h))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_66 : ∀ p ∈ HS_tr_ch_66, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_66_0
    (hS_cons hsub_tr_ch_66_1
    (hS_cons hsub_tr_ch_66_2
    (hS_cons hsub_tr_ch_66_3
    (hS_cons hsub_tr_ch_66_4
    (hS_cons hsub_tr_ch_66_5
    (hS_cons hsub_tr_ch_66_6
    (hS_cons hsub_tr_ch_66_7
    (hS_cons hsub_tr_ch_66_8
    (hS_cons hsub_tr_ch_66_9
    (hS_cons hsub_tr_ch_66_10
    (hS_cons hsub_tr_ch_66_11
    (hS_cons hsub_tr_ch_66_12
    (hS_cons hsub_tr_ch_66_13
    (fun _ h => nomatch h))))))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_67 : ∀ p ∈ HS_tr_ch_67, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_67_0
    (hS_cons hsub_tr_ch_67_1
    (hS_cons hsub_tr_ch_67_2
    (fun _ h => nomatch h)))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_68 : ∀ p ∈ HS_tr_ch_68, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_68_0
    (hS_cons hsub_tr_ch_68_1
    (fun _ h => nomatch h))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_70 : ∀ p ∈ HS_tr_ch_70, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_70_0
    (hS_cons hsub_tr_ch_70_1
    (hS_cons hsub_tr_ch_70_2
    (hS_cons hsub_tr_ch_70_3
    (hS_cons hsub_tr_ch_70_4
    (hS_cons hsub_tr_ch_70_5
    (hS_cons hsub_tr_ch_70_6
    (hS_cons hsub_tr_ch_70_7
    (hS_cons hsub_tr_ch_70_8
    (hS_cons hsub_tr_ch_70_9
    (hS_cons hsub_tr_ch_70_10
    (hS_cons hsub_tr_ch_70_11
    (hS_cons hsub_tr_ch_70_12
    (hS_cons hsub_tr_ch_70_13
    (hS_cons hsub_tr_ch_70_14
    (hS_cons hsub_tr_ch_70_15
    (hS_cons hsub_tr_ch_70_16
    (hS_cons hsub_tr_ch_70_17
    (hS_cons hsub_tr_ch_70_18
    (fun _ h => nomatch h)))))))))))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_71 : ∀ p ∈ HS_tr_ch_71, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_71_0
    (hS_cons hsub_tr_ch_71_1
    (hS_cons hsub_tr_ch_71_2
    (hS_cons hsub_tr_ch_71_3
    (fun _ h => nomatch h))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_73 : ∀ p ∈ HS_tr_ch_73, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_73_0
    (hS_cons hsub_tr_ch_73_1
    (hS_cons hsub_tr_ch_73_2
    (fun _ h => nomatch h)))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_74 : ∀ p ∈ HS_tr_ch_74, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_74_0
    (hS_cons hsub_tr_ch_74_1
    (hS_cons hsub_tr_ch_74_2
    (hS_cons hsub_tr_ch_74_3
    (hS_cons hsub_tr_ch_74_4
    (hS_cons hsub_tr_ch_74_5
    (hS_cons hsub_tr_ch_74_6
    (hS_cons hsub_tr_ch_74_7
    (hS_cons hsub_tr_ch_74_8
    (hS_cons hsub_tr_ch_74_9
    (hS_cons hsub_tr_ch_74_10
    (hS_cons hsub_tr_ch_74_11
    (hS_cons hsub_tr_ch_74_12
    (fun _ h => nomatch h)))))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_75 : ∀ p ∈ HS_tr_ch_75, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_75_0
    (hS_cons hsub_tr_ch_75_1
    (hS_cons hsub_tr_ch_75_2
    (hS_cons hsub_tr_ch_75_3
    (fun _ h => nomatch h))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_76 : ∀ p ∈ HS_tr_ch_76, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_76_0
    (hS_cons hsub_tr_ch_76_1
    (fun _ h => nomatch h))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_78 : ∀ p ∈ HS_tr_ch_78, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_78_0
    (hS_cons hsub_tr_ch_78_1
    (hS_cons hsub_tr_ch_78_2
    (hS_cons hsub_tr_ch_78_3
    (hS_cons hsub_tr_ch_78_4
    (hS_cons hsub_tr_ch_78_5
    (hS_cons hsub_tr_ch_78_6
    (hS_cons hsub_tr_ch_78_7
    (hS_cons hsub_tr_ch_78_8
    (hS_cons hsub_tr_ch_78_9
    (hS_cons hsub_tr_ch_78_10
    (hS_cons hsub_tr_ch_78_11
    (hS_cons hsub_tr_ch_78_12
    (fun _ h => nomatch h)))))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_79 : ∀ p ∈ HS_tr_ch_79, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_79_0
    (hS_cons hsub_tr_ch_79_1
    (hS_cons hsub_tr_ch_79_2
    (fun _ h => nomatch h)))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_80 : ∀ p ∈ HS_tr_ch_80, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_80_0
    (hS_cons hsub_tr_ch_80_1
    (fun _ h => nomatch h))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_83 : ∀ p ∈ HS_tr_ch_83, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_83_0
    (hS_cons hsub_tr_ch_83_1
    (hS_cons hsub_tr_ch_83_2
    (hS_cons hsub_tr_ch_83_3
    (hS_cons hsub_tr_ch_83_4
    (hS_cons hsub_tr_ch_83_5
    (hS_cons hsub_tr_ch_83_6
    (hS_cons hsub_tr_ch_83_7
    (hS_cons hsub_tr_ch_83_8
    (hS_cons hsub_tr_ch_83_9
    (hS_cons hsub_tr_ch_83_10
    (hS_cons hsub_tr_ch_83_11
    (hS_cons hsub_tr_ch_83_12
    (hS_cons hsub_tr_ch_83_13
    (hS_cons hsub_tr_ch_83_14
    (hS_cons hsub_tr_ch_83_15
    (hS_cons hsub_tr_ch_83_16
    (hS_cons hsub_tr_ch_83_17
    (fun _ h => nomatch h))))))))))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_84 : ∀ p ∈ HS_tr_ch_84, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_84_0
    (hS_cons hsub_tr_ch_84_1
    (hS_cons hsub_tr_ch_84_2
    (hS_cons hsub_tr_ch_84_3
    (fun _ h => nomatch h))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_85 : ∀ p ∈ HS_tr_ch_85, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_85_0
    (fun _ h => nomatch h)

set_option maxHeartbeats 0 in

theorem hS_tr_ch_86 : ∀ p ∈ HS_tr_ch_86, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_86_0
    (hS_cons hsub_tr_ch_86_1
    (hS_cons hsub_tr_ch_86_2
    (hS_cons hsub_tr_ch_86_3
    (hS_cons hsub_tr_ch_86_4
    (hS_cons hsub_tr_ch_86_5
    (fun _ h => nomatch h))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_87 : ∀ p ∈ HS_tr_ch_87, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_87_0
    (hS_cons hsub_tr_ch_87_1
    (hS_cons hsub_tr_ch_87_2
    (hS_cons hsub_tr_ch_87_3
    (hS_cons hsub_tr_ch_87_4
    (hS_cons hsub_tr_ch_87_5
    (hS_cons hsub_tr_ch_87_6
    (hS_cons hsub_tr_ch_87_7
    (fun _ h => nomatch h))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_88 : ∀ p ∈ HS_tr_ch_88, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_88_0
    (hS_cons hsub_tr_ch_88_1
    (hS_cons hsub_tr_ch_88_2
    (hS_cons hsub_tr_ch_88_3
    (hS_cons hsub_tr_ch_88_4
    (hS_cons hsub_tr_ch_88_5
    (hS_cons hsub_tr_ch_88_6
    (hS_cons hsub_tr_ch_88_7
    (hS_cons hsub_tr_ch_88_8
    (hS_cons hsub_tr_ch_88_9
    (hS_cons hsub_tr_ch_88_10
    (fun _ h => nomatch h)))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_89 : ∀ p ∈ HS_tr_ch_89, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_89_0
    (hS_cons hsub_tr_ch_89_1
    (hS_cons hsub_tr_ch_89_2
    (hS_cons hsub_tr_ch_89_3
    (hS_cons hsub_tr_ch_89_4
    (hS_cons hsub_tr_ch_89_5
    (hS_cons hsub_tr_ch_89_6
    (hS_cons hsub_tr_ch_89_7
    (hS_cons hsub_tr_ch_89_8
    (fun _ h => nomatch h)))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_90 : ∀ p ∈ HS_tr_ch_90, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_90_0
    (hS_cons hsub_tr_ch_90_1
    (hS_cons hsub_tr_ch_90_2
    (hS_cons hsub_tr_ch_90_3
    (hS_cons hsub_tr_ch_90_4
    (hS_cons hsub_tr_ch_90_5
    (hS_cons hsub_tr_ch_90_6
    (hS_cons hsub_tr_ch_90_7
    (hS_cons hsub_tr_ch_90_8
    (fun _ h => nomatch h)))))))))

theorem hsub_tr_ch_4 : check cfg (fillT HS_tr_ch_4 stub_tr_ch_4) hx_tr_ch_4 hy_tr_ch_4 = true :=
  check_fill hS_tr_ch_4 stub_tr_ch_4 hx_tr_ch_4 hy_tr_ch_4 hcut_tr_ch_4

theorem hsub_tr_ch_5 : check cfg (fillT HS_tr_ch_5 stub_tr_ch_5) hx_tr_ch_5 hy_tr_ch_5 = true :=
  check_fill hS_tr_ch_5 stub_tr_ch_5 hx_tr_ch_5 hy_tr_ch_5 hcut_tr_ch_5

theorem hsub_tr_ch_6 : check cfg (fillT HS_tr_ch_6 stub_tr_ch_6) hx_tr_ch_6 hy_tr_ch_6 = true :=
  check_fill hS_tr_ch_6 stub_tr_ch_6 hx_tr_ch_6 hy_tr_ch_6 hcut_tr_ch_6

theorem hsub_tr_ch_7 : check cfg (fillT HS_tr_ch_7 stub_tr_ch_7) hx_tr_ch_7 hy_tr_ch_7 = true :=
  check_fill hS_tr_ch_7 stub_tr_ch_7 hx_tr_ch_7 hy_tr_ch_7 hcut_tr_ch_7

theorem hsub_tr_ch_8 : check cfg (fillT HS_tr_ch_8 stub_tr_ch_8) hx_tr_ch_8 hy_tr_ch_8 = true :=
  check_fill hS_tr_ch_8 stub_tr_ch_8 hx_tr_ch_8 hy_tr_ch_8 hcut_tr_ch_8

theorem hsub_tr_ch_9 : check cfg (fillT HS_tr_ch_9 stub_tr_ch_9) hx_tr_ch_9 hy_tr_ch_9 = true :=
  check_fill hS_tr_ch_9 stub_tr_ch_9 hx_tr_ch_9 hy_tr_ch_9 hcut_tr_ch_9

theorem hsub_tr_ch_10 : check cfg (fillT HS_tr_ch_10 stub_tr_ch_10) hx_tr_ch_10 hy_tr_ch_10 = true :=
  check_fill hS_tr_ch_10 stub_tr_ch_10 hx_tr_ch_10 hy_tr_ch_10 hcut_tr_ch_10

theorem hsub_tr_ch_11 : check cfg (fillT HS_tr_ch_11 stub_tr_ch_11) hx_tr_ch_11 hy_tr_ch_11 = true :=
  check_fill hS_tr_ch_11 stub_tr_ch_11 hx_tr_ch_11 hy_tr_ch_11 hcut_tr_ch_11

theorem hsub_tr_ch_12 : check cfg (fillT HS_tr_ch_12 stub_tr_ch_12) hx_tr_ch_12 hy_tr_ch_12 = true :=
  check_fill hS_tr_ch_12 stub_tr_ch_12 hx_tr_ch_12 hy_tr_ch_12 hcut_tr_ch_12

theorem hsub_tr_ch_13 : check cfg (fillT HS_tr_ch_13 stub_tr_ch_13) hx_tr_ch_13 hy_tr_ch_13 = true :=
  check_fill hS_tr_ch_13 stub_tr_ch_13 hx_tr_ch_13 hy_tr_ch_13 hcut_tr_ch_13

theorem hsub_tr_ch_14 : check cfg (fillT HS_tr_ch_14 stub_tr_ch_14) hx_tr_ch_14 hy_tr_ch_14 = true :=
  check_fill hS_tr_ch_14 stub_tr_ch_14 hx_tr_ch_14 hy_tr_ch_14 hcut_tr_ch_14

theorem hsub_tr_ch_15 : check cfg (fillT HS_tr_ch_15 stub_tr_ch_15) hx_tr_ch_15 hy_tr_ch_15 = true :=
  check_fill hS_tr_ch_15 stub_tr_ch_15 hx_tr_ch_15 hy_tr_ch_15 hcut_tr_ch_15

theorem hsub_tr_ch_23 : check cfg (fillT HS_tr_ch_23 stub_tr_ch_23) hx_tr_ch_23 hy_tr_ch_23 = true :=
  check_fill hS_tr_ch_23 stub_tr_ch_23 hx_tr_ch_23 hy_tr_ch_23 hcut_tr_ch_23

theorem hsub_tr_ch_24 : check cfg (fillT HS_tr_ch_24 stub_tr_ch_24) hx_tr_ch_24 hy_tr_ch_24 = true :=
  check_fill hS_tr_ch_24 stub_tr_ch_24 hx_tr_ch_24 hy_tr_ch_24 hcut_tr_ch_24

theorem hsub_tr_ch_25 : check cfg (fillT HS_tr_ch_25 stub_tr_ch_25) hx_tr_ch_25 hy_tr_ch_25 = true :=
  check_fill hS_tr_ch_25 stub_tr_ch_25 hx_tr_ch_25 hy_tr_ch_25 hcut_tr_ch_25

theorem hsub_tr_ch_26 : check cfg (fillT HS_tr_ch_26 stub_tr_ch_26) hx_tr_ch_26 hy_tr_ch_26 = true :=
  check_fill hS_tr_ch_26 stub_tr_ch_26 hx_tr_ch_26 hy_tr_ch_26 hcut_tr_ch_26

theorem hsub_tr_ch_27 : check cfg (fillT HS_tr_ch_27 stub_tr_ch_27) hx_tr_ch_27 hy_tr_ch_27 = true :=
  check_fill hS_tr_ch_27 stub_tr_ch_27 hx_tr_ch_27 hy_tr_ch_27 hcut_tr_ch_27

theorem hsub_tr_ch_28 : check cfg (fillT HS_tr_ch_28 stub_tr_ch_28) hx_tr_ch_28 hy_tr_ch_28 = true :=
  check_fill hS_tr_ch_28 stub_tr_ch_28 hx_tr_ch_28 hy_tr_ch_28 hcut_tr_ch_28

theorem hsub_tr_ch_29 : check cfg (fillT HS_tr_ch_29 stub_tr_ch_29) hx_tr_ch_29 hy_tr_ch_29 = true :=
  check_fill hS_tr_ch_29 stub_tr_ch_29 hx_tr_ch_29 hy_tr_ch_29 hcut_tr_ch_29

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

theorem hsub_tr_ch_42 : check cfg (fillT HS_tr_ch_42 stub_tr_ch_42) hx_tr_ch_42 hy_tr_ch_42 = true :=
  check_fill hS_tr_ch_42 stub_tr_ch_42 hx_tr_ch_42 hy_tr_ch_42 hcut_tr_ch_42

theorem hsub_tr_ch_44 : check cfg (fillT HS_tr_ch_44 stub_tr_ch_44) hx_tr_ch_44 hy_tr_ch_44 = true :=
  check_fill hS_tr_ch_44 stub_tr_ch_44 hx_tr_ch_44 hy_tr_ch_44 hcut_tr_ch_44

theorem hsub_tr_ch_45 : check cfg (fillT HS_tr_ch_45 stub_tr_ch_45) hx_tr_ch_45 hy_tr_ch_45 = true :=
  check_fill hS_tr_ch_45 stub_tr_ch_45 hx_tr_ch_45 hy_tr_ch_45 hcut_tr_ch_45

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

theorem hsub_tr_ch_51 : check cfg (fillT HS_tr_ch_51 stub_tr_ch_51) hx_tr_ch_51 hy_tr_ch_51 = true :=
  check_fill hS_tr_ch_51 stub_tr_ch_51 hx_tr_ch_51 hy_tr_ch_51 hcut_tr_ch_51

theorem hsub_tr_ch_52 : check cfg (fillT HS_tr_ch_52 stub_tr_ch_52) hx_tr_ch_52 hy_tr_ch_52 = true :=
  check_fill hS_tr_ch_52 stub_tr_ch_52 hx_tr_ch_52 hy_tr_ch_52 hcut_tr_ch_52

theorem hsub_tr_ch_55 : check cfg (fillT HS_tr_ch_55 stub_tr_ch_55) hx_tr_ch_55 hy_tr_ch_55 = true :=
  check_fill hS_tr_ch_55 stub_tr_ch_55 hx_tr_ch_55 hy_tr_ch_55 hcut_tr_ch_55

theorem hsub_tr_ch_56 : check cfg (fillT HS_tr_ch_56 stub_tr_ch_56) hx_tr_ch_56 hy_tr_ch_56 = true :=
  check_fill hS_tr_ch_56 stub_tr_ch_56 hx_tr_ch_56 hy_tr_ch_56 hcut_tr_ch_56

theorem hsub_tr_ch_57 : check cfg (fillT HS_tr_ch_57 stub_tr_ch_57) hx_tr_ch_57 hy_tr_ch_57 = true :=
  check_fill hS_tr_ch_57 stub_tr_ch_57 hx_tr_ch_57 hy_tr_ch_57 hcut_tr_ch_57

theorem hsub_tr_ch_58 : check cfg (fillT HS_tr_ch_58 stub_tr_ch_58) hx_tr_ch_58 hy_tr_ch_58 = true :=
  check_fill hS_tr_ch_58 stub_tr_ch_58 hx_tr_ch_58 hy_tr_ch_58 hcut_tr_ch_58

theorem hsub_tr_ch_59 : check cfg (fillT HS_tr_ch_59 stub_tr_ch_59) hx_tr_ch_59 hy_tr_ch_59 = true :=
  check_fill hS_tr_ch_59 stub_tr_ch_59 hx_tr_ch_59 hy_tr_ch_59 hcut_tr_ch_59

theorem hsub_tr_ch_62 : check cfg (fillT HS_tr_ch_62 stub_tr_ch_62) hx_tr_ch_62 hy_tr_ch_62 = true :=
  check_fill hS_tr_ch_62 stub_tr_ch_62 hx_tr_ch_62 hy_tr_ch_62 hcut_tr_ch_62

theorem hsub_tr_ch_65 : check cfg (fillT HS_tr_ch_65 stub_tr_ch_65) hx_tr_ch_65 hy_tr_ch_65 = true :=
  check_fill hS_tr_ch_65 stub_tr_ch_65 hx_tr_ch_65 hy_tr_ch_65 hcut_tr_ch_65

theorem hsub_tr_ch_66 : check cfg (fillT HS_tr_ch_66 stub_tr_ch_66) hx_tr_ch_66 hy_tr_ch_66 = true :=
  check_fill hS_tr_ch_66 stub_tr_ch_66 hx_tr_ch_66 hy_tr_ch_66 hcut_tr_ch_66

theorem hsub_tr_ch_67 : check cfg (fillT HS_tr_ch_67 stub_tr_ch_67) hx_tr_ch_67 hy_tr_ch_67 = true :=
  check_fill hS_tr_ch_67 stub_tr_ch_67 hx_tr_ch_67 hy_tr_ch_67 hcut_tr_ch_67

theorem hsub_tr_ch_68 : check cfg (fillT HS_tr_ch_68 stub_tr_ch_68) hx_tr_ch_68 hy_tr_ch_68 = true :=
  check_fill hS_tr_ch_68 stub_tr_ch_68 hx_tr_ch_68 hy_tr_ch_68 hcut_tr_ch_68

theorem hsub_tr_ch_70 : check cfg (fillT HS_tr_ch_70 stub_tr_ch_70) hx_tr_ch_70 hy_tr_ch_70 = true :=
  check_fill hS_tr_ch_70 stub_tr_ch_70 hx_tr_ch_70 hy_tr_ch_70 hcut_tr_ch_70

theorem hsub_tr_ch_71 : check cfg (fillT HS_tr_ch_71 stub_tr_ch_71) hx_tr_ch_71 hy_tr_ch_71 = true :=
  check_fill hS_tr_ch_71 stub_tr_ch_71 hx_tr_ch_71 hy_tr_ch_71 hcut_tr_ch_71

theorem hsub_tr_ch_73 : check cfg (fillT HS_tr_ch_73 stub_tr_ch_73) hx_tr_ch_73 hy_tr_ch_73 = true :=
  check_fill hS_tr_ch_73 stub_tr_ch_73 hx_tr_ch_73 hy_tr_ch_73 hcut_tr_ch_73

theorem hsub_tr_ch_74 : check cfg (fillT HS_tr_ch_74 stub_tr_ch_74) hx_tr_ch_74 hy_tr_ch_74 = true :=
  check_fill hS_tr_ch_74 stub_tr_ch_74 hx_tr_ch_74 hy_tr_ch_74 hcut_tr_ch_74

theorem hsub_tr_ch_75 : check cfg (fillT HS_tr_ch_75 stub_tr_ch_75) hx_tr_ch_75 hy_tr_ch_75 = true :=
  check_fill hS_tr_ch_75 stub_tr_ch_75 hx_tr_ch_75 hy_tr_ch_75 hcut_tr_ch_75

theorem hsub_tr_ch_76 : check cfg (fillT HS_tr_ch_76 stub_tr_ch_76) hx_tr_ch_76 hy_tr_ch_76 = true :=
  check_fill hS_tr_ch_76 stub_tr_ch_76 hx_tr_ch_76 hy_tr_ch_76 hcut_tr_ch_76

theorem hsub_tr_ch_78 : check cfg (fillT HS_tr_ch_78 stub_tr_ch_78) hx_tr_ch_78 hy_tr_ch_78 = true :=
  check_fill hS_tr_ch_78 stub_tr_ch_78 hx_tr_ch_78 hy_tr_ch_78 hcut_tr_ch_78

theorem hsub_tr_ch_79 : check cfg (fillT HS_tr_ch_79 stub_tr_ch_79) hx_tr_ch_79 hy_tr_ch_79 = true :=
  check_fill hS_tr_ch_79 stub_tr_ch_79 hx_tr_ch_79 hy_tr_ch_79 hcut_tr_ch_79

theorem hsub_tr_ch_80 : check cfg (fillT HS_tr_ch_80 stub_tr_ch_80) hx_tr_ch_80 hy_tr_ch_80 = true :=
  check_fill hS_tr_ch_80 stub_tr_ch_80 hx_tr_ch_80 hy_tr_ch_80 hcut_tr_ch_80

theorem hsub_tr_ch_83 : check cfg (fillT HS_tr_ch_83 stub_tr_ch_83) hx_tr_ch_83 hy_tr_ch_83 = true :=
  check_fill hS_tr_ch_83 stub_tr_ch_83 hx_tr_ch_83 hy_tr_ch_83 hcut_tr_ch_83

theorem hsub_tr_ch_84 : check cfg (fillT HS_tr_ch_84 stub_tr_ch_84) hx_tr_ch_84 hy_tr_ch_84 = true :=
  check_fill hS_tr_ch_84 stub_tr_ch_84 hx_tr_ch_84 hy_tr_ch_84 hcut_tr_ch_84

theorem hsub_tr_ch_85 : check cfg (fillT HS_tr_ch_85 stub_tr_ch_85) hx_tr_ch_85 hy_tr_ch_85 = true :=
  check_fill hS_tr_ch_85 stub_tr_ch_85 hx_tr_ch_85 hy_tr_ch_85 hcut_tr_ch_85

theorem hsub_tr_ch_86 : check cfg (fillT HS_tr_ch_86 stub_tr_ch_86) hx_tr_ch_86 hy_tr_ch_86 = true :=
  check_fill hS_tr_ch_86 stub_tr_ch_86 hx_tr_ch_86 hy_tr_ch_86 hcut_tr_ch_86

theorem hsub_tr_ch_87 : check cfg (fillT HS_tr_ch_87 stub_tr_ch_87) hx_tr_ch_87 hy_tr_ch_87 = true :=
  check_fill hS_tr_ch_87 stub_tr_ch_87 hx_tr_ch_87 hy_tr_ch_87 hcut_tr_ch_87

theorem hsub_tr_ch_88 : check cfg (fillT HS_tr_ch_88 stub_tr_ch_88) hx_tr_ch_88 hy_tr_ch_88 = true :=
  check_fill hS_tr_ch_88 stub_tr_ch_88 hx_tr_ch_88 hy_tr_ch_88 hcut_tr_ch_88

theorem hsub_tr_ch_89 : check cfg (fillT HS_tr_ch_89 stub_tr_ch_89) hx_tr_ch_89 hy_tr_ch_89 = true :=
  check_fill hS_tr_ch_89 stub_tr_ch_89 hx_tr_ch_89 hy_tr_ch_89 hcut_tr_ch_89

theorem hsub_tr_ch_90 : check cfg (fillT HS_tr_ch_90 stub_tr_ch_90) hx_tr_ch_90 hy_tr_ch_90 = true :=
  check_fill hS_tr_ch_90 stub_tr_ch_90 hx_tr_ch_90 hy_tr_ch_90 hcut_tr_ch_90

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
    (hS_cons hsub_tr_ch_67
    (hS_cons hsub_tr_ch_68
    (hS_cons hsub_tr_ch_69
    (hS_cons hsub_tr_ch_70
    (hS_cons hsub_tr_ch_71
    (hS_cons hsub_tr_ch_72
    (hS_cons hsub_tr_ch_73
    (hS_cons hsub_tr_ch_74
    (hS_cons hsub_tr_ch_75
    (hS_cons hsub_tr_ch_76
    (hS_cons hsub_tr_ch_77
    (hS_cons hsub_tr_ch_78
    (hS_cons hsub_tr_ch_79
    (hS_cons hsub_tr_ch_80
    (hS_cons hsub_tr_ch_81
    (hS_cons hsub_tr_ch_82
    (hS_cons hsub_tr_ch_83
    (hS_cons hsub_tr_ch_84
    (hS_cons hsub_tr_ch_85
    (hS_cons hsub_tr_ch_86
    (hS_cons hsub_tr_ch_87
    (hS_cons hsub_tr_ch_88
    (hS_cons hsub_tr_ch_89
    (hS_cons hsub_tr_ch_90
    (hS_cons hsub_tr_ch_91
    (fun _ h => nomatch h))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem hchk : check cfg (fillT HS_tr_ch stub_tr_ch) x_tot y_tot = true :=
  check_fill hS_tr_ch stub_tr_ch x_tot y_tot hcut_tr_ch

theorem c37 :
ChartOK
  ![(D4Packing.CasePairs.T2f.S2115.ubar Tab.t000.1 : ℝ), (D4Packing.CasePairs.T2f.S2115.ubar Tab.t000.2.1 : ℝ),
    (D4Packing.CasePairs.T2f.S2115.ubar Tab.t000.2.2 : ℝ)]
  ![(Tab.bQ Tab.t000.1 Tab.t000.2.1 : ℝ), (Tab.bQ Tab.t000.1 Tab.t000.2.2 : ℝ),
    (Tab.bQ Tab.t000.2.1 Tab.t000.2.2 : ℝ)]
  (triW (Tab.wQ Tab.t000.1 Tab.t000.2.1 : ℝ) (Tab.wQ Tab.t000.2.1 Tab.t000.1 : ℝ)
    (Tab.wQ Tab.t000.1 Tab.t000.2.2 : ℝ) (Tab.wQ Tab.t000.2.2 Tab.t000.1 : ℝ)
    (Tab.wQ Tab.t000.2.1 Tab.t000.2.2 : ℝ) (Tab.wQ Tab.t000.2.2 Tab.t000.2.1 : ℝ))
  (Tab.L000 : ℝ) (trow D4Packing.CasePairs.T2f.S2115.sys (D4Packing.CasePairs.T2f.S2115.tab.fd.G3 D4Packing.CasePairs.T2f.S2115.sys) (mdK D4Packing.CasePairs.T2f.S2115.tab D4Packing.CasePairs.T2f.S2115.kap) Tab.t000)
  ![some false, some false, some false] ∅ :=
  chartOK_of_FEx_piecesK Tab.fastTab D4Packing.CasePairs.T2f.S2115.tab D4Packing.CasePairs.T2f.S2115.ubar Tab.bQ Tab.wQ D4Packing.CasePairs.T2f.S2115.kap D4Packing.CasePairs.T2f.S2115.sys
    Tab.hh_sys Tab.hn_sys Tab.fastTab_matches Tab.t000 Tab.t000_mem Tab.L000
    F_ch J_ch hJ Tab.hP (by rfl) (by decide) hFEx hkOK hc ps hps hp hqB helev hx hy hGOK hG hbG
    (fillT HS_tr_ch stub_tr_ch) hchk

end D4Packing.CasePairs.T2f.S2115.T000_c37
