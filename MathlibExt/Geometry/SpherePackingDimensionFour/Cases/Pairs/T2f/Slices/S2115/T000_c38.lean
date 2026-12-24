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
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_P
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S2
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S3
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S4
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S5
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S6
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S7
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S8
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S9
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S10
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S11
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S12
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S13
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S14
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S15
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S16
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S17
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S18
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S19
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S20
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S21
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S22
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S23
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S24
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S25
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S26
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S27
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S28
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S29
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S30
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S31
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S32
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S33
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S34
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S35
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S36
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S37
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S38
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S39
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S40
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S41
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S42
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S43
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S44
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S45
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S46
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S47
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S48
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S49
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S50
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S51
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S52
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S53
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S54
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S55
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S56
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S57
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S58
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S59
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S60
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S61
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S62
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S63
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S64
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S65
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S66
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S67
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S68
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S69
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S70
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S71
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S72
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S73
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S74
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S75
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S76
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S77
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S78
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S79
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S80
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S81
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S82
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S83
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S84
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S85
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S86
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S87
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S88
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S89
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S90
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S91
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S92
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S93
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S94
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S95
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S96
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S97
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S98
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S99
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S100
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S101
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S102
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S103
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S104
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S105
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S106
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S107
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S108
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S109
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S110
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S111
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S112
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S113
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S114
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S115
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S116
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S117
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S118
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S119
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S120
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S121
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S122
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S123
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S124
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S125
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S126
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S127
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S128
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S129
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S130
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S131
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S132
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S133
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S134
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S135
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S136
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S137
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S138
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S139
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S140
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S141
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S142
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S143
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S144
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S145
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S146
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S147
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S148
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S149
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S150
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S151
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S152
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S153
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S154
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S155
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S156
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S157
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S158
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S159
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S160
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S161
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S162
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S163
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S164
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S165
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S166
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S167
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S168
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S169
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S170
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S171
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S172
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S173
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S174
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S175
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S176
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S177
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S178
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S179
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S180
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S181
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S182
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S183
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S184
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S185
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S186
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S187
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S188
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S189
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S190
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S191
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S192
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S193
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S194
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S195
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S196
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S197
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S198
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S199
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S200
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S201
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S202
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S203
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S204
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S205
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S206
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S207
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S208
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S209
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S210
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S211
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S212
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S213
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S214
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S215
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S216
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S217
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S218
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S219
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S220
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S221
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S222
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S223
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S224
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S225
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S226
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S227
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S228
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S229
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S230
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S231
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S232
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S233
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S234
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S235
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S236
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S237
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S238
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S239
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S240
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S241
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S242
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S243
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S244
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S245
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S246
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S247
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S248
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S249
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S250
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S251
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S252
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S253
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S254
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S255
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S256
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S257
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S258
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S259
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S260
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S261
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S262
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S263
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S264
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S265
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S266
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S267
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S268
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S269
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S270
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S271
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S272
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S273
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S274
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S275
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S276
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S277
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S278
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S279
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S280
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S281
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S282
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S283
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S284
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S285
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S286
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S287
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S288
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S289
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S290
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S291
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S292
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S293
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S294
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S295
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S296
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S297
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S298
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S299
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S300
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S301
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S302
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S303
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S304
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S305
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S306
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S307
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S308
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S309
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S310
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S311
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S312
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S313
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S314
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S315
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S316
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S317
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S318
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S319
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S320
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S321
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S322
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S323
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S324
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S325
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S326
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S327
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S328
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S329
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S330
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S331
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S332
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S333
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S334
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S335
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S336
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S337
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S338
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S339
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S340
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S341
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S342
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S343
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S344
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S345
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S346
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S347
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S348
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S349
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S350
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S351
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S352
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S353
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S354
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S355
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S356
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S357
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S358
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S359
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S360
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S361
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S362
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S363
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S364
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S365
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S366
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S367
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S368
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S369
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S370
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S371
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S372
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S373
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S374
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S375
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S376
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S377
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S378
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S379
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S380
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S381
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S382
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S383
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S384
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S385
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S386
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S387
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S388
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S389
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S390
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S391
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S392
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S393
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S394
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S395
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S396
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S397
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S398
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S399
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S400
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S401
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S402
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S403
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S404
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S405
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S406
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S407
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S408
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S409
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S410
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S411
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S412
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S413
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S414
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S415
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S416
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S417
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S418
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S419
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S420
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S421
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S422
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S423
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S424
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S425
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S426
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S427
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S428
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S429
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S430
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S431
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S432
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S433
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S434
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S435
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S436
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S437
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S438
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S439
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S440
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S441
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S442
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S443
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S444
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S445
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S446
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S447
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S448
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S449
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S450
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S451
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S452
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S453
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S454
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S455
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S456
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S457
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S458
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S459
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S460
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S461
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S462
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S463
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S464
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S465
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S466
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S467
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S468
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S469
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S470
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S471
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S472
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S473
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S474
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S475
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S476
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S477
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S478
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S479
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S480
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S481
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S482
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S483
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S484
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S485
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S486
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S487
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S488
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S489
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S490
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S491
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S492
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S493
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S494
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S495
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S496
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S497
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S498
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S499
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S500
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S501
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S502
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S503
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S504
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S505
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S506
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S507
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S508
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S509
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S510
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S511
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S512
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S513
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S514
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S515
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S516
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S517
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S518
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S519
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S520
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S521
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S522
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S523
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S524
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S525
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S526
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S527
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S528
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S529
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S530
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S531
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S532
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S533
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S534
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S535
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S536
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S537
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S538
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S539
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S540
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S541
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S542
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S543
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S544
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S545
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S546
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S547
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S548
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S549
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S550
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S551
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S552
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S553
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S554
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S555
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S556
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S557
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S558
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S559
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S560
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S561
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S562
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S563
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S564
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S565
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S566
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S567
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S568
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S569
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S570
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S571
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S572
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S573
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S574
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S575
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S576
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S577
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S578
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S579
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S580
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S581
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S582
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S583
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S584
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S585
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S586
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S587
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S588
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S589
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S590
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S591
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S592
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S593
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S594
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S595
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S596
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S597
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S598
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S599
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S600
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S601
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S602
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S603
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S604
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S605
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S606
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S607
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S608
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S609
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S610
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S611
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S612
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S613
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S614
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S615
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S616
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S617
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S618
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S619
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S620
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S621
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S622
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S623
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S624
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S625
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S626
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S627
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S628
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S629
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S630
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S631
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S632
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S633
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S634
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S635
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S636
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S637
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S638
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S639
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S640
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S641
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S642
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S643
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S644
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S645
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S646
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S647
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S648
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S649
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S650
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S651
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S652
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S653
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S654
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S655
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S656
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S657
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S658
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S659
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S660
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S661
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S662
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S663
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S664
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S665
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S666
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S667
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S668
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S669
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S670
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S671
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S672
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S673
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S674
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S675
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S676
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S677
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S678
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S679
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S680
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S681
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S682
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S683
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S684
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S685
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S686
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S687
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S688
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S689
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S690
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S691
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S692
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S693
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S694
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S695
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S696
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S697
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S698
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S699
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S700
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S701
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S702
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S703
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S704
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S705
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S706
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S707
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S708
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S709
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S710
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S711
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S712
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S713
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S714
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S715
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S716
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S717
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S718
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S719
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S720
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S721
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S722
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S723
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S724
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S725
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S726
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S727
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S728
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S729
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S730
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S731
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S732
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S733
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S734
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S735
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S736
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S737
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S738
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S739
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S740
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S741
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S742
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S743
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S744
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S745
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S746
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S747
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S748
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S749
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S750
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S751
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S752
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S753
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S754
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S755
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S756
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S757
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S758
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S759
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S760
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S761
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S762
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S763
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S764
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S765
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S766
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S767
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S768
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S769
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S770
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S771
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S772
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S773
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S774
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S775
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S776
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S777
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S778
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S779
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S780
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S781
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S782
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S783
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S784
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S785
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S786
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S787
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S788
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S789
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S790
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S791
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S792
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S793
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S794
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S795
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S796
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S797
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S798
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S799
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S800
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S801
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S802
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S803
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S804
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S805
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S806
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S807
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S808
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S809
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S810
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S811
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S812
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S813
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S814
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S815
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S816
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S817
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S818
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S819
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S820
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S821
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S822
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S823
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S824
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S825
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S826
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S827
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S828
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S829
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S830
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S831
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S832
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S833
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S834
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S835
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S836
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S837
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S838
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S839
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S840
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S841
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S842
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S843
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S844
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S845
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S846
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S847
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S848
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S849
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S850
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S851
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S852
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S853
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S854
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S855
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S856
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S857
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S858
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S859
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S860
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S861
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S862
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S863
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S864
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S865
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S866
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S867
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S868
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S869
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S870
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S871
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S872
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S873
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S874
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S875
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S876
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S877
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S878
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S879
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S880
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S881
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S882
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S883
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S884
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S885
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S886
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S887
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S888
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S889
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S890
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S891
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S892
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S893
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S894
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S895
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S896
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S897
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S898
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S899
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S900
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S901
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S902
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S903
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S904
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S905
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S906
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S907
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S908
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S909
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S910
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S911
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S912
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S913
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S914
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S915
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S916
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S917
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S918
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S919
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S920
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S921
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S922
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S923
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S924
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S925
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S926
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S927
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S928
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S929
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S930
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S931
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S932
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S933
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S934
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S935
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S936
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S937
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S938
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S939
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S940
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S941
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S942
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S943
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S944
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S945
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S946
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S947
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S948
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S949
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S950
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S951
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S952
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S953
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S954
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S955
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S956
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S957
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S958
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S959
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S960
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S961
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S962
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S963
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S964
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S965
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S966
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S967
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S968
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S969
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S970
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S971
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S972
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S973
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S974
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S975
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S976
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S977
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S978
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S979
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S980
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S981
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S982
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S983
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S984
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S985
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S986
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S987
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S988
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S989
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S990
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S991
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S992
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S993
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S994
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S995
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S996
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S997
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S998
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S999
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1000
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1001
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1002
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1003
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1004
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1005
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1006
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1007
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1008
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1009
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1010
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1011
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1012
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1013
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1014
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1015
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1016
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1017
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1018
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1019
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1020
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1021
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1022
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1023
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1024
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1025
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1026
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1027
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1028
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1029
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1030
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1031
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1032
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1033
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1034
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1035
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1036
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1037
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1038
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1039
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1040
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1041
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1042
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1043
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1044
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1045
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1046
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1047
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1048
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1049
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1050
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1051
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1052
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1053
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1054
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1055
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1056
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1057
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1058
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1059
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1060
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1061
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1062
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1063
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1064
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1065
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1066
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1067
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1068
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1069
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1070
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1071
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1072
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1073
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1074
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1075
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1076
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1077
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1078
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1079
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1080
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1081
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1082
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1083
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1084
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1085
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1086
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1087
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1088
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1089
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1090
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1091
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1092
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1093
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1094
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1095
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1096
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1097
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1098
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1099
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1100
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1101
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1102
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1103
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1104
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1105
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1106
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1107
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1108
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1109
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1110
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1111
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1112
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1113
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1114
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1115
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1116
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1117
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1118
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1119
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1120
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1121
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1122
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1123
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1124
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1125
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1126
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1127
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1128
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1129
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1130
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1131
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1132
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1133
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1134
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1135
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1136
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1137
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1138
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1139
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1140
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1141
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1142
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1143
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1144
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1145
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1146
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1147
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1148
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1149
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1150
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1151
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1152
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1153
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1154
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1155
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1156
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1157
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1158
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1159
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1160
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1161
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1162
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1163
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1164
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1165
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1166
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1167
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1168
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1169
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1170
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1171
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1172
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1173
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1174
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1175
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1176
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1177
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1178
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1179
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1180
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1181
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1182
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1183
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1184
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1185
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1186
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1187
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1188
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1189
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1190
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1191
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1192
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1193
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1194
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1195
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1196
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1197
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1198
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1199
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1200
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1201
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1202
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1203
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1204
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1205
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1206
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1207
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1208
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1209
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1210
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1211
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1212
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1213
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1214
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1215
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1216
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1217
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1218
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1219
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1220
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1221
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1222
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1223
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1224
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1225
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1226
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1227
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1228
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1229
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1230
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1231
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1232
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1233
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1234
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1235
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1236
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1237
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1238
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1239
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1240
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1241
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1242
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1243
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1244
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1245
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1246
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1247
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1248
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1249
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1250
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1251
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1252
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1253
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1254
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1255
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1256
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1257
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1258
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1259
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1260
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1261
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1262
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1263
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1264
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1265
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1266
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1267
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1268
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1269
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1270
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1271
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1272
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1273
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1274
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1275
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1276
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1277
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1278
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1279
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1280
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1281
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1282
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1283
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1284
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1285
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1286
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1287
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1288
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1289
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1290
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1291
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1292
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1293
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1294
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1295
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1296
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1297
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1298
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1299
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1300
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1301
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1302
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1303
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1304
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1305
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1306
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1307
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1308
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1309
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1310
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1311
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1312
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1313
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1314
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1315
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1316
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1317
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1318
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1319
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1320
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1321
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1322
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1323
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1324
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1325
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1326
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1327
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1328
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1329
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1330
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1331
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1332
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1333
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1334
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1335
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1336
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1337
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1338
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1339
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1340
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1341
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1342
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1343
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1344
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1345
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1346
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1347
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1348
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1349
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1350
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1351
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1352
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1353
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1354
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1355
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1356
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1357
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1358
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1359
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1360
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1361
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1362
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1363
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1364
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1365
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1366
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1367
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1368
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1369
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1370
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1371
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1372
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1373
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1374
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1375
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1376
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1377
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1378
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1379
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1380
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1381
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1382
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_S1383
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_QhFEx
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_QhkOK
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhelev
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhx
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhy
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_QhGOK
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_QhG
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_QhbG
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_2
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_3
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_4
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_5
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_6
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_7
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_8
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_9
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_11
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_12
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_13
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_14
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_15
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_16
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_17
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_18
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_19
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_20
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_21
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_22
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_23
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_24
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_25
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_26
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_27
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_28
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_29
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_30
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_31
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_32
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_33
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_34
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_35
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_36
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_37
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_38
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_39
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_40
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_42
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_43
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_44
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_45
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_46
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_47
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_48
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_49
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_50
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_51
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_53
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_54
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_55
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_56
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_57
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_58
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_59
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_61
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_62
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_64
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_65
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_67
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_68
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_69
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_70
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_72
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_76
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_77
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_78
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_79
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_81
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_83
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_85
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_86
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_87
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_88
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_89
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_90
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_91
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_92
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_93
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_94
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_95
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_96
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_97
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_99
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_100
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_101
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_102
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_103
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_105
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_106
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_107
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_108
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_109
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_110
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_112
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_113
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_114
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_116
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_117
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_118
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_120
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_121
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_122
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_124
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_126
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_127
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_128
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_129
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_130
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_131
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_135
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_136
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_137
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_140
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_141
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_142
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_143
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_144
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_145
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_147
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_148
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_149
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_152
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_153
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_156
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_157
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_158
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_159
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_160
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_161
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_162
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_163
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_164
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_165
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_166
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_167
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_169
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_170
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_171
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_172
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_173
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_174
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_175
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_176
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_177
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_179
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_180
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_181
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T000_c38_Qhcut_tr_ch_183

/-!
# Piece-split canonical chart `c38` (`F = ['0', '0', '1']`, `J = []`) of triple `t000`

Deposit file: `pairs/26-24/slice_2.115246-2.25.json`
sha256: `77c0600007ac82b1707ed0cdbdef222746443bd3e18a19c9e7319dea5cebed09`

Generated by `gen_chart_fex.py` (all data read from Lean by `#eval`; nothing typed).
Grid 15x15x15, 134563 boxes.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false

namespace D4Packing.CasePairs.T2f.S2115.T000_c38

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

theorem hS_tr_ch_2 : ∀ p ∈ HS_tr_ch_2, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_2_0
    (hS_cons hsub_tr_ch_2_1
    (fun _ h => nomatch h))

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
    (hS_cons hsub_tr_ch_3_13
    (hS_cons hsub_tr_ch_3_14
    (fun _ h => nomatch h)))))))))))))))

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
    (hS_cons hsub_tr_ch_4_10
    (fun _ h => nomatch h)))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_5 : ∀ p ∈ HS_tr_ch_5, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_5_0
    (hS_cons hsub_tr_ch_5_1
    (hS_cons hsub_tr_ch_5_2
    (hS_cons hsub_tr_ch_5_3
    (hS_cons hsub_tr_ch_5_4
    (hS_cons hsub_tr_ch_5_5
    (hS_cons hsub_tr_ch_5_6
    (fun _ h => nomatch h)))))))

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
    (hS_cons hsub_tr_ch_6_14
    (hS_cons hsub_tr_ch_6_15
    (hS_cons hsub_tr_ch_6_16
    (fun _ h => nomatch h)))))))))))))))))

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
    (fun _ h => nomatch h)))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_8 : ∀ p ∈ HS_tr_ch_8, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_8_0
    (hS_cons hsub_tr_ch_8_1
    (hS_cons hsub_tr_ch_8_2
    (hS_cons hsub_tr_ch_8_3
    (hS_cons hsub_tr_ch_8_4
    (hS_cons hsub_tr_ch_8_5
    (hS_cons hsub_tr_ch_8_6
    (hS_cons hsub_tr_ch_8_7
    (hS_cons hsub_tr_ch_8_8
    (hS_cons hsub_tr_ch_8_9
    (hS_cons hsub_tr_ch_8_10
    (hS_cons hsub_tr_ch_8_11
    (fun _ h => nomatch h))))))))))))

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
    (hS_cons hsub_tr_ch_9_11
    (hS_cons hsub_tr_ch_9_12
    (hS_cons hsub_tr_ch_9_13
    (hS_cons hsub_tr_ch_9_14
    (hS_cons hsub_tr_ch_9_15
    (hS_cons hsub_tr_ch_9_16
    (hS_cons hsub_tr_ch_9_17
    (fun _ h => nomatch h))))))))))))))))))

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
    (fun _ h => nomatch h)))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_12 : ∀ p ∈ HS_tr_ch_12, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_12_0
    (hS_cons hsub_tr_ch_12_1
    (hS_cons hsub_tr_ch_12_2
    (fun _ h => nomatch h)))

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
    (fun _ h => nomatch h)))))))))))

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
    (fun _ h => nomatch h)))))))))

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
    (hS_cons hsub_tr_ch_16_3
    (hS_cons hsub_tr_ch_16_4
    (hS_cons hsub_tr_ch_16_5
    (hS_cons hsub_tr_ch_16_6
    (fun _ h => nomatch h)))))))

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
    (fun _ h => nomatch h))))))))))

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
    (fun _ h => nomatch h)))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_19 : ∀ p ∈ HS_tr_ch_19, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_19_0
    (hS_cons hsub_tr_ch_19_1
    (hS_cons hsub_tr_ch_19_2
    (hS_cons hsub_tr_ch_19_3
    (hS_cons hsub_tr_ch_19_4
    (hS_cons hsub_tr_ch_19_5
    (hS_cons hsub_tr_ch_19_6
    (hS_cons hsub_tr_ch_19_7
    (hS_cons hsub_tr_ch_19_8
    (hS_cons hsub_tr_ch_19_9
    (hS_cons hsub_tr_ch_19_10
    (hS_cons hsub_tr_ch_19_11
    (hS_cons hsub_tr_ch_19_12
    (fun _ h => nomatch h)))))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_20 : ∀ p ∈ HS_tr_ch_20, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_20_0
    (hS_cons hsub_tr_ch_20_1
    (hS_cons hsub_tr_ch_20_2
    (hS_cons hsub_tr_ch_20_3
    (hS_cons hsub_tr_ch_20_4
    (hS_cons hsub_tr_ch_20_5
    (hS_cons hsub_tr_ch_20_6
    (hS_cons hsub_tr_ch_20_7
    (hS_cons hsub_tr_ch_20_8
    (hS_cons hsub_tr_ch_20_9
    (hS_cons hsub_tr_ch_20_10
    (hS_cons hsub_tr_ch_20_11
    (fun _ h => nomatch h))))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_21 : ∀ p ∈ HS_tr_ch_21, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_21_0
    (hS_cons hsub_tr_ch_21_1
    (fun _ h => nomatch h))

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
    (hS_cons hsub_tr_ch_22_9
    (fun _ h => nomatch h))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_23 : ∀ p ∈ HS_tr_ch_23, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_23_0
    (hS_cons hsub_tr_ch_23_1
    (hS_cons hsub_tr_ch_23_2
    (hS_cons hsub_tr_ch_23_3
    (hS_cons hsub_tr_ch_23_4
    (hS_cons hsub_tr_ch_23_5
    (fun _ h => nomatch h))))))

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
    (hS_cons hsub_tr_ch_24_14
    (fun _ h => nomatch h)))))))))))))))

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
    (fun _ h => nomatch h)))))))))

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
    (fun _ h => nomatch h))))))))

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
    (hS_cons hsub_tr_ch_28_13
    (hS_cons hsub_tr_ch_28_14
    (hS_cons hsub_tr_ch_28_15
    (fun _ h => nomatch h))))))))))))))))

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
    (hS_cons hsub_tr_ch_29_10
    (hS_cons hsub_tr_ch_29_11
    (hS_cons hsub_tr_ch_29_12
    (fun _ h => nomatch h)))))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_30 : ∀ p ∈ HS_tr_ch_30, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_30_0
    (hS_cons hsub_tr_ch_30_1
    (hS_cons hsub_tr_ch_30_2
    (hS_cons hsub_tr_ch_30_3
    (fun _ h => nomatch h))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_31 : ∀ p ∈ HS_tr_ch_31, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_31_0
    (hS_cons hsub_tr_ch_31_1
    (hS_cons hsub_tr_ch_31_2
    (hS_cons hsub_tr_ch_31_3
    (hS_cons hsub_tr_ch_31_4
    (fun _ h => nomatch h)))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_32 : ∀ p ∈ HS_tr_ch_32, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_32_0
    (hS_cons hsub_tr_ch_32_1
    (hS_cons hsub_tr_ch_32_2
    (fun _ h => nomatch h)))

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

theorem hS_tr_ch_34 : ∀ p ∈ HS_tr_ch_34, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_34_0
    (hS_cons hsub_tr_ch_34_1
    (hS_cons hsub_tr_ch_34_2
    (hS_cons hsub_tr_ch_34_3
    (fun _ h => nomatch h))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_35 : ∀ p ∈ HS_tr_ch_35, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_35_0
    (hS_cons hsub_tr_ch_35_1
    (hS_cons hsub_tr_ch_35_2
    (hS_cons hsub_tr_ch_35_3
    (hS_cons hsub_tr_ch_35_4
    (hS_cons hsub_tr_ch_35_5
    (hS_cons hsub_tr_ch_35_6
    (hS_cons hsub_tr_ch_35_7
    (fun _ h => nomatch h))))))))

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
    (hS_cons hsub_tr_ch_36_14
    (hS_cons hsub_tr_ch_36_15
    (hS_cons hsub_tr_ch_36_16
    (fun _ h => nomatch h)))))))))))))))))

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
    (fun _ h => nomatch h))))))))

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
    (fun _ h => nomatch h)))))))))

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
    (fun _ h => nomatch h)))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_40 : ∀ p ∈ HS_tr_ch_40, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_40_0
    (hS_cons hsub_tr_ch_40_1
    (hS_cons hsub_tr_ch_40_2
    (hS_cons hsub_tr_ch_40_3
    (hS_cons hsub_tr_ch_40_4
    (hS_cons hsub_tr_ch_40_5
    (hS_cons hsub_tr_ch_40_6
    (hS_cons hsub_tr_ch_40_7
    (hS_cons hsub_tr_ch_40_8
    (hS_cons hsub_tr_ch_40_9
    (hS_cons hsub_tr_ch_40_10
    (hS_cons hsub_tr_ch_40_11
    (hS_cons hsub_tr_ch_40_12
    (hS_cons hsub_tr_ch_40_13
    (hS_cons hsub_tr_ch_40_14
    (hS_cons hsub_tr_ch_40_15
    (hS_cons hsub_tr_ch_40_16
    (hS_cons hsub_tr_ch_40_17
    (hS_cons hsub_tr_ch_40_18
    (fun _ h => nomatch h)))))))))))))))))))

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
    (fun _ h => nomatch h)))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_44 : ∀ p ∈ HS_tr_ch_44, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_44_0
    (hS_cons hsub_tr_ch_44_1
    (hS_cons hsub_tr_ch_44_2
    (fun _ h => nomatch h)))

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
    (fun _ h => nomatch h)))))))))))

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
    (hS_cons hsub_tr_ch_46_9
    (hS_cons hsub_tr_ch_46_10
    (hS_cons hsub_tr_ch_46_11
    (hS_cons hsub_tr_ch_46_12
    (hS_cons hsub_tr_ch_46_13
    (fun _ h => nomatch h))))))))))))))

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
    (fun _ h => nomatch h))))))))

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
    (fun _ h => nomatch h))))))))))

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
    (hS_cons hsub_tr_ch_49_9
    (hS_cons hsub_tr_ch_49_10
    (hS_cons hsub_tr_ch_49_11
    (fun _ h => nomatch h))))))))))))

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
    (hS_cons hsub_tr_ch_51_11
    (hS_cons hsub_tr_ch_51_12
    (hS_cons hsub_tr_ch_51_13
    (fun _ h => nomatch h))))))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_53 : ∀ p ∈ HS_tr_ch_53, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_53_0
    (hS_cons hsub_tr_ch_53_1
    (hS_cons hsub_tr_ch_53_2
    (hS_cons hsub_tr_ch_53_3
    (hS_cons hsub_tr_ch_53_4
    (hS_cons hsub_tr_ch_53_5
    (fun _ h => nomatch h))))))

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
    (fun _ h => nomatch h))))))))))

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
    (hS_cons hsub_tr_ch_55_12
    (hS_cons hsub_tr_ch_55_13
    (fun _ h => nomatch h))))))))))))))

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
    (fun _ h => nomatch h)))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_57 : ∀ p ∈ HS_tr_ch_57, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_57_0
    (hS_cons hsub_tr_ch_57_1
    (hS_cons hsub_tr_ch_57_2
    (hS_cons hsub_tr_ch_57_3
    (hS_cons hsub_tr_ch_57_4
    (hS_cons hsub_tr_ch_57_5
    (hS_cons hsub_tr_ch_57_6
    (hS_cons hsub_tr_ch_57_7
    (hS_cons hsub_tr_ch_57_8
    (hS_cons hsub_tr_ch_57_9
    (hS_cons hsub_tr_ch_57_10
    (hS_cons hsub_tr_ch_57_11
    (fun _ h => nomatch h))))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_58 : ∀ p ∈ HS_tr_ch_58, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_58_0
    (hS_cons hsub_tr_ch_58_1
    (hS_cons hsub_tr_ch_58_2
    (hS_cons hsub_tr_ch_58_3
    (hS_cons hsub_tr_ch_58_4
    (hS_cons hsub_tr_ch_58_5
    (hS_cons hsub_tr_ch_58_6
    (hS_cons hsub_tr_ch_58_7
    (hS_cons hsub_tr_ch_58_8
    (hS_cons hsub_tr_ch_58_9
    (hS_cons hsub_tr_ch_58_10
    (hS_cons hsub_tr_ch_58_11
    (hS_cons hsub_tr_ch_58_12
    (hS_cons hsub_tr_ch_58_13
    (hS_cons hsub_tr_ch_58_14
    (hS_cons hsub_tr_ch_58_15
    (fun _ h => nomatch h))))))))))))))))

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
    (fun _ h => nomatch h)))))))))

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
    (fun _ h => nomatch h)))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_62 : ∀ p ∈ HS_tr_ch_62, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_62_0
    (hS_cons hsub_tr_ch_62_1
    (hS_cons hsub_tr_ch_62_2
    (hS_cons hsub_tr_ch_62_3
    (fun _ h => nomatch h))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_64 : ∀ p ∈ HS_tr_ch_64, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_64_0
    (hS_cons hsub_tr_ch_64_1
    (hS_cons hsub_tr_ch_64_2
    (hS_cons hsub_tr_ch_64_3
    (hS_cons hsub_tr_ch_64_4
    (fun _ h => nomatch h)))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_65 : ∀ p ∈ HS_tr_ch_65, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_65_0
    (hS_cons hsub_tr_ch_65_1
    (hS_cons hsub_tr_ch_65_2
    (hS_cons hsub_tr_ch_65_3
    (hS_cons hsub_tr_ch_65_4
    (hS_cons hsub_tr_ch_65_5
    (hS_cons hsub_tr_ch_65_6
    (hS_cons hsub_tr_ch_65_7
    (hS_cons hsub_tr_ch_65_8
    (hS_cons hsub_tr_ch_65_9
    (hS_cons hsub_tr_ch_65_10
    (hS_cons hsub_tr_ch_65_11
    (hS_cons hsub_tr_ch_65_12
    (hS_cons hsub_tr_ch_65_13
    (fun _ h => nomatch h))))))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_67 : ∀ p ∈ HS_tr_ch_67, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_67_0
    (hS_cons hsub_tr_ch_67_1
    (hS_cons hsub_tr_ch_67_2
    (hS_cons hsub_tr_ch_67_3
    (hS_cons hsub_tr_ch_67_4
    (hS_cons hsub_tr_ch_67_5
    (hS_cons hsub_tr_ch_67_6
    (fun _ h => nomatch h)))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_68 : ∀ p ∈ HS_tr_ch_68, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_68_0
    (hS_cons hsub_tr_ch_68_1
    (hS_cons hsub_tr_ch_68_2
    (hS_cons hsub_tr_ch_68_3
    (hS_cons hsub_tr_ch_68_4
    (fun _ h => nomatch h)))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_69 : ∀ p ∈ HS_tr_ch_69, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_69_0
    (hS_cons hsub_tr_ch_69_1
    (hS_cons hsub_tr_ch_69_2
    (hS_cons hsub_tr_ch_69_3
    (hS_cons hsub_tr_ch_69_4
    (hS_cons hsub_tr_ch_69_5
    (hS_cons hsub_tr_ch_69_6
    (hS_cons hsub_tr_ch_69_7
    (hS_cons hsub_tr_ch_69_8
    (hS_cons hsub_tr_ch_69_9
    (hS_cons hsub_tr_ch_69_10
    (fun _ h => nomatch h)))))))))))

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
    (fun _ h => nomatch h)))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_72 : ∀ p ∈ HS_tr_ch_72, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_72_0
    (hS_cons hsub_tr_ch_72_1
    (hS_cons hsub_tr_ch_72_2
    (hS_cons hsub_tr_ch_72_3
    (hS_cons hsub_tr_ch_72_4
    (hS_cons hsub_tr_ch_72_5
    (hS_cons hsub_tr_ch_72_6
    (hS_cons hsub_tr_ch_72_7
    (hS_cons hsub_tr_ch_72_8
    (hS_cons hsub_tr_ch_72_9
    (hS_cons hsub_tr_ch_72_10
    (hS_cons hsub_tr_ch_72_11
    (fun _ h => nomatch h))))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_76 : ∀ p ∈ HS_tr_ch_76, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_76_0
    (hS_cons hsub_tr_ch_76_1
    (hS_cons hsub_tr_ch_76_2
    (hS_cons hsub_tr_ch_76_3
    (hS_cons hsub_tr_ch_76_4
    (hS_cons hsub_tr_ch_76_5
    (hS_cons hsub_tr_ch_76_6
    (hS_cons hsub_tr_ch_76_7
    (fun _ h => nomatch h))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_77 : ∀ p ∈ HS_tr_ch_77, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_77_0
    (hS_cons hsub_tr_ch_77_1
    (hS_cons hsub_tr_ch_77_2
    (hS_cons hsub_tr_ch_77_3
    (hS_cons hsub_tr_ch_77_4
    (hS_cons hsub_tr_ch_77_5
    (fun _ h => nomatch h))))))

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
    (hS_cons hsub_tr_ch_79_3
    (hS_cons hsub_tr_ch_79_4
    (hS_cons hsub_tr_ch_79_5
    (hS_cons hsub_tr_ch_79_6
    (hS_cons hsub_tr_ch_79_7
    (hS_cons hsub_tr_ch_79_8
    (hS_cons hsub_tr_ch_79_9
    (hS_cons hsub_tr_ch_79_10
    (hS_cons hsub_tr_ch_79_11
    (fun _ h => nomatch h))))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_81 : ∀ p ∈ HS_tr_ch_81, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_81_0
    (hS_cons hsub_tr_ch_81_1
    (hS_cons hsub_tr_ch_81_2
    (hS_cons hsub_tr_ch_81_3
    (hS_cons hsub_tr_ch_81_4
    (hS_cons hsub_tr_ch_81_5
    (hS_cons hsub_tr_ch_81_6
    (hS_cons hsub_tr_ch_81_7
    (hS_cons hsub_tr_ch_81_8
    (hS_cons hsub_tr_ch_81_9
    (hS_cons hsub_tr_ch_81_10
    (fun _ h => nomatch h)))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_83 : ∀ p ∈ HS_tr_ch_83, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_83_0
    (hS_cons hsub_tr_ch_83_1
    (hS_cons hsub_tr_ch_83_2
    (hS_cons hsub_tr_ch_83_3
    (hS_cons hsub_tr_ch_83_4
    (fun _ h => nomatch h)))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_85 : ∀ p ∈ HS_tr_ch_85, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_85_0
    (hS_cons hsub_tr_ch_85_1
    (hS_cons hsub_tr_ch_85_2
    (hS_cons hsub_tr_ch_85_3
    (hS_cons hsub_tr_ch_85_4
    (hS_cons hsub_tr_ch_85_5
    (fun _ h => nomatch h))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_86 : ∀ p ∈ HS_tr_ch_86, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_86_0
    (hS_cons hsub_tr_ch_86_1
    (hS_cons hsub_tr_ch_86_2
    (hS_cons hsub_tr_ch_86_3
    (hS_cons hsub_tr_ch_86_4
    (hS_cons hsub_tr_ch_86_5
    (hS_cons hsub_tr_ch_86_6
    (hS_cons hsub_tr_ch_86_7
    (fun _ h => nomatch h))))))))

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
    (hS_cons hsub_tr_ch_87_8
    (hS_cons hsub_tr_ch_87_9
    (hS_cons hsub_tr_ch_87_10
    (fun _ h => nomatch h)))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_88 : ∀ p ∈ HS_tr_ch_88, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_88_0
    (hS_cons hsub_tr_ch_88_1
    (hS_cons hsub_tr_ch_88_2
    (hS_cons hsub_tr_ch_88_3
    (hS_cons hsub_tr_ch_88_4
    (hS_cons hsub_tr_ch_88_5
    (fun _ h => nomatch h))))))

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
    (fun _ h => nomatch h))))))))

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
    (hS_cons hsub_tr_ch_90_9
    (hS_cons hsub_tr_ch_90_10
    (fun _ h => nomatch h)))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_91 : ∀ p ∈ HS_tr_ch_91, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_91_0
    (hS_cons hsub_tr_ch_91_1
    (hS_cons hsub_tr_ch_91_2
    (hS_cons hsub_tr_ch_91_3
    (hS_cons hsub_tr_ch_91_4
    (hS_cons hsub_tr_ch_91_5
    (hS_cons hsub_tr_ch_91_6
    (hS_cons hsub_tr_ch_91_7
    (hS_cons hsub_tr_ch_91_8
    (hS_cons hsub_tr_ch_91_9
    (hS_cons hsub_tr_ch_91_10
    (hS_cons hsub_tr_ch_91_11
    (hS_cons hsub_tr_ch_91_12
    (hS_cons hsub_tr_ch_91_13
    (fun _ h => nomatch h))))))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_92 : ∀ p ∈ HS_tr_ch_92, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_92_0
    (hS_cons hsub_tr_ch_92_1
    (hS_cons hsub_tr_ch_92_2
    (hS_cons hsub_tr_ch_92_3
    (hS_cons hsub_tr_ch_92_4
    (hS_cons hsub_tr_ch_92_5
    (hS_cons hsub_tr_ch_92_6
    (hS_cons hsub_tr_ch_92_7
    (hS_cons hsub_tr_ch_92_8
    (hS_cons hsub_tr_ch_92_9
    (hS_cons hsub_tr_ch_92_10
    (hS_cons hsub_tr_ch_92_11
    (hS_cons hsub_tr_ch_92_12
    (fun _ h => nomatch h)))))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_93 : ∀ p ∈ HS_tr_ch_93, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_93_0
    (hS_cons hsub_tr_ch_93_1
    (fun _ h => nomatch h))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_94 : ∀ p ∈ HS_tr_ch_94, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_94_0
    (hS_cons hsub_tr_ch_94_1
    (hS_cons hsub_tr_ch_94_2
    (hS_cons hsub_tr_ch_94_3
    (hS_cons hsub_tr_ch_94_4
    (hS_cons hsub_tr_ch_94_5
    (hS_cons hsub_tr_ch_94_6
    (hS_cons hsub_tr_ch_94_7
    (hS_cons hsub_tr_ch_94_8
    (hS_cons hsub_tr_ch_94_9
    (hS_cons hsub_tr_ch_94_10
    (hS_cons hsub_tr_ch_94_11
    (hS_cons hsub_tr_ch_94_12
    (fun _ h => nomatch h)))))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_95 : ∀ p ∈ HS_tr_ch_95, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_95_0
    (hS_cons hsub_tr_ch_95_1
    (hS_cons hsub_tr_ch_95_2
    (hS_cons hsub_tr_ch_95_3
    (fun _ h => nomatch h))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_96 : ∀ p ∈ HS_tr_ch_96, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_96_0
    (hS_cons hsub_tr_ch_96_1
    (hS_cons hsub_tr_ch_96_2
    (hS_cons hsub_tr_ch_96_3
    (hS_cons hsub_tr_ch_96_4
    (hS_cons hsub_tr_ch_96_5
    (hS_cons hsub_tr_ch_96_6
    (hS_cons hsub_tr_ch_96_7
    (hS_cons hsub_tr_ch_96_8
    (hS_cons hsub_tr_ch_96_9
    (hS_cons hsub_tr_ch_96_10
    (hS_cons hsub_tr_ch_96_11
    (hS_cons hsub_tr_ch_96_12
    (fun _ h => nomatch h)))))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_97 : ∀ p ∈ HS_tr_ch_97, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_97_0
    (hS_cons hsub_tr_ch_97_1
    (fun _ h => nomatch h))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_99 : ∀ p ∈ HS_tr_ch_99, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_99_0
    (hS_cons hsub_tr_ch_99_1
    (hS_cons hsub_tr_ch_99_2
    (hS_cons hsub_tr_ch_99_3
    (hS_cons hsub_tr_ch_99_4
    (hS_cons hsub_tr_ch_99_5
    (fun _ h => nomatch h))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_100 : ∀ p ∈ HS_tr_ch_100, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_100_0
    (hS_cons hsub_tr_ch_100_1
    (hS_cons hsub_tr_ch_100_2
    (hS_cons hsub_tr_ch_100_3
    (hS_cons hsub_tr_ch_100_4
    (hS_cons hsub_tr_ch_100_5
    (hS_cons hsub_tr_ch_100_6
    (hS_cons hsub_tr_ch_100_7
    (fun _ h => nomatch h))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_101 : ∀ p ∈ HS_tr_ch_101, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_101_0
    (hS_cons hsub_tr_ch_101_1
    (hS_cons hsub_tr_ch_101_2
    (hS_cons hsub_tr_ch_101_3
    (hS_cons hsub_tr_ch_101_4
    (hS_cons hsub_tr_ch_101_5
    (hS_cons hsub_tr_ch_101_6
    (hS_cons hsub_tr_ch_101_7
    (hS_cons hsub_tr_ch_101_8
    (fun _ h => nomatch h)))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_102 : ∀ p ∈ HS_tr_ch_102, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_102_0
    (hS_cons hsub_tr_ch_102_1
    (hS_cons hsub_tr_ch_102_2
    (hS_cons hsub_tr_ch_102_3
    (fun _ h => nomatch h))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_103 : ∀ p ∈ HS_tr_ch_103, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_103_0
    (hS_cons hsub_tr_ch_103_1
    (hS_cons hsub_tr_ch_103_2
    (hS_cons hsub_tr_ch_103_3
    (fun _ h => nomatch h))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_105 : ∀ p ∈ HS_tr_ch_105, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_105_0
    (hS_cons hsub_tr_ch_105_1
    (hS_cons hsub_tr_ch_105_2
    (hS_cons hsub_tr_ch_105_3
    (hS_cons hsub_tr_ch_105_4
    (hS_cons hsub_tr_ch_105_5
    (hS_cons hsub_tr_ch_105_6
    (hS_cons hsub_tr_ch_105_7
    (hS_cons hsub_tr_ch_105_8
    (hS_cons hsub_tr_ch_105_9
    (hS_cons hsub_tr_ch_105_10
    (hS_cons hsub_tr_ch_105_11
    (hS_cons hsub_tr_ch_105_12
    (hS_cons hsub_tr_ch_105_13
    (fun _ h => nomatch h))))))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_106 : ∀ p ∈ HS_tr_ch_106, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_106_0
    (hS_cons hsub_tr_ch_106_1
    (hS_cons hsub_tr_ch_106_2
    (hS_cons hsub_tr_ch_106_3
    (fun _ h => nomatch h))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_107 : ∀ p ∈ HS_tr_ch_107, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_107_0
    (hS_cons hsub_tr_ch_107_1
    (hS_cons hsub_tr_ch_107_2
    (hS_cons hsub_tr_ch_107_3
    (hS_cons hsub_tr_ch_107_4
    (fun _ h => nomatch h)))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_108 : ∀ p ∈ HS_tr_ch_108, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_108_0
    (hS_cons hsub_tr_ch_108_1
    (hS_cons hsub_tr_ch_108_2
    (hS_cons hsub_tr_ch_108_3
    (hS_cons hsub_tr_ch_108_4
    (hS_cons hsub_tr_ch_108_5
    (hS_cons hsub_tr_ch_108_6
    (hS_cons hsub_tr_ch_108_7
    (hS_cons hsub_tr_ch_108_8
    (hS_cons hsub_tr_ch_108_9
    (hS_cons hsub_tr_ch_108_10
    (hS_cons hsub_tr_ch_108_11
    (hS_cons hsub_tr_ch_108_12
    (hS_cons hsub_tr_ch_108_13
    (hS_cons hsub_tr_ch_108_14
    (fun _ h => nomatch h)))))))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_109 : ∀ p ∈ HS_tr_ch_109, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_109_0
    (hS_cons hsub_tr_ch_109_1
    (hS_cons hsub_tr_ch_109_2
    (hS_cons hsub_tr_ch_109_3
    (hS_cons hsub_tr_ch_109_4
    (hS_cons hsub_tr_ch_109_5
    (hS_cons hsub_tr_ch_109_6
    (hS_cons hsub_tr_ch_109_7
    (hS_cons hsub_tr_ch_109_8
    (hS_cons hsub_tr_ch_109_9
    (hS_cons hsub_tr_ch_109_10
    (hS_cons hsub_tr_ch_109_11
    (hS_cons hsub_tr_ch_109_12
    (hS_cons hsub_tr_ch_109_13
    (hS_cons hsub_tr_ch_109_14
    (hS_cons hsub_tr_ch_109_15
    (fun _ h => nomatch h))))))))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_110 : ∀ p ∈ HS_tr_ch_110, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_110_0
    (hS_cons hsub_tr_ch_110_1
    (hS_cons hsub_tr_ch_110_2
    (fun _ h => nomatch h)))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_112 : ∀ p ∈ HS_tr_ch_112, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_112_0
    (hS_cons hsub_tr_ch_112_1
    (hS_cons hsub_tr_ch_112_2
    (hS_cons hsub_tr_ch_112_3
    (hS_cons hsub_tr_ch_112_4
    (hS_cons hsub_tr_ch_112_5
    (hS_cons hsub_tr_ch_112_6
    (hS_cons hsub_tr_ch_112_7
    (hS_cons hsub_tr_ch_112_8
    (hS_cons hsub_tr_ch_112_9
    (hS_cons hsub_tr_ch_112_10
    (hS_cons hsub_tr_ch_112_11
    (fun _ h => nomatch h))))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_113 : ∀ p ∈ HS_tr_ch_113, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_113_0
    (hS_cons hsub_tr_ch_113_1
    (hS_cons hsub_tr_ch_113_2
    (hS_cons hsub_tr_ch_113_3
    (hS_cons hsub_tr_ch_113_4
    (hS_cons hsub_tr_ch_113_5
    (hS_cons hsub_tr_ch_113_6
    (hS_cons hsub_tr_ch_113_7
    (hS_cons hsub_tr_ch_113_8
    (fun _ h => nomatch h)))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_114 : ∀ p ∈ HS_tr_ch_114, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_114_0
    (hS_cons hsub_tr_ch_114_1
    (hS_cons hsub_tr_ch_114_2
    (hS_cons hsub_tr_ch_114_3
    (fun _ h => nomatch h))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_116 : ∀ p ∈ HS_tr_ch_116, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_116_0
    (hS_cons hsub_tr_ch_116_1
    (hS_cons hsub_tr_ch_116_2
    (hS_cons hsub_tr_ch_116_3
    (hS_cons hsub_tr_ch_116_4
    (hS_cons hsub_tr_ch_116_5
    (hS_cons hsub_tr_ch_116_6
    (hS_cons hsub_tr_ch_116_7
    (hS_cons hsub_tr_ch_116_8
    (hS_cons hsub_tr_ch_116_9
    (hS_cons hsub_tr_ch_116_10
    (hS_cons hsub_tr_ch_116_11
    (hS_cons hsub_tr_ch_116_12
    (hS_cons hsub_tr_ch_116_13
    (fun _ h => nomatch h))))))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_117 : ∀ p ∈ HS_tr_ch_117, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_117_0
    (hS_cons hsub_tr_ch_117_1
    (hS_cons hsub_tr_ch_117_2
    (hS_cons hsub_tr_ch_117_3
    (hS_cons hsub_tr_ch_117_4
    (hS_cons hsub_tr_ch_117_5
    (fun _ h => nomatch h))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_118 : ∀ p ∈ HS_tr_ch_118, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_118_0
    (hS_cons hsub_tr_ch_118_1
    (hS_cons hsub_tr_ch_118_2
    (hS_cons hsub_tr_ch_118_3
    (hS_cons hsub_tr_ch_118_4
    (hS_cons hsub_tr_ch_118_5
    (fun _ h => nomatch h))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_120 : ∀ p ∈ HS_tr_ch_120, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_120_0
    (hS_cons hsub_tr_ch_120_1
    (hS_cons hsub_tr_ch_120_2
    (hS_cons hsub_tr_ch_120_3
    (hS_cons hsub_tr_ch_120_4
    (hS_cons hsub_tr_ch_120_5
    (hS_cons hsub_tr_ch_120_6
    (hS_cons hsub_tr_ch_120_7
    (hS_cons hsub_tr_ch_120_8
    (fun _ h => nomatch h)))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_121 : ∀ p ∈ HS_tr_ch_121, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_121_0
    (hS_cons hsub_tr_ch_121_1
    (hS_cons hsub_tr_ch_121_2
    (hS_cons hsub_tr_ch_121_3
    (hS_cons hsub_tr_ch_121_4
    (hS_cons hsub_tr_ch_121_5
    (hS_cons hsub_tr_ch_121_6
    (hS_cons hsub_tr_ch_121_7
    (fun _ h => nomatch h))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_122 : ∀ p ∈ HS_tr_ch_122, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_122_0
    (fun _ h => nomatch h)

set_option maxHeartbeats 0 in

theorem hS_tr_ch_124 : ∀ p ∈ HS_tr_ch_124, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_124_0
    (hS_cons hsub_tr_ch_124_1
    (hS_cons hsub_tr_ch_124_2
    (hS_cons hsub_tr_ch_124_3
    (fun _ h => nomatch h))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_126 : ∀ p ∈ HS_tr_ch_126, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_126_0
    (hS_cons hsub_tr_ch_126_1
    (hS_cons hsub_tr_ch_126_2
    (hS_cons hsub_tr_ch_126_3
    (hS_cons hsub_tr_ch_126_4
    (hS_cons hsub_tr_ch_126_5
    (hS_cons hsub_tr_ch_126_6
    (hS_cons hsub_tr_ch_126_7
    (hS_cons hsub_tr_ch_126_8
    (hS_cons hsub_tr_ch_126_9
    (hS_cons hsub_tr_ch_126_10
    (hS_cons hsub_tr_ch_126_11
    (hS_cons hsub_tr_ch_126_12
    (hS_cons hsub_tr_ch_126_13
    (fun _ h => nomatch h))))))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_127 : ∀ p ∈ HS_tr_ch_127, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_127_0
    (hS_cons hsub_tr_ch_127_1
    (fun _ h => nomatch h))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_128 : ∀ p ∈ HS_tr_ch_128, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_128_0
    (hS_cons hsub_tr_ch_128_1
    (hS_cons hsub_tr_ch_128_2
    (hS_cons hsub_tr_ch_128_3
    (hS_cons hsub_tr_ch_128_4
    (hS_cons hsub_tr_ch_128_5
    (hS_cons hsub_tr_ch_128_6
    (hS_cons hsub_tr_ch_128_7
    (hS_cons hsub_tr_ch_128_8
    (hS_cons hsub_tr_ch_128_9
    (hS_cons hsub_tr_ch_128_10
    (hS_cons hsub_tr_ch_128_11
    (hS_cons hsub_tr_ch_128_12
    (hS_cons hsub_tr_ch_128_13
    (hS_cons hsub_tr_ch_128_14
    (hS_cons hsub_tr_ch_128_15
    (fun _ h => nomatch h))))))))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_129 : ∀ p ∈ HS_tr_ch_129, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_129_0
    (hS_cons hsub_tr_ch_129_1
    (hS_cons hsub_tr_ch_129_2
    (hS_cons hsub_tr_ch_129_3
    (hS_cons hsub_tr_ch_129_4
    (hS_cons hsub_tr_ch_129_5
    (hS_cons hsub_tr_ch_129_6
    (hS_cons hsub_tr_ch_129_7
    (hS_cons hsub_tr_ch_129_8
    (hS_cons hsub_tr_ch_129_9
    (hS_cons hsub_tr_ch_129_10
    (hS_cons hsub_tr_ch_129_11
    (fun _ h => nomatch h))))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_130 : ∀ p ∈ HS_tr_ch_130, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_130_0
    (hS_cons hsub_tr_ch_130_1
    (hS_cons hsub_tr_ch_130_2
    (fun _ h => nomatch h)))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_131 : ∀ p ∈ HS_tr_ch_131, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_131_0
    (hS_cons hsub_tr_ch_131_1
    (hS_cons hsub_tr_ch_131_2
    (hS_cons hsub_tr_ch_131_3
    (hS_cons hsub_tr_ch_131_4
    (hS_cons hsub_tr_ch_131_5
    (hS_cons hsub_tr_ch_131_6
    (hS_cons hsub_tr_ch_131_7
    (fun _ h => nomatch h))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_135 : ∀ p ∈ HS_tr_ch_135, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_135_0
    (hS_cons hsub_tr_ch_135_1
    (hS_cons hsub_tr_ch_135_2
    (hS_cons hsub_tr_ch_135_3
    (hS_cons hsub_tr_ch_135_4
    (hS_cons hsub_tr_ch_135_5
    (hS_cons hsub_tr_ch_135_6
    (hS_cons hsub_tr_ch_135_7
    (hS_cons hsub_tr_ch_135_8
    (hS_cons hsub_tr_ch_135_9
    (fun _ h => nomatch h))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_136 : ∀ p ∈ HS_tr_ch_136, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_136_0
    (hS_cons hsub_tr_ch_136_1
    (hS_cons hsub_tr_ch_136_2
    (hS_cons hsub_tr_ch_136_3
    (hS_cons hsub_tr_ch_136_4
    (hS_cons hsub_tr_ch_136_5
    (hS_cons hsub_tr_ch_136_6
    (hS_cons hsub_tr_ch_136_7
    (hS_cons hsub_tr_ch_136_8
    (hS_cons hsub_tr_ch_136_9
    (fun _ h => nomatch h))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_137 : ∀ p ∈ HS_tr_ch_137, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_137_0
    (fun _ h => nomatch h)

set_option maxHeartbeats 0 in

theorem hS_tr_ch_140 : ∀ p ∈ HS_tr_ch_140, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_140_0
    (hS_cons hsub_tr_ch_140_1
    (hS_cons hsub_tr_ch_140_2
    (hS_cons hsub_tr_ch_140_3
    (fun _ h => nomatch h))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_141 : ∀ p ∈ HS_tr_ch_141, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_141_0
    (hS_cons hsub_tr_ch_141_1
    (hS_cons hsub_tr_ch_141_2
    (hS_cons hsub_tr_ch_141_3
    (hS_cons hsub_tr_ch_141_4
    (hS_cons hsub_tr_ch_141_5
    (hS_cons hsub_tr_ch_141_6
    (hS_cons hsub_tr_ch_141_7
    (fun _ h => nomatch h))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_142 : ∀ p ∈ HS_tr_ch_142, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_142_0
    (hS_cons hsub_tr_ch_142_1
    (hS_cons hsub_tr_ch_142_2
    (hS_cons hsub_tr_ch_142_3
    (hS_cons hsub_tr_ch_142_4
    (hS_cons hsub_tr_ch_142_5
    (hS_cons hsub_tr_ch_142_6
    (hS_cons hsub_tr_ch_142_7
    (hS_cons hsub_tr_ch_142_8
    (fun _ h => nomatch h)))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_143 : ∀ p ∈ HS_tr_ch_143, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_143_0
    (hS_cons hsub_tr_ch_143_1
    (hS_cons hsub_tr_ch_143_2
    (hS_cons hsub_tr_ch_143_3
    (fun _ h => nomatch h))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_144 : ∀ p ∈ HS_tr_ch_144, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_144_0
    (hS_cons hsub_tr_ch_144_1
    (hS_cons hsub_tr_ch_144_2
    (hS_cons hsub_tr_ch_144_3
    (hS_cons hsub_tr_ch_144_4
    (fun _ h => nomatch h)))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_145 : ∀ p ∈ HS_tr_ch_145, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_145_0
    (hS_cons hsub_tr_ch_145_1
    (hS_cons hsub_tr_ch_145_2
    (hS_cons hsub_tr_ch_145_3
    (hS_cons hsub_tr_ch_145_4
    (hS_cons hsub_tr_ch_145_5
    (hS_cons hsub_tr_ch_145_6
    (hS_cons hsub_tr_ch_145_7
    (hS_cons hsub_tr_ch_145_8
    (hS_cons hsub_tr_ch_145_9
    (hS_cons hsub_tr_ch_145_10
    (fun _ h => nomatch h)))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_147 : ∀ p ∈ HS_tr_ch_147, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_147_0
    (hS_cons hsub_tr_ch_147_1
    (hS_cons hsub_tr_ch_147_2
    (hS_cons hsub_tr_ch_147_3
    (hS_cons hsub_tr_ch_147_4
    (hS_cons hsub_tr_ch_147_5
    (hS_cons hsub_tr_ch_147_6
    (hS_cons hsub_tr_ch_147_7
    (hS_cons hsub_tr_ch_147_8
    (hS_cons hsub_tr_ch_147_9
    (hS_cons hsub_tr_ch_147_10
    (hS_cons hsub_tr_ch_147_11
    (hS_cons hsub_tr_ch_147_12
    (hS_cons hsub_tr_ch_147_13
    (hS_cons hsub_tr_ch_147_14
    (hS_cons hsub_tr_ch_147_15
    (hS_cons hsub_tr_ch_147_16
    (fun _ h => nomatch h)))))))))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_148 : ∀ p ∈ HS_tr_ch_148, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_148_0
    (hS_cons hsub_tr_ch_148_1
    (hS_cons hsub_tr_ch_148_2
    (hS_cons hsub_tr_ch_148_3
    (hS_cons hsub_tr_ch_148_4
    (hS_cons hsub_tr_ch_148_5
    (hS_cons hsub_tr_ch_148_6
    (hS_cons hsub_tr_ch_148_7
    (hS_cons hsub_tr_ch_148_8
    (hS_cons hsub_tr_ch_148_9
    (fun _ h => nomatch h))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_149 : ∀ p ∈ HS_tr_ch_149, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_149_0
    (hS_cons hsub_tr_ch_149_1
    (hS_cons hsub_tr_ch_149_2
    (fun _ h => nomatch h)))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_152 : ∀ p ∈ HS_tr_ch_152, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_152_0
    (hS_cons hsub_tr_ch_152_1
    (hS_cons hsub_tr_ch_152_2
    (hS_cons hsub_tr_ch_152_3
    (hS_cons hsub_tr_ch_152_4
    (hS_cons hsub_tr_ch_152_5
    (hS_cons hsub_tr_ch_152_6
    (hS_cons hsub_tr_ch_152_7
    (hS_cons hsub_tr_ch_152_8
    (hS_cons hsub_tr_ch_152_9
    (fun _ h => nomatch h))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_153 : ∀ p ∈ HS_tr_ch_153, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_153_0
    (hS_cons hsub_tr_ch_153_1
    (hS_cons hsub_tr_ch_153_2
    (hS_cons hsub_tr_ch_153_3
    (hS_cons hsub_tr_ch_153_4
    (hS_cons hsub_tr_ch_153_5
    (hS_cons hsub_tr_ch_153_6
    (hS_cons hsub_tr_ch_153_7
    (hS_cons hsub_tr_ch_153_8
    (hS_cons hsub_tr_ch_153_9
    (hS_cons hsub_tr_ch_153_10
    (fun _ h => nomatch h)))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_156 : ∀ p ∈ HS_tr_ch_156, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_156_0
    (hS_cons hsub_tr_ch_156_1
    (hS_cons hsub_tr_ch_156_2
    (hS_cons hsub_tr_ch_156_3
    (hS_cons hsub_tr_ch_156_4
    (hS_cons hsub_tr_ch_156_5
    (hS_cons hsub_tr_ch_156_6
    (hS_cons hsub_tr_ch_156_7
    (fun _ h => nomatch h))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_157 : ∀ p ∈ HS_tr_ch_157, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_157_0
    (hS_cons hsub_tr_ch_157_1
    (hS_cons hsub_tr_ch_157_2
    (hS_cons hsub_tr_ch_157_3
    (hS_cons hsub_tr_ch_157_4
    (hS_cons hsub_tr_ch_157_5
    (hS_cons hsub_tr_ch_157_6
    (hS_cons hsub_tr_ch_157_7
    (hS_cons hsub_tr_ch_157_8
    (hS_cons hsub_tr_ch_157_9
    (hS_cons hsub_tr_ch_157_10
    (fun _ h => nomatch h)))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_158 : ∀ p ∈ HS_tr_ch_158, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_158_0
    (hS_cons hsub_tr_ch_158_1
    (hS_cons hsub_tr_ch_158_2
    (hS_cons hsub_tr_ch_158_3
    (hS_cons hsub_tr_ch_158_4
    (hS_cons hsub_tr_ch_158_5
    (hS_cons hsub_tr_ch_158_6
    (hS_cons hsub_tr_ch_158_7
    (hS_cons hsub_tr_ch_158_8
    (hS_cons hsub_tr_ch_158_9
    (fun _ h => nomatch h))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_159 : ∀ p ∈ HS_tr_ch_159, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_159_0
    (hS_cons hsub_tr_ch_159_1
    (hS_cons hsub_tr_ch_159_2
    (hS_cons hsub_tr_ch_159_3
    (hS_cons hsub_tr_ch_159_4
    (hS_cons hsub_tr_ch_159_5
    (hS_cons hsub_tr_ch_159_6
    (hS_cons hsub_tr_ch_159_7
    (hS_cons hsub_tr_ch_159_8
    (hS_cons hsub_tr_ch_159_9
    (hS_cons hsub_tr_ch_159_10
    (hS_cons hsub_tr_ch_159_11
    (hS_cons hsub_tr_ch_159_12
    (hS_cons hsub_tr_ch_159_13
    (fun _ h => nomatch h))))))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_160 : ∀ p ∈ HS_tr_ch_160, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_160_0
    (hS_cons hsub_tr_ch_160_1
    (hS_cons hsub_tr_ch_160_2
    (hS_cons hsub_tr_ch_160_3
    (fun _ h => nomatch h))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_161 : ∀ p ∈ HS_tr_ch_161, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_161_0
    (hS_cons hsub_tr_ch_161_1
    (hS_cons hsub_tr_ch_161_2
    (hS_cons hsub_tr_ch_161_3
    (hS_cons hsub_tr_ch_161_4
    (hS_cons hsub_tr_ch_161_5
    (hS_cons hsub_tr_ch_161_6
    (hS_cons hsub_tr_ch_161_7
    (hS_cons hsub_tr_ch_161_8
    (hS_cons hsub_tr_ch_161_9
    (hS_cons hsub_tr_ch_161_10
    (hS_cons hsub_tr_ch_161_11
    (hS_cons hsub_tr_ch_161_12
    (hS_cons hsub_tr_ch_161_13
    (fun _ h => nomatch h))))))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_162 : ∀ p ∈ HS_tr_ch_162, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_162_0
    (hS_cons hsub_tr_ch_162_1
    (hS_cons hsub_tr_ch_162_2
    (hS_cons hsub_tr_ch_162_3
    (fun _ h => nomatch h))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_163 : ∀ p ∈ HS_tr_ch_163, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_163_0
    (hS_cons hsub_tr_ch_163_1
    (hS_cons hsub_tr_ch_163_2
    (hS_cons hsub_tr_ch_163_3
    (hS_cons hsub_tr_ch_163_4
    (hS_cons hsub_tr_ch_163_5
    (hS_cons hsub_tr_ch_163_6
    (hS_cons hsub_tr_ch_163_7
    (hS_cons hsub_tr_ch_163_8
    (hS_cons hsub_tr_ch_163_9
    (hS_cons hsub_tr_ch_163_10
    (hS_cons hsub_tr_ch_163_11
    (hS_cons hsub_tr_ch_163_12
    (hS_cons hsub_tr_ch_163_13
    (hS_cons hsub_tr_ch_163_14
    (hS_cons hsub_tr_ch_163_15
    (fun _ h => nomatch h))))))))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_164 : ∀ p ∈ HS_tr_ch_164, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_164_0
    (hS_cons hsub_tr_ch_164_1
    (hS_cons hsub_tr_ch_164_2
    (hS_cons hsub_tr_ch_164_3
    (hS_cons hsub_tr_ch_164_4
    (hS_cons hsub_tr_ch_164_5
    (hS_cons hsub_tr_ch_164_6
    (hS_cons hsub_tr_ch_164_7
    (hS_cons hsub_tr_ch_164_8
    (hS_cons hsub_tr_ch_164_9
    (hS_cons hsub_tr_ch_164_10
    (fun _ h => nomatch h)))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_165 : ∀ p ∈ HS_tr_ch_165, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_165_0
    (hS_cons hsub_tr_ch_165_1
    (hS_cons hsub_tr_ch_165_2
    (hS_cons hsub_tr_ch_165_3
    (hS_cons hsub_tr_ch_165_4
    (hS_cons hsub_tr_ch_165_5
    (hS_cons hsub_tr_ch_165_6
    (hS_cons hsub_tr_ch_165_7
    (hS_cons hsub_tr_ch_165_8
    (hS_cons hsub_tr_ch_165_9
    (fun _ h => nomatch h))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_166 : ∀ p ∈ HS_tr_ch_166, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_166_0
    (hS_cons hsub_tr_ch_166_1
    (hS_cons hsub_tr_ch_166_2
    (hS_cons hsub_tr_ch_166_3
    (hS_cons hsub_tr_ch_166_4
    (hS_cons hsub_tr_ch_166_5
    (hS_cons hsub_tr_ch_166_6
    (fun _ h => nomatch h)))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_167 : ∀ p ∈ HS_tr_ch_167, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_167_0
    (hS_cons hsub_tr_ch_167_1
    (hS_cons hsub_tr_ch_167_2
    (hS_cons hsub_tr_ch_167_3
    (hS_cons hsub_tr_ch_167_4
    (hS_cons hsub_tr_ch_167_5
    (hS_cons hsub_tr_ch_167_6
    (fun _ h => nomatch h)))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_169 : ∀ p ∈ HS_tr_ch_169, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_169_0
    (hS_cons hsub_tr_ch_169_1
    (hS_cons hsub_tr_ch_169_2
    (hS_cons hsub_tr_ch_169_3
    (fun _ h => nomatch h))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_170 : ∀ p ∈ HS_tr_ch_170, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_170_0
    (hS_cons hsub_tr_ch_170_1
    (hS_cons hsub_tr_ch_170_2
    (hS_cons hsub_tr_ch_170_3
    (fun _ h => nomatch h))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_171 : ∀ p ∈ HS_tr_ch_171, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_171_0
    (fun _ h => nomatch h)

set_option maxHeartbeats 0 in

theorem hS_tr_ch_172 : ∀ p ∈ HS_tr_ch_172, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_172_0
    (hS_cons hsub_tr_ch_172_1
    (hS_cons hsub_tr_ch_172_2
    (hS_cons hsub_tr_ch_172_3
    (hS_cons hsub_tr_ch_172_4
    (hS_cons hsub_tr_ch_172_5
    (hS_cons hsub_tr_ch_172_6
    (fun _ h => nomatch h)))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_173 : ∀ p ∈ HS_tr_ch_173, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_173_0
    (hS_cons hsub_tr_ch_173_1
    (hS_cons hsub_tr_ch_173_2
    (hS_cons hsub_tr_ch_173_3
    (hS_cons hsub_tr_ch_173_4
    (hS_cons hsub_tr_ch_173_5
    (hS_cons hsub_tr_ch_173_6
    (hS_cons hsub_tr_ch_173_7
    (hS_cons hsub_tr_ch_173_8
    (hS_cons hsub_tr_ch_173_9
    (fun _ h => nomatch h))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_174 : ∀ p ∈ HS_tr_ch_174, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_174_0
    (hS_cons hsub_tr_ch_174_1
    (hS_cons hsub_tr_ch_174_2
    (hS_cons hsub_tr_ch_174_3
    (hS_cons hsub_tr_ch_174_4
    (hS_cons hsub_tr_ch_174_5
    (hS_cons hsub_tr_ch_174_6
    (hS_cons hsub_tr_ch_174_7
    (hS_cons hsub_tr_ch_174_8
    (hS_cons hsub_tr_ch_174_9
    (hS_cons hsub_tr_ch_174_10
    (hS_cons hsub_tr_ch_174_11
    (hS_cons hsub_tr_ch_174_12
    (hS_cons hsub_tr_ch_174_13
    (hS_cons hsub_tr_ch_174_14
    (hS_cons hsub_tr_ch_174_15
    (fun _ h => nomatch h))))))))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_175 : ∀ p ∈ HS_tr_ch_175, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_175_0
    (hS_cons hsub_tr_ch_175_1
    (fun _ h => nomatch h))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_176 : ∀ p ∈ HS_tr_ch_176, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_176_0
    (hS_cons hsub_tr_ch_176_1
    (fun _ h => nomatch h))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_177 : ∀ p ∈ HS_tr_ch_177, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_177_0
    (hS_cons hsub_tr_ch_177_1
    (hS_cons hsub_tr_ch_177_2
    (hS_cons hsub_tr_ch_177_3
    (hS_cons hsub_tr_ch_177_4
    (hS_cons hsub_tr_ch_177_5
    (hS_cons hsub_tr_ch_177_6
    (hS_cons hsub_tr_ch_177_7
    (hS_cons hsub_tr_ch_177_8
    (hS_cons hsub_tr_ch_177_9
    (hS_cons hsub_tr_ch_177_10
    (hS_cons hsub_tr_ch_177_11
    (hS_cons hsub_tr_ch_177_12
    (hS_cons hsub_tr_ch_177_13
    (hS_cons hsub_tr_ch_177_14
    (hS_cons hsub_tr_ch_177_15
    (hS_cons hsub_tr_ch_177_16
    (fun _ h => nomatch h)))))))))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_179 : ∀ p ∈ HS_tr_ch_179, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_179_0
    (hS_cons hsub_tr_ch_179_1
    (fun _ h => nomatch h))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_180 : ∀ p ∈ HS_tr_ch_180, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_180_0
    (hS_cons hsub_tr_ch_180_1
    (hS_cons hsub_tr_ch_180_2
    (hS_cons hsub_tr_ch_180_3
    (hS_cons hsub_tr_ch_180_4
    (hS_cons hsub_tr_ch_180_5
    (fun _ h => nomatch h))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_181 : ∀ p ∈ HS_tr_ch_181, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_181_0
    (hS_cons hsub_tr_ch_181_1
    (hS_cons hsub_tr_ch_181_2
    (hS_cons hsub_tr_ch_181_3
    (hS_cons hsub_tr_ch_181_4
    (hS_cons hsub_tr_ch_181_5
    (hS_cons hsub_tr_ch_181_6
    (hS_cons hsub_tr_ch_181_7
    (hS_cons hsub_tr_ch_181_8
    (hS_cons hsub_tr_ch_181_9
    (hS_cons hsub_tr_ch_181_10
    (hS_cons hsub_tr_ch_181_11
    (hS_cons hsub_tr_ch_181_12
    (fun _ h => nomatch h)))))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_183 : ∀ p ∈ HS_tr_ch_183, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_183_0
    (hS_cons hsub_tr_ch_183_1
    (fun _ h => nomatch h))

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

theorem hsub_tr_ch_8 : check cfg (fillT HS_tr_ch_8 stub_tr_ch_8) hx_tr_ch_8 hy_tr_ch_8 = true :=
  check_fill hS_tr_ch_8 stub_tr_ch_8 hx_tr_ch_8 hy_tr_ch_8 hcut_tr_ch_8

theorem hsub_tr_ch_9 : check cfg (fillT HS_tr_ch_9 stub_tr_ch_9) hx_tr_ch_9 hy_tr_ch_9 = true :=
  check_fill hS_tr_ch_9 stub_tr_ch_9 hx_tr_ch_9 hy_tr_ch_9 hcut_tr_ch_9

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

theorem hsub_tr_ch_16 : check cfg (fillT HS_tr_ch_16 stub_tr_ch_16) hx_tr_ch_16 hy_tr_ch_16 = true :=
  check_fill hS_tr_ch_16 stub_tr_ch_16 hx_tr_ch_16 hy_tr_ch_16 hcut_tr_ch_16

theorem hsub_tr_ch_17 : check cfg (fillT HS_tr_ch_17 stub_tr_ch_17) hx_tr_ch_17 hy_tr_ch_17 = true :=
  check_fill hS_tr_ch_17 stub_tr_ch_17 hx_tr_ch_17 hy_tr_ch_17 hcut_tr_ch_17

theorem hsub_tr_ch_18 : check cfg (fillT HS_tr_ch_18 stub_tr_ch_18) hx_tr_ch_18 hy_tr_ch_18 = true :=
  check_fill hS_tr_ch_18 stub_tr_ch_18 hx_tr_ch_18 hy_tr_ch_18 hcut_tr_ch_18

theorem hsub_tr_ch_19 : check cfg (fillT HS_tr_ch_19 stub_tr_ch_19) hx_tr_ch_19 hy_tr_ch_19 = true :=
  check_fill hS_tr_ch_19 stub_tr_ch_19 hx_tr_ch_19 hy_tr_ch_19 hcut_tr_ch_19

theorem hsub_tr_ch_20 : check cfg (fillT HS_tr_ch_20 stub_tr_ch_20) hx_tr_ch_20 hy_tr_ch_20 = true :=
  check_fill hS_tr_ch_20 stub_tr_ch_20 hx_tr_ch_20 hy_tr_ch_20 hcut_tr_ch_20

theorem hsub_tr_ch_21 : check cfg (fillT HS_tr_ch_21 stub_tr_ch_21) hx_tr_ch_21 hy_tr_ch_21 = true :=
  check_fill hS_tr_ch_21 stub_tr_ch_21 hx_tr_ch_21 hy_tr_ch_21 hcut_tr_ch_21

theorem hsub_tr_ch_22 : check cfg (fillT HS_tr_ch_22 stub_tr_ch_22) hx_tr_ch_22 hy_tr_ch_22 = true :=
  check_fill hS_tr_ch_22 stub_tr_ch_22 hx_tr_ch_22 hy_tr_ch_22 hcut_tr_ch_22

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

theorem hsub_tr_ch_34 : check cfg (fillT HS_tr_ch_34 stub_tr_ch_34) hx_tr_ch_34 hy_tr_ch_34 = true :=
  check_fill hS_tr_ch_34 stub_tr_ch_34 hx_tr_ch_34 hy_tr_ch_34 hcut_tr_ch_34

theorem hsub_tr_ch_35 : check cfg (fillT HS_tr_ch_35 stub_tr_ch_35) hx_tr_ch_35 hy_tr_ch_35 = true :=
  check_fill hS_tr_ch_35 stub_tr_ch_35 hx_tr_ch_35 hy_tr_ch_35 hcut_tr_ch_35

theorem hsub_tr_ch_36 : check cfg (fillT HS_tr_ch_36 stub_tr_ch_36) hx_tr_ch_36 hy_tr_ch_36 = true :=
  check_fill hS_tr_ch_36 stub_tr_ch_36 hx_tr_ch_36 hy_tr_ch_36 hcut_tr_ch_36

theorem hsub_tr_ch_37 : check cfg (fillT HS_tr_ch_37 stub_tr_ch_37) hx_tr_ch_37 hy_tr_ch_37 = true :=
  check_fill hS_tr_ch_37 stub_tr_ch_37 hx_tr_ch_37 hy_tr_ch_37 hcut_tr_ch_37

theorem hsub_tr_ch_38 : check cfg (fillT HS_tr_ch_38 stub_tr_ch_38) hx_tr_ch_38 hy_tr_ch_38 = true :=
  check_fill hS_tr_ch_38 stub_tr_ch_38 hx_tr_ch_38 hy_tr_ch_38 hcut_tr_ch_38

theorem hsub_tr_ch_39 : check cfg (fillT HS_tr_ch_39 stub_tr_ch_39) hx_tr_ch_39 hy_tr_ch_39 = true :=
  check_fill hS_tr_ch_39 stub_tr_ch_39 hx_tr_ch_39 hy_tr_ch_39 hcut_tr_ch_39

theorem hsub_tr_ch_40 : check cfg (fillT HS_tr_ch_40 stub_tr_ch_40) hx_tr_ch_40 hy_tr_ch_40 = true :=
  check_fill hS_tr_ch_40 stub_tr_ch_40 hx_tr_ch_40 hy_tr_ch_40 hcut_tr_ch_40

theorem hsub_tr_ch_42 : check cfg (fillT HS_tr_ch_42 stub_tr_ch_42) hx_tr_ch_42 hy_tr_ch_42 = true :=
  check_fill hS_tr_ch_42 stub_tr_ch_42 hx_tr_ch_42 hy_tr_ch_42 hcut_tr_ch_42

theorem hsub_tr_ch_43 : check cfg (fillT HS_tr_ch_43 stub_tr_ch_43) hx_tr_ch_43 hy_tr_ch_43 = true :=
  check_fill hS_tr_ch_43 stub_tr_ch_43 hx_tr_ch_43 hy_tr_ch_43 hcut_tr_ch_43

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

theorem hsub_tr_ch_53 : check cfg (fillT HS_tr_ch_53 stub_tr_ch_53) hx_tr_ch_53 hy_tr_ch_53 = true :=
  check_fill hS_tr_ch_53 stub_tr_ch_53 hx_tr_ch_53 hy_tr_ch_53 hcut_tr_ch_53

theorem hsub_tr_ch_54 : check cfg (fillT HS_tr_ch_54 stub_tr_ch_54) hx_tr_ch_54 hy_tr_ch_54 = true :=
  check_fill hS_tr_ch_54 stub_tr_ch_54 hx_tr_ch_54 hy_tr_ch_54 hcut_tr_ch_54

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

theorem hsub_tr_ch_61 : check cfg (fillT HS_tr_ch_61 stub_tr_ch_61) hx_tr_ch_61 hy_tr_ch_61 = true :=
  check_fill hS_tr_ch_61 stub_tr_ch_61 hx_tr_ch_61 hy_tr_ch_61 hcut_tr_ch_61

theorem hsub_tr_ch_62 : check cfg (fillT HS_tr_ch_62 stub_tr_ch_62) hx_tr_ch_62 hy_tr_ch_62 = true :=
  check_fill hS_tr_ch_62 stub_tr_ch_62 hx_tr_ch_62 hy_tr_ch_62 hcut_tr_ch_62

theorem hsub_tr_ch_64 : check cfg (fillT HS_tr_ch_64 stub_tr_ch_64) hx_tr_ch_64 hy_tr_ch_64 = true :=
  check_fill hS_tr_ch_64 stub_tr_ch_64 hx_tr_ch_64 hy_tr_ch_64 hcut_tr_ch_64

theorem hsub_tr_ch_65 : check cfg (fillT HS_tr_ch_65 stub_tr_ch_65) hx_tr_ch_65 hy_tr_ch_65 = true :=
  check_fill hS_tr_ch_65 stub_tr_ch_65 hx_tr_ch_65 hy_tr_ch_65 hcut_tr_ch_65

theorem hsub_tr_ch_67 : check cfg (fillT HS_tr_ch_67 stub_tr_ch_67) hx_tr_ch_67 hy_tr_ch_67 = true :=
  check_fill hS_tr_ch_67 stub_tr_ch_67 hx_tr_ch_67 hy_tr_ch_67 hcut_tr_ch_67

theorem hsub_tr_ch_68 : check cfg (fillT HS_tr_ch_68 stub_tr_ch_68) hx_tr_ch_68 hy_tr_ch_68 = true :=
  check_fill hS_tr_ch_68 stub_tr_ch_68 hx_tr_ch_68 hy_tr_ch_68 hcut_tr_ch_68

theorem hsub_tr_ch_69 : check cfg (fillT HS_tr_ch_69 stub_tr_ch_69) hx_tr_ch_69 hy_tr_ch_69 = true :=
  check_fill hS_tr_ch_69 stub_tr_ch_69 hx_tr_ch_69 hy_tr_ch_69 hcut_tr_ch_69

theorem hsub_tr_ch_70 : check cfg (fillT HS_tr_ch_70 stub_tr_ch_70) hx_tr_ch_70 hy_tr_ch_70 = true :=
  check_fill hS_tr_ch_70 stub_tr_ch_70 hx_tr_ch_70 hy_tr_ch_70 hcut_tr_ch_70

theorem hsub_tr_ch_72 : check cfg (fillT HS_tr_ch_72 stub_tr_ch_72) hx_tr_ch_72 hy_tr_ch_72 = true :=
  check_fill hS_tr_ch_72 stub_tr_ch_72 hx_tr_ch_72 hy_tr_ch_72 hcut_tr_ch_72

theorem hsub_tr_ch_76 : check cfg (fillT HS_tr_ch_76 stub_tr_ch_76) hx_tr_ch_76 hy_tr_ch_76 = true :=
  check_fill hS_tr_ch_76 stub_tr_ch_76 hx_tr_ch_76 hy_tr_ch_76 hcut_tr_ch_76

theorem hsub_tr_ch_77 : check cfg (fillT HS_tr_ch_77 stub_tr_ch_77) hx_tr_ch_77 hy_tr_ch_77 = true :=
  check_fill hS_tr_ch_77 stub_tr_ch_77 hx_tr_ch_77 hy_tr_ch_77 hcut_tr_ch_77

theorem hsub_tr_ch_78 : check cfg (fillT HS_tr_ch_78 stub_tr_ch_78) hx_tr_ch_78 hy_tr_ch_78 = true :=
  check_fill hS_tr_ch_78 stub_tr_ch_78 hx_tr_ch_78 hy_tr_ch_78 hcut_tr_ch_78

theorem hsub_tr_ch_79 : check cfg (fillT HS_tr_ch_79 stub_tr_ch_79) hx_tr_ch_79 hy_tr_ch_79 = true :=
  check_fill hS_tr_ch_79 stub_tr_ch_79 hx_tr_ch_79 hy_tr_ch_79 hcut_tr_ch_79

theorem hsub_tr_ch_81 : check cfg (fillT HS_tr_ch_81 stub_tr_ch_81) hx_tr_ch_81 hy_tr_ch_81 = true :=
  check_fill hS_tr_ch_81 stub_tr_ch_81 hx_tr_ch_81 hy_tr_ch_81 hcut_tr_ch_81

theorem hsub_tr_ch_83 : check cfg (fillT HS_tr_ch_83 stub_tr_ch_83) hx_tr_ch_83 hy_tr_ch_83 = true :=
  check_fill hS_tr_ch_83 stub_tr_ch_83 hx_tr_ch_83 hy_tr_ch_83 hcut_tr_ch_83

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

theorem hsub_tr_ch_91 : check cfg (fillT HS_tr_ch_91 stub_tr_ch_91) hx_tr_ch_91 hy_tr_ch_91 = true :=
  check_fill hS_tr_ch_91 stub_tr_ch_91 hx_tr_ch_91 hy_tr_ch_91 hcut_tr_ch_91

theorem hsub_tr_ch_92 : check cfg (fillT HS_tr_ch_92 stub_tr_ch_92) hx_tr_ch_92 hy_tr_ch_92 = true :=
  check_fill hS_tr_ch_92 stub_tr_ch_92 hx_tr_ch_92 hy_tr_ch_92 hcut_tr_ch_92

theorem hsub_tr_ch_93 : check cfg (fillT HS_tr_ch_93 stub_tr_ch_93) hx_tr_ch_93 hy_tr_ch_93 = true :=
  check_fill hS_tr_ch_93 stub_tr_ch_93 hx_tr_ch_93 hy_tr_ch_93 hcut_tr_ch_93

theorem hsub_tr_ch_94 : check cfg (fillT HS_tr_ch_94 stub_tr_ch_94) hx_tr_ch_94 hy_tr_ch_94 = true :=
  check_fill hS_tr_ch_94 stub_tr_ch_94 hx_tr_ch_94 hy_tr_ch_94 hcut_tr_ch_94

theorem hsub_tr_ch_95 : check cfg (fillT HS_tr_ch_95 stub_tr_ch_95) hx_tr_ch_95 hy_tr_ch_95 = true :=
  check_fill hS_tr_ch_95 stub_tr_ch_95 hx_tr_ch_95 hy_tr_ch_95 hcut_tr_ch_95

theorem hsub_tr_ch_96 : check cfg (fillT HS_tr_ch_96 stub_tr_ch_96) hx_tr_ch_96 hy_tr_ch_96 = true :=
  check_fill hS_tr_ch_96 stub_tr_ch_96 hx_tr_ch_96 hy_tr_ch_96 hcut_tr_ch_96

theorem hsub_tr_ch_97 : check cfg (fillT HS_tr_ch_97 stub_tr_ch_97) hx_tr_ch_97 hy_tr_ch_97 = true :=
  check_fill hS_tr_ch_97 stub_tr_ch_97 hx_tr_ch_97 hy_tr_ch_97 hcut_tr_ch_97

theorem hsub_tr_ch_99 : check cfg (fillT HS_tr_ch_99 stub_tr_ch_99) hx_tr_ch_99 hy_tr_ch_99 = true :=
  check_fill hS_tr_ch_99 stub_tr_ch_99 hx_tr_ch_99 hy_tr_ch_99 hcut_tr_ch_99

theorem hsub_tr_ch_100 : check cfg (fillT HS_tr_ch_100 stub_tr_ch_100) hx_tr_ch_100 hy_tr_ch_100 = true :=
  check_fill hS_tr_ch_100 stub_tr_ch_100 hx_tr_ch_100 hy_tr_ch_100 hcut_tr_ch_100

theorem hsub_tr_ch_101 : check cfg (fillT HS_tr_ch_101 stub_tr_ch_101) hx_tr_ch_101 hy_tr_ch_101 = true :=
  check_fill hS_tr_ch_101 stub_tr_ch_101 hx_tr_ch_101 hy_tr_ch_101 hcut_tr_ch_101

theorem hsub_tr_ch_102 : check cfg (fillT HS_tr_ch_102 stub_tr_ch_102) hx_tr_ch_102 hy_tr_ch_102 = true :=
  check_fill hS_tr_ch_102 stub_tr_ch_102 hx_tr_ch_102 hy_tr_ch_102 hcut_tr_ch_102

theorem hsub_tr_ch_103 : check cfg (fillT HS_tr_ch_103 stub_tr_ch_103) hx_tr_ch_103 hy_tr_ch_103 = true :=
  check_fill hS_tr_ch_103 stub_tr_ch_103 hx_tr_ch_103 hy_tr_ch_103 hcut_tr_ch_103

theorem hsub_tr_ch_105 : check cfg (fillT HS_tr_ch_105 stub_tr_ch_105) hx_tr_ch_105 hy_tr_ch_105 = true :=
  check_fill hS_tr_ch_105 stub_tr_ch_105 hx_tr_ch_105 hy_tr_ch_105 hcut_tr_ch_105

theorem hsub_tr_ch_106 : check cfg (fillT HS_tr_ch_106 stub_tr_ch_106) hx_tr_ch_106 hy_tr_ch_106 = true :=
  check_fill hS_tr_ch_106 stub_tr_ch_106 hx_tr_ch_106 hy_tr_ch_106 hcut_tr_ch_106

theorem hsub_tr_ch_107 : check cfg (fillT HS_tr_ch_107 stub_tr_ch_107) hx_tr_ch_107 hy_tr_ch_107 = true :=
  check_fill hS_tr_ch_107 stub_tr_ch_107 hx_tr_ch_107 hy_tr_ch_107 hcut_tr_ch_107

theorem hsub_tr_ch_108 : check cfg (fillT HS_tr_ch_108 stub_tr_ch_108) hx_tr_ch_108 hy_tr_ch_108 = true :=
  check_fill hS_tr_ch_108 stub_tr_ch_108 hx_tr_ch_108 hy_tr_ch_108 hcut_tr_ch_108

theorem hsub_tr_ch_109 : check cfg (fillT HS_tr_ch_109 stub_tr_ch_109) hx_tr_ch_109 hy_tr_ch_109 = true :=
  check_fill hS_tr_ch_109 stub_tr_ch_109 hx_tr_ch_109 hy_tr_ch_109 hcut_tr_ch_109

theorem hsub_tr_ch_110 : check cfg (fillT HS_tr_ch_110 stub_tr_ch_110) hx_tr_ch_110 hy_tr_ch_110 = true :=
  check_fill hS_tr_ch_110 stub_tr_ch_110 hx_tr_ch_110 hy_tr_ch_110 hcut_tr_ch_110

theorem hsub_tr_ch_112 : check cfg (fillT HS_tr_ch_112 stub_tr_ch_112) hx_tr_ch_112 hy_tr_ch_112 = true :=
  check_fill hS_tr_ch_112 stub_tr_ch_112 hx_tr_ch_112 hy_tr_ch_112 hcut_tr_ch_112

theorem hsub_tr_ch_113 : check cfg (fillT HS_tr_ch_113 stub_tr_ch_113) hx_tr_ch_113 hy_tr_ch_113 = true :=
  check_fill hS_tr_ch_113 stub_tr_ch_113 hx_tr_ch_113 hy_tr_ch_113 hcut_tr_ch_113

theorem hsub_tr_ch_114 : check cfg (fillT HS_tr_ch_114 stub_tr_ch_114) hx_tr_ch_114 hy_tr_ch_114 = true :=
  check_fill hS_tr_ch_114 stub_tr_ch_114 hx_tr_ch_114 hy_tr_ch_114 hcut_tr_ch_114

theorem hsub_tr_ch_116 : check cfg (fillT HS_tr_ch_116 stub_tr_ch_116) hx_tr_ch_116 hy_tr_ch_116 = true :=
  check_fill hS_tr_ch_116 stub_tr_ch_116 hx_tr_ch_116 hy_tr_ch_116 hcut_tr_ch_116

theorem hsub_tr_ch_117 : check cfg (fillT HS_tr_ch_117 stub_tr_ch_117) hx_tr_ch_117 hy_tr_ch_117 = true :=
  check_fill hS_tr_ch_117 stub_tr_ch_117 hx_tr_ch_117 hy_tr_ch_117 hcut_tr_ch_117

theorem hsub_tr_ch_118 : check cfg (fillT HS_tr_ch_118 stub_tr_ch_118) hx_tr_ch_118 hy_tr_ch_118 = true :=
  check_fill hS_tr_ch_118 stub_tr_ch_118 hx_tr_ch_118 hy_tr_ch_118 hcut_tr_ch_118

theorem hsub_tr_ch_120 : check cfg (fillT HS_tr_ch_120 stub_tr_ch_120) hx_tr_ch_120 hy_tr_ch_120 = true :=
  check_fill hS_tr_ch_120 stub_tr_ch_120 hx_tr_ch_120 hy_tr_ch_120 hcut_tr_ch_120

theorem hsub_tr_ch_121 : check cfg (fillT HS_tr_ch_121 stub_tr_ch_121) hx_tr_ch_121 hy_tr_ch_121 = true :=
  check_fill hS_tr_ch_121 stub_tr_ch_121 hx_tr_ch_121 hy_tr_ch_121 hcut_tr_ch_121

theorem hsub_tr_ch_122 : check cfg (fillT HS_tr_ch_122 stub_tr_ch_122) hx_tr_ch_122 hy_tr_ch_122 = true :=
  check_fill hS_tr_ch_122 stub_tr_ch_122 hx_tr_ch_122 hy_tr_ch_122 hcut_tr_ch_122

theorem hsub_tr_ch_124 : check cfg (fillT HS_tr_ch_124 stub_tr_ch_124) hx_tr_ch_124 hy_tr_ch_124 = true :=
  check_fill hS_tr_ch_124 stub_tr_ch_124 hx_tr_ch_124 hy_tr_ch_124 hcut_tr_ch_124

theorem hsub_tr_ch_126 : check cfg (fillT HS_tr_ch_126 stub_tr_ch_126) hx_tr_ch_126 hy_tr_ch_126 = true :=
  check_fill hS_tr_ch_126 stub_tr_ch_126 hx_tr_ch_126 hy_tr_ch_126 hcut_tr_ch_126

theorem hsub_tr_ch_127 : check cfg (fillT HS_tr_ch_127 stub_tr_ch_127) hx_tr_ch_127 hy_tr_ch_127 = true :=
  check_fill hS_tr_ch_127 stub_tr_ch_127 hx_tr_ch_127 hy_tr_ch_127 hcut_tr_ch_127

theorem hsub_tr_ch_128 : check cfg (fillT HS_tr_ch_128 stub_tr_ch_128) hx_tr_ch_128 hy_tr_ch_128 = true :=
  check_fill hS_tr_ch_128 stub_tr_ch_128 hx_tr_ch_128 hy_tr_ch_128 hcut_tr_ch_128

theorem hsub_tr_ch_129 : check cfg (fillT HS_tr_ch_129 stub_tr_ch_129) hx_tr_ch_129 hy_tr_ch_129 = true :=
  check_fill hS_tr_ch_129 stub_tr_ch_129 hx_tr_ch_129 hy_tr_ch_129 hcut_tr_ch_129

theorem hsub_tr_ch_130 : check cfg (fillT HS_tr_ch_130 stub_tr_ch_130) hx_tr_ch_130 hy_tr_ch_130 = true :=
  check_fill hS_tr_ch_130 stub_tr_ch_130 hx_tr_ch_130 hy_tr_ch_130 hcut_tr_ch_130

theorem hsub_tr_ch_131 : check cfg (fillT HS_tr_ch_131 stub_tr_ch_131) hx_tr_ch_131 hy_tr_ch_131 = true :=
  check_fill hS_tr_ch_131 stub_tr_ch_131 hx_tr_ch_131 hy_tr_ch_131 hcut_tr_ch_131

theorem hsub_tr_ch_135 : check cfg (fillT HS_tr_ch_135 stub_tr_ch_135) hx_tr_ch_135 hy_tr_ch_135 = true :=
  check_fill hS_tr_ch_135 stub_tr_ch_135 hx_tr_ch_135 hy_tr_ch_135 hcut_tr_ch_135

theorem hsub_tr_ch_136 : check cfg (fillT HS_tr_ch_136 stub_tr_ch_136) hx_tr_ch_136 hy_tr_ch_136 = true :=
  check_fill hS_tr_ch_136 stub_tr_ch_136 hx_tr_ch_136 hy_tr_ch_136 hcut_tr_ch_136

theorem hsub_tr_ch_137 : check cfg (fillT HS_tr_ch_137 stub_tr_ch_137) hx_tr_ch_137 hy_tr_ch_137 = true :=
  check_fill hS_tr_ch_137 stub_tr_ch_137 hx_tr_ch_137 hy_tr_ch_137 hcut_tr_ch_137

theorem hsub_tr_ch_140 : check cfg (fillT HS_tr_ch_140 stub_tr_ch_140) hx_tr_ch_140 hy_tr_ch_140 = true :=
  check_fill hS_tr_ch_140 stub_tr_ch_140 hx_tr_ch_140 hy_tr_ch_140 hcut_tr_ch_140

theorem hsub_tr_ch_141 : check cfg (fillT HS_tr_ch_141 stub_tr_ch_141) hx_tr_ch_141 hy_tr_ch_141 = true :=
  check_fill hS_tr_ch_141 stub_tr_ch_141 hx_tr_ch_141 hy_tr_ch_141 hcut_tr_ch_141

theorem hsub_tr_ch_142 : check cfg (fillT HS_tr_ch_142 stub_tr_ch_142) hx_tr_ch_142 hy_tr_ch_142 = true :=
  check_fill hS_tr_ch_142 stub_tr_ch_142 hx_tr_ch_142 hy_tr_ch_142 hcut_tr_ch_142

theorem hsub_tr_ch_143 : check cfg (fillT HS_tr_ch_143 stub_tr_ch_143) hx_tr_ch_143 hy_tr_ch_143 = true :=
  check_fill hS_tr_ch_143 stub_tr_ch_143 hx_tr_ch_143 hy_tr_ch_143 hcut_tr_ch_143

theorem hsub_tr_ch_144 : check cfg (fillT HS_tr_ch_144 stub_tr_ch_144) hx_tr_ch_144 hy_tr_ch_144 = true :=
  check_fill hS_tr_ch_144 stub_tr_ch_144 hx_tr_ch_144 hy_tr_ch_144 hcut_tr_ch_144

theorem hsub_tr_ch_145 : check cfg (fillT HS_tr_ch_145 stub_tr_ch_145) hx_tr_ch_145 hy_tr_ch_145 = true :=
  check_fill hS_tr_ch_145 stub_tr_ch_145 hx_tr_ch_145 hy_tr_ch_145 hcut_tr_ch_145

theorem hsub_tr_ch_147 : check cfg (fillT HS_tr_ch_147 stub_tr_ch_147) hx_tr_ch_147 hy_tr_ch_147 = true :=
  check_fill hS_tr_ch_147 stub_tr_ch_147 hx_tr_ch_147 hy_tr_ch_147 hcut_tr_ch_147

theorem hsub_tr_ch_148 : check cfg (fillT HS_tr_ch_148 stub_tr_ch_148) hx_tr_ch_148 hy_tr_ch_148 = true :=
  check_fill hS_tr_ch_148 stub_tr_ch_148 hx_tr_ch_148 hy_tr_ch_148 hcut_tr_ch_148

theorem hsub_tr_ch_149 : check cfg (fillT HS_tr_ch_149 stub_tr_ch_149) hx_tr_ch_149 hy_tr_ch_149 = true :=
  check_fill hS_tr_ch_149 stub_tr_ch_149 hx_tr_ch_149 hy_tr_ch_149 hcut_tr_ch_149

theorem hsub_tr_ch_152 : check cfg (fillT HS_tr_ch_152 stub_tr_ch_152) hx_tr_ch_152 hy_tr_ch_152 = true :=
  check_fill hS_tr_ch_152 stub_tr_ch_152 hx_tr_ch_152 hy_tr_ch_152 hcut_tr_ch_152

theorem hsub_tr_ch_153 : check cfg (fillT HS_tr_ch_153 stub_tr_ch_153) hx_tr_ch_153 hy_tr_ch_153 = true :=
  check_fill hS_tr_ch_153 stub_tr_ch_153 hx_tr_ch_153 hy_tr_ch_153 hcut_tr_ch_153

theorem hsub_tr_ch_156 : check cfg (fillT HS_tr_ch_156 stub_tr_ch_156) hx_tr_ch_156 hy_tr_ch_156 = true :=
  check_fill hS_tr_ch_156 stub_tr_ch_156 hx_tr_ch_156 hy_tr_ch_156 hcut_tr_ch_156

theorem hsub_tr_ch_157 : check cfg (fillT HS_tr_ch_157 stub_tr_ch_157) hx_tr_ch_157 hy_tr_ch_157 = true :=
  check_fill hS_tr_ch_157 stub_tr_ch_157 hx_tr_ch_157 hy_tr_ch_157 hcut_tr_ch_157

theorem hsub_tr_ch_158 : check cfg (fillT HS_tr_ch_158 stub_tr_ch_158) hx_tr_ch_158 hy_tr_ch_158 = true :=
  check_fill hS_tr_ch_158 stub_tr_ch_158 hx_tr_ch_158 hy_tr_ch_158 hcut_tr_ch_158

theorem hsub_tr_ch_159 : check cfg (fillT HS_tr_ch_159 stub_tr_ch_159) hx_tr_ch_159 hy_tr_ch_159 = true :=
  check_fill hS_tr_ch_159 stub_tr_ch_159 hx_tr_ch_159 hy_tr_ch_159 hcut_tr_ch_159

theorem hsub_tr_ch_160 : check cfg (fillT HS_tr_ch_160 stub_tr_ch_160) hx_tr_ch_160 hy_tr_ch_160 = true :=
  check_fill hS_tr_ch_160 stub_tr_ch_160 hx_tr_ch_160 hy_tr_ch_160 hcut_tr_ch_160

theorem hsub_tr_ch_161 : check cfg (fillT HS_tr_ch_161 stub_tr_ch_161) hx_tr_ch_161 hy_tr_ch_161 = true :=
  check_fill hS_tr_ch_161 stub_tr_ch_161 hx_tr_ch_161 hy_tr_ch_161 hcut_tr_ch_161

theorem hsub_tr_ch_162 : check cfg (fillT HS_tr_ch_162 stub_tr_ch_162) hx_tr_ch_162 hy_tr_ch_162 = true :=
  check_fill hS_tr_ch_162 stub_tr_ch_162 hx_tr_ch_162 hy_tr_ch_162 hcut_tr_ch_162

theorem hsub_tr_ch_163 : check cfg (fillT HS_tr_ch_163 stub_tr_ch_163) hx_tr_ch_163 hy_tr_ch_163 = true :=
  check_fill hS_tr_ch_163 stub_tr_ch_163 hx_tr_ch_163 hy_tr_ch_163 hcut_tr_ch_163

theorem hsub_tr_ch_164 : check cfg (fillT HS_tr_ch_164 stub_tr_ch_164) hx_tr_ch_164 hy_tr_ch_164 = true :=
  check_fill hS_tr_ch_164 stub_tr_ch_164 hx_tr_ch_164 hy_tr_ch_164 hcut_tr_ch_164

theorem hsub_tr_ch_165 : check cfg (fillT HS_tr_ch_165 stub_tr_ch_165) hx_tr_ch_165 hy_tr_ch_165 = true :=
  check_fill hS_tr_ch_165 stub_tr_ch_165 hx_tr_ch_165 hy_tr_ch_165 hcut_tr_ch_165

theorem hsub_tr_ch_166 : check cfg (fillT HS_tr_ch_166 stub_tr_ch_166) hx_tr_ch_166 hy_tr_ch_166 = true :=
  check_fill hS_tr_ch_166 stub_tr_ch_166 hx_tr_ch_166 hy_tr_ch_166 hcut_tr_ch_166

theorem hsub_tr_ch_167 : check cfg (fillT HS_tr_ch_167 stub_tr_ch_167) hx_tr_ch_167 hy_tr_ch_167 = true :=
  check_fill hS_tr_ch_167 stub_tr_ch_167 hx_tr_ch_167 hy_tr_ch_167 hcut_tr_ch_167

theorem hsub_tr_ch_169 : check cfg (fillT HS_tr_ch_169 stub_tr_ch_169) hx_tr_ch_169 hy_tr_ch_169 = true :=
  check_fill hS_tr_ch_169 stub_tr_ch_169 hx_tr_ch_169 hy_tr_ch_169 hcut_tr_ch_169

theorem hsub_tr_ch_170 : check cfg (fillT HS_tr_ch_170 stub_tr_ch_170) hx_tr_ch_170 hy_tr_ch_170 = true :=
  check_fill hS_tr_ch_170 stub_tr_ch_170 hx_tr_ch_170 hy_tr_ch_170 hcut_tr_ch_170

theorem hsub_tr_ch_171 : check cfg (fillT HS_tr_ch_171 stub_tr_ch_171) hx_tr_ch_171 hy_tr_ch_171 = true :=
  check_fill hS_tr_ch_171 stub_tr_ch_171 hx_tr_ch_171 hy_tr_ch_171 hcut_tr_ch_171

theorem hsub_tr_ch_172 : check cfg (fillT HS_tr_ch_172 stub_tr_ch_172) hx_tr_ch_172 hy_tr_ch_172 = true :=
  check_fill hS_tr_ch_172 stub_tr_ch_172 hx_tr_ch_172 hy_tr_ch_172 hcut_tr_ch_172

theorem hsub_tr_ch_173 : check cfg (fillT HS_tr_ch_173 stub_tr_ch_173) hx_tr_ch_173 hy_tr_ch_173 = true :=
  check_fill hS_tr_ch_173 stub_tr_ch_173 hx_tr_ch_173 hy_tr_ch_173 hcut_tr_ch_173

theorem hsub_tr_ch_174 : check cfg (fillT HS_tr_ch_174 stub_tr_ch_174) hx_tr_ch_174 hy_tr_ch_174 = true :=
  check_fill hS_tr_ch_174 stub_tr_ch_174 hx_tr_ch_174 hy_tr_ch_174 hcut_tr_ch_174

theorem hsub_tr_ch_175 : check cfg (fillT HS_tr_ch_175 stub_tr_ch_175) hx_tr_ch_175 hy_tr_ch_175 = true :=
  check_fill hS_tr_ch_175 stub_tr_ch_175 hx_tr_ch_175 hy_tr_ch_175 hcut_tr_ch_175

theorem hsub_tr_ch_176 : check cfg (fillT HS_tr_ch_176 stub_tr_ch_176) hx_tr_ch_176 hy_tr_ch_176 = true :=
  check_fill hS_tr_ch_176 stub_tr_ch_176 hx_tr_ch_176 hy_tr_ch_176 hcut_tr_ch_176

theorem hsub_tr_ch_177 : check cfg (fillT HS_tr_ch_177 stub_tr_ch_177) hx_tr_ch_177 hy_tr_ch_177 = true :=
  check_fill hS_tr_ch_177 stub_tr_ch_177 hx_tr_ch_177 hy_tr_ch_177 hcut_tr_ch_177

theorem hsub_tr_ch_179 : check cfg (fillT HS_tr_ch_179 stub_tr_ch_179) hx_tr_ch_179 hy_tr_ch_179 = true :=
  check_fill hS_tr_ch_179 stub_tr_ch_179 hx_tr_ch_179 hy_tr_ch_179 hcut_tr_ch_179

theorem hsub_tr_ch_180 : check cfg (fillT HS_tr_ch_180 stub_tr_ch_180) hx_tr_ch_180 hy_tr_ch_180 = true :=
  check_fill hS_tr_ch_180 stub_tr_ch_180 hx_tr_ch_180 hy_tr_ch_180 hcut_tr_ch_180

theorem hsub_tr_ch_181 : check cfg (fillT HS_tr_ch_181 stub_tr_ch_181) hx_tr_ch_181 hy_tr_ch_181 = true :=
  check_fill hS_tr_ch_181 stub_tr_ch_181 hx_tr_ch_181 hy_tr_ch_181 hcut_tr_ch_181

theorem hsub_tr_ch_183 : check cfg (fillT HS_tr_ch_183 stub_tr_ch_183) hx_tr_ch_183 hy_tr_ch_183 = true :=
  check_fill hS_tr_ch_183 stub_tr_ch_183 hx_tr_ch_183 hy_tr_ch_183 hcut_tr_ch_183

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
    (hS_cons hsub_tr_ch_92
    (hS_cons hsub_tr_ch_93
    (hS_cons hsub_tr_ch_94
    (hS_cons hsub_tr_ch_95
    (hS_cons hsub_tr_ch_96
    (hS_cons hsub_tr_ch_97
    (hS_cons hsub_tr_ch_98
    (hS_cons hsub_tr_ch_99
    (hS_cons hsub_tr_ch_100
    (hS_cons hsub_tr_ch_101
    (hS_cons hsub_tr_ch_102
    (hS_cons hsub_tr_ch_103
    (hS_cons hsub_tr_ch_104
    (hS_cons hsub_tr_ch_105
    (hS_cons hsub_tr_ch_106
    (hS_cons hsub_tr_ch_107
    (hS_cons hsub_tr_ch_108
    (hS_cons hsub_tr_ch_109
    (hS_cons hsub_tr_ch_110
    (hS_cons hsub_tr_ch_111
    (hS_cons hsub_tr_ch_112
    (hS_cons hsub_tr_ch_113
    (hS_cons hsub_tr_ch_114
    (hS_cons hsub_tr_ch_115
    (hS_cons hsub_tr_ch_116
    (hS_cons hsub_tr_ch_117
    (hS_cons hsub_tr_ch_118
    (hS_cons hsub_tr_ch_119
    (hS_cons hsub_tr_ch_120
    (hS_cons hsub_tr_ch_121
    (hS_cons hsub_tr_ch_122
    (hS_cons hsub_tr_ch_123
    (hS_cons hsub_tr_ch_124
    (hS_cons hsub_tr_ch_125
    (hS_cons hsub_tr_ch_126
    (hS_cons hsub_tr_ch_127
    (hS_cons hsub_tr_ch_128
    (hS_cons hsub_tr_ch_129
    (hS_cons hsub_tr_ch_130
    (hS_cons hsub_tr_ch_131
    (hS_cons hsub_tr_ch_132
    (hS_cons hsub_tr_ch_133
    (hS_cons hsub_tr_ch_134
    (hS_cons hsub_tr_ch_135
    (hS_cons hsub_tr_ch_136
    (hS_cons hsub_tr_ch_137
    (hS_cons hsub_tr_ch_138
    (hS_cons hsub_tr_ch_139
    (hS_cons hsub_tr_ch_140
    (hS_cons hsub_tr_ch_141
    (hS_cons hsub_tr_ch_142
    (hS_cons hsub_tr_ch_143
    (hS_cons hsub_tr_ch_144
    (hS_cons hsub_tr_ch_145
    (hS_cons hsub_tr_ch_146
    (hS_cons hsub_tr_ch_147
    (hS_cons hsub_tr_ch_148
    (hS_cons hsub_tr_ch_149
    (hS_cons hsub_tr_ch_150
    (hS_cons hsub_tr_ch_151
    (hS_cons hsub_tr_ch_152
    (hS_cons hsub_tr_ch_153
    (hS_cons hsub_tr_ch_154
    (hS_cons hsub_tr_ch_155
    (hS_cons hsub_tr_ch_156
    (hS_cons hsub_tr_ch_157
    (hS_cons hsub_tr_ch_158
    (hS_cons hsub_tr_ch_159
    (hS_cons hsub_tr_ch_160
    (hS_cons hsub_tr_ch_161
    (hS_cons hsub_tr_ch_162
    (hS_cons hsub_tr_ch_163
    (hS_cons hsub_tr_ch_164
    (hS_cons hsub_tr_ch_165
    (hS_cons hsub_tr_ch_166
    (hS_cons hsub_tr_ch_167
    (hS_cons hsub_tr_ch_168
    (hS_cons hsub_tr_ch_169
    (hS_cons hsub_tr_ch_170
    (hS_cons hsub_tr_ch_171
    (hS_cons hsub_tr_ch_172
    (hS_cons hsub_tr_ch_173
    (hS_cons hsub_tr_ch_174
    (hS_cons hsub_tr_ch_175
    (hS_cons hsub_tr_ch_176
    (hS_cons hsub_tr_ch_177
    (hS_cons hsub_tr_ch_178
    (hS_cons hsub_tr_ch_179
    (hS_cons hsub_tr_ch_180
    (hS_cons hsub_tr_ch_181
    (hS_cons hsub_tr_ch_182
    (hS_cons hsub_tr_ch_183
    (hS_cons hsub_tr_ch_184
    (fun _ h => nomatch h)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem hchk : check cfg (fillT HS_tr_ch stub_tr_ch) x_tot y_tot = true :=
  check_fill hS_tr_ch stub_tr_ch x_tot y_tot hcut_tr_ch

theorem c38 :
ChartOK
  ![(D4Packing.CasePairs.T2f.S2115.ubar Tab.t000.1 : ℝ), (D4Packing.CasePairs.T2f.S2115.ubar Tab.t000.2.1 : ℝ),
    (D4Packing.CasePairs.T2f.S2115.ubar Tab.t000.2.2 : ℝ)]
  ![(Tab.bQ Tab.t000.1 Tab.t000.2.1 : ℝ), (Tab.bQ Tab.t000.1 Tab.t000.2.2 : ℝ),
    (Tab.bQ Tab.t000.2.1 Tab.t000.2.2 : ℝ)]
  (triW (Tab.wQ Tab.t000.1 Tab.t000.2.1 : ℝ) (Tab.wQ Tab.t000.2.1 Tab.t000.1 : ℝ)
    (Tab.wQ Tab.t000.1 Tab.t000.2.2 : ℝ) (Tab.wQ Tab.t000.2.2 Tab.t000.1 : ℝ)
    (Tab.wQ Tab.t000.2.1 Tab.t000.2.2 : ℝ) (Tab.wQ Tab.t000.2.2 Tab.t000.2.1 : ℝ))
  (Tab.L000 : ℝ) (trow D4Packing.CasePairs.T2f.S2115.sys (D4Packing.CasePairs.T2f.S2115.tab.fd.G3 D4Packing.CasePairs.T2f.S2115.sys) (mdK D4Packing.CasePairs.T2f.S2115.tab D4Packing.CasePairs.T2f.S2115.kap) Tab.t000)
  ![some false, some false, some true] ∅ :=
  chartOK_of_FEx_piecesK Tab.fastTab D4Packing.CasePairs.T2f.S2115.tab D4Packing.CasePairs.T2f.S2115.ubar Tab.bQ Tab.wQ D4Packing.CasePairs.T2f.S2115.kap D4Packing.CasePairs.T2f.S2115.sys
    Tab.hh_sys Tab.hn_sys Tab.fastTab_matches Tab.t000 Tab.t000_mem Tab.L000
    F_ch J_ch hJ Tab.hP (by rfl) (by decide) hFEx hkOK hc ps hps hp hqB helev hx hy hGOK hG hbG
    (fillT HS_tr_ch stub_tr_ch) hchk

end D4Packing.CasePairs.T2f.S2115.T000_c38
