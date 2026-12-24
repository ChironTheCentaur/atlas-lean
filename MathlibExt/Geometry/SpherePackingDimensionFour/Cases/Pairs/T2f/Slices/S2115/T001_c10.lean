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
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.FastCutPath
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T001_c10_P
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T001_c10_Q
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T001_c10_K0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T001_c10_K1
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T001_c10_K2
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T001_c10_K3
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T001_c10_K4
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T001_c10_K5
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T001_c10_K6
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T001_c10_K7
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T001_c10_K8
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T001_c10_K9
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T001_c10_K10
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T001_c10_K11
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T001_c10_K12
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T001_c10_K13
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T001_c10_K14
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T001_c10_K15
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T001_c10_K16
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T001_c10_K17
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T001_c10_K18
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T001_c10_K19
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T001_c10_K20
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T001_c10_K21
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T001_c10_K22
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T001_c10_K23
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T001_c10_K24
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T001_c10_K25
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T001_c10_K26
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T001_c10_K27
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T001_c10_K28
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T001_c10_K29
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T001_c10_K30
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T001_c10_K31
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T001_c10_K32
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T001_c10_K33
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T001_c10_K34
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T001_c10_K35
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T001_c10_K36
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T001_c10_K37
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T001_c10_K38
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.T001_c10_K39

/-!
# Piece-split canonical chart `c10` (`F = ['n', '0', '0']`, `J = [0]`) of triple `t001`

Deposit file: `pairs/26-24/slice_2.115246-2.25.json`
sha256: `77c0600007ac82b1707ed0cdbdef222746443bd3e18a19c9e7319dea5cebed09`

Generated by `gen_chart_fex.py` (all data read from Lean by `#eval`; nothing typed).
Grid 24x15x15, 10101 boxes.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false

namespace D4Packing.CasePairs.T2f.S2115.T001_c10

open PackedBernstein D4Packing.MarkedBridge D4Packing.MarkedBridge.Charts
open D4Packing.CasePairs.Ordinary D4Packing.CasePairs.Ordinary.TripleEx
open D4Packing.CasePairs.T2a D4Packing.CasePairs.T2a.FastFEx
open D4Packing.CasePairs.T2a.FastFExPieces D4Packing.CasePairs.T2a.FExBridge
open D4Packing.CasePairs.T2f.Kappa D4Packing.CasePairs.T2a.FastCutPath D4Packing.CasePairs.T2f.S2115 D4Packing.CasePairs.T2f.Quad D4Packing.CasePairs.T2f.Kappa

theorem hn_63 : check cfg tn_63 xp_63 yp_63 = true :=
  check_fillS sn_63 xp_63 yp_63 hs_63
    (And.intro (And.intro hn_64 (And.intro hn_65 hn_66)) (And.intro (And.intro trivial trivial)
    (And.intro trivial trivial)))

theorem hn_57 : check cfg tn_57 xp_57 yp_57 = true :=
  check_fillS sn_57 xp_57 yp_57 hs_57
    (And.intro hn_58 hn_59)

theorem hn_53 : check cfg tn_53 xp_53 yp_53 = true :=
  check_fillS sn_53 xp_53 yp_53 hs_53
    (And.intro (And.intro hn_54 hn_55) trivial)

theorem hn_50 : check cfg tn_50 xp_50 yp_50 = true :=
  check_fillS sn_50 xp_50 yp_50 hs_50
    (And.intro trivial (And.intro (And.intro hn_51 hn_52) trivial))

theorem hn_46 : check cfg tn_46 xp_46 yp_46 = true :=
  check_fillS sn_46 xp_46 yp_46 hs_46
    (And.intro hn_47 hn_48)

theorem hn_43 : check cfg tn_43 xp_43 yp_43 = true :=
  check_fillS sn_43 xp_43 yp_43 hs_43
    (And.intro (And.intro hn_44 hn_45) trivial)

theorem hn_40 : check cfg tn_40 xp_40 yp_40 = true :=
  check_fillS sn_40 xp_40 yp_40 hs_40
    (And.intro (And.intro hn_41 hn_42) trivial)

theorem hn_34 : check cfg tn_34 xp_34 yp_34 = true :=
  check_fillS sn_34 xp_34 yp_34 hs_34
    (And.intro (And.intro hn_35 hn_36) trivial)

theorem hn_31 : check cfg tn_31 xp_31 yp_31 = true :=
  check_fillS sn_31 xp_31 yp_31 hs_31
    (And.intro (And.intro hn_32 hn_33) trivial)

theorem hn_28 : check cfg tn_28 xp_28 yp_28 = true :=
  check_fillS sn_28 xp_28 yp_28 hs_28
    (And.intro (And.intro hn_29 hn_30) trivial)

theorem hn_24 : check cfg tn_24 xp_24 yp_24 = true :=
  check_fillS sn_24 xp_24 yp_24 hs_24
    (And.intro (And.intro hn_25 hn_26) trivial)

theorem hn_18 : check cfg tn_18 xp_18 yp_18 = true :=
  check_fillS sn_18 xp_18 yp_18 hs_18
    (And.intro (And.intro hn_19 (And.intro trivial (And.intro (And.intro hn_20 hn_21) trivial)))
    trivial)

theorem hn_14 : check cfg tn_14 xp_14 yp_14 = true :=
  check_fillS sn_14 xp_14 yp_14 hs_14
    (And.intro (And.intro (And.intro hn_15 hn_16) trivial) (And.intro trivial trivial))

theorem hn_11 : check cfg tn_11 xp_11 yp_11 = true :=
  check_fillS sn_11 xp_11 yp_11 hs_11
    (And.intro (And.intro (And.intro hn_12 hn_13) trivial) (And.intro trivial trivial))

theorem hn_2 : check cfg tn_2 xp_2 yp_2 = true :=
  check_fillS sn_2 xp_2 yp_2 hs_2
    (And.intro hn_3 hn_4)

theorem hn_0 : check cfg tn_0 x_tot y_tot = true :=
  check_fillS sn_0 x_tot y_tot hs_0
    (And.intro (And.intro (And.intro (And.intro hn_1 hn_2) hn_5) (And.intro (And.intro hn_6
    (And.intro (And.intro (And.intro hn_7 hn_8) (And.intro (And.intro trivial trivial) (And.intro
    (And.intro trivial trivial) trivial))) hn_9)) hn_10)) (And.intro (And.intro (And.intro
    (And.intro (And.intro (And.intro hn_11 hn_14) (And.intro (And.intro trivial (And.intro trivial
    trivial)) (And.intro trivial (And.intro (And.intro (And.intro trivial trivial) (And.intro
    trivial trivial)) trivial)))) (And.intro (And.intro hn_17 (And.intro hn_18 hn_22)) trivial))
    (And.intro hn_23 (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro trivial
    (And.intro (And.intro (And.intro hn_24 hn_27) (And.intro hn_28 hn_31)) trivial)) (And.intro
    trivial (And.intro (And.intro (And.intro hn_34 (And.intro (And.intro hn_37 hn_38) trivial))
    (And.intro hn_39 hn_40)) trivial))) trivial) hn_43) (And.intro (And.intro (And.intro
    (And.intro trivial (And.intro (And.intro hn_46 hn_49) trivial)) hn_50) trivial) hn_53))
    trivial))) hn_56) (And.intro (And.intro (And.intro (And.intro hn_57 hn_60) hn_61) (And.intro
    (And.intro (And.intro hn_62 (And.intro hn_63 hn_67)) hn_68) hn_69)) hn_70)))

theorem hJ : J_ch.card = nfree F_ch := by decide

theorem hc : cfg.Good := by decide

theorem hps :
    ps.map Prod.fst = chartFExPieces Tab.P Tab.fastTab Tab.t001 Tab.L001 F_ch J_ch ++
      kapPieces Tab.P (fun k => D4Packing.CasePairs.T2f.S2115.ubar (![Tab.t001.1, Tab.t001.2.1, Tab.t001.2.2] k)) D4Packing.CasePairs.T2f.S2115.kap Tab.t001 F_ch := by
  rfl

theorem hp : ∀ q ∈ ps,
    bindFExScaled q.2.1 Tab.P 0 q.1 q.2.2.1 q.2.2.2.1 (0 + 16) 161 q.2.2.2.2 = true := by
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

theorem c10 :
ChartOK
  ![(D4Packing.CasePairs.T2f.S2115.ubar Tab.t001.1 : ℝ), (D4Packing.CasePairs.T2f.S2115.ubar Tab.t001.2.1 : ℝ),
    (D4Packing.CasePairs.T2f.S2115.ubar Tab.t001.2.2 : ℝ)]
  ![(Tab.bQ Tab.t001.1 Tab.t001.2.1 : ℝ), (Tab.bQ Tab.t001.1 Tab.t001.2.2 : ℝ),
    (Tab.bQ Tab.t001.2.1 Tab.t001.2.2 : ℝ)]
  (triW (Tab.wQ Tab.t001.1 Tab.t001.2.1 : ℝ) (Tab.wQ Tab.t001.2.1 Tab.t001.1 : ℝ)
    (Tab.wQ Tab.t001.1 Tab.t001.2.2 : ℝ) (Tab.wQ Tab.t001.2.2 Tab.t001.1 : ℝ)
    (Tab.wQ Tab.t001.2.1 Tab.t001.2.2 : ℝ) (Tab.wQ Tab.t001.2.2 Tab.t001.2.1 : ℝ))
  (Tab.L001 : ℝ) (trow D4Packing.CasePairs.T2f.S2115.sys (D4Packing.CasePairs.T2f.S2115.tab.fd.G3 D4Packing.CasePairs.T2f.S2115.sys) (mdK D4Packing.CasePairs.T2f.S2115.tab D4Packing.CasePairs.T2f.S2115.kap) Tab.t001)
  ![none, some false, some false] {0} :=
  chartOK_of_FEx_piecesK Tab.fastTab D4Packing.CasePairs.T2f.S2115.tab D4Packing.CasePairs.T2f.S2115.ubar Tab.bQ Tab.wQ D4Packing.CasePairs.T2f.S2115.kap D4Packing.CasePairs.T2f.S2115.sys
    Tab.hh_sys Tab.hn_sys Tab.fastTab_matches Tab.t001 Tab.t001_mem Tab.L001
    F_ch J_ch hJ Tab.hP (by rfl) (by decide) hFEx hkOK hc ps hps hp hqB helev hx hy hGOK hG hbG
    tn_0 hn_0

end D4Packing.CasePairs.T2f.S2115.T001_c10
