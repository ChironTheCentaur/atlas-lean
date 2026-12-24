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

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.Tab
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.FastCut
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c14_P
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c14_S0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c14_S1
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c14_S2
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c14_S3
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c14_S4
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c14_S5
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c14_S6
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c14_S7
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c14_S8
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c14_S9
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c14_S10
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c14_S11
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c14_S12
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c14_S13
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c14_S14
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c14_S15
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c14_S16
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c14_S17
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c14_S18
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c14_S19
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c14_S20
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c14_S21
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c14_S22
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c14_S23
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c14_S24
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c14_S25
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c14_S26
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c14_S27
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c14_S28
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c14_S29
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c14_S30
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c14_S31
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c14_QhFEx
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c14_QhkOK
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c14_Qhelev
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c14_Qhx
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c14_Qhy
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c14_QhGOK
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c14_QhG
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c14_QhbG
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c14_Qhcut_tr_ch
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c14_Qhcut_tr_ch_0
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c14_Qhcut_tr_ch_1
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c14_Qhcut_tr_ch_2
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c14_Qhcut_tr_ch_4
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c14_Qhcut_tr_ch_6
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c14_Qhcut_tr_ch_7
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c14_Qhcut_tr_ch_8
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c14_Qhcut_tr_ch_9
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c14_Qhcut_tr_ch_10
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c14_Qhcut_tr_ch_12
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2250.T000_c14_Qhcut_tr_ch_13

/-!
# Piece-split canonical chart `c14` (`F = ['n', '0', '1']`, `J = [1]`) of triple `t000`

Deposit file: `pairs/26-24/slice_2.25-2.275.json`
sha256: `dc559c7aa16cc1bbcd052689da9d8752f635bc0cbb0a3599436d1a9a521052a5`

Generated by `gen_chart_fex.py` (all data read from Lean by `#eval`; nothing typed).
Grid 30x15x15, 8879 boxes.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false

namespace D4Packing.CasePairs.T2f.S2250.T000_c14

open PackedBernstein D4Packing.MarkedBridge D4Packing.MarkedBridge.Charts
open D4Packing.CasePairs.Ordinary D4Packing.CasePairs.Ordinary.TripleEx
open D4Packing.CasePairs.T2a D4Packing.CasePairs.T2a.FastFEx
open D4Packing.CasePairs.T2a.FastFExPieces D4Packing.CasePairs.T2a.FExBridge
open D4Packing.CasePairs.T2f.Kappa D4Packing.CasePairs.T2a.FastCut D4Packing.CasePairs.T2f.S2250 D4Packing.CasePairs.T2f.Quad D4Packing.CasePairs.T2f.Kappa

theorem hJ : J_ch.card = nfree F_ch := by decide

theorem hc : cfg.Good := by decide

theorem hps :
    ps.map Prod.fst = chartFExPieces Tab.P Tab.fastTab Tab.t000 Tab.L000 F_ch J_ch ++
      kapPieces Tab.P (fun k => D4Packing.CasePairs.T2f.S2250.ubar (![Tab.t000.1, Tab.t000.2.1, Tab.t000.2.2] k)) D4Packing.CasePairs.T2f.S2250.kap Tab.t000 F_ch := by
  rfl

theorem hp : ∀ q ∈ ps,
    bindFExScaled q.2.1 Tab.P 0 q.1 q.2.2.1 q.2.2.2.1 (0 + 16) 149 q.2.2.2.2 = true := by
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
    (hS_cons hsub_tr_ch_0_11
    (hS_cons hsub_tr_ch_0_12
    (hS_cons hsub_tr_ch_0_13
    (hS_cons hsub_tr_ch_0_14
    (fun _ h => nomatch h)))))))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_1 : ∀ p ∈ HS_tr_ch_1, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_1_0
    (hS_cons hsub_tr_ch_1_1
    (fun _ h => nomatch h))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_2 : ∀ p ∈ HS_tr_ch_2, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_2_0
    (hS_cons hsub_tr_ch_2_1
    (hS_cons hsub_tr_ch_2_2
    (hS_cons hsub_tr_ch_2_3
    (fun _ h => nomatch h))))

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
    (hS_cons hsub_tr_ch_7_11
    (hS_cons hsub_tr_ch_7_12
    (hS_cons hsub_tr_ch_7_13
    (hS_cons hsub_tr_ch_7_14
    (hS_cons hsub_tr_ch_7_15
    (hS_cons hsub_tr_ch_7_16
    (hS_cons hsub_tr_ch_7_17
    (fun _ h => nomatch h))))))))))))))))))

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
    (hS_cons hsub_tr_ch_9_11
    (hS_cons hsub_tr_ch_9_12
    (hS_cons hsub_tr_ch_9_13
    (fun _ h => nomatch h))))))))))))))

set_option maxHeartbeats 0 in

theorem hS_tr_ch_10 : ∀ p ∈ HS_tr_ch_10, check cfg p.1 p.2.1 p.2.2 = true :=
  hS_cons hsub_tr_ch_10_0
    (hS_cons hsub_tr_ch_10_1
    (hS_cons hsub_tr_ch_10_2
    (hS_cons hsub_tr_ch_10_3
    (hS_cons hsub_tr_ch_10_4
    (hS_cons hsub_tr_ch_10_5
    (hS_cons hsub_tr_ch_10_6
    (fun _ h => nomatch h)))))))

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
    (fun _ h => nomatch h))))

theorem hsub_tr_ch_0 : check cfg (fillT HS_tr_ch_0 stub_tr_ch_0) hx_tr_ch_0 hy_tr_ch_0 = true :=
  check_fill hS_tr_ch_0 stub_tr_ch_0 hx_tr_ch_0 hy_tr_ch_0 hcut_tr_ch_0

theorem hsub_tr_ch_1 : check cfg (fillT HS_tr_ch_1 stub_tr_ch_1) hx_tr_ch_1 hy_tr_ch_1 = true :=
  check_fill hS_tr_ch_1 stub_tr_ch_1 hx_tr_ch_1 hy_tr_ch_1 hcut_tr_ch_1

theorem hsub_tr_ch_2 : check cfg (fillT HS_tr_ch_2 stub_tr_ch_2) hx_tr_ch_2 hy_tr_ch_2 = true :=
  check_fill hS_tr_ch_2 stub_tr_ch_2 hx_tr_ch_2 hy_tr_ch_2 hcut_tr_ch_2

theorem hsub_tr_ch_4 : check cfg (fillT HS_tr_ch_4 stub_tr_ch_4) hx_tr_ch_4 hy_tr_ch_4 = true :=
  check_fill hS_tr_ch_4 stub_tr_ch_4 hx_tr_ch_4 hy_tr_ch_4 hcut_tr_ch_4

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

theorem hsub_tr_ch_12 : check cfg (fillT HS_tr_ch_12 stub_tr_ch_12) hx_tr_ch_12 hy_tr_ch_12 = true :=
  check_fill hS_tr_ch_12 stub_tr_ch_12 hx_tr_ch_12 hy_tr_ch_12 hcut_tr_ch_12

theorem hsub_tr_ch_13 : check cfg (fillT HS_tr_ch_13 stub_tr_ch_13) hx_tr_ch_13 hy_tr_ch_13 = true :=
  check_fill hS_tr_ch_13 stub_tr_ch_13 hx_tr_ch_13 hy_tr_ch_13 hcut_tr_ch_13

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
    (fun _ h => nomatch h))))))))))))))

theorem hchk : check cfg (fillT HS_tr_ch stub_tr_ch) x_tot y_tot = true :=
  check_fill hS_tr_ch stub_tr_ch x_tot y_tot hcut_tr_ch

theorem c14 :
ChartOK
  ![(D4Packing.CasePairs.T2f.S2250.ubar Tab.t000.1 : ℝ), (D4Packing.CasePairs.T2f.S2250.ubar Tab.t000.2.1 : ℝ),
    (D4Packing.CasePairs.T2f.S2250.ubar Tab.t000.2.2 : ℝ)]
  ![(Tab.bQ Tab.t000.1 Tab.t000.2.1 : ℝ), (Tab.bQ Tab.t000.1 Tab.t000.2.2 : ℝ),
    (Tab.bQ Tab.t000.2.1 Tab.t000.2.2 : ℝ)]
  (triW (Tab.wQ Tab.t000.1 Tab.t000.2.1 : ℝ) (Tab.wQ Tab.t000.2.1 Tab.t000.1 : ℝ)
    (Tab.wQ Tab.t000.1 Tab.t000.2.2 : ℝ) (Tab.wQ Tab.t000.2.2 Tab.t000.1 : ℝ)
    (Tab.wQ Tab.t000.2.1 Tab.t000.2.2 : ℝ) (Tab.wQ Tab.t000.2.2 Tab.t000.2.1 : ℝ))
  (Tab.L000 : ℝ) (trow D4Packing.CasePairs.T2f.S2250.sys (D4Packing.CasePairs.T2f.S2250.tab.fd.G3 D4Packing.CasePairs.T2f.S2250.sys) (mdK D4Packing.CasePairs.T2f.S2250.tab D4Packing.CasePairs.T2f.S2250.kap) Tab.t000)
  ![none, some false, some true] {1} :=
  chartOK_of_FEx_piecesK Tab.fastTab D4Packing.CasePairs.T2f.S2250.tab D4Packing.CasePairs.T2f.S2250.ubar Tab.bQ Tab.wQ D4Packing.CasePairs.T2f.S2250.kap D4Packing.CasePairs.T2f.S2250.sys
    Tab.hh_sys Tab.hn_sys Tab.fastTab_matches Tab.t000 Tab.t000_mem Tab.L000
    F_ch J_ch hJ Tab.hP (by rfl) (by decide) hFEx hkOK hc ps hps hp hqB helev hx hy hGOK hG hbG
    (fillT HS_tr_ch stub_tr_ch) hchk

end D4Packing.CasePairs.T2f.S2250.T000_c14
