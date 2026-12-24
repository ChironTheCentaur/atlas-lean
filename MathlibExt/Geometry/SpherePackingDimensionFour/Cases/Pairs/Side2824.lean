/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.ChordSide
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.ExplicitCertificates

/-!
# The scalar side conditions of the sixteen certificates of `(28,24)` and Proposition 6.2

For each `ChordCertF` of `Cert2824F` (six pieces) and `Cert2724F` (ten windows), `ChordSide` with
the mark bounds `ū_r` and the affine caps `b_rs + w_rs u + w_sr u'` of the deposit file
(`sphere-packing-dimension-4-data`, `certificates/pairs/28-24/marked_piece*.json` and
`certificates/pairs/27-24/marked*.json`; sha256 below): `min{1, A_r} ≤ ū_r ≤ 1`,
`κ(a_r, a_s) ≤ b_rs` and `w_rs` at least the slope of Lemma 4.2. Every number is generated
from the files (`h`, `b`, `w`, in units of `10⁻⁶`) and from the windows of the statements;
`K₁` at the window ends is evaluated exactly.
-/

@[expose] public section

set_option autoImplicit false

namespace D4Packing.CasePairsData.Side2824

open D4Packing.PackingBounds D4Packing.Cases D4Packing.CasePairs D4Packing.CasePairsData


theorem K1_2_115246 : K1 2.115246 =
    (337145629536273892936449260694194690286789 /
      536870912000000000000000000000000000000000 : ℝ) := by
  norm_num [K1, G, max_def]

theorem K1_2_11525 : K1 2.11525 =
    (707033088622698204304127647 /
      1125899906842624000000000000 : ℝ) := by
  norm_num [K1, G, max_def]

theorem K1_2_14 : K1 2.14 =
    (150669461350921 /
      268435456000000 : ℝ) := by
  norm_num [K1, G, max_def]

theorem K1_2_16 : K1 2.16 =
    (1634019471 /
      3200000000 : ℝ) := by
  norm_num [K1, G, max_def]

theorem K1_2_18 : K1 2.18 =
    (3105773199431599 /
      6710886400000000 : ℝ) := by
  norm_num [K1, G, max_def]

theorem K1_2_19 : K1 2.19 =
    (15115466731487301 /
      34359738368000000 : ℝ) := by
  norm_num [K1, G, max_def]

theorem K1_2_20 : K1 2.20 =
    (4380135404479 /
      10485760000000 : ℝ) := by
  norm_num [K1, G, max_def]

theorem K1_2_22 : K1 2.22 =
    (2518916564334069 /
      6710886400000000 : ℝ) := by
  norm_num [K1, G, max_def]

theorem K1_2_235 : K1 2.235 =
    (37966286373932974473 /
      109951162777600000000 : ℝ) := by
  norm_num [K1, G, max_def]

theorem K1_2_24 : K1 2.24 =
    (5498651173 /
      16384000000 : ℝ) := by
  norm_num [K1, G, max_def]

theorem K1_2_25 : K1 2.25 =
    (10882148418170199 /
      34359738368000000 : ℝ) := by
  norm_num [K1, G, max_def]

theorem K1_2_26 : K1 2.26 =
    (2002858662457507 /
      6710886400000000 : ℝ) := by
  norm_num [K1, G, max_def]

theorem K1_2_28 : K1 2.28 =
    (13830646101633 /
      52428800000000 : ℝ) := by
  norm_num [K1, G, max_def]

theorem K1_2_30 : K1 2.30 =
    (310841018704853 /
      1342177280000000 : ℝ) := by
  norm_num [K1, G, max_def]


/-- `certificates/pairs/28-24/marked_piece1.json`,
sha256 `a5967e0285c8d3033f82ae1b3ad0dfe72d59825b4036fd25212e134fcee7b07c`. -/
theorem c2824_1 :
    ChordSide (cls2 (n := 28) 25) (f2 2 2.115246) (f2 2.16 2.572730) 0 (f2 (21211 / 125000 : ℝ)
      (27219 / 125000 : ℝ))
      ![![(1 / 2 : ℝ), (132203 / 250000 : ℝ)], ![(132203 / 250000 : ℝ), (553 / 1000 : ℝ)]]
      ![![(14733 / 62500 : ℝ), (12401 / 62500 : ℝ)], ![(262619 / 500000 : ℝ), (453341 /
      1000000 : ℝ)]] := by
  have hT : chordT (cls2 (n := 28) 25) (f2 2 2.115246) 0 = 25 * K1 2 + 3 * K1 2.115246 - 24 := by
    unfold chordT; rw [sum_cls2 (by norm_num) (fun r => K1 ((f2 2 2.115246) r))]
    simp only [f2, Fin.isValue, ↓reduceIte, one_ne_zero]; push_cast; ring
  refine ⟨fun r => ?_, fun r => ?_, fun r s => ?_, fun r s => ?_⟩ <;>
    fin_cases r <;> (try fin_cases s) <;>
    simp only [hmin, chordA, chordD, slopeW, kapA, kap, hT, f2, Fin.isValue, ↓reduceIte,
      one_ne_zero, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      K1_two, K1_v1, K1_2_115246, K1_2_16] <;>
    norm_num

/-- `certificates/pairs/28-24/marked_piece2.json`,
sha256 `2b8a8d09b97d52e70ad40df67696124dccca5d4a01b3d23b398ff0531bd9a7d0`. -/
theorem c2824_2 :
    ChordSide (cls2 (n := 28) 25) (f2 2 2.16) (f2 2.19 2.572730) 0 (f2 (221211 / 1000000 : ℝ)
      (2521 / 12500 : ℝ))
      ![![(1 / 2 : ℝ), (27 / 50 : ℝ)], ![(27 / 50 : ℝ), (571331 / 1000000 : ℝ)]]
      ![![(26841 / 125000 : ℝ), (5269 / 31250 : ℝ)], ![(511617 / 1000000 : ℝ), (20849 / 50000
      : ℝ)]] := by
  have hT : chordT (cls2 (n := 28) 25) (f2 2 2.16) 0 = 25 * K1 2 + 3 * K1 2.16 - 24 := by
    unfold chordT; rw [sum_cls2 (by norm_num) (fun r => K1 ((f2 2 2.16) r))]
    simp only [f2, Fin.isValue, ↓reduceIte, one_ne_zero]; push_cast; ring
  refine ⟨fun r => ?_, fun r => ?_, fun r s => ?_, fun r s => ?_⟩ <;>
    fin_cases r <;> (try fin_cases s) <;>
    simp only [hmin, chordA, chordD, slopeW, kapA, kap, hT, f2, Fin.isValue, ↓reduceIte,
      one_ne_zero, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      K1_two, K1_v1, K1_2_16, K1_2_19] <;>
    norm_num

/-- `certificates/pairs/28-24/marked_piece3.json`,
sha256 `95e5596cc8c8586edcc5c1370f7423cb5ddf2df95313704092a16ace41bf366f`. -/
theorem c2824_3 :
    ChordSide (cls2 (n := 28) 25) (f2 2 2.19) (f2 2.22 2.572730) 0 (f2 (67319 / 250000 : ℝ) (4741
      / 25000 : ℝ))
      ![![(1 / 2 : ℝ), (219 / 400 : ℝ)], ![(219 / 400 : ℝ), (116599 / 200000 : ℝ)]]
      ![![(204253 / 1000000 : ℝ), (153087 / 1000000 : ℝ)], ![(504549 / 1000000 : ℝ), (39567 /
      100000 : ℝ)]] := by
  have hT : chordT (cls2 (n := 28) 25) (f2 2 2.19) 0 = 25 * K1 2 + 3 * K1 2.19 - 24 := by
    unfold chordT; rw [sum_cls2 (by norm_num) (fun r => K1 ((f2 2 2.19) r))]
    simp only [f2, Fin.isValue, ↓reduceIte, one_ne_zero]; push_cast; ring
  refine ⟨fun r => ?_, fun r => ?_, fun r s => ?_, fun r s => ?_⟩ <;>
    fin_cases r <;> (try fin_cases s) <;>
    simp only [hmin, chordA, chordD, slopeW, kapA, kap, hT, f2, Fin.isValue, ↓reduceIte,
      one_ne_zero, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      K1_two, K1_v1, K1_2_19, K1_2_22] <;>
    norm_num

/-- `certificates/pairs/28-24/marked_piece4.json`,
sha256 `ef9930c7802370f4a4fdf8f5a9c1c91fff21c7065ac963c2afda6d688c9890cd`. -/
theorem c2824_4 :
    ChordSide (cls2 (n := 28) 25) (f2 2 2.22) (f2 2.235 2.572730) 0 (f2 (307943 / 1000000 : ℝ)
      (44137 / 250000 : ℝ))
      ![![(1 / 2 : ℝ), (111 / 200 : ℝ)], ![(111 / 200 : ℝ), (594189 / 1000000 : ℝ)]]
      ![![(190783 / 1000000 : ℝ), (136179 / 1000000 : ℝ)], ![(499483 / 1000000 : ℝ), (9421 /
      25000 : ℝ)]] := by
  have hT : chordT (cls2 (n := 28) 25) (f2 2 2.22) 0 = 25 * K1 2 + 3 * K1 2.22 - 24 := by
    unfold chordT; rw [sum_cls2 (by norm_num) (fun r => K1 ((f2 2 2.22) r))]
    simp only [f2, Fin.isValue, ↓reduceIte, one_ne_zero]; push_cast; ring
  refine ⟨fun r => ?_, fun r => ?_, fun r s => ?_, fun r s => ?_⟩ <;>
    fin_cases r <;> (try fin_cases s) <;>
    simp only [hmin, chordA, chordD, slopeW, kapA, kap, hT, f2, Fin.isValue, ↓reduceIte,
      one_ne_zero, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      K1_two, K1_v1, K1_2_22, K1_2_235] <;>
    norm_num

/-- `certificates/pairs/28-24/marked_piece5.json`,
sha256 `ecefe5fea55092c8e55c2b504a96e1849e5b7ccae280f6bfe6b63d56c99d1dca`. -/
theorem c2824_5 :
    ChordSide (cls2 (n := 28) 25) (f2 2 2.235) (f2 2.25 2.572730) 0 (f2 (335619 / 1000000 : ℝ)
      (84803 / 500000 : ℝ))
      ![![(1 / 2 : ℝ), (447 / 800 : ℝ)], ![(447 / 800 : ℝ), (299809 / 500000 : ℝ)]]
      ![![(11639 / 62500 : ℝ), (32447 / 250000 : ℝ)], ![(62227 / 125000 : ℝ), (36837 / 100000
      : ℝ)]] := by
  have hT : chordT (cls2 (n := 28) 25) (f2 2 2.235) 0 = 25 * K1 2 + 3 * K1 2.235 - 24 := by
    unfold chordT; rw [sum_cls2 (by norm_num) (fun r => K1 ((f2 2 2.235) r))]
    simp only [f2, Fin.isValue, ↓reduceIte, one_ne_zero]; push_cast; ring
  refine ⟨fun r => ?_, fun r => ?_, fun r s => ?_, fun r s => ?_⟩ <;>
    fin_cases r <;> (try fin_cases s) <;>
    simp only [hmin, chordA, chordD, slopeW, kapA, kap, hT, f2, Fin.isValue, ↓reduceIte,
      one_ne_zero, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      K1_two, K1_v1, K1_2_235, K1_2_25] <;>
    norm_num

/-- `certificates/pairs/28-24/marked_piece6.json`,
sha256 `6877831144c8a8056188a50e27e127f598b8e893107fcce429a8dd3f48c554c3`. -/
theorem c2824_6 :
    ChordSide (cls2 (n := 28) 24) (f2 2 2.25) (f2 2.11525 2.572730) 0 (f2 (58733 / 200000 : ℝ) (1
      / 4 : ℝ))
      ![![(1 / 2 : ℝ), (9 / 16 : ℝ)], ![(9 / 16 : ℝ), (604939 / 1000000 : ℝ)]]
      ![![(49057 / 500000 : ℝ), (65309 / 1000000 : ℝ)], ![(32273 / 100000 : ℝ), (234217 /
      1000000 : ℝ)]] := by
  have hT : chordT (cls2 (n := 28) 24) (f2 2 2.25) 0 = 24 * K1 2 + 4 * K1 2.25 - 24 := by
    unfold chordT; rw [sum_cls2 (by norm_num) (fun r => K1 ((f2 2 2.25) r))]
    simp only [f2, Fin.isValue, ↓reduceIte, one_ne_zero]; push_cast; ring
  refine ⟨fun r => ?_, fun r => ?_, fun r s => ?_, fun r s => ?_⟩ <;>
    fin_cases r <;> (try fin_cases s) <;>
    simp only [hmin, chordA, chordD, slopeW, kapA, kap, hT, f2, Fin.isValue, ↓reduceIte,
      one_ne_zero, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      K1_two, K1_v1, K1_2_11525, K1_2_25] <;>
    norm_num

/-- `certificates/pairs/27-24/marked_2.115246-2.14.json`,
sha256 `de70afc390e0eb34abd2c3c9ef792d45ee0036450ed47c4883471d046d06718c`. -/
theorem c2724A_2_115246 :
    ChordSide (cls2 (n := 27) 25) (f2 2 2.115246) (f2 2.14 2.572730) 0 (f2 (48617 / 250000 : ℝ)
      (139183 / 500000 : ℝ))
      ![![(1 / 2 : ℝ), (132203 / 250000 : ℝ)], ![(132203 / 250000 : ℝ), (553 / 1000 : ℝ)]]
      ![![(179979 / 1000000 : ℝ), (37829 / 250000 : ℝ)], ![(410867 / 1000000 : ℝ), (2837 /
      8000 : ℝ)]] := by
  have hT : chordT (cls2 (n := 27) 25) (f2 2 2.115246) 0 = 25 * K1 2 + 2 * K1 2.115246 - 24 := by
    unfold chordT; rw [sum_cls2 (by norm_num) (fun r => K1 ((f2 2 2.115246) r))]
    simp only [f2, Fin.isValue, ↓reduceIte, one_ne_zero]; push_cast; ring
  refine ⟨fun r => ?_, fun r => ?_, fun r s => ?_, fun r s => ?_⟩ <;>
    fin_cases r <;> (try fin_cases s) <;>
    simp only [hmin, chordA, chordD, slopeW, kapA, kap, hT, f2, Fin.isValue, ↓reduceIte,
      one_ne_zero, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      K1_two, K1_v1, K1_2_115246, K1_2_14] <;>
    norm_num

/-- `certificates/pairs/27-24/marked_2.14-2.16.json`,
sha256 `82ebe8b1f7337076251d8ffc9b31c4a0b884965be2e2afb7696366818d97e2c9`. -/
theorem c2724A_2_14 :
    ChordSide (cls2 (n := 27) 25) (f2 2 2.14) (f2 2.16 2.572730) 0 (f2 (46111 / 200000 : ℝ)
      (132219 / 500000 : ℝ))
      ![![(1 / 2 : ℝ), (107 / 200 : ℝ)], ![(107 / 200 : ℝ), (563281 / 1000000 : ℝ)]]
      ![![(34699 / 200000 : ℝ), (140391 / 1000000 : ℝ)], ![(81821 / 200000 : ℝ), (342091 /
      1000000 : ℝ)]] := by
  have hT : chordT (cls2 (n := 27) 25) (f2 2 2.14) 0 = 25 * K1 2 + 2 * K1 2.14 - 24 := by
    unfold chordT; rw [sum_cls2 (by norm_num) (fun r => K1 ((f2 2 2.14) r))]
    simp only [f2, Fin.isValue, ↓reduceIte, one_ne_zero]; push_cast; ring
  refine ⟨fun r => ?_, fun r => ?_, fun r s => ?_, fun r s => ?_⟩ <;>
    fin_cases r <;> (try fin_cases s) <;>
    simp only [hmin, chordA, chordD, slopeW, kapA, kap, hT, f2, Fin.isValue, ↓reduceIte,
      one_ne_zero, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      K1_two, K1_v1, K1_2_14, K1_2_16] <;>
    norm_num

/-- `certificates/pairs/27-24/marked_2.16-2.18.json`,
sha256 `cffcf9bdff244d66d6ded55496b58b5091807b718fafa51fc4862acaff095805`. -/
theorem c2724A_2_16 :
    ChordSide (cls2 (n := 27) 25) (f2 2 2.16) (f2 2.18 2.572730) 0 (f2 (265777 / 1000000 : ℝ)
      (25263 / 100000 : ℝ))
      ![![(1 / 2 : ℝ), (27 / 50 : ℝ)], ![(27 / 50 : ℝ), (571331 / 1000000 : ℝ)]]
      ![![(42329 / 250000 : ℝ), (132841 / 1000000 : ℝ)], ![(204217 / 500000 : ℝ), (332883 /
      1000000 : ℝ)]] := by
  have hT : chordT (cls2 (n := 27) 25) (f2 2 2.16) 0 = 25 * K1 2 + 2 * K1 2.16 - 24 := by
    unfold chordT; rw [sum_cls2 (by norm_num) (fun r => K1 ((f2 2 2.16) r))]
    simp only [f2, Fin.isValue, ↓reduceIte, one_ne_zero]; push_cast; ring
  refine ⟨fun r => ?_, fun r => ?_, fun r s => ?_, fun r s => ?_⟩ <;>
    fin_cases r <;> (try fin_cases s) <;>
    simp only [hmin, chordA, chordD, slopeW, kapA, kap, hT, f2, Fin.isValue, ↓reduceIte,
      one_ne_zero, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      K1_two, K1_v1, K1_2_16, K1_2_18] <;>
    norm_num

/-- `certificates/pairs/27-24/marked_2.18-2.20.json`,
sha256 `2b891883442882d72ead58e11c45b33aa83b23252a16d33ee1cf691605c9c1b0`. -/
theorem c2724A_2_18 :
    ChordSide (cls2 (n := 27) 25) (f2 2 2.18) (f2 2.20 2.572730) 0 (f2 (302389 / 1000000 : ℝ)
      (12017 / 50000 : ℝ))
      ![![(1 / 2 : ℝ), (109 / 200 : ℝ)], ![(109 / 200 : ℝ), (579161 / 1000000 : ℝ)]]
      ![![(165351 / 1000000 : ℝ), (62879 / 500000 : ℝ)], ![(102129 / 250000 : ℝ), (324507 /
      1000000 : ℝ)]] := by
  have hT : chordT (cls2 (n := 27) 25) (f2 2 2.18) 0 = 25 * K1 2 + 2 * K1 2.18 - 24 := by
    unfold chordT; rw [sum_cls2 (by norm_num) (fun r => K1 ((f2 2 2.18) r))]
    simp only [f2, Fin.isValue, ↓reduceIte, one_ne_zero]; push_cast; ring
  refine ⟨fun r => ?_, fun r => ?_, fun r s => ?_, fun r s => ?_⟩ <;>
    fin_cases r <;> (try fin_cases s) <;>
    simp only [hmin, chordA, chordD, slopeW, kapA, kap, hT, f2, Fin.isValue, ↓reduceIte,
      one_ne_zero, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      K1_two, K1_v1, K1_2_18, K1_2_20] <;>
    norm_num

/-- `certificates/pairs/27-24/marked_2.20-2.22.json`,
sha256 `4d4524d1b221c3f6c9bfabf78398dfad7120bacbce483f64e2fb0e67ab6a8b01`. -/
theorem c2724A_2_20 :
    ChordSide (cls2 (n := 27) 25) (f2 2 2.20) (f2 2.22 2.572730) 0 (f2 (42541 / 125000 : ℝ)
      (227587 / 1000000 : ℝ))
      ![![(1 / 2 : ℝ), (11 / 20 : ℝ)], ![(11 / 20 : ℝ), (586777 / 1000000 : ℝ)]]
      ![![(16161 / 100000 : ℝ), (119123 / 1000000 : ℝ)], ![(204719 / 500000 : ℝ), (19811 /
      62500 : ℝ)]] := by
  have hT : chordT (cls2 (n := 27) 25) (f2 2 2.20) 0 = 25 * K1 2 + 2 * K1 2.20 - 24 := by
    unfold chordT; rw [sum_cls2 (by norm_num) (fun r => K1 ((f2 2 2.20) r))]
    simp only [f2, Fin.isValue, ↓reduceIte, one_ne_zero]; push_cast; ring
  refine ⟨fun r => ?_, fun r => ?_, fun r s => ?_, fun r s => ?_⟩ <;>
    fin_cases r <;> (try fin_cases s) <;>
    simp only [hmin, chordA, chordD, slopeW, kapA, kap, hT, f2, Fin.isValue, ↓reduceIte,
      one_ne_zero, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      K1_two, K1_v1, K1_2_20, K1_2_22] <;>
    norm_num

/-- `certificates/pairs/27-24/marked3_2.22-2.24.json`,
sha256 `9b5aac7b3069e4de371704721c41ed705549a1c0d0045d1c2bbf1df297014db6`. -/
theorem c2724B_2_22 :
    ChordSide (cls3) (f3 2 2.22 2.22) (f3 2.11525 2.24 2.572730) 0 (f3 (165193 / 500000 : ℝ)
      (35289 / 1000000 : ℝ) (166667 / 500000 : ℝ))
      ![![(1 / 2 : ℝ), (111 / 200 : ℝ), (111 / 200 : ℝ)], ![(111 / 200 : ℝ), (594189 / 1000000 : ℝ),
      (594189 / 1000000 : ℝ)], ![(111 / 200 : ℝ), (594189 / 1000000 : ℝ), (594189 / 1000000 : ℝ)]]
      ![![(87209 / 1000000 : ℝ), (2453 / 40000 : ℝ), (2453 / 40000 : ℝ)], ![(17711 / 125000 :
      ℝ), (12977 / 125000 : ℝ), (12977 / 125000 : ℝ)], ![(66137 / 250000 : ℝ), (199591 /
      1000000 : ℝ), (199591 / 1000000 : ℝ)]] := by
  have hT : chordT (cls3) (f3 2 2.22 2.22) 0 = 24 * K1 2 + 1 * K1 2.22 + 2 * K1 2.22 - 24 := by
    unfold chordT; rw [sum_cls3 (fun r => K1 ((f3 2 2.22 2.22) r))]
    simp only [f3, Fin.isValue, ↓reduceIte, one_ne_zero, Fin.reduceEq]; ring
  refine ⟨fun r => ?_, fun r => ?_, fun r s => ?_, fun r s => ?_⟩ <;>
    fin_cases r <;> (try fin_cases s) <;>
    simp only [hmin, chordA, chordD, slopeW, kapA, kap, hT, f3, Fin.isValue, ↓reduceIte,
      one_ne_zero, Fin.reduceEq, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, K1_two, K1_v1, K1_2_11525, K1_2_22, K1_2_24] <;>
    norm_num

/-- `certificates/pairs/27-24/marked3_2.24-2.26.json`,
sha256 `fd59c9e375c45b32dcefbd136dc4ac4eeed131deb824e12b9a9ea8ba61b97c86`. -/
theorem c2724B_2_24 :
    ChordSide (cls3) (f3 2 2.24 2.24) (f3 2.11525 2.26 2.572730) 0 (f3 (11547 / 31250 : ℝ) (3691 /
      100000 : ℝ) (166667 / 500000 : ℝ))
      ![![(1 / 2 : ℝ), (14 / 25 : ℝ), (14 / 25 : ℝ)], ![(14 / 25 : ℝ), (150351 / 250000 : ℝ),
      (150351 / 250000 : ℝ)], ![(14 / 25 : ℝ), (150351 / 250000 : ℝ), (150351 / 250000 : ℝ)]]
      ![![(77977 / 1000000 : ℝ), (423 / 8000 : ℝ), (423 / 8000 : ℝ)], ![(135467 / 1000000 :
      ℝ), (302 / 3125 : ℝ), (302 / 3125 : ℝ)], ![(62387 / 250000 : ℝ), (45867 / 250000 : ℝ),
      (45867 / 250000 : ℝ)]] := by
  have hT : chordT (cls3) (f3 2 2.24 2.24) 0 = 24 * K1 2 + 1 * K1 2.24 + 2 * K1 2.24 - 24 := by
    unfold chordT; rw [sum_cls3 (fun r => K1 ((f3 2 2.24 2.24) r))]
    simp only [f3, Fin.isValue, ↓reduceIte, one_ne_zero, Fin.reduceEq]; ring
  refine ⟨fun r => ?_, fun r => ?_, fun r s => ?_, fun r s => ?_⟩ <;>
    fin_cases r <;> (try fin_cases s) <;>
    simp only [hmin, chordA, chordD, slopeW, kapA, kap, hT, f3, Fin.isValue, ↓reduceIte,
      one_ne_zero, Fin.reduceEq, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, K1_two, K1_v1, K1_2_11525, K1_2_24, K1_2_26] <;>
    norm_num

/-- `certificates/pairs/27-24/marked3_2.26-2.28.json`,
sha256 `dffea4d218a37e67309c3497319127a20b27c7bf5703b04a256a42be3f3fd352`. -/
theorem c2724B_2_26 :
    ChordSide (cls3) (f3 2 2.26 2.26) (f3 2.11525 2.28 2.572730) 0 (f3 (415513 / 1000000 : ℝ)
      (38701 / 1000000 : ℝ) (166667 / 500000 : ℝ))
      ![![(1 / 2 : ℝ), (113 / 200 : ℝ), (113 / 200 : ℝ)], ![(113 / 200 : ℝ), (608427 / 1000000 : ℝ),
      (608427 / 1000000 : ℝ)], ![(113 / 200 : ℝ), (608427 / 1000000 : ℝ), (608427 / 1000000 : ℝ)]]
      ![![(69343 / 1000000 : ℝ), (45299 / 1000000 : ℝ), (45299 / 1000000 : ℝ)], ![(129197 /
      1000000 : ℝ), (44879 / 500000 : ℝ), (44879 / 500000 : ℝ)], ![(58637 / 250000 : ℝ),
      (6721 / 40000 : ℝ), (6721 / 40000 : ℝ)]] := by
  have hT : chordT (cls3) (f3 2 2.26 2.26) 0 = 24 * K1 2 + 1 * K1 2.26 + 2 * K1 2.26 - 24 := by
    unfold chordT; rw [sum_cls3 (fun r => K1 ((f3 2 2.26 2.26) r))]
    simp only [f3, Fin.isValue, ↓reduceIte, one_ne_zero, Fin.reduceEq]; ring
  refine ⟨fun r => ?_, fun r => ?_, fun r s => ?_, fun r s => ?_⟩ <;>
    fin_cases r <;> (try fin_cases s) <;>
    simp only [hmin, chordA, chordD, slopeW, kapA, kap, hT, f3, Fin.isValue, ↓reduceIte,
      one_ne_zero, Fin.reduceEq, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, K1_two, K1_v1, K1_2_11525, K1_2_26, K1_2_28] <;>
    norm_num

/-- `certificates/pairs/27-24/marked3_2.28-2.30.json`,
sha256 `0683c144b01492675fb4252238c0003bd5c253ff88152f0eeed3c1a45a6e1a9a`. -/
theorem c2724B_2_28 :
    ChordSide (cls3) (f3 2 2.28 2.28) (f3 2.11525 2.30 2.572730) 0 (f3 (117523 / 250000 : ℝ)
      (40693 / 1000000 : ℝ) (166667 / 500000 : ℝ))
      ![![(1 / 2 : ℝ), (57 / 100 : ℝ), (57 / 100 : ℝ)], ![(57 / 100 : ℝ), (615267 / 1000000 : ℝ),
      (615267 / 1000000 : ℝ)], ![(57 / 100 : ℝ), (615267 / 1000000 : ℝ), (615267 / 1000000 : ℝ)]]
      ![![(15323 / 250000 : ℝ), (7707 / 200000 : ℝ), (7707 / 200000 : ℝ)], ![(122873 /
      1000000 : ℝ), (5197 / 62500 : ℝ), (5197 / 62500 : ℝ)], ![(54887 / 250000 : ℝ), (3831 /
      25000 : ℝ), (3831 / 25000 : ℝ)]] := by
  have hT : chordT (cls3) (f3 2 2.28 2.28) 0 = 24 * K1 2 + 1 * K1 2.28 + 2 * K1 2.28 - 24 := by
    unfold chordT; rw [sum_cls3 (fun r => K1 ((f3 2 2.28 2.28) r))]
    simp only [f3, Fin.isValue, ↓reduceIte, one_ne_zero, Fin.reduceEq]; ring
  refine ⟨fun r => ?_, fun r => ?_, fun r s => ?_, fun r s => ?_⟩ <;>
    fin_cases r <;> (try fin_cases s) <;>
    simp only [hmin, chordA, chordD, slopeW, kapA, kap, hT, f3, Fin.isValue, ↓reduceIte,
      one_ne_zero, Fin.reduceEq, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, K1_two, K1_v1, K1_2_11525, K1_2_28, K1_2_30] <;>
    norm_num

/-- `certificates/pairs/27-24/marked_above-2.30.json`,
sha256 `6ac9f3a43dcaacbac1fa576078f079ce27c03d70155bdddca209b702b0ac2c94`. -/
theorem c2724C :
    ChordSide (cls2 (n := 27) 24) (f2 2 2.30) (f2 2.11525 2.572730) 0 (f2 (26773 / 50000 : ℝ)
      (166667 / 500000 : ℝ))
      ![![(1 / 2 : ℝ), (23 / 40 : ℝ)], ![(23 / 40 : ℝ), (621929 / 1000000 : ℝ)]]
      ![![(53809 / 1000000 : ℝ), (32523 / 1000000 : ℝ)], ![(51137 / 250000 : ℝ), (34773 /
      250000 : ℝ)]] := by
  have hT : chordT (cls2 (n := 27) 24) (f2 2 2.30) 0 = 24 * K1 2 + 3 * K1 2.30 - 24 := by
    unfold chordT; rw [sum_cls2 (by norm_num) (fun r => K1 ((f2 2 2.30) r))]
    simp only [f2, Fin.isValue, ↓reduceIte, one_ne_zero]; push_cast; ring
  refine ⟨fun r => ?_, fun r => ?_, fun r s => ?_, fun r s => ?_⟩ <;>
    fin_cases r <;> (try fin_cases s) <;>
    simp only [hmin, chordA, chordD, slopeW, kapA, kap, hT, f2, Fin.isValue, ↓reduceIte,
      one_ne_zero, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      K1_two, K1_v1, K1_2_11525, K1_2_30] <;>
    norm_num

/-- `Cert2824F` from one `MarkedCertF` per piece: the statement's caps and the file's mark
bounds. -/
theorem cert2824F_of
    (H0 : MarkedCertF (cls2 (n := 28) 25)
        (f2 (21211 / 125000 : ℝ) (27219 / 125000 : ℝ))
        (chordCap (cls2 (n := 28) 25) (f2 2 2.115246) (f2 2.16 2.572730) 0))
    (H1 : MarkedCertF (cls2 (n := 28) 25)
        (f2 (221211 / 1000000 : ℝ) (2521 / 12500 : ℝ))
        (chordCap (cls2 (n := 28) 25) (f2 2 2.16) (f2 2.19 2.572730) 0))
    (H2 : MarkedCertF (cls2 (n := 28) 25)
        (f2 (67319 / 250000 : ℝ) (4741 / 25000 : ℝ))
        (chordCap (cls2 (n := 28) 25) (f2 2 2.19) (f2 2.22 2.572730) 0))
    (H3 : MarkedCertF (cls2 (n := 28) 25)
        (f2 (307943 / 1000000 : ℝ) (44137 / 250000 : ℝ))
        (chordCap (cls2 (n := 28) 25) (f2 2 2.22) (f2 2.235 2.572730) 0))
    (H4 : MarkedCertF (cls2 (n := 28) 25)
        (f2 (335619 / 1000000 : ℝ) (84803 / 500000 : ℝ))
        (chordCap (cls2 (n := 28) 25) (f2 2 2.235) (f2 2.25 2.572730) 0))
    (H5 : MarkedCertF (cls2 (n := 28) 24)
        (f2 (58733 / 200000 : ℝ) (1 / 4 : ℝ))
        (chordCap (cls2 (n := 28) 24) (f2 2 2.25) (f2 2.11525 2.572730) 0))
    : Cert2824F := by
  refine ⟨fun p hp => ?_, c2824_6.certF' H5⟩
  simp only [win2824, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact c2824_1.certF' H0
  · exact c2824_2.certF' H1
  · exact c2824_3.certF' H2
  · exact c2824_4.certF' H3
  · exact c2824_5.certF' H4

/-- `Cert2724F` from one `MarkedCertF` per window: the statement's caps and the file's
mark bounds. -/
theorem cert2724F_of
    (H6 : MarkedCertF (cls2 (n := 27) 25)
        (f2 (48617 / 250000 : ℝ) (139183 / 500000 : ℝ))
        (chordCap (cls2 (n := 27) 25) (f2 2 2.115246) (f2 2.14 2.572730) 0))
    (H7 : MarkedCertF (cls2 (n := 27) 25)
        (f2 (46111 / 200000 : ℝ) (132219 / 500000 : ℝ))
        (chordCap (cls2 (n := 27) 25) (f2 2 2.14) (f2 2.16 2.572730) 0))
    (H8 : MarkedCertF (cls2 (n := 27) 25)
        (f2 (265777 / 1000000 : ℝ) (25263 / 100000 : ℝ))
        (chordCap (cls2 (n := 27) 25) (f2 2 2.16) (f2 2.18 2.572730) 0))
    (H9 : MarkedCertF (cls2 (n := 27) 25)
        (f2 (302389 / 1000000 : ℝ) (12017 / 50000 : ℝ))
        (chordCap (cls2 (n := 27) 25) (f2 2 2.18) (f2 2.20 2.572730) 0))
    (H10 : MarkedCertF (cls2 (n := 27) 25)
        (f2 (42541 / 125000 : ℝ) (227587 / 1000000 : ℝ))
        (chordCap (cls2 (n := 27) 25) (f2 2 2.20) (f2 2.22 2.572730) 0))
    (H11 : MarkedCertF (cls3)
        (f3 (165193 / 500000 : ℝ) (35289 / 1000000 : ℝ) (166667 / 500000 : ℝ))
        (chordCap (cls3) (f3 2 2.22 2.22) (f3 2.11525 2.24 2.572730) 0))
    (H12 : MarkedCertF (cls3)
        (f3 (11547 / 31250 : ℝ) (3691 / 100000 : ℝ) (166667 / 500000 : ℝ))
        (chordCap (cls3) (f3 2 2.24 2.24) (f3 2.11525 2.26 2.572730) 0))
    (H13 : MarkedCertF (cls3)
        (f3 (415513 / 1000000 : ℝ) (38701 / 1000000 : ℝ) (166667 / 500000 : ℝ))
        (chordCap (cls3) (f3 2 2.26 2.26) (f3 2.11525 2.28 2.572730) 0))
    (H14 : MarkedCertF (cls3)
        (f3 (117523 / 250000 : ℝ) (40693 / 1000000 : ℝ) (166667 / 500000 : ℝ))
        (chordCap (cls3) (f3 2 2.28 2.28) (f3 2.11525 2.30 2.572730) 0))
    (H15 : MarkedCertF (cls2 (n := 27) 24)
        (f2 (26773 / 50000 : ℝ) (166667 / 500000 : ℝ))
        (chordCap (cls2 (n := 27) 24) (f2 2 2.30) (f2 2.11525 2.572730) 0))
    : Cert2724F := by
  refine ⟨fun p hp => ?_, fun p hp => ?_, c2724C.certF' H15⟩
  · simp only [win2724A, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact c2724A_2_115246.certF' H6
    · exact c2724A_2_14.certF' H7
    · exact c2724A_2_16.certF' H8
    · exact c2724A_2_18.certF' H9
    · exact c2724A_2_20.certF' H10
  · simp only [win2724B, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact c2724B_2_22.certF' H11
    · exact c2724B_2_24.certF' H12
    · exact c2724B_2_26.certF' H13
    · exact c2724B_2_28.certF' H14

end D4Packing.CasePairsData.Side2824
