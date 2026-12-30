/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ordinary.PairRowPoly
public import MathlibExt.Geometry.SpherePackingDimensionFour.MarkedBound.Bridge.ChartsUVKernel
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.FileDataM

/-!
# Ladder pair rows bound to their `u v` charts (BB7-T2c)

The N22/N23 ladder box files (`Ladder/DataM/F*`) are `FileTabM` certificates: mean mode (N22 m6-8,
N23 m5-8) or discount mode (N22 m9), with mark moments, and the plain moved terms `FileTab.md`.
Their pair rows `rowPM S tabM.fdm tab.md p` are bilinear in the marks; the integer `u v` rows of
`Ladder/UV/<row>` (`UVK.UVRow`, exported from the deposit's own checker) carry charts `charts0`
(`Charts.PairChartsUVK`, with the deposit's cosine ceiling `upper_cos`). This file ties them.

* `g2Wm`, `G2M_eqm`: the `a b` part of `G2M r s` as a coefficient list, in every mode (mean: the
  forms' `Σ V_k(r, s) Z_k − V_k(r, r)` plus the moments; otherwise the moments only).
* `rowPM_eqm`: the pair row is `A + B₁ a + B₂ b + W a b` with the lists of `rowP_eq`
  (`Ordinary/PairRowPoly.lean`) and `W = rowWm`.
* `ListsOKL`, `rowPM_R`: with a decidable check that the integer row's lists are `Q` times the
  rational lists, the constant one shifted by the bound `L`, the pair row is `r.R + L`.
* `chartsUVK_of_shift`: `PairChartsUVK` of the integer row on the file's box `[0, H/E]²` gives
  `PairChartsUVK` of the Lean row on any smaller box, with the bound moved by `L`.
* `capK`, `rowsBoundedM_ofK`: `ChartsUV.rowsBoundedM_of` with the domain cap
  `min (capA b w) κ` (the ceiling is active on these files): pairs from `PairChartsUVK`, triples
  from `TripleCharts` on the linear cap (sound on the smaller domain). Its conclusion is the
  hypothesis `hR` of `markedData_ofM` for `cap := capK b w κ`.

This mirrors `T2f/PairRowM.lean` (#1104) without the product transfers `κ u v` of the slices, so
it needs none of the slice tree.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.style.openClassical false

namespace D4Packing.CasePairs.Ladder.PairBind

open Finset D4Packing.MarkedBridge D4Packing.Marked D4Packing.CasePairs.Ordinary
open D4Packing.MarkedBridge.Charts
open scoped Classical

variable {C ι : Type} [Fintype C] [Fintype ι]

/-- `Σ_{k < K} V_{k+1}(r, r)`. -/
def vsum (fd : FormData C) (r : C) : ℚ := ∑ k ∈ range fd.K, ((fd.Vq (k + 1) r r : ℤ) : ℚ)

/-- The coefficient list of `a b` in `G2M r s` (mean mode), with the moments' constant `mc`. -/
def g2W (fd : FormData C) (r s : C) (mc : ℚ) : List ℚ :=
  QPoly.add (zsum fd.K fun k => fd.Vq (k + 1) r s) [mc - vsum fd r]

/-- The coefficient list of `a b` in `G2M r s` in every mode. -/
def g2Wm (D : FormDataM C) (r s : C) (mc : ℚ) : List ℚ :=
  match D.mode with
  | .mean => g2W D.fd r s mc
  | _ => if mc = 0 then [] else [mc]

omit [Fintype C] [Fintype ι] in
/-- **`G2M` as coefficient lists, in every mode.** -/
theorem G2M_eqm (D : FormDataM C) (S : System C ι) {hinv : ℚ} {r : C}
    (hh : (hinv : ℝ) = 1 / S.h r) (s : C) {mc : ℚ}
    (hmc : (D.moms.map fun m => ((m.A r s : ℝ) - m.d r)).sum = mc) (x a b : ℝ) :
    D.G2M S r s x a b = QPoly.ev (g2A D.fd r s) x + a * QPoly.ev (g2Ba D.fd hinv r s) x
      + b * QPoly.ev (g2Bb D.fd r s) x + a * b * QPoly.ev (g2Wm D r s mc) x := by
  have hm2 : (D.moms.map fun m => ((m.A r s : ℝ) - m.d r) * a * b).sum = mc * a * b := by
    rw [← hmc]; simp only [List.sum_map_mul_right]
  unfold FormDataM.G2M
  rw [G2_eq D.fd S hh, hm2]
  rcases hmode : D.mode with _ | δ | _
  · have hc : ∀ k, D.g2c k r s x a b = 0 := by intro k; simp only [FormDataM.g2c, hmode]
    simp only [g2Wm, hmode, sum_congr rfl fun k _ => hc (k + 1), sum_const_zero]
    split_ifs with h0
    · subst h0; simp only [QPoly.ev_nil, Rat.cast_zero]; ring
    · simp only [QPoly.ev_cons, QPoly.ev_nil]; ring
  · have hc : ∀ k, D.g2c k r s x a b = 0 := by intro k; simp only [FormDataM.g2c, hmode]
    simp only [g2Wm, hmode, sum_congr rfl fun k _ => hc (k + 1), sum_const_zero]
    split_ifs with h0
    · subst h0; simp only [QPoly.ev_nil, Rat.cast_zero]; ring
    · simp only [QPoly.ev_cons, QPoly.ev_nil]; ring
  · have hc : ∀ k, D.g2c k r s x a b =
        ((D.fd.Vq k r s : ℝ) * D4Packing.Engine.Zk k x - D.fd.Vq k r r) * a * b := by
      intro k; simp only [FormDataM.g2c, hmode]
    rw [sum_congr rfl fun k _ => hc (k + 1)]
    simp only [g2Wm, hmode, g2W, vsum, QPoly.ev_add, ev_zsum, QPoly.ev_cons, QPoly.ev_nil]
    push_cast
    simp only [sub_mul, sum_sub_distrib, ← sum_mul]
    rw [show (∑ k ∈ range D.fd.K, (D.fd.Vq (k + 1) r s : ℝ) * D4Packing.Engine.Zk (k + 1) x) =
      ∑ k ∈ range D.fd.K, D4Packing.Engine.Zk (k + 1) x * (D.fd.Vq (k + 1) r s : ℝ) from
      sum_congr rfl fun _ _ => mul_comm _ _]
    ring

/-- The coefficient list of `a b` in the pair row `(r, s)`: `c (W_rs + W_sr)`. -/
def rowWm (D : FormDataM C) (c : ℚ) (r s : C) (m1 m2 : ℚ) : List ℚ :=
  QPoly.smul c (QPoly.add (g2Wm D r s m1) (g2Wm D s r m2))

omit [Fintype C] in
/-- **The pair row of a `FormDataM` certificate with plain moved terms, as coefficient lists.** -/
theorem rowPM_eqm (D : FormDataM C) (S : System C ι) (M : MoveData C) (p : C × C)
    {Dd : PairRowData} (hD : Dd.Spec S M p) {m1 m2 : ℚ}
    (hm1 : (D.moms.map fun m => ((m.A p.1 p.2 : ℝ) - m.d p.1)).sum = m1)
    (hm2 : (D.moms.map fun m => ((m.A p.2 p.1 : ℝ) - m.d p.2)).sum = m2) (y a b : ℝ) :
    rowPM S D M p y a b =
      QPoly.ev (rowA D.fd Dd p.1 p.2) y + a * QPoly.ev (rowB1 D.fd Dd p.1 p.2) y
        + b * QPoly.ev (rowB2 D.fd Dd p.1 p.2) y + a * b * QPoly.ev (rowWm D Dd.c p.1 p.2 m1 m2) y := by
  rw [rowPM, mainP, MoveData.movP, hD.hc, hD.hsh, hD.hE, hD.hF,
    G2M_eqm D S hD.hh1 p.2 hm1, G2M_eqm D S hD.hh2 p.1 hm2]
  simp only [rowA, rowB1, rowB2, rowWm, QPoly.ev_add, QPoly.ev_smul, QPoly.ev_cons, QPoly.ev_nil]
  push_cast
  ring

/-! ### The integer row -/

theorem ev1_eq (l : List ℤ) (y : ℝ) : D4Packing.Scalar.ev1 l y = PackedBernstein.IPoly.ev l y := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [D4Packing.Scalar.ev1, D4Packing.Scalar.pv, PackedBernstein.IPoly.ev_cons] at ih ⊢
    rw [ih]

/-- The integer row `r` is `Q` times the rational lists `A − L, B₁, B₂, W` (decidable). -/
def ListsOKL (Q : ℕ) (L : ℚ) (A B1 B2 W : List ℚ) (r : UVK.UVRow) : Prop :=
  0 < Q ∧ r.q = Q ∧ QPoly.IsZ Q (QPoly.add A [-L]) ∧ QPoly.IsZ Q B1 ∧ QPoly.IsZ Q B2 ∧
    QPoly.IsZ Q W ∧ r.A = QPoly.toZ (QPoly.add A [-L]) Q ∧ r.B1 = QPoly.toZ B1 Q ∧
    r.B2 = QPoly.toZ B2 Q ∧ r.W = QPoly.toZ W Q

instance (Q : ℕ) (L : ℚ) (A B1 B2 W : List ℚ) (r : UVK.UVRow) :
    Decidable (ListsOKL Q L A B1 B2 W r) := by
  unfold ListsOKL QPoly.IsZ; infer_instance

theorem R_eq_of {Q : ℕ} {L : ℚ} {A B1 B2 W : List ℚ} {r : UVK.UVRow}
    (h : ListsOKL Q L A B1 B2 W r) (y a b : ℝ) :
    r.R y a b + L =
      QPoly.ev A y + a * QPoly.ev B1 y + b * QPoly.ev B2 y + a * b * QPoly.ev W y := by
  obtain ⟨hQ, hq, hA, hB1, hB2, hW, eA, eB1, eB2, eW⟩ := h
  have hQR : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  simp only [UVK.UVRow.R, ev1_eq, eA, eB1, eB2, eW, hq, QPoly.ev_toZ hA, QPoly.ev_toZ hB1,
    QPoly.ev_toZ hB2, QPoly.ev_toZ hW, Int.cast_natCast, QPoly.ev_add, QPoly.ev_cons,
    QPoly.ev_nil]
  field_simp
  push_cast
  ring

omit [Fintype C] in
/-- **The pair row is the integer row plus its bound**: `rowPM = r.R + L`. -/
theorem rowPM_R (D : FormDataM C) (S : System C ι) (M : MoveData C) (p : C × C)
    {Dd : PairRowData} (hD : Dd.Spec S M p) {m1 m2 : ℚ}
    (hm1 : (D.moms.map fun m => ((m.A p.1 p.2 : ℝ) - m.d p.1)).sum = m1)
    (hm2 : (D.moms.map fun m => ((m.A p.2 p.1 : ℝ) - m.d p.2)).sum = m2) {Q : ℕ} {L : ℚ}
    {r : UVK.UVRow}
    (h : ListsOKL Q L (rowA D.fd Dd p.1 p.2) (rowB1 D.fd Dd p.1 p.2) (rowB2 D.fd Dd p.1 p.2)
      (rowWm D Dd.c p.1 p.2 m1 m2) r) (y a b : ℝ) :
    rowPM S D M p y a b = r.R y a b + L := by
  rw [rowPM_eqm D S M p hD hm1 hm2, R_eq_of h]

/-- The integer row is bilinear in the marks. -/
theorem uvR_bil (r : UVK.UVRow) (y a b : ℝ) :
    r.R y a b = D4Packing.Scalar.ev1 r.A y / r.q + D4Packing.Scalar.ev1 r.B1 y / r.q * a
      + D4Packing.Scalar.ev1 r.B2 y / r.q * b + D4Packing.Scalar.ev1 r.W y / r.q * a * b := by
  unfold UVK.UVRow.R; ring

/-- **Charts of the integer row on its box give charts of the shifted row on a smaller box.** -/
theorem chartsUVK_of_shift (r : UVK.UVRow) (R : ℝ → ℝ → ℝ → ℝ) (L Lp h1 h2 c0 w1 w2 κ : ℝ)
    (he : ∀ y a b, R y a b = r.R y a b + L)
    (hC : PairChartsUVK ((r.H1 : ℝ) / r.E) ((r.H2 : ℝ) / r.E) ((r.C : ℝ) / r.E)
      ((r.W1 : ℝ) / r.E) ((r.W2 : ℝ) / r.E) ((r.K : ℝ) / (r.E : ℝ) ^ 2) ((r.Lz : ℝ) / r.q) r.R)
    (hh1 : 0 ≤ h1) (hh2 : 0 ≤ h2) (hH1 : h1 ≤ (r.H1 : ℝ) / r.E) (hH2 : h2 ≤ (r.H2 : ℝ) / r.E)
    (hc0 : (r.C : ℝ) / r.E = c0) (hw1 : (r.W1 : ℝ) / r.E = w1) (hw2 : (r.W2 : ℝ) / r.E = w2)
    (hκ : (r.K : ℝ) / (r.E : ℝ) ^ 2 = κ) (hL : (r.Lz : ℝ) / r.q + L = Lp) :
    PairChartsUVK h1 h2 c0 w1 w2 κ Lp R := by
  rw [hc0, hw1, hw2, hκ] at hC
  have key : ∀ y a b, 0 ≤ a → a ≤ h1 → 0 ≤ b → b ≤ h2 → -1 ≤ y → y ≤ c0 + w1 * a + w2 * b →
      y ≤ κ → R y a b ≤ Lp := by
    intro y a b ha0 ha1 hb0 hb1 hy0 hy1 hyk
    have := pair_le_uvK _ _ _ _ _ _ _ r.R _ _ _ _ (uvR_bil r) hC y a b ha0 (ha1.trans hH1) hb0
      (hb1.trans hH2) hy0 hy1 hyk
    rw [he, ← hL]; linarith
  refine ⟨fun a b ha hb y hy0 hy1 hyk => ?_, fun a b ha0 ha1 hb0 hb1 hy0 hyk => ?_⟩
  · have ha' : 0 ≤ a ∧ a ≤ h1 := by rcases ha with rfl | rfl <;> constructor <;> linarith
    have hb' : 0 ≤ b ∧ b ≤ h2 := by rcases hb with rfl | rfl <;> constructor <;> linarith
    exact key y a b ha'.1 ha'.2 hb'.1 hb'.2 hy0 hy1 hyk
  · exact key _ a b ha0 ha1 hb0 hb1 hy0 le_rfl hyk

/-! ### Row bounds with a ceiling on the pair cosines -/

/-- The linear cap cut by a ceiling `κ`. -/
noncomputable def capK (b w κ : C → C → ℝ) (r s : C) (u u' : ℝ) : ℝ :=
  min (capA b w r s u u') (κ r s)

/-- **The row bounds of a `FormDataM` certificate with a cosine ceiling**: `PairChartsUVK` of every
pair row and `TripleCharts` on the linear cap of every triple row bound the rows on the domains
cut by `capK b w κ`. -/
theorem rowsBoundedM_ofK (S : System C ι) (D : FormDataM C) (M : MoveData C) (b w κ : C → C → ℝ)
    (Lp : C × C → ℝ) (Lt : C × C × C → ℝ) (hfl : ∀ t p, AffP (M.flow t p))
    (hP : ∀ p ∈ M.ps, PairChartsUVK (S.h p.1) (S.h p.2) (b p.1 p.2) (w p.1 p.2) (w p.2 p.1)
      (κ p.1 p.2) (Lp p) (rowPM S D M p))
    (hT : ∀ t ∈ M.ts, TripleCharts (S.h t.1) (S.h t.2.1) (S.h t.2.2) (b t.1 t.2.1) (b t.1 t.2.2)
      (b t.2.1 t.2.2) (w t.1 t.2.1) (w t.2.1 t.1) (w t.1 t.2.2) (w t.2.2 t.1) (w t.2.1 t.2.2)
      (w t.2.2 t.2.1) (Lt t) (rowT S D.fd M t)) :
    RowsBounded (pairRowsG S (D.G2M S) M (pairD S.h (capK b w κ)) Lp)
      (tripleRowsG S (D.fd.G3 S) M (tripleD S.h (capK b w κ)) Lt) := by
  constructor
  · intro ρ hρ d hd
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hρ
    obtain ⟨A, B1, B2, W, hR⟩ := BilP.add (mainP_bilP S (D.G2M S) (D.G2M_bilP S) p.1 p.2)
      (BilP.of_affP (movP_affP M hfl p))
    obtain ⟨⟨ha0, ha1⟩, ⟨hb0, hb1⟩, -, hy0, hy1⟩ := hd
    exact pair_le_uvK _ _ _ _ _ _ _ (rowPM S D M p) A B1 B2 W hR (hP p hp) _ _ _ ha0 ha1 hb0
      hb1 hy0 (hy1.trans (min_le_left _ _)) (hy1.trans (min_le_right _ _))
  · intro ρ hρ d hd
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hρ
    obtain ⟨A, B0, B1, B2, hR⟩ := AffT.add (mainT_affT S (D.fd.G3 S) (D.fd.G3_aff S) t.1 t.2.1
      t.2.2) (movT_affT M S hfl t)
    obtain ⟨ha, hb, hd', -, ⟨hX0, hX1⟩, ⟨hY0, hY1⟩, ⟨hZ0, hZ1⟩, hg⟩ := hd
    exact triple_le _ _ _ _ _ _ _ _ _ _ _ _ _ (rowT S D.fd M t) A B0 B1 B2 hR (hT t ht) _ _ _ _
      _ _ ha hb hd' ⟨hX0, hX1.trans (min_le_left _ _)⟩ ⟨hY0, hY1.trans (min_le_left _ _)⟩
      ⟨hZ0, hZ1.trans (min_le_left _ _)⟩ hg

/-! ### The moment sums of a `FileTabM`, computably -/

/-- `A_{pq} − d_p` of a moment table (computable; `ad_eq`). -/
def momAd {c : ℕ} : MomTab c → Fin c → Fin c → ℚ
  | .square r w _, p, _ => -(if p = r then w else 0)
  | .clip r w _, p, _ => -(if p = r then -w else 0)
  | .mass M, p, q => MomTab.ent M p q - MomTab.ent M p p
  | .spreadVar r w n, p, q => (if p = r ∧ q = r then -w else 0) -
      ((if p = r ∧ p = r then -w else 0) + (if p = r then w * n else 0))
  | .spreadVert r w _ _, p, q => (if p = r ∧ q = r then w else 0) -
      ((if p = r ∧ p = r then w else 0) + (if p = r then -w else 0))

theorem momAd_eq {c : ℕ} (m : MomTab c) (p q : Fin c) :
    m.toPoly.A p q - m.toPoly.d p = momAd m p q := by
  cases m <;>
    simp only [MomTab.toPoly, momAd, ClassPoly2.square, ClassPoly2.clip, ClassPoly2.mass,
      ClassPoly2.spreadVar, ClassPoly2.spreadVert, ClassPoly2.classForm] <;>
    (try split_ifs) <;> first | rfl | ring

/-- **The moment sum of a pair row of a `FileTabM`**, as a computable rational. -/
theorem momSum_eq {c : ℕ} (T : FileTabM c) (p q : Fin c) :
    (T.fdm.moms.map fun m => ((m.A p q : ℝ) - m.d p)).sum =
      ((T.moms.map fun m => momAd m p q).sum : ℚ) := by
  simp only [FileTabM.fdm, List.map_map, Function.comp_def]
  rw [Rat.cast_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun m _ => ?_
  simp only [Function.comp_apply, ← momAd_eq, Rat.cast_sub]

end D4Packing.CasePairs.Ladder.PairBind
