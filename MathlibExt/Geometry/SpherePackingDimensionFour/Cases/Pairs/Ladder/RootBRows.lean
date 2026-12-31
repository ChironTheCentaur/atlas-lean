/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.MarkedBound.Bridge.RootBAssembly
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.PairCut
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.BaseAssembly

/-!
# Ladder files with forms of Lemma 4.4 (b): pair rows and `MarkedData`

`22-5` is a base-form file together with forms of Lemma 4.4 (b) (`RootBData`). Its pair rows are
those of the base form plus `N/m (G2R r s + G2R s r)`, where `G2R r s x b` is affine in the
neighbour's mark `b`. This file gives their rational coefficient lists (`rowAX`, `rowB1X`,
`rowB2X`, `rowPB_eq`), so the one-variable kernel tests of `T2d.PairCut` apply to them
(`rowFactsB`), and the assembly:

* `rowsBounded_boundB`: `RowsBounded` from `PairBound` and `TripleBound` of every row;
* `TriplesB`: the named input, every triple row (with the forms (b)) at most its bound;
* `markedData_baseB`: the file's `MarkedData`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.style.openClassical false

namespace D4Packing.CasePairs.Ladder.LRootB

open Finset D4Packing.MarkedBridge D4Packing.Marked D4Packing.MarkedExplicit
open D4Packing.CasePairs.Ordinary D4Packing.CasePairs D4Packing.CasePairs.T2a D4Packing.CasePairs.T2d
open scoped Classical

variable {C ι : Type} [Fintype C] [Fintype ι]

/-! ## Coefficient lists -/

/-- The anchor row of the block `(β, s)` of `F′_{r,0}`. -/
def ancQ (rb : RootBData C) (r : C) (β : Bool) (s : C) : List ℚ :=
  QPoly.sumR (fun t => QPoly.mono (rb.FB r 0 none (some (β, s, t))) t)
    (D4Packing.Engine.blen (rb.degB r s) 0)

/-- The block pair `(β, s), (β', s)` of `F′_{r,k}` at equal cosines. -/
def blkQ (rb : RootBData C) (r : C) (k : ℕ) (β β' : Bool) (s : C) : List ℚ :=
  QPoly.sumR (fun t => QPoly.sumR (fun t' =>
    QPoly.mono (rb.FB r k (some (β, s, t)) (some (β', s, t'))) (t + t'))
    (D4Packing.Engine.blen (rb.degB r s) k)) (D4Packing.Engine.blen (rb.degB r s) k)

/-- The constant part of `G2R r s`. -/
def gA (rb : RootBData C) (r s : C) : List ℚ :=
  QPoly.sumR (fun k => QPoly.add (if k = 0 then QPoly.smul 2 (ancQ rb r false s) else [])
    (QPoly.mul (blkQ rb r k false false s) (QPoly.pow [1, 0, -1] k))) (rb.nb r)

/-- The coefficient of the neighbour's mark in `G2R r s`. -/
def gB (rb : RootBData C) (r s : C) : List ℚ :=
  QPoly.sumR (fun k => QPoly.add (if k = 0 then QPoly.smul 2 (ancQ rb r true s) else [])
    (QPoly.mul (QPoly.add (QPoly.add (blkQ rb r k false true s) (blkQ rb r k true false s))
      (blkQ rb r k true true s)) (QPoly.pow [1, 0, -1] k))) (rb.nb r)

omit [Fintype C] in
theorem ev_ancQ (rb : RootBData C) (r : C) (β : Bool) (s : C) (x : ℝ) :
    QPoly.ev (ancQ rb r β s) x = rb.anc r β s x := by
  rw [ancQ, QPoly.ev_sumR, RootBData.anc, Fin.sum_univ_eq_sum_range
    (fun t => (rb.FB r 0 none (some (β, s, t)) : ℝ) * x ^ t)]
  simp only [QPoly.ev_mono, Rat.cast_intCast]

omit [Fintype C] in
theorem ev_blkQ (rb : RootBData C) (r : C) (k : ℕ) (β β' : Bool) (s : C) (x : ℝ) :
    QPoly.ev (blkQ rb r k β β' s) x = rb.blk r k β s β' s x x := by
  rw [blkQ, QPoly.ev_sumR, RootBData.blk, Fin.sum_univ_eq_sum_range (fun t => ∑ t' : Fin _,
    x ^ t * (x ^ (t' : ℕ) * (rb.FB r k (some (β, s, t)) (some (β', s, t')) : ℝ)))]
  refine sum_congr rfl fun t _ => ?_
  rw [QPoly.ev_sumR, Fin.sum_univ_eq_sum_range (fun t' =>
    x ^ t * (x ^ t' * (rb.FB r k (some (β, s, t)) (some (β', s, t')) : ℝ)))]
  refine sum_congr rfl fun t' _ => ?_
  rw [QPoly.ev_mono, Rat.cast_intCast, pow_add]
  ring

omit [Fintype C] in
theorem ev_one_sub_sq (k : ℕ) (x : ℝ) : QPoly.ev (QPoly.pow [1, 0, -1] k) x = (1 - x ^ 2) ^ k := by
  rw [QPoly.ev_pow]
  simp only [QPoly.ev_cons, QPoly.ev_nil]
  push_cast
  ring

omit [Fintype C] [Fintype ι] in
/-- `G2R` as coefficient lists. -/
theorem G2R_eq (rb : RootBData C) (S : System C ι) (r s : C) (hs : 0 < S.h s) (x b : ℝ) :
    rb.G2R S r s x b = QPoly.ev (gA rb r s) x + b * QPoly.ev (gB rb r s) x := by
  rw [gA, gB, QPoly.ev_sumR, QPoly.ev_sumR, RootBData.G2R, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [ite_eq_left hs]
  simp only [QPoly.ev_add, QPoly.ev_mul, ev_one_sub_sq, ev_blkQ]
  split_ifs
  · simp only [QPoly.ev_smul, ev_ancQ]
    push_cast
    ring
  · simp only [QPoly.ev_nil]
    ring

/-- The constant part of the pair row `(r, s)` with the forms (b). -/
def rowAX (fd : FormData C) (rb : RootBData C) (D : PairRowData) (r s : C) : List ℚ :=
  QPoly.add (rowA fd D r s) (QPoly.smul D.c (QPoly.add (gA rb r s) (gA rb s r)))

/-- The coefficient of the first mark in the pair row `(r, s)` with the forms (b). -/
def rowB1X (fd : FormData C) (rb : RootBData C) (D : PairRowData) (r s : C) : List ℚ :=
  QPoly.add (rowB1 fd D r s) (QPoly.smul D.c (gB rb s r))

/-- The coefficient of the second mark in the pair row `(r, s)` with the forms (b). -/
def rowB2X (fd : FormData C) (rb : RootBData C) (D : PairRowData) (r s : C) : List ℚ :=
  QPoly.add (rowB2 fd D r s) (QPoly.smul D.c (gB rb r s))

omit [Fintype C] in
/-- The pair row with the forms (b) is the base row plus `N/m (G2R r s + G2R s r)`. -/
theorem rowPB_split (S : System C ι) (fd : FormData C) (rb : RootBData C) (M : MoveData C)
    (p : C × C) (y a b : ℝ) :
    rowPB S ⟨fd, rb⟩ M p y a b = rowP S fd M p y a b
      + ((S.pairTuples p.1 p.2).card : ℝ) / mP p.1 p.2
        * (rb.G2R S p.1 p.2 y b + rb.G2R S p.2 p.1 y a) := by
  simp only [rowPB, rowP, mainP, FormDataB.G2]
  ring

omit [Fintype C] in
/-- **The pair row with the forms (b) as coefficient lists.** -/
theorem rowPB_eq (fd : FormData C) (rb : RootBData C) (S : System C ι) (M : MoveData C)
    (p : C × C) {D : PairRowData} (hD : D.Spec S M p) (h1 : 0 < S.h p.1) (h2 : 0 < S.h p.2)
    (y a b : ℝ) :
    rowPB S ⟨fd, rb⟩ M p y a b = QPoly.ev (rowAX fd rb D p.1 p.2) y
      + QPoly.ev (rowB1X fd rb D p.1 p.2) y * a + QPoly.ev (rowB2X fd rb D p.1 p.2) y * b := by
  rw [rowPB_split, rowP_eq fd S M p hD, hD.hc, G2R_eq rb S _ _ h2, G2R_eq rb S _ _ h1]
  simp only [rowAX, rowB1X, rowB2X, QPoly.ev_add, QPoly.ev_smul]
  ring

/-- The pair row `(r, s)` with the forms (b) in integers, scaled by `q`, with the bound `L_z/q`. -/
def rowZX (fd : FormData C) (rb : RootBData C) (D : PairRowData) (r s : C) (q : ℕ) (Lz : ℤ) :
    PairRowZ :=
  ⟨QPoly.toZ (rowAX fd rb D r s) q, QPoly.toZ (rowB1X fd rb D r s) q,
    QPoly.toZ (rowB2X fd rb D r s) q, q, Lz⟩

/-- The integrality and length checks of `rowZX`, decidable. -/
def rowZXOK (fd : FormData C) (rb : RootBData C) (D : PairRowData) (r s : C) (q N : ℕ) : Prop :=
  0 < q ∧ QPoly.IsZ q (rowAX fd rb D r s) ∧ QPoly.IsZ q (rowB1X fd rb D r s) ∧
    QPoly.IsZ q (rowB2X fd rb D r s) ∧ (rowAX fd rb D r s).length ≤ N + 1 ∧
    (rowB1X fd rb D r s).length ≤ N + 1 ∧ (rowB2X fd rb D r s).length ≤ N + 1

instance (fd : FormData C) (rb : RootBData C) (D : PairRowData) (r s : C) (q N : ℕ) :
    Decidable (rowZXOK fd rb D r s q N) := by unfold rowZXOK; infer_instance

omit [Fintype C] in
theorem rowEncX_of (fd : FormData C) (rb : RootBData C) (D : PairRowData) (r s : C) {q N : ℕ}
    (Lz : ℤ) (h : rowZXOK fd rb D r s q N) :
    RowEnc (rowZX fd rb D r s q Lz) N (fun y => QPoly.ev (rowAX fd rb D r s) y)
      (fun y => QPoly.ev (rowB1X fd rb D r s) y) (fun y => QPoly.ev (rowB2X fd rb D r s) y)
      ((Lz : ℝ) / q) := by
  obtain ⟨hq, hA, hB1, hB2, lA, lB1, lB2⟩ := h
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  refine ⟨by simpa [rowZX] using hq, fun y => ?_, fun y => ?_, fun y => ?_, by simp [rowZX], ?_,
    ?_, ?_⟩
  · simp only [rowZX, QPoly.ev_toZ hA, Int.cast_natCast]; field_simp
  · simp only [rowZX, QPoly.ev_toZ hB1, Int.cast_natCast]; field_simp
  · simp only [rowZX, QPoly.ev_toZ hB2, Int.cast_natCast]; field_simp
  · simpa [rowZX, QPoly.length_toZ] using lA
  · simpa [rowZX, QPoly.length_toZ] using lB1
  · simpa [rowZX, QPoly.length_toZ] using lB2

/-- The pair row `p` of a file with forms (b) as the row a `PairRowZ` encodes, affine in the
marks with those coefficients. -/
theorem rowFactsB {c : ℕ} (T : FileTab c) (rb : RootBData (Fin c)) (S : System (Fin c) ι)
    (ubar : Fin c → ℚ) (hh : ∀ r, S.h r = ubar r) (hpos : ∀ r, 0 < S.h r)
    (hn : ∀ r, ncl S.cls r = T.n.getD r 0) (hok : T.flowKeysOK = true) (p : Fin c × Fin c)
    {q N : ℕ} {Lz : ℤ} {P : PairRowZ}
    (hz : rowZXOK T.fd rb (T.rowData ubar p) p.1 p.2 q N)
    (he : rowZX T.fd rb (T.rowData ubar p) p.1 p.2 q Lz = P) :
    RowEnc P N (fun y => QPoly.ev (rowAX T.fd rb (T.rowData ubar p) p.1 p.2) y)
      (fun y => QPoly.ev (rowB1X T.fd rb (T.rowData ubar p) p.1 p.2) y)
      (fun y => QPoly.ev (rowB2X T.fd rb (T.rowData ubar p) p.1 p.2) y) ((Lz : ℝ) / q) ∧
    ∀ y a b, rowPB S ⟨T.fd, rb⟩ T.md p y a b =
      QPoly.ev (rowAX T.fd rb (T.rowData ubar p) p.1 p.2) y +
      QPoly.ev (rowB1X T.fd rb (T.rowData ubar p) p.1 p.2) y * a +
      QPoly.ev (rowB2X T.fd rb (T.rowData ubar p) p.1 p.2) y * b := by
  subst he
  exact ⟨rowEncX_of _ _ _ _ _ Lz hz, fun y a b =>
    rowPB_eq T.fd rb S T.md p (T.spec S ubar hh hn hok p) (hpos _) (hpos _) y a b⟩

/-! ## Assembly -/

omit [Fintype C] in
/-- **`RowsBounded` with forms (b) from the bounds of the rows on their domains.** -/
theorem rowsBounded_boundB (S : System C ι) (fb : FormDataB C) (M : MoveData C)
    (b w : C → C → ℝ) (Lp : C × C → ℝ) (Lt : C × C × C → ℝ)
    (hP : ∀ p ∈ M.ps, Charts.PairBound (S.h p.1) (S.h p.2) (b p.1 p.2) (w p.1 p.2) (w p.2 p.1)
      (Lp p) (rowPB S fb M p))
    (hT : ∀ t ∈ M.ts, Charts.TripleBound (S.h t.1) (S.h t.2.1) (S.h t.2.2) (b t.1 t.2.1)
      (b t.1 t.2.2) (b t.2.1 t.2.2) (w t.1 t.2.1) (w t.2.1 t.1) (w t.1 t.2.2) (w t.2.2 t.1)
      (w t.2.1 t.2.2) (w t.2.2 t.2.1) (Lt t) (rowTB S fb M t)) :
    RowsBounded (pairRowsB S fb M (pairD S.h (capA b w)) Lp)
      (tripleRowsB S fb M (tripleD S.h (capA b w)) Lt) := by
  constructor
  · intro ρ hρ d hd
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hρ
    obtain ⟨⟨ha0, ha1⟩, ⟨hb0, hb1⟩, hab, hy0, hy1⟩ := hd
    exact hP p hp _ _ _ ha0 ha1 hb0 hb1 hab hy0 hy1
  · intro ρ hρ d hd
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hρ
    obtain ⟨⟨ha0, ha1⟩, ⟨hb0, hb1⟩, ⟨hd0, hd1⟩, hs, ⟨hX0, hX1⟩, ⟨hY0, hY1⟩, ⟨hZ0, hZ1⟩, hg⟩ := hd
    exact hT t ht _ _ _ _ _ _ ha0 ha1 hb0 hb1 hd0 hd1 hs hX0 hX1 hY0 hY1 hZ0 hZ1 hg

/-- **Named input: the triple rows of a file with forms (b).** As `LBase.Triples`, for the row
`rowTB` with the forms `rb`. -/
def TriplesB (T : FileTab 2) (rb : RootBData (Fin 2)) (ubar : Fin 2 → ℚ) (upT : List ℤ)
    (b w : Fin 2 → Fin 2 → ℚ) : Prop :=
  ∀ {ι : Type} [Fintype ι] (S : System (Fin 2) ι), LBase.Fits T ubar S → ∀ t ∈ T.md.ts,
    Charts.TripleBound (S.h t.1) (S.h t.2.1) (S.h t.2.2) (b t.1 t.2.1 : ℝ) (b t.1 t.2.2 : ℝ)
      (b t.2.1 t.2.2 : ℝ) (w t.1 t.2.1 : ℝ) (w t.2.1 t.1 : ℝ) (w t.1 t.2.2 : ℝ) (w t.2.2 t.1 : ℝ)
      (w t.2.1 t.2.2 : ℝ) (w t.2.2 t.2.1 : ℝ) (FileTab.boundOf T.ts upT t)
      (rowTB S ⟨T.fd, rb⟩ T.md t)

/-- `G1R` in `ℚ`. -/
def G1Rq (rb : RootBData (Fin 2)) (r : Fin 2) : ℚ :=
  ∑ k ∈ range (rb.nb r), if k = 0 then (rb.FB r 0 none none : ℚ) else 0

theorem G1R_cast (rb : RootBData (Fin 2)) (r : Fin 2) : rb.G1R r = (G1Rq rb r : ℝ) := by
  unfold RootBData.G1R G1Rq
  rw [Rat.cast_sum]
  refine sum_congr rfl fun k _ => ?_
  split_ifs <;> simp

/-- The constant `C` of a file with forms (b): `Σ_q n_q (G1(q, 0) + G1R(q)) − λ`. -/
def cCX (T : FileTab 2) (rb : RootBData (Fin 2)) (ubar : Fin 2 → ℚ) : ℚ :=
  LBase.cCB T ubar + ∑ q : Fin 2, (T.n.getD q 0 : ℚ) * G1Rq rb q

/-- The bounds sum to less than `−C`, for the constant with the forms (b). -/
def negOK (T : FileTab 2) (rb : RootBData (Fin 2)) (ubar : Fin 2 → ℚ) (upP upT : List ℤ) : Bool :=
  decide (cCX T rb ubar + (upP.sum : ℚ) + (upT.sum : ℚ) < 0)

/-- **The `MarkedData` of a base-form ladder file with forms (b).** `hsc` is `scalarsOK` with any
constant `cC` and bounds `upP'`, `upT'` (its use here is the one-point conditions). -/
theorem markedData_baseB {N m : ℕ} (hN : 3 ≤ N) (hm : 3 ≤ m) (T : FileTab 2)
    (rb : RootBData (Fin 2)) (ubar : Fin 2 → ℚ) (upP upT upP' : List ℤ) (b w : Fin 2 → Fin 2 → ℚ)
    (S : System (Fin 2) (Fin (N + m))) (hcl : S.cls = cls2 (n := N + m) N) (hS : S.MarksOK)
    (hh : ∀ r, S.h r = ubar r) (hpos : ∀ r, 0 < ubar r)
    (htn : T.n = [N, m]) (hps : T.ps = psM2) (hts : T.ts = tsFull)
    (hlP : upP.length = 3) (hlT : upT.length = 4)
    (hQ : ∀ k < T.fd.K, (T.fd.Qfull (k + 1)).PosSemidef)
    (hF : ∀ α r k, k < T.fd.nr α r → (T.fd.Fm α r k).PosSemidef)
    (hFB : ∀ r k, k < rb.nb r → (rb.FBm S r k).PosSemidef)
    (hβ : ∀ r s a b', 0 ≤ a → 0 ≤ b' →
      S.β r s a b' ≤ capA (fun r s => (b r s : ℝ)) (fun r s => (w r s : ℝ)) r s a b')
    (hsc : T.scalarsOK ubar (LBase.cCB T ubar) upP' upT = true)
    (hneg : negOK T rb ubar upP upT = true)
    (hPB : ∀ {ι : Type} [Fintype ι] (S : System (Fin 2) ι), LBase.Fits T ubar S → ∀ p ∈ T.md.ps,
      Charts.PairBound (S.h p.1) (S.h p.2) (b p.1 p.2 : ℝ) (w p.1 p.2 : ℝ) (w p.2 p.1 : ℝ)
        (FileTab.boundOf T.ps upP p) (rowPB S ⟨T.fd, rb⟩ T.md p))
    (hTB : TriplesB T rb ubar upT b w) :
    MarkedData S ((⟨T.fd, rb⟩ : FormDataB (Fin 2)).ups S) (cCX T rb ubar)
      (pairRowsB S ⟨T.fd, rb⟩ T.md
        (pairD S.h (capA (fun r s => (b r s : ℝ)) fun r s => (w r s : ℝ))) (FileTab.boundOf T.ps upP))
      (tripleRowsB S ⟨T.fd, rb⟩ T.md
        (tripleD S.h (capA (fun r s => (b r s : ℝ)) fun r s => (w r s : ℝ)))
        (FileTab.boundOf T.ts upT)) := by
  obtain ⟨hP, hTr, hWP, hWT, hside, hW, hncl⟩ := layout_cls2_full hN hm S hcl
  have hn : ∀ q, ncl S.cls q = (T.n.getD q 0 : ℝ) := fun q => by
    rw [hncl q, htn]; fin_cases q <;> simp
  have hp : ∀ r, 0 < S.h r := fun r => by rw [hh]; exact_mod_cast hpos r
  have hmd_ps : T.md.ps = psM2 := hps
  have hmd_ts : T.md.ts = tsFull := hts
  obtain ⟨hc, hS1, -⟩ := T.scalars_of S ubar _ upP' upT hsc hh hn
  refine markedData_ofB S hS ⟨T.fd, rb⟩ T.md _ _ _ _ hp hQ hF hFB
    (fun r s a b' ha _ hb _ => hβ r s a b' ha hb) (by rw [hmd_ps]; exact hP)
    (by rw [hmd_ts]; exact hTr) (by rw [hmd_ps]; exact hWP)
    (by rw [hmd_ts]; exact hWT) (by rw [hmd_ts, hmd_ps]; exact hside)
    (by rw [hmd_ps, hmd_ts]; exact hW) ?_ (fun q hq => ?_)
    (rowsBounded_boundB S _ T.md _ _ _ _ (hPB S ⟨hh, hn⟩) (hTB S ⟨hh, hn⟩)) ?_
  · have e : ((cCX T rb ubar : ℚ) : ℝ) = (LBase.cCB T ubar : ℝ)
        + ∑ q : Fin 2, ncl S.cls q * rb.G1R q := by
      simp only [cCX, hn, G1R_cast]
      push_cast
      rfl
    have e2 : ∀ q, (⟨T.fd, rb⟩ : FormDataB (Fin 2)).G1 S q 0 = T.fd.G1 S q 0 + rb.G1R q :=
      fun _ => rfl
    simp only [e, e2, mul_add, sum_add_distrib]
    linarith [hc]
  · have e2 : ∀ a, (⟨T.fd, rb⟩ : FormDataB (Fin 2)).G1 S q a = T.fd.G1 S q a + rb.G1R q :=
      fun _ => rfl
    rw [hS1 q hq, e2, e2]
    ring
  · have h3 := (Rat.cast_lt (K := ℝ)).mpr (of_decide_eq_true hneg)
    have sP : (T.md.ps.map (FileTab.boundOf T.ps upP)).sum = ((upP.sum : ℤ) : ℝ) := by
      rw [hmd_ps, hps]; exact FileTab.boundOf_sum _ _ (by decide) (by rw [hlP]; decide)
    have sT : (T.md.ts.map (FileTab.boundOf T.ts upT)).sum = ((upT.sum : ℤ) : ℝ) := by
      rw [hmd_ts, hts]; exact FileTab.boundOf_sum _ _ (by decide) (by rw [hlT]; decide)
    rw [sP, sT]
    push_cast at h3 ⊢
    simp only [List.map_map, Function.comp_def, Rat.cast_intCast] at h3
    linarith

end D4Packing.CasePairs.Ladder.LRootB
