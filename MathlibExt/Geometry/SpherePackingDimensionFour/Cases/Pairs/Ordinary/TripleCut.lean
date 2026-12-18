/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ordinary.TripleEx
public import MathlibExt.Geometry.SpherePackingDimensionFour.MarkedBound.Bridge.CutTriples

/-!
# Triple rows on the cut box, as expressions on cells

`Charts.TripleChartsCut` has charts `(F, J)`, `J ⊆ {01, 02, 12, cut}`, whose marks run over the
part of the box `F` leaves free with `a + b + d ≤ 1` (`= 1` when the cut is in `J`): a polytope,
not a box. Here such a chart is covered by **cells**: a cell gives each mark `a` a lower and an
upper bound affine in the earlier marks (`Aff`), and its point is
`u_a = lo_a + z_i (hi_a − lo_a)` when the two bounds differ (a *swept* mark, one variable each,
in order), `u_a = lo_a` when they are equal; then the sides not in `J` take the next variables,
`−1 + z_j (cap + 1)`, as in `chartX`. Every chart point is polynomial in `z`, so the Kronecker
binding of `TripleEx` applies unchanged.

* `Cover`: the cells of a chart cover its marks (a statement in linear arithmetic, proved per file
  by the generator's case splits).
* `tripleChartsCut_of`: `TripleChartsCut` from a table of charts, each with cells that cover it and
  on each of which `R ≤ L` at the cell's point.
* `tripleBound_rowT_cut`: the bound of a triple row of a file on its domain, from the sums of its
  pieces on the cells.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.style.openClassical false

namespace D4Packing.CasePairs.Ordinary.TripleEx

open Finset D4Packing.MarkedBridge D4Packing.Marked PackedBernstein.Hom QE

/-! ## Cells -/

/-- An affine bound `c + a₀ u₀ + a₁ u₁` in the marks before the mark it bounds (for mark `0`
neither slope is read, for mark `1` only `a₀`). -/
structure Aff where
  /-- the constant -/
  c : ℚ
  /-- the slope on mark `0` -/
  a0 : ℚ
  /-- the slope on mark `1` -/
  a1 : ℚ
deriving DecidableEq

/-- The value of an affine bound at the earlier marks `p`, `q`. -/
noncomputable def Aff.ev (f : Aff) (p q : ℝ) : ℝ := (f.c : ℝ) + (f.a0 : ℝ) * p + (f.a1 : ℝ) * q

/-- The affine bound as an expression in the earlier marks `P`, `Q`. -/
def Aff.qe (f : Aff) (P Q : QE) : QE := .add (.add (.q f.c) (.mul (.q f.a0) P)) (.mul (.q f.a1) Q)

theorem Aff.ev_qe (f : Aff) (z : Fin 3 → ℝ) (P Q : QE) : (f.qe P Q).ev z = f.ev (P.ev z) (Q.ev z) :=
  by simp [Aff.qe, Aff.ev, QE.ev]

/-- A cell: the lower and upper bound of every mark. -/
structure Cell where
  /-- the lower bounds -/
  lo : Fin 3 → Aff
  /-- the upper bounds -/
  hi : Fin 3 → Aff

/-- The marks in a cell. -/
def InCell (c : Cell) (u : Fin 3 → ℝ) : Prop :=
  ((c.lo 0).ev 0 0 ≤ u 0 ∧ u 0 ≤ (c.hi 0).ev 0 0) ∧
    ((c.lo 1).ev (u 0) 0 ≤ u 1 ∧ u 1 ≤ (c.hi 1).ev (u 0) 0) ∧
    ((c.lo 2).ev (u 0) (u 1) ≤ u 2 ∧ u 2 ≤ (c.hi 2).ev (u 0) (u 1))

/-- Whether the mark `a` is swept (its bounds differ as data). -/
def Cell.sw (c : Cell) (a : Fin 3) : Bool := !decide (c.lo a = c.hi a)

/-- The number of `b < a` with `s b`. -/
def vidxB (s : Fin 3 → Bool) (a : Fin 3) : ℕ :=
  ((List.finRange 3).filter fun b => decide (b < a) && s b).length

/-- The number of `b` with `s b`. -/
def nswB (s : Fin 3 → Bool) : ℕ := ((List.finRange 3).filter fun b => s b).length

/-- The number of swept marks before `a`: the variable of a swept mark `a`. -/
def Cell.vidx (c : Cell) (a : Fin 3) : ℕ := vidxB c.sw a

/-- The number of swept marks. -/
def Cell.nsw (c : Cell) : ℕ := nswB c.sw

/-- The variable of a side `e` not in `J`: after the swept marks, in order. -/
def Cell.sidx (c : Cell) (J : Finset (Fin 4)) (e : Fin 3) : ℕ :=
  c.nsw + ((List.finRange 3).filter fun b => decide (b < e ∧ b.castSucc ∉ J)).length

/-- The cell's variables fit in three: swept marks plus sides not in `J`. -/
def Cell.fits (c : Cell) (J : Finset (Fin 4)) : Bool :=
  Nat.ble (c.nsw + ((List.finRange 3).filter fun b => decide (b.castSucc ∉ J)).length) 3

/-- The mark `a` on the cell, from the earlier marks `P`, `Q`. -/
def Cell.mkU (c : Cell) (a : Fin 3) (P Q : QE) : QE :=
  if c.sw a then
    .add ((c.lo a).qe P Q) (.mul (.v (c.vidx a)) (.add ((c.hi a).qe P Q)
      (.mul (.q (-1)) ((c.lo a).qe P Q))))
  else (c.lo a).qe P Q

/-- The marks on the cell. -/
def Cell.u0 (c : Cell) : QE := c.mkU 0 (.q 0) (.q 0)

/-- The marks on the cell. -/
def Cell.u1 (c : Cell) : QE := c.mkU 1 c.u0 (.q 0)

/-- The marks on the cell. -/
def Cell.u2 (c : Cell) : QE := c.mkU 2 c.u0 c.u1

/-- The marks on the cell, as a vector. -/
def Cell.U (c : Cell) : Fin 3 → QE := ![c.u0, c.u1, c.u2]

/-- The cap of the side `e` at the cell's marks. -/
def capC (b : Fin 3 → ℚ) (w : Fin 3 → Fin 3 → ℚ) (c : Cell) (e : Fin 3) : QE :=
  .add (.add (.q (b e)) (.mul (.q (w e (ends e).1)) (c.U (ends e).1)))
    (.mul (.q (w e (ends e).2)) (c.U (ends e).2))

/-- The cosine of the side `e` on the cell: its cap on `J`, else `−1 + z_j (cap + 1)`. -/
def chartXC (b : Fin 3 → ℚ) (w : Fin 3 → Fin 3 → ℚ) (J : Finset (Fin 4)) (c : Cell) (e : Fin 3) :
    QE :=
  if e.castSucc ∈ J then capC b w c e
  else .add (.q (-1)) (.mul (.v (c.sidx J e)) (.add (capC b w c e) (.q 1)))

/-- **The cells cover the chart `(F, J)`** of the box `hA` cut by `a + b + d ≤ 1`. -/
def Cover (hA : Fin 3 → ℚ) (F : Fin 3 → Option Bool) (J : Finset (Fin 4)) (cs : List Cell) :
    Prop :=
  ∀ u : Fin 3 → ℝ, (∀ a, 0 ≤ u a ∧ u a ≤ (hA a : ℝ)) → (∀ a, F a = some false → u a = 0) →
    (∀ a, F a = some true → u a = (hA a : ℝ)) → u 0 + u 1 + u 2 ≤ 1 →
      ((3 : Fin 4) ∈ J → u 0 + u 1 + u 2 = 1) → ∃ c ∈ cs, InCell c u

/-! ## The variables of a point of a cell -/

section Vars

theorem vidxB_inj : ∀ (s : Fin 3 → Bool) (a a' : Fin 3), s a = true → s a' = true →
    vidxB s a = vidxB s a' → a = a' := by decide

theorem vidxB_lt : ∀ (s : Fin 3 → Bool) (a : Fin 3), s a = true → vidxB s a < nswB s := by decide

theorem vidx_inj (c : Cell) (a a' : Fin 3) (h : c.sw a = true) (h' : c.sw a' = true)
    (e : c.vidx a = c.vidx a') : a = a' := vidxB_inj c.sw a a' h h' e

theorem vidx_lt (c : Cell) (a : Fin 3) (h : c.sw a = true) : c.vidx a < c.nsw :=
  vidxB_lt c.sw a h

theorem sidx_inj' : ∀ (J : Finset (Fin 4)) (e e' : Fin 3), e.castSucc ∉ J → e'.castSucc ∉ J →
    ((List.finRange 3).filter fun b => decide (b < e ∧ b.castSucc ∉ J)).length =
      ((List.finRange 3).filter fun b => decide (b < e' ∧ b.castSucc ∉ J)).length → e = e' := by
  decide

theorem sidxC_inj (c : Cell) (J : Finset (Fin 4)) (e e' : Fin 3) (he : e.castSucc ∉ J)
    (he' : e'.castSucc ∉ J) (h : c.sidx J e = c.sidx J e') : e = e' :=
  sidx_inj' J e e' he he' (Nat.add_left_cancel h)

theorem sidx_lt' : ∀ (n : ℕ) (J : Finset (Fin 4)) (e : Fin 3), e.castSucc ∉ J →
    n + ((List.finRange 3).filter fun b => decide (b.castSucc ∉ J)).length ≤ 3 →
      n + ((List.finRange 3).filter fun b => decide (b < e ∧ b.castSucc ∉ J)).length < 3 := by
  intro n J e he hn
  have key : ∀ (J : Finset (Fin 4)) (e : Fin 3), e.castSucc ∉ J →
      ((List.finRange 3).filter fun b => decide (b < e ∧ b.castSucc ∉ J)).length <
        ((List.finRange 3).filter fun b => decide (b.castSucc ∉ J)).length := by decide
  have := key J e he
  omega

theorem sidxC_lt (c : Cell) (J : Finset (Fin 4)) (hf : c.fits J = true) (e : Fin 3)
    (he : e.castSucc ∉ J) : c.sidx J e < 3 :=
  sidx_lt' c.nsw J e he (Nat.le_of_ble_eq_true hf)

theorem nsw_le_sidx (c : Cell) (J : Finset (Fin 4)) (e : Fin 3) : c.nsw ≤ c.sidx J e :=
  Nat.le_add_right _ _

/-- The variables of a point `(x, u)` of a cell. -/
noncomputable def zC (c : Cell) (J : Finset (Fin 4)) (capR : Fin 3 → ℝ) (x u : Fin 3 → ℝ)
    (i : Fin 3) : ℝ :=
  (∑ a, if c.sw a = true ∧ c.vidx a = i then
      (u a - (c.lo a).ev (if a = 0 then 0 else u 0) (if a = 2 then u 1 else 0)) /
        ((c.hi a).ev (if a = 0 then 0 else u 0) (if a = 2 then u 1 else 0) -
          (c.lo a).ev (if a = 0 then 0 else u 0) (if a = 2 then u 1 else 0)) else 0) +
    ∑ e, if e.castSucc ∉ J ∧ c.sidx J e = i then (x e + 1) / (capR e + 1) else 0

end Vars

section Point

variable (c : Cell) (J : Finset (Fin 4)) (capR : Fin 3 → ℝ) (x u : Fin 3 → ℝ)

/-- The earlier marks of `a`, as read by its bounds. -/
noncomputable def pre0 (u : Fin 3 → ℝ) (a : Fin 3) : ℝ := if a = 0 then 0 else u 0

/-- The earlier marks of `a`, as read by its bounds. -/
noncomputable def pre1 (u : Fin 3 → ℝ) (a : Fin 3) : ℝ := if a = 2 then u 1 else 0

theorem zC_sw {a : Fin 3} (ha : c.sw a = true) (i : Fin 3) (hi : c.vidx a = i) :
    zC c J capR x u i = (u a - (c.lo a).ev (pre0 u a) (pre1 u a)) /
      ((c.hi a).ev (pre0 u a) (pre1 u a) - (c.lo a).ev (pre0 u a) (pre1 u a)) := by
  unfold zC pre0 pre1
  rw [sum_eq_single a, if_pos ⟨ha, hi⟩, Fintype.sum_eq_zero, add_zero]
  · intro e
    rw [ite_eq_right_iff]
    rintro ⟨-, he⟩
    exfalso
    have := vidx_lt c a ha
    have := nsw_le_sidx c J e
    omega
  · intro a' _ ha'
    rw [ite_eq_right_iff]
    rintro ⟨h1, h2⟩
    exact absurd (vidx_inj c a' a h1 ha (by omega)) ha'
  · simp

theorem zC_side {e : Fin 3} (he : e.castSucc ∉ J) (i : Fin 3) (hi : c.sidx J e = i) :
    zC c J capR x u i = (x e + 1) / (capR e + 1) := by
  unfold zC
  rw [Fintype.sum_eq_zero, zero_add, sum_eq_single e, if_pos ⟨he, hi⟩]
  · intro e' _ he'
    rw [ite_eq_right_iff]
    rintro ⟨h1, h2⟩
    exact absurd (sidxC_inj c J e' e h1 he (by omega)) he'
  · simp
  · intro a
    rw [ite_eq_right_iff]
    rintro ⟨h1, h2⟩
    exfalso
    have := vidx_lt c a h1
    have := nsw_le_sidx c J e
    omega

theorem vidx_lt_three (hf : c.fits J = true) (a : Fin 3) (h : c.sw a = true) : c.vidx a < 3 := by
  have h1 := vidx_lt c a h
  have h2 := Nat.le_of_ble_eq_true hf
  simp only [Cell.nsw] at h1 h2 ⊢
  unfold Cell.vidx at h1 ⊢
  omega

theorem zv_of_lt (z : Fin 3 → ℝ) (i : ℕ) (hi : i < 3) : zv z i = z ⟨i, hi⟩ := by
  have := zv_eq z ⟨i, hi⟩; simpa using this

theorem ev_mkU (a : Fin 3) (P Q : QE) (z : Fin 3 → ℝ) :
    (c.mkU a P Q).ev z = if c.sw a then (c.lo a).ev (P.ev z) (Q.ev z) +
        zv z (c.vidx a) * ((c.hi a).ev (P.ev z) (Q.ev z) - (c.lo a).ev (P.ev z) (Q.ev z))
      else (c.lo a).ev (P.ev z) (Q.ev z) := by
  unfold Cell.mkU
  split_ifs <;> simp only [QE.ev, Aff.ev_qe] <;> ring

/-- A mark of a cell at its variables: from the earlier marks, the mark itself. -/
theorem ev_mkU_eq (hf : c.fits J = true) (hu : InCell c u) (a : Fin 3) (P Q : QE)
    (hlo : (c.lo a).ev (pre0 u a) (pre1 u a) ≤ u a) (hhi : u a ≤ (c.hi a).ev (pre0 u a) (pre1 u a))
    (hP : P.ev (zC c J capR x u) = pre0 u a) (hQ : Q.ev (zC c J capR x u) = pre1 u a) :
    (c.mkU a P Q).ev (zC c J capR x u) = u a := by
  rw [ev_mkU, hP, hQ]
  split_ifs with hs
  · rw [zv_of_lt _ _ (vidx_lt_three c J hf a hs), zC_sw c J capR x u hs _ rfl]
    by_cases hz : (c.hi a).ev (pre0 u a) (pre1 u a) - (c.lo a).ev (pre0 u a) (pre1 u a) = 0
    · rw [hz, mul_zero, add_zero]; linarith
    · field_simp; ring
  · have he : c.lo a = c.hi a := by simpa [Cell.sw] using hs
    rw [he] at hlo ⊢; linarith

theorem ev_U (hf : c.fits J = true) (hu : InCell c u) :
    c.u0.ev (zC c J capR x u) = u 0 ∧ c.u1.ev (zC c J capR x u) = u 1 ∧
      c.u2.ev (zC c J capR x u) = u 2 := by
  obtain ⟨⟨l0, h0⟩, ⟨l1, h1⟩, ⟨l2, h2⟩⟩ := hu
  have e0 : c.u0.ev (zC c J capR x u) = u 0 :=
    ev_mkU_eq c J capR x u hf ⟨⟨l0, h0⟩, ⟨l1, h1⟩, ⟨l2, h2⟩⟩ 0 _ _ (by simpa [pre0, pre1] using l0)
      (by simpa [pre0, pre1] using h0) (by simp [QE.ev, pre0]) (by simp [QE.ev, pre1])
  have e1 : c.u1.ev (zC c J capR x u) = u 1 :=
    ev_mkU_eq c J capR x u hf ⟨⟨l0, h0⟩, ⟨l1, h1⟩, ⟨l2, h2⟩⟩ 1 _ _ (by simpa [pre0, pre1] using l1)
      (by simpa [pre0, pre1] using h1) (by simp [pre0, e0]) (by simp [QE.ev, pre1])
  refine ⟨e0, e1, ?_⟩
  exact ev_mkU_eq c J capR x u hf ⟨⟨l0, h0⟩, ⟨l1, h1⟩, ⟨l2, h2⟩⟩ 2 _ _
    (by simpa [pre0, pre1] using l2) (by simpa [pre0, pre1] using h2) (by simp [pre0, e0])
    (by simp [pre1, e1])

end Point

theorem U_ev (c : Cell) (z : Fin 3 → ℝ) (a : Fin 3) :
    (c.U a).ev z = ![c.u0.ev z, c.u1.ev z, c.u2.ev z] a := by
  fin_cases a <;> rfl

/-- The cap of the side `e` of `Charts.triW4`, and of the cut side. -/
theorem cap_triW4 (b : Fin 3 → ℝ) (w : Fin 3 → Fin 3 → ℝ) (u : Fin 3 → ℝ) (e : Fin 3) :
    Charts.cap (Charts.b4 (b 0) (b 1) (b 2))
      (Charts.triW4 (w 0 0) (w 0 1) (w 1 0) (w 1 2) (w 2 1) (w 2 2)) u e.castSucc =
      b e + w e (ends e).1 * u (ends e).1 + w e (ends e).2 * u (ends e).2 := by
  fin_cases e <;> simp [Charts.cap, Charts.triW4, Charts.b4, ends, Fin.sum_univ_three] <;> ring

theorem cap_cut (b01 b02 b12 w01 w10 w02 w20 w12 w21 : ℝ) (u : Fin 3 → ℝ) :
    Charts.cap (Charts.b4 b01 b02 b12) (Charts.triW4 w01 w10 w02 w20 w12 w21) u 3 =
      2 - u 0 - u 1 - u 2 := by
  simp [Charts.cap, Charts.triW4, Charts.b4, Fin.sum_univ_three]; ring

/-- **The cut chart conditions from cells.** A table of charts `(F, J, cells)` that lists every
chart, whose cells cover their charts and fit in three variables: if `R ≤ L` at the point of every
cell for every `z` in the unit cube where the Gram determinant is `≥ 0`, `TripleChartsCut`
holds. -/
theorem tripleChartsCut_of (hA b : Fin 3 → ℚ) (w : Fin 3 → Fin 3 → ℚ) (L : ℝ)
    (R : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (tab : List ((Fin 3 → Option Bool) × Finset (Fin 4) × List Cell))
    (hcomp : ∀ (F : Fin 3 → Option Bool) (J : Finset (Fin 4)), J.card = Charts.nfree F →
      ∃ q ∈ tab, q.1 = F ∧ q.2.1 = J)
    (hcov : ∀ q ∈ tab, Cover hA q.1 q.2.1 q.2.2)
    (hfit : ∀ q ∈ tab, ∀ c ∈ q.2.2, c.fits q.2.1 = true)
    (H : ∀ q ∈ tab, ∀ c ∈ q.2.2, ∀ z : Fin 3 → ℝ, (∀ i, z i ∈ Set.Icc 0 1) →
      0 ≤ Charts.gram (fun e => (chartXC b w q.2.1 c e).ev z) →
        R ((chartXC b w q.2.1 c 0).ev z) ((chartXC b w q.2.1 c 1).ev z)
          ((chartXC b w q.2.1 c 2).ev z) (c.u0.ev z) (c.u1.ev z) (c.u2.ev z) ≤ L) :
    Charts.TripleChartsCut (hA 0) (hA 1) (hA 2) (b 0) (b 1) (b 2) (w 0 0) (w 0 1) (w 1 0)
      (w 1 2) (w 2 1) (w 2 2) L R := by
  intro F J hJ p hp h3 hg
  obtain ⟨q, hq, hqF, hqJ⟩ := hcomp F J hJ
  obtain ⟨⟨hu, hx⟩, hF0, hF1, hJp⟩ := hp
  set bR : Fin 3 → ℝ := fun e => (b e : ℝ)
  set wR : Fin 3 → Fin 3 → ℝ := fun e a => (w e a : ℝ)
  have hcapS : ∀ e : Fin 3, Charts.cap (Charts.b4 (b 0 : ℝ) (b 1) (b 2))
      (Charts.triW4 (w 0 0 : ℝ) (w 0 1) (w 1 0) (w 1 2) (w 2 1) (w 2 2)) p.2 e.castSucc =
      bR e + wR e (ends e).1 * p.2 (ends e).1 + wR e (ends e).2 * p.2 (ends e).2 :=
    fun e => cap_triW4 bR wR p.2 e
  set capR : Fin 3 → ℝ := fun e => bR e + wR e (ends e).1 * p.2 (ends e).1
    + wR e (ends e).2 * p.2 (ends e).2
  have hsum : p.2 0 + p.2 1 + p.2 2 ≤ 1 := by
    have := (hx 3).2
    rw [cap_cut, h3] at this; linarith
  have hsum1 : (3 : Fin 4) ∈ J → p.2 0 + p.2 1 + p.2 2 = 1 := fun h => by
    have := hJp 3 h
    rw [cap_cut, h3] at this; linarith
  have hbox : ∀ a, 0 ≤ p.2 a ∧ p.2 a ≤ (hA a : ℝ) := fun a => by
    have := hu a; fin_cases a <;> simpa using this
  have hF1' : ∀ a, F a = some true → p.2 a = (hA a : ℝ) := fun a ha => by
    have := hF1 a ha; fin_cases a <;> simpa using this
  rw [← hqF, ← hqJ] at *
  obtain ⟨c, hc, hin⟩ := hcov q hq p.2 hbox hF0 hF1' hsum hsum1
  have hf := hfit q hq c hc
  set x3 : Fin 3 → ℝ := fun e => p.1 e.castSucc
  set z := zC c q.2.1 capR x3 p.2
  obtain ⟨e0, e1, e2⟩ := ev_U c q.2.1 capR x3 p.2 hf hin
  have hU : ∀ a, (c.U a).ev z = p.2 a := fun a => by
    rw [U_ev]
    fin_cases a
    · simpa using e0
    · simpa using e1
    · simpa using e2
  have hX : ∀ e : Fin 3, (chartXC b w q.2.1 c e).ev z = p.1 e.castSucc := by
    intro e
    have hcp : (capC b w c e).ev z = capR e := by
      simp only [capC, QE.ev, hU, capR, bR, wR]
    unfold chartXC
    split_ifs with he
    · rw [hcp, hJp _ he, hcapS]
    · simp only [QE.ev]
      rw [hcp, zv_of_lt _ _ (sidxC_lt c q.2.1 hf e he),
        show z ⟨c.sidx q.2.1 e, sidxC_lt c q.2.1 hf e he⟩ = (x3 e + 1) / (capR e + 1) from
          zC_side c q.2.1 capR x3 p.2 he _ rfl]
      simp only [x3]
      have hxe := hx e.castSucc
      rw [hcapS] at hxe
      by_cases hz : capR e + 1 = 0
      · rw [hz, div_zero, zero_mul]; push_cast; linarith [hxe.1, hxe.2]
      · field_simp; ring
  have hz : ∀ i, z i ∈ Set.Icc 0 1 := by
    intro i
    change zC c q.2.1 capR x3 p.2 i ∈ _
    by_cases h1 : ∃ a, c.sw a = true ∧ c.vidx a = i
    · obtain ⟨a, ha, hi⟩ := h1
      rw [zC_sw c q.2.1 capR x3 p.2 ha i hi]
      have hin' := hin
      obtain ⟨⟨l0, h0⟩, ⟨l1, h1⟩, ⟨l2, h2⟩⟩ := hin'
      have hl : (c.lo a).ev (pre0 p.2 a) (pre1 p.2 a) ≤ p.2 a ∧
          p.2 a ≤ (c.hi a).ev (pre0 p.2 a) (pre1 p.2 a) := by
        fin_cases a <;> simp_all [pre0, pre1]
      exact ⟨div_nonneg (by linarith) (by linarith),
        div_le_one_of_le₀ (by linarith) (by linarith)⟩
    · by_cases h2 : ∃ e : Fin 3, e.castSucc ∉ q.2.1 ∧ c.sidx q.2.1 e = i
      · obtain ⟨e, he, hi⟩ := h2
        rw [zC_side c q.2.1 capR x3 p.2 he i hi]
        have hxe := hx e.castSucc
        rw [hcapS] at hxe
        exact ⟨div_nonneg (by linarith [hxe.1]) (by linarith [hxe.1, hxe.2]),
          div_le_one_of_le₀ (by linarith [hxe.2]) (by linarith [hxe.1, hxe.2])⟩
      · push Not at h1 h2
        have : zC c q.2.1 capR x3 p.2 i = 0 := by
          unfold zC
          rw [Fintype.sum_eq_zero, Fintype.sum_eq_zero, add_zero]
          · intro e; rw [ite_eq_right_iff]; rintro ⟨h, h'⟩; exact absurd h' (h2 e h)
          · intro a; rw [ite_eq_right_iff]; rintro ⟨h, h'⟩; exact absurd h' (h1 a h)
        rw [this]; exact ⟨le_refl _, zero_le_one⟩
  have hgz : 0 ≤ Charts.gram (fun e => (chartXC b w q.2.1 c e).ev z) := by
    have : (fun e => (chartXC b w q.2.1 c e).ev z) = ![p.1 0, p.1 1, p.1 2] := by
      funext e; rw [hX]; fin_cases e <;> rfl
    rw [this]; exact hg
  have key := H q hq c hc z hz hgz
  rw [hX, hX, hX, e0, e1, e2] at key
  exact key

/-! ## The triple rows of a file on the cut box -/

section Rows

variable {c : ℕ} (T : FileTab c) (ubar : Fin c → ℚ)

/-- The pieces of `L − rowT` on the cell `cl` of a chart with tight sides `J`. -/
def rowPiecesC (t : Fin c × Fin c × Fin c) (L : ℚ) (b : Fin 3 → ℚ) (w : Fin 3 → Fin 3 → ℚ)
    (J : Finset (Fin 4)) (cl : Cell) : List QE :=
  pieces T ubar t L (chartXC b w J cl 0) (chartXC b w J cl 1) (chartXC b w J cl 2) cl.u0 cl.u1
    cl.u2

/-- **The bound of a triple row of the file on its domain** (`TripleBound`, marks cut by
`a + b + d ≤ 1`), from the sums of its pieces on the cells of a table of cut charts. -/
theorem tripleBound_rowT_cut {ι : Type} [Fintype ι] (S : System (Fin c) ι)
    (hh : ∀ r, S.h r = ubar r) (hn : ∀ r, ncl S.cls r = T.n.getD r 0)
    (t : Fin c × Fin c × Fin c) (L : ℚ) (hA b : Fin 3 → ℚ) (w : Fin 3 → Fin 3 → ℚ)
    (tab : List ((Fin 3 → Option Bool) × Finset (Fin 4) × List Cell))
    (hcomp : ∀ (F : Fin 3 → Option Bool) (J : Finset (Fin 4)), J.card = Charts.nfree F →
      ∃ q ∈ tab, q.1 = F ∧ q.2.1 = J)
    (hcov : ∀ q ∈ tab, Cover hA q.1 q.2.1 q.2.2)
    (hfit : ∀ q ∈ tab, ∀ cl ∈ q.2.2, cl.fits q.2.1 = true)
    (H : ∀ q ∈ tab, ∀ cl ∈ q.2.2, ∀ z : Fin 3 → ℝ, (∀ i, z i ∈ Set.Icc 0 1) →
      0 ≤ Charts.gram (fun e => (chartXC b w q.2.1 cl e).ev z) →
        0 ≤ ((rowPiecesC T ubar t L b w q.2.1 cl).map (ev z)).sum) :
    Charts.TripleBound (hA 0) (hA 1) (hA 2) (b 0) (b 1) (b 2) (w 0 0) (w 0 1) (w 1 0) (w 1 2)
      (w 2 1) (w 2 2) L (rowT S T.fd T.md t) := by
  obtain ⟨A, B0, B1, B2, hR⟩ := rowT_affT T S t
  refine Charts.tripleBound_of_cut A B0 B1 B2 hR ?_
  refine tripleChartsCut_of hA b w L _ tab hcomp hcov hfit fun q hq cl hc z hz hg => ?_
  have := H q hq cl hc z hz hg
  rw [rowPiecesC, sum_pieces T ubar S z hh hn] at this
  linarith

end Rows

end D4Packing.CasePairs.Ordinary.TripleEx
