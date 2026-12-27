/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ordinary.TripleCut
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.TripleSym

/-!
# Cut triple charts one at a time: box charts where they hold, cut cells elsewhere

`TripleCut.tripleBound_rowT_cut` wants every chart `(F, J)` of a triple type cut into cells. When the
three marks can only just pass `a + b + d = 1`, most charts hold on the whole mark box, and only
the charts with no mark at `0` need cells. `CutOK` is the condition of **one** chart of the cut
domain, so that a file can mix:

* `cutOK_of_box`: a box chart (`ChartOK`);
* `cutOK_of_cells`: cells that cover the chart (`Cover`), with `R ≤ L` on each;
* `cutOK_zero_cut`, `cutOK_ones`: charts with no point at all;
* `cutOK_swap01`, `cutOK_swap12`: the vertex swaps of a triple of one class.

`tripleBound_of_cutOK` puts the charts together.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.style.openClassical false

namespace D4Packing.CasePairs.T2a.CutMix

open Finset D4Packing.MarkedBridge D4Packing.MarkedBridge.Charts
open D4Packing.CasePairs.Ordinary D4Packing.CasePairs.Ordinary.TripleEx
open D4Packing.CasePairs.T2a QE
open scoped Classical

/-- The cap of the side `e` at the marks `u`. -/
def capS (b : Fin 3 → ℝ) (w : Fin 3 → Fin 3 → ℝ) (u : Fin 3 → ℝ) (e : Fin 3) : ℝ :=
  b e + w e (ends e).1 * u (ends e).1 + w e (ends e).2 * u (ends e).2

/-- `R ≤ L` on the chart `(F, J)` of the cut domain (`3 ∈ J`: the marks add up to `1`). -/
def CutOK (h b : Fin 3 → ℝ) (w : Fin 3 → Fin 3 → ℝ) (L : ℝ)
    (R : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (F : Fin 3 → Option Bool) (J : Finset (Fin 4)) : Prop :=
  ∀ x u : Fin 3 → ℝ, (∀ a, 0 ≤ u a ∧ u a ≤ h a) → (∀ a, F a = some false → u a = 0) →
    (∀ a, F a = some true → u a = h a) → (∀ e, -1 ≤ x e ∧ x e ≤ capS b w u e) →
    (∀ e : Fin 3, e.castSucc ∈ J → x e = capS b w u e) → u 0 + u 1 + u 2 ≤ 1 →
    ((3 : Fin 4) ∈ J → u 0 + u 1 + u 2 = 1) → 0 ≤ gram x →
      R (x 0) (x 1) (x 2) (u 0) (u 1) (u 2) ≤ L

/-- **The bound of a triple row on the cut box from its charts.** -/
theorem tripleBound_of_cutOK {h b : Fin 3 → ℝ} {w : Fin 3 → Fin 3 → ℝ} {L : ℝ}
    {R : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ} (A B0 B1 B2 : ℝ → ℝ → ℝ → ℝ)
    (hR : ∀ X Y Z a b d, R X Y Z a b d = A X Y Z + B0 X Y Z * a + B1 X Y Z * b + B2 X Y Z * d)
    (H : ∀ (F : Fin 3 → Option Bool) (J : Finset (Fin 4)), J.card = nfree F →
      CutOK h b w L R F J) :
    TripleBound (h 0) (h 1) (h 2) (b 0) (b 1) (b 2) (w 0 0) (w 0 1) (w 1 0) (w 1 2) (w 2 1)
      (w 2 2) L R := by
  refine tripleBound_of_cut A B0 B1 B2 hR fun F J hJ p hp h3 hg => ?_
  obtain ⟨⟨hu, hx⟩, hF0, hF1, hJp⟩ := hp
  have hcap : ∀ e : Fin 3, cap (b4 (b 0) (b 1) (b 2))
      (triW4 (w 0 0) (w 0 1) (w 1 0) (w 1 2) (w 2 1) (w 2 2)) p.2 e.castSucc = capS b w p.2 e :=
    fun e => cap_triW4 b w p.2 e
  refine H F J hJ (fun e => p.1 e.castSucc) p.2 (fun a => ?_) hF0 (fun a ha => ?_) (fun e => ?_)
    (fun e he => ?_) ?_ (fun h => ?_) ?_
  · have := hu a; fin_cases a <;> simpa using this
  · have := hF1 a ha; fin_cases a <;> simpa using this
  · rw [← hcap]; exact hx e.castSucc
  · rw [← hcap]; exact hJp _ he
  · have := (hx 3).2
    rw [cap_cut, h3] at this; linarith
  · have := hJp 3 h
    rw [cap_cut, h3] at this; linarith
  · simpa [gram4, gram] using hg

/-- A chart that holds on the whole mark box holds on the cut domain. -/
theorem cutOK_of_box {h b : Fin 3 → ℝ} {w : Fin 3 → Fin 3 → ℝ} {L : ℝ}
    {R : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ} {F : Fin 3 → Option Bool} {J : Finset (Fin 4)}
    {J' : Finset (Fin 3)} (hJ : ∀ e ∈ J', e.castSucc ∈ J)
    (hOK : ChartOK h b (triW (w 0 0) (w 0 1) (w 1 0) (w 1 2) (w 2 1) (w 2 2)) L R F J') :
    CutOK h b w L R F J := by
  intro x u hu h0 h1 hx hJx _ _ hg
  have hcap : ∀ e, cap b (triW (w 0 0) (w 0 1) (w 1 0) (w 1 2) (w 2 1) (w 2 2)) u e =
      capS b w u e := fun e => cap_triW b w u e
  exact hOK (x, u) ⟨⟨hu, fun e => by rw [hcap]; exact hx e⟩, h0, h1,
    fun e he => by rw [hcap]; exact hJx e (hJ e he)⟩ hg

/-- **One cut chart from cells** that cover it, with `R ≤ L` at the point of every cell. -/
theorem cutOK_of_cells (hA b : Fin 3 → ℚ) (w : Fin 3 → Fin 3 → ℚ) {L : ℝ}
    {R : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ} {F : Fin 3 → Option Bool} {J : Finset (Fin 4)}
    {cs : List Cell} (hcov : Cover hA F J cs) (hfit : ∀ c ∈ cs, c.fits J = true)
    (H : ∀ c ∈ cs, ∀ z : Fin 3 → ℝ, (∀ i, z i ∈ Set.Icc 0 1) →
      0 ≤ gram (fun e => (chartXC b w J c e).ev z) →
        R ((chartXC b w J c 0).ev z) ((chartXC b w J c 1).ev z) ((chartXC b w J c 2).ev z)
          (c.u0.ev z) (c.u1.ev z) (c.u2.ev z) ≤ L) :
    CutOK (fun a => (hA a : ℝ)) (fun e => (b e : ℝ)) (fun e a => (w e a : ℝ)) L R F J := by
  intro x u hu h0 h1 hx hJx hs hs1 hg
  obtain ⟨c, hc, hin⟩ := hcov u hu h0 h1 hs hs1
  have hf := hfit c hc
  set capR : Fin 3 → ℝ := capS (fun e => (b e : ℝ)) (fun e a => (w e a : ℝ)) u with hcapR
  set z := zC c J capR x u with hzdef
  obtain ⟨e0, e1, e2⟩ := ev_U c J capR x u hf hin
  have hU : ∀ a, (c.U a).ev z = u a := fun a => by
    rw [U_ev]
    fin_cases a
    · simpa using e0
    · simpa using e1
    · simpa using e2
  have hX : ∀ e : Fin 3, (chartXC b w J c e).ev z = x e := by
    intro e
    have hcp : (capC b w c e).ev z = capR e := by
      simp only [capC, QE.ev, hU, hcapR, capS]
    unfold chartXC
    split_ifs with he
    · rw [hcp, hJx _ he]
    · simp only [QE.ev]
      rw [hcp, zv_of_lt _ _ (sidxC_lt c J hf e he),
        show z ⟨c.sidx J e, sidxC_lt c J hf e he⟩ = (x e + 1) / (capR e + 1) from
          zC_side c J capR x u he _ rfl]
      have hxe := hx e
      by_cases hz : capR e + 1 = 0
      · rw [hz, div_zero, zero_mul]; push_cast; linarith [hxe.1, hxe.2]
      · field_simp; ring
  have hz : ∀ i, z i ∈ Set.Icc 0 1 := by
    intro i
    change zC c J capR x u i ∈ _
    by_cases h1 : ∃ a, c.sw a = true ∧ c.vidx a = i
    · obtain ⟨a, ha, hi⟩ := h1
      rw [zC_sw c J capR x u ha i hi]
      have hin' := hin
      obtain ⟨⟨l0, h0⟩, ⟨l1, h1⟩, ⟨l2, h2⟩⟩ := hin'
      have hl : (c.lo a).ev (pre0 u a) (pre1 u a) ≤ u a ∧
          u a ≤ (c.hi a).ev (pre0 u a) (pre1 u a) := by
        fin_cases a <;> simp_all [pre0, pre1]
      exact ⟨div_nonneg (by linarith) (by linarith),
        div_le_one_of_le₀ (by linarith) (by linarith)⟩
    · by_cases h2 : ∃ e : Fin 3, e.castSucc ∉ J ∧ c.sidx J e = i
      · obtain ⟨e, he, hi⟩ := h2
        rw [zC_side c J capR x u he i hi]
        have hxe := hx e
        exact ⟨div_nonneg (by linarith [hxe.1]) (by linarith [hxe.1, hxe.2]),
          div_le_one_of_le₀ (by linarith [hxe.2]) (by linarith [hxe.1, hxe.2])⟩
      · push Not at h1 h2
        have : zC c J capR x u i = 0 := by
          unfold zC
          rw [Fintype.sum_eq_zero, Fintype.sum_eq_zero, add_zero]
          · intro e; rw [ite_eq_right_iff]; rintro ⟨h, h'⟩; exact absurd h' (h2 e h)
          · intro a; rw [ite_eq_right_iff]; rintro ⟨h, h'⟩; exact absurd h' (h1 a h)
        rw [this]; exact ⟨le_refl _, zero_le_one⟩
  have hgz : 0 ≤ gram (fun e => (chartXC b w J c e).ev z) := by
    rw [show (fun e => (chartXC b w J c e).ev z) = x from funext hX]; exact hg
  have key := H c hc z hz hgz
  rw [hX, hX, hX, e0, e1, e2] at key
  exact key

/-- **One cut chart of a triple row of a file** from its cells, each with the sum of the pieces of
`L − rowT` nonnegative on the cell. -/
theorem cutOK_rowT {c : ℕ} {ι : Type} [Fintype ι] (T : FileTab c) (ubar : Fin c → ℚ)
    (S : D4Packing.Marked.System (Fin c) ι)
    (hh : ∀ r, S.h r = ubar r) (hn : ∀ r, ncl S.cls r = T.n.getD r 0)
    (t : Fin c × Fin c × Fin c) (L : ℚ) (hA b : Fin 3 → ℚ) (w : Fin 3 → Fin 3 → ℚ)
    {F : Fin 3 → Option Bool} {J : Finset (Fin 4)} {cs : List Cell} (hcov : Cover hA F J cs)
    (hfit : ∀ c ∈ cs, c.fits J = true)
    (H : ∀ cl ∈ cs, ∀ z : Fin 3 → ℝ, (∀ i, z i ∈ Set.Icc 0 1) →
      0 ≤ gram (fun e => (chartXC b w J cl e).ev z) →
        0 ≤ ((rowPiecesC T ubar t L b w J cl).map (QE.ev z)).sum) :
    CutOK (fun a => (hA a : ℝ)) (fun e => (b e : ℝ)) (fun e a => (w e a : ℝ)) L
      (rowT S T.fd T.md t) F J :=
  cutOK_of_cells hA b w hcov hfit fun cl hc z hz hg => by
    have := H cl hc z hz hg
    rw [rowPiecesC, sum_pieces T ubar S z hh hn] at this
    linarith

/-- With a mark at `0` and the others at most `h < 1/2`, the marks cannot add up to `1`. -/
theorem cutOK_zero_cut {h : ℝ} {b : Fin 3 → ℝ} {w : Fin 3 → Fin 3 → ℝ} {L : ℝ}
    {R : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ} {F : Fin 3 → Option Bool} {J : Finset (Fin 4)}
    (hh : 2 * h < 1) (hF : ∃ a, F a = some false) (hJ : (3 : Fin 4) ∈ J) :
    CutOK (fun _ => h) b w L R F J := by
  intro x u hu h0 _ _ _ _ hs _
  exfalso
  obtain ⟨a, ha⟩ := hF
  have hz := h0 a ha
  have h1 := hs hJ
  have b0 := hu 0
  have b1 := hu 1
  have b2 := hu 2
  fin_cases a <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hz <;> linarith

/-- When `3 h > 1` the chart with every mark at `h` has no point on the cut domain. -/
theorem cutOK_ones {h : ℝ} {b : Fin 3 → ℝ} {w : Fin 3 → Fin 3 → ℝ} {L : ℝ}
    {R : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ} {F : Fin 3 → Option Bool} {J : Finset (Fin 4)}
    (hh : 1 < 3 * h) (hF : ∀ a, F a = some true) : CutOK (fun _ => h) b w L R F J := by
  intro x u _ _ h1 _ _ hs _ _
  exfalso
  have := h1 0 (hF 0)
  have := h1 1 (hF 1)
  have := h1 2 (hF 2)
  linarith

/-- `(0 ↔ 1)` on the sides `01, 02, 12` and the cut. -/
def swap01J4 (J : Finset (Fin 4)) : Finset (Fin 4) := J.image ![0, 2, 1, 3]

/-- `(1 ↔ 2)` on the sides `01, 02, 12` and the cut. -/
def swap12J4 (J : Finset (Fin 4)) : Finset (Fin 4) := J.image ![1, 0, 2, 3]

theorem mem_swap01J4 : ∀ (J : Finset (Fin 4)) (e : Fin 4),
    e ∈ swap01J4 J → (![0, 2, 1, 3] : Fin 4 → Fin 4) e ∈ J := by
  unfold swap01J4; decide

theorem mem_swap12J4 : ∀ (J : Finset (Fin 4)) (e : Fin 4),
    e ∈ swap12J4 J → (![1, 0, 2, 3] : Fin 4 → Fin 4) e ∈ J := by
  unfold swap12J4; decide

theorem cutOK_swap01 {h b w L : ℝ} {R : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ}
    (hR : ∀ X Y Z A B D, R X Z Y B A D = R X Y Z A B D)
    {F : Fin 3 → Option Bool} {J : Finset (Fin 4)}
    (hOK : CutOK (fun _ => h) (fun _ => b) (fun _ _ => w) L R (swap01F F) (swap01J4 J)) :
    CutOK (fun _ => h) (fun _ => b) (fun _ _ => w) L R F J := by
  intro x u hu h0 h1 hx hJx hs hs1 hg
  have c0 := hx 0
  have c1 := hx 1
  have c2 := hx 2
  simp only [capS, ends, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at c0 c1 c2
  have key := hOK ![x 0, x 2, x 1] ![u 1, u 0, u 2]
    (fun a => by fin_cases a <;> simp <;> exact hu _)
    (fun a ha => by
      fin_cases a
      · exact h0 1 ha
      · exact h0 0 ha
      · exact h0 2 ha)
    (fun a ha => by
      fin_cases a
      · exact h1 1 ha
      · exact h1 0 ha
      · exact h1 2 ha)
    (fun e => by
      fin_cases e <;> simp [capS, ends] <;> constructor <;>
        linarith [c0.1, c0.2, c1.1, c1.2, c2.1, c2.2])
    (fun e he => by
      have hm := mem_swap01J4 J e.castSucc he
      fin_cases e
      · have := hJx 0 hm
        simp [capS, ends] at this ⊢; linarith
      · have := hJx 2 hm
        simp [capS, ends] at this ⊢; linarith
      · have := hJx 1 hm
        simp [capS, ends] at this ⊢; linarith)
    (by simp; linarith)
    (fun h3 => by
      have := hs1 (mem_swap01J4 J 3 h3)
      simp; linarith)
    (by simp only [gram, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons] at hg ⊢
        linarith)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] at key
  rwa [hR] at key

theorem cutOK_swap12 {h b w L : ℝ} {R : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ}
    (hR : ∀ X Y Z A B D, R Y X Z A D B = R X Y Z A B D)
    {F : Fin 3 → Option Bool} {J : Finset (Fin 4)}
    (hOK : CutOK (fun _ => h) (fun _ => b) (fun _ _ => w) L R (swap12F F) (swap12J4 J)) :
    CutOK (fun _ => h) (fun _ => b) (fun _ _ => w) L R F J := by
  intro x u hu h0 h1 hx hJx hs hs1 hg
  have c0 := hx 0
  have c1 := hx 1
  have c2 := hx 2
  simp only [capS, ends, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at c0 c1 c2
  have key := hOK ![x 1, x 0, x 2] ![u 0, u 2, u 1]
    (fun a => by fin_cases a <;> simp <;> exact hu _)
    (fun a ha => by
      fin_cases a
      · exact h0 0 ha
      · exact h0 2 ha
      · exact h0 1 ha)
    (fun a ha => by
      fin_cases a
      · exact h1 0 ha
      · exact h1 2 ha
      · exact h1 1 ha)
    (fun e => by
      fin_cases e <;> simp [capS, ends] <;> constructor <;>
        linarith [c0.1, c0.2, c1.1, c1.2, c2.1, c2.2])
    (fun e he => by
      have hm := mem_swap12J4 J e.castSucc he
      fin_cases e
      · have := hJx 1 hm
        simp [capS, ends] at this ⊢; linarith
      · have := hJx 0 hm
        simp [capS, ends] at this ⊢; linarith
      · have := hJx 2 hm
        simp [capS, ends] at this ⊢; linarith)
    (by simp; linarith)
    (fun h3 => by
      have := hs1 (mem_swap12J4 J 3 h3)
      simp; linarith)
    (by simp only [gram, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons] at hg ⊢
        linarith)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] at key
  rwa [hR] at key

/-- **One class, `1/3 < h < 1/2`: the triple bound from box charts and cut charts.** The charts
with a mark at `0` are box charts; the others are charts of the cut domain. -/
theorem tripleBound_mix {h b w L : ℝ} {R : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ}
    (A B0 B1 B2 : ℝ → ℝ → ℝ → ℝ)
    (hR : ∀ X Y Z a b d, R X Y Z a b d = A X Y Z + B0 X Y Z * a + B1 X Y Z * b + B2 X Y Z * d)
    (hh : 2 * h < 1)
    (hbox : ∀ (F : Fin 3 → Option Bool) (J : Finset (Fin 3)), J.card = nfree F →
      (∃ a, F a = some false) → ChartOK ![h, h, h] ![b, b, b] (triW w w w w w w) L R F J)
    (hcut : ∀ (F : Fin 3 → Option Bool) (J : Finset (Fin 4)), J.card = nfree F →
      (∀ a, F a ≠ some false) → CutOK (fun _ => h) (fun _ => b) (fun _ _ => w) L R F J) :
    TripleBound h h h b b b w w w w w w L R := by
  refine tripleBound_of_cutOK (h := fun _ => h) (b := fun _ => b) (w := fun _ _ => w) A B0 B1 B2
    hR fun F J hJ => ?_
  by_cases hF : ∃ a, F a = some false
  · by_cases h3 : (3 : Fin 4) ∈ J
    · exact cutOK_zero_cut hh hF h3
    · have key : ∀ J : Finset (Fin 4), (3 : Fin 4) ∉ J →
          (univ.filter fun e : Fin 3 => e.castSucc ∈ J).card = J.card := by decide
      have e1 : (![h, h, h] : Fin 3 → ℝ) = fun _ => h := by funext a; fin_cases a <;> rfl
      have e2 : (![b, b, b] : Fin 3 → ℝ) = fun _ => b := by funext a; fin_cases a <;> rfl
      have hb := hbox F (univ.filter fun e : Fin 3 => e.castSucc ∈ J)
        (Eq.trans (by convert key J h3) hJ) hF
      rw [e1, e2] at hb
      exact cutOK_of_box (w := fun _ _ => w) (fun e he => (mem_filter.1 he).2) hb
  · push Not at hF
    exact hcut F J hJ hF

/-! ## Subsets of `Fin 4` by size -/

theorem finset_fin4_card_1 : ∀ J : Finset (Fin 4), J.card = 1 →
    J = {0} ∨ J = {1} ∨ J = {2} ∨ J = {3} := by decide

theorem finset_fin4_card_2 : ∀ J : Finset (Fin 4), J.card = 2 →
    J = {0, 1} ∨ J = {0, 2} ∨ J = {0, 3} ∨ J = {1, 2} ∨ J = {1, 3} ∨ J = {2, 3} := by decide

theorem finset_fin4_card_3 : ∀ J : Finset (Fin 4), J.card = 3 →
    J = {0, 1, 2} ∨ J = {0, 1, 3} ∨ J = {0, 2, 3} ∨ J = {1, 2, 3} := by decide

end D4Packing.CasePairs.T2a.CutMix
