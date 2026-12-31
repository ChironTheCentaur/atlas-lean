/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ordinary.TripleCut

/-!
# Cut charts at a vertex whose mark bound is `0` (a pole class)

The cut-box analogue of `T2a/PoleCharts.lean`. If the mark of vertex `a` is bounded by `h_a = 0`,
every point of every chart has `u_a = 0`, so the chart `(F, J)` lies in the chart `(F', J')` with
`F' a = some false` (otherwise `F' = F`) for any `J' ⊆ J`. Hence `Charts.TripleChartsCut` needs
only the charts with `F a = some false`, which are the charts `FExPole.chartFExOKP` accepts at a
pole vertex.

* `mem_chart_pole`, `tripleChartsCut_of_poleCharts`: the reduction;
* `tripleChartsCutP_of`: `tripleChartsCut_of` with the table asked to list only those charts;
* `tripleBound_rowT_cutP`: `tripleBound_rowT_cut` likewise.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.style.openClassical false

namespace D4Packing.CasePairs.Ordinary.TripleEx

open Finset D4Packing.MarkedBridge D4Packing.Marked PackedBernstein.Hom QE

/-- A point of the chart `(F, J)` at a vertex with `h a = 0` is a point of the chart that fixes
that mark at `0`, with fewer tight sides. -/
theorem mem_chart_pole {h : Fin 3 → ℝ} {b : Fin 4 → ℝ} {w : Fin 4 → Fin 3 → ℝ}
    {F F' : Fin 3 → Option Bool} {J J' : Finset (Fin 4)} (a : Fin 3) (ha : h a = 0)
    (hFa : F' a = some false) (hF : ∀ a', a' ≠ a → F' a' = F a') (hJ : J' ⊆ J)
    {p : (Fin 4 → ℝ) × (Fin 3 → ℝ)} (hp : p ∈ Charts.chart h b w F J) :
    p ∈ Charts.chart h b w F' J' := by
  obtain ⟨hfeas, h0, h1, hJp⟩ := hp
  refine ⟨hfeas, fun a' ha' => ?_, fun a' ha' => ?_, fun e he => hJp e (hJ he)⟩
  · by_cases h' : a' = a
    · subst h'
      have := hfeas.1 a'
      rw [ha] at this
      exact le_antisymm this.2 this.1
    · exact h0 a' (by rw [← hF a' h']; exact ha')
  · by_cases h' : a' = a
    · subst h'; rw [hFa] at ha'; exact absurd ha' (by simp)
    · exact h1 a' (by rw [← hF a' h']; exact ha')

/-- Fixing one mark at `0` does not add free marks. -/
theorem nfree_update_le_cut (F : Fin 3 → Option Bool) (a : Fin 3) :
    Charts.nfree (Function.update F a (some false)) ≤ Charts.nfree F := by
  unfold Charts.nfree
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  by_cases h : x = a
  · subst h; simp at hx
  · rwa [Function.update_of_ne h] at hx

/-- **Pole reduction on the cut box.** At a vertex `a` with `h a = 0`, `TripleChartsCut` follows
from its charts with `F a = some false`. -/
theorem tripleChartsCut_of_poleCharts {h0 h1 h2 b01 b02 b12 w01 w10 w02 w20 w12 w21 L : ℝ}
    {R : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ} (a : Fin 3) (ha : (![h0, h1, h2] : Fin 3 → ℝ) a = 0)
    (H : ∀ (F : Fin 3 → Option Bool) (J : Finset (Fin 4)), F a = some false →
      J.card = Charts.nfree F →
      ∀ p ∈ Charts.chart ![h0, h1, h2] (Charts.b4 b01 b02 b12)
        (Charts.triW4 w01 w10 w02 w20 w12 w21) F J,
        p.1 3 = 1 → 0 ≤ Charts.gram4 p.1 → R (p.1 0) (p.1 1) (p.1 2) (p.2 0) (p.2 1) (p.2 2) ≤ L) :
    Charts.TripleChartsCut h0 h1 h2 b01 b02 b12 w01 w10 w02 w20 w12 w21 L R := by
  intro F J hJ p hp h3 hg
  obtain ⟨J', hJ'J, hJ'c⟩ := Finset.exists_subset_card_eq (s := J)
    (n := Charts.nfree (Function.update F a (some false)))
    (by rw [hJ]; exact nfree_update_le_cut F a)
  exact H _ J' (by simp) hJ'c p
    (mem_chart_pole a ha (by simp) (fun a' h => by simp [Function.update_of_ne h]) hJ'J hp) h3 hg

/-- **`tripleChartsCut_of` at a pole vertex.** As `tripleChartsCut_of`, but the table need only
list the charts with `F a = some false`, where `hA a = 0`. -/
theorem tripleChartsCutP_of (hA b : Fin 3 → ℚ) (w : Fin 3 → Fin 3 → ℚ) (L : ℝ)
    (R : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (a : Fin 3) (ha : (hA a : ℝ) = 0)
    (tab : List ((Fin 3 → Option Bool) × Finset (Fin 4) × List Cell))
    (hcomp : ∀ (F : Fin 3 → Option Bool) (J : Finset (Fin 4)), F a = some false →
      J.card = Charts.nfree F → ∃ q ∈ tab, q.1 = F ∧ q.2.1 = J)
    (hcov : ∀ q ∈ tab, Cover hA q.1 q.2.1 q.2.2)
    (hfit : ∀ q ∈ tab, ∀ c ∈ q.2.2, c.fits q.2.1 = true)
    (H : ∀ q ∈ tab, ∀ c ∈ q.2.2, ∀ z : Fin 3 → ℝ, (∀ i, z i ∈ Set.Icc 0 1) →
      0 ≤ Charts.gram (fun e => (chartXC b w q.2.1 c e).ev z) →
        R ((chartXC b w q.2.1 c 0).ev z) ((chartXC b w q.2.1 c 1).ev z)
          ((chartXC b w q.2.1 c 2).ev z) (c.u0.ev z) (c.u1.ev z) (c.u2.ev z) ≤ L) :
    Charts.TripleChartsCut (hA 0) (hA 1) (hA 2) (b 0) (b 1) (b 2) (w 0 0) (w 0 1) (w 1 0)
      (w 1 2) (w 2 1) (w 2 2) L R := by
  refine tripleChartsCut_of_poleCharts a (by fin_cases a <;> simpa using ha) ?_
  intro F J hFa hJ p hp h3 hg
  obtain ⟨q, hq, hqF, hqJ⟩ := hcomp F J hFa hJ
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

section Rows

variable {c : ℕ} (T : FileTab c) (ubar : Fin c → ℚ)

/-- **`tripleBound_rowT_cut` at a pole vertex** `a` (`hA a = 0`): the table lists only the charts
with `F a = some false`. -/
theorem tripleBound_rowT_cutP {ι : Type} [Fintype ι] (S : System (Fin c) ι)
    (hh : ∀ r, S.h r = ubar r) (hn : ∀ r, ncl S.cls r = T.n.getD r 0)
    (t : Fin c × Fin c × Fin c) (L : ℚ) (hA b : Fin 3 → ℚ) (w : Fin 3 → Fin 3 → ℚ)
    (a : Fin 3) (ha : (hA a : ℝ) = 0)
    (tab : List ((Fin 3 → Option Bool) × Finset (Fin 4) × List Cell))
    (hcomp : ∀ (F : Fin 3 → Option Bool) (J : Finset (Fin 4)), F a = some false →
      J.card = Charts.nfree F → ∃ q ∈ tab, q.1 = F ∧ q.2.1 = J)
    (hcov : ∀ q ∈ tab, Cover hA q.1 q.2.1 q.2.2)
    (hfit : ∀ q ∈ tab, ∀ cl ∈ q.2.2, cl.fits q.2.1 = true)
    (H : ∀ q ∈ tab, ∀ cl ∈ q.2.2, ∀ z : Fin 3 → ℝ, (∀ i, z i ∈ Set.Icc 0 1) →
      0 ≤ Charts.gram (fun e => (chartXC b w q.2.1 cl e).ev z) →
        0 ≤ ((rowPiecesC T ubar t L b w q.2.1 cl).map (ev z)).sum) :
    Charts.TripleBound (hA 0) (hA 1) (hA 2) (b 0) (b 1) (b 2) (w 0 0) (w 0 1) (w 1 0) (w 1 2)
      (w 2 1) (w 2 2) L (rowT S T.fd T.md t) := by
  obtain ⟨A, B0, B1, B2, hR⟩ := rowT_affT T S t
  refine Charts.tripleBound_of_cut A B0 B1 B2 hR ?_
  refine tripleChartsCutP_of hA b w L _ a ha tab hcomp hcov hfit fun q hq cl hc z hz hg => ?_
  have := H q hq cl hc z hz hg
  rw [rowPiecesC, sum_pieces T ubar S z hh hn] at this
  linarith

end Rows

end D4Packing.CasePairs.Ordinary.TripleEx
