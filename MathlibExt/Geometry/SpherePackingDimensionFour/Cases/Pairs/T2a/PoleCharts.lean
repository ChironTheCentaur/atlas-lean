/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.TripleSym

/-!
# Charts at a vertex whose mark bound is `0` (a pole class)

If the mark of vertex `a` is bounded by `h_a = 0`, every point of every chart has `u_a = 0`.
So the chart `(F, J)` is contained in the chart `(F', J')` that fixes the mark of `a` at `0`
(`F' a = some false`, otherwise `F' = F`) for any `J' ⊆ J`: a bound on the latter is a bound on
the former. With `J'` a subset of `J` of size `nfree F'`, the box-chart obligations of
`Charts.TripleCharts` reduce to the charts with `F a = some false`, which are exactly the charts
`FExBridge.chartOK_of_FEx_piecesP` accepts at a pole vertex (`FExBridge.chartFExOKP` demands it).
-/

@[expose] public section

set_option autoImplicit false

namespace D4Packing.CasePairs.T2a

open Finset D4Packing.MarkedBridge D4Packing.MarkedBridge.Charts

/-- A chart at a vertex with `h a = 0` follows from the chart that fixes that mark at `0`, with
fewer tight sides. -/
theorem chartOK_pole {hA b : Fin 3 → ℝ} {w : Fin 3 → Fin 3 → ℝ} {L : ℝ}
    {R : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ} {F F' : Fin 3 → Option Bool} {J J' : Finset (Fin 3)}
    (a : Fin 3) (ha : hA a = 0) (hFa : F' a = some false) (hF : ∀ a', a' ≠ a → F' a' = F a')
    (hJ : J' ⊆ J) (hOK : ChartOK hA b w L R F' J') : ChartOK hA b w L R F J := by
  intro p hp hg
  obtain ⟨hfeas, h0, h1, hJp⟩ := hp
  refine hOK p ⟨hfeas, fun a' ha' => ?_, fun a' ha' => ?_, fun e he => hJp e (hJ he)⟩ hg
  · by_cases h : a' = a
    · subst h
      have := hfeas.1 a'
      rw [ha] at this
      exact le_antisymm this.2 this.1
    · exact h0 a' (by rw [← hF a' h]; exact ha')
  · by_cases h : a' = a
    · subst h; rw [hFa] at ha'; exact absurd ha' (by simp)
    · exact h1 a' (by rw [← hF a' h]; exact ha')

/-- Fixing one mark at `0` does not add free marks. -/
theorem nfree_update_le (F : Fin 3 → Option Bool) (a : Fin 3) :
    nfree (Function.update F a (some false)) ≤ nfree F := by
  unfold nfree
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  by_cases h : x = a
  · subst h; simp at hx
  · rwa [Function.update_of_ne h] at hx

/-- **Pole reduction.** At a vertex `a` with `h a = 0`, every chart `(F, J)` follows from the
charts with `F a = some false`. -/
theorem chartOK_all_of_pole {hA b : Fin 3 → ℝ} {w : Fin 3 → Fin 3 → ℝ} {L : ℝ}
    {R : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ} (a : Fin 3) (ha : hA a = 0)
    (H : ∀ (F : Fin 3 → Option Bool) (J : Finset (Fin 3)), F a = some false →
      J.card = nfree F → ChartOK hA b w L R F J) :
    ∀ (F : Fin 3 → Option Bool) (J : Finset (Fin 3)), J.card = nfree F →
      ChartOK hA b w L R F J := by
  intro F J hJ
  set F' := Function.update F a (some false)
  obtain ⟨J', hJ'J, hJ'c⟩ :=
    Finset.exists_subset_card_eq (s := J) (n := nfree F') (by rw [hJ]; exact nfree_update_le F a)
  exact chartOK_pole a ha (by simp [F']) (fun a' h => by simp [F', Function.update_of_ne h])
    hJ'J (H F' J' (by simp [F']) hJ'c)

/-- `tripleCharts_of_chartOK` with the pole reduction at vertex `a`: only the charts with the mark
of `a` fixed at `0` are needed. -/
theorem tripleCharts_of_pole {h0 h1 h2 b01 b02 b12 w01 w10 w02 w20 w12 w21 L : ℝ}
    {R : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ} (a : Fin 3) (ha : (![h0, h1, h2] : Fin 3 → ℝ) a = 0)
    (H : ∀ (F : Fin 3 → Option Bool) (J : Finset (Fin 3)), F a = some false →
      J.card = nfree F →
      ChartOK ![h0, h1, h2] ![b01, b02, b12] (triW w01 w10 w02 w20 w12 w21) L R F J) :
    TripleCharts h0 h1 h2 b01 b02 b12 w01 w10 w02 w20 w12 w21 L R :=
  tripleCharts_of_chartOK (chartOK_all_of_pole a ha H)

end D4Packing.CasePairs.T2a
