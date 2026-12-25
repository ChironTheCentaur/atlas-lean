/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.FileDataM

/-!
# The discount conditions of a two-class file, as one rational check

Lemma C.1 (b) asks, for each form `k ≥ 1` and class `r` with `ū_r > 0`,
`0 ≤ δ_k(r) ≤ max(0, 1 − ū_r − max_s ū_s) (1 − γ_k)` (`System.DiscountOK`). For two classes with
`S.h = ū` rational and the discounts of a `ModeTab.disc` table, `discOK` is one decidable check of
all of them (`γQ` is `γ` in `ℚ`), and `discountOK_of` its consequence for the bridge's `hD`.
-/

@[expose] public section

set_option autoImplicit false

namespace D4Packing.CasePairs.Ladder.LDisc

open Finset D4Packing.MarkedBridge D4Packing.Marked

/-- `γ_k` in `ℚ`. -/
def γQ (k : ℕ) : ℚ :=
  if k = 1 then 93 / 100 else if k = 2 then (4 * (93 / 100) ^ 2 - 1) / 3 else 1 / (3675 / 10000 * (k + 1))

theorem γ_eq (k : ℕ) : System.γ k = (γQ k : ℝ) := by
  unfold System.γ γQ
  split_ifs <;> push_cast <;> norm_num

theorem hmax_two {ι : Type} (S : System (Fin 2) ι) : S.hmax = max (S.h 0) (S.h 1) := by
  unfold System.hmax
  split_ifs with hne
  swap; · exact absurd univ_nonempty hne
  refine le_antisymm (Finset.sup'_le _ _ fun r _ => ?_) (max_le (le_sup' _ (mem_univ _))
    (le_sup' _ (mem_univ _)))
  fin_cases r
  · exact le_max_left _ _
  · exact le_max_right _ _

/-- **All discount conditions of a table, as one check**: `K` forms, two classes, the discount of form
`k + 1` and class `r` at `δ[k][r]`. -/
def discOK (δ : List (List ℚ)) (ubar : Fin 2 → ℚ) (K : ℕ) : Bool :=
  (List.range K).all fun k => (List.finRange 2).all fun r =>
    decide (0 ≤ (δ.getD k []).getD r 0 ∧ (δ.getD k []).getD r 0 ≤
      max 0 (1 - ubar r - max (ubar 0) (ubar 1)) * (1 - γQ (k + 1)))

/-- **The discount conditions** (`hD` of `markedData_ofM` without `CapsS3`) of a file in the discount
mode from `discOK`, on any system with `S.h = ū`. -/
theorem discountOK_of {ι : Type} [Fintype ι] (S : System (Fin 2) ι) (ubar : Fin 2 → ℚ)
    (hh : ∀ r, S.h r = ubar r) (T : FileTabM 2) (δt : List (List ℚ)) (hm : T.mode = .disc δt)
    (h : discOK δt ubar T.tab.fd.K = true) :
    ∀ δ, T.fdm.mode = .disc δ → ∀ k < T.tab.fd.K,
      S.DiscountOK (k + 1) fun r => (δ (k + 1) r : ℝ) := by
  intro δ hδ k hk r _
  have hδ' : δ = fun (k : ℕ) (r : Fin 2) => (δt.getD (k - 1) []).getD (r : ℕ) 0 := by
    simp only [FileTabM.fdm, hm, ModeTab.toMode] at hδ
    exact (Mode.disc.inj hδ).symm
  subst hδ'
  simp only [discOK, List.all_eq_true, List.mem_range, List.mem_finRange, true_implies,
    decide_eq_true_eq] at h
  obtain ⟨h0, h1⟩ := h k hk r
  simp only [Nat.add_sub_cancel]
  rw [hmax_two, hh, hh, hh, γ_eq]
  refine ⟨by exact_mod_cast h0, ?_⟩
  have := (Rat.cast_le (K := ℝ)).mpr h1
  push_cast at this
  exact this

end D4Packing.CasePairs.Ladder.LDisc
