/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.ReplicatorStability
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Hawk–Dove game: the unique evolutionarily stable strategy

Proves the complete evolutionarily stable strategy (ESS) characterization of Maynard Smith's
Hawk–Dove matrix game for all resource values `V > 0` and fight costs `C > 0`.

## Main results

* `isESS_iff_of_lt`: when `0 < V < C`, `(p, 1 - p)` is an ESS iff `p = V / C`.
* `isESS_iff_of_le`: when `0 < C ≤ V`, `(p, 1 - p)` is an ESS iff `p = 1` (pure Hawk).

Sources: J. Maynard Smith, *Evolution and the Theory of Games*, Cambridge Univ. Press (1982),
Ch. 2; J. Maynard Smith and G. R. Price, Nature 246 (1973) 15–18.
-/

@[expose] public section

namespace WantedExt.Biology.Ecology.HawkDoveWanted

open Matrix
open MathlibExt.Biology.Dynamics.Replicator (IsESS)

/-- **Hawk–Dove payoff matrix.** The row player's payoffs `[[(V - C) / 2, V], [0, V / 2]]` for
the value of the resource `V` and the cost of injury `C`, with rows and columns ordered Hawk
(index `0`), Dove (index `1`). The mixed strategy that plays Hawk with probability `p` is the
vector `(p, 1 - p)`, and its expected payoff `(p, 1 - p) · A (q, 1 - q)` against `(q, 1 - q)` is
`p q (V - C)/2 + p (1 - q) V + (1 - p)(1 - q) V/2`. -/
noncomputable def payoffMatrix (V C : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(V - C) / 2, V; 0, V / 2]

private lemma eq_pair_of_sum_eq_one {q : Fin 2 → ℝ} (hsum : ∑ i, q i = 1) :
    q = ![q 0, 1 - q 0] := by
  ext i
  fin_cases i
  · rfl
  · simp only [Fin.sum_univ_two] at hsum
    change q 1 = 1 - q 0
    linarith

private lemma payoff_diff (V C a b : ℝ) :
    ![a, 1 - a] ⬝ᵥ payoffMatrix V C *ᵥ ![b, 1 - b] -
      ![b, 1 - b] ⬝ᵥ payoffMatrix V C *ᵥ ![b, 1 - b] = (a - b) * (V - b * C) / 2 := by
  simp [payoffMatrix, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  ring

private lemma payoff_diff_self (V C a b : ℝ) :
    ![a, 1 - a] ⬝ᵥ payoffMatrix V C *ᵥ ![a, 1 - a] -
      ![b, 1 - b] ⬝ᵥ payoffMatrix V C *ᵥ ![a, 1 - a] = (a - b) * (V - a * C) / 2 := by
  simp [payoffMatrix, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  ring

private lemma isMixed_pair_iff (p : ℝ) :
    ((∀ i : Fin 2, 0 ≤ ![p, 1 - p] i) ∧ ∑ i : Fin 2, ![p, 1 - p] i = 1) ↔ 0 ≤ p ∧ p ≤ 1 := by
  constructor
  · rintro ⟨hnn, _⟩
    refine ⟨hnn 0, ?_⟩
    have h1 : 0 ≤ 1 - p := hnn 1
    linarith
  · rintro ⟨h0, h1⟩
    refine ⟨fun i => ?_, by simp [Fin.sum_univ_two]⟩
    fin_cases i
    · exact h0
    · change 0 ≤ 1 - p
      linarith

/-- **Hawk–Dove with costly fights.** Let `V > 0` and `C > V`. The mixed strategy `(p, 1 - p)`,
which plays Hawk with probability `p`, is an evolutionarily stable state of the Hawk–Dove matrix
game (`Replicator.IsESS` for `payoffMatrix V C`) if and only if `p = V / C`; in particular
neither pure Hawk (`p = 1`) nor pure Dove (`p = 0`) is an ESS.

Source: Maynard Smith (1982), Ch. 2. -/
public theorem isESS_iff_of_lt (V C : ℝ) (hV : 0 < V) (hVC : V < C) (p : ℝ) :
    IsESS (payoffMatrix V C) ![p, 1 - p] ↔ p = V / C := by
  have hC : 0 < C := lt_trans hV hVC
  constructor
  · intro hess
    have hmix := (isMixed_pair_iff p).mp hess.1
    have hnash := hess.isNash
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hVCp : 0 < V - p * C := by
        have := (lt_div_iff₀ hC).mp hlt
        linarith
      have h1_mix : (∀ i : Fin 2, 0 ≤ ![(1 : ℝ), 1 - 1] i) ∧
          ∑ i : Fin 2, ![(1 : ℝ), 1 - 1] i = 1 :=
        (isMixed_pair_iff 1).mpr ⟨by norm_num, le_rfl⟩
      have hle := hnash.2 ![1, 1 - 1] h1_mix
      have hpos : 0 < (1 - p) * (V - p * C) / 2 := by
        have hp1 : p < 1 := lt_trans hlt ((div_lt_one hC).mpr hVC)
        nlinarith
      rw [← payoff_diff V C 1 p] at hpos
      linarith
    · have hVCp : V - p * C < 0 := by
        have := (div_lt_iff₀ hC).mp hgt
        linarith
      have h0_mix : (∀ i : Fin 2, 0 ≤ ![(0 : ℝ), 1 - 0] i) ∧
          ∑ i : Fin 2, ![(0 : ℝ), 1 - 0] i = 1 :=
        (isMixed_pair_iff 0).mpr ⟨le_rfl, by norm_num⟩
      have hle := hnash.2 ![0, 1 - 0] h0_mix
      have hpos : 0 < (0 - p) * (V - p * C) / 2 := by
        have hp0 : 0 < p := lt_trans (div_pos hV hC) hgt
        nlinarith
      rw [← payoff_diff V C 0 p] at hpos
      linarith
  · rintro rfl
    refine ⟨(isMixed_pair_iff (V / C)).mpr ⟨(div_pos hV hC).le, (div_le_one hC).mpr hVC.le⟩, ?_⟩
    intro q hq hqne
    have hqeq := eq_pair_of_sum_eq_one hq.2
    have hq0ne : q 0 ≠ V / C := fun h0 => hqne (by rw [hqeq, h0])
    rw [hqeq]
    have hdiff1 : ![q 0, 1 - q 0] ⬝ᵥ payoffMatrix V C *ᵥ ![V / C, 1 - V / C] -
        ![V / C, 1 - V / C] ⬝ᵥ payoffMatrix V C *ᵥ ![V / C, 1 - V / C] = 0 := by
      rw [payoff_diff V C (q 0) (V / C), div_mul_cancel₀ _ hC.ne', sub_self, mul_zero, zero_div]
    have hdiff2 : ![q 0, 1 - q 0] ⬝ᵥ payoffMatrix V C *ᵥ ![q 0, 1 - q 0] -
        ![V / C, 1 - V / C] ⬝ᵥ payoffMatrix V C *ᵥ ![q 0, 1 - q 0] =
        -C * (q 0 - V / C) ^ 2 / 2 := by
      rw [payoff_diff_self V C (q 0) (V / C)]
      calc (q 0 - V / C) * (V - q 0 * C) / 2
          = (q 0 - V / C) * (V / C * C - q 0 * C) / 2 := by rw [div_mul_cancel₀ _ hC.ne']
        _ = -C * (q 0 - V / C) ^ 2 / 2 := by ring
    have hsq : 0 < (q 0 - V / C) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hq0ne)
    refine Or.inr ⟨sub_eq_zero.mp hdiff1, ?_⟩
    have hneg : -C * (q 0 - V / C) ^ 2 / 2 < 0 := by nlinarith
    rw [← hdiff2] at hneg
    linarith

/-- **Hawk–Dove with cheap fights.** Let `C > 0` and `V ≥ C`. The mixed strategy `(p, 1 - p)`,
which plays Hawk with probability `p`, is an evolutionarily stable state of the Hawk–Dove matrix
game (`Replicator.IsESS` for `payoffMatrix V C`) if and only if `p = 1` (pure Hawk).

Source: Maynard Smith (1982), Ch. 2. -/
public theorem isESS_iff_of_le (V C : ℝ) (hC : 0 < C) (hCV : C ≤ V) (p : ℝ) :
    IsESS (payoffMatrix V C) ![p, 1 - p] ↔ p = 1 := by
  constructor
  · intro hess
    have hmix := (isMixed_pair_iff p).mp hess.1
    have hnash := hess.isNash
    by_contra hne
    have hlt : p < 1 := lt_of_le_of_ne hmix.2 hne
    have hVCp : 0 < V - p * C := by nlinarith
    have h1_mix : (∀ i : Fin 2, 0 ≤ ![(1 : ℝ), 1 - 1] i) ∧
        ∑ i : Fin 2, ![(1 : ℝ), 1 - 1] i = 1 :=
      (isMixed_pair_iff 1).mpr ⟨by norm_num, le_rfl⟩
    have hle := hnash.2 ![1, 1 - 1] h1_mix
    have hpos : 0 < (1 - p) * (V - p * C) / 2 := by nlinarith
    rw [← payoff_diff V C 1 p] at hpos
    linarith
  · rintro rfl
    refine ⟨(isMixed_pair_iff 1).mpr ⟨by norm_num, le_rfl⟩, ?_⟩
    intro q hq hqne
    have hqeq := eq_pair_of_sum_eq_one hq.2
    have hq0ne : q 0 ≠ 1 := fun h0 => hqne (by rw [hqeq, h0])
    have hq_bounds := (isMixed_pair_iff (q 0)).mp (by rwa [← hqeq])
    have hq0lt : q 0 < 1 := lt_of_le_of_ne hq_bounds.2 hq0ne
    rw [hqeq]
    rcases eq_or_lt_of_le hCV with rfl | hlt
    · have hdiff1 : ![q 0, 1 - q 0] ⬝ᵥ payoffMatrix C C *ᵥ ![1, 1 - 1] -
          ![1, 1 - 1] ⬝ᵥ payoffMatrix C C *ᵥ ![1, 1 - 1] = 0 := by
        rw [payoff_diff C C (q 0) 1]
        ring
      have hdiff2 : ![q 0, 1 - q 0] ⬝ᵥ payoffMatrix C C *ᵥ ![q 0, 1 - q 0] -
          ![1, 1 - 1] ⬝ᵥ payoffMatrix C C *ᵥ ![q 0, 1 - q 0] = -C * (q 0 - 1) ^ 2 / 2 := by
        rw [payoff_diff_self C C (q 0) 1]
        ring
      have hsq : 0 < (q 0 - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hq0ne)
      have hneg : -C * (q 0 - 1) ^ 2 / 2 < 0 := by nlinarith
      rw [← hdiff2] at hneg
      exact Or.inr ⟨sub_eq_zero.mp hdiff1, by linarith⟩
    · have hneg : (q 0 - 1) * (V - 1 * C) / 2 < 0 := by nlinarith
      rw [← payoff_diff V C (q 0) 1] at hneg
      exact Or.inl (by linarith)

end WantedExt.Biology.Ecology.HawkDoveWanted
