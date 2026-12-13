/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.ComplexBalancedGlobal
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Global convergence for the reversible pair

The network `A ⇌ B` with unit rate constants is complex balanced at `(1, 1)`, conservative,
and its only siphon is `{A, B}`. From the positive state `(2, 3)` there is a positive global
solution (`exists_global_pos_solution`), and every solution from `(2, 3)` converges to
`(5/2, 5/2)` (`gac_of_conservative_siphon_psemiflow`): the limit is an equilibrium, so its
coordinates agree, and lies in the class `c_A + c_B = 5`.
-/

public section

open MathlibExt.Biology.Dynamics.ComplexBalanced
open ReactionNetwork
open Domains.Biology.Dynamics.ComplexBalancedGlobal
open WantedExt.Biology.Biophysics.SiphonPersistenceWanted
open WantedExt.Biology.Biophysics.SiphonPrimeDecompositionWanted
open Filter Set
open scoped Topology

namespace DomainsTest.Biology.Dynamics.ComplexBalancedGlobal

/-- The reversible pair `A ⇌ B` (`0 = A`, `1 = B`): reaction `0` is `A → B`, reaction `1` is
`B → A`. -/
def pair : ReactionNetwork (Fin 2) (Fin 2) where
  src := ![![1, 0], ![0, 1]]
  prod := ![![0, 1], ![1, 0]]

theorem pair_complexBalanced : pair.IsComplexBalanced (fun _ => 1) ![1, 1] := by
  classical
  intro z
  simp only [Finset.sum_filter, Fin.sum_univ_two]
  simp [ReactionNetwork.rate, pair, add_comm]

theorem pair_field (z : Fin 2 → ℝ) :
    pair.massActionField (fun _ => 1) z = ![z 1 - z 0, z 0 - z 1] := by
  ext s
  fin_cases s <;> simp [ReactionNetwork.massActionField, pair,
    Fin.sum_univ_two, Fin.prod_univ_two] <;> ring

theorem one_one_pos : ∀ s, (0 : ℝ) < (![1, 1] : Fin 2 → ℝ) s := by
  intro s; fin_cases s <;> norm_num

theorem two_three_pos : ∀ s, (0 : ℝ) < (![2, 3] : Fin 2 → ℝ) s := by
  intro s; fin_cases s <;> norm_num

/-- Stoichiometric vectors of `A ⇌ B` have coordinate sum `0`. -/
theorem sum_eq_zero_of_mem {v : Fin 2 → ℝ} (hv : v ∈ pair.stoichiometricSubspace) :
    v 0 + v 1 = 0 := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨r, rfl⟩ := hv
    fin_cases r <;> simp [pair]
  | zero => simp
  | add u w _ _ hu hw => simp only [Pi.add_apply]; linarith
  | smul a u _ hu => simp only [Pi.smul_apply, smul_eq_mul]; rw [← mul_add, hu, mul_zero]

theorem pair_conservative : IsConservative pair :=
  ⟨fun _ => 1, fun _ => one_pos, fun r => by fin_cases r <;> simp [stoich, pair]⟩

theorem pair_semiflow : IsPSemiflow pair fun _ => 1 :=
  ⟨fun _ => zero_le_one, fun h => one_ne_zero (congrFun h 0),
    fun r => by fin_cases r <;> simp [stoich, pair]⟩

/-- The only siphon of `A ⇌ B` is `{A, B}`. -/
theorem pair_siphon (Z : Finset (Fin 2)) (h : IsSiphon pair Z) : ∀ j, j ∈ Z := by
  obtain ⟨⟨z, hz⟩, hs⟩ := h
  have hA : (0 : Fin 2) ∈ Z → (1 : Fin 2) ∈ Z := fun h0 => by
    obtain ⟨a, ha, hsrc⟩ := hs 0 h0 1 (by simp [pair])
    fin_cases a
    · simp [pair] at hsrc
    · exact ha
  have hB : (1 : Fin 2) ∈ Z → (0 : Fin 2) ∈ Z := fun h1 => by
    obtain ⟨a, ha, hsrc⟩ := hs 1 h1 0 (by simp [pair])
    fin_cases a
    · exact ha
    · simp [pair] at hsrc
  intro j
  fin_cases z <;> fin_cases j
  all_goals first
    | exact hz
    | exact hA hz
    | exact hB hz

/-- **Non-vacuity of global existence**: a positive global solution from `(2, 3)`. -/
theorem pair_exists_global :
    ∃ x : ℝ → Fin 2 → ℝ, x 0 = ![2, 3] ∧
      (∀ t, 0 ≤ t → HasDerivAt x (pair.massActionField (fun _ => 1) (x t)) t) ∧
      ∀ t, 0 ≤ t → ∀ s, 0 < x t s :=
  exists_global_pos_solution pair (fun _ => one_pos) one_one_pos pair_complexBalanced
    two_three_pos

/-- **Global convergence for `A ⇌ B`.** Every solution from `(2, 3)` converges to
`(5/2, 5/2)`. -/
theorem pair_tendsto {φ : ℝ → Fin 2 → ℝ}
    (hφ : IsSolution pair (fun c r => pair.rate (fun _ => 1) c r) ![2, 3] φ) :
    Tendsto φ atTop (𝓝 ![5 / 2, 5 / 2]) := by
  obtain ⟨p, -, heq, hclass, htend⟩ := gac_of_conservative_siphon_psemiflow pair
    (fun _ => one_pos) one_one_pos pair_complexBalanced pair_conservative
    (fun Z hZ => ⟨fun _ => 1, pair_semiflow, fun j _ => pair_siphon Z hZ j⟩) two_three_pos hφ
  have h01 : p 1 = p 0 := by
    have := congrFun heq 0
    rw [pair_field] at this
    simpa [sub_eq_zero] using this
  have hsum := sum_eq_zero_of_mem hclass
  simp only [Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hsum
  have hp : p = ![5 / 2, 5 / 2] := by
    ext s; fin_cases s <;> simp <;> linarith
  rwa [hp] at htend

/-- The solution of `pair_exists_global` is a solution in the sense of `IsSolution`, so it
converges to `(5/2, 5/2)`: the global theorems are not vacuous here. -/
theorem pair_global_converges :
    ∃ x : ℝ → Fin 2 → ℝ, x 0 = ![2, 3] ∧ Tendsto x atTop (𝓝 ![5 / 2, 5 / 2]) := by
  obtain ⟨x, hx0, hx, hpos⟩ := pair_exists_global
  refine ⟨x, hx0, pair_tendsto ⟨hx0, fun t ht => ⟨fun s => (hpos t ht s).le, ?_⟩⟩⟩
  rw [field_rate_eq]
  exact (hx t ht).hasDerivWithinAt

#print axioms continuousOn_pseudoHelmholtz_nonneg
#print axioms isCompact_pseudoHelmholtz_sublevel
#print axioms pos_of_nonneg_solution
#print axioms exists_global_pos_solution
#print axioms tendsto_equilibrium_of_omega_pos
#print axioms isAdmissibleRate_rate
#print axioms gac_of_conservative_siphon_psemiflow
#print axioms pair_global_converges

end DomainsTest.Biology.Dynamics.ComplexBalancedGlobal
