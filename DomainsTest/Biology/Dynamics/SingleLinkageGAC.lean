/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.SingleLinkageGAC
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# The global attractor theorem for the autocatalytic pair `A ⇌ 2A`

The network `A ⇌ 2A` with unit rate constants has one linkage class, is weakly reversible and
complex balanced at `1`; its mass-action equation is `ẋ = x - x²`. It is not conservative, and
`{A}` is a siphon, so the siphon/P-semiflow theorem `gac_of_conservative_siphon_psemiflow` does
not apply. `gac_single_linkage` does: every solution from a positive state converges to `1`, and
`exists_global_pos_solution` provides one from `1/2`.
-/

public section

open MathlibExt.Biology.Dynamics.ComplexBalanced
open ReactionNetwork
open Domains.Biology.Dynamics.ComplexBalancedGlobal
open Domains.Biology.Dynamics.WeaklyReversibleSiphons
open Domains.Biology.Dynamics.SingleLinkageGAC
open WantedExt.Biology.Biophysics.SiphonPersistenceWanted
open WantedExt.Biology.Biophysics.SiphonPrimeDecompositionWanted
open Filter Set
open scoped Topology

namespace DomainsTest.Biology.Dynamics.SingleLinkageGAC

/-- The autocatalytic pair `A ⇌ 2A`: reaction `false` is `A → 2A`, reaction `true` is
`2A → A`. -/
def auto : ReactionNetwork (Fin 1) Bool where
  src b _ := if b then 2 else 1
  prod b _ := if b then 1 else 2

theorem auto_complexBalanced : auto.IsComplexBalanced (fun _ => 1) (fun _ => 1) := by
  classical
  intro z
  simp only [Finset.sum_filter, Fintype.sum_bool]
  simp [ReactionNetwork.rate, auto]
  by_cases h1 : (fun _ : Fin 1 => (2 : ℕ)) = z <;> by_cases h2 : (fun _ : Fin 1 => (1 : ℕ)) = z <;>
    simp [h1, h2, add_comm]

theorem auto_wr : auto.IsWeaklyReversible := by
  intro b
  refine Relation.ReflTransGen.single ⟨!b, ?_, ?_⟩ <;> funext s <;> cases b <;> simp [auto]

private theorem auto_mk (c : auto.complexes) :
    auto.linkageGraph.connectedComponentMk c =
      auto.linkageGraph.connectedComponentMk ⟨auto.src false, Or.inl ⟨false, rfl⟩⟩ := by
  obtain ⟨y, ⟨b, hb⟩ | ⟨b, hb⟩⟩ := c
  · subst hb
    cases b
    · rfl
    · rw [connectedComponentMk_src_eq_prod auto true]
      congr 2
  · subst hb
    rw [← connectedComponentMk_src_eq_prod auto b]
    cases b
    · rfl
    · rw [connectedComponentMk_src_eq_prod auto true]
      congr 2

theorem auto_preconnected : auto.linkageGraph.Preconnected := fun u v =>
  SimpleGraph.ConnectedComponent.exact ((auto_mk u).trans (auto_mk v).symm)

theorem auto_field (z : Fin 1 → ℝ) :
    auto.massActionField (fun _ => 1) z = fun _ => z 0 - z 0 ^ 2 := by
  funext s
  fin_cases s
  simp [ReactionNetwork.massActionField, auto]
  ring

/-- `A ⇌ 2A` is not conservative, so the siphon/P-semiflow route does not reach it. -/
theorem auto_not_conservative : ¬ IsConservative auto := by
  rintro ⟨w, hw, hwΓ⟩
  have h := hwΓ false
  simp [stoich, auto] at h
  rcases h with h | h
  · exact (hw 0).ne' h
  · norm_num at h

/-- `{A}` is a siphon of `A ⇌ 2A`. -/
theorem auto_siphon : IsSiphon auto {0} :=
  isSiphon_iff_reaction_closed.mpr
    ⟨⟨0, by simp⟩, fun r _ => ⟨0, by simp, by cases r <;> simp [auto]⟩⟩

/-- **Global convergence for `A ⇌ 2A`.** Every nonnegative solution from a positive state
converges to `1`. -/
theorem auto_tendsto {x : ℝ → Fin 1 → ℝ}
    (hx : ∀ t, 0 ≤ t → HasDerivWithinAt x (auto.massActionField (fun _ => 1) (x t)) (Ici 0) t)
    (hnn : ∀ t, 0 ≤ t → ∀ s, 0 ≤ x t s) (h0 : ∀ s, 0 < x 0 s) :
    Tendsto x atTop (𝓝 fun _ => 1) := by
  obtain ⟨p, hp, heq, -, htend⟩ := gac_single_linkage auto (fun _ => one_pos)
    (fun _ => one_pos) auto_complexBalanced auto_wr auto_preconnected hx hnn h0
  have h1 : p 0 - p 0 ^ 2 = 0 := by
    have := congrFun heq 0
    rwa [auto_field] at this
  have hp1 : p 0 = 1 := by
    have : p 0 * (1 - p 0) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (hp 0).ne'
    · linarith
  have : p = fun _ => 1 := by
    funext s; fin_cases s; exact hp1
  rwa [this] at htend

/-- **Non-vacuity**: a positive global solution from `1/2` exists, and it converges to `1`. -/
theorem auto_global_converges :
    ∃ x : ℝ → Fin 1 → ℝ, x 0 = (fun _ => 1 / 2) ∧ Tendsto x atTop (𝓝 fun _ => 1) := by
  obtain ⟨x, hx0, hx, hpos⟩ := exists_global_pos_solution auto (fun _ => one_pos)
    (fun _ => one_pos) auto_complexBalanced (x₀ := fun _ => 1 / 2) (fun _ => by norm_num)
  exact ⟨x, hx0, auto_tendsto (fun t ht => (hx t ht).hasDerivWithinAt)
    (fun t ht s => (hpos t ht s).le) (fun s => hpos 0 le_rfl s)⟩

#print axioms tendsto_monomial_zero_of_boundary_omega
#print axioms exists_reaction_leaving
#print axioms exists_dissipation_bound
#print axioms exists_spread_of_near_boundary
#print axioms exists_pseudoHelmholtz_sub_le
#print axioms norm_sub_le_of_dissipation
#print axioms pos_of_mapClusterPt
#print axioms gac_single_linkage
#print axioms auto_tendsto
#print axioms auto_global_converges

end DomainsTest.Biology.Dynamics.SingleLinkageGAC
