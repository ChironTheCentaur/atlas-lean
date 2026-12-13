/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.Ising3DPointwiseIR

/-!
# Messager–Miracle-Solé Reflections Through Bonds and Step-One Monotonicity

`Ising3DPointwiseIR` proves the Messager–Miracle-Solé (MMS) inequality for reflections whose plane
no edge crosses (site, diagonal and antidiagonal planes of `ℤ^d`). This module removes that
restriction: edges `{u, ρ u}` across the plane are allowed. This covers the bond planes
`x_i = m + 1/2` and gives step-one coordinate monotonicity of the two-point function, upgrading the
parity-two step `G((k + 2) e₀) ≤ G(k e₀)`.

## Main results (all unconditional)

* `MMSCrossReflection.expect_le`: finite-graph MMS inequality `⟨σ_a σ_{ρ b}⟩ ≤ ⟨σ_a σ_b⟩` for
  `ht a, ht b ≤ 0`, for an involutive automorphism whose only edges across the plane are
  `{u, ρ u}`.
* `MMSCrossReflection.expect_sub_eq_half`: the identity
  `⟨σ_a σ_b⟩ - ⟨σ_a σ_{ρ b}⟩ = ½ ⟨s_a s_b⟩` with `s_v = σ_v - σ_{ρ v}` (any `a, b`), and
  `MMSCrossReflection.expect_sDiff_nonneg`: `⟨s_a s_b⟩ ≥ 0` for `ht a, ht b ≤ 0`.
* `bondRefl`: the bond plane `x_i = m + 1/2` of `ℤ^d`; `freePhysTwoPoint_crossReflect_le`:
  infinite-volume MMS inequality for site, bond, diagonal and antidiagonal planes.
* `freePhysTwoPoint_update_succ_le`: step-one monotonicity `G(x + e_i) ≤ G(x)` for `x_i ≥ 0`, in
  every dimension.
* `freePhysTwoPoint_le_of_abs_le`: `G(y) ≤ G(x)` whenever `|x_k| ≤ |y_k|` for every `k`.
* `freePhysTwoPoint_shell`: shell ordering `G(n, …, n) ≤ G(x) ≤ G(n e_{i₀})` for `‖x‖_∞ = n`.

## References

- A. Messager and S. Miracle-Solé, *Correlation functions and boundary conditions in the Ising
  ferromagnet*, J. Stat. Phys. 17 (1977), 245–262.
- H. Duminil-Copin and V. Tassion, *A new proof of the sharpness of the phase transition for
  Bernoulli percolation and the Ising model*, Comm. Math. Phys. 343 (2016), 725–745.
-/

@[expose] public section

open Filter Finset
open scoped BigOperators

namespace StatMech
namespace Ising
namespace Triviality

open StatMech.Lattice StatMech.Percolation StatMech.Sharpness
open StatMech.Ising StatMech.Ising.Infrared

/-! ## A. Finite MMS with edges across the plane -/

section FiniteCrossMMS

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Reflection data for the MMS inequality when edges may cross the plane: an involutive
automorphism `ρ` with an odd height `ht` vanishing only on fixed points, such that the only edges
from `{ht < 0}` to `{ht > 0}` are of the form `{u, ρ u}`. -/
structure MMSCrossReflection (G : SimpleGraph V) where
  /-- The reflection. -/
  ρ : V → V
  /-- The signed distance to the reflection plane. -/
  ht : V → ℤ
  ρ_ρ : ∀ v, ρ (ρ v) = v
  ht_ρ : ∀ v, ht (ρ v) = -ht v
  ρ_of_ht_eq_zero : ∀ v, ht v = 0 → ρ v = v
  adj_ρ : ∀ u v, G.Adj u v → G.Adj (ρ u) (ρ v)
  eq_ρ_of_adj : ∀ u v, G.Adj u v → ht u < 0 → 0 < ht v → v = ρ u

/-- An MMS reflection without crossing edges is an MMS reflection with crossing edges. -/
def MMSReflection.toCross {G : SimpleGraph V} [DecidableRel G.Adj] (R : MMSReflection G) :
    MMSCrossReflection G where
  ρ := R.ρ
  ht := R.ht
  ρ_ρ := R.ρ_ρ
  ht_ρ := R.ht_ρ
  ρ_of_ht_eq_zero := R.ρ_of_ht_eq_zero
  adj_ρ := R.adj_ρ
  eq_ρ_of_adj u v huv hu hv := absurd (R.ht_le_of_adj u v huv hu) (not_le.mpr hv)

namespace MMSCrossReflection

variable {G : SimpleGraph V} [DecidableRel G.Adj] (R : MMSCrossReflection G)

/-- The same reflection data on the edgeless graph, used to reuse the change of variables. -/
def toBot : MMSReflection (⊥ : SimpleGraph V) where
  ρ := R.ρ
  ht := R.ht
  ρ_ρ := R.ρ_ρ
  ht_ρ := R.ht_ρ
  ρ_of_ht_eq_zero := R.ρ_of_ht_eq_zero
  adj_ρ _ _ h := h.elim
  ht_le_of_adj _ _ h := h.elim

/-- Edges across the plane: one endpoint strictly negative, the other strictly positive. -/
def crossB (e : Sym2 V) : Bool :=
  Sym2.lift ⟨fun u v => decide ((R.ht u < 0 ∧ 0 < R.ht v) ∨ (0 < R.ht u ∧ R.ht v < 0)),
    fun u v => by
      rw [Bool.eq_iff_iff]
      simp only [decide_eq_true_eq]
      tauto⟩ e

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
@[simp] lemma crossB_mk (u v : V) :
    R.crossB s(u, v) = decide ((R.ht u < 0 ∧ 0 < R.ht v) ∨ (0 < R.ht u ∧ R.ht v < 0)) := rfl

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma not_crossB_of_lowB {e : Sym2 V} (he : R.toBot.lowB e = true) : ¬ R.crossB e = true := by
  induction e with
  | h u v =>
    simp only [MMSReflection.lowB_mk, decide_eq_true_eq, crossB_mk] at he ⊢
    change R.ht u ≤ 0 ∧ R.ht v ≤ 0 at he
    omega

/-- The value `σ_u σ_{ρ u}` of a crossing bond, seen through the change of variables. -/
noncomputable def crossVal (q : ConfigSpace V) (e : Sym2 V) : ℝ :=
  Sym2.lift ⟨fun u v => R.toBot.qq q u * R.toBot.qq q v, fun _ _ => mul_comm _ _⟩ e

omit [Fintype V] [DecidableEq V] in
lemma spin_mul_self (s : ConfigSpace V) (v : V) : spin s v * spin s v = 1 := by
  rcases spin_eq_pm s v with h | h <;> rw [h] <;> norm_num

omit [DecidableEq V] in
/-- A crossing bond of the merged configuration does not depend on `s`. -/
lemma bond_merge_cross (s q : ConfigSpace V) {e : Sym2 V} (hE : e ∈ G.edgeFinset)
    (hc : R.crossB e = true) : bond (R.toBot.merge s q) e = R.crossVal q e := by
  induction e with
  | h u v =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hE
    simp only [crossB_mk, decide_eq_true_eq] at hc
    simp only [bond_mk, crossVal, Sym2.lift_mk]
    have key : ∀ x : V, R.ht x < 0 →
        spin (R.toBot.merge s q) x * spin (R.toBot.merge s q) (R.ρ x) =
          R.toBot.qq q x * R.toBot.qq q (R.ρ x) := by
      intro x hx
      have hx' : R.toBot.ht x ≤ 0 := by change R.ht x ≤ 0; omega
      have h1 := R.toBot.spin_merge_of_le s q hx'
      have h2 := R.toBot.spin_merge_ρ s q hx'
      change spin (R.toBot.merge s q) (R.ρ x) = _ at h2
      have hq : R.toBot.qq q (R.ρ x) = 1 := by
        unfold MMSReflection.qq
        have : ¬ R.toBot.ht (R.ρ x) < 0 := by change ¬ R.ht (R.ρ x) < 0; rw [R.ht_ρ]; omega
        simp [this]
      rw [h1, h2, hq]
      calc spin s x * (R.toBot.qq q x * spin s x)
          = R.toBot.qq q x * (spin s x * spin s x) := by ring
        _ = R.toBot.qq q x * 1 := by rw [spin_mul_self]
    rcases hc with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · have hvu := R.eq_ρ_of_adj u v hE hu hv
      subst hvu
      exact key u hu
    · have huv := R.eq_ρ_of_adj v u hE.symm hv hu
      subst huv
      rw [mul_comm (spin _ (R.ρ v)), mul_comm (R.toBot.qq q (R.ρ v))]
      exact key v hv

omit [DecidableEq V] in
/-- Edges that are neither low nor crossing are the reflections of low edges with a strictly
negative endpoint. -/
lemma sum_high_eq (σ : ConfigSpace V) :
    ∑ e ∈ G.edgeFinset.filter (fun e => ¬ R.toBot.lowB e = true ∧ ¬ R.crossB e = true),
        bond σ e =
      ∑ e ∈ G.edgeFinset.filter (fun e => R.toBot.lowB e = true ∧ R.toBot.negB e = true),
        bond σ (e.map R.ρ) := by
  have hmm : ∀ e : Sym2 V, (e.map R.ρ).map R.ρ = e := by
    intro e
    have hid : (R.ρ ∘ R.ρ) = id := funext R.ρ_ρ
    rw [Sym2.map_map, hid, Sym2.map_id, id]
  refine Finset.sum_nbij' (fun e => e.map R.ρ) (fun e => e.map R.ρ) ?_ ?_ ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he ⊢
    obtain ⟨hE, hlow, hcr⟩ := he
    induction e with
    | h u v =>
      simp only [Sym2.map_mk, SimpleGraph.mem_edgeSet, MMSReflection.lowB_mk,
        MMSReflection.negB_mk, crossB_mk, decide_eq_true_eq] at hE hlow hcr ⊢
      change ¬ (R.ht u ≤ 0 ∧ R.ht v ≤ 0) at hlow
      refine ⟨R.adj_ρ u v hE, ?_⟩
      change (R.ht (R.ρ u) ≤ 0 ∧ R.ht (R.ρ v) ≤ 0) ∧ (R.ht (R.ρ u) < 0 ∨ R.ht (R.ρ v) < 0)
      rw [R.ht_ρ, R.ht_ρ]
      omega
  · intro e he
    simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he ⊢
    obtain ⟨hE, hlow, hneg⟩ := he
    induction e with
    | h u v =>
      simp only [Sym2.map_mk, SimpleGraph.mem_edgeSet, MMSReflection.lowB_mk,
        MMSReflection.negB_mk, crossB_mk, decide_eq_true_eq] at hE hlow hneg ⊢
      change R.ht u ≤ 0 ∧ R.ht v ≤ 0 at hlow
      change R.ht u < 0 ∨ R.ht v < 0 at hneg
      refine ⟨R.adj_ρ u v hE, ?_⟩
      change ¬ (R.ht (R.ρ u) ≤ 0 ∧ R.ht (R.ρ v) ≤ 0) ∧ ¬ ((R.ht (R.ρ u) < 0 ∧ 0 < R.ht (R.ρ v)) ∨
        (0 < R.ht (R.ρ u) ∧ R.ht (R.ρ v) < 0))
      rw [R.ht_ρ, R.ht_ρ]
      omega
  · intro e _
    exact hmm e
  · intro e _
    exact hmm e
  · intro e _
    rw [hmm e]

omit [DecidableEq V] in
/-- For fixed `q`, the Boltzmann weight of the merged configuration is a positive constant (from
the crossing edges) times a product of nonnegative-coefficient binomials in the bonds of `s` over
the low edges. -/
lemma weight_merge (β : ℝ) (s q : ConfigSpace V) :
    isingWeight G β 0 (R.toBot.merge s q) =
      Real.exp (β * ∑ e ∈ G.edgeFinset.filter (fun e => R.crossB e = true), R.crossVal q e) *
      ∏ e ∈ G.edgeFinset.filter (fun e => R.toBot.lowB e = true),
        (Real.cosh (β * (1 + R.toBot.cc q e)) +
          Real.sinh (β * (1 + R.toBot.cc q e)) * bond s e) := by
  set σ := R.toBot.merge s q
  set E := G.edgeFinset
  have h1 := Finset.sum_filter_add_sum_filter_not E (fun e => R.crossB e = true)
    (fun e => bond σ e)
  have h2 := Finset.sum_filter_add_sum_filter_not (E.filter (fun e => ¬ R.crossB e = true))
    (fun e => R.toBot.lowB e = true) (fun e => bond σ e)
  have hf1 : (E.filter (fun e => ¬ R.crossB e = true)).filter (fun e => R.toBot.lowB e = true) =
      E.filter (fun e => R.toBot.lowB e = true) := by
    ext e
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨h, _⟩, hl⟩; exact ⟨h, hl⟩
    · rintro ⟨h, hl⟩; exact ⟨⟨h, R.not_crossB_of_lowB hl⟩, hl⟩
  have hf2 : (E.filter (fun e => ¬ R.crossB e = true)).filter
      (fun e => ¬ R.toBot.lowB e = true) =
      E.filter (fun e => ¬ R.toBot.lowB e = true ∧ ¬ R.crossB e = true) := by
    ext e
    simp only [Finset.mem_filter]
    tauto
  rw [hf1, hf2, R.sum_high_eq σ] at h2
  have hfilt : E.filter (fun e => R.toBot.lowB e = true ∧ R.toBot.negB e = true) =
      (E.filter (fun e => R.toBot.lowB e = true)).filter (fun e => R.toBot.negB e = true) := by
    rw [Finset.filter_filter]
  have hneg : ∑ e ∈ (E.filter (fun e => R.toBot.lowB e = true)).filter
      (fun e => R.toBot.negB e = true), bond σ (e.map R.ρ) =
      ∑ e ∈ E.filter (fun e => R.toBot.lowB e = true),
        (if R.toBot.negB e = true then bond σ (e.map R.ρ) else 0) := Finset.sum_filter _ _
  rw [hfilt, hneg, ← Finset.sum_add_distrib] at h2
  have hterm : ∀ e ∈ E.filter (fun e => R.toBot.lowB e = true),
      bond σ e + (if R.toBot.negB e = true then bond σ (e.map R.ρ) else 0) =
        (1 + R.toBot.cc q e) * bond s e := by
    intro e he
    have hl : R.toBot.lowB e = true := (Finset.mem_filter.mp he).2
    exact R.toBot.bond_merge_low s q hl
  rw [Finset.sum_congr rfl hterm] at h2
  have hcross : ∑ e ∈ E.filter (fun e => R.crossB e = true), bond σ e =
      ∑ e ∈ E.filter (fun e => R.crossB e = true), R.crossVal q e := by
    refine Finset.sum_congr rfl fun e he => ?_
    obtain ⟨hE, hc⟩ := Finset.mem_filter.mp he
    exact R.bond_merge_cross s q hE hc
  rw [hcross, ← h2] at h1
  rw [isingWeight, hamiltonian, ← h1]
  have hexp : -β * (-(∑ e ∈ E.filter (fun e => R.crossB e = true), R.crossVal q e +
      ∑ e ∈ E.filter (fun e => R.toBot.lowB e = true), (1 + R.toBot.cc q e) * bond s e) -
        0 * ∑ x, spin σ x) =
      β * ∑ e ∈ E.filter (fun e => R.crossB e = true), R.crossVal q e +
      ∑ e ∈ E.filter (fun e => R.toBot.lowB e = true),
        (β * (1 + R.toBot.cc q e)) * bond s e := by
    rw [zero_mul, sub_zero, neg_mul_neg, mul_add, Finset.mul_sum (s := E.filter _)
      (f := fun e => (1 + R.toBot.cc q e) * bond s e)]
    congr 1
    exact Finset.sum_congr rfl fun e _ => by ring
  rw [hexp, Real.exp_add, Real.exp_sum]
  congr 1
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [exp_mul_pm _ _ (bond_eq_pm s e)]
  ring

/-- **Unnormalised MMS inequality with crossing edges.** -/
theorem sum_obs_nonneg (β : ℝ) (hβ : 0 ≤ β) {a b : V} (ha : R.ht a ≤ 0)
    (hb : R.ht b ≤ 0) :
    0 ≤ ∑ σ : ConfigSpace V,
      (spin σ a * spin σ b - spin σ a * spin σ (R.ρ b)) * isingWeight G β 0 σ := by
  set F : ConfigSpace V → ℝ := fun σ =>
    (spin σ a * spin σ b - spin σ a * spin σ (R.ρ b)) * isingWeight G β 0 σ with hF
  have ha' : R.toBot.ht a ≤ 0 := ha
  have hb' : R.toBot.ht b ≤ 0 := hb
  have hinner : ∀ q : ConfigSpace V, 0 ≤ ∑ s : ConfigSpace V, F (R.toBot.merge s q) := by
    intro q
    have hrw : ∀ s : ConfigSpace V, F (R.toBot.merge s q) =
        ((1 - R.toBot.qq q b) *
          Real.exp (β * ∑ e ∈ G.edgeFinset.filter (fun e => R.crossB e = true),
            R.crossVal q e)) *
        ((spin s a * spin s b) *
          ∏ e ∈ G.edgeFinset.filter (fun e => R.toBot.lowB e = true),
            (Real.cosh (β * (1 + R.toBot.cc q e)) +
              Real.sinh (β * (1 + R.toBot.cc q e)) * bond s e)) := by
      intro s
      simp only [hF]
      have hρb := R.toBot.spin_merge_ρ s q hb'
      change spin (R.toBot.merge s q) (R.ρ b) = _ at hρb
      rw [R.weight_merge β s q, R.toBot.spin_merge_of_le s q ha',
        R.toBot.spin_merge_of_le s q hb', hρb]
      ring
    simp_rw [hrw]
    rw [← Finset.mul_sum]
    refine mul_nonneg (mul_nonneg ?_ (Real.exp_pos _).le) ?_
    · rcases R.toBot.qq_pm q b with h | h <;> rw [h] <;> norm_num
    · exact gks_kernel _ _ _
        (fun e _ => (Real.cosh_pos _).le)
        (fun e _ => Real.sinh_nonneg_iff.mpr (mul_nonneg hβ (R.toBot.one_add_cc_nonneg q e)))
        (fun e s => bond s e) (fun e _ => isSpinMonomial_bond e)
        (fun s => spin s a * spin s b)
        ((isSpinMonomial_spin a).mul (isSpinMonomial_spin b))
  have hpair : 0 ≤ ∑ p : ConfigSpace V × ConfigSpace V, F (R.toBot.mergeEquiv p).1 := by
    rw [Fintype.sum_prod_type_right]
    exact Finset.sum_nonneg fun q _ => hinner q
  rw [Equiv.sum_comp R.toBot.mergeEquiv (fun p => F p.1), Fintype.sum_prod_type] at hpair
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hpair
  rw [← Finset.mul_sum] at hpair
  have hcard : (0 : ℝ) < Fintype.card (ConfigSpace V) := by
    exact_mod_cast Fintype.card_pos
  exact nonneg_of_mul_nonneg_right hpair hcard

/-- **MMS inequality with crossing edges.** `⟨σ_a σ_{ρ b}⟩ ≤ ⟨σ_a σ_b⟩` for `ht a, ht b ≤ 0`. -/
theorem expect_le (β : ℝ) (hβ : 0 ≤ β) {a b : V} (ha : R.ht a ≤ 0) (hb : R.ht b ≤ 0) :
    isingExpectation G β 0 (fun σ => spin σ a * spin σ (R.ρ b)) ≤
      isingExpectation G β 0 (fun σ => spin σ a * spin σ b) := by
  unfold isingExpectation isingProb
  rw [← sub_nonneg, ← Finset.sum_sub_distrib]
  have h := R.sum_obs_nonneg β hβ ha hb
  have hZ := isingZ_pos G β 0
  have heq : ∀ σ : ConfigSpace V,
      isingWeight G β 0 σ / isingZ G β 0 * (spin σ a * spin σ b) -
        isingWeight G β 0 σ / isingZ G β 0 * (spin σ a * spin σ (R.ρ b)) =
      ((spin σ a * spin σ b - spin σ a * spin σ (R.ρ b)) * isingWeight G β 0 σ) /
        isingZ G β 0 := by
    intro σ; field_simp
  simp_rw [heq]
  rw [← Finset.sum_div]
  exact div_nonneg h hZ.le

/-! ### Reflection invariance and the `½ ⟨s_a s_b⟩` identity -/

/-- The reflected configuration `σ ∘ ρ`. -/
def reflectCfg (σ : ConfigSpace V) : ConfigSpace V := fun v => σ (R.ρ v)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma reflectCfg_reflectCfg (σ : ConfigSpace V) : R.reflectCfg (R.reflectCfg σ) = σ := by
  funext v; simp [reflectCfg, R.ρ_ρ]

/-- `σ ↦ σ ∘ ρ` as a permutation of configurations. -/
def reflectEquiv : ConfigSpace V ≃ ConfigSpace V :=
  Function.Involutive.toPerm R.reflectCfg R.reflectCfg_reflectCfg

/-- `ρ` as a permutation of the vertices. -/
def vertexEquiv : V ≃ V := Function.Involutive.toPerm R.ρ R.ρ_ρ

omit [DecidableEq V] in
lemma isingWeight_reflectCfg (β h : ℝ) (σ : ConfigSpace V) :
    isingWeight G β h (R.reflectCfg σ) = isingWeight G β h σ := by
  have hmm : ∀ e : Sym2 V, (e.map R.ρ).map R.ρ = e := by
    intro e
    have hid : (R.ρ ∘ R.ρ) = id := funext R.ρ_ρ
    rw [Sym2.map_map, hid, Sym2.map_id, id]
  have hbond : ∀ e : Sym2 V, bond (R.reflectCfg σ) e = bond σ (e.map R.ρ) := by
    intro e
    induction e with
    | h u v => simp only [bond_mk, Sym2.map_mk]; rfl
  have hE : ∑ e ∈ G.edgeFinset, bond (R.reflectCfg σ) e = ∑ e ∈ G.edgeFinset, bond σ e := by
    simp_rw [hbond]
    refine Finset.sum_nbij' (fun e => e.map R.ρ) (fun e => e.map R.ρ) ?_ ?_ ?_ ?_ ?_
    · intro e he
      simp only [SimpleGraph.mem_edgeFinset] at he ⊢
      induction e with
      | h u v => exact R.adj_ρ u v he
    · intro e he
      simp only [SimpleGraph.mem_edgeFinset] at he ⊢
      induction e with
      | h u v => exact R.adj_ρ u v he
    · intro e _; exact hmm e
    · intro e _; exact hmm e
    · intro e _; rfl
  have hS : ∑ x, spin (R.reflectCfg σ) x = ∑ x, spin σ x :=
    Equiv.sum_comp R.vertexEquiv (fun x => spin σ x)
  unfold isingWeight hamiltonian
  rw [hE, hS]

/-- Reflection invariance of the free Gibbs expectation: `⟨f ∘ ρ⟩ = ⟨f⟩`. -/
theorem isingExpectation_reflectCfg (β h : ℝ) (f : ConfigSpace V → ℝ) :
    isingExpectation G β h (fun σ => f (R.reflectCfg σ)) = isingExpectation G β h f := by
  unfold isingExpectation isingProb
  calc ∑ σ, isingWeight G β h σ / isingZ G β h * f (R.reflectCfg σ)
      = ∑ σ, isingWeight G β h (R.reflectEquiv σ) / isingZ G β h * f (R.reflectEquiv σ) :=
        Finset.sum_congr rfl fun σ _ => by
          change _ = isingWeight G β h (R.reflectCfg σ) / _ * _
          rw [R.isingWeight_reflectCfg]
          rfl
    _ = ∑ σ, isingWeight G β h σ / isingZ G β h * f σ :=
        Equiv.sum_comp R.reflectEquiv (fun σ => isingWeight G β h σ / isingZ G β h * f σ)

/-- The odd variable `s_v = σ_v - σ_{ρ v}`. -/
def sDiff (σ : ConfigSpace V) (v : V) : ℝ := spin σ v - spin σ (R.ρ v)

/-- **The MMS identity.** `⟨σ_a σ_b⟩ - ⟨σ_a σ_{ρ b}⟩ = ½ ⟨s_a s_b⟩` for all `a, b`. -/
theorem expect_sub_eq_half (β h : ℝ) (a b : V) :
    isingExpectation G β h (fun σ => spin σ a * spin σ b) -
        isingExpectation G β h (fun σ => spin σ a * spin σ (R.ρ b)) =
      (1 / 2) * isingExpectation G β h (fun σ => R.sDiff σ a * R.sDiff σ b) := by
  have e1 : isingExpectation G β h (fun σ => spin σ (R.ρ a) * spin σ (R.ρ b)) =
      isingExpectation G β h (fun σ => spin σ a * spin σ b) :=
    R.isingExpectation_reflectCfg β h (fun σ => spin σ a * spin σ b)
  have e2 : isingExpectation G β h (fun σ => spin σ (R.ρ a) * spin σ (R.ρ (R.ρ b))) =
      isingExpectation G β h (fun σ => spin σ a * spin σ (R.ρ b)) :=
    R.isingExpectation_reflectCfg β h (fun σ => spin σ a * spin σ (R.ρ b))
  simp only [R.ρ_ρ] at e2
  have hlin : isingExpectation G β h (fun σ => R.sDiff σ a * R.sDiff σ b) =
      isingExpectation G β h (fun σ => spin σ a * spin σ b) -
        isingExpectation G β h (fun σ => spin σ a * spin σ (R.ρ b)) -
        isingExpectation G β h (fun σ => spin σ (R.ρ a) * spin σ b) +
        isingExpectation G β h (fun σ => spin σ (R.ρ a) * spin σ (R.ρ b)) := by
    unfold isingExpectation
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [sDiff]
    ring
  rw [hlin]
  linarith

/-- **Positivity of the odd correlation.** `⟨s_a s_b⟩ ≥ 0` for `ht a, ht b ≤ 0` and `β ≥ 0`. -/
theorem expect_sDiff_nonneg (β : ℝ) (hβ : 0 ≤ β) {a b : V} (ha : R.ht a ≤ 0)
    (hb : R.ht b ≤ 0) :
    0 ≤ isingExpectation G β 0 (fun σ => R.sDiff σ a * R.sDiff σ b) := by
  have h := R.expect_sub_eq_half β 0 a b
  have hle := R.expect_le β hβ ha hb
  linarith

end MMSCrossReflection

end FiniteCrossMMS

/-! ## B. Lattice reflections with crossing edges -/

section LatticeCrossReflections

variable {d : ℕ}

/-- A reflection of `ℤ^d` preserving the `ℓ¹` distance, with an odd height vanishing only on fixed
sites, such that the only nearest-neighbour edges from `{ht < 0}` to `{ht > 0}` are `{x, ρ x}`. -/
structure LatticeCrossReflection (d : ℕ) where
  /-- The reflection. -/
  ρ : Site d → Site d
  /-- The signed distance to the reflection plane. -/
  ht : Site d → ℤ
  ρ_ρ : ∀ x, ρ (ρ x) = x
  ht_ρ : ∀ x, ht (ρ x) = -ht x
  ρ_of_ht_eq_zero : ∀ x, ht x = 0 → ρ x = x
  dist_ρ : ∀ x y, ∑ i, (ρ x i - ρ y i).natAbs = ∑ i, (x i - y i).natAbs
  eq_ρ_of_adj : ∀ x y, (hypercubicLattice d).Adj x y → ht x < 0 → 0 < ht y → y = ρ x

/-- A lattice reflection without crossing edges (site, diagonal, antidiagonal planes). -/
def LatticeReflection.toCross (L : LatticeReflection d) : LatticeCrossReflection d where
  ρ := L.ρ
  ht := L.ht
  ρ_ρ := L.ρ_ρ
  ht_ρ := L.ht_ρ
  ρ_of_ht_eq_zero := L.ρ_of_ht_eq_zero
  dist_ρ := L.dist_ρ
  eq_ρ_of_adj x y hxy hx hy := by
    have h : (hypercubicLattice d).Adj x y := hxy
    rw [hypercubicLattice_adj] at h
    have hl := L.ht_lip x y
    rw [h] at hl
    omega

namespace LatticeCrossReflection

variable (L : LatticeCrossReflection d)

/-- The restriction of a lattice reflection to a reflection-invariant finite set. -/
def toMMS (S : Finset (Site d)) (hS : ∀ x ∈ S, L.ρ x ∈ S) : MMSCrossReflection (graphS d S) where
  ρ v := ⟨L.ρ v.1, hS v.1 v.2⟩
  ht v := L.ht v.1
  ρ_ρ v := Subtype.ext (L.ρ_ρ v.1)
  ht_ρ v := L.ht_ρ v.1
  ρ_of_ht_eq_zero v hv := Subtype.ext (L.ρ_of_ht_eq_zero v.1 hv)
  adj_ρ u v huv := by
    change (hypercubicLattice d).Adj (L.ρ u.1) (L.ρ v.1)
    have h : (hypercubicLattice d).Adj u.1 v.1 := huv
    rw [hypercubicLattice_adj] at h ⊢
    rw [L.dist_ρ]; exact h
  eq_ρ_of_adj u v huv hu hv := Subtype.ext (L.eq_ρ_of_adj u.1 v.1 huv hu hv)

/-- Finite-volume MMS inequality for `freeCorr` on a reflection-invariant set. -/
theorem freeCorr_reflect_le (S : Finset (Site d)) (hS : ∀ x ∈ S, L.ρ x ∈ S) {β : ℝ}
    (hβ : 0 ≤ β) (a b : {x // x ∈ S}) (ha : L.ht a.1 ≤ 0) (hb : L.ht b.1 ≤ 0) :
    freeCorr d β S a ⟨L.ρ b.1, hS b.1 b.2⟩ ≤ freeCorr d β S a b := by
  classical
  by_cases hab : a = b
  · subst hab
    rw [freeCorr_self]
    exact (abs_le.mp (abs_freeCorr_le_one d β S _ _)).2
  have hab' : a ≠ ⟨L.ρ b.1, hS b.1 b.2⟩ := by
    intro h
    have h1 : a.1 = L.ρ b.1 := congrArg Subtype.val h
    have h2 : L.ht b.1 = 0 := by
      have := L.ht_ρ b.1; rw [← h1] at this; omega
    apply hab
    apply Subtype.ext
    rw [h1, L.ρ_of_ht_eq_zero _ h2]
  rw [freeCorr, freeCorr]
  simp only [hab', hab, ↓reduceIte]
  have hp : ∀ c : {x // x ∈ S}, a ≠ c →
      spinProd ({a, c} : Finset {x // x ∈ S}) = fun σ => spin σ a * spin σ c := by
    intro c hc
    funext σ
    exact Finset.prod_pair hc
  rw [hp _ hab', hp _ hab]
  exact (L.toMMS S hS).expect_le β hβ (b := b) ha hb

/-- The reflection-symmetrised box `B_n ∪ ρ(B_n)`. -/
noncomputable def symBox (n : ℕ) : Finset (Site d) :=
  boxFinset d n ∪ (boxFinset d n).image L.ρ

lemma symBox_invariant (n : ℕ) : ∀ x ∈ L.symBox n, L.ρ x ∈ L.symBox n := by
  intro x hx
  unfold symBox at hx ⊢
  rcases Finset.mem_union.mp hx with h | h
  · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)
  · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp h
    rw [L.ρ_ρ]
    exact Finset.mem_union_left _ hz

end LatticeCrossReflection

/-- Reflection in the bond plane `x_i = m + 1/2`, with height `2 (x_i - m) - 1`. Every edge
across the plane is `{x, x + e_i}` with `x_i = m`. -/
def bondRefl (i : Fin d) (m : ℤ) : LatticeCrossReflection d where
  ρ x := Function.update x i (2 * m + 1 - x i)
  ht x := 2 * (x i - m) - 1
  ρ_ρ x := by
    funext k
    by_cases hk : k = i
    · subst hk; simp
    · simp [Function.update_of_ne hk]
  ht_ρ x := by simp; ring
  ρ_of_ht_eq_zero x hx := by omega
  dist_ρ x y := by
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k = i
    · subst hk
      simp only [Function.update_self]
      rw [show 2 * m + 1 - x k - (2 * m + 1 - y k) = -(x k - y k) by ring, Int.natAbs_neg]
    · simp [Function.update_of_ne hk]
  eq_ρ_of_adj x y hxy hx hy := by
    have h : (hypercubicLattice d).Adj x y := hxy
    rw [hypercubicLattice_adj] at h
    have hsplit := Finset.add_sum_erase Finset.univ (fun k => (x k - y k).natAbs)
      (Finset.mem_univ i)
    rw [h] at hsplit
    have hi : (x i - y i).natAbs = 1 := by omega
    have hrest : ∀ k ∈ Finset.univ.erase i, (x k - y k).natAbs = 0 := by
      have h0 : ∑ k ∈ Finset.univ.erase i, (x k - y k).natAbs = 0 := by omega
      exact (Finset.sum_eq_zero_iff.mp h0)
    funext k
    by_cases hk : k = i
    · subst hk
      simp only [Function.update_self]
      omega
    · rw [Function.update_of_ne hk]
      have := hrest k (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)
      omega

end LatticeCrossReflections

/-! ## C. The infinite-volume MMS inequality for crossing reflections -/

section InfiniteCrossMMS

variable {d : ℕ}

private def boxFinsetEquivMMS (d n : ℕ) : sctBox d n ≃ {x // x ∈ Ising.boxFinset d n} where
  toFun x := ⟨x.1, Ising.mem_boxFinset.mpr x.2⟩
  invFun x := ⟨x.1, Ising.mem_boxFinset.mp x.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

private lemma freeBoxTwoPoint_eq_freeCorr_mms (beta : ℝ) (n : ℕ) (x y : Site d)
    (hx : x ∈ box d n) (hy : y ∈ box d n) (hxy : x ≠ y) :
    freeBoxTwoPoint d n beta x y =
      freeCorr d beta (Ising.boxFinset d n)
        ⟨x, Ising.mem_boxFinset.mpr hx⟩ ⟨y, Ising.mem_boxFinset.mpr hy⟩ := by
  let a : sctBox d n := ⟨x, hx⟩
  let b : sctBox d n := ⟨y, hy⟩
  let _ : Fintype {z // z ∈ Ising.boxFinset d n} :=
    Finset.Subtype.fintype (Ising.boxFinset d n)
  have hsub : (↑({x, y} : Finset (Site d)) : Set (Site d)) ⊆ box d n := by
    intro z hz
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl <;> assumption
  rw [freeBoxTwoPoint, integral_freeMeasure_spinProd d n beta 0 ({x, y} : Finset (Site d)) hsub]
  have hsupp : boxSpinSupport d n ({x, y} : Finset (Site d)) = ({a, b} : Finset (sctBox d n)) := by
    ext z
    simp only [boxSpinSupport, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (hz | hz)
      · exact Or.inl (Subtype.ext hz)
      · exact Or.inr (Subtype.ext hz)
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr rfl
  have hrel := Ising.isingExpectation_spinProd_relabel
    (sctBoxGraph d n) (graphS d (Ising.boxFinset d n))
    (boxFinsetEquivMMS d n) (fun _ _ => Iff.rfl) beta 0 ({a, b} : Finset (sctBox d n))
  have hmap : ({a, b} : Finset (sctBox d n)).map (boxFinsetEquivMMS d n).toEmbedding =
      ({⟨x, Ising.mem_boxFinset.mpr hx⟩,
        ⟨y, Ising.mem_boxFinset.mpr hy⟩} : Finset {z // z ∈ Ising.boxFinset d n}) := by
    ext z
    simp [a, b, boxFinsetEquivMMS]
  rw [hsupp, hrel, hmap, freeCorr, ite_eq_right]
  intro h
  exact hxy (congrArg Subtype.val h)

private lemma tendsto_freeBox_origin_mms {β : ℝ} (hβ : 0 ≤ β) (x : Site d) :
    Tendsto (fun n => freeBoxTwoPoint d n β (Percolation.origin d) x) atTop
      (nhds (freeTwoPoint d β (Percolation.origin d) x)) := by
  simpa [freeBoxTwoPoint, freeTwoPoint] using
    integral_freeMeasure_spinProd_tendsto_freeState d β hβ {Percolation.origin d, x}

/-- **Infinite-volume MMS inequality with crossing edges.** If the origin lies on the nonpositive
side of a lattice reflection (site, bond, diagonal or antidiagonal plane), then
`G_β(ρ y) ≤ G_β(y)` for every site `y` on the nonpositive side. -/
theorem freePhysTwoPoint_crossReflect_le (L : LatticeCrossReflection d)
    (h0 : L.ht (Percolation.origin d) ≤ 0) {β : ℝ} (hβ : 0 ≤ β) {y : Site d}
    (hy : L.ht y ≤ 0) :
    freePhysTwoPoint d β (L.ρ y) ≤ freePhysTwoPoint d β y := by
  by_cases hy0 : y = Percolation.origin d
  · rw [hy0]
    simpa [freePhysTwoPoint] using freePhysTwoPoint_le_one hβ (L.ρ (Percolation.origin d))
  have hρ0 : L.ρ y ≠ Percolation.origin d := by
    intro h
    have h1 := L.ht_ρ y
    rw [h] at h1
    have h2 : L.ht y = 0 := by omega
    exact hy0 (by rw [← L.ρ_of_ht_eq_zero y h2, h])
  simp only [freePhysTwoPoint, hρ0, ↓reduceIte]
  obtain ⟨N, hN⟩ :=
    Lattice.finite_subset_box ({L.ρ y} : Set (Site d)) (Set.finite_singleton _)
  refine le_of_tendsto (tendsto_freeBox_origin_mms hβ (L.ρ y)) ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  have hzn : L.ρ y ∈ box d n := box_mono d hn (hN rfl)
  have h0n : Percolation.origin d ∈ box d n := origin_mem_box' n
  rw [freeBoxTwoPoint_eq_freeCorr_mms β n _ _ h0n hzn (Ne.symm hρ0)]
  set S := L.symBox n
  have hsub : boxFinset d n ⊆ S := Finset.subset_union_left
  have hyS : y ∈ S := by
    have : y = L.ρ (L.ρ y) := (L.ρ_ρ y).symm
    rw [this]
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (mem_boxFinset.mpr hzn))
  have h0S : Percolation.origin d ∈ S := hsub (mem_boxFinset.mpr h0n)
  calc freeCorr d β (boxFinset d n) ⟨Percolation.origin d, mem_boxFinset.mpr h0n⟩
        ⟨L.ρ y, mem_boxFinset.mpr hzn⟩
      ≤ freeCorr d β S ⟨Percolation.origin d, h0S⟩ ⟨L.ρ y, L.symBox_invariant n y hyS⟩ :=
        freeCorr_mono_subset hβ hsub _ _
    _ ≤ freeCorr d β S ⟨Percolation.origin d, h0S⟩ ⟨y, hyS⟩ :=
        L.freeCorr_reflect_le S (L.symBox_invariant n) hβ ⟨_, h0S⟩ ⟨y, hyS⟩ h0 hy
    _ ≤ freePhysTwoPoint d β (y - Percolation.origin d) :=
        freeCorr_le_freePhysTwoPoint_sub hβ S _ _
    _ = freePhysTwoPoint d β y := by
        congr 1; funext i; change y i - 0 = y i; ring

end InfiniteCrossMMS

/-! ## D. Step-one coordinate monotonicity and shell ordering in every dimension -/

section Monotonicity

variable {d : ℕ} {β : ℝ}

/-- **Step-one monotonicity.** `G_β(x + e_i) ≤ G_β(x)` for `x_i ≥ 0` (bond plane
`x_i = x_i + 1/2`). -/
theorem freePhysTwoPoint_update_succ_le (hβ : 0 ≤ β) (x : Site d) (i : Fin d) (hx : 0 ≤ x i) :
    freePhysTwoPoint d β (Function.update x i (x i + 1)) ≤ freePhysTwoPoint d β x := by
  have h := freePhysTwoPoint_crossReflect_le (bondRefl i (x i))
    (by simp [bondRefl, Percolation.origin]; omega) hβ (y := x) (by simp [bondRefl])
  have hρ : (bondRefl i (x i)).ρ x = Function.update x i (x i + 1) := by
    simp only [bondRefl]
    congr 1
    ring
  rwa [hρ] at h

/-- Monotonicity along one coordinate: `G_β(x[i ↦ t]) ≤ G_β(x[i ↦ s])` for `0 ≤ s ≤ t`. -/
theorem freePhysTwoPoint_update_anti (hβ : 0 ≤ β) (x : Site d) (i : Fin d) {s t : ℤ}
    (hs : 0 ≤ s) (hst : s ≤ t) :
    freePhysTwoPoint d β (Function.update x i t) ≤
      freePhysTwoPoint d β (Function.update x i s) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, t = s + k := ⟨(t - s).toNat, by omega⟩
  induction k with
  | zero => simp
  | succ k ih =>
    have h := freePhysTwoPoint_update_succ_le hβ (Function.update x i (s + k)) i
      (by simp; omega)
    simp only [Function.update_self, Function.update_idem] at h
    push_cast
    rw [← add_assoc]
    exact h.trans (ih (by omega))

/-- Sign symmetry: `G_β(x[i ↦ -t]) = G_β(x[i ↦ t])` (site plane `x_i = 0`). -/
theorem freePhysTwoPoint_update_neg (hβ : 0 ≤ β) (x : Site d) (i : Fin d) (t : ℤ) :
    freePhysTwoPoint d β (Function.update x i (-t)) =
      freePhysTwoPoint d β (Function.update x i t) := by
  have h := freePhysTwoPoint_reflect_eq (coordRefl i 0) (by simp [coordRefl, Percolation.origin])
    hβ (Function.update x i t)
  have hρ : (coordRefl i 0).ρ (Function.update x i t) = Function.update x i (-t) := by
    simp [coordRefl]
  rwa [hρ] at h

/-- `G_β(x[i ↦ t]) = G_β(x[i ↦ |t|])`. -/
theorem freePhysTwoPoint_update_abs (hβ : 0 ≤ β) (x : Site d) (i : Fin d) (t : ℤ) :
    freePhysTwoPoint d β (Function.update x i t) =
      freePhysTwoPoint d β (Function.update x i |t|) := by
  rcases abs_choice t with h | h <;> rw [h]
  exact (freePhysTwoPoint_update_neg hβ x i t).symm

/-- Monotonicity in one coordinate's absolute value. -/
theorem freePhysTwoPoint_update_abs_anti (hβ : 0 ≤ β) (x : Site d) (i : Fin d) {s t : ℤ}
    (hst : |s| ≤ |t|) :
    freePhysTwoPoint d β (Function.update x i t) ≤
      freePhysTwoPoint d β (Function.update x i s) := by
  rw [freePhysTwoPoint_update_abs hβ x i t, freePhysTwoPoint_update_abs hβ x i s]
  exact freePhysTwoPoint_update_anti hβ x i (abs_nonneg s) hst

/-- **Coordinatewise monotonicity.** `G_β(y) ≤ G_β(x)` whenever `|x_k| ≤ |y_k|` for every `k`. -/
theorem freePhysTwoPoint_le_of_abs_le (hβ : 0 ≤ β) {x y : Site d}
    (hxy : ∀ k, |x k| ≤ |y k|) :
    freePhysTwoPoint d β y ≤ freePhysTwoPoint d β x := by
  classical
  let z : Finset (Fin d) → Site d := fun s k => if k ∈ s then y k else x k
  have key : ∀ s : Finset (Fin d), freePhysTwoPoint d β (z s) ≤ freePhysTwoPoint d β x := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have : z ∅ = x := by funext k; simp [z]
      rw [this]
    | insert i s hi ih =>
      have hz : z (insert i s) = Function.update (z s) i (y i) := by
        funext k
        by_cases hk : k = i
        · subst hk; simp [z]
        · simp [z, hk]
      have hzi : Function.update (z s) i (x i) = z s := by
        funext k
        by_cases hk : k = i
        · subst hk; simp [z, hi]
        · simp [Function.update_of_ne hk]
      rw [hz]
      have h := freePhysTwoPoint_update_abs_anti hβ (z s) i (hxy i)
      rw [hzi] at h
      exact h.trans ih
  have : z Finset.univ = y := by funext k; simp [z]
  rw [← this]
  exact key Finset.univ

/-- Coordinate swap symmetry: `G_β(x ∘ swap i j) = G_β(x)` (diagonal plane `x_i = x_j`). -/
theorem freePhysTwoPoint_comp_swap (hβ : 0 ≤ β) (x : Site d) (i j : Fin d) :
    freePhysTwoPoint d β (fun k => x (Equiv.swap i j k)) = freePhysTwoPoint d β x := by
  by_cases hij : i = j
  · subst hij; simp
  have h := freePhysTwoPoint_reflect_eq (diagRefl i j hij 0)
    (by simp [diagRefl, Percolation.origin]) hβ x
  have hρ : (diagRefl i j hij 0).ρ x = fun k => x (Equiv.swap i j k) := by
    funext k
    by_cases hki : k = i
    · subst hki; simp [diagRefl]
    · by_cases hkj : k = j
      · subst hkj; simp [diagRefl, hki]
      · simp [diagRefl, hki, hkj, Equiv.swap_apply_of_ne_of_ne hki hkj]
  rwa [hρ] at h

/-- All axes are equivalent: `G_β(n e_i) = G_β(n e_j)`. -/
theorem freePhysTwoPoint_single_eq (hβ : 0 ≤ β) (i j : Fin d) (n : ℤ) :
    freePhysTwoPoint d β (Pi.single i n) = freePhysTwoPoint d β (Pi.single j n) := by
  classical
  rw [← freePhysTwoPoint_comp_swap hβ (Pi.single i n) i j]
  congr 1
  funext k
  by_cases hkj : k = j
  · subst hkj; simp
  · by_cases hki : k = i
    · subst hki; simp [Equiv.swap_apply_left, Ne.symm hkj, hkj]
    · simp [Equiv.swap_apply_of_ne_of_ne hki hkj, hki, hkj]

/-- **Shell ordering.** On the shell `‖x‖_∞ = n`, the two-point function lies between its value
at the corner `(n, …, n)` and its value on an axis:
`G_β(n, …, n) ≤ G_β(x) ≤ G_β(n e_{i₀})`. -/
theorem freePhysTwoPoint_shell (hβ : 0 ≤ β) (n : ℕ) (x : Site d) (hx : ∀ k, |x k| ≤ n)
    (i : Fin d) (hi : |x i| = n) (i₀ : Fin d) :
    freePhysTwoPoint d β (fun _ => (n : ℤ)) ≤ freePhysTwoPoint d β x ∧
      freePhysTwoPoint d β x ≤ freePhysTwoPoint d β (Pi.single i₀ (n : ℤ)) := by
  classical
  refine ⟨freePhysTwoPoint_le_of_abs_le hβ fun k => ?_, ?_⟩
  · have : |((n : ℕ) : ℤ)| = n := abs_of_nonneg (by positivity)
    simpa [this] using hx k
  · rw [← freePhysTwoPoint_single_eq hβ i i₀]
    refine freePhysTwoPoint_le_of_abs_le hβ fun k => ?_
    by_cases hk : k = i
    · subst hk; simp [hi]
    · simp [hk]

end Monotonicity

end Triviality
end Ising
end StatMech
