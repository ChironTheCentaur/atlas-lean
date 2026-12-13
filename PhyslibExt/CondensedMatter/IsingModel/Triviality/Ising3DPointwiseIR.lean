/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.Ising3DIRBounds

/-!
# Messager–Miracle-Solé Reflections and Pointwise `d = 3` Critical Infrared Decay

This module proves the Messager–Miracle-Solé (MMS) reflection inequality for the free-boundary
nearest-neighbour Ising model, and combines it with the unconditional critical ball bound of
`Ising3DIRBounds` to obtain the pointwise infrared decay `G(n e₁) ≤ C / n` of the critical
three-dimensional two-point function `G = freePhysTwoPoint 3 (Ising.betaC 3)`.

## Main results (all unconditional)

* `MMSReflection.sum_obs_nonneg`, `MMSReflection.expect_le`: finite-graph MMS inequality.
  If `ρ` is an involutive automorphism of a finite graph with a height `ht` that is odd under
  `ρ`, vanishes only on fixed points, and has no edge from `ht < 0` to `ht > 0`, then
  `⟨σ_a σ_{ρ b}⟩ ≤ ⟨σ_a σ_b⟩` whenever `ht a ≤ 0` and `ht b ≤ 0`.
* `freePhysTwoPoint_reflect_le`: the infinite-volume MMS inequality
  `G_β(ρ y) ≤ G_β(y)` on `ℤ^d` for every `LatticeReflection` with the origin on the
  nonpositive side.
* `freePhysTwoPoint_axis_le_orthant`: `G(a + b + c, 0, 0) ≤ G(a, b, c)` for `a, b, c ≥ 0`.
* `ising3d_critical_axis_le`: `G(n e₀) ≤ C / n` at `β_c(3)` for every `n ≥ 1`.

## References

- A. Messager and S. Miracle-Solé, *Correlation functions and boundary conditions in the Ising
  ferromagnet*, J. Stat. Phys. 17 (1977), 245–262.
- J. Ginibre, *General formulation of Griffiths' inequalities*, Comm. Math. Phys. 16 (1970),
  310–328.
- J. Fröhlich, B. Simon, and T. Spencer, *Infrared bounds, phase transitions and
  continuous symmetry breaking*, Comm. Math. Phys. 50 (1976), 79–95.
-/

@[expose] public section

open Filter Finset
open scoped BigOperators

namespace StatMech
namespace Ising
namespace Triviality

open StatMech.Lattice StatMech.Percolation StatMech.Sharpness
open StatMech.Ising StatMech.Ising.Infrared

/-! ## A. The finite-graph Messager–Miracle-Solé inequality -/

section FiniteMMS

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Reflection data for the MMS inequality on a finite graph `G`: an involutive automorphism `ρ`
and a height function `ht` with `ht ∘ ρ = -ht`, whose zero set is fixed by `ρ`, and such that no
edge joins `{ht < 0}` to `{ht > 0}`. -/
structure MMSReflection (G : SimpleGraph V) where
  /-- The reflection. -/
  ρ : V → V
  /-- The signed distance to the reflection plane. -/
  ht : V → ℤ
  ρ_ρ : ∀ v, ρ (ρ v) = v
  ht_ρ : ∀ v, ht (ρ v) = -ht v
  ρ_of_ht_eq_zero : ∀ v, ht v = 0 → ρ v = v
  adj_ρ : ∀ u v, G.Adj u v → G.Adj (ρ u) (ρ v)
  ht_le_of_adj : ∀ u v, G.Adj u v → ht u < 0 → ht v ≤ 0

namespace MMSReflection

variable {G : SimpleGraph V} [DecidableRel G.Adj] (R : MMSReflection G)

/-- The merged configuration: equal to `s` on `{ht ≤ 0}` and to `q · s ∘ ρ` on `{ht > 0}`. -/
def merge (s q : ConfigSpace V) : ConfigSpace V :=
  fun v => if R.ht v ≤ 0 then s v else (q v == s (R.ρ v))

/-- The complementary coordinates of the change of variables. -/
def other (s q : ConfigSpace V) : ConfigSpace V :=
  fun v => if R.ht v ≤ 0 then q v else s v

/-- Inverse of the change of variables, first component. -/
def unmergeS (σ τ : ConfigSpace V) : ConfigSpace V :=
  fun v => if R.ht v ≤ 0 then σ v else τ v

/-- Inverse of the change of variables, second component. -/
def unmergeQ (σ τ : ConfigSpace V) : ConfigSpace V :=
  fun v => if R.ht v ≤ 0 then τ v else (σ v == σ (R.ρ v))

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma ht_ρ_le_of_not_le {v : V} (hv : ¬ R.ht v ≤ 0) : R.ht (R.ρ v) ≤ 0 := by
  rw [R.ht_ρ]; omega

lemma bool_beq_beq (a b : Bool) : ((a == b) == b) = a := by
  cases a <;> cases b <;> rfl

/-- Ginibre-type change of variables `(s, q) ↦ (merge s q, other s q)`. -/
def mergeEquiv : ConfigSpace V × ConfigSpace V ≃ ConfigSpace V × ConfigSpace V where
  toFun p := (R.merge p.1 p.2, R.other p.1 p.2)
  invFun p := (R.unmergeS p.1 p.2, R.unmergeQ p.1 p.2)
  left_inv := by
    rintro ⟨s, q⟩
    refine Prod.ext (funext fun v => ?_) (funext fun v => ?_)
    · simp only [unmergeS, merge, other]
      split_ifs <;> rfl
    · simp only [unmergeQ, merge, other]
      by_cases hv : R.ht v ≤ 0
      · simp [hv]
      · have h2 := R.ht_ρ_le_of_not_le hv
        simp only [hv, h2, ite_true, ite_false]
        exact bool_beq_beq _ _
  right_inv := by
    rintro ⟨σ, τ⟩
    refine Prod.ext (funext fun v => ?_) (funext fun v => ?_)
    · simp only [unmergeS, merge, unmergeQ]
      by_cases hv : R.ht v ≤ 0
      · simp [hv]
      · have h2 := R.ht_ρ_le_of_not_le hv
        simp only [hv, h2, ite_true, ite_false]
        exact bool_beq_beq _ _
    · simp only [unmergeS, other, unmergeQ]
      split_ifs <;> rfl

/-- The sign `σ_{ρ v} σ_v` seen through the change of variables. -/
noncomputable def qq (q : ConfigSpace V) (v : V) : ℝ :=
  if R.ht v < 0 then spin q (R.ρ v) else 1

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma qq_pm (q : ConfigSpace V) (v : V) : R.qq q v = 1 ∨ R.qq q v = -1 := by
  unfold qq
  split_ifs
  · exact spin_eq_pm q _
  · exact Or.inl rfl

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma spin_merge_of_le (s q : ConfigSpace V) {v : V} (hv : R.ht v ≤ 0) :
    spin (R.merge s q) v = spin s v := by
  simp [spin, merge, hv]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma spin_merge_ρ (s q : ConfigSpace V) {v : V} (hv : R.ht v ≤ 0) :
    spin (R.merge s q) (R.ρ v) = R.qq q v * spin s v := by
  by_cases hlt : R.ht v < 0
  · have hnot : ¬ R.ht (R.ρ v) ≤ 0 := by rw [R.ht_ρ]; omega
    have hm : R.merge s q (R.ρ v) = (q (R.ρ v) == s v) := by
      simp [merge, hnot, R.ρ_ρ]
    simp only [qq, hlt, ite_true]
    unfold spin
    rw [hm]
    cases q (R.ρ v) <;> cases s v <;> simp
  · have h0 : R.ht v = 0 := by omega
    rw [R.ρ_of_ht_eq_zero v h0, R.spin_merge_of_le s q hv]
    simp [qq, hlt]

/-- Edges with both endpoints on the closed nonpositive side. -/
def lowB (e : Sym2 V) : Bool :=
  Sym2.lift ⟨fun u v => decide (R.ht u ≤ 0 ∧ R.ht v ≤ 0), fun u v => by
    simp only [and_comm]⟩ e

/-- Edges with at least one endpoint strictly on the negative side. -/
def negB (e : Sym2 V) : Bool :=
  Sym2.lift ⟨fun u v => decide (R.ht u < 0 ∨ R.ht v < 0), fun u v => by
    simp only [or_comm]⟩ e

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
@[simp] lemma lowB_mk (u v : V) : R.lowB s(u, v) = decide (R.ht u ≤ 0 ∧ R.ht v ≤ 0) := rfl

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
@[simp] lemma negB_mk (u v : V) : R.negB s(u, v) = decide (R.ht u < 0 ∨ R.ht v < 0) := rfl

/-- The edge coefficient `c_e ∈ {-1, 0, 1}` of the reflected bond. -/
noncomputable def cc (q : ConfigSpace V) (e : Sym2 V) : ℝ :=
  if R.negB e then
    Sym2.lift ⟨fun u v => R.qq q u * R.qq q v, fun _ _ => mul_comm _ _⟩ e
  else 0

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma one_add_cc_nonneg (q : ConfigSpace V) (e : Sym2 V) : 0 ≤ 1 + R.cc q e := by
  induction e with
  | h u v =>
    unfold cc
    split_ifs
    · simp only [Sym2.lift_mk]
      rcases R.qq_pm q u with hu | hu <;> rcases R.qq_pm q v with hv | hv <;>
        rw [hu, hv] <;> norm_num
    · norm_num

omit [DecidableEq V] in
/-- High edges are the reflections of low edges with a strictly negative endpoint. -/
lemma sum_high_eq (σ : ConfigSpace V) :
    ∑ e ∈ G.edgeFinset.filter (fun e => ¬ R.lowB e = true), bond σ e =
      ∑ e ∈ G.edgeFinset.filter (fun e => R.lowB e = true ∧ R.negB e = true),
        bond σ (e.map R.ρ) := by
  have hmm : ∀ e : Sym2 V, (e.map R.ρ).map R.ρ = e := by
    intro e
    have hid : (R.ρ ∘ R.ρ) = id := funext R.ρ_ρ
    rw [Sym2.map_map, hid, Sym2.map_id, id]
  refine Finset.sum_nbij' (fun e => e.map R.ρ) (fun e => e.map R.ρ) ?_ ?_ ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he ⊢
    obtain ⟨hE, hlow⟩ := he
    induction e with
    | h u v =>
      simp only [Sym2.map_mk, SimpleGraph.mem_edgeSet, lowB_mk, negB_mk,
        decide_eq_true_eq] at hE hlow ⊢
      refine ⟨R.adj_ρ u v hE, ?_, ?_⟩
      · have h1 := R.ht_le_of_adj u v hE
        have h2 := R.ht_le_of_adj v u hE.symm
        rw [R.ht_ρ, R.ht_ρ]
        constructor <;> omega
      · rw [R.ht_ρ, R.ht_ρ]
        omega
  · intro e he
    simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he ⊢
    obtain ⟨hE, hlow, hneg⟩ := he
    induction e with
    | h u v =>
      simp only [Sym2.map_mk, SimpleGraph.mem_edgeSet, lowB_mk, negB_mk,
        decide_eq_true_eq] at hE hlow hneg ⊢
      refine ⟨R.adj_ρ u v hE, ?_⟩
      rw [R.ht_ρ, R.ht_ρ]
      omega
  · intro e _
    exact hmm e
  · intro e _
    exact hmm e
  · intro e _
    rw [hmm e]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma bond_merge_low (s q : ConfigSpace V) {e : Sym2 V} (he : R.lowB e = true) :
    bond (R.merge s q) e + (if R.negB e then bond (R.merge s q) (e.map R.ρ) else 0) =
      (1 + R.cc q e) * bond s e := by
  induction e with
  | h u v =>
    simp only [lowB_mk, decide_eq_true_eq] at he
    obtain ⟨hu, hv⟩ := he
    simp only [Sym2.map_mk, bond_mk, cc, Sym2.lift_mk]
    rw [R.spin_merge_of_le s q hu, R.spin_merge_of_le s q hv]
    split_ifs
    · rw [R.spin_merge_ρ s q hu, R.spin_merge_ρ s q hv]
      ring
    · ring

omit [DecidableEq V] in
/-- For fixed `q`, the Boltzmann weight of the merged configuration is a product of
nonnegative-coefficient binomials in the bonds of `s` over the low edges. -/
lemma weight_merge (β : ℝ) (s q : ConfigSpace V) :
    isingWeight G β 0 (R.merge s q) =
      ∏ e ∈ G.edgeFinset.filter (fun e => R.lowB e = true),
        (Real.cosh (β * (1 + R.cc q e)) + Real.sinh (β * (1 + R.cc q e)) * bond s e) := by
  set σ := R.merge s q
  have hsplit := Finset.sum_filter_add_sum_filter_not G.edgeFinset
    (fun e => R.lowB e = true) (fun e => bond σ e)
  rw [R.sum_high_eq σ] at hsplit
  have hfilt : G.edgeFinset.filter (fun e => R.lowB e = true ∧ R.negB e = true) =
      (G.edgeFinset.filter (fun e => R.lowB e = true)).filter (fun e => R.negB e = true) := by
    rw [Finset.filter_filter]
  have hneg : ∑ e ∈ (G.edgeFinset.filter (fun e => R.lowB e = true)).filter
      (fun e => R.negB e = true), bond σ (e.map R.ρ) =
      ∑ e ∈ G.edgeFinset.filter (fun e => R.lowB e = true),
        (if R.negB e = true then bond σ (e.map R.ρ) else 0) := Finset.sum_filter _ _
  rw [hfilt, hneg, ← Finset.sum_add_distrib] at hsplit
  have hterm : ∀ e ∈ G.edgeFinset.filter (fun e => R.lowB e = true),
      bond σ e + (if R.negB e = true then bond σ (e.map R.ρ) else 0) =
        (1 + R.cc q e) * bond s e := by
    intro e he
    have hl : R.lowB e = true := (Finset.mem_filter.mp he).2
    simpa using R.bond_merge_low s q hl
  rw [Finset.sum_congr rfl hterm] at hsplit
  rw [isingWeight, hamiltonian, ← hsplit]
  have hexp : -β * (-(∑ e ∈ G.edgeFinset.filter (fun e => R.lowB e = true),
      (1 + R.cc q e) * bond s e) - 0 * ∑ x, spin σ x) =
      ∑ e ∈ G.edgeFinset.filter (fun e => R.lowB e = true),
        (β * (1 + R.cc q e)) * bond s e := by
    rw [zero_mul, sub_zero, neg_mul_neg, Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => by ring
  rw [hexp, Real.exp_sum]
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [exp_mul_pm _ _ (bond_eq_pm s e)]
  ring

/-- **Unnormalised MMS inequality.** -/
theorem sum_obs_nonneg (β : ℝ) (hβ : 0 ≤ β) {a b : V} (ha : R.ht a ≤ 0)
    (hb : R.ht b ≤ 0) :
    0 ≤ ∑ σ : ConfigSpace V,
      (spin σ a * spin σ b - spin σ a * spin σ (R.ρ b)) * isingWeight G β 0 σ := by
  set F : ConfigSpace V → ℝ := fun σ =>
    (spin σ a * spin σ b - spin σ a * spin σ (R.ρ b)) * isingWeight G β 0 σ with hF
  have hinner : ∀ q : ConfigSpace V, 0 ≤ ∑ s : ConfigSpace V, F (R.merge s q) := by
    intro q
    have hrw : ∀ s : ConfigSpace V, F (R.merge s q) =
        (1 - R.qq q b) * ((spin s a * spin s b) *
          ∏ e ∈ G.edgeFinset.filter (fun e => R.lowB e = true),
            (Real.cosh (β * (1 + R.cc q e)) +
              Real.sinh (β * (1 + R.cc q e)) * bond s e)) := by
      intro s
      simp only [hF]
      rw [R.weight_merge β s q, R.spin_merge_of_le s q ha, R.spin_merge_of_le s q hb,
        R.spin_merge_ρ s q hb]
      ring
    simp_rw [hrw]
    rw [← Finset.mul_sum]
    refine mul_nonneg ?_ ?_
    · rcases R.qq_pm q b with h | h <;> rw [h] <;> norm_num
    · exact gks_kernel _ _ _
        (fun e _ => (Real.cosh_pos _).le)
        (fun e _ => Real.sinh_nonneg_iff.mpr (mul_nonneg hβ (R.one_add_cc_nonneg q e)))
        (fun e s => bond s e) (fun e _ => isSpinMonomial_bond e)
        (fun s => spin s a * spin s b)
        ((isSpinMonomial_spin a).mul (isSpinMonomial_spin b))
  have hpair : 0 ≤ ∑ p : ConfigSpace V × ConfigSpace V, F (R.mergeEquiv p).1 := by
    rw [Fintype.sum_prod_type_right]
    exact Finset.sum_nonneg fun q _ => hinner q
  rw [Equiv.sum_comp R.mergeEquiv (fun p => F p.1), Fintype.sum_prod_type] at hpair
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hpair
  rw [← Finset.mul_sum] at hpair
  have hcard : (0 : ℝ) < Fintype.card (ConfigSpace V) := by
    exact_mod_cast Fintype.card_pos
  exact nonneg_of_mul_nonneg_right hpair hcard

/-- **MMS inequality (normalised).** `⟨σ_a σ_{ρ b}⟩ ≤ ⟨σ_a σ_b⟩` for `ht a, ht b ≤ 0`. -/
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

end MMSReflection

end FiniteMMS

/-! ## B. Lattice reflections of `ℤ^d` -/

section LatticeReflections

variable {d : ℕ}

/-- A reflection of `ℤ^d` preserving the `ℓ¹` distance, with a `1`-Lipschitz height function
that is odd under the reflection and vanishes only on fixed sites. -/
structure LatticeReflection (d : ℕ) where
  /-- The reflection. -/
  ρ : Site d → Site d
  /-- The signed distance to the reflection plane. -/
  ht : Site d → ℤ
  ρ_ρ : ∀ x, ρ (ρ x) = x
  ht_ρ : ∀ x, ht (ρ x) = -ht x
  ρ_of_ht_eq_zero : ∀ x, ht x = 0 → ρ x = x
  dist_ρ : ∀ x y, ∑ i, (ρ x i - ρ y i).natAbs = ∑ i, (x i - y i).natAbs
  ht_lip : ∀ x y, (ht x - ht y).natAbs ≤ ∑ i, (x i - y i).natAbs

namespace LatticeReflection

variable (L : LatticeReflection d)

/-- The restriction of a lattice reflection to a reflection-invariant finite set. -/
def toMMS (S : Finset (Site d)) (hS : ∀ x ∈ S, L.ρ x ∈ S) : MMSReflection (graphS d S) where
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
  ht_le_of_adj u v huv hu := by
    have h : (hypercubicLattice d).Adj u.1 v.1 := huv
    rw [hypercubicLattice_adj] at h
    have hl := L.ht_lip u.1 v.1
    rw [h] at hl
    change L.ht u.1 < 0 at hu
    change L.ht v.1 ≤ 0
    omega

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

end LatticeReflection

/-! ### Coordinate, diagonal and antidiagonal reflections -/

/-- Reflection in the coordinate plane `x_i = m`. -/
def coordRefl (i : Fin d) (m : ℤ) : LatticeReflection d where
  ρ x := Function.update x i (2 * m - x i)
  ht x := x i - m
  ρ_ρ x := by
    funext k
    by_cases hk : k = i
    · subst hk; simp
    · simp [Function.update_of_ne hk]
  ht_ρ x := by simp; ring
  ρ_of_ht_eq_zero x hx := by
    funext k
    by_cases hk : k = i
    · subst hk; simp; omega
    · simp [Function.update_of_ne hk]
  dist_ρ x y := by
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k = i
    · subst hk
      simp only [Function.update_self]
      rw [show 2 * m - x k - (2 * m - y k) = -(x k - y k) by ring, Int.natAbs_neg]
    · simp [Function.update_of_ne hk]
  ht_lip x y := by
    rw [show x i - m - (y i - m) = x i - y i by ring]
    exact Finset.single_le_sum (f := fun k => (x k - y k).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)

lemma sum_natAbs_swap {i j : Fin d} (f : Fin d → ℕ) :
    ∑ k, f (Equiv.swap i j k) = ∑ k, f k :=
  Equiv.sum_comp (Equiv.swap i j) f

lemma pair_le_sum {i j : Fin d} (hij : i ≠ j) (f : Fin d → ℕ) : f i + f j ≤ ∑ k, f k := by
  rw [← Finset.sum_pair hij]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    fun _ _ _ => Nat.zero_le _

/-- Reflection in the diagonal plane `x_i - x_j = m`. -/
def diagRefl (i j : Fin d) (hij : i ≠ j) (m : ℤ) : LatticeReflection d where
  ρ x k := if k = i then x j + m else if k = j then x i - m else x k
  ht x := x i - x j - m
  ρ_ρ x := by
    funext k
    by_cases hki : k = i
    · subst hki; simp [hij.symm]
    · by_cases hkj : k = j
      · subst hkj; simp [hki]
      · simp [hki, hkj]
  ht_ρ x := by simp [hij.symm]; ring
  ρ_of_ht_eq_zero x hx := by
    funext k
    by_cases hki : k = i
    · subst hki; simp; omega
    · by_cases hkj : k = j
      · subst hkj; simp [hki]; omega
      · simp [hki, hkj]
  dist_ρ x y := by
    rw [← sum_natAbs_swap (i := i) (j := j) (fun k => (x k - y k).natAbs)]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hki : k = i
    · subst hki; simp
    · by_cases hkj : k = j
      · subst hkj; simp [hki]
      · simp [hki, hkj, Equiv.swap_apply_of_ne_of_ne hki hkj]
  ht_lip x y := by
    have h := pair_le_sum hij (fun k => (x k - y k).natAbs)
    have : (x i - x j - m - (y i - y j - m)).natAbs ≤
        (x i - y i).natAbs + (x j - y j).natAbs := by omega
    exact this.trans h

/-- Reflection in the antidiagonal plane `x_i + x_j = m`. -/
def antiRefl (i j : Fin d) (hij : i ≠ j) (m : ℤ) : LatticeReflection d where
  ρ x k := if k = i then m - x j else if k = j then m - x i else x k
  ht x := x i + x j - m
  ρ_ρ x := by
    funext k
    by_cases hki : k = i
    · subst hki; simp [hij.symm]
    · by_cases hkj : k = j
      · subst hkj; simp [hki]
      · simp [hki, hkj]
  ht_ρ x := by simp [hij.symm]; ring
  ρ_of_ht_eq_zero x hx := by
    funext k
    by_cases hki : k = i
    · subst hki; simp; omega
    · by_cases hkj : k = j
      · subst hkj; simp [hki]; omega
      · simp [hki, hkj]
  dist_ρ x y := by
    rw [← sum_natAbs_swap (i := i) (j := j) (fun k => (x k - y k).natAbs)]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hki : k = i
    · subst hki
      simp only [ite_true, Equiv.swap_apply_left]
      rw [show m - x j - (m - y j) = -(x j - y j) by ring, Int.natAbs_neg]
    · by_cases hkj : k = j
      · subst hkj
        simp only [hki, ite_false, ite_true, Equiv.swap_apply_right]
        rw [show m - x i - (m - y i) = -(x i - y i) by ring, Int.natAbs_neg]
      · simp [hki, hkj, Equiv.swap_apply_of_ne_of_ne hki hkj]
  ht_lip x y := by
    have h := pair_le_sum hij (fun k => (x k - y k).natAbs)
    have : (x i + x j - m - (y i + y j - m)).natAbs ≤
        (x i - y i).natAbs + (x j - y j).natAbs := by omega
    exact this.trans h

end LatticeReflections

/-! ## C. The infinite-volume MMS inequality -/

section InfiniteMMS

variable {d : ℕ}

private def boxFinsetEquivP15 (d n : ℕ) : sctBox d n ≃ {x // x ∈ Ising.boxFinset d n} where
  toFun x := ⟨x.1, Ising.mem_boxFinset.mpr x.2⟩
  invFun x := ⟨x.1, Ising.mem_boxFinset.mp x.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

private lemma freeBoxTwoPoint_eq_freeCorr_p15 (beta : ℝ) (n : ℕ) (x y : Site d)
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
    (boxFinsetEquivP15 d n) (fun _ _ => Iff.rfl) beta 0 ({a, b} : Finset (sctBox d n))
  have hmap : ({a, b} : Finset (sctBox d n)).map (boxFinsetEquivP15 d n).toEmbedding =
      ({⟨x, Ising.mem_boxFinset.mpr hx⟩,
        ⟨y, Ising.mem_boxFinset.mpr hy⟩} : Finset {z // z ∈ Ising.boxFinset d n}) := by
    ext z
    simp [a, b, boxFinsetEquivP15]
  rw [hsupp, hrel, hmap, freeCorr, ite_eq_right]
  intro h
  exact hxy (congrArg Subtype.val h)

private lemma tendsto_freeBox_origin {β : ℝ} (hβ : 0 ≤ β) (x : Site d) :
    Tendsto (fun n => freeBoxTwoPoint d n β (Percolation.origin d) x) atTop
      (nhds (freeTwoPoint d β (Percolation.origin d) x)) := by
  simpa [freeBoxTwoPoint, freeTwoPoint] using
    integral_freeMeasure_spinProd_tendsto_freeState d β hβ {Percolation.origin d, x}

/-- The infinite-volume free two-point function is at most `1` (`β ≥ 0`). -/
theorem freePhysTwoPoint_le_one {β : ℝ} (hβ : 0 ≤ β) (x : Site d) :
    freePhysTwoPoint d β x ≤ 1 := by
  by_cases hx : x = Percolation.origin d
  · simp [freePhysTwoPoint, hx]
  simp only [freePhysTwoPoint, hx, ↓reduceIte]
  obtain ⟨N, hN⟩ := Lattice.finite_subset_box ({x} : Set (Site d)) (Set.finite_singleton x)
  refine le_of_tendsto (tendsto_freeBox_origin hβ x) ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  have hxn : x ∈ box d n := box_mono d hn (hN rfl)
  rw [freeBoxTwoPoint_eq_freeCorr_p15 β n _ _ (origin_mem_box' n) hxn (Ne.symm hx)]
  exact (abs_le.mp (abs_freeCorr_le_one d β _ _ _)).2

/-- **Infinite-volume MMS inequality.** If the origin lies on the nonpositive side of a lattice
reflection, then `G_β(ρ y) ≤ G_β(y)` for every site `y` on the nonpositive side. -/
theorem freePhysTwoPoint_reflect_le (L : LatticeReflection d)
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
  refine le_of_tendsto (tendsto_freeBox_origin hβ (L.ρ y)) ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  have hzn : L.ρ y ∈ box d n := box_mono d hn (hN rfl)
  have h0n : Percolation.origin d ∈ box d n := origin_mem_box' n
  rw [freeBoxTwoPoint_eq_freeCorr_p15 β n _ _ h0n hzn (Ne.symm hρ0)]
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

end InfiniteMMS

/-! ## D. Pointwise axis decay at `β_c(3)` -/

section AxisDecay

/-- Shorthand for the critical three-dimensional two-point function. -/
local notation "Gc" => freePhysTwoPoint 3 (Ising.betaC 3)

lemma origin_three : Percolation.origin 3 = ![0, 0, 0] := by
  funext k; fin_cases k <;> rfl

/-- `G_β((k + 2) e₀) ≤ G_β(k e₀)` for `k ≥ 0` (reflection in `x₀ = k + 1`). -/
theorem freePhysTwoPoint_axis_step {β : ℝ} (hβ : 0 ≤ β) (k : ℤ) (hk : 0 ≤ k) :
    freePhysTwoPoint 3 β ![k + 2, 0, 0] ≤ freePhysTwoPoint 3 β ![k, 0, 0] := by
  have h := freePhysTwoPoint_reflect_le (coordRefl (0 : Fin 3) (k + 1))
    (by rw [origin_three]; simp [coordRefl]; omega) hβ (y := ![k, 0, 0])
    (by simp [coordRefl])
  have hρ : (coordRefl (0 : Fin 3) (k + 1)).ρ ![k, 0, 0] = ![k + 2, 0, 0] := by
    funext j
    fin_cases j <;> simp [coordRefl, Function.update]
    ring
  rwa [hρ] at h

/-- `G_β((s + 2 j) e₀) ≤ G_β(s e₀)` for `s ≥ 0`. -/
theorem freePhysTwoPoint_axis_le_of_parity {β : ℝ} (hβ : 0 ≤ β) (s : ℤ) (hs : 0 ≤ s)
    (j : ℕ) :
    freePhysTwoPoint 3 β ![s + 2 * j, 0, 0] ≤ freePhysTwoPoint 3 β ![s, 0, 0] := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := freePhysTwoPoint_axis_step hβ (s + 2 * j) (by positivity)
    push_cast
    rw [show s + 2 * ((j : ℤ) + 1) = s + 2 * j + 2 by ring]
    exact h.trans ih

/-- **Orthant comparison.** `G_β((a + b + c) e₀) ≤ G_β(a, b, c)` for `a, b, c ≥ 0`
(two diagonal reflections). -/
theorem freePhysTwoPoint_axis_le_orthant {β : ℝ} (hβ : 0 ≤ β) (a b c : ℤ) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hc : 0 ≤ c) :
    freePhysTwoPoint 3 β ![a + b + c, 0, 0] ≤ freePhysTwoPoint 3 β ![a, b, c] := by
  have h1 := freePhysTwoPoint_reflect_le (diagRefl (0 : Fin 3) 2 (by decide) a)
    (by rw [origin_three]; simp [diagRefl]; omega) hβ (y := ![a, b, c])
    (by simp [diagRefl]; omega)
  have hρ1 : (diagRefl (0 : Fin 3) 2 (by decide) a).ρ ![a, b, c] = ![a + c, b, 0] := by
    funext j
    fin_cases j <;> simp [diagRefl]
    ring
  rw [hρ1] at h1
  have h2 := freePhysTwoPoint_reflect_le (diagRefl (0 : Fin 3) 1 (by decide) (a + c))
    (by rw [origin_three]; simp [diagRefl]; omega) hβ (y := ![a + c, b, 0])
    (by simp [diagRefl]; omega)
  have hρ2 : (diagRefl (0 : Fin 3) 1 (by decide) (a + c)).ρ ![a + c, b, 0] =
      ![a + b + c, 0, 0] := by
    funext j
    fin_cases j <;> simp [diagRefl]
    ring
  rw [hρ2] at h2
  exact h2.trans h1

/-- The lattice points `(2α, 2β, 2γ + r)` used in the box average. -/
def avgPoint (r : ℕ) (p : ℕ × ℕ × ℕ) : Site 3 :=
  ![2 * (p.1 : ℤ), 2 * (p.2.1 : ℤ), 2 * (p.2.2 : ℤ) + r]

lemma avgPoint_injective (r : ℕ) : Function.Injective (avgPoint r) := by
  intro p q h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp [avgPoint] at h0 h1 h2
  obtain ⟨p1, p2, p3⟩ := p
  obtain ⟨q1, q2, q3⟩ := q
  simp only at h0 h1 h2
  ext <;> simp <;> omega

/-- **Pointwise axis infrared bound at `β_c(3)` (unconditional):**
`G(n e₀) ≤ C / n` for every `n ≥ 1`. -/
theorem ising3d_critical_axis_le :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N → Gc ![(N : ℤ), 0, 0] ≤ C / N := by
  obtain ⟨C, hC, hball⟩ := ising3d_critical_ball_le
  have hβ : 0 ≤ Ising.betaC 3 := betaC_three_pos.le
  refine ⟨1944 * C, by positivity, fun N hN => ?_⟩
  set g := Gc ![(N : ℤ), 0, 0] with hg
  set K := N / 6
  set r := N % 2
  set T : Finset (ℕ × ℕ × ℕ) :=
    Finset.range (K + 1) ×ˢ Finset.range (K + 1) ×ˢ Finset.range (K + 1)
  have hle : ∀ p ∈ T, g ≤ Gc (avgPoint r p) := by
    intro p hp
    simp only [T, Finset.mem_product, Finset.mem_range] at hp
    obtain ⟨hp1, hp2, hp3⟩ := hp
    have hor := freePhysTwoPoint_axis_le_orthant hβ (2 * (p.1 : ℤ)) (2 * (p.2.1 : ℤ))
      (2 * (p.2.2 : ℤ) + r) (by positivity) (by positivity) (by positivity)
    have hj : ((N : ℤ)) = (2 * (p.1 : ℤ) + 2 * (p.2.1 : ℤ) + (2 * (p.2.2 : ℤ) + r)) +
        2 * (((N - (2 * p.1 + 2 * p.2.1 + 2 * p.2.2 + r)) / 2 : ℕ) : ℤ) := by
      have hr : r = N % 2 := rfl
      have hK : K = N / 6 := rfl
      omega
    have hpar := freePhysTwoPoint_axis_le_of_parity hβ
      (2 * (p.1 : ℤ) + 2 * (p.2.1 : ℤ) + (2 * (p.2.2 : ℤ) + r)) (by positivity)
      ((N - (2 * p.1 + 2 * p.2.1 + 2 * p.2.2 + r)) / 2)
    rw [← hj] at hpar
    exact hpar.trans hor
  have hsub : T.image (avgPoint r) ⊆ boxFinset 3 N := by
    intro z hz
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
    simp only [T, Finset.mem_product, Finset.mem_range] at hp
    rw [mem_boxFinset]
    intro i
    have hr : r ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by norm_num))
    have hK : K = N / 6 := rfl
    fin_cases i <;> simp [avgPoint] <;> omega
  have hnonneg : ∀ z, 0 ≤ Gc z := fun z => freePhysTwoPoint_nonneg hβ z
  have hsum : ((K + 1 : ℕ) : ℝ) ^ 3 * g ≤ C * ((2 * N + 1 : ℝ) ^ 2) := by
    have hcard : T.card = (K + 1) ^ 3 := by
      simp only [T, Finset.card_product, Finset.card_range]; ring
    calc ((K + 1 : ℕ) : ℝ) ^ 3 * g = ∑ _p ∈ T, g := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul]; push_cast; ring
      _ ≤ ∑ p ∈ T, Gc (avgPoint r p) := Finset.sum_le_sum hle
      _ = ∑ z ∈ T.image (avgPoint r), Gc z :=
          (Finset.sum_image fun p _ q _ h => avgPoint_injective r h).symm
      _ ≤ ∑ z ∈ boxFinset 3 N, Gc z :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ => hnonneg z
      _ ≤ C * ((2 * N + 1 : ℝ) ^ 2) := hball N
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hK6 : (N : ℝ) ≤ 6 * ((K + 1 : ℕ) : ℝ) := by
    have : N ≤ 6 * (K + 1) := by have hK : K = N / 6 := rfl; omega
    exact_mod_cast this
  have hg0 : 0 ≤ g := hnonneg _
  have hcube : (N : ℝ) ^ 3 ≤ 216 * ((K + 1 : ℕ) : ℝ) ^ 3 := by
    have h := pow_le_pow_left₀ hNpos.le hK6 3
    nlinarith [h]
  have h3 : (N : ℝ) ^ 3 * g ≤ 1944 * C * (N : ℝ) ^ 2 := by
    have h21 : (2 * (N : ℝ) + 1) ^ 2 ≤ 9 * (N : ℝ) ^ 2 := by nlinarith
    calc (N : ℝ) ^ 3 * g ≤ 216 * ((K + 1 : ℕ) : ℝ) ^ 3 * g :=
          mul_le_mul_of_nonneg_right hcube hg0
      _ ≤ 216 * (C * ((2 * N + 1 : ℝ) ^ 2)) := by nlinarith [hsum]
      _ ≤ 216 * (C * (9 * (N : ℝ) ^ 2)) := by gcongr
      _ = 1944 * C * (N : ℝ) ^ 2 := by ring
  rw [le_div_iff₀ hNpos]
  have hN2 : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
  have : (N : ℝ) ^ 2 * (g * N) ≤ (N : ℝ) ^ 2 * (1944 * C) := by nlinarith [h3]
  exact le_of_mul_le_mul_left this hN2

end AxisDecay

/-! ## E. Pointwise spatial decay and `η` interfaces -/

section SpatialDecay

/-- Shorthand for the critical three-dimensional two-point function. -/
local notation "Gc" => freePhysTwoPoint 3 (Ising.betaC 3)

/-- The reflection with the opposite orientation of the height. -/
def LatticeReflection.neg {d : ℕ} (L : LatticeReflection d) : LatticeReflection d where
  ρ := L.ρ
  ht x := -L.ht x
  ρ_ρ := L.ρ_ρ
  ht_ρ x := by rw [L.ht_ρ]
  ρ_of_ht_eq_zero x hx := L.ρ_of_ht_eq_zero x (by omega)
  dist_ρ := L.dist_ρ
  ht_lip x y := by
    have h := L.ht_lip x y
    rw [show -L.ht x - -L.ht y = -(L.ht x - L.ht y) by ring, Int.natAbs_neg]
    exact h

/-- A lattice reflection whose plane contains the origin is a symmetry of `G_β`. -/
theorem freePhysTwoPoint_reflect_eq {d : ℕ} (L : LatticeReflection d)
    (h0 : L.ht (Percolation.origin d) = 0) {β : ℝ} (hβ : 0 ≤ β) (y : Site d) :
    freePhysTwoPoint d β (L.ρ y) = freePhysTwoPoint d β y := by
  rcases le_total (L.ht y) 0 with hy | hy
  · refine le_antisymm (freePhysTwoPoint_reflect_le L h0.le hβ hy) ?_
    have h := freePhysTwoPoint_reflect_le L.neg (by simp [LatticeReflection.neg, h0]) hβ
      (y := L.ρ y) (by simp [LatticeReflection.neg, L.ht_ρ]; omega)
    simpa [LatticeReflection.neg, L.ρ_ρ] using h
  · have h1 := freePhysTwoPoint_reflect_le L.neg (by simp [LatticeReflection.neg, h0]) hβ
      (y := y) (by simp [LatticeReflection.neg]; omega)
    have h2 := freePhysTwoPoint_reflect_le L h0.le hβ (y := L.ρ y)
      (by rw [L.ht_ρ]; omega)
    rw [L.ρ_ρ] at h2
    exact le_antisymm (by simpa [LatticeReflection.neg] using h1) h2

variable {β : ℝ}

lemma freePhysTwoPoint_neg0 (hβ : 0 ≤ β) (a b c : ℤ) :
    freePhysTwoPoint 3 β ![-a, b, c] = freePhysTwoPoint 3 β ![a, b, c] := by
  have h := freePhysTwoPoint_reflect_eq (coordRefl (0 : Fin 3) 0)
    (by rw [origin_three]; simp [coordRefl]) hβ ![a, b, c]
  have hρ : (coordRefl (0 : Fin 3) 0).ρ ![a, b, c] = ![-a, b, c] := by
    funext j; fin_cases j <;> simp [coordRefl, Function.update]
  rwa [hρ] at h

lemma freePhysTwoPoint_neg1 (hβ : 0 ≤ β) (a b c : ℤ) :
    freePhysTwoPoint 3 β ![a, -b, c] = freePhysTwoPoint 3 β ![a, b, c] := by
  have h := freePhysTwoPoint_reflect_eq (coordRefl (1 : Fin 3) 0)
    (by rw [origin_three]; simp [coordRefl]) hβ ![a, b, c]
  have hρ : (coordRefl (1 : Fin 3) 0).ρ ![a, b, c] = ![a, -b, c] := by
    funext j; fin_cases j <;> simp [coordRefl, Function.update]
  rwa [hρ] at h

lemma freePhysTwoPoint_neg2 (hβ : 0 ≤ β) (a b c : ℤ) :
    freePhysTwoPoint 3 β ![a, b, -c] = freePhysTwoPoint 3 β ![a, b, c] := by
  have h := freePhysTwoPoint_reflect_eq (coordRefl (2 : Fin 3) 0)
    (by rw [origin_three]; simp [coordRefl]) hβ ![a, b, c]
  have hρ : (coordRefl (2 : Fin 3) 0).ρ ![a, b, c] = ![a, b, -c] := by
    funext j; fin_cases j <;> simp [coordRefl, Function.update]
  rwa [hρ] at h

lemma freePhysTwoPoint_swap01 (hβ : 0 ≤ β) (a b c : ℤ) :
    freePhysTwoPoint 3 β ![b, a, c] = freePhysTwoPoint 3 β ![a, b, c] := by
  have h := freePhysTwoPoint_reflect_eq (diagRefl (0 : Fin 3) 1 (by decide) 0)
    (by rw [origin_three]; simp [diagRefl]) hβ ![a, b, c]
  have hρ : (diagRefl (0 : Fin 3) 1 (by decide) 0).ρ ![a, b, c] = ![b, a, c] := by
    funext j; fin_cases j <;> simp [diagRefl]
  rwa [hρ] at h

lemma freePhysTwoPoint_swap02 (hβ : 0 ≤ β) (a b c : ℤ) :
    freePhysTwoPoint 3 β ![c, b, a] = freePhysTwoPoint 3 β ![a, b, c] := by
  have h := freePhysTwoPoint_reflect_eq (diagRefl (0 : Fin 3) 2 (by decide) 0)
    (by rw [origin_three]; simp [diagRefl]) hβ ![a, b, c]
  have hρ : (diagRefl (0 : Fin 3) 2 (by decide) 0).ρ ![a, b, c] = ![c, b, a] := by
    funext j; fin_cases j <;> simp [diagRefl]
  rwa [hρ] at h

lemma freePhysTwoPoint_abs (hβ : 0 ≤ β) (a b c : ℤ) :
    freePhysTwoPoint 3 β ![a, b, c] = freePhysTwoPoint 3 β ![|a|, |b|, |c|] := by
  have e0 : freePhysTwoPoint 3 β ![|a|, b, c] = freePhysTwoPoint 3 β ![a, b, c] := by
    rcases abs_choice a with h | h <;> rw [h]
    exact freePhysTwoPoint_neg0 hβ a b c
  have e1 : freePhysTwoPoint 3 β ![|a|, |b|, c] = freePhysTwoPoint 3 β ![|a|, b, c] := by
    rcases abs_choice b with h | h <;> rw [h]
    exact freePhysTwoPoint_neg1 hβ _ b c
  have e2 : freePhysTwoPoint 3 β ![|a|, |b|, |c|] = freePhysTwoPoint 3 β ![|a|, |b|, c] := by
    rcases abs_choice c with h | h <;> rw [h]
    exact freePhysTwoPoint_neg2 hβ _ _ c
  rw [e2, e1, e0]

/-- Coordinate descent in the second coordinate: `G(a, b + 2, c) ≤ G(a, b, c)` for `b ≥ 0`. -/
lemma freePhysTwoPoint_step1 (hβ : 0 ≤ β) (a b c : ℤ) (hb : 0 ≤ b) :
    freePhysTwoPoint 3 β ![a, b + 2, c] ≤ freePhysTwoPoint 3 β ![a, b, c] := by
  have h := freePhysTwoPoint_reflect_le (coordRefl (1 : Fin 3) (b + 1))
    (by rw [origin_three]; simp [coordRefl]; omega) hβ (y := ![a, b, c])
    (by simp [coordRefl])
  have hρ : (coordRefl (1 : Fin 3) (b + 1)).ρ ![a, b, c] = ![a, b + 2, c] := by
    funext j; fin_cases j <;> simp [coordRefl, Function.update]; ring
  rwa [hρ] at h

/-- Coordinate descent in the third coordinate: `G(a, b, c + 2) ≤ G(a, b, c)` for `c ≥ 0`. -/
lemma freePhysTwoPoint_step2 (hβ : 0 ≤ β) (a b c : ℤ) (hc : 0 ≤ c) :
    freePhysTwoPoint 3 β ![a, b, c + 2] ≤ freePhysTwoPoint 3 β ![a, b, c] := by
  have h := freePhysTwoPoint_reflect_le (coordRefl (2 : Fin 3) (c + 1))
    (by rw [origin_three]; simp [coordRefl]; omega) hβ (y := ![a, b, c])
    (by simp [coordRefl])
  have hρ : (coordRefl (2 : Fin 3) (c + 1)).ρ ![a, b, c] = ![a, b, c + 2] := by
    funext j; fin_cases j <;> simp [coordRefl, Function.update]; ring
  rwa [hρ] at h

lemma freePhysTwoPoint_le_mod1 (hβ : 0 ≤ β) (a c : ℤ) (b : ℕ) :
    freePhysTwoPoint 3 β ![a, (b : ℤ), c] ≤ freePhysTwoPoint 3 β ![a, ((b % 2 : ℕ) : ℤ), c] := by
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    by_cases hb : b < 2
    · rw [Nat.mod_eq_of_lt hb]
    · have h := freePhysTwoPoint_step1 hβ a ((b - 2 : ℕ) : ℤ) c (by positivity)
      have hcast : ((b - 2 : ℕ) : ℤ) + 2 = (b : ℤ) := by omega
      rw [hcast] at h
      have hmod : (b - 2) % 2 = b % 2 := by omega
      exact h.trans ((ih (b - 2) (by omega)).trans_eq (by rw [hmod]))

lemma freePhysTwoPoint_le_mod2 (hβ : 0 ≤ β) (a b : ℤ) (c : ℕ) :
    freePhysTwoPoint 3 β ![a, b, (c : ℤ)] ≤ freePhysTwoPoint 3 β ![a, b, ((c % 2 : ℕ) : ℤ)] := by
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    by_cases hc : c < 2
    · rw [Nat.mod_eq_of_lt hc]
    · have h := freePhysTwoPoint_step2 hβ a b ((c - 2 : ℕ) : ℤ) (by positivity)
      have hcast : ((c - 2 : ℕ) : ℤ) + 2 = (c : ℤ) := by omega
      rw [hcast] at h
      have hmod : (c - 2) % 2 = c % 2 := by omega
      exact h.trans ((ih (c - 2) (by omega)).trans_eq (by rw [hmod]))

/-- Removing a unit second coordinate: `G(a, 1, c) ≤ G(a - 1, 0, c)` (antidiagonal reflection). -/
lemma freePhysTwoPoint_anti1 (hβ : 0 ≤ β) (a c : ℤ) (ha : 0 ≤ a) :
    freePhysTwoPoint 3 β ![a, 1, c] ≤ freePhysTwoPoint 3 β ![a - 1, 0, c] := by
  have h := freePhysTwoPoint_reflect_le (antiRefl (0 : Fin 3) 1 (by decide) a)
    (by rw [origin_three]; simp [antiRefl]; omega) hβ (y := ![a - 1, 0, c])
    (by simp [antiRefl])
  have hρ : (antiRefl (0 : Fin 3) 1 (by decide) a).ρ ![a - 1, 0, c] = ![a, 1, c] := by
    funext j; fin_cases j <;> simp [antiRefl]
  rwa [hρ] at h

/-- Removing a unit third coordinate: `G(a, b, 1) ≤ G(a - 1, b, 0)` (antidiagonal reflection). -/
lemma freePhysTwoPoint_anti2 (hβ : 0 ≤ β) (a b : ℤ) (ha : 0 ≤ a) :
    freePhysTwoPoint 3 β ![a, b, 1] ≤ freePhysTwoPoint 3 β ![a - 1, b, 0] := by
  have h := freePhysTwoPoint_reflect_le (antiRefl (0 : Fin 3) 2 (by decide) a)
    (by rw [origin_three]; simp [antiRefl]; omega) hβ (y := ![a - 1, b, 0])
    (by simp [antiRefl])
  have hρ : (antiRefl (0 : Fin 3) 2 (by decide) a).ρ ![a - 1, b, 0] = ![a, b, 1] := by
    funext j; fin_cases j <;> simp [antiRefl]
  rwa [hρ] at h

/-- **Reduction to the axis.** For `a ≥ 2` and `b, c ≥ 0` there is `a' ∈ [a - 2, a]` with
`G(a, b, c) ≤ G(a' e₀)`. -/
theorem freePhysTwoPoint_le_axis (hβ : 0 ≤ β) (a : ℤ) (b c : ℕ) (ha : 2 ≤ a) :
    ∃ a' : ℤ, a - 2 ≤ a' ∧ a' ≤ a ∧
      freePhysTwoPoint 3 β ![a, (b : ℤ), (c : ℤ)] ≤ freePhysTwoPoint 3 β ![a', 0, 0] := by
  have h1 := (freePhysTwoPoint_le_mod1 hβ a (c : ℤ) b).trans
    (freePhysTwoPoint_le_mod2 hβ a ((b % 2 : ℕ) : ℤ) c)
  have hb2 : b % 2 = 0 ∨ b % 2 = 1 := Nat.mod_two_eq_zero_or_one b
  have hc2 : c % 2 = 0 ∨ c % 2 = 1 := Nat.mod_two_eq_zero_or_one c
  rcases hb2 with hb2 | hb2 <;> rcases hc2 with hc2 | hc2 <;> rw [hb2, hc2] at h1 <;>
    push_cast at h1
  · exact ⟨a, by omega, le_rfl, h1⟩
  · exact ⟨a - 1, by omega, by omega, h1.trans (freePhysTwoPoint_anti2 hβ a 0 (by omega))⟩
  · exact ⟨a - 1, by omega, by omega, h1.trans (freePhysTwoPoint_anti1 hβ a 0 (by omega))⟩
  · refine ⟨a - 1 - 1, by omega, by omega, ?_⟩
    exact h1.trans ((freePhysTwoPoint_anti1 hβ a 1 (by omega)).trans
      (freePhysTwoPoint_anti2 hβ (a - 1) 0 (by omega)))

/-- Pointwise axis bound in the form used for spatial decay: `G(a e₀) ≤ C / a` for every
integer `a ≥ 1`. -/
lemma ising3d_critical_axis_le_int :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℤ, 1 ≤ a → Gc ![a, 0, 0] ≤ C / a := by
  obtain ⟨C, hC, h⟩ := ising3d_critical_axis_le
  refine ⟨C, hC, fun a ha => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, a = n := ⟨a.toNat, by omega⟩
  have := h n (by exact_mod_cast ha)
  simpa using this

/-- **Pointwise spatial infrared bound at `β_c(3)` (unconditional):** `G(x) ≤ C / r` for every
site `x` on the `ℓ∞`-shell of radius `r ≥ 1`. -/
theorem ising3d_critical_shell_pointwise_le :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℕ, 1 ≤ r → ∀ x ∈ boxShell 3 r, Gc x ≤ C / r := by
  obtain ⟨C0, hC0, hax⟩ := ising3d_critical_axis_le_int
  have hβ : 0 ≤ Ising.betaC 3 := betaC_three_pos.le
  refine ⟨3 * C0 + 2, by positivity, fun r hr x hx => ?_⟩
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
  -- shell membership: all coordinates at most `r`, one equal to `r`
  have hr0 : r ≠ 0 := by omega
  unfold boxShell at hx
  rw [ite_eq_right hr0, Finset.mem_sdiff, mem_boxFinset, mem_boxFinset] at hx
  obtain ⟨hin, hout⟩ := hx
  have hall : ∀ i, (x i).natAbs ≤ r := hin
  have hex : ∃ i, r ≤ (x i).natAbs := by
    by_contra hcon
    push Not at hcon
    exact hout fun i => by have := hcon i; omega
  -- `G(x) = G(r, b, c)` with `b, c ≥ 0`
  have hkey : ∃ b c : ℕ, Gc x = Gc ![(r : ℤ), (b : ℤ), (c : ℤ)] := by
    have hx3 : x = ![x 0, x 1, x 2] := by funext j; fin_cases j <;> rfl
    have habs := freePhysTwoPoint_abs hβ (x 0) (x 1) (x 2)
    obtain ⟨i, hi⟩ := hex
    have hri : (x i).natAbs = r := le_antisymm (hall i) hi
    have hab : ∀ z : ℤ, |z| = ((z.natAbs : ℕ) : ℤ) := fun z => Int.abs_eq_natAbs z
    fin_cases i
    · have hri' : (x 0).natAbs = r := hri
      refine ⟨(x 1).natAbs, (x 2).natAbs, ?_⟩
      conv_lhs => rw [hx3]
      rw [habs, hab, hab, hab, hri']
    · have hri' : (x 1).natAbs = r := hri
      refine ⟨(x 0).natAbs, (x 2).natAbs, ?_⟩
      conv_lhs => rw [hx3]
      rw [habs, ← freePhysTwoPoint_swap01 hβ, hab, hab, hab, hri']
    · have hri' : (x 2).natAbs = r := hri
      refine ⟨(x 1).natAbs, (x 0).natAbs, ?_⟩
      conv_lhs => rw [hx3]
      rw [habs, ← freePhysTwoPoint_swap02 hβ, hab, hab, hab, hri']
  obtain ⟨b, c, hbc⟩ := hkey
  rw [hbc]
  by_cases hr2 : r ≤ 2
  · have hle1 := freePhysTwoPoint_le_one hβ ![(r : ℤ), (b : ℤ), (c : ℤ)]
    have hr2' : (r : ℝ) ≤ 2 := by exact_mod_cast hr2
    rw [le_div_iff₀ hrpos]
    nlinarith
  · obtain ⟨a', ha'1, ha'2, hle⟩ := freePhysTwoPoint_le_axis hβ (r : ℤ) b c (by omega)
    have ha'pos : 1 ≤ a' := by omega
    have ha'R : (0 : ℝ) < a' := by exact_mod_cast (show (0 : ℤ) < a' by omega)
    have h3 : (r : ℝ) ≤ 3 * a' := by
      have : (r : ℤ) ≤ 3 * a' := by omega
      exact_mod_cast this
    refine hle.trans ((hax a' ha'pos).trans ?_)
    rw [div_le_div_iff₀ ha'R hrpos]
    nlinarith

/-- Pointwise shell upper power law `G_β(x) ≤ C r^{-(d - 2 + η)}` on every shell `r ≥ 1`. -/
def ShellUpperPowerLaw (d : ℕ) (β η : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ r : ℕ, 1 ≤ r → ∀ x ∈ boxShell d r,
    freePhysTwoPoint d β x ≤ C * (r : ℝ) ^ (-((d : ℝ) - 2 + η))

/-- Pointwise axis lower power law `c n^{-(d - 2 + η)} ≤ G_β(n e₀)` for `n ≥ 1` (`d = 3`). -/
def AxisLowerPowerLaw (β η : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
    c * (n : ℝ) ^ (-((3 : ℝ) - 2 + η)) ≤ freePhysTwoPoint 3 β ![(n : ℤ), 0, 0]

/-- **Mean-field pointwise upper law at `β_c(3)` (unconditional):** `ShellUpperPowerLaw` holds
with `η = 0`, i.e. `G(x) ≤ C / |x|_∞`. -/
theorem ising3d_shellUpperPowerLaw_zero : ShellUpperPowerLaw 3 (Ising.betaC 3) 0 := by
  obtain ⟨C, hC, h⟩ := ising3d_critical_shell_pointwise_le
  refine ⟨C, hC, fun r hr x hx => ?_⟩
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
  have he : (r : ℝ) ^ (-(((3 : ℕ) : ℝ) - 2 + 0)) = (r : ℝ)⁻¹ := by
    rw [show -(((3 : ℕ) : ℝ) - 2 + 0) = -1 by push_cast; ring, Real.rpow_neg_one]
  rw [he, ← div_eq_mul_inv]
  exact h r hr x hx

/-- A shell lower power law implies the axis lower power law with the same `η`. -/
theorem AxisLowerPowerLaw.of_shell {β η : ℝ} (h : ShellLowerPowerLaw 3 β η) :
    AxisLowerPowerLaw β η := by
  obtain ⟨c, hc, hlow⟩ := h
  refine ⟨c, hc, fun n hn => ?_⟩
  have hmem : ![(n : ℤ), 0, 0] ∈ boxShell 3 n := by
    have hn0 : n ≠ 0 := by omega
    unfold boxShell
    rw [ite_eq_right hn0, Finset.mem_sdiff, mem_boxFinset, mem_boxFinset]
    refine ⟨fun i => ?_, fun hbox => ?_⟩
    · fin_cases i <;> simp
    · have := hbox 0
      simp at this
      omega
  simpa using hlow n hn _ hmem

/-- **`η ≥ 0` from a pointwise axis lower power law (`d = 3`, unconditional):** if
`G_{β_c(3)}(n e₀) ≥ c n^{-(1 + η)}` for all `n ≥ 1`, then `η ≥ 0`. This uses only the axis,
via the pointwise bound `ising3d_critical_axis_le`. -/
theorem ising3d_eta_nonneg_of_axisLowerPowerLaw {η : ℝ}
    (h : AxisLowerPowerLaw (Ising.betaC 3) η) : 0 ≤ η := by
  obtain ⟨c, hc, hlow⟩ := h
  obtain ⟨C, hC, hup⟩ := ising3d_critical_axis_le
  have hbd : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ^ (-η) ≤ C / c := by
    intro n hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have h1 := (hlow n hn).trans (hup n hn)
    have hsplit : (n : ℝ) ^ (-((3 : ℝ) - 2 + η)) = (n : ℝ) ^ (-η) / n := by
      rw [show -((3 : ℝ) - 2 + η) = -η + (-1) by ring, Real.rpow_add hnpos,
        Real.rpow_neg_one, div_eq_mul_inv]
    rw [hsplit, mul_div_assoc', div_le_div_iff_of_pos_right hnpos] at h1
    rw [le_div_iff₀ hc]
    linarith
  have := nonpos_of_rpow_bounded hbd
  linarith

end SpatialDecay

end Triviality
end Ising
end StatMech
