/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.BrowningEquidistribution

/-!
# Subsequence bookkeeping for Browning's Theorem 4.1

From T. Browning, *Limit points of commuting probabilities of finite groups*
(arXiv:2201.09402), §4. The proof of Theorem 4.1 repeatedly passes to a subsequence along which
finitely many natural-number quantities are each bounded or tend to infinity, and along which
finitely many pieces of finite data are constant. This file proves those extraction steps once,
in a form stable under further extraction, and the coset decomposition (5)-(6) of the commuting
count.

* `exists_subseq_bdd_or_tendsto`: one sequence `u : ℕ → ℕ` has a subsequence that is bounded or
  tends to `∞`.
* `exists_subseq_forall_bdd_or_tendsto`: the same simultaneously for a finite family.
* `exists_subseq_const`: a sequence in a finite type has a constant subsequence.
* `exists_subseq_dich` (**hypothesis of Lemma 3.3**): for the setting of Lemma 3.2 there is a
  subsequence along which every `H ≤ A` lies in `boundedZbar` or has `[K i : Z̄(K i / e H)] → ∞`,
  so `tendsto_solCount_sub` applies to it.
* `card_commute_eq_sum_cosets` (Browning (5)): the number of commuting pairs of `G` is the sum,
  over pairs of cosets `(C, D)` of a subgroup `K`, of the number of commuting pairs in `C × D`.
* `card_commute_coset_eq` (Browning (6), first step): with representatives `g ∈ C`, `h ∈ D`,
  that number equals `#{(k, l) ∈ K × K : Commute (g k) (h l)}`.
* `commute_mul_mul_iff`, `card_commute_coset_eq_conjDev` (Browning (6)): with
  `φ^g(l) = g⁻¹ l g l⁻¹` (`conjDev`), `g k` and `h l` commute iff
  `φ^g(l) ⁅l, k⁆ φ^h(k)⁻¹ = g⁻¹ h⁻¹ g h`, a pure group identity (no centrality needed).
* `conjDev_mul`: `φ^{gh}(k) = φ^h(g⁻¹ k g) φ^g(k)`, which makes Browning's `Q` a subgroup.

All proofs are our own.
-/

@[expose] public section

open Subgroup Filter Topology
open scoped commutatorElement

namespace MathlibExt.GroupTheory.BrowningCommProb

section Extraction

/-- An unbounded `u : ℕ → ℕ` takes values `≥ n` frequently, for every `n`. -/
theorem frequently_le_of_not_bddAbove {u : ℕ → ℕ} (hu : ¬ BddAbove (Set.range u)) (n : ℕ) :
    ∃ᶠ k in atTop, n ≤ u k := by
  rw [frequently_atTop]
  intro a
  by_contra! h
  apply hu
  refine ⟨n + ∑ k ∈ Finset.range a, u k, ?_⟩
  rintro _ ⟨k, rfl⟩
  rcases lt_or_ge k a with hk | hk
  · exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hk)).trans
      (Nat.le_add_left _ _)
  · exact ((h k hk).le).trans (Nat.le_add_right _ _)

/-- A sequence of naturals has a subsequence that is bounded or tends to `∞`. -/
theorem exists_subseq_bdd_or_tendsto (u : ℕ → ℕ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (BddAbove (Set.range (u ∘ φ)) ∨ Tendsto (u ∘ φ) atTop atTop) := by
  by_cases hu : BddAbove (Set.range u)
  · exact ⟨id, strictMono_id, Or.inl hu⟩
  · obtain ⟨φ, hφ, hle⟩ := extraction_forall_of_frequently (frequently_le_of_not_bddAbove hu)
    exact ⟨φ, hφ, Or.inr (tendsto_atTop_mono hle tendsto_id)⟩

/-- Bounded-or-divergent, a property of a sequence stable under passing to a subsequence. -/
def BddOrTendsto (v : ℕ → ℕ) : Prop :=
  BddAbove (Set.range v) ∨ Tendsto v atTop atTop

theorem BddOrTendsto.comp {v : ℕ → ℕ} (hv : BddOrTendsto v) {ψ : ℕ → ℕ} (hψ : StrictMono ψ) :
    BddOrTendsto (v ∘ ψ) := by
  rcases hv with hb | ht
  · exact Or.inl (hb.mono (Set.range_comp_subset_range ψ v))
  · exact Or.inr (ht.comp hψ.tendsto_atTop)

/-- Finitely many sequences of naturals have a common subsequence along which each is bounded or
tends to `∞`. -/
theorem exists_subseq_forall_bdd_or_tendsto {β : Type*} [Finite β] (u : β → ℕ → ℕ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ b, BddOrTendsto (u b ∘ φ) := by
  classical
  let _ := Fintype.ofFinite β
  suffices H : ∀ s : Finset β, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ b ∈ s, BddOrTendsto (u b ∘ φ) by
    obtain ⟨φ, hφ, h⟩ := H Finset.univ
    exact ⟨φ, hφ, fun b => h b (Finset.mem_univ b)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨id, strictMono_id, by simp⟩
  | insert a s _ ih =>
    obtain ⟨φ, hφ, h⟩ := ih
    obtain ⟨ψ, hψ, hψa⟩ := exists_subseq_bdd_or_tendsto (u a ∘ φ)
    refine ⟨φ ∘ ψ, hφ.comp hψ, fun b hb => ?_⟩
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact hψa
    · exact (h b hb).comp hψ

/-- A sequence in a finite type has a constant subsequence. -/
theorem exists_subseq_const {β : Type*} [Finite β] (f : ℕ → β) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ y, ∀ n, f (φ n) = y := by
  obtain ⟨y, hy⟩ := Finite.exists_infinite_fiber f
  have hinf : (f ⁻¹' {y}).Infinite := Set.infinite_coe_iff.mp hy
  have hfreq : ∃ᶠ k in atTop, f k = y := Nat.frequently_atTop_iff_infinite.mpr hinf
  obtain ⟨φ, hφ, hfy⟩ := extraction_of_frequently_atTop hfreq
  exact ⟨φ, hφ, y, hfy⟩

end Extraction

section Dichotomy

/-! ### Producing the hypothesis of Lemma 3.3

In the setting of Lemma 3.2 with `A` finite, there are finitely many `H ≤ A`, so one extraction
makes every `[K i : Z̄(K i / e H)]` bounded or divergent. Along the subsequence family the
bounded ones are exactly the members of `boundedZbar`, which is the hypothesis `hdich` of
`tendsto_solCount_sub`. -/

variable {A : Type*} [Group A] [Finite A] {K : ℕ → Type*} [∀ i, Group (K i)]
  (e : ∀ i, A →* K i) (hcen : ∀ i, (e i).range ≤ center (K i))

/-- **Hypothesis of Browning's Lemma 3.3, after extraction.** -/
theorem exists_subseq_dich :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ H : Subgroup A,
      H ∈ boundedZbar (fun n => e (φ n)) (fun n => hcen (φ n)) ∨
        Tendsto (fun n => zbarIndex (fun n => e (φ n)) (fun n => hcen (φ n)) n H) atTop
          atTop := by
  have := finite_subgroup (A := A)
  obtain ⟨φ, hφ, h⟩ := exists_subseq_forall_bdd_or_tendsto
    (fun (H : Subgroup A) i => zbarIndex e hcen i H)
  exact ⟨φ, hφ, fun H => h H⟩

/-- Lemma 3.3 along the extracted subsequence: for `h` in every member of the filter
`boundedZbar` of the subsequence (that is, in its least element `H₀`),
`(solCount a - solCount (a h)) / |K|² → 0`. -/
theorem exists_subseq_tendsto_solCount_sub [∀ i, Finite (K i)]
    (hcomm : ∀ i, commutator (K i) ≤ (e i).range) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ {h : A},
      (∀ H ∈ boundedZbar (fun n => e (φ n)) (fun n => hcen (φ n)), h ∈ H) →
      ∀ (φ' ψ' : ∀ n, K (φ n) →* A) (a : A),
        Tendsto (fun n => ((solCount (e (φ n)) (φ' n) (ψ' n) a : ℝ) -
          solCount (e (φ n)) (φ' n) (ψ' n) (a * h)) / (Nat.card (K (φ n)) : ℝ) ^ 2)
          atTop (𝓝 0) := by
  obtain ⟨φ, hφ, hd⟩ := exists_subseq_dich e hcen
  exact ⟨φ, hφ, fun hh φ' ψ' a => tendsto_solCount_sub (fun n => e (φ n))
    (fun n => hcen (φ n)) (fun n => hcomm (φ n)) atTop hd hh φ' ψ' a⟩

end Dichotomy

section Cosets

/-! ### Browning (5)-(6): the commuting count split over cosets -/

variable {G : Type*} [Group G] (K : Subgroup G)

/-- Commuting pairs whose components lie in the left cosets `C` and `D` of `K`. -/
def commuteIn (C D : G ⧸ K) : Set (G × G) :=
  {p | Commute p.1 p.2 ∧ (p.1 : G ⧸ K) = C ∧ (p.2 : G ⧸ K) = D}

/-- **Browning (5).** The number of commuting pairs is the sum over pairs of cosets. -/
theorem card_commute_eq_sum_cosets [Finite G] [Fintype (G ⧸ K)] :
    Nat.card {p : G × G // Commute p.1 p.2} =
      ∑ C : G ⧸ K, ∑ D : G ⧸ K, Nat.card (commuteIn K C D) := by
  classical
  let _ := Fintype.ofFinite G
  let f : {p : G × G // Commute p.1 p.2} → (G ⧸ K) × (G ⧸ K) :=
    fun p => ((p.1.1 : G ⧸ K), (p.1.2 : G ⧸ K))
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun C _ => Finset.sum_congr rfl fun D _ => ?_
  refine Nat.card_congr
    { toFun := fun x => ⟨x.1.1, x.1.2, (Prod.ext_iff.mp x.2).1, (Prod.ext_iff.mp x.2).2⟩
      invFun := fun y => ⟨⟨y.1, y.2.1⟩, Prod.ext y.2.2.1 y.2.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- **Browning (6), first step.** With `g ∈ C` and `h ∈ D`, the commuting pairs in `C × D` are
in bijection with the `(k, l) ∈ K × K` such that `g k` and `h l` commute. -/
theorem card_commute_coset_eq (g h : G) :
    Nat.card (commuteIn K (g : G ⧸ K) (h : G ⧸ K)) =
      Nat.card {p : K × K // Commute (g * p.1) (h * p.2)} := by
  symm
  refine Nat.card_congr
    { toFun := fun p => ⟨(g * p.1.1, h * p.1.2), p.2, ?_, ?_⟩
      invFun := fun q => ⟨(⟨g⁻¹ * q.1.1, ?_⟩, ⟨h⁻¹ * q.1.2, ?_⟩), ?_⟩
      left_inv := fun p => by ext <;> simp
      right_inv := fun q => by ext <;> simp }
  · simp
  · simp
  · exact QuotientGroup.eq.mp q.2.2.1.symm
  · exact QuotientGroup.eq.mp q.2.2.2.symm
  · simpa using q.2.1

/-- Browning's `φ^g(l) = g⁻¹ l g l⁻¹`, the deviation of conjugation by `g` from the identity. -/
def conjDev (g l : G) : G := g⁻¹ * l * g * l⁻¹

/-- `φ^{gh}(k) = φ^h(g⁻¹ k g) φ^g(k)`: the identity behind Browning's subgroup `Q`. -/
theorem conjDev_mul (g h k : G) : conjDev (g * h) k = conjDev h (g⁻¹ * k * g) * conjDev g k := by
  simp only [conjDev]
  group

/-- **Browning (6), group identity.** In any group, `g k` and `h l` commute iff
`φ^g(l) ⁅l, k⁆ φ^h(k)⁻¹ = g⁻¹ h⁻¹ g h`. -/
theorem commute_mul_mul_iff (g h k l : G) :
    Commute (g * k) (h * l) ↔ conjDev g l * ⁅l, k⁆ * (conjDev h k)⁻¹ = g⁻¹ * h⁻¹ * g * h := by
  have key : conjDev g l * ⁅l, k⁆ * (conjDev h k)⁻¹ =
      (h * g)⁻¹ * ((h * l) * (g * k) * ((g * k) * (h * l))⁻¹) * (g * h) := by
    simp only [conjDev, commutatorElement_def]
    group
  have rhs : g⁻¹ * h⁻¹ * g * h = (h * g)⁻¹ * 1 * (g * h) := by group
  rw [key, rhs, mul_left_inj, mul_right_inj, mul_inv_eq_one, Commute, SemiconjBy, eq_comm]

/-- **Browning (6).** With representatives `g` of `C` and `h` of `D`, the number of commuting
pairs in `C × D` is `#{(l, k) ∈ K × K : φ^g(l) ⁅l, k⁆ φ^h(k)⁻¹ = g⁻¹ h⁻¹ g h}`. -/
theorem card_commute_coset_eq_conjDev (g h : G) :
    Nat.card (commuteIn K (g : G ⧸ K) (h : G ⧸ K)) =
      Nat.card {p : K × K //
        conjDev g (p.1 : G) * ⁅(p.1 : G), (p.2 : G)⁆ * (conjDev h (p.2 : G))⁻¹ =
          g⁻¹ * h⁻¹ * g * h} := by
  rw [card_commute_coset_eq]
  refine Nat.card_congr ((Equiv.subtypeEquivRight fun p => ?_).trans
    (Equiv.prodComm K K).subtypeEquivOfSubtype)
  exact commute_mul_mul_iff g h p.1 p.2

end Cosets

end MathlibExt.GroupTheory.BrowningCommProb
