/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.BrowningSubseq

/-!
# Browning's subgroup `Q` and Lemma 4.2

From T. Browning, *Limit points of commuting probabilities of finite groups*
(arXiv:2201.09402), §4.1. For a normal subgroup `K` of a group `G` and `g ∈ G`, Browning's map
`φ^g(l) = g⁻¹ l g l⁻¹` induces an endomorphism of `K / K'`; here it is `devHom K g`, valued in
the abelianization of `K`, and `devRank K g` is the size of its image.

* `devHom_mul`, `devHom_eq_one_of_mem`: `φ^{gh}(l) = φ^h(g⁻¹ l g) φ^g(l)`, and `φ^k` is trivial
  on `K / K'` for `k ∈ K`; so `devRank K g` depends only on the coset `g K`
  (`devRank_mul_of_mem`), `devRank K (g h) ≤ devRank K h * devRank K g` and
  `devRank K g⁻¹ = devRank K g`.
* `card_commuteIn_mul_devRank_left_le` / `_right_le` (**Browning (7)**, in the weakened form the
  proof uses): the number of commuting pairs in the cosets `g K × h K` is at most
  `|K|² / devRank K g` and at most `|K|² / devRank K h`. No hypothesis on `K'` is needed.
* Sequences: finite groups `G i` with surjections `π i : G i →* Γ` onto one fixed finite group
  (this is how the identification `G i / K i ≅ G / K` is carried, with `K i = ker (π i)`).
  `devRankAt π hπ i γ` is the rank at any preimage of `γ`, and `qSub π hπ` (Browning's `Q`) is
  the set of `γ` whose rank is bounded in `i`: a **subgroup** of `Γ`.
* `tendsto_commProb_sub_qSub` (**Browning (8)-(9)**): if every rank sequence is bounded or tends
  to `∞`, then `commProb (G i) - commProb (π i ⁻¹ Q) / [Γ : Q]² → 0`.
* `tendsto_commProb_of_qSub` (**Lemma 4.2**, limit form): a limit `L` of
  `commProb (π i ⁻¹ Q)` gives the limit `L / [Γ : Q]²` of `commProb (G i)`.
* `exists_subseq_tendsto_commProb_sub_qSub`: the hypothesis is reached by one extraction.

All proofs are our own.
-/

@[expose] public section

open Subgroup Filter Topology
open scoped commutatorElement Pointwise

namespace MathlibExt.GroupTheory.BrowningCommProb

section Dev

variable {G : Type*} [Group G] (K : Subgroup G) [K.Normal]

theorem conjInv_mem {l : G} (hl : l ∈ K) (g : G) : g⁻¹ * l * g ∈ K := by
  simpa using ‹K.Normal›.conj_mem l hl g⁻¹

theorem conjDev_mem {l : G} (hl : l ∈ K) (g : G) : conjDev g l ∈ K :=
  K.mul_mem (conjInv_mem K hl g) (K.inv_mem hl)

/-- Browning's `φ^g` on `K / K'`: `l ↦ (g⁻¹ l g l⁻¹) K'`, as a hom into the abelianization. -/
def devHom (g : G) : K →* Group.Abelianization K :=
  Group.Abelianization.of.comp (MulAut.conjNormal g⁻¹).toMonoidHom / Group.Abelianization.of

theorem devHom_apply (g : G) (l : K) :
    devHom K g l = Group.Abelianization.of ⟨conjDev g l, conjDev_mem K l.2 g⟩ := by
  rw [devHom, MonoidHom.div_apply, MonoidHom.comp_apply, ← map_div]
  congr 1
  ext
  simp [conjDev, div_eq_mul_inv]

theorem of_commutatorElement {H : Type*} [Group H] (a b : H) :
    Group.Abelianization.of ⁅a, b⁆ = 1 := by
  rw [map_commutatorElement, commutatorElement_eq_one_iff_commute]
  exact Commute.all _ _

/-- `φ^{gh}(l) = φ^h(g⁻¹ l g) φ^g(l)` on `K / K'`. -/
theorem devHom_mul (g h : G) (l : K) :
    devHom K (g * h) l = devHom K h ⟨g⁻¹ * l * g, conjInv_mem K l.2 g⟩ * devHom K g l := by
  rw [devHom_apply, devHom_apply, devHom_apply, ← map_mul]
  congr 1
  ext
  exact conjDev_mul g h l

/-- `φ^k` is trivial on `K / K'` for `k ∈ K`. -/
theorem devHom_eq_one_of_mem {k : G} (hk : k ∈ K) (l : K) : devHom K k l = 1 := by
  rw [devHom_apply]
  have : (⟨conjDev k l, conjDev_mem K l.2 k⟩ : K) = ⁅(⟨k, hk⟩ : K)⁻¹, l⁆ := by
    ext
    simp [conjDev, commutatorElement_def]
  rw [this, of_commutatorElement]

theorem devHom_mul_of_mem (g : G) {k : G} (hk : k ∈ K) : devHom K (g * k) = devHom K g := by
  ext l
  rw [devHom_mul, devHom_eq_one_of_mem K hk, one_mul]

/-- The size of the image of `φ^g` on `K / K'`. -/
noncomputable def devRank (g : G) : ℕ :=
  Nat.card (devHom K g).range

theorem devRank_mul_of_mem (g : G) {k : G} (hk : k ∈ K) : devRank K (g * k) = devRank K g := by
  rw [devRank, devHom_mul_of_mem K g hk]
  rfl

theorem devRank_of_mem {k : G} (hk : k ∈ K) : devRank K k = 1 := by
  have h : (devHom K k).range = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨l, rfl⟩
    rw [devHom_eq_one_of_mem K hk l]
    exact one_mem _
  rw [devRank, h, card_bot]

theorem devRank_mul_le [Finite G] (g h : G) : devRank K (g * h) ≤ devRank K h * devRank K g := by
  have hsub : ((devHom K (g * h)).range : Set (Group.Abelianization K)) ⊆
      ((devHom K h).range : Set (Group.Abelianization K)) *
        ((devHom K g).range : Set (Group.Abelianization K)) := by
    rintro _ ⟨l, rfl⟩
    rw [devHom_mul]
    exact Set.mul_mem_mul ⟨_, rfl⟩ ⟨_, rfl⟩
  exact (Nat.card_mono (Set.toFinite _) hsub).trans Set.natCard_mul_le

theorem range_devHom_le_inv (g : G) : (devHom K g).range ≤ (devHom K g⁻¹).range := by
  rintro _ ⟨m, rfl⟩
  have h := devHom_mul K g g⁻¹ m
  rw [mul_inv_cancel, devHom_eq_one_of_mem K K.one_mem, eq_comm, mul_eq_one_iff_eq_inv] at h
  rw [← inv_inv (devHom K g m), ← h]
  exact inv_mem ⟨_, rfl⟩

theorem devRank_inv (g : G) : devRank K g⁻¹ = devRank K g := by
  have a := range_devHom_le_inv K g⁻¹
  rw [inv_inv] at a
  rw [devRank, devRank, le_antisymm a (range_devHom_le_inv K g)]

end Dev

section Counting

/-- If `P` forces equal values of `f`, at most `|ker f|` elements satisfy `P`. -/
theorem card_subtype_le_card_ker {A B : Type*} [Group A] [Group B] [Finite A] (f : A →* B)
    (P : A → Prop) (hP : ∀ x y, P x → P y → f x = f y) : Nat.card {x // P x} ≤ Nat.card f.ker := by
  rcases isEmpty_or_nonempty {x // P x} with h | ⟨x₀, hx₀⟩
  · simp
  · refine Nat.card_le_card_of_injective (fun x => ⟨x₀⁻¹ * x.1, ?_⟩) ?_
    · rw [MonoidHom.mem_ker, map_mul, map_inv, hP x₀ x.1 hx₀ x.2, inv_mul_cancel]
    · intro x y hxy
      exact Subtype.ext (mul_left_cancel (congrArg Subtype.val hxy))

/-- Counting a subset of `A × B` by its fibres over `B`. -/
theorem card_prod_le_of_fiber {A B : Type*} [Finite A] [Finite B] (P : A × B → Prop) (n : ℕ)
    (h : ∀ b, Nat.card {a // P (a, b)} ≤ n) : Nat.card {p // P p} ≤ n * Nat.card B := by
  classical
  let _ := Fintype.ofFinite B
  let e : {p // P p} ≃ Σ b : B, {a // P (a, b)} :=
    { toFun := fun p => ⟨p.1.2, p.1.1, p.2⟩
      invFun := fun s => ⟨(s.2.1, s.1), s.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_sigma, Nat.card_eq_fintype_card (α := B), mul_comm,
    ← smul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  exact Finset.sum_le_sum fun b _ => h b

variable {G : Type*} [Group G] [Finite G] (K : Subgroup G) [K.Normal]

/-- The solutions `(l, k)` of Browning's equation (6). -/
def devSol (g h c : G) : Set (K × K) :=
  {p | conjDev g (p.1 : G) * ⁅(p.1 : G), (p.2 : G)⁆ * (conjDev h (p.2 : G))⁻¹ = c}

theorem card_devSol_mul_devRank_left_le (g h c : G) :
    Nat.card (devSol K g h c) * devRank K g ≤ Nat.card K ^ 2 := by
  have hfib : ∀ k : K, Nat.card {l : K // (l, k) ∈ devSol K g h c} ≤ Nat.card (devHom K g).ker := by
    intro k
    refine card_subtype_le_card_ker _ _ fun l l' hl hl' => ?_
    have e : (⟨conjDev g l, conjDev_mem K l.2 g⟩ : K) * ⁅l, k⁆ =
        ⟨conjDev g l', conjDev_mem K l'.2 g⟩ * ⁅l', k⁆ := by
      ext
      simp only [devSol, Set.mem_ofPred_eq] at hl hl'
      simpa [commutatorElement_def] using mul_right_cancel (hl.trans hl'.symm)
    have := congrArg Group.Abelianization.of e
    rwa [map_mul, map_mul, of_commutatorElement, of_commutatorElement, mul_one, mul_one,
      ← devHom_apply, ← devHom_apply] at this
  have hsum := card_prod_le_of_fiber (fun p : K × K => p ∈ devSol K g h c) _ hfib
  calc Nat.card (devSol K g h c) * devRank K g
      ≤ Nat.card (devHom K g).ker * Nat.card K * devRank K g := Nat.mul_le_mul_right _ hsum
    _ = Nat.card K ^ 2 := by
      rw [mul_comm (Nat.card (devHom K g).ker), mul_assoc, devRank, card_ker_mul_card_range, sq]

theorem card_devSol_mul_devRank_right_le (g h c : G) :
    Nat.card (devSol K g h c) * devRank K h ≤ Nat.card K ^ 2 := by
  have hfib : ∀ l : K, Nat.card {k : K // (k, l) ∈ (Prod.swap ⁻¹' devSol K g h c)} ≤
      Nat.card (devHom K h).ker := by
    intro l
    refine card_subtype_le_card_ker _ _ fun k k' hk hk' => ?_
    have e : ⁅l, k⁆ * (⟨conjDev h k, conjDev_mem K k.2 h⟩ : K)⁻¹ =
        ⁅l, k'⁆ * (⟨conjDev h k', conjDev_mem K k'.2 h⟩ : K)⁻¹ := by
      ext
      simp only [devSol, Set.mem_preimage, Prod.swap, Set.mem_ofPred_eq] at hk hk'
      have := hk.trans hk'.symm
      rw [mul_assoc, mul_assoc] at this
      simpa [commutatorElement_def] using mul_left_cancel this
    have := congrArg Group.Abelianization.of e
    rwa [map_mul, map_mul, of_commutatorElement, of_commutatorElement, one_mul, one_mul,
      map_inv, map_inv, inv_inj, ← devHom_apply, ← devHom_apply] at this
  have hsum := card_prod_le_of_fiber (fun p : K × K => p ∈ Prod.swap ⁻¹' devSol K g h c) _ hfib
  have hswap : Nat.card (devSol K g h c) = Nat.card (Prod.swap ⁻¹' devSol K g h c : Set _) :=
    Nat.card_congr ((Equiv.prodComm K K).subtypeEquiv fun p => by simp)
  calc Nat.card (devSol K g h c) * devRank K h
      ≤ Nat.card (devHom K h).ker * Nat.card K * devRank K h := by
        rw [hswap]; exact Nat.mul_le_mul_right _ hsum
    _ = Nat.card K ^ 2 := by
      rw [mul_comm (Nat.card (devHom K h).ker), mul_assoc, devRank, card_ker_mul_card_range, sq]

/-- **Browning (7)**, left: commuting pairs in `g K × h K` number at most
`|K|² / devRank K g`. -/
theorem card_commuteIn_mul_devRank_left_le (g h : G) :
    Nat.card (commuteIn K (g : G ⧸ K) (h : G ⧸ K)) * devRank K g ≤ Nat.card K ^ 2 := by
  rw [card_commute_coset_eq_conjDev]
  exact card_devSol_mul_devRank_left_le K g h _

/-- **Browning (7)**, right. -/
theorem card_commuteIn_mul_devRank_right_le (g h : G) :
    Nat.card (commuteIn K (g : G ⧸ K) (h : G ⧸ K)) * devRank K h ≤ Nat.card K ^ 2 := by
  rw [card_commute_coset_eq_conjDev]
  exact card_devSol_mul_devRank_right_le K g h _

end Counting

section Sequence

/-! ### Sequences: Browning's `Q` and (8)-(9)

The identification `G i / K i ≅ G / K` of Browning's proof is carried by surjections
`π i : G i →* Γ` onto one fixed finite group, with `K i = ker (π i)`. -/

variable {Γ : Type*} [Group Γ] {G : ℕ → Type*} [∀ i, Group (G i)]
  [∀ i, Finite (G i)] (π : ∀ i, G i →* Γ) (hπ : ∀ i, Function.Surjective (π i))

/-- The rank `devRank` of `ker (π i)` at any preimage of `γ` (`devRank_eq_devRankAt`). -/
noncomputable def devRankAt (i : ℕ) (γ : Γ) : ℕ :=
  devRank (π i).ker (Function.surjInv (hπ i) γ)

omit [∀ i, Finite (G i)] in
theorem devRank_eq_devRankAt {i : ℕ} {g : G i} {γ : Γ} (hg : π i g = γ) :
    devRank (π i).ker g = devRankAt π hπ i γ := by
  have hk : (Function.surjInv (hπ i) γ)⁻¹ * g ∈ (π i).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, Function.surjInv_eq (hπ i), hg, inv_mul_cancel]
  rw [devRankAt, ← devRank_mul_of_mem _ (Function.surjInv (hπ i) γ) hk, mul_inv_cancel_left]

/-- **Browning's `Q`**: the `γ ∈ Γ` whose rank is bounded along the sequence. A subgroup, by
`devRank_mul_le` and `devRank_inv`. -/
def qSub : Subgroup Γ where
  carrier := {γ | BddAbove (Set.range fun i => devRankAt π hπ i γ)}
  one_mem' := by
    refine ⟨1, ?_⟩
    rintro _ ⟨i, rfl⟩
    dsimp only
    rw [← devRank_eq_devRankAt π hπ (g := 1) (map_one _), devRank_of_mem _ (one_mem _)]
  mul_mem' := by
    rintro a b ⟨A, hA⟩ ⟨B, hB⟩
    refine ⟨B * A, ?_⟩
    rintro _ ⟨i, rfl⟩
    dsimp only
    have hab : π i (Function.surjInv (hπ i) a * Function.surjInv (hπ i) b) = a * b := by
      rw [map_mul, Function.surjInv_eq (hπ i), Function.surjInv_eq (hπ i)]
    rw [← devRank_eq_devRankAt π hπ hab]
    exact (devRank_mul_le _ _ _).trans (Nat.mul_le_mul (hB ⟨i, rfl⟩) (hA ⟨i, rfl⟩))
  inv_mem' := by
    rintro a ⟨A, hA⟩
    refine ⟨A, ?_⟩
    rintro _ ⟨i, rfl⟩
    dsimp only
    have ha : π i (Function.surjInv (hπ i) a)⁻¹ = a⁻¹ := by rw [map_inv, Function.surjInv_eq (hπ i)]
    rw [← devRank_eq_devRankAt π hπ ha, devRank_inv]
    exact hA ⟨i, rfl⟩

theorem mem_qSub {γ : Γ} :
    γ ∈ qSub π hπ ↔ BddAbove (Set.range fun i => devRankAt π hπ i γ) :=
  Iff.rfl

/-- Commuting pairs of `G i` lying over `(γ, δ)`. -/
noncomputable def pairCount (i : ℕ) (γ δ : Γ) : ℕ :=
  Nat.card {p : G i × G i // Commute p.1 p.2 ∧ π i p.1 = γ ∧ π i p.2 = δ}

omit [∀ i, Finite (G i)] in
theorem pairCount_eq (i : ℕ) (γ δ : Γ) :
    pairCount π i γ δ = Nat.card (commuteIn (π i).ker
      (QuotientGroup.mk (Function.surjInv (hπ i) γ) : G i ⧸ (π i).ker)
      (QuotientGroup.mk (Function.surjInv (hπ i) δ))) := by
  have key : ∀ (x : G i) (c : Γ),
      ((x : G i ⧸ (π i).ker) = (Function.surjInv (hπ i) c : G i)) ↔ π i x = c := by
    intro x c
    rw [QuotientGroup.eq, MonoidHom.mem_ker, map_mul, map_inv, Function.surjInv_eq (hπ i),
      inv_mul_eq_one]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun p => ?_)
  simp only [commuteIn, Set.mem_ofPred_eq, key]

/-- **Browning (7)** along the sequence, left. -/
theorem pairCount_mul_left_le (i : ℕ) (γ δ : Γ) :
    pairCount π i γ δ * devRankAt π hπ i γ ≤ Nat.card (π i).ker ^ 2 := by
  rw [pairCount_eq π hπ]
  exact card_commuteIn_mul_devRank_left_le _ _ _

/-- **Browning (7)** along the sequence, right. -/
theorem pairCount_mul_right_le (i : ℕ) (γ δ : Γ) :
    pairCount π i γ δ * devRankAt π hπ i δ ≤ Nat.card (π i).ker ^ 2 := by
  rw [pairCount_eq π hπ]
  exact card_commuteIn_mul_devRank_right_le _ _ _

open Classical in
/-- Commuting pairs over `S × S`, as a sum of `pairCount`. -/
theorem card_commute_over [Fintype Γ] (i : ℕ) (S : Set Γ) :
    Nat.card {p : G i × G i // Commute p.1 p.2 ∧ π i p.1 ∈ S ∧ π i p.2 ∈ S} =
      ∑ γ : Γ, ∑ δ : Γ, if γ ∈ S ∧ δ ∈ S then pairCount π i γ δ else 0 := by
  let T := {p : G i × G i // Commute p.1 p.2 ∧ π i p.1 ∈ S ∧ π i p.2 ∈ S}
  let f : T → Γ × Γ := fun p => (π i p.1.1, π i p.1.2)
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun δ _ => ?_
  split_ifs with h
  · refine Nat.card_congr
      { toFun := fun x => ⟨x.1.1, x.1.2.1, (Prod.ext_iff.mp x.2).1, (Prod.ext_iff.mp x.2).2⟩
        invFun := fun y => ⟨⟨y.1, y.2.1, by rw [y.2.2.1]; exact h.1, by rw [y.2.2.2]; exact h.2⟩,
          Prod.ext y.2.2.1 y.2.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  · refine @Nat.card_of_isEmpty _ ⟨fun x => h ⟨?_, ?_⟩⟩
    · have h1 : π i x.1.1.1 = γ := congrArg Prod.fst x.2
      exact h1 ▸ x.1.2.2.1
    · have h2 : π i x.1.1.2 = δ := congrArg Prod.snd x.2
      exact h2 ▸ x.1.2.2.2

open Classical in
theorem card_commute_comap [Fintype Γ] (i : ℕ) (S : Subgroup Γ) :
    Nat.card {p : S.comap (π i) × S.comap (π i) // Commute p.1 p.2} =
      ∑ γ : Γ, ∑ δ : Γ, if γ ∈ S ∧ δ ∈ S then pairCount π i γ δ else 0 := by
  have h := card_commute_over π i (S : Set Γ)
  simp only [SetLike.mem_coe] at h
  rw [← h]
  refine Nat.card_congr
    { toFun := fun p => ⟨(p.1.1.1, p.1.2.1), congrArg Subtype.val p.2, p.1.1.2, p.1.2.2⟩
      invFun := fun q => ⟨(⟨q.1.1, q.2.2.1⟩, ⟨q.1.2, q.2.2.2⟩), Subtype.ext q.2.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

theorem card_commute_eq_sum_pairCount [Fintype Γ] (i : ℕ) :
    Nat.card {p : G i × G i // Commute p.1 p.2} = ∑ γ : Γ, ∑ δ : Γ, pairCount π i γ δ := by
  have := card_commute_over π i Set.univ
  simp only [Set.mem_univ, and_true, and_self, ite_true] at this
  rw [← this]

open Classical in
/-- The off-`Q × Q` term of Browning (8). -/
noncomputable def offTerm (i : ℕ) (γ δ : Γ) : ℝ :=
  if γ ∈ qSub π hπ ∧ δ ∈ qSub π hπ then 0 else
    (pairCount π i γ δ : ℝ) / (Nat.card (G i) : ℝ) ^ 2

/-- **Browning (8).** `commProb (G i) - commProb (π i ⁻¹ Q) / [Γ : Q]²` is the sum of the
off-`Q × Q` terms. -/
theorem commProb_sub_eq_sum_offTerm [Fintype Γ] (i : ℕ) :
    ((commProb (G i) : ℚ) : ℝ) -
        ((commProb ((qSub π hπ).comap (π i)) : ℚ) : ℝ) / ((qSub π hπ).index : ℝ) ^ 2 =
      ∑ γ : Γ, ∑ δ : Γ, offTerm π hπ i γ δ := by
  have hidx : (Nat.card ((qSub π hπ).comap (π i)) : ℝ) * ((qSub π hπ).index : ℝ) =
      Nat.card (G i) := by
    rw [← index_comap_of_surjective _ (hπ i)]
    exact_mod_cast card_mul_index _
  rw [commProb_def, commProb_def, card_commute_comap π i, card_commute_eq_sum_pairCount π i]
  push_cast
  rw [div_div, ← mul_pow, hidx, ← sub_div, ← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun δ _ => ?_
  unfold offTerm
  split_ifs <;> simp

theorem offTerm_nonneg (i : ℕ) (γ δ : Γ) : 0 ≤ offTerm π hπ i γ δ := by
  unfold offTerm
  split_ifs <;> positivity

theorem div_card_sq_le_inv {i : ℕ} {n r : ℕ} (hr : 1 ≤ r)
    (h : n * r ≤ Nat.card (π i).ker ^ 2) :
    (n : ℝ) / (Nat.card (G i) : ℝ) ^ 2 ≤ (r : ℝ)⁻¹ := by
  have h3 : n * r ≤ Nat.card (G i) ^ 2 :=
    h.trans (Nat.pow_le_pow_left (card_le_card_group _) 2)
  have hG : 0 < Nat.card (G i) := Nat.card_pos
  rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by exact_mod_cast hr)]
  exact_mod_cast h3

/-- A nonnegative sequence bounded by `1 / r i` with `r i → ∞` tends to `0`. -/
theorem tendsto_zero_of_le_inv {f : ℕ → ℝ} {r : ℕ → ℕ} (hr : Tendsto r atTop atTop)
    (h0 : ∀ i, 0 ≤ f i) (h : ∀ i, 1 ≤ r i → f i ≤ (r i : ℝ)⁻¹) : Tendsto f atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hr))
    (Eventually.of_forall h0) ?_
  filter_upwards [hr.eventually_ge_atTop 1] with i hi using h i hi

/-- **Browning (9).** Each off-`Q × Q` term tends to `0`. -/
theorem tendsto_offTerm (hbt : ∀ γ, BddOrTendsto fun i => devRankAt π hπ i γ) (γ δ : Γ) :
    Tendsto (fun i => offTerm π hπ i γ δ) atTop (𝓝 0) := by
  by_cases hq : γ ∈ qSub π hπ ∧ δ ∈ qSub π hπ
  · simp only [offTerm, hq, and_self, ite_true]
    exact tendsto_const_nhds
  · rcases not_and_or.mp hq with hγ | hδ
    · refine tendsto_zero_of_le_inv ((hbt γ).resolve_left hγ) (fun i => offTerm_nonneg π hπ i γ δ)
        fun i hi => ?_
      simp only [offTerm, hq, ite_false]
      exact div_card_sq_le_inv π hi (pairCount_mul_left_le π hπ i γ δ)
    · refine tendsto_zero_of_le_inv ((hbt δ).resolve_left hδ) (fun i => offTerm_nonneg π hπ i γ δ)
        fun i hi => ?_
      simp only [offTerm, hq, ite_false]
      exact div_card_sq_le_inv π hi (pairCount_mul_right_le π hπ i γ δ)

/-- **Browning (8)-(9).** If every rank sequence is bounded or tends to `∞`, then
`commProb (G i) - commProb (π i ⁻¹ Q) / [Γ : Q]² → 0`. -/
theorem tendsto_commProb_sub_qSub [Finite Γ] (hbt : ∀ γ, BddOrTendsto fun i => devRankAt π hπ i γ) :
    Tendsto (fun i => ((commProb (G i) : ℚ) : ℝ) -
        ((commProb ((qSub π hπ).comap (π i)) : ℚ) : ℝ) / ((qSub π hπ).index : ℝ) ^ 2)
      atTop (𝓝 0) := by
  let _ := Fintype.ofFinite Γ
  simp only [commProb_sub_eq_sum_offTerm π hπ]
  have h := tendsto_finsetSum (Finset.univ : Finset Γ) fun γ _ =>
    tendsto_finsetSum (Finset.univ : Finset Γ) fun δ _ => tendsto_offTerm π hπ hbt γ δ
  simpa using h

/-- **Browning Lemma 4.2** (limit form). A limit `L` of `commProb (π i ⁻¹ Q)` gives the limit
`L / [Γ : Q]²` of `commProb (G i)`. -/
theorem tendsto_commProb_of_qSub [Finite Γ]
    (hbt : ∀ γ, BddOrTendsto fun i => devRankAt π hπ i γ) {L : ℝ}
    (hL : Tendsto (fun i => ((commProb ((qSub π hπ).comap (π i)) : ℚ) : ℝ)) atTop (𝓝 L)) :
    Tendsto (fun i => ((commProb (G i) : ℚ) : ℝ)) atTop
      (𝓝 (L / ((qSub π hπ).index : ℝ) ^ 2)) := by
  have := (tendsto_commProb_sub_qSub π hπ hbt).add (hL.div_const (((qSub π hπ).index : ℝ) ^ 2))
  simpa using this

omit [∀ i, Finite (G i)] in
/-- The hypothesis of `tendsto_commProb_sub_qSub` holds along a subsequence. -/
theorem exists_subseq_bddOrTendsto_devRankAt [Finite Γ] :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ γ, BddOrTendsto fun n => devRankAt (fun n => π (φ n)) (fun n => hπ (φ n)) n γ := by
  obtain ⟨φ, hφ, h⟩ := exists_subseq_forall_bdd_or_tendsto (fun γ i => devRankAt π hπ i γ)
  exact ⟨φ, hφ, h⟩

/-- **Browning (8)-(9) after extraction.** -/
theorem exists_subseq_tendsto_commProb_sub_qSub [Finite Γ] :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => ((commProb (G (φ n)) : ℚ) : ℝ) -
        ((commProb ((qSub (fun n => π (φ n)) (fun n => hπ (φ n))).comap (π (φ n))) : ℚ) : ℝ) /
          ((qSub (fun n => π (φ n)) (fun n => hπ (φ n))).index : ℝ) ^ 2) atTop (𝓝 0) := by
  obtain ⟨φ, hφ, h⟩ := exists_subseq_bddOrTendsto_devRankAt π hπ
  exact ⟨φ, hφ, tendsto_commProb_sub_qSub (fun n => π (φ n)) (fun n => hπ (φ n)) h⟩

end Sequence

end MathlibExt.GroupTheory.BrowningCommProb
