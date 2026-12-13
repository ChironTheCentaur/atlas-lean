/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.Group.Torsion
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.Group.Pointwise.Finset.Scalar
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Rajagopal's family of missing sumset sizes

Proves `MetaMathlibExt.card_nsmul_notMem_Icc_add_mul_of_isAddTorsionFree` (Vincent Schinina,
*On the Sumset of Sets of Size k*, INTEGERS 26 (2026), Article A31, Theorem 6; credited to
Rajagopal, Theorem 1.3): for a torsion-free additive commutative group `G` and `ℓ + 3 ≤ min h k`,
no `k`-element set `A ⊆ G` has `|hA| ∈ [hk - h + 2 + ℓh, hk - h + 1 + ℓh + (h - 2 - ℓ)]`.

## Proof outline

1. **Reduction to normalized subsets of `ℕ`**: a finite-rank `ℤ`-basis of `span_ℤ A` followed by a
   large-base linear projection `ℤ^r → ℤ` gives an additive homomorphism injective on `h • A` and
   `A`. Shifting by `min A` and dividing by `gcd A` yields `A₀ ⊆ ℕ` with `0 ∈ A₀`,
   `D = max A₀ > 0`, `A₀.card = k`, `A₀.gcd id = 1`, and `(h • A₀).card = (h • A).card`.
2. **Upper bound for small diameter**: if `D ≤ k + ℓ - 1`, then `h • A₀ ⊆ [0, hD]` gives
   `|hA₀| ≤ h(k + ℓ - 1) + 1`, strictly below the forbidden interval.
3. **Lev's modular fiber inequality**: projecting `A₀` to `B ⊆ ZMod D` (where `|B| = k - 1`,
   `0 ∈ B`, and `⟨B⟩ = ZMod D`) gives `|hA₀| ≥ 1 + ∑_{j=1}^h |j • B|`.
4. **Half-step expansion via Hamidoune's atomic method**: for any finite abelian group `G`,
   generating set `B` containing `0`, and nonempty `X` with `X + B ≠ univ`, we show
   `2(|X + B| - |X|) ≥ |B|` directly by minimizing `(|X + B'| - |X|, |X|)` over `B' ∈ {B, -B}`.
5. **Conclusion for `D ≥ k + ℓ`**: if `D ≤ 2(k - 1) - 1`, pigeonhole gives `2 • B = univ`; if
   `D ≥ 2(k - 1)`, two applications of half-step expansion give `2|2 • B| ≥ 3(k - 1)` and
   `|3 • B| ≥ 2(k - 1)`. In both regimes Lev's inequality yields `|hA₀| ≥ h(k + ℓ) - ℓ`, strictly
   above the forbidden interval.
-/

open scoped Pointwise

namespace MetaMathlibExt

/-! ### Part 1: Half-step expansion in finite abelian groups via Hamidoune's atom -/

section HalfStepExpansion

private def tr {G : Type*} [AddCommGroup G] [DecidableEq G] (g : G) (S : Finset G) : Finset G :=
  S.image (g + ·)

private lemma mem_tr {G : Type*} [AddCommGroup G] [DecidableEq G] {g z : G} {S : Finset G} :
    z ∈ tr g S ↔ ∃ x ∈ S, g + x = z :=
  Finset.mem_image

private lemma card_tr {G : Type*} [AddCommGroup G] [DecidableEq G] (g : G) (S : Finset G) :
    (tr g S).card = S.card :=
  Finset.card_image_of_injective S (add_right_injective g)

private lemma tr_zero {G : Type*} [AddCommGroup G] [DecidableEq G] (S : Finset G) :
    tr 0 S = S := by
  ext z; simp [tr]

private lemma tr_add {G : Type*} [AddCommGroup G] [DecidableEq G] (a b : G) (S : Finset G) :
    tr (a + b) S = tr a (tr b S) := by
  ext z
  simp only [mem_tr]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨b + x, ⟨x, hx, rfl⟩, (add_assoc a b x).symm⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, add_assoc a b x⟩

private lemma tr_add_finset {G : Type*} [AddCommGroup G] [DecidableEq G]
    (g : G) (S B : Finset G) : tr g (S + B) = tr g S + B := by
  ext z
  simp only [mem_tr, Finset.mem_add]
  constructor
  · rintro ⟨_, ⟨x, hx, b, hb, rfl⟩, rfl⟩
    exact ⟨g + x, ⟨x, hx, rfl⟩, b, hb, add_assoc g x b⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, b, hb, rfl⟩
    exact ⟨x + b, ⟨x, hx, b, hb, rfl⟩, (add_assoc g x b).symm⟩

private lemma card_add_sub_le_of_compl {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {B X : Finset G} (h0 : (0 : G) ∈ B) :
    let Y := Finset.univ \ (X + B)
    Y + (-B) ⊆ Finset.univ \ X ∧ (Y + (-B)).card - Y.card ≤ (X + B).card - X.card := by
  intro Y
  have hsub : Y + (-B) ⊆ Finset.univ \ X := by
    intro z hz
    rw [Finset.mem_add] at hz
    obtain ⟨y, hy, w, hw, rfl⟩ := hz
    obtain ⟨b, hb, rfl⟩ := Finset.mem_neg.1 hw
    refine Finset.mem_sdiff.2 ⟨Finset.mem_univ _, fun hx => ?_⟩
    have hmem : y ∈ X + B := by
      rw [show y = (y + -b) + b by abel]
      exact Finset.add_mem_add hx hb
    exact (Finset.mem_sdiff.1 hy).2 hmem
  refine ⟨hsub, ?_⟩
  have hX_sub : X ⊆ X + B := by
    intro x hx
    simpa only [add_zero] using Finset.add_mem_add hx h0
  have hY_card : Y.card = Fintype.card G - (X + B).card := by
    simp [Y, Finset.card_sdiff]
  have hYB_le : (Y + (-B)).card ≤ Fintype.card G - X.card := by
    calc (Y + (-B)).card ≤ (Finset.univ \ X).card := Finset.card_le_card hsub
      _ = Fintype.card G - X.card := by simp [Finset.card_sdiff]
  have hX_le : X.card ≤ (X + B).card := Finset.card_le_card hX_sub
  have hXB_le : (X + B).card ≤ Fintype.card G := Finset.card_le_univ _
  omega

/-- **Half-step expansion**: if `0 ∈ B` generates a finite abelian group `G` and `X` is nonempty
with `X + B ≠ univ`, then `|B| ≤ 2 * (|X + B| - |X|)`. -/
private theorem two_mul_card_add_sub_ge {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {B X : Finset G} (h0 : (0 : G) ∈ B) (hgen : AddSubgroup.closure (B : Set G) = ⊤)
    (hX : X.Nonempty) (hXB : X + B ≠ Finset.univ) :
    B.card ≤ 2 * ((X + B).card - X.card) := by
  let Bdir (d : Bool) : Finset G := if d then B else -B
  have h0_dir : ∀ d, (0 : G) ∈ Bdir d := by
    intro d; cases d <;> simp [Bdir, h0]
  have hcard_dir : ∀ d, (Bdir d).card = B.card := by
    intro d; cases d <;> simp [Bdir]
  have hgen_dir : ∀ d, AddSubgroup.closure (Bdir d : Set G) = ⊤ := by
    intro d
    cases d
    · simp only [Bdir, Bool.false_eq_true, ↓reduceIte, Finset.coe_neg, eq_top_iff]
      rw [← hgen, AddSubgroup.closure_le]
      intro x hx
      simpa using AddSubgroup.neg_mem _ (AddSubgroup.subset_closure (Set.neg_mem_neg.2 hx))
    · simpa [Bdir] using hgen
  let N := Fintype.card G + 1
  let valid : Finset (Bool × Finset G) :=
    Finset.univ.filter fun p => p.2.Nonempty ∧ p.2 + Bdir p.1 ≠ Finset.univ
  have hinit : (true, X) ∈ valid := by
    simp [valid, Bdir, hX, hXB]
  let score (p : Bool × Finset G) : ℕ :=
    ((p.2 + Bdir p.1).card - p.2.card) * N + p.2.card
  obtain ⟨⟨d₀, X₀⟩, hmin_mem, hmin_le⟩ := valid.exists_min_image score ⟨(true, X), hinit⟩
  have hX₀_ne : X₀.Nonempty := (Finset.mem_filter.1 hmin_mem).2.1
  have hX₀B_ne : X₀ + Bdir d₀ ≠ Finset.univ := (Finset.mem_filter.1 hmin_mem).2.2
  let B₀ := Bdir d₀
  let c := (X₀ + B₀).card - X₀.card
  have h0₀ : (0 : G) ∈ B₀ := h0_dir d₀
  have hX₀_sub : X₀ ⊆ X₀ + B₀ := fun x hx => by
    simpa only [add_zero] using Finset.add_mem_add hx h0₀
  have hX₀_le : X₀.card ≤ (X₀ + B₀).card := Finset.card_le_card hX₀_sub
  -- Any valid pair `(d, Z)` has expansion at least `c`, and if equal then `X₀.card ≤ Z.card`.
  have hmin_props : ∀ d Z, Z.Nonempty → Z + Bdir d ≠ Finset.univ →
      c ≤ (Z + Bdir d).card - Z.card ∧
        ((Z + Bdir d).card - Z.card = c → X₀.card ≤ Z.card) := by
    intro d Z hZ hZB
    have hmem : (d, Z) ∈ valid := by simp [valid, hZ, hZB]
    have hsc := hmin_le (d, Z) hmem
    change c * (Fintype.card G + 1) + X₀.card ≤
      ((Z + Bdir d).card - Z.card) * (Fintype.card G + 1) + Z.card at hsc
    have hX₀_lt : X₀.card < Fintype.card G + 1 := Nat.lt_succ_of_le (Finset.card_le_univ _)
    have hZ_lt : Z.card < Fintype.card G + 1 := Nat.lt_succ_of_le (Finset.card_le_univ _)
    constructor
    · by_contra hlt; push Not at hlt
      have h1 : ((Z + Bdir d).card - Z.card + 1) * (Fintype.card G + 1) ≤
          c * (Fintype.card G + 1) := Nat.mul_le_mul_right _ hlt
      rw [Nat.add_mul, one_mul] at h1
      omega
    · intro heq
      rw [heq] at hsc
      omega
  -- By complement duality, `X₀.card + (X₀ + B₀).card ≤ Fintype.card G`.
  have hhalf : X₀.card + (X₀ + B₀).card ≤ Fintype.card G := by
    let Y := Finset.univ \ (X₀ + B₀)
    have hY_ne : Y.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
      exact hX₀B_ne (Finset.Subset.antisymm (Finset.subset_univ _) hempty)
    have hcomp := card_add_sub_le_of_compl (X := X₀) h0₀
    have hB_flip : Bdir (!d₀) = -B₀ := by cases d₀ <;> simp [Bdir, B₀]
    have hYB_ne : Y + Bdir (!d₀) ≠ Finset.univ := by
      rw [hB_flip]
      intro hall
      obtain ⟨x, hx⟩ := hX₀_ne
      have hx_in : x ∈ Y + (-B₀) := by rw [hall]; exact Finset.mem_univ x
      exact (Finset.mem_sdiff.1 (hcomp.1 hx_in)).2 hx
    have hp := hmin_props (!d₀) Y hY_ne hYB_ne
    rw [hB_flip] at hp
    have heq : (Y + (-B₀)).card - Y.card = c := le_antisymm hcomp.2 hp.1
    have hle : X₀.card ≤ Y.card := hp.2 heq
    have hY_card : Y.card = Fintype.card G - (X₀ + B₀).card := by
      simp [Y, Finset.card_sdiff]
    have hXB_le : (X₀ + B₀).card ≤ Fintype.card G := Finset.card_le_univ _
    omega
  -- Atom property: every translate `tr g X₀` meeting `X₀` must equal `X₀`.
  have hatom : ∀ g : G, (X₀ ∩ tr g X₀).Nonempty → tr g X₀ = X₀ := by
    intro g hinter
    let X₁ := X₀ ∩ tr g X₀
    let X₂ := X₀ ∪ tr g X₀
    have hX₁_sub : X₁ + B₀ ⊆ (X₀ + B₀) ∩ tr g (X₀ + B₀) := by
      intro z hz
      rw [Finset.mem_add] at hz
      obtain ⟨x, hx, b, hb, rfl⟩ := hz
      rw [Finset.mem_inter] at hx ⊢
      refine ⟨Finset.add_mem_add hx.1 hb, ?_⟩
      rw [tr_add_finset]
      exact Finset.add_mem_add hx.2 hb
    have hX₂_eq : X₂ + B₀ = (X₀ + B₀) ∪ tr g (X₀ + B₀) := by
      simp [X₂, Finset.union_add, tr_add_finset]
    have hcard_sum : (X₁ + B₀).card + (X₂ + B₀).card ≤ 2 * (X₀ + B₀).card := by
      calc (X₁ + B₀).card + (X₂ + B₀).card
          ≤ ((X₀ + B₀) ∩ tr g (X₀ + B₀)).card + ((X₀ + B₀) ∪ tr g (X₀ + B₀)).card := by
            rw [hX₂_eq]; exact Nat.add_le_add_right (Finset.card_le_card hX₁_sub) _
        _ = (X₀ + B₀).card + (tr g (X₀ + B₀)).card := Finset.card_inter_add_card_union _ _
        _ = 2 * (X₀ + B₀).card := by rw [card_tr, two_mul]
    have hX_sum : X₁.card + X₂.card = 2 * X₀.card := by
      have h := Finset.card_inter_add_card_union X₀ (tr g X₀)
      rw [card_tr, ← two_mul] at h
      exact h
    have hX₁B_ne : X₁ + B₀ ≠ Finset.univ := by
      intro hall
      have hsub : X₁ + B₀ ⊆ X₀ + B₀ := Finset.add_subset_add_right Finset.inter_subset_left
      exact hX₀B_ne (Finset.Subset.antisymm (Finset.subset_univ _) (hall ▸ hsub))
    have hX₁_le : X₁.card ≤ (X₁ + B₀).card := Finset.card_le_card fun x hx => by
      simpa only [add_zero] using Finset.add_mem_add hx h0₀
    have hX₂_le : X₂.card ≤ (X₂ + B₀).card := Finset.card_le_card fun x hx => by
      simpa only [add_zero] using Finset.add_mem_add hx h0₀
    have hp₁ := hmin_props d₀ X₁ hinter hX₁B_ne
    have hX₂B_ne : X₂ + B₀ ≠ Finset.univ := by
      intro hall
      have hX₂B_card : (X₂ + B₀).card = Fintype.card G := by rw [hall, Finset.card_univ]
      have hX₁_pos : 1 ≤ X₁.card := Finset.card_pos.2 hinter
      have h1 : (X₂ + B₀).card - X₂.card ≤ c := by
        have := hp₁.1
        change c ≤ (X₁ + B₀).card - X₁.card at this
        omega
      omega
    have hX₂_ne : X₂.Nonempty := hX₀_ne.mono Finset.subset_union_left
    have hp₂ := hmin_props d₀ X₂ hX₂_ne hX₂B_ne
    have hX₁_eq_c : (X₁ + B₀).card - X₁.card = c := by
      have h1 := hp₁.1
      have h2 := hp₂.1
      change c ≤ (X₁ + B₀).card - X₁.card at h1
      change c ≤ (X₂ + B₀).card - X₂.card at h2
      omega
    have hX₀_le_X₁ : X₀.card ≤ X₁.card := hp₁.2 hX₁_eq_c
    have hX₁_eq_X₀ : X₁ = X₀ := Finset.eq_of_subset_of_card_le Finset.inter_subset_left hX₀_le_X₁
    have hsub : X₀ ⊆ tr g X₀ := by
      conv_lhs => rw [← hX₁_eq_X₀]
      exact Finset.inter_subset_right
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [card_tr])).symm
  -- Partition `X₀ + B₀` into distinct translates `tr b X₀` (`b ∈ B₀`).
  let T : Finset (Finset G) := B₀.image (fun b => tr b X₀)
  have hT_disj : (T : Set (Finset G)).PairwiseDisjoint id := by
    intro U hU V hV hne
    rw [Finset.mem_coe, Finset.mem_image] at hU hV
    obtain ⟨a, _, rfl⟩ := hU
    obtain ⟨b, _, rfl⟩ := hV
    rw [Function.onFun, id_eq, id_eq, Finset.disjoint_iff_inter_eq_empty]
    by_contra hne_int
    change tr a X₀ ∩ tr b X₀ ≠ ∅ at hne_int
    rw [← Finset.nonempty_iff_ne_empty] at hne_int
    obtain ⟨z, hz⟩ := hne_int
    rw [Finset.mem_inter, mem_tr, mem_tr] at hz
    obtain ⟨⟨x₁, hx₁, rfl⟩, ⟨x₂, hx₂, heq⟩⟩ := hz
    have hinter : (X₀ ∩ tr (b - a) X₀).Nonempty := by
      refine ⟨x₁, Finset.mem_inter.2 ⟨hx₁, mem_tr.2 ⟨x₂, hx₂, ?_⟩⟩⟩
      calc b - a + x₂ = b + x₂ - a := by abel
        _ = a + x₁ - a := by rw [heq]
        _ = x₁ := by abel
    have hfix := hatom (b - a) hinter
    apply hne
    calc tr a X₀ = tr a (tr (b - a) X₀) := by rw [hfix]
      _ = tr (a + (b - a)) X₀ := (tr_add a (b - a) X₀).symm
      _ = tr b X₀ := by rw [add_sub_cancel]
  have hT_union : T.biUnion id = X₀ + B₀ := by
    ext z
    simp only [Finset.mem_biUnion, id_eq, T, Finset.mem_image, Finset.mem_add]
    constructor
    · rintro ⟨_, ⟨b, hb, rfl⟩, hz⟩
      obtain ⟨x, hx, rfl⟩ := mem_tr.1 hz
      exact ⟨x, hx, b, hb, add_comm x b⟩
    · rintro ⟨x, hx, b, hb, rfl⟩
      exact ⟨tr b X₀, ⟨b, hb, rfl⟩, mem_tr.2 ⟨x, hx, add_comm b x⟩⟩
  have hXB_card : (X₀ + B₀).card = T.card * X₀.card := by
    rw [← hT_union, Finset.card_biUnion hT_disj]
    calc ∑ U ∈ T, U.card = ∑ _U ∈ T, X₀.card := by
          refine Finset.sum_congr rfl fun U hU => ?_
          obtain ⟨b, _, rfl⟩ := Finset.mem_image.1 hU
          exact card_tr b X₀
      _ = T.card * X₀.card := by simp
  have hT_ge2 : 2 ≤ T.card := by
    by_contra hlt
    have hX₀_in_T : X₀ ∈ T := Finset.mem_image.2 ⟨0, h0₀, tr_zero X₀⟩
    have hT_eq : T = {X₀} := by
      have hpos : 1 ≤ T.card := Finset.card_pos.2 ⟨X₀, hX₀_in_T⟩
      have h1 : T.card = 1 := by omega
      exact (Finset.eq_singleton_iff_unique_mem.2 ⟨hX₀_in_T, fun U hU => by
        by_contra hne
        have h2 : 2 ≤ T.card := Finset.one_lt_card.2 ⟨U, hU, X₀, hX₀_in_T, hne⟩
        omega⟩)
    let Hstab : AddSubgroup G :=
      { carrier := {g | tr g X₀ = X₀}
        zero_mem' := tr_zero X₀
        add_mem' := fun {a b} ha hb => by
          change tr (a + b) X₀ = X₀
          rw [tr_add, hb, ha]
        neg_mem' := fun {a} ha => by
          change tr (-a) X₀ = X₀
          calc tr (-a) X₀ = tr (-a) (tr a X₀) := by rw [ha]
            _ = tr (-a + a) X₀ := (tr_add (-a) a X₀).symm
            _ = X₀ := by rw [neg_add_cancel, tr_zero] }
    have hB_sub : (B₀ : Set G) ⊆ Hstab := by
      intro b hb
      have hmem : tr b X₀ ∈ T := Finset.mem_image.2 ⟨b, hb, rfl⟩
      rw [hT_eq, Finset.mem_singleton] at hmem
      exact hmem
    have htop : Hstab = ⊤ :=
      eq_top_iff.2 ((hgen_dir d₀).symm ▸ (AddSubgroup.closure_le Hstab).2 hB_sub)
    obtain ⟨x₀, hx₀⟩ := hX₀_ne
    have hX₀_univ : X₀ = Finset.univ := by
      ext g
      simp only [Finset.mem_univ, iff_true]
      have hfix : tr (g - x₀) X₀ = X₀ := by
        change g - x₀ ∈ Hstab; rw [htop]; trivial
      rw [← hfix]
      exact mem_tr.2 ⟨x₀, hx₀, sub_add_cancel g x₀⟩
    exact hX₀B_ne (Finset.Subset.antisymm (Finset.subset_univ _) (hX₀_univ ▸ hX₀_sub))
  have hB_le : B₀.card ≤ (X₀ + B₀).card := by
    obtain ⟨x₀, hx₀⟩ := hX₀_ne
    calc B₀.card = (tr x₀ B₀).card := (card_tr x₀ B₀).symm
      _ ≤ (X₀ + B₀).card := Finset.card_le_card fun z hz => by
          obtain ⟨b, hb, rfl⟩ := mem_tr.1 hz
          exact Finset.add_mem_add hx₀ hb
  have hc_le : c ≤ (X + B).card - X.card := (hmin_props true X hX hXB).1
  have hc_eq : c = (T.card - 1) * X₀.card := by
    dsimp only [c]; rw [hXB_card, Nat.sub_mul, one_mul]
  have hB_bound : B.card ≤ 2 * c := by
    rw [← hcard_dir d₀, hc_eq]
    calc B₀.card ≤ T.card * X₀.card := hXB_card ▸ hB_le
      _ ≤ (2 * (T.card - 1)) * X₀.card := Nat.mul_le_mul_right _ (by omega)
      _ = 2 * ((T.card - 1) * X₀.card) := by ring
  omega

end HalfStepExpansion

/-! ### Part 2: Lev's modular fiber inequality and the normalized `ℕ` case -/

section NormalizedNat

private lemma zmod_closure_eq_top_of_gcd_one {A : Finset ℕ} {D : ℕ} [NeZero D]
    (hgcd : A.gcd id = 1) :
    AddSubgroup.closure ((A.image (Nat.cast : ℕ → ZMod D)) : Set (ZMod D)) = ⊤ := by
  let H := AddSubgroup.closure ((A.image (Nat.cast : ℕ → ZMod D)) : Set (ZMod D))
  have hsub : ∀ s : Finset ℕ, (∀ a ∈ s, (a : ZMod D) ∈ H) → ((s.gcd id : ℕ) : ZMod D) ∈ H := by
    intro s
    induction s using Finset.cons_induction with
    | empty =>
      intro _
      simp
    | cons a s ha ih =>
      intro hmem
      have ha_mem : (a : ZMod D) ∈ H := hmem a (Finset.mem_cons_self a s)
      have hs_mem : ((s.gcd id : ℕ) : ZMod D) ∈ H :=
        ih fun b hb => hmem b (Finset.mem_cons_of_mem hb)
      rw [Finset.gcd_cons, id_eq]
      change ((Nat.gcd a (s.gcd id) : ℕ) : ZMod D) ∈ H
      have hbez := Nat.gcd_eq_gcd_ab a (s.gcd id)
      have hcast : ((Nat.gcd a (s.gcd id) : ℕ) : ZMod D) =
          (Nat.gcdA a (s.gcd id)) • (a : ZMod D) +
            (Nat.gcdB a (s.gcd id)) • ((s.gcd id : ℕ) : ZMod D) := by
        have h1 := congrArg (Int.cast : ℤ → ZMod D) hbez
        simp only [Int.cast_natCast, Int.cast_add, Int.cast_mul] at h1
        rw [zsmul_eq_mul, zsmul_eq_mul, mul_comm _ (a : ZMod D),
          mul_comm _ ((s.gcd id : ℕ) : ZMod D)]
        exact h1
      rw [hcast]
      exact H.add_mem (H.zsmul_mem ha_mem _) (H.zsmul_mem hs_mem _)
  have h1 : (1 : ZMod D) ∈ H := by
    simpa [hgcd] using hsub A fun a ha =>
      AddSubgroup.subset_closure (Finset.mem_coe.2 (Finset.mem_image_of_mem _ ha))
  rw [eq_top_iff]
  intro x _
  have hx : x = x.val • (1 : ZMod D) := by simp
  rw [hx]
  exact H.nsmul_mem h1 x.val

private lemma image_nsmul_natCast {A : Finset ℕ} {D : ℕ} (j : ℕ) :
    (j • A).image (Nat.cast : ℕ → ZMod D) = j • A.image (Nat.cast : ℕ → ZMod D) := by
  let f : ℕ →+ ZMod D := Nat.castAddMonoidHom (ZMod D)
  exact Finset.image_nsmul (f := f) (s := A) (n := j)

/-- **Lev's modular fiber inequality**: if `0 ∈ A` and `D ∈ A` with `D > 0`, and `B` is the image
of `A` in `ZMod D`, then `∑_{j=0}^h |j • B| ≤ |h • A|`. -/
private theorem sum_card_nsmul_zmod_le {A : Finset ℕ} {D : ℕ} [NeZero D]
    (h0 : 0 ∈ A) (hD : D ∈ A) (h : ℕ) :
    ∑ j ∈ Finset.range (h + 1), (j • A.image (Nat.cast : ℕ → ZMod D)).card ≤ (h • A).card := by
  classical
  let B : Finset (ZMod D) := A.image (Nat.cast : ℕ → ZMod D)
  let S (j : ℕ) : Finset (ZMod D) := j • B
  have h0B : (0 : ZMod D) ∈ B := Finset.mem_image.2 ⟨0, h0, Nat.cast_zero⟩
  have hS_mono : Monotone S := by
    intro i j hij
    induction hij with
    | refl => exact Finset.Subset.rfl
    | @step m _ ih =>
      intro x hx
      change x ∈ (m + 1) • B
      rw [succ_nsmul]
      simpa only [add_zero] using Finset.add_mem_add (ih hx) h0B
  -- For each `r ∈ S h`, pick the first `j₀ ≤ h` with `r ∈ S j₀` and a lift `x₀ ∈ j₀ • A`.
  have hex : ∀ r ∈ S h, ∃ j ≤ h, ∃ x ∈ j • A, (x : ZMod D) = r ∧ ∀ i < j, r ∉ S i := by
    intro r hr
    have hex_j : ∃ j, r ∈ S j := ⟨h, hr⟩
    let j₀ := Nat.find hex_j
    have hj₀_mem : r ∈ S j₀ := Nat.find_spec hex_j
    have hj₀_le : j₀ ≤ h := Nat.find_min' hex_j hr
    have hj₀_min : ∀ i < j₀, r ∉ S i := fun i hi => Nat.find_min hex_j hi
    rw [show S j₀ = (j₀ • A).image (Nat.cast : ℕ → ZMod D) from (image_nsmul_natCast j₀).symm,
      Finset.mem_image] at hj₀_mem
    obtain ⟨x, hx, hxr⟩ := hj₀_mem
    exact ⟨j₀, hj₀_le, x, hx, hxr, hj₀_min⟩
  choose j₀ hj₀_le x₀ hx₀_mem hx₀_cast hj₀_min using hex
  let I : Finset (Σ r : {r // r ∈ S h}, Fin (h - j₀ r.1 r.2 + 1)) := Finset.univ
  let φ : (Σ r : {r // r ∈ S h}, Fin (h - j₀ r.1 r.2 + 1)) → ℕ :=
    fun p => x₀ p.1.1 p.1.2 + p.2.1 * D
  have hφ_mem : ∀ p ∈ I, φ p ∈ h • A := by
    intro ⟨⟨r, hr⟩, ⟨t, ht⟩⟩ _
    dsimp only [φ]
    dsimp only at ht
    have hj := hj₀_le r hr
    have hsum_eq : j₀ r hr + t + (h - j₀ r hr - t) = h := by omega
    have hx_in : x₀ r hr ∈ j₀ r hr • A := hx₀_mem r hr
    have hD_in : t * D ∈ t • A := by
      simpa only [smul_eq_mul] using Finset.nsmul_mem_nsmul (n := t) hD
    have h0_in : 0 ∈ (h - j₀ r hr - t) • A := by
      simpa only [smul_zero] using Finset.nsmul_mem_nsmul (n := h - j₀ r hr - t) h0
    have hmem := Finset.add_mem_add (Finset.add_mem_add hx_in hD_in) h0_in
    rw [← add_nsmul, ← add_nsmul, hsum_eq, add_zero] at hmem
    exact hmem
  have hφ_inj : Set.InjOn φ (I : Set _) := by
    rintro ⟨⟨r₁, hr₁⟩, ⟨t₁, ht₁⟩⟩ _ ⟨⟨r₂, hr₂⟩, ⟨t₂, ht₂⟩⟩ _ heq
    dsimp only [φ] at heq
    have hr_eq : r₁ = r₂ := by
      have hcast := congrArg (Nat.cast : ℕ → ZMod D) heq
      simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero] at hcast
      rw [hx₀_cast r₁ hr₁, hx₀_cast r₂ hr₂] at hcast
      exact hcast
    subst hr_eq
    have ht_mul : t₁ * D = t₂ * D := add_left_cancel heq
    have hD_pos : 0 < D := Nat.pos_of_ne_zero (NeZero.ne D)
    have ht_eq : t₁ = t₂ := Nat.eq_of_mul_eq_mul_right hD_pos ht_mul
    subst ht_eq
    rfl
  have hcard_le : I.card ≤ (h • A).card := by
    calc I.card = (I.image φ).card := (Finset.card_image_of_injOn hφ_inj).symm
      _ ≤ (h • A).card := Finset.card_le_card (Finset.image_subset_iff.2 hφ_mem)
  -- Identify `I.card` with `∑ j ∈ range (h + 1), (S j).card` by double counting pairs `(r, j)`.
  have hI_card : I.card = ∑ j ∈ Finset.range (h + 1), (S j).card := by
    have h1 : I.card = ∑ r : {r // r ∈ S h}, (h - j₀ r.1 r.2 + 1) := by
      simp [I, Fintype.card_sigma, Fintype.card_fin]
    have h2 : ∑ r : {r // r ∈ S h}, (h - j₀ r.1 r.2 + 1) =
        ∑ r ∈ S h, (Finset.filter (fun j => r ∈ S j) (Finset.range (h + 1))).card := by
      rw [← Finset.sum_attach (S h)]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hfilt : (Finset.range (h + 1)).filter (fun j => r.1 ∈ S j) =
          Finset.Icc (j₀ r.1 r.2) h := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
        constructor
        · rintro ⟨hj, hrj⟩
          refine ⟨?_, by omega⟩
          by_contra hlt; push Not at hlt
          exact hj₀_min r.1 r.2 j hlt hrj
        · rintro ⟨hlo, hhi⟩
          have hr_mem : r.1 ∈ S (j₀ r.1 r.2) := by
            rw [show S (j₀ r.1 r.2) = (j₀ r.1 r.2 • A).image Nat.cast from
              (image_nsmul_natCast _).symm]
            exact Finset.mem_image.2 ⟨x₀ r.1 r.2, hx₀_mem r.1 r.2, hx₀_cast r.1 r.2⟩
          exact ⟨by omega, hS_mono hlo hr_mem⟩
      rw [hfilt, Nat.card_Icc]
      have := hj₀_le r.1 r.2
      omega
    have h3 : ∑ r ∈ S h, ((Finset.range (h + 1)).filter (fun j => r ∈ S j)).card =
        ∑ j ∈ Finset.range (h + 1), (S j).card := by
      simp only [Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj_le : j ≤ h := by simp only [Finset.mem_range] at hj; omega
      rw [← Finset.card_filter, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.2 (hS_mono hj_le)]
    rw [h1, h2, h3]
  exact hI_card ▸ hcard_le

private theorem normalized_nat_gap {A : Finset ℕ} {h k ℓ : ℕ} (hℓ : ℓ + 3 ≤ min h k)
    (hA : A.card = k) (h0 : 0 ∈ A) (hgcd : A.gcd id = 1) :
    (h • A).card ∉
      Set.Icc (h * k - h + 1 + ℓ * h + 1) (h * k - h + 1 + ℓ * h + (h - 2 - ℓ)) := by
  have hh3 : 3 ≤ h := by omega
  have hk3 : 3 ≤ k := by omega
  have hAne : A.Nonempty := Finset.card_pos.1 (by omega)
  let D := A.max' hAne
  have hD_mem : D ∈ A := A.max'_mem hAne
  have hD_ge : k - 1 ≤ D := by
    have hsub : A ⊆ Finset.Icc 0 D := fun a ha => Finset.mem_Icc.2 ⟨Nat.zero_le a, A.le_max' a ha⟩
    have hc := Finset.card_le_card hsub
    rw [Nat.card_Icc, hA] at hc
    omega
  have hD_pos : 0 < D := by omega
  have : NeZero D := ⟨hD_pos.ne'⟩
  -- Small-diameter case: `D ≤ k + ℓ - 1` puts `|hA|` strictly below the forbidden interval.
  by_cases hD_small : D ≤ k + ℓ - 1
  · have hsub : h • A ⊆ Finset.Icc 0 (h * D) := by
      intro x hx
      obtain ⟨f, rfl⟩ := Finset.mem_nsmul.1 hx
      refine Finset.mem_Icc.2 ⟨Nat.zero_le _, ?_⟩
      simpa only [List.length_ofFn, smul_eq_mul] using List.sum_le_length_nsmul _ D
        (List.forall_mem_ofFn_iff.2 fun i => A.le_max' _ (f i).property)
    have hcard : (h • A).card ≤ h * D + 1 := by
      calc (h • A).card ≤ (Finset.Icc 0 (h * D)).card := Finset.card_le_card hsub
        _ = h * D + 1 := by simp
    have hle : h * D + 1 ≤ h * k - h + 1 + ℓ * h := by
      have h1 : h * D ≤ h * (k + ℓ - 1) := Nat.mul_le_mul_left h hD_small
      have h2 : h * (k + ℓ - 1) = h * k - h + ℓ * h := by
        zify [show 1 ≤ k + ℓ by omega, show h ≤ h * k by nlinarith only [hk3]]; ring
      omega
    rintro ⟨hlo, _⟩
    omega
  -- Large-diameter case: `k + ℓ ≤ D`, apply Lev's modular fiber inequality in `ZMod D`.
  push Not at hD_small
  let B : Finset (ZMod D) := A.image (Nat.cast : ℕ → ZMod D)
  let S (j : ℕ) : Finset (ZMod D) := j • B
  have h0B : (0 : ZMod D) ∈ B := Finset.mem_image.2 ⟨0, h0, Nat.cast_zero⟩
  have hgen : AddSubgroup.closure (B : Set (ZMod D)) = ⊤ := zmod_closure_eq_top_of_gcd_one hgcd
  have hB_card : B.card = k - 1 := by
    have hBeq : B = (A.erase D).image (Nat.cast : ℕ → ZMod D) := by
      ext x
      simp only [B, Finset.mem_image, Finset.mem_erase]
      constructor
      · rintro ⟨a, ha, rfl⟩
        by_cases haD : a = D
        · subst haD
          exact ⟨0, ⟨hD_pos.ne, h0⟩, by simp⟩
        · exact ⟨a, ⟨haD, ha⟩, rfl⟩
      · rintro ⟨a, ⟨_, ha⟩, rfl⟩
        exact ⟨a, ha, rfl⟩
    have hinj : Set.InjOn (Nat.cast : ℕ → ZMod D) ((A.erase D) : Set ℕ) := by
      intro a ha b hb heq
      have ha_lt : a < D := lt_of_le_of_ne (A.le_max' a (Finset.mem_of_mem_erase ha))
        (Finset.ne_of_mem_erase ha)
      have hb_lt : b < D := lt_of_le_of_ne (A.le_max' b (Finset.mem_of_mem_erase hb))
        (Finset.ne_of_mem_erase hb)
      have hval := congrArg ZMod.val heq
      rwa [ZMod.val_natCast_of_lt ha_lt, ZMod.val_natCast_of_lt hb_lt] at hval
    rw [hBeq, Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem hD_mem, hA]
  have hS_mono : Monotone S := by
    intro i j hij
    induction hij with
    | refl => exact Finset.Subset.rfl
    | @step m _ ih =>
      intro x hx
      change x ∈ (m + 1) • B
      rw [succ_nsmul]
      simpa only [add_zero] using Finset.add_mem_add (ih hx) h0B
  have hlev : ∑ j ∈ Finset.range (h + 1), (S j).card ≤ (h • A).card :=
    sum_card_nsmul_zmod_le h0 hD_mem h
  have hS0 : (S 0).card = 1 := by simp [S]
  have hS1 : (S 1).card = k - 1 := by simpa [S] using hB_card
  have htarget_eq : h * k - h + 1 + ℓ * h + (h - 2 - ℓ) + 1 = h * (k + ℓ) - ℓ := by
    zify [show h ≤ h * k by nlinarith only [hk3], show 2 ≤ h by omega,
      show ℓ ≤ h - 2 by omega, show ℓ ≤ h * (k + ℓ) by nlinarith only [hh3, hk3]]
    ring
  suffices hge : h * (k + ℓ) - ℓ ≤ (h • A).card by
    rintro ⟨_, hhi⟩; omega
  let b := k - 1
  by_cases hD_mid : D ≤ 2 * b - 1
  · -- Pigeonhole: `2 • B = univ`, so `|S j| = D` for all `2 ≤ j ≤ h`.
    have hS2_univ : S 2 = Finset.univ := by
      ext g
      simp only [Finset.mem_univ, iff_true, S, two_nsmul]
      let B' : Finset (ZMod D) := B.image (fun y => g - y)
      have hB'_card : B'.card = b := by
        rw [Finset.card_image_of_injective _ (fun y₁ y₂ heq => by
          have : g - y₁ = g - y₂ := heq; exact sub_right_inj.1 this), hB_card]
      have hinter : (B ∩ B').Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty, ← Finset.disjoint_iff_inter_eq_empty] at hempty
        have hu := Finset.card_union_of_disjoint hempty
        have hle : (B ∪ B').card ≤ Fintype.card (ZMod D) := Finset.card_le_univ _
        rw [ZMod.card, hu, hB_card, hB'_card] at hle
        omega
      obtain ⟨x, hx⟩ := hinter
      simp only [B', Finset.mem_inter, Finset.mem_image] at hx
      obtain ⟨hxB, y, hyB, hgy⟩ := hx
      exact Finset.mem_add.2 ⟨x, hxB, y, hyB, by rw [← hgy]; abel⟩
    have hSj_eq : ∀ j, 2 ≤ j → (S j).card = D := by
      intro j hj
      have huniv : S j = Finset.univ :=
        Finset.Subset.antisymm (Finset.subset_univ _) (hS2_univ ▸ hS_mono hj)
      rw [huniv, Finset.card_univ, ZMod.card]
    have hsum_eq : ∑ j ∈ Finset.range (h + 1), (S j).card = k + (h - 1) * D := by
      have hsplit : Finset.range (h + 1) = {0, 1} ∪ Finset.Icc 2 h := by
        ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton, Finset.mem_Icc]; omega
      have hdisj : Disjoint ({0, 1} : Finset ℕ) (Finset.Icc 2 h) := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj1
        simp only [Finset.mem_Icc] at hj2
        omega
      rw [hsplit, Finset.sum_union hdisj, Finset.sum_pair (by decide), hS0, hS1]
      have htail : ∑ j ∈ Finset.Icc 2 h, (S j).card = (h - 1) * D := by
        calc ∑ j ∈ Finset.Icc 2 h, (S j).card
            = ∑ _j ∈ Finset.Icc 2 h, D := Finset.sum_congr rfl fun j hj =>
                hSj_eq j (Finset.mem_Icc.1 hj).1
          _ = (Finset.Icc 2 h).card * D := by simp
          _ = (h - 1) * D := by rw [Nat.card_Icc, show h + 1 - 2 = h - 1 by omega]
      rw [htail]; omega
    have hbound : h * (k + ℓ) - ℓ ≤ k + (h - 1) * D := by
      have h1 : (h - 1) * (k + ℓ) ≤ (h - 1) * D := Nat.mul_le_mul_left _ (by omega)
      zify [show ℓ ≤ h * (k + ℓ) by nlinarith only [hh3, hk3], show 1 ≤ h by omega] at h1 ⊢
      linarith
    exact hbound.trans (hsum_eq ▸ hlev)
  · -- Large diameter `2 * b ≤ D`: two applications of half-step expansion give
    -- `3 * b ≤ 2 * |S 2|` and `2 * b ≤ |S 3| ≤ |S j|` for `3 ≤ j ≤ h`.
    push Not at hD_mid
    have h2b_le_D : 2 * b ≤ D := by omega
    have hS2_ge : 3 * b ≤ 2 * (S 2).card := by
      by_cases hu : S 2 = Finset.univ
      · rw [hu, Finset.card_univ, ZMod.card]; omega
      · have hexp := two_mul_card_add_sub_ge h0B hgen ⟨0, h0B⟩ (by simpa [S, two_nsmul] using hu)
        rw [hB_card] at hexp
        have hle : b ≤ (S 2).card := by
          dsimp only [b]; rw [← hS1]; exact Finset.card_le_card (hS_mono (by decide : 1 ≤ 2))
        have hS2_eq : B + B = S 2 := by simp [S, two_nsmul]
        rw [hS2_eq] at hexp
        omega
    have hS3_ge : 2 * b ≤ (S 3).card := by
      by_cases hu : S 3 = Finset.univ
      · rw [hu, Finset.card_univ, ZMod.card]; omega
      · have hS2_ne : (S 2).Nonempty := ⟨0, hS_mono (by decide : 1 ≤ 2) (by simpa [S] using h0B)⟩
        have hS3_eq : S 2 + B = S 3 := by simp [S, succ_nsmul, add_comm]
        have hexp := two_mul_card_add_sub_ge h0B hgen hS2_ne (hS3_eq.symm ▸ hu)
        rw [hS3_eq, hB_card] at hexp
        have hle : (S 2).card ≤ (S 3).card := Finset.card_le_card (hS_mono (by decide : 2 ≤ 3))
        omega
    have hsum_ge : 2 + 5 * b + (h - 2) * (4 * b) ≤ 2 * ∑ j ∈ Finset.range (h + 1), (S j).card := by
      have hsplit : Finset.range (h + 1) = ({0, 1, 2} : Finset ℕ) ∪ Finset.Icc 3 h := by
        ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton, Finset.mem_Icc]; omega
      have hdisj : Disjoint ({0, 1, 2} : Finset ℕ) (Finset.Icc 3 h) := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj1
        simp only [Finset.mem_Icc] at hj2
        omega
      rw [hsplit, Finset.sum_union hdisj, Finset.sum_insert (by decide),
        Finset.sum_pair (by decide), hS0, hS1]
      have htail : (h - 2) * (2 * b) ≤ ∑ j ∈ Finset.Icc 3 h, (S j).card := by
        calc (h - 2) * (2 * b)
            = (Finset.Icc 3 h).card * (2 * b) := by
                rw [Nat.card_Icc, show h + 1 - 3 = h - 2 by omega]
          _ = ∑ _j ∈ Finset.Icc 3 h, (2 * b) := by simp
          _ ≤ ∑ j ∈ Finset.Icc 3 h, (S j).card :=
              Finset.sum_le_sum fun j hj =>
                hS3_ge.trans (Finset.card_le_card (hS_mono (Finset.mem_Icc.1 hj).1))
      have hmul4 : (h - 2) * (4 * b) = 2 * ((h - 2) * (2 * b)) := by ring
      change 2 + 5 * b + (h - 2) * (4 * b) ≤
        2 * (1 + (b + (S 2).card) + ∑ j ∈ Finset.Icc 3 h, (S j).card)
      omega
    have hfinal : 2 * (h * (k + ℓ) - ℓ) ≤ 2 + 5 * b + (h - 2) * (4 * b) := by
      have hkb : k = b + 1 := by omega
      zify [show ℓ ≤ h * (k + ℓ) by nlinarith only [hh3, hk3], show 2 ≤ h by omega]
      rw [hkb]; push_cast
      by_cases hcmp : b + 2 ≤ 2 * h
      · have h1 : (ℓ : ℤ) ≤ (b : ℤ) - 2 := by omega
        have h2 : (b : ℤ) + 2 ≤ 2 * (h : ℤ) := by omega
        have h3 : (3 : ℤ) ≤ (h : ℤ) := by omega
        nlinarith only [h1, h2, h3]
      · have h1 : (ℓ : ℤ) ≤ (h : ℤ) - 3 := by omega
        have h2 : 2 * (h : ℤ) - 1 ≤ (b : ℤ) := by omega
        have h3 : (3 : ℤ) ≤ (h : ℤ) := by omega
        nlinarith only [h1, h2, h3]
    have h2lev : 2 * (h * (k + ℓ) - ℓ) ≤ 2 * (h • A).card :=
      hfinal.trans (hsum_ge.trans (Nat.mul_le_mul_left 2 hlev))
    omega

end NormalizedNat

/-! ### Part 3: Reduction from torsion-free additive groups to normalized `ℕ` -/

section TorsionFreeReduction

private lemma base_repr_eq_zero {r : ℕ} {B : ℤ} (hB : 0 < B) :
    ∀ c : Fin r → ℤ, (∀ i, |c i| < B) → (∑ i : Fin r, c i * B ^ i.1) = 0 → ∀ i, c i = 0 := by
  induction r with
  | zero => intro _ _ _ i; exact Fin.elim0 i
  | succ r ih =>
    intro c hc hsum
    rw [Fin.sum_univ_succ] at hsum
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ'] at hsum
    have htail : ∑ i : Fin r, c i.succ * (B * B ^ i.1) =
        B * ∑ i : Fin r, c i.succ * B ^ i.1 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [htail] at hsum
    have hdvd : B ∣ c 0 := ⟨-(∑ i : Fin r, c i.succ * B ^ i.1), by linarith⟩
    have hc0 : c 0 = 0 := by
      obtain ⟨q, hq⟩ := hdvd
      have habs := hc 0
      rw [hq, abs_mul, abs_of_pos hB] at habs
      have hq0 : q = 0 := by
        by_contra hne
        have h1 : 1 ≤ |q| := Int.one_le_abs hne
        nlinarith
      rw [hq, hq0, mul_zero]
    rw [hc0, zero_add] at hsum
    have htail0 : ∑ i : Fin r, c i.succ * B ^ i.1 = 0 :=
      (mul_eq_zero.1 hsum).resolve_left hB.ne'
    have hsucc := ih (fun i => c i.succ) (fun i => hc i.succ) htail0
    intro i
    exact Fin.cases hc0 hsucc i

/-- Embed `h • A` and `A` into `ℤ` via a single additive homomorphism injective on both. -/
private lemma exists_int_model {G : Type*} [AddCommGroup G] [IsAddTorsionFree G] [DecidableEq G]
    (h : ℕ) (A : Finset G) :
    ∃ A' : Finset ℤ, A'.card = A.card ∧ (h • A').card = (h • A).card := by
  classical
  let : HasUniqueDiv G := IsAddTorsionFree.hasUniqueDiv
  let M := Submodule.span ℤ (A : Set G)
  obtain ⟨r, b⟩ := Module.basisOfFiniteTypeTorsionFree' (R := ℤ) (M := M)
  let Am : Finset M := A.subtype (· ∈ M)
  have hAm_map : Am.image M.subtype = A := by
    change Am.image (Function.Embedding.subtype _) = A
    rw [← Finset.map_eq_image]
    exact Finset.subtype_map_of_mem fun _ ha => Submodule.subset_span ha
  have hinjM : Function.Injective M.subtype := Subtype.val_injective
  have hAm_card : Am.card = A.card := by
    rw [← hAm_map, Finset.card_image_of_injective _ hinjM]
  have hhAm_card : (h • Am).card = (h • A).card := by
    rw [← hAm_map, ← Finset.image_nsmul, Finset.card_image_of_injective _ hinjM]
  -- Pick a base `B` larger than every coordinate difference in `h • Am`.
  let K : ℤ := ∑ x ∈ Am, ∑ i : Fin r, |b.repr x i|
  let B : ℤ := 2 * (h + 1 : ℤ) * K + 2
  have hK_nn : 0 ≤ K := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  let φ : M →+ ℤ :=
    { toFun := fun x => ∑ i : Fin r, b.repr x i * B ^ i.1
      map_zero' := by simp
      map_add' := fun x y => by
        simp only [map_add, Finsupp.add_apply, add_mul, Finset.sum_add_distrib] }
  have hcoord_le : ∀ x ∈ Am, ∀ i : Fin r, |b.repr x i| ≤ K := by
    intro x hx i
    calc |b.repr x i| ≤ ∑ j : Fin r, |b.repr x j| :=
          Finset.single_le_sum (f := fun j => |b.repr x j|) (fun _ _ => abs_nonneg _)
            (Finset.mem_univ i)
      _ ≤ K := Finset.single_le_sum (f := fun y => ∑ j : Fin r, |b.repr y j|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) hx
  have hcoord_nsmul : ∀ (m : ℕ) (x : M), x ∈ m • Am → ∀ i : Fin r, |b.repr x i| ≤ (m : ℤ) * K := by
    intro m x hx i
    induction m generalizing x with
    | zero =>
      rw [zero_nsmul, Finset.mem_zero] at hx
      subst hx; simp
    | succ m ih =>
      rw [succ_nsmul, Finset.mem_add] at hx
      obtain ⟨y, hy, a, ha, rfl⟩ := hx
      rw [map_add, Finsupp.add_apply]
      calc |b.repr y i + b.repr a i|
          ≤ |b.repr y i| + |b.repr a i| := abs_add_le _ _
        _ ≤ (m : ℤ) * K + K := add_le_add (ih y hy) (hcoord_le a ha i)
        _ = ((m + 1 : ℕ) : ℤ) * K := by push_cast; ring
  have hφ_inj_of_le : ∀ m ≤ h + 1, Set.InjOn φ ((m • Am : Finset M) : Set M) := by
    intro m hm x hx y hy heq
    have hx' : x ∈ m • Am := Finset.mem_coe.1 hx
    have hy' : y ∈ m • Am := Finset.mem_coe.1 hy
    have hdiff : φ (x - y) = 0 := by rw [map_sub, heq, sub_self]
    have hbd : ∀ i : Fin r, |b.repr (x - y) i| < B := by
      intro i
      rw [map_sub, Finsupp.sub_apply]
      have hx'' := hcoord_nsmul m x hx' i
      have hy'' := hcoord_nsmul m y hy' i
      have hm' : (m : ℤ) ≤ (h + 1 : ℤ) := by exact_mod_cast hm
      calc |b.repr x i - b.repr y i|
          ≤ |b.repr x i| + |b.repr y i| := abs_sub _ _
        _ ≤ (m : ℤ) * K + (m : ℤ) * K := add_le_add hx'' hy''
        _ ≤ 2 * (h + 1 : ℤ) * K := by nlinarith only [hm', hK_nn]
        _ < B := by dsimp only [B]; linarith
    have hall0 := base_repr_eq_zero hB_pos (fun i => b.repr (x - y) i) hbd hdiff
    have hrepr0 : b.repr (x - y) = 0 := Finsupp.ext hall0
    have hxy0 : x - y = 0 := b.repr.injective (by simpa using hrepr0)
    exact sub_eq_zero.1 hxy0
  refine ⟨Am.image φ, ?_, ?_⟩
  · have h1 := hφ_inj_of_le 1 (by omega)
    rw [one_nsmul] at h1
    rw [Finset.card_image_of_injOn h1, hAm_card]
  · rw [← Finset.image_nsmul, Finset.card_image_of_injOn (hφ_inj_of_le h (by omega)), hhAm_card]

/-- Reduce a finite set `A' ⊆ ℤ` of size `k ≥ 3` to a normalized `A₀ ⊆ ℕ` with `0 ∈ A₀` and
`A₀.gcd id = 1`. -/
private lemma exists_normalized_nat_model {h k : ℕ} (hk : 3 ≤ k) {A' : Finset ℤ}
    (hA' : A'.card = k) :
    ∃ A₀ : Finset ℕ, A₀.card = k ∧ 0 ∈ A₀ ∧ A₀.gcd id = 1 ∧ (h • A₀).card = (h • A').card := by
  have hne : A'.Nonempty := Finset.card_pos.1 (by omega)
  let m := A'.min' hne
  have hm_mem : m ∈ A' := A'.min'_mem hne
  let A₁ : Finset ℕ := A'.image (fun x => (x - m).toNat)
  have hshift_nonneg : ∀ x ∈ A', 0 ≤ x - m := fun x hx => sub_nonneg.2 (A'.min'_le x hx)
  -- `Nat.cast` followed by `+ m` recovers `A'` and `h • A'` injectively from `A₁`.
  have hA₁_img : A₁.image (fun n : ℕ => (n : ℤ) + m) = A' := by
    ext x
    simp only [A₁, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      rwa [Int.toNat_of_nonneg (hshift_nonneg y hy), sub_add_cancel]
    · intro hx
      exact ⟨(x - m).toNat, ⟨x, hx, rfl⟩,
        by rw [Int.toNat_of_nonneg (hshift_nonneg x hx), sub_add_cancel]⟩
  have hA₁_card : A₁.card = k := by
    have hinj : Function.Injective (fun n : ℕ => (n : ℤ) + m) :=
      fun _ _ hab => Int.ofNat.inj (add_right_cancel hab)
    rw [← hA', ← hA₁_img, Finset.card_image_of_injective _ hinj]
  have h0₁ : 0 ∈ A₁ := Finset.mem_image.2 ⟨m, hm_mem, by simp⟩
  have hhA₁_card : (h • A₁).card = (h • A').card := by
    have hshift : (h • A₁).image (fun n : ℕ => (n : ℤ) + (h : ℤ) * m) = h • A' := by
      have h1 : h • (A₁.image (Nat.cast : ℕ → ℤ)) = (h • A₁).image (Nat.cast : ℕ → ℤ) :=
        (Finset.image_nsmul (f := Nat.castAddMonoidHom ℤ) (s := A₁) (n := h)).symm
      have h2 : A' = ({m} : Finset ℤ) + A₁.image (Nat.cast : ℕ → ℤ) := by
        rw [← hA₁_img]
        ext x
        simp only [Finset.mem_image, Finset.mem_add, Finset.mem_singleton]
        constructor
        · rintro ⟨n, hn, rfl⟩; exact ⟨m, rfl, (n : ℤ), ⟨n, hn, rfl⟩, add_comm _ _⟩
        · rintro ⟨_, rfl, _, ⟨n, hn, rfl⟩, rfl⟩; exact ⟨n, hn, add_comm _ _⟩
      rw [h2, nsmul_add, Finset.nsmul_singleton, h1]
      ext x
      simp only [Finset.mem_image, Finset.mem_add, Finset.mem_singleton, nsmul_eq_mul]
      constructor
      · rintro ⟨n, hn, rfl⟩; exact ⟨(h : ℤ) * m, rfl, (n : ℤ), ⟨n, hn, rfl⟩, add_comm _ _⟩
      · rintro ⟨_, rfl, _, ⟨n, hn, rfl⟩, rfl⟩; exact ⟨n, hn, add_comm _ _⟩
    have hinj : Function.Injective (fun n : ℕ => (n : ℤ) + (h : ℤ) * m) :=
      fun _ _ hab => Int.ofNat.inj (add_right_cancel hab)
    rw [← hshift, Finset.card_image_of_injective _ hinj]
  -- Divide `A₁` by `g = A₁.gcd id > 0`.
  let g := A₁.gcd id
  have hg_pos : 0 < g := by
    by_contra hg0
    have hg_eq : g = 0 := by omega
    have hall0 : ∀ a ∈ A₁, a = 0 := fun a ha =>
      Nat.eq_zero_of_zero_dvd (hg_eq ▸ Finset.gcd_dvd ha)
    have hsub : A₁ ⊆ {0} := fun a ha => Finset.mem_singleton.2 (hall0 a ha)
    have hc := Finset.card_le_card hsub
    rw [hA₁_card, Finset.card_singleton] at hc
    omega
  let A₀ : Finset ℕ := A₁.image (· / g)
  let mulg : ℕ →+ ℕ :=
    { toFun := (g * ·)
      map_zero' := Nat.mul_zero g
      map_add' := Nat.mul_add g }
  have hmulg_inj : Function.Injective mulg := fun a b hab => Nat.eq_of_mul_eq_mul_left hg_pos hab
  have hA₀_map : A₀.image mulg = A₁ := by
    ext a
    simp only [A₀, mulg, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
      have hdvd : g ∣ b := Finset.gcd_dvd hb
      rwa [Nat.mul_div_cancel' hdvd]
    · intro ha
      have hdvd : g ∣ a := Finset.gcd_dvd ha
      exact ⟨a / g, ⟨a, ha, rfl⟩, Nat.mul_div_cancel' hdvd⟩
  have hA₀_card : A₀.card = k := by
    rwa [← hA₀_map, Finset.card_image_of_injective _ hmulg_inj] at hA₁_card
  have h0₀ : 0 ∈ A₀ := Finset.mem_image.2 ⟨0, h0₁, Nat.zero_div g⟩
  have hhA₀_card : (h • A₀).card = (h • A').card := by
    rw [← hhA₁_card, ← hA₀_map, ← Finset.image_nsmul (f := mulg),
      Finset.card_image_of_injective _ hmulg_inj]
  have hgcd₀ : A₀.gcd id = 1 := by
    have hdvd1 : g * A₀.gcd id ∣ g := by
      refine Finset.dvd_gcd fun a ha => ?_
      have hdvd_a : g ∣ a := Finset.gcd_dvd ha
      have ha_div : a / g ∈ A₀ := Finset.mem_image_of_mem _ ha
      have hdiv : A₀.gcd id ∣ a / g := Finset.gcd_dvd ha_div
      calc g * A₀.gcd id ∣ g * (a / g) := Nat.mul_dvd_mul_left g hdiv
        _ = a := Nat.mul_div_cancel' hdvd_a
    have hle1 : A₀.gcd id ∣ 1 := by
      have : g * A₀.gcd id ∣ g * 1 := by simpa using hdvd1
      exact (Nat.mul_dvd_mul_iff_left hg_pos).1 this
    exact Nat.dvd_one.1 hle1
  exact ⟨A₀, hA₀_card, h0₀, hgcd₀, hhA₀_card⟩

end TorsionFreeReduction

@[expose] public section

/-- **Rajagopal's family of missing sumset sizes.** Let $G$ be a torsion-free additive
commutative group and let $h$, $k$ and $\ell$ be natural numbers with $\ell + 3 \le \min(h, k)$.
For every $k$-element set $A \subseteq G$, the $h$-fold sumset $hA$ (the set of sums of $h$
elements of $A$) does not satisfy
$hk - h + 2 + \ell h \le |hA| \le hk - h + 1 + \ell h + (h - 2 - \ell)$.

Equivalently, writing $R_G(h, k)$ for the set of sizes $|hA|$ of $k$-element sets
$A \subseteq G$, $R_G(h, k)$ misses the interval
$[hk - h + 2 + \ell h, hk - h + 1 + \ell h + (h - 2 - \ell)]$ for each
$0 \le \ell \le \min(h, k) - 3$, stated here one $\ell$ at a time. The journal statement does
not name the group; torsion-freeness is the setting of Theorem 4 and Corollary 1, which this
generalizes ($\ell = 0$ is Theorem 4, here also for $k = 3$).

Source: Vincent Schinina, *On the Sumset of Sets of Size k*, INTEGERS 26 (2026),
Article A31, Theorem 6 (`integers-2026-A31-thm-6`, journal version; credited to Rajagopal,
Theorem 1.3). -/
public theorem card_nsmul_notMem_Icc_add_mul_of_isAddTorsionFree
    {G : Type*} [AddCommGroup G] [IsAddTorsionFree G] [DecidableEq G]
    (h k ℓ : ℕ) (hℓ : ℓ + 3 ≤ min h k) (A : Finset G) (hA : A.card = k) :
    (h • A).card ∉
      Set.Icc (h * k - h + 1 + ℓ * h + 1) (h * k - h + 1 + ℓ * h + (h - 2 - ℓ)) := by
  obtain ⟨A', hA'_card, hhA'_card⟩ := exists_int_model h A
  rw [hA] at hA'_card
  obtain ⟨A₀, hA₀_card, h0₀, hgcd₀, hhA₀_card⟩ :=
    exists_normalized_nat_model (h := h) (by omega : 3 ≤ k) hA'_card
  rw [← hhA'_card, ← hhA₀_card]
  exact normalized_nat_gap hℓ hA₀_card h0₀ hgcd₀

end

end MetaMathlibExt
