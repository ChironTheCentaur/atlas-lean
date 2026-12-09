/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib

/-!
# Browning's class-two toolkit for limits of commuting probabilities

Preparatory lemmas from T. Browning, *Limit points of commuting probabilities of finite groups*
(arXiv:2201.09402), §2–§3, for the closedness of the set of commuting probabilities.
Throughout, `K` is a group whose derived subgroup is central (`commutator K ≤ center K`), as
produced by Neumann's theorem (`MathlibExt.GroupTheory.NeumannCommProb.neumann`).

* `commProb_quotient_div_card_le` (Prop. 2.1(2)): `cp(G ⧸ N) / |N| ≤ cp(G)`, from Mathlib's
  `Subgroup.commProb_quotient_le`.
* `commutatorElement_mul_left`, `commutatorElement_mul_right`, `commHomLeft`, `commHomRight`
  (Lemma 2.3): when `K' ≤ Z(K)` the commutator map is bimultiplicative.
* `commutator_le_center_of_le_centralizer`: the class-two conclusion of Neumann's theorem,
  `⁅H, H⁆ ≤ centralizer H`, gives `commutator H ≤ center H` for the group `↥H`.
* `zbar` (Browning's `Z̄(K/H)`): the elements `k` with `⁅k, l⁆ ∈ H` for all `l`, for central
  `H`. Lemma 3.1: `zbar_commutator`, `zbar_mono`, `zbar_inf`.
* `exists_least_boundedZbar` (Lemma 3.2): for a family of groups `K i` whose derived subgroups
  are identified with (lie in the central image of) one finite group `A`, the subgroups `H ≤ A`
  for which `[K i : Z̄(K i / H)]` is bounded in `i` form a filter (`top_mem_boundedZbar`,
  `inf_mem_boundedZbar`, `mem_boundedZbar_of_le`) with a least element `H₀`.
-/

@[expose] public section

open Subgroup
open scoped commutatorElement

namespace MathlibExt.GroupTheory.BrowningCommProb

section Quotient

variable {G : Type*} [Group G] [Finite G]

/-- **Browning, Proposition 2.1(2)**: `cp(G ⧸ N) / |N| ≤ cp(G)` for a normal subgroup `N`. -/
theorem commProb_quotient_div_card_le (N : Subgroup G) [N.Normal] :
    commProb (G ⧸ N) / Nat.card N ≤ commProb G := by
  have hpos : (0 : ℚ) < Nat.card N := Nat.cast_pos.mpr Nat.card_pos
  rw [div_le_iff₀ hpos]
  exact N.commProb_quotient_le

end Quotient

section Bimultiplicative

variable {K : Type*} [Group K]

/-- General identity behind Lemma 2.3, valid in any group. -/
theorem commutatorElement_mul_left_conj (k₁ k₂ l : K) :
    ⁅k₁ * k₂, l⁆ = k₁ * ⁅k₂, l⁆ * k₁⁻¹ * ⁅k₁, l⁆ := by
  simp only [commutatorElement_def]; group

/-- General identity behind Lemma 2.3, valid in any group. -/
theorem commutatorElement_mul_right_conj (k l₁ l₂ : K) :
    ⁅k, l₁ * l₂⁆ = ⁅k, l₁⁆ * (l₁ * ⁅k, l₂⁆ * l₁⁻¹) := by
  simp only [commutatorElement_def]; group

theorem commutatorElement_mem_center (hK : commutator K ≤ center K) (k l : K) :
    ⁅k, l⁆ ∈ center K :=
  hK (by rw [commutator_def]; exact commutator_mem_commutator (mem_top k) (mem_top l))

theorem conj_commutatorElement (hK : commutator K ≤ center K) (g k l : K) :
    g * ⁅k, l⁆ * g⁻¹ = ⁅k, l⁆ := by
  rw [(mem_center_iff.mp (commutatorElement_mem_center hK k l) g), mul_inv_cancel_right]

/-- **Browning, Lemma 2.3** (left variable): if `K' ≤ Z(K)` then `⁅k₁ k₂, l⁆ = ⁅k₁, l⁆ ⁅k₂, l⁆`. -/
theorem commutatorElement_mul_left (hK : commutator K ≤ center K) (k₁ k₂ l : K) :
    ⁅k₁ * k₂, l⁆ = ⁅k₁, l⁆ * ⁅k₂, l⁆ := by
  rw [commutatorElement_mul_left_conj, conj_commutatorElement hK]
  exact (mem_center_iff.mp (commutatorElement_mem_center hK k₁ l) _)

/-- **Browning, Lemma 2.3** (right variable): if `K' ≤ Z(K)` then `⁅k, l₁ l₂⁆ = ⁅k, l₁⁆ ⁅k, l₂⁆`. -/
theorem commutatorElement_mul_right (hK : commutator K ≤ center K) (k l₁ l₂ : K) :
    ⁅k, l₁ * l₂⁆ = ⁅k, l₁⁆ * ⁅k, l₂⁆ := by
  rw [commutatorElement_mul_right_conj, conj_commutatorElement hK]

/-- `k ↦ ⁅k, l⁆` as a homomorphism, when `K' ≤ Z(K)`. -/
def commHomLeft (hK : commutator K ≤ center K) (l : K) : K →* K :=
  MonoidHom.mk' (fun k => ⁅k, l⁆) (fun k₁ k₂ => commutatorElement_mul_left hK k₁ k₂ l)

/-- `l ↦ ⁅k, l⁆` as a homomorphism, when `K' ≤ Z(K)`. -/
def commHomRight (hK : commutator K ≤ center K) (k : K) : K →* K :=
  MonoidHom.mk' (fun l => ⁅k, l⁆) (fun l₁ l₂ => commutatorElement_mul_right hK k l₁ l₂)

@[simp] theorem commHomLeft_apply (hK : commutator K ≤ center K) (l k : K) :
    commHomLeft hK l k = ⁅k, l⁆ := rfl

@[simp] theorem commHomRight_apply (hK : commutator K ≤ center K) (k l : K) :
    commHomRight hK k l = ⁅k, l⁆ := rfl

theorem commutatorElement_inv_left_of_central (hK : commutator K ≤ center K) (k l : K) :
    ⁅k⁻¹, l⁆ = ⁅k, l⁆⁻¹ :=
  map_inv (commHomLeft hK l) k

theorem commutatorElement_inv_right_of_central (hK : commutator K ≤ center K) (k l : K) :
    ⁅k, l⁻¹⁆ = ⁅k, l⁆⁻¹ :=
  map_inv (commHomRight hK k) l

/-- Neumann's class-two conclusion `⁅H, H⁆ ≤ centralizer H` (for a subgroup `H` of `G`) says
that the group `↥H` has central derived subgroup. -/
theorem commutator_le_center_of_le_centralizer {G : Type*} [Group G] {H : Subgroup G}
    (hH : ⁅H, H⁆ ≤ centralizer (H : Set G)) : commutator H ≤ center H := by
  rw [commutator_def, commutator_le]
  intro a _ b _
  rw [mem_center_iff]
  intro c
  have hm : (⁅(a : G), (b : G)⁆ : G) ∈ centralizer (H : Set G) :=
    hH (commutator_mem_commutator a.2 b.2)
  apply Subtype.ext
  have := mem_centralizer_iff.mp hm c c.2
  simpa [commutatorElement_def] using this

end Bimultiplicative

section Zbar

variable {K : Type*} [Group K]

/-- Browning's `Z̄(K/H)` for a central subgroup `H`: the `k` with `⁅k, l⁆ ∈ H` for every `l`
(the preimage of the centre of `K ⧸ H`, Mathlib's `upperCentralSeriesStep`). -/
def zbar (H : Subgroup K) (hH : H ≤ center K) : Subgroup K :=
  haveI := normal_of_le_center hH
  upperCentralSeriesStep H

theorem mem_zbar {H : Subgroup K} (hH : H ≤ center K) {k : K} :
    k ∈ zbar H hH ↔ ∀ l, ⁅k, l⁆ ∈ H :=
  Iff.rfl

/-- **Browning, Lemma 3.1(1)**: `Z̄(K/K') = K`. -/
theorem zbar_commutator (hK : commutator K ≤ center K) : zbar (commutator K) hK = ⊤ := by
  ext k
  simp only [mem_zbar, mem_top, iff_true]
  intro l
  rw [commutator_def]
  exact commutator_mem_commutator (mem_top k) (mem_top l)

/-- **Browning, Lemma 3.1(3)**: `Z̄(K/H)` is monotone in `H`. -/
theorem zbar_mono {H₁ H₂ : Subgroup K} (h₁ : H₁ ≤ center K) (h₂ : H₂ ≤ center K)
    (hle : H₁ ≤ H₂) : zbar H₁ h₁ ≤ zbar H₂ h₂ :=
  fun _ hk l => hle ((mem_zbar h₁).mp hk l)

/-- **Browning, Lemma 3.1(2)**: `Z̄(K/(H₁ ∩ H₂)) = Z̄(K/H₁) ∩ Z̄(K/H₂)`. -/
theorem zbar_inf {H₁ H₂ : Subgroup K} (h₁ : H₁ ≤ center K) (h₂ : H₂ ≤ center K) :
    zbar (H₁ ⊓ H₂) (inf_le_left.trans h₁) = zbar H₁ h₁ ⊓ zbar H₂ h₂ := by
  ext k
  simp only [mem_inf, mem_zbar]
  exact ⟨fun h => ⟨fun l => (h l).1, fun l => (h l).2⟩, fun h l => ⟨h.1 l, h.2 l⟩⟩

/-- The index of `Z̄` of an intersection is at most the product of the indices. -/
theorem index_zbar_inf_le {H₁ H₂ : Subgroup K} (h₁ : H₁ ≤ center K) (h₂ : H₂ ≤ center K) :
    (zbar (H₁ ⊓ H₂) (inf_le_left.trans h₁)).index ≤ (zbar H₁ h₁).index * (zbar H₂ h₂).index := by
  rw [zbar_inf h₁ h₂]
  exact index_inf_le

end Zbar

section Filter

/-! ### Lemma 3.2: the filter of subgroups with bounded `[K i : Z̄(K i / H)]`

The derived subgroups of the `K i` are identified with one fixed finite group `A` through
homomorphisms `e i : A →* K i` whose image is central and contains `commutator (K i)`. -/

variable {A : Type*} [Group A] {ι : Type*} {K : ι → Type*} [∀ i, Group (K i)]
  (e : ∀ i, A →* K i)

theorem map_le_center (hcen : ∀ i, (e i).range ≤ center (K i)) (i : ι) (H : Subgroup A) :
    H.map (e i) ≤ center (K i) :=
  (map_le_range (e i) H).trans (hcen i)

/-- `[K i : Z̄(K i / e_i(H))]`. -/
noncomputable def zbarIndex (hcen : ∀ i, (e i).range ≤ center (K i)) (i : ι) (H : Subgroup A) : ℕ :=
  (zbar (H.map (e i)) (map_le_center e hcen i H)).index

/-- Browning's `F`: the subgroups `H ≤ A` with `[K i : Z̄(K i / H)]` bounded in `i`. -/
def boundedZbar (hcen : ∀ i, (e i).range ≤ center (K i)) : Set (Subgroup A) :=
  {H | BddAbove (Set.range fun i => zbarIndex e hcen i H)}

theorem top_mem_boundedZbar (hcen : ∀ i, (e i).range ≤ center (K i))
    (hcomm : ∀ i, commutator (K i) ≤ (e i).range) :
    ⊤ ∈ boundedZbar e hcen := by
  refine ⟨1, ?_⟩
  rintro _ ⟨i, rfl⟩
  have htop : zbar ((⊤ : Subgroup A).map (e i)) (map_le_center e hcen i ⊤) = ⊤ := by
    rw [eq_top_iff, ← zbar_commutator ((hcomm i).trans (hcen i))]
    apply zbar_mono
    rw [← MonoidHom.range_eq_map]
    exact hcomm i
  simp [zbarIndex, htop]

theorem inf_mem_boundedZbar (hcen : ∀ i, (e i).range ≤ center (K i)) {H₁ H₂ : Subgroup A}
    (h₁ : H₁ ∈ boundedZbar e hcen)
    (h₂ : H₂ ∈ boundedZbar e hcen) (hinj : ∀ i, Function.Injective (e i)) :
    H₁ ⊓ H₂ ∈ boundedZbar e hcen := by
  obtain ⟨B₁, hB₁⟩ := h₁
  obtain ⟨B₂, hB₂⟩ := h₂
  refine ⟨B₁ * B₂, ?_⟩
  rintro _ ⟨i, rfl⟩
  have hmap : (H₁ ⊓ H₂).map (e i) = H₁.map (e i) ⊓ H₂.map (e i) :=
    map_inf_eq _ _ _ (hinj i)
  have heq : zbarIndex e hcen i (H₁ ⊓ H₂) =
      (zbar (H₁.map (e i) ⊓ H₂.map (e i))
        (inf_le_left.trans (map_le_center e hcen i H₁))).index := by
    simp only [zbarIndex, hmap]
  change zbarIndex e hcen i (H₁ ⊓ H₂) ≤ B₁ * B₂
  rw [heq]
  calc _ ≤ zbarIndex e hcen i H₁ * zbarIndex e hcen i H₂ :=
        index_zbar_inf_le (map_le_center e hcen i H₁) (map_le_center e hcen i H₂)
    _ ≤ B₁ * B₂ := Nat.mul_le_mul (hB₁ ⟨i, rfl⟩) (hB₂ ⟨i, rfl⟩)

theorem mem_boundedZbar_of_le [∀ i, Finite (K i)] (hcen : ∀ i, (e i).range ≤ center (K i))
    {H₁ H₂ : Subgroup A} (hle : H₁ ≤ H₂)
    (h₁ : H₁ ∈ boundedZbar e hcen) : H₂ ∈ boundedZbar e hcen := by
  obtain ⟨B, hB⟩ := h₁
  refine ⟨B, ?_⟩
  rintro _ ⟨i, rfl⟩
  refine le_trans ?_ (hB ⟨i, rfl⟩)
  exact index_antitone (zbar_mono _ _ (map_mono hle))

/-- **Browning, Lemma 3.2**: the filter `boundedZbar` has a least element `H₀`. -/
theorem exists_least_boundedZbar [Finite A] (hcen : ∀ i, (e i).range ≤ center (K i))
    (hcomm : ∀ i, commutator (K i) ≤ (e i).range)
    (hinj : ∀ i, Function.Injective (e i)) :
    ∃ H₀ ∈ boundedZbar e hcen, ∀ H ∈ boundedZbar e hcen, H₀ ≤ H := by
  classical
  have hne : (boundedZbar e hcen).Nonempty := ⟨⊤, top_mem_boundedZbar e hcen hcomm⟩
  obtain ⟨H₀, hH₀, hmin⟩ :=
    (boundedZbar e hcen).exists_min_image (fun H => Nat.card H) (Set.toFinite _) hne
  refine ⟨H₀, hH₀, fun H hH => ?_⟩
  have hinf := inf_mem_boundedZbar e hcen hH₀ hH hinj
  have heq : H₀ ⊓ H = H₀ := eq_of_le_of_card_ge inf_le_left (hmin _ hinf)
  rw [← heq]
  exact inf_le_right

end Filter

end MathlibExt.GroupTheory.BrowningCommProb
