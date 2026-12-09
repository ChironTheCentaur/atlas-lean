/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.BrowningCommProb

/-!
# Browning's equidistribution lemma (Lemma 3.3)

From T. Browning, *Limit points of commuting probabilities of finite groups*
(arXiv:2201.09402), §3. Setting of `BrowningCommProb` Lemma 3.2: a finite group `K` with an
homomorphism `e : A →* K` from a fixed group `A` (Browning's `K'`) onto a central subgroup
containing `commutator K` (injectivity is not needed here), and homomorphisms `φ ψ : K →* A`.

For `a : A` let `solCount e φ ψ a` be the number of pairs `(k, l)` with
`e (φ k) * ⁅k, l⁆ * e (ψ l) = e a`. Browning's Lemma 3.3 says that, along a sequence of such
groups in which every `[K : Z̄(K / e H)]` is bounded or tends to infinity, the proportions
`solCount a / |K|²` become equidistributed on the cosets of the least subgroup `H₀` of
Lemma 3.2.

The paper proves this with characters of `K'`. We avoid characters and count fibres instead:

* `solCount_le` (finite, quantitative): for any `a h : A`,
  `solCount a ≤ solCount (a * h) + |K| * ∑_{M ≤ A, h ∉ M} |Z̄(K / e M)|`.
  For fixed `k`, `l ↦ ⁅k, l⁆ * e (ψ l)` is a homomorphism `theta`; when `e h` is in its range
  the fibres over `a` and `a * h` are in bijection, and the `k` for which `range (theta k)`
  lies in `e M` form at most one coset of `Z̄(K / e M)`.
* `abs_solCount_sub_div_le`: the normalised form
  `|solCount a - solCount (a h)| / |K|² ≤ ∑_{M ≤ A, h ∉ M} 1 / [K : Z̄(K / e M)]`.
* `tendsto_solCount_sub` (**Lemma 3.3**): for a family `K i` along a filter in which each
  `H ≤ A` is in Browning's filter `boundedZbar` or has `[K i : Z̄(K i / e H)] → ∞`, and for
  `h` lying in every member of `boundedZbar` (that is, `h ∈ H₀`),
  `(solCount_i a - solCount_i (a h)) / |K i|² → 0`, for any choice of `φ_i, ψ_i`. Averaging
  over `h ∈ H₀` gives the paper's form `f_i(a) - avg_{a H₀} f_i → 0`.
-/

@[expose] public section

open Subgroup Filter Topology
open scoped commutatorElement

namespace MathlibExt.GroupTheory.BrowningCommProb

section Single

variable {K : Type*} [Group K] {A : Type*} [Group A] (e : A →* K)
  (hcen : e.range ≤ center K) (hcomm : commutator K ≤ e.range)

include hcen in
theorem map_mem_center (a : A) : e a ∈ center K :=
  hcen ⟨a, rfl⟩

include hcomm in
theorem commutatorElement_mem_range (k l : K) : ⁅k, l⁆ ∈ e.range :=
  hcomm (by rw [commutator_def]; exact commutator_mem_commutator (mem_top k) (mem_top l))

/-- For fixed `k`, the homomorphism `l ↦ ⁅k, l⁆ * e (ψ l)`. -/
def theta (hcen : e.range ≤ center K) (hcomm : commutator K ≤ e.range) (ψ : K →* A)
    (k : K) : K →* K :=
  MonoidHom.mk' (fun l => ⁅k, l⁆ * e (ψ l)) (by
    intro l₁ l₂
    have hK := hcomm.trans hcen
    rw [commutatorElement_mul_right hK, map_mul, map_mul]
    have hc := mem_center_iff.mp (map_mem_center e hcen (ψ l₁)) ⁅k, l₂⁆
    rw [mul_assoc, mul_assoc, ← mul_assoc ⁅k, l₂⁆, hc, mul_assoc])

@[simp] theorem theta_apply (ψ : K →* A) (k l : K) :
    theta e hcen hcomm ψ k l = ⁅k, l⁆ * e (ψ l) := rfl

theorem theta_mem_range (ψ : K →* A) (k l : K) : theta e hcen hcomm ψ k l ∈ e.range :=
  mul_mem (commutatorElement_mem_range e hcomm k l) ⟨ψ l, rfl⟩

/-- The number of `l` with `e (φ k) * theta k l = e a`. -/
noncomputable def fibreCount (φ ψ : K →* A) (k : K) (a : A) : ℕ :=
  Nat.card {l : K // e (φ k) * theta e hcen hcomm ψ k l = e a}

/-- Browning's count `#{(k, l) : e (φ k) * ⁅k, l⁆ * e (ψ l) = e a}`. -/
noncomputable def solCount (φ ψ : K →* A) (a : A) : ℕ :=
  Nat.card {p : K × K // e (φ p.1) * ⁅p.1, p.2⁆ * e (ψ p.2) = e a}

theorem solCount_eq_sum [Fintype K] (φ ψ : K →* A) (a : A) :
    solCount e φ ψ a = ∑ k, fibreCount e hcen hcomm φ ψ k a := by
  have h := Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype
    (fun k l => e (φ k) * theta e hcen hcomm ψ k l = e a))
  rw [Nat.card_sigma] at h
  unfold fibreCount
  rw [solCount, ← h]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun p => by simp [mul_assoc])

/-- Fibres over `a` and `a * h` are in bijection when `e h` is in the range of `theta k`. -/
theorem fibreCount_mul_of_mem (φ ψ : K →* A) (k : K) (a h : A)
    (hh : e h ∈ (theta e hcen hcomm ψ k).range) :
    fibreCount e hcen hcomm φ ψ k a = fibreCount e hcen hcomm φ ψ k (a * h) := by
  obtain ⟨l₀, hl₀⟩ := hh
  refine Nat.card_congr (Equiv.subtypeEquiv (Equiv.mulRight l₀) ?_)
  intro l
  simp only [Equiv.coe_mulRight, map_mul, hl₀]
  rw [← mul_assoc]
  exact mul_left_inj _ |>.symm

theorem fibreCount_le [Finite K] (φ ψ : K →* A) (k : K) (a : A) :
    fibreCount e hcen hcomm φ ψ k a ≤ Nat.card K :=
  Finite.card_subtype_le _

/-- The `k` whose `theta k` lands in `e M`. -/
def thetaIn (ψ : K →* A) (M : Subgroup A) : Set K :=
  {k | ∀ l, theta e hcen hcomm ψ k l ∈ M.map e}

theorem inv_mul_mem_zbar (ψ : K →* A) (M : Subgroup A) {k₀ k : K}
    (h₀ : k₀ ∈ thetaIn e hcen hcomm ψ M) (h : k ∈ thetaIn e hcen hcomm ψ M) :
    k₀⁻¹ * k ∈ zbar (M.map e) ((map_le_range e M).trans hcen) := by
  have hK := hcomm.trans hcen
  rw [mem_zbar]
  intro l
  have key : ⁅k₀⁻¹ * k, l⁆ = (theta e hcen hcomm ψ k₀ l)⁻¹ * theta e hcen hcomm ψ k l := by
    rw [commutatorElement_mul_left hK, commutatorElement_inv_left_of_central hK]
    simp only [theta_apply, mul_inv_rev]
    have hc := mem_center_iff.mp (map_mem_center e hcen (ψ l))
    simp only [mul_assoc]
    rw [hc ⁅k, l⁆, ← mul_assoc ⁅k₀, l⁆⁻¹, hc ⁅k₀, l⁆⁻¹, mul_assoc, inv_mul_cancel_left]
  rw [key]
  exact mul_mem (inv_mem (h₀ l)) (h l)

theorem card_thetaIn_le [Finite K] (ψ : K →* A) (M : Subgroup A) :
    Nat.card (thetaIn e hcen hcomm ψ M) ≤
      Nat.card (zbar (M.map e) ((map_le_range e M).trans hcen)) := by
  rcases (thetaIn e hcen hcomm ψ M).eq_empty_or_nonempty with hE | ⟨k₀, h₀⟩
  · simp [hE]
  · refine Nat.card_le_card_of_injective
      (fun k => ⟨k₀⁻¹ * k.1, inv_mul_mem_zbar e hcen hcomm ψ M h₀ k.2⟩) ?_
    intro x y hxy
    exact Subtype.ext (mul_left_cancel (congrArg Subtype.val hxy))

/-- A `k` with `e h ∉ range (theta k)` lies in `thetaIn M` for some `M` with `h ∉ M`. -/
theorem exists_thetaIn_of_not_mem (ψ : K →* A) (k : K) (h : A)
    (hh : e h ∉ (theta e hcen hcomm ψ k).range) :
    ∃ M : Subgroup A, h ∉ M ∧ k ∈ thetaIn e hcen hcomm ψ M := by
  refine ⟨(theta e hcen hcomm ψ k).range.comap e, hh, fun l => ?_⟩
  obtain ⟨b, hb⟩ := theta_mem_range e hcen hcomm ψ k l
  exact ⟨b, by simp [hb], hb⟩

theorem finite_subgroup [Finite A] : Finite (Subgroup A) :=
  Finite.of_injective (fun H : Subgroup A => (H : Set A)) SetLike.coe_injective

/-- The finset of subgroups `M ≤ A` with `h ∉ M`. -/
noncomputable def avoiding [Finite A] (h : A) : Finset (Subgroup A) :=
  have := finite_subgroup (A := A)
  (Set.toFinite {M : Subgroup A | h ∉ M}).toFinset

theorem mem_avoiding [Finite A] {h : A} {M : Subgroup A} : M ∈ avoiding h ↔ h ∉ M := by
  simp [avoiding]

include hcomm in
/-- **Fibre-counting form of Browning's Lemma 3.3** (one group, quantitative). -/
theorem solCount_le [Finite K] [Finite A] (φ ψ : K →* A) (a h : A) :
    solCount e φ ψ a ≤ solCount e φ ψ (a * h) + Nat.card K *
      ∑ M ∈ avoiding h, Nat.card (zbar (M.map e) ((map_le_range e M).trans hcen)) := by
  classical
  let _ := Fintype.ofFinite K
  set bad : Finset K := Finset.univ.filter fun k => e h ∉ (theta e hcen hcomm ψ k).range
  have hpt : ∀ k, fibreCount e hcen hcomm φ ψ k a ≤ fibreCount e hcen hcomm φ ψ k (a * h) +
      if k ∈ bad then Nat.card K else 0 := by
    intro k
    by_cases hk : k ∈ bad
    · simp only [hk, ite_true]
      exact (fibreCount_le e hcen hcomm φ ψ k a).trans (Nat.le_add_left _ _)
    · have hmem : e h ∈ (theta e hcen hcomm ψ k).range := by
        simpa [bad] using hk
      rw [show (if k ∈ bad then Nat.card K else 0) = 0 by simp [hk], add_zero,
        fibreCount_mul_of_mem e hcen hcomm φ ψ k a h hmem]
  have hbad : bad.card ≤
      ∑ M ∈ avoiding h, Nat.card (zbar (M.map e) ((map_le_range e M).trans hcen)) := by
    have hsub : bad ⊆ (avoiding h).biUnion
        (fun M => Finset.univ.filter fun k => k ∈ thetaIn e hcen hcomm ψ M) := by
      intro k hk
      have hk' : e h ∉ (theta e hcen hcomm ψ k).range := by simpa [bad] using hk
      obtain ⟨M, hM, hkM⟩ := exists_thetaIn_of_not_mem e hcen hcomm ψ k h hk'
      exact Finset.mem_biUnion.mpr ⟨M, mem_avoiding.mpr hM, by simpa using hkM⟩
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
    refine Finset.sum_le_sum fun M _ => ?_
    refine le_trans (le_of_eq ?_) (card_thetaIn_le e hcen hcomm ψ M)
    rw [← Nat.card_eq_finsetCard]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun k => by simp)
  rw [solCount_eq_sum e hcen hcomm, solCount_eq_sum e hcen hcomm]
  calc ∑ k, fibreCount e hcen hcomm φ ψ k a
      ≤ ∑ k, (fibreCount e hcen hcomm φ ψ k (a * h) + if k ∈ bad then Nat.card K else 0) :=
        Finset.sum_le_sum fun k _ => hpt k
    _ = ∑ k, fibreCount e hcen hcomm φ ψ k (a * h) + Nat.card K * bad.card := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
          Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left _ hbad) _

theorem card_zbar_div_card [Finite K] (M : Subgroup A) :
    (Nat.card (zbar (M.map e) ((map_le_range e M).trans hcen)) : ℝ) / Nat.card K =
      1 / (zbar (M.map e) ((map_le_range e M).trans hcen)).index := by
  have hK : (0 : ℝ) < Nat.card K := Nat.cast_pos.mpr Nat.card_pos
  have hi : (0 : ℝ) < (zbar (M.map e) ((map_le_range e M).trans hcen)).index :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (index_ne_zero_of_finite))
  rw [div_eq_div_iff hK.ne' hi.ne', one_mul, ← Nat.cast_mul,
    card_mul_index]

include hcomm in
/-- Normalised one-sided bound: `(N a - N (a h)) / |K|² ≤ ∑_{h ∉ M} 1 / [K : Z̄(K / e M)]`. -/
theorem solCount_sub_div_le [Finite K] [Finite A] (φ ψ : K →* A) (a h : A) :
    ((solCount e φ ψ a : ℝ) - solCount e φ ψ (a * h)) / (Nat.card K : ℝ) ^ 2 ≤
      ∑ M ∈ avoiding h, 1 / ((zbar (M.map e) ((map_le_range e M).trans hcen)).index : ℝ) := by
  have hK : (0 : ℝ) < Nat.card K := Nat.cast_pos.mpr Nat.card_pos
  have h1 := solCount_le e hcen hcomm φ ψ a h
  have h2 : (solCount e φ ψ a : ℝ) ≤ solCount e φ ψ (a * h) + Nat.card K *
      ∑ M ∈ avoiding h, (Nat.card (zbar (M.map e) ((map_le_range e M).trans hcen)) : ℝ) := by
    exact_mod_cast h1
  have hS : ∑ M ∈ avoiding h,
      1 / ((zbar (M.map e) ((map_le_range e M).trans hcen)).index : ℝ) =
      (∑ M ∈ avoiding h,
        (Nat.card (zbar (M.map e) ((map_le_range e M).trans hcen)) : ℝ)) / Nat.card K := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun M _ => (card_zbar_div_card e hcen M).symm
  rw [hS, div_le_div_iff₀ (by positivity) hK]
  have h3 := mul_le_mul_of_nonneg_right (sub_le_iff_le_add'.mpr h2) hK.le
  nlinarith

include hcomm in
/-- Two-sided normalised bound (**Lemma 3.3, finite form**). -/
theorem abs_solCount_sub_div_le [Finite K] [Finite A] (φ ψ : K →* A) (a h : A) :
    |((solCount e φ ψ a : ℝ) - solCount e φ ψ (a * h)) / (Nat.card K : ℝ) ^ 2| ≤
      ∑ M ∈ avoiding h, 1 / ((zbar (M.map e) ((map_le_range e M).trans hcen)).index : ℝ) := by
  have hav : avoiding h⁻¹ = avoiding h := by
    ext M; simp [mem_avoiding, inv_mem_iff]
  have h1 := solCount_sub_div_le e hcen hcomm φ ψ a h
  have h2 := solCount_sub_div_le e hcen hcomm φ ψ (a * h) h⁻¹
  rw [mul_inv_cancel_right, hav] at h2
  rw [abs_le]
  constructor
  · rw [neg_le, ← neg_div, neg_sub]; exact h2
  · exact h1

end Single

section Family

/-! ### Lemma 3.3 along a family

The setting of Lemma 3.2 (`exists_least_boundedZbar`): groups `K i`, a fixed finite `A`, and
`e i : A →* K i` with central range containing `commutator (K i)`. -/

variable {A : Type*} [Group A] [Finite A] {ι : Type*} {K : ι → Type*} [∀ i, Group (K i)]
  [∀ i, Finite (K i)] (e : ∀ i, A →* K i) (hcen : ∀ i, (e i).range ≤ center (K i))
  (hcomm : ∀ i, commutator (K i) ≤ (e i).range)

include hcomm in
/-- **Browning, Lemma 3.3.** Suppose every `H ≤ A` either lies in Browning's filter
`boundedZbar` or has `[K i : Z̄(K i / e_i H)] → ∞` along `L`. If `h` lies in every member of
`boundedZbar` (`h ∈ H₀`, the least element of Lemma 3.2), then for any homomorphisms
`φ i, ψ i : K i →* A` and any `a`, `(solCount_i a - solCount_i (a h)) / |K i|² → 0`. -/
theorem tendsto_solCount_sub (L : Filter ι)
    (hdich : ∀ H : Subgroup A, H ∈ boundedZbar e hcen ∨
      Tendsto (fun i => zbarIndex e hcen i H) L atTop)
    {h : A} (hh : ∀ H ∈ boundedZbar e hcen, h ∈ H)
    (φ ψ : ∀ i, K i →* A) (a : A) :
    Tendsto (fun i => ((solCount (e i) (φ i) (ψ i) a : ℝ) -
      solCount (e i) (φ i) (ψ i) (a * h)) / (Nat.card (K i) : ℝ) ^ 2) L (𝓝 0) := by
  have hterm : ∀ M ∈ avoiding h,
      Tendsto (fun i => 1 / (zbarIndex e hcen i M : ℝ)) L (𝓝 0) := by
    intro M hM
    rcases hdich M with hb | ht
    · exact absurd (hh M hb) (mem_avoiding.mp hM)
    · exact (tendsto_natCast_atTop_atTop.comp ht).inv_tendsto_atTop.congr fun i => by simp
  have hsum : Tendsto (fun i => ∑ M ∈ avoiding h, 1 / (zbarIndex e hcen i M : ℝ)) L (𝓝 0) := by
    simpa using tendsto_finsetSum (avoiding h) hterm
  refine squeeze_zero_norm (fun i => ?_) hsum
  rw [Real.norm_eq_abs]
  exact abs_solCount_sub_div_le (e i) (hcen i) (hcomm i) (φ i) (ψ i) a h

end Family

end MathlibExt.GroupTheory.BrowningCommProb
