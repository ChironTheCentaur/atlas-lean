/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
This module moves the statement from `WantedExt/GroupTheory/CommProbClosedWanted.lean`
(`MathlibExt.GroupTheory.CommProbClosedWanted.GroupTheory.commProb_closed`, same name) and
supplies a proof.
-/

module

public import MathlibExt.GroupTheory.BrowningEndgame
public import MathlibExt.GroupTheory.CommProbClosed
public import MathlibExt.GroupTheory.NeumannCommProb

/-!
# Browning's Theorem 4.1: the reductions and the induction on `|K'|`

From T. Browning, *Limit points of commuting probabilities of finite groups*
(arXiv:2201.09402), §4. The earlier files prove the pieces of Theorem 4.1 for sequences with
fixed data (`Γ`, `A`, `π i`, `e i`); this file supplies the reductions between them and the
strong induction on `|K'|`.

* `exists_subseq_mulEquiv`: finite groups of bounded order have a subsequence of mutually
  isomorphic groups (multiplication tables on `Fin (M + 1)` take finitely many values). This is
  how `G i / K i` and `K i'` become one fixed `Γ` and one fixed `A`.
* `SubseqConcl G`: some subsequence has `commProb (G n) → commProb H / k`, `k ≥ 1`.
* `subseqConcl_of_trivial` (§4.2): trivial action of `G i` on `K i / K i'`. Lemma 3.2's least
  element `H₀`: if `H₀ = A`, the endgame `exists_subseq_tendsto_commProb_of_trivial`; otherwise
  the normal core of `Z̄(K i / H₀)` has bounded index and a smaller derived subgroup.
* `subseqConcl_of_devRank_le` (§4.1, `Q = Γ`): `L i = ⋂_g ker φ^g` has bounded index; its normal
  core `N i` either has a smaller derived subgroup or `N i' = K i'`, and then `G i` acts trivially
  on `N i / N i'`.
* `subseqConcl_of_raw` (Lemma 4.2): pass to `π i⁻¹ Q`, where every `φ^g` has bounded rank.
* `subseqConcl` (**Browning, Theorem 4.1**, limit form): finite groups `G i` with normal
  `K i`, `[G i : K i] ≤ M`, `K i' ≤ Z(K i)` and `|K i'| ≤ c` have a subsequence with
  `commProb (G i) → commProb H / k` for a group `H` and an integer `k ≥ 1`.

All proofs are our own.
-/

@[expose] public section

open Subgroup Filter Topology
open scoped commutatorElement

namespace MathlibExt.GroupTheory.BrowningCommProb

section Iso

/-! ### Finitely many isomorphism types -/

universe u

/-- A sequence of finite groups of order at most `M` has a subsequence of groups all isomorphic
to its first term. -/
theorem exists_subseq_mulEquiv {X : ℕ → Type u} [∀ i, Group (X i)] [∀ i, Finite (X i)] (M : ℕ)
    (hM : ∀ i, Nat.card (X i) ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n, Nonempty (X (φ n) ≃* X (φ 0)) := by
  classical
  let ι : ∀ i, X i → Fin (M + 1) := fun i x =>
    Fin.castLE (Nat.le_succ_of_le (hM i)) (Finite.equivFin (X i) x)
  have hι : ∀ i, Function.Injective (ι i) := fun i =>
    (Fin.castLE_injective _).comp (Finite.equivFin (X i)).injective
  let code : ℕ → Set (Fin (M + 1)) × (Fin (M + 1) → Fin (M + 1) → Fin (M + 1)) := fun i =>
    (Set.range (ι i), fun a b => ι i (Function.invFun (ι i) a * Function.invFun (ι i) b))
  obtain ⟨φ, hφ, y, hy⟩ := exists_subseq_const code
  refine ⟨φ, hφ, fun n => ?_⟩
  have hc : code (φ n) = code (φ 0) := (hy n).trans (hy 0).symm
  have hrange : Set.range (ι (φ n)) = Set.range (ι (φ 0)) := congrArg Prod.fst hc
  have htab : ∀ a b, ι (φ n) (Function.invFun (ι (φ n)) a * Function.invFun (ι (φ n)) b) =
      ι (φ 0) (Function.invFun (ι (φ 0)) a * Function.invFun (ι (φ 0)) b) := fun a b =>
    congrFun (congrFun (congrArg Prod.snd hc) a) b
  let f : X (φ n) → X (φ 0) := fun x => Function.invFun (ι (φ 0)) (ι (φ n) x)
  have hf : ∀ x, ι (φ 0) (f x) = ι (φ n) x := fun x => by
    have hx : ι (φ n) x ∈ Set.range (ι (φ 0)) := hrange ▸ ⟨x, rfl⟩
    exact Function.invFun_eq hx
  have hfinj : Function.Injective f := fun x y hxy => hι _ (by rw [← hf, hxy, hf])
  have hcard : Nat.card (X (φ 0)) ≤ Nat.card (X (φ n)) := by
    rw [← Nat.card_range_of_injective (hι (φ n)), hrange,
      Nat.card_range_of_injective (hι (φ 0))]
  refine ⟨MulEquiv.ofBijective (MulHom.mk f fun x y => hι (φ 0) ?_)
    (hfinj.bijective_of_nat_card_le hcard)⟩
  change ι (φ 0) (f (x * y)) =
    ι (φ 0) (Function.invFun (ι (φ 0)) (ι (φ n) x) * Function.invFun (ι (φ 0)) (ι (φ n) y))
  rw [hf, ← htab, Function.leftInverse_invFun (hι _), Function.leftInverse_invFun (hι _)]

end Iso

section Concl

/-! ### The conclusion of Theorem 4.1, and subsequences -/

universe u

/-- The conclusion of **Browning's Theorem 4.1** (limit form): along some subsequence,
`commProb (G n) → commProb H / k` for a group `H` and an integer `k ≥ 1`. -/
def SubseqConcl (G : ℕ → Type u) [∀ i, Group (G i)] : Prop :=
  ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (H : Type u) (_ : Group H) (k : ℕ), 0 < k ∧
    Tendsto (fun n => ((commProb (G (φ n)) : ℚ) : ℝ)) atTop (𝓝 (((commProb H : ℚ) : ℝ) / k))

theorem SubseqConcl.of_comp {G : ℕ → Type u} [∀ i, Group (G i)] {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (h : SubseqConcl fun n => G (φ n)) : SubseqConcl G := by
  obtain ⟨ψ, hψ, H, hH, k, hk, hlim⟩ := h
  exact ⟨φ ∘ ψ, hφ.comp hψ, H, hH, k, hk, hlim⟩

end Concl

section Restrict

/-! ### `K'` inside `K`, at the level of `G` -/

variable {G : Type*} [Group G] (K : Subgroup G)

theorem commutator_self_le : ⁅K, K⁆ ≤ K := by
  rw [commutator_le]
  intro x hx y hy
  rw [commutatorElement_def]
  exact K.mul_mem (K.mul_mem (K.mul_mem hx hy) (K.inv_mem hx)) (K.inv_mem hy)

theorem map_subtype_commutator : (commutator K).map K.subtype = ⁅K, K⁆ := by
  rw [map_commutator_eq, range_subtype]

theorem coe_mem_commutator_iff (x : K) : (x : G) ∈ ⁅K, K⁆ ↔ x ∈ commutator K := by
  rw [← map_subtype_commutator]
  exact mem_map_iff_mem K.subtype_injective

theorem centralizer_of_le {N : Subgroup G} (hN : N ≤ K) (hK : ⁅K, K⁆ ≤ centralizer K) :
    ⁅N, N⁆ ≤ centralizer N :=
  (commutator_mono hN hN).trans (hK.trans (centralizer_le hN))

variable {A : Type*} [Group A] (e : A →* G) (he : e.range = ⁅K, K⁆)

/-- `e : A →* G` with image `⁅K, K⁆`, as a hom into `K`. -/
def eK : A →* K :=
  e.codRestrict K fun a => commutator_self_le K (he ▸ ⟨a, rfl⟩)

theorem coe_eK (a : A) : (eK K e he a : G) = e a :=
  rfl

theorem eK_injective (hinj : Function.Injective e) : Function.Injective (eK K e he) :=
  fun _ _ h => hinj (congrArg Subtype.val h)

theorem range_eK_le_center (hc : ⁅K, K⁆ ≤ centralizer K) : (eK K e he).range ≤ center K := by
  rintro _ ⟨a, rfl⟩
  rw [mem_center_iff]
  intro l
  apply Subtype.ext
  have hmem : e a ∈ centralizer (K : Set G) := hc (he ▸ ⟨a, rfl⟩)
  exact mem_centralizer_iff.mp hmem l l.2

theorem commutator_le_range_eK : commutator K ≤ (eK K e he).range := by
  intro x hx
  have hmem : (x : G) ∈ e.range := he ▸ (coe_mem_commutator_iff K x).mpr hx
  obtain ⟨a, ha⟩ := hmem
  exact ⟨a, Subtype.ext ha⟩

theorem trivialAction_eK [K.Normal] (h : ∀ g : G, ∀ l ∈ K, conjDev g l ∈ ⁅K, K⁆) :
    TrivialAction K (eK K e he) := by
  intro g l
  have hmem : conjDev g l ∈ e.range := he ▸ h g l l.2
  obtain ⟨a, ha⟩ := hmem
  exact ⟨a, ha⟩

end Restrict

section Fixed

/-! ### Fixed `Γ` and fixed `A` along a subsequence -/

universe u

variable {G : ℕ → Type u} [∀ i, Group (G i)] [∀ i, Finite (G i)] (N : ∀ i, Subgroup (G i))

/-- `G i / N i` of bounded order: along a subsequence, `G i / N i ≅ Γ` for one fixed `Γ`. -/
theorem exists_subseq_quotient [∀ i, (N i).Normal] (M : ℕ) (hM : ∀ i, (N i).index ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (Γ : Type u) (_ : Group Γ) (_ : Finite Γ)
      (π : ∀ n, G (φ n) →* Γ), (∀ n, Function.Surjective (π n)) ∧
        ∀ n, (π n).ker = N (φ n) := by
  obtain ⟨φ, hφ, hiso⟩ := exists_subseq_mulEquiv (X := fun i => G i ⧸ N i) M hM
  refine ⟨φ, hφ, G (φ 0) ⧸ N (φ 0), inferInstance, inferInstance,
    fun n => ((hiso n).some : G (φ n) ⧸ N (φ n) →* G (φ 0) ⧸ N (φ 0)).comp
      (QuotientGroup.mk' (N (φ n))), fun n => ?_, fun n => ?_⟩
  · exact (hiso n).some.surjective.comp (QuotientGroup.mk'_surjective _)
  · rw [MonoidHom.ker_mulEquiv_comp, QuotientGroup.ker_mk']

/-- `⁅N i, N i⁆` of bounded order: along a subsequence, `⁅N i, N i⁆ ≅ A` for one fixed `A`. -/
theorem exists_subseq_commutator (c : ℕ) (hc : ∀ i, Nat.card (⁅N i, N i⁆ : Subgroup (G i)) ≤ c) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (A : Type u) (_ : Group A) (_ : Finite A)
      (e : ∀ n, A →* G (φ n)), (∀ n, Function.Injective (e n)) ∧
        (∀ n, (e n).range = (⁅N (φ n), N (φ n)⁆ : Subgroup (G (φ n)))) ∧ Nat.card A ≤ c := by
  obtain ⟨φ, hφ, hiso⟩ := exists_subseq_mulEquiv (X := fun i => (⁅N i, N i⁆ : Subgroup (G i))) c hc
  refine ⟨φ, hφ, (⁅N (φ 0), N (φ 0)⁆ : Subgroup (G (φ 0))), inferInstance, inferInstance,
    fun n => (Subgroup.subtype _).comp
      ((hiso n).some.symm : (⁅N (φ 0), N (φ 0)⁆ : Subgroup (G (φ 0))) →*
        (⁅N (φ n), N (φ n)⁆ : Subgroup (G (φ n)))),
    fun n => Subtype.val_injective.comp (hiso n).some.symm.injective, fun n => ?_,
    hc (φ 0)⟩
  ext x
  constructor
  · rintro ⟨a, rfl⟩
    exact ((hiso n).some.symm a).2
  · intro hx
    exact ⟨(hiso n).some ⟨x, hx⟩, by simp⟩

end Fixed

section Qsub

/-! ### `Q` does not change along a further subsequence -/

variable {Γ : Type*} [Group Γ] {G : ℕ → Type*} [∀ i, Group (G i)]
  [∀ i, Finite (G i)] (π : ∀ i, G i →* Γ) (hπ : ∀ i, Function.Surjective (π i))

theorem qSub_comp_eq (hbt : ∀ γ, BddOrTendsto fun i => devRankAt π hπ i γ) {χ : ℕ → ℕ}
    (hχ : StrictMono χ) : qSub (fun n => π (χ n)) (fun n => hπ (χ n)) = qSub π hπ := by
  ext γ
  rw [mem_qSub, mem_qSub]
  constructor
  · intro hb
    rcases hbt γ with h | h
    · exact h
    · exfalso
      obtain ⟨B, hB⟩ := hb
      obtain ⟨n, hn⟩ := ((h.comp hχ.tendsto_atTop).eventually_gt_atTop B).exists
      exact absurd (hB ⟨n, rfl⟩) (not_le.mpr hn)
  · rintro ⟨B, hB⟩
    exact ⟨B, by rintro _ ⟨n, rfl⟩; exact hB ⟨χ n, rfl⟩⟩

end Qsub

section DevRank

/-! ### `φ^g` in a subgroup containing `K` -/

variable {G : Type*} [Group G] (S K : Subgroup G) [K.Normal]

/-- `K` seen inside `S ≥ K` is isomorphic to `K`. -/
def comapSubtypeEquiv (hKS : K ≤ S) : K.comap S.subtype ≃* K where
  toFun x := ⟨(x : S), x.2⟩
  invFun y := ⟨⟨y, hKS y.2⟩, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

theorem devRank_comap_subtype (hKS : K ≤ S) (g : S) :
    devRank (K.comap S.subtype) g = devRank K (g : G) := by
  have hcomp : (devHom K (g : G)).comp (comapSubtypeEquiv S K hKS : K.comap S.subtype →* K) =
      ((comapSubtypeEquiv S K hKS).abelianizationCongr : Group.Abelianization (K.comap S.subtype)
        →* Group.Abelianization K).comp (devHom (K.comap S.subtype) g) := by
    ext x
    simp only [MonoidHom.comp_apply, devHom_apply]
    rfl
  have hr : (devHom K (g : G)).range =
      ((devHom K (g : G)).comp (comapSubtypeEquiv S K hKS : K.comap S.subtype →* K)).range := by
    have htop : (comapSubtypeEquiv S K hKS : K.comap S.subtype →* K).range = ⊤ :=
      MonoidHom.range_eq_top.mpr (comapSubtypeEquiv S K hKS).surjective
    rw [MonoidHom.range_comp, htop, ← MonoidHom.range_eq_map]
  rw [devRank, devRank, hr, hcomp, MonoidHom.range_comp]
  exact (card_map_of_injective (comapSubtypeEquiv S K hKS).abelianizationCongr.injective).symm

end DevRank

section Congr

theorem devRank_congr {G : Type*} [Group G] {K₁ K₂ : Subgroup G} [K₁.Normal] [K₂.Normal]
    (h : K₁ = K₂) (g : G) : devRank K₁ g = devRank K₂ g := by
  subst h
  rfl

end Congr

section Steps

/-! ### The three reductions and the induction -/

universe u

/-- **Browning's Theorem 4.1** for derived subgroups of order at most `c`: the statement proved
by strong induction on `c`. -/
def Thm41 (c : ℕ) : Prop :=
  ∀ (M : ℕ) (G : ℕ → Type u) [∀ i, Group (G i)] [∀ i, Finite (G i)] (N : ∀ i, Subgroup (G i)),
    (∀ i, (N i).Normal) → (∀ i, (N i).index ≤ M) →
    (∀ i, (⁅N i, N i⁆ : Subgroup (G i)) ≤ centralizer (N i : Set (G i))) →
    (∀ i, Nat.card (⁅N i, N i⁆ : Subgroup (G i)) ≤ c) → SubseqConcl G

variable {G : ℕ → Type u} [∀ i, Group (G i)] [∀ i, Finite (G i)] (N : ∀ i, Subgroup (G i))
  [∀ i, (N i).Normal]

/-- **Browning §4.2.** Under trivial action of `G i` on `N i / N i'`, Theorem 4.1 holds, given
it for smaller derived subgroups: Lemma 3.2's least element `H₀` is either all of `A = N'`
(the endgame) or gives the normal core of `Z̄(N i / H₀)`, of bounded index and with derived
subgroup inside `H₀ < A`. -/
theorem subseqConcl_of_trivial {c M : ℕ} (IH : ∀ c' < c, Thm41.{u} c')
    (hM : ∀ i, (N i).index ≤ M)
    (hcen : ∀ i, (⁅N i, N i⁆ : Subgroup (G i)) ≤ centralizer (N i : Set (G i)))
    (hc : ∀ i, Nat.card (⁅N i, N i⁆ : Subgroup (G i)) ≤ c)
    (htriv : ∀ i (g : G i), ∀ l ∈ N i, conjDev g l ∈ (⁅N i, N i⁆ : Subgroup (G i))) :
    SubseqConcl G := by
  obtain ⟨φ₁, hφ₁, Γ, _, _, π₀, hπ₀, hker₀⟩ := exists_subseq_quotient N M hM
  obtain ⟨φ₂, hφ₂, A, _, _, e₀, hinj, hrange₀, hA⟩ :=
    exists_subseq_commutator (fun n => N (φ₁ n)) c (fun n => hc (φ₁ n))
  refine SubseqConcl.of_comp (hφ₁.comp hφ₂) ?_
  let π : ∀ n, G (φ₁ (φ₂ n)) →* Γ := fun n => π₀ (φ₂ n)
  have hπ : ∀ n, Function.Surjective (π n) := fun n => hπ₀ (φ₂ n)
  have hker : ∀ n, (π n).ker = N (φ₁ (φ₂ n)) := fun n => hker₀ (φ₂ n)
  have hrange : ∀ n, (e₀ n).range = (⁅(π n).ker, (π n).ker⁆ : Subgroup (G (φ₁ (φ₂ n)))) :=
    fun n => by rw [hker]; exact hrange₀ n
  have hcen' : ∀ n, (⁅(π n).ker, (π n).ker⁆ : Subgroup (G (φ₁ (φ₂ n)))) ≤
      centralizer ((π n).ker : Set (G (φ₁ (φ₂ n)))) := fun n => by rw [hker]; exact hcen _
  have htriv' : ∀ n (g : G (φ₁ (φ₂ n))), ∀ l ∈ (π n).ker,
      conjDev g l ∈ (⁅(π n).ker, (π n).ker⁆ : Subgroup (G (φ₁ (φ₂ n)))) := fun n => by
    rw [hker]; exact htriv _
  let e : ∀ n, A →* (π n).ker := fun n => eK _ (e₀ n) (hrange n)
  have he_inj : ∀ n, Function.Injective (e n) := fun n => eK_injective _ _ _ (hinj n)
  have he_cen : ∀ n, (e n).range ≤ center (π n).ker := fun n =>
    range_eK_le_center _ _ _ (hcen' n)
  have he_comm : ∀ n, commutator (π n).ker ≤ (e n).range := fun n =>
    commutator_le_range_eK _ _ _
  have he_triv : ∀ n, TrivialAction (π n).ker (e n) := fun n =>
    trivialAction_eK _ _ _ (htriv' n)
  obtain ⟨ψ, hψ, hd⟩ := exists_subseq_dich e he_cen
  obtain ⟨H₀, hH₀, hle⟩ := exists_least_boundedZbar (fun n => e (ψ n)) (fun n => he_cen (ψ n))
    (fun n => he_comm (ψ n)) (fun n => he_inj (ψ n))
  by_cases htop : H₀ = ⊤
  · have hinf : ∀ H : Subgroup A, H ≠ ⊤ → Tendsto (fun n => zbarIndex (fun n => e (ψ n))
        (fun n => he_cen (ψ n)) n H) atTop atTop := fun H hH =>
      (hd H).resolve_left fun hb => hH (top_le_iff.mp (htop ▸ hle H hb))
    obtain ⟨χ, hχ, H, hH, hlim⟩ := exists_subseq_tendsto_commProb_of_trivial
      (fun n => π (ψ n)) (fun n => hπ (ψ n)) (fun n => e (ψ n)) (fun n => he_inj (ψ n))
      (fun n => he_cen (ψ n)) (fun n => he_comm (ψ n)) (fun n => he_triv (ψ n)) hinf
    exact ⟨ψ ∘ χ, hψ.comp hχ, H, hH, Nat.card A, Nat.card_pos, hlim⟩
  · obtain ⟨B, hB⟩ := hH₀
    refine SubseqConcl.of_comp hψ ?_
    let Z : ∀ n, Subgroup (G (φ₁ (φ₂ (ψ n)))) := fun n =>
      (zbar (H₀.map (e (ψ n)))
        (map_le_center (fun n => e (ψ n)) (fun n => he_cen (ψ n)) n H₀)).map
        (π (ψ n)).ker.subtype
    have hZker : ∀ n, Z n ≤ (π (ψ n)).ker := fun n => map_subtype_le _
    have hZidx : ∀ n, (Z n).index ≤ B * Nat.card Γ := fun n => by
      rw [index_map_subtype, index_ker, MonoidHom.range_eq_top.mpr (hπ (ψ n)), card_top]
      exact Nat.mul_le_mul (hB ⟨n, rfl⟩) le_rfl
    have hNc : ∀ n, ((Z n).normalCore).index ≤ (B * Nat.card Γ).factorial := fun n =>
      (index_normalCore_le_factorial_index _).trans (Nat.factorial_le (hZidx n))
    have hcommW : ∀ n, (⁅(Z n).normalCore, (Z n).normalCore⁆ : Subgroup (G (φ₁ (φ₂ (ψ n))))) ≤
        (H₀.map (e (ψ n))).map (π (ψ n)).ker.subtype := fun n => by
      rw [commutator_le]
      intro x hx y hy
      obtain ⟨x', hx', rfl⟩ := mem_map.mp (normalCore_le _ hx)
      have hy' : y ∈ (π (ψ n)).ker := hZker n (normalCore_le _ hy)
      exact ⟨_, (mem_zbar _).mp hx' ⟨y, hy'⟩, rfl⟩
    have hcardA : Nat.card H₀ < Nat.card A :=
      (card_lt_of_lt (lt_top_iff_ne_top.mpr htop)).trans_eq card_top
    refine IH (Nat.card H₀) (hcardA.trans_le hA) ((B * Nat.card Γ).factorial) _
      (fun n => (Z n).normalCore) (fun n => normalCore_normal _) hNc
      (fun n => centralizer_of_le _ ((normalCore_le _).trans ((hZker n).trans (hker _).le))
        (hcen _)) (fun n => ?_)
    refine (card_le_of_le (hcommW n)).trans ?_
    rw [card_map_of_injective (π (ψ n)).ker.subtype_injective,
      card_map_of_injective (he_inj (ψ n))]

/-- **Browning §4.1, `Q = Γ`.** If every `φ^g` has rank at most `B` on `N i / N i'`, then
`L i = ⋂_g ker φ^g` has bounded index; its normal core either has a smaller derived subgroup
(induction) or the same one, and then `G i` acts trivially on it (`subseqConcl_of_trivial`). -/
theorem subseqConcl_of_devRank_le {c M B : ℕ} (IH : ∀ c' < c, Thm41.{u} c')
    (hM : ∀ i, (N i).index ≤ M)
    (hcen : ∀ i, (⁅N i, N i⁆ : Subgroup (G i)) ≤ centralizer (N i : Set (G i)))
    (hc : ∀ i, Nat.card (⁅N i, N i⁆ : Subgroup (G i)) ≤ c)
    (hB : ∀ i (g : G i), devRank (N i) g ≤ B) : SubseqConcl G := by
  classical
  let L₀ : ∀ i, Subgroup (N i) := fun i =>
    ⨅ C : G i ⧸ N i, (devHom (N i) (Quotient.out C)).ker
  let L : ∀ i, Subgroup (G i) := fun i => (L₀ i).map (N i).subtype
  let Nc : ∀ i, Subgroup (G i) := fun i => (L i).normalCore
  have : ∀ i, (Nc i).Normal := fun i => normalCore_normal _
  have hNcN : ∀ i, Nc i ≤ N i := fun i => (normalCore_le _).trans (map_subtype_le _)
  have hL₀idx : ∀ i, (L₀ i).index ≤ (B + 1) ^ M := fun i => by
    let _ := Fintype.ofFinite (G i ⧸ N i)
    refine (index_iInf_le _).trans ((Finset.prod_le_pow_card _ _ (B + 1) fun C _ => ?_).trans ?_)
    · rw [index_ker]
      exact (hB i _).trans (Nat.le_succ B)
    · refine Nat.pow_le_pow_right (Nat.succ_pos B) ?_
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
      exact hM i
  have hNcidx : ∀ i, (Nc i).index ≤ ((B + 1) ^ M * M).factorial := fun i =>
    (index_normalCore_le_factorial_index _).trans (Nat.factorial_le (by
      rw [index_map_subtype]
      exact Nat.mul_le_mul (hL₀idx i) (hM i)))
  have hdev : ∀ i (g : G i) (l : N i), l ∈ L₀ i →
      conjDev g l ∈ (⁅N i, N i⁆ : Subgroup (G i)) := by
    intro i g l hl
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (N i) g
    have h1 : devHom (N i) (Quotient.out (QuotientGroup.mk g : G i ⧸ N i)) l = 1 :=
      (mem_iInf.mp hl) _
    rw [hh, devHom_mul_of_mem _ _ h.2, devHom_apply, ← MonoidHom.mem_ker,
      Group.Abelianization.ker_of, ← coe_mem_commutator_iff] at h1
    exact h1
  obtain ⟨φ, hφ, b, hb⟩ := exists_subseq_const fun i =>
    decide (Nat.card (⁅Nc i, Nc i⁆ : Subgroup (G i)) < Nat.card (⁅N i, N i⁆ : Subgroup (G i)))
  refine SubseqConcl.of_comp hφ ?_
  have hcN : ∀ i, (⁅Nc i, Nc i⁆ : Subgroup (G i)) ≤ ⁅N i, N i⁆ := fun i =>
    commutator_mono (hNcN i) (hNcN i)
  cases b
  · have heq : ∀ n, (⁅Nc (φ n), Nc (φ n)⁆ : Subgroup (G (φ n))) = ⁅N (φ n), N (φ n)⁆ :=
      fun n => eq_of_le_of_card_ge (hcN _) (not_lt.mp (by simpa using hb n))
    refine subseqConcl_of_trivial (fun n => Nc (φ n)) IH (M := ((B + 1) ^ M * M).factorial)
      (fun n => hNcidx _) (fun n => centralizer_of_le _ (hNcN _) (hcen _))
      (fun n => by rw [heq]; exact hc _) ?_
    intro n g l hl
    rw [heq]
    obtain ⟨l', hl', rfl⟩ := mem_map.mp (normalCore_le _ hl)
    exact hdev _ g l' hl'
  · have hc0 : 0 < c := Nat.card_pos.trans_le (hc 0)
    refine IH (c - 1) (by omega) _ _ (fun n => Nc (φ n)) (fun n => normalCore_normal _)
      (fun n => hNcidx _) (fun n => centralizer_of_le _ (hNcN _) (hcen _)) (fun n => ?_)
    have h1 := hb n
    simp only [decide_eq_true_eq] at h1
    have h2 := hc (φ n)
    omega

/-- **Browning, Lemma 4.2 step.** Pass to `π i⁻¹ Q`, where every `φ^g` has bounded rank, and
apply `subseqConcl_of_devRank_le` there. -/
theorem subseqConcl_of_raw {c M : ℕ} (IH : ∀ c' < c, Thm41.{u} c')
    (hM : ∀ i, (N i).index ≤ M)
    (hcen : ∀ i, (⁅N i, N i⁆ : Subgroup (G i)) ≤ centralizer (N i : Set (G i)))
    (hc : ∀ i, Nat.card (⁅N i, N i⁆ : Subgroup (G i)) ≤ c) : SubseqConcl G := by
  obtain ⟨φ, hφ, Γ, _, _, π₀, hπ₀, hker₀⟩ := exists_subseq_quotient N M hM
  obtain ⟨ψ, hψ, hbt⟩ := exists_subseq_bddOrTendsto_devRankAt π₀ hπ₀
  refine SubseqConcl.of_comp (hφ.comp hψ) ?_
  let π : ∀ n, G (φ (ψ n)) →* Γ := fun n => π₀ (ψ n)
  have hπ : ∀ n, Function.Surjective (π n) := fun n => hπ₀ (ψ n)
  have hker : ∀ n, (π n).ker = N (φ (ψ n)) := fun n => hker₀ (ψ n)
  have hbt' : ∀ γ, BddOrTendsto fun n => devRankAt π hπ n γ := hbt
  obtain ⟨B, hB⟩ : ∃ B, ∀ γ ∈ qSub π hπ, ∀ n, devRankAt π hπ n γ ≤ B := by
    classical
    have hex : ∀ γ, ∃ B, γ ∈ qSub π hπ → ∀ n, devRankAt π hπ n γ ≤ B := fun γ => by
      by_cases h : γ ∈ qSub π hπ
      · obtain ⟨B, hB⟩ := h
        exact ⟨B, fun _ n => hB ⟨n, rfl⟩⟩
      · exact ⟨0, fun h' => absurd h' h⟩
    choose Bf hBf using hex
    let _ := Fintype.ofFinite Γ
    exact ⟨∑ γ, Bf γ, fun γ hγ n => (hBf γ hγ n).trans
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ γ))⟩
  let S : ∀ n, Subgroup (G (φ (ψ n))) := fun n => (qSub π hπ).comap (π n)
  have hNS : ∀ n, N (φ (ψ n)) ≤ S n := fun n x hx => by
    rw [← hker n, MonoidHom.mem_ker] at hx
    change π n x ∈ qSub π hπ
    rw [hx]
    exact one_mem _
  let N' : ∀ n, Subgroup (S n) := fun n => (N (φ (ψ n))).comap (S n).subtype
  have hmapc : ∀ n, (⁅N' n, N' n⁆ : Subgroup (S n)).map (S n).subtype =
      ⁅N (φ (ψ n)), N (φ (ψ n))⁆ := fun n => by
    rw [map_commutator, map_comap_eq, range_subtype, inf_eq_right.mpr (hNS n)]
  have hconcl : SubseqConcl fun n => S n := by
    refine subseqConcl_of_devRank_le N' IH (M := M) (B := B) (fun n => ?_) (fun n => ?_)
      (fun n => ?_) (fun n g => ?_)
    · exact (Nat.le_of_dvd (Nat.pos_of_ne_zero index_ne_zero_of_finite)
        (relIndex_dvd_index_of_normal _ _)).trans (hM _)
    · intro x hx
      rw [mem_centralizer_iff]
      intro y hy
      apply Subtype.ext
      have hx' : (x : G (φ (ψ n))) ∈ (⁅N (φ (ψ n)), N (φ (ψ n))⁆ : Subgroup (G (φ (ψ n)))) :=
        hmapc n ▸ mem_map_of_mem _ hx
      exact mem_centralizer_iff.mp (hcen _ hx') y hy
    · rw [← card_map_of_injective (S n).subtype_injective, hmapc]
      exact hc _
    · rw [devRank_comap_subtype _ _ (hNS n), ← devRank_congr (hker n),
        devRank_eq_devRankAt π hπ rfl]
      exact hB _ g.2 n
  obtain ⟨χ, hχ, H, hH, k, hk, hlim⟩ := hconcl
  have hQ : qSub (fun n => π (χ n)) (fun n => hπ (χ n)) = qSub π hπ := qSub_comp_eq π hπ hbt' hχ
  have hlim' := tendsto_commProb_of_qSub (fun n => π (χ n)) (fun n => hπ (χ n))
    (fun γ => (hbt' γ).comp hχ) (L := ((commProb H : ℚ) : ℝ) / k) (by rw [hQ]; exact hlim)
  rw [hQ] at hlim'
  have hidx : 0 < (qSub π hπ).index := Nat.pos_of_ne_zero index_ne_zero_of_finite
  refine ⟨χ, hχ, H, hH, k * (qSub π hπ).index ^ 2, by positivity, ?_⟩
  have hval : ((commProb H : ℚ) : ℝ) / k / ((qSub π hπ).index : ℝ) ^ 2 =
      ((commProb H : ℚ) : ℝ) / ((k * (qSub π hπ).index ^ 2 : ℕ) : ℝ) := by
    push_cast
    rw [div_div]
  rw [hval] at hlim'
  exact hlim'

/-- **Browning, Theorem 4.1** (limit form), for every bound `c` on `|N i'|`. -/
theorem thm41 (c : ℕ) : Thm41.{u} c := by
  induction c using Nat.strong_induction_on with
  | _ c IH =>
    intro M G _ _ N hN hM hcen hc
    exact subseqConcl_of_raw N IH hM hcen hc

end Steps

section Closed

/-! ### Browning's Theorem 1.2 -/

open MathlibExt.GroupTheory.CommProbClosed MathlibExt.GroupTheory.NeumannCommProb

/-- The named hypothesis `SubseqLimit` of `CommProbClosed` holds: Neumann's theorem supplies the
normal subgroups of Theorem 4.1. -/
theorem subseqLimit : SubseqLimit := by
  intro G hG hfin ε hε hcp
  have hN := fun n => @neumann_of_le (G n) (hG n) (hfin n) ε hε (hcp n)
  choose N hNn hidx hcard hcen using hN
  exact @thm41 _ _ G hG hfin N hNn hidx hcen hcard

/-- **Browning, Theorem 1.2** (Joseph's conjecture): the set of commuting probabilities of
groups is closed. The statement of `CommProbClosedWanted.GroupTheory.commProb_closed`. -/
theorem commProb_closed :
    IsClosed ({p : ℝ | ∃ (G : Type) (hG : Group G), @commProb G hG.toMul = p}) :=
  commProb_closed_of_subseqLimit subseqLimit

end Closed

end MathlibExt.GroupTheory.BrowningCommProb

namespace MathlibExt.GroupTheory.CommProbClosedWanted
namespace GroupTheory

/-!
Theorem 1.2 from Browning,
"Limit Points of Commuting Probabilities of Finite Groups" (`arXiv:2201.09402`).

Mathlib's definition of commuting probability is zero when the group is not finite,
so there is no need to add in `0` to make the set of commuting probabilities closed.
-/

-- Keep the wanted statement's name, including both `GroupTheory` components.
set_option linter.dupNamespace false in
/-- **The set of commuting probabilities is closed.** Let $\Pr(G)$ denote the commuting
probability of a group $G$: $\Pr(G) = |\{(x, y) \in G \times G : xy = yx\}| / |G|^2$ if $G$ is
finite, and $\Pr(G) = 0$ if $G$ is infinite. Then the set $\{\Pr(G) : G \text{ a group}\}$ is a
closed subset of $\mathbb{R}$.

Source: https://arxiv.org/abs/2201.09402 Via leanprover/lean-eval@38361be, problem
`commProb_closed`. -/
public theorem commProb_closed :
    IsClosed ({p : ℝ | ∃ (G : Type) (hG : Group G), @commProb G hG.toMul = p}) :=
  MathlibExt.GroupTheory.BrowningCommProb.commProb_closed

end GroupTheory

end MathlibExt.GroupTheory.CommProbClosedWanted
