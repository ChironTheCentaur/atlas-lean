/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.BrowningQ

/-!
# Browning (10): the trivial-action endgame of Theorem 4.1

From T. Browning, *Limit points of commuting probabilities of finite groups*
(arXiv:2201.09402), end of §4.2. Setting of `BrowningQ`: finite groups `G i` with surjections
`π i : G i →* Γ` onto a fixed finite group, `K i = ker (π i)`, and `e i : A →* K i` an injective
identification of `K i'` with a fixed finite group `A` (central in `K i`, containing
`commutator (K i)`).

* `TrivialAction K e`: every `φ^g(l) = g⁻¹ l g l⁻¹` (`g ∈ G`, `l ∈ K`) lies in `K' = e(A)`, so
  `G` acts trivially on `K / K'`. Then `φ^g` and `k ↦ φ^h(k)⁻¹` are homomorphisms `K →* A`
  (`devA`, `invDevA`).
* `card_commuteIn_eq_solCount`, `card_commuteIn_eq_zero` (**Browning (6)** under trivial
  action): the commuting pairs in `g K × h K` are Lemma 3.3's `solCount` at `a` when
  `g⁻¹ h⁻¹ g h = e a`, and there are none when `g⁻¹ h⁻¹ g h ∉ K'`.
* `sum_solCount`: the counts `solCount a` add up to `|K|²`.
* `tendsto_solCount_div` (**Browning (10)**, equidistributed case): when Browning's least
  element `H₀` is all of `A`, Lemma 3.3 gives `solCount a / |K i|² → 1 / |A|` for every `a`.
* `tendsto_commProb_of_trivial`: if moreover the set `S` of `(γ, δ)` with `g⁻¹ h⁻¹ g h ∈ K'`
  does not depend on `i`, then `commProb (G i) → |S| / (|Γ|² |A|)`.
* `commProb_eq_of_central`, `commProb_quot_eq`: `|S| / |Γ|² = commProb (G i / K i')`, since
  `K i / K i'` is central in `G i / K i'` (`ker_liftQuot_le_center`).
* `exists_subseq_tendsto_commProb_of_trivial`: after one extraction (making `S` constant), under
  trivial action and `[K i : Z̄(K i / e H)] → ∞` for every `H < A`,
  `commProb (G i) → commProb H / |A|` for a group `H` (namely `G i₀ / K i₀'`). This is the
  conclusion of Browning's Theorem 4.1 in the base case of the induction on `|K'|`.

All proofs are our own (fibre counting; no characters).
-/

@[expose] public section

open Subgroup Filter Topology
open scoped commutatorElement

namespace MathlibExt.GroupTheory.BrowningCommProb

section Single

variable {G : Type*} [Group G] (K : Subgroup G) [K.Normal] {A : Type*} [Group A] (e : A →* K)

omit [K.Normal] in
theorem coe_mul_comm_of_mem_range (hcen : e.range ≤ center K) (a : A) (l : K) :
    (l : G) * e a = e a * l :=
  congrArg Subtype.val (mem_center_iff.mp (hcen ⟨a, rfl⟩) l)

/-- `G` acts trivially on `K / K'`: every `φ^g(l)` lies in `K' = e(A)`. -/
def TrivialAction : Prop :=
  ∀ (g : G) (l : K), ∃ a, (e a : G) = conjDev g l

variable {K e} (hcen : e.range ≤ center K) (htriv : TrivialAction K e)

/-- `l ↦ φ^g(l)` as an endomorphism of `K`, under trivial action. -/
def devK (g : G) : K →* K :=
  MonoidHom.mk' (fun l => ⟨conjDev g l, conjDev_mem K l.2 g⟩) (by
    intro l l'
    obtain ⟨a, ha⟩ := htriv g l'
    have hc : (l : G) * conjDev g l' = conjDev g l' * l := by
      rw [← ha]; exact coe_mul_comm_of_mem_range K e hcen a l
    have e2 : conjDev g l' * (l : G)⁻¹ = (l : G)⁻¹ * conjDev g l' := by
      rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, hc, mul_inv_cancel_right]
    ext
    change conjDev g ((l : G) * l') = conjDev g l * conjDev g l'
    calc conjDev g ((l : G) * l') = g⁻¹ * l * g * (conjDev g l' * (l : G)⁻¹) := by
          simp only [conjDev]; group
      _ = conjDev g l * conjDev g l' := by rw [e2]; simp only [conjDev]; group)

@[simp] theorem coe_devK (g : G) (l : K) : (devK hcen htriv g l : G) = conjDev g l := rfl

theorem devK_mem_range (g : G) (l : K) : devK hcen htriv g l ∈ e.range := by
  obtain ⟨a, ha⟩ := htriv g l
  exact ⟨a, Subtype.ext ha⟩

omit [K.Normal] in
include hcen in
theorem mul_comm_of_mem_range {x y : K} (hx : x ∈ e.range) : x * y = y * x :=
  ((mem_center_iff.mp (hcen hx)) y).symm

/-- `l ↦ φ^g(l)⁻¹` as an endomorphism of `K`, under trivial action. -/
def invDevK (g : G) : K →* K :=
  MonoidHom.mk' (fun l => (devK hcen htriv g l)⁻¹) (by
    intro l l'
    rw [map_mul, mul_inv_rev]
    exact mul_comm_of_mem_range hcen (inv_mem (devK_mem_range hcen htriv g l')))

theorem invDevK_mem_range (g : G) (l : K) : invDevK hcen htriv g l ∈ e.range :=
  inv_mem (devK_mem_range hcen htriv g l)

variable (hinj : Function.Injective e)

/-- Pull an endomorphism of `K` with values in `e(A)` back to `K →* A`. -/
noncomputable def toA (f : K →* K) (hf : ∀ l, f l ∈ e.range) : K →* A :=
  (MonoidHom.ofInjective hinj).symm.toMonoidHom.comp (f.codRestrict e.range hf)

omit [K.Normal] in
theorem apply_toA (f : K →* K) (hf : ∀ l, f l ∈ e.range) (l : K) : e (toA hinj f hf l) = f l :=
  MonoidHom.apply_ofInjective_symm hinj _

/-- Browning's `φ^g : K → K'`, valued in `A`. -/
noncomputable def devA (g : G) : K →* A :=
  toA hinj (devK hcen htriv g) (devK_mem_range hcen htriv g)

/-- `k ↦ φ^h(k)⁻¹ : K → K'`, valued in `A`. -/
noncomputable def invDevA (h : G) : K →* A :=
  toA hinj (invDevK hcen htriv h) (invDevK_mem_range hcen htriv h)

theorem coe_e_devA (g : G) (l : K) : (e (devA hcen htriv hinj g l) : G) = conjDev g l := by
  rw [devA, apply_toA]; rfl

theorem coe_e_invDevA (h : G) (k : K) :
    (e (invDevA hcen htriv hinj h k) : G) = (conjDev h k)⁻¹ := by
  rw [invDevA, apply_toA]; rfl

/-- **Browning (6) under trivial action.** When `g⁻¹ h⁻¹ g h = e a`, the commuting pairs in
`g K × h K` are counted by `solCount` for `φ^g` and `φ^h⁻¹`. -/
theorem card_commuteIn_eq_solCount (g h : G) (a : A)
    (ha : (e a : G) = g⁻¹ * h⁻¹ * g * h) :
    Nat.card (commuteIn K (g : G ⧸ K) (h : G ⧸ K)) =
      solCount e (devA hcen htriv hinj g) (invDevA hcen htriv hinj h) a := by
  rw [card_commute_coset_eq_conjDev, solCount]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun p => ?_)
  rw [← ha, Subtype.ext_iff]
  simp only [Subgroup.coe_mul, coe_e_devA, coe_e_invDevA, commutatorElement_def,
    Subgroup.coe_inv]

include hcen htriv in
/-- Under trivial action, no pair in `g K × h K` commutes unless `g⁻¹ h⁻¹ g h ∈ e(A)`. -/
theorem card_commuteIn_eq_zero (hcomm : commutator K ≤ e.range) (g h : G)
    (hne : ∀ a, (e a : G) ≠ g⁻¹ * h⁻¹ * g * h) :
    Nat.card (commuteIn K (g : G ⧸ K) (h : G ⧸ K)) = 0 := by
  rw [card_commute_coset_eq_conjDev]
  refine @Nat.card_of_isEmpty _ ⟨fun p => ?_⟩
  have hm : devK hcen htriv g p.1.1 * ⁅p.1.1, p.1.2⁆ * invDevK hcen htriv h p.1.2 ∈ e.range :=
    mul_mem (mul_mem (devK_mem_range hcen htriv g _) (commutatorElement_mem_range e hcomm _ _))
      (invDevK_mem_range hcen htriv h _)
  obtain ⟨a, ha⟩ := hm
  refine hne a ?_
  rw [ha]
  refine Eq.trans ?_ p.2
  simp [devK, invDevK, commutatorElement_def]

end Single


section Total

variable {K : Type*} [Group K] {A : Type*} [Group A] (e : A →* K)
  (hinj : Function.Injective e) (hcomm : commutator K ≤ e.range)

include hinj hcomm in
/-- Every pair `(k, l)` solves `e (φ k) ⁅k, l⁆ e (ψ l) = e a` for exactly one `a`, so the
counts `solCount` add up to `|K|²`. -/
theorem sum_solCount [Fintype A] [Finite K] (φ ψ : K →* A) :
    ∑ a, solCount e φ ψ a = Nat.card K ^ 2 := by
  let f : K × K → A := fun p => (MonoidHom.ofInjective hinj).symm
    ⟨e (φ p.1) * ⁅p.1, p.2⁆ * e (ψ p.2),
      mul_mem (mul_mem ⟨_, rfl⟩ (commutatorElement_mem_range e hcomm _ _)) ⟨_, rfl⟩⟩
  have hf : ∀ a, solCount e φ ψ a = Nat.card {p : K × K // f p = a} := by
    intro a
    refine Nat.card_congr (Equiv.subtypeEquivRight fun p => ?_)
    rw [← hinj.eq_iff, MonoidHom.apply_ofInjective_symm]
  simp_rw [hf]
  rw [← Nat.card_sigma, Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_prod, sq]

end Total

section Limit

/-- A finite family of sequences with a common limit: the limit holds along any choice of
index in the family. -/
theorem tendsto_apply_of_finite {ι β : Type*} [Finite β] {L : Filter ι} {F : ι → β → ℝ}
    {c : ℝ} (hF : ∀ b, Tendsto (fun i => F i b) L (𝓝 c)) (b : ι → β) :
    Tendsto (fun i => F i (b i)) L (𝓝 c) := by
  let _ := Fintype.ofFinite β
  have hsum : Tendsto (fun i => ∑ x, |F i x - c|) L (𝓝 0) := by
    have := tendsto_finsetSum (Finset.univ : Finset β) fun x _ =>
      ((hF x).sub_const c).abs
    simpa using this
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) hsum
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (f := fun x => |F i x - c|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ _)

variable {A : Type*} [Group A] [Finite A] {ι : Type*} {K : ι → Type*} [∀ i, Group (K i)]
  [∀ i, Finite (K i)] (e : ∀ i, A →* K i) (hinj : ∀ i, Function.Injective (e i))
  (hcen : ∀ i, (e i).range ≤ center (K i)) (hcomm : ∀ i, commutator (K i) ≤ (e i).range)

include hinj hcomm in
/-- **Browning (10), equidistributed case.** If `H₀ = A` (every member of Browning's filter is
all of `A`) and every `H ≤ A` is bounded or divergent, then for any `φ i, ψ i` and any `a`,
`solCount_i a / |K i|² → 1 / |A|`. -/
theorem tendsto_solCount_div (L : Filter ι)
    (hdich : ∀ H : Subgroup A, H ∈ boundedZbar e hcen ∨
      Tendsto (fun i => zbarIndex e hcen i H) L atTop)
    (htop : ∀ H ∈ boundedZbar e hcen, H = ⊤) (φ ψ : ∀ i, K i →* A) (a : A) :
    Tendsto (fun i => (solCount (e i) (φ i) (ψ i) a : ℝ) / (Nat.card (K i) : ℝ) ^ 2) L
      (𝓝 (1 / Nat.card A)) := by
  let _ := Fintype.ofFinite A
  set s : ι → A → ℝ := fun i b => (solCount (e i) (φ i) (ψ i) b : ℝ) / (Nat.card (K i) : ℝ) ^ 2
  have hT : Tendsto (fun i => ∑ h : A, (s i a - s i (a * h))) L (𝓝 0) := by
    have := tendsto_finsetSum (Finset.univ : Finset A) fun h _ =>
      tendsto_solCount_sub e hcen hcomm L hdich (h := h)
        (fun H hH => by rw [htop H hH]; exact mem_top h) φ ψ a
    simpa [s, sub_div] using this
  have hone : ∀ i, ∑ b, s i b = 1 := by
    intro i
    have hK : (0 : ℝ) < (Nat.card (K i) : ℝ) ^ 2 := by
      have : 0 < Nat.card (K i) := Nat.card_pos
      positivity
    simp only [s, ← Finset.sum_div]
    rw [div_eq_one_iff_eq hK.ne']
    exact_mod_cast sum_solCount (e i) (hinj i) (hcomm i) (φ i) (ψ i)
  have hA : (0 : ℝ) < Nat.card A := by exact_mod_cast Nat.card_pos
  have heq : ∀ i, s i a = ((∑ h : A, (s i a - s i (a * h))) + 1) / Nat.card A := by
    intro i
    have hr : ∑ h : A, s i (a * h) = ∑ h : A, s i (Equiv.mulLeft a h) := rfl
    rw [Finset.sum_sub_distrib, hr, Equiv.sum_comp (Equiv.mulLeft a) (s i), hone i,
      Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul]
    field_simp
    ring
  refine Tendsto.congr (fun i => (heq i).symm) ?_
  simpa using (hT.add_const 1).div_const (Nat.card A : ℝ)

end Limit

section Central

/-! ### Groups with central kernel: `commProb X = #{commuting lifts} / |Γ|²` -/

variable {X : Type*} [Group X] {Γ : Type*} [Group Γ] (ρ : X →* Γ) (hρ : ρ.ker ≤ center X)
  (s : Γ → X) (hs : ∀ γ, ρ (s γ) = γ)

theorem commute_mul_center_iff {x y z w : X} (hz : z ∈ center X) (hw : w ∈ center X) :
    Commute (x * z) (y * w) ↔ Commute x y := by
  have cz : ∀ u : X, Commute z u := fun u => ((mem_center_iff.mp hz) u).symm
  have cw : ∀ u : X, Commute w u := fun u => ((mem_center_iff.mp hw) u).symm
  refine ⟨fun h => ?_, fun h => (h.mul_left (cz y)).mul_right (cw (x * z)).symm⟩
  have h1 : Commute x (y * w) := by
    simpa using h.mul_left (cz (y * w)).inv_left
  simpa using h1.mul_right (cw x).inv_left.symm

include hs in
/-- `X ≃ Γ × ker ρ`, `x ↦ (ρ x, s(ρ x)⁻¹ x)`. -/
noncomputable def sectionEquiv : X ≃ Γ × ρ.ker where
  toFun x := (ρ x, ⟨(s (ρ x))⁻¹ * x, by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hs, inv_mul_cancel]⟩)
  invFun u := s u.1 * u.2
  left_inv x := by simp
  right_inv u := by
    have h1 : ρ (s u.1 * u.2) = u.1 := by rw [map_mul, hs, (MonoidHom.mem_ker).mp u.2.2, mul_one]
    ext
    · exact h1
    · simp [h1]

include hρ hs in
/-- Commuting pairs of `X`, when `ker ρ` is central: `|ker ρ|²` times the commuting lifts. -/
theorem card_commute_eq_of_central :
    Nat.card {p : X × X // Commute p.1 p.2} =
      Nat.card {q : Γ × Γ // Commute (s q.1) (s q.2)} * Nat.card ρ.ker ^ 2 := by
  let E := sectionEquiv ρ s hs
  have key : ∀ x : X, x = s (E x).1 * (E x).2 := fun x => (E.left_inv x).symm
  let F : {p : X × X // Commute p.1 p.2} ≃
      {q : Γ × Γ // Commute (s q.1) (s q.2)} × (ρ.ker × ρ.ker) :=
    { toFun := fun p => (⟨((E p.1.1).1, (E p.1.2).1), by
          have h := p.2
          rw [key p.1.1, key p.1.2] at h
          exact (commute_mul_center_iff (hρ (E p.1.1).2.2) (hρ (E p.1.2).2.2)).mp h⟩,
        ((E p.1.1).2, (E p.1.2).2))
      invFun := fun u => ⟨(s u.1.1.1 * u.2.1, s u.1.1.2 * u.2.2),
        (commute_mul_center_iff (hρ u.2.1.2) (hρ u.2.2.2)).mpr u.1.2⟩
      left_inv := fun p => by
        ext
        · exact (key p.1.1).symm
        · exact (key p.1.2).symm
      right_inv := fun u => by
        have h1 := E.right_inv (u.1.1.1, u.2.1)
        have h2 := E.right_inv (u.1.1.2, u.2.2)
        ext <;> simp only [E] at h1 h2 ⊢
        · exact congrArg Prod.fst h1
        · exact congrArg Prod.fst h2
        · exact congrArg (fun v => (v.2 : X)) h1
        · exact congrArg (fun v => (v.2 : X)) h2 }
  rw [Nat.card_congr F, Nat.card_prod, Nat.card_prod, sq]

include hρ hs in
/-- `commProb X = #{(γ, δ) : s γ, s δ commute} / |Γ|²` when `ρ` is onto with central kernel. -/
theorem commProb_eq_of_central [Finite X] (hsurj : Function.Surjective ρ) :
    ((commProb X : ℚ) : ℝ) =
      (Nat.card {q : Γ × Γ // Commute (s q.1) (s q.2)} : ℝ) / (Nat.card Γ : ℝ) ^ 2 := by
  have hX : Nat.card X = Nat.card ρ.ker * Nat.card Γ := by
    rw [← card_mul_index ρ.ker, index_ker, ρ.range_eq_top_of_surjective hsurj, card_top]
  have hK : 0 < Nat.card ρ.ker := Nat.card_pos
  rw [commProb_def, card_commute_eq_of_central ρ hρ s hs, hX]
  push_cast
  rw [mul_pow]
  field_simp

end Central

section Quotient

/-! ### The quotient `G / K'` -/

variable {G : Type*} [Group G] {Γ : Type*} [Group Γ] (π : G →* Γ) {A : Type*} [Group A]
  (e : A →* π.ker)

/-- `K' = e(A)` as a subgroup of `G`. -/
def kerComm : Subgroup G :=
  e.range.map π.ker.subtype

theorem mem_kerComm {x : G} : x ∈ kerComm π e ↔ ∃ a, (e a : G) = x := by
  simp [kerComm]

theorem kerComm_le : kerComm π e ≤ π.ker := by
  rintro _ ⟨y, -, rfl⟩
  exact y.2

/-- Under trivial action, `K'` is normal in `G`. -/
theorem kerComm_normal (htriv : TrivialAction π.ker e) : (kerComm π e).Normal := by
  refine ⟨fun n hn g => ?_⟩
  obtain ⟨a, rfl⟩ := (mem_kerComm π e).mp hn
  obtain ⟨b, hb⟩ := htriv g⁻¹ (e a)
  refine (mem_kerComm π e).mpr ⟨b * a, ?_⟩
  rw [map_mul, Subgroup.coe_mul, hb]
  simp only [conjDev, inv_inv]
  group

variable {π e} [(kerComm π e).Normal]

variable (π e) in
/-- `G / K' → Γ`, induced by `π`. -/
def liftQuot : G ⧸ kerComm π e →* Γ :=
  QuotientGroup.lift (kerComm π e) π (kerComm_le π e)

variable (hcen : e.range ≤ center π.ker) (htriv : TrivialAction π.ker e)

include hcen htriv in
/-- Under trivial action, `K / K'` is central in `G / K'`. -/
theorem ker_liftQuot_le_center : (liftQuot π e).ker ≤ center (G ⧸ kerComm π e) := by
  intro x hx
  obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective x
  have hk : π k = 1 := hx
  rw [mem_center_iff]
  intro y
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
  rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
  obtain ⟨a, ha⟩ := htriv g ⟨k, hk⟩
  have hc := coe_mul_comm_of_mem_range π.ker e hcen a ⟨k, hk⟩
  have h1 : (g * k)⁻¹ * (k * g) = k⁻¹ * (conjDev g k * k) := by
    simp only [conjDev]; group
  rw [h1, ← ha, ← hc, inv_mul_cancel_left]
  exact (mem_kerComm π e).mpr ⟨a, rfl⟩

omit [(kerComm π e).Normal] in
theorem commute_mk_iff (N : Subgroup G) [N.Normal] (g h : G) :
    Commute (g : G ⧸ N) (h : G ⧸ N) ↔ g⁻¹ * h⁻¹ * g * h ∈ N := by
  rw [Commute, SemiconjBy, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq,
    ← inv_mem_iff]
  have : ((g * h)⁻¹ * (h * g))⁻¹ = g⁻¹ * h⁻¹ * g * h := by group
  rw [this]

include hcen htriv in
/-- **`commProb (G / K')`** under trivial action and `π` onto: the proportion of `(γ, δ)` whose
chosen lifts have `g⁻¹ h⁻¹ g h ∈ K'`. -/
theorem commProb_quot_eq [Finite G] (hπ : Function.Surjective π) :
    ((commProb (G ⧸ kerComm π e) : ℚ) : ℝ) =
      (Nat.card {q : Γ × Γ // ∃ a, (e a : G) = (Function.surjInv hπ q.1)⁻¹ *
        (Function.surjInv hπ q.2)⁻¹ * Function.surjInv hπ q.1 * Function.surjInv hπ q.2} : ℝ) /
        (Nat.card Γ : ℝ) ^ 2 := by
  have hs : ∀ γ, liftQuot π e ((Function.surjInv hπ γ : G) : G ⧸ kerComm π e) = γ :=
    fun γ => Function.surjInv_eq hπ γ
  have hsurj : Function.Surjective (liftQuot π e) := fun γ => ⟨_, hs γ⟩
  rw [commProb_eq_of_central (liftQuot π e) (ker_liftQuot_le_center hcen htriv) _ hs hsurj]
  have hc : Nat.card {q : Γ × Γ // Commute
      ((Function.surjInv hπ q.1 : G) : G ⧸ kerComm π e) (Function.surjInv hπ q.2 : G)} =
      Nat.card {q : Γ × Γ // ∃ a, (e a : G) = (Function.surjInv hπ q.1)⁻¹ *
        (Function.surjInv hπ q.2)⁻¹ * Function.surjInv hπ q.1 * Function.surjInv hπ q.2} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun q => by rw [commute_mk_iff, mem_kerComm])
  rw [hc]

end Quotient

section Sequence

/-! ### Along a sequence: `commProb (G i) → |S| / (|Γ|² |A|)` -/

variable {Γ : Type*} [Group Γ] [Finite Γ] {A : Type*} [Group A] [Finite A]
  {G : ℕ → Type*} [∀ i, Group (G i)] [∀ i, Finite (G i)]
  (π : ∀ i, G i →* Γ) (hπ : ∀ i, Function.Surjective (π i)) (e : ∀ i, A →* (π i).ker)

/-- `g⁻¹ h⁻¹ g h` for the chosen lifts `g, h` of `γ, δ`. -/
noncomputable def liftComm (i : ℕ) (γ δ : Γ) : G i :=
  (Function.surjInv (hπ i) γ)⁻¹ * (Function.surjInv (hπ i) δ)⁻¹ * Function.surjInv (hπ i) γ *
    Function.surjInv (hπ i) δ

omit [Finite Γ] [∀ i, Finite (G i)] in
include hπ in
theorem card_eq_card_ker_mul (i : ℕ) : Nat.card (G i) = Nat.card (π i).ker * Nat.card Γ := by
  rw [← card_mul_index (π i).ker, index_ker, (π i).range_eq_top_of_surjective (hπ i), card_top]

variable (hinj : ∀ i, Function.Injective (e i)) (hcen : ∀ i, (e i).range ≤ center (π i).ker)
  (hcomm : ∀ i, commutator (π i).ker ≤ (e i).range) (htriv : ∀ i, TrivialAction (π i).ker (e i))

omit [Finite Γ] in
open Classical in
include hinj hcen hcomm htriv in
/-- **Browning (10).** Under trivial action and `H₀ = A`, the normalised count over `(γ, δ)`
is asymptotically `1 / |A|` if `g⁻¹ h⁻¹ g h ∈ K'` and `0` otherwise. -/
theorem tendsto_pairCount_div_sub
    (hdich : ∀ H : Subgroup A, H ∈ boundedZbar e hcen ∨
      Tendsto (fun i => zbarIndex e hcen i H) atTop atTop)
    (htop : ∀ H ∈ boundedZbar e hcen, H = ⊤) (γ δ : Γ) :
    Tendsto (fun i => (pairCount π i γ δ : ℝ) / (Nat.card (π i).ker : ℝ) ^ 2 -
      (if ∃ a, (e i a : G i) = liftComm π hπ i γ δ then 1 / (Nat.card A : ℝ) else 0)) atTop
      (𝓝 0) := by
  let g := fun i => Function.surjInv (hπ i) γ
  let h := fun i => Function.surjInv (hπ i) δ
  let F : ℕ → A → ℝ := fun i a => (solCount (e i) (devA (hcen i) (htriv i) (hinj i) (g i))
    (invDevA (hcen i) (htriv i) (hinj i) (h i)) a : ℝ) / (Nat.card (π i).ker : ℝ) ^ 2
  have hF : ∀ a, Tendsto (fun i => F i a) atTop (𝓝 (1 / Nat.card A)) := fun a =>
    tendsto_solCount_div e hinj hcen hcomm atTop hdich htop _ _ a
  let b : ℕ → A := fun i =>
    if hb : ∃ a, (e i a : G i) = liftComm π hπ i γ δ then hb.choose else 1
  have hFb := ((tendsto_apply_of_finite hF b).sub_const (1 / (Nat.card A : ℝ))).norm
  rw [sub_self, norm_zero] at hFb
  refine squeeze_zero_norm (fun i => ?_) hFb
  rw [pairCount_eq π hπ]
  by_cases hb : ∃ a, (e i a : G i) = liftComm π hπ i γ δ
  · have hbi : b i = hb.choose := dite_eq_left_of_eq_true (eq_true hb)
    rw [card_commuteIn_eq_solCount (hcen i) (htriv i) (hinj i) _ _ (b i)
      (by rw [hbi]; exact hb.choose_spec), ]
    simp only [hb, ↓reduceIte, le_refl, F, g, h]
  · rw [card_commuteIn_eq_zero (hcen i) (htriv i) (hcomm i) _ _ fun a ha => hb ⟨a, ha⟩]
    simp [hb]

omit [Finite Γ] in
include hπ in
theorem commProb_eq_sum_pairCount [Fintype Γ] (i : ℕ) :
    ((commProb (G i) : ℚ) : ℝ) = ∑ γ : Γ, ∑ δ : Γ,
      (pairCount π i γ δ : ℝ) / (Nat.card (π i).ker : ℝ) ^ 2 / (Nat.card Γ : ℝ) ^ 2 := by
  rw [commProb_def, card_commute_eq_sum_pairCount π i, card_eq_card_ker_mul π hπ i]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun δ _ => ?_
  rw [div_div, mul_pow]

open Classical in
include hinj hcen hcomm htriv in
/-- **Browning §4.2, trivial-action endgame.** Under trivial action and `H₀ = A`, if the pairs
`(γ, δ)` with `g⁻¹ h⁻¹ g h ∈ K'` form a fixed set `S`, then
`commProb (G i) → |S| / (|Γ|² |A|)`. -/
theorem tendsto_commProb_of_trivial
    (hdich : ∀ H : Subgroup A, H ∈ boundedZbar e hcen ∨
      Tendsto (fun i => zbarIndex e hcen i H) atTop atTop)
    (htop : ∀ H ∈ boundedZbar e hcen, H = ⊤) (S : Finset (Γ × Γ))
    (hS : ∀ i γ δ, (γ, δ) ∈ S ↔ ∃ a, (e i a : G i) = liftComm π hπ i γ δ) :
    Tendsto (fun i => ((commProb (G i) : ℚ) : ℝ)) atTop
      (𝓝 ((S.card : ℝ) / ((Nat.card Γ : ℝ) ^ 2 * Nat.card A))) := by
  let _ := Fintype.ofFinite Γ
  have hlim : ∀ γ δ : Γ, Tendsto
      (fun i => (pairCount π i γ δ : ℝ) / (Nat.card (π i).ker : ℝ) ^ 2 / (Nat.card Γ : ℝ) ^ 2)
      atTop (𝓝 ((if (γ, δ) ∈ S then 1 / (Nat.card A : ℝ) else 0) / (Nat.card Γ : ℝ) ^ 2)) := by
    intro γ δ
    refine Tendsto.div_const ?_ _
    have h := (tendsto_pairCount_div_sub π hπ e hinj hcen hcomm htriv hdich htop γ δ).add_const
      (if (γ, δ) ∈ S then 1 / (Nat.card A : ℝ) else 0)
    rw [zero_add] at h
    refine h.congr fun i => ?_
    simp only [hS i γ δ, sub_add_cancel]
  have hsum := tendsto_finsetSum (Finset.univ : Finset Γ) fun γ _ =>
    tendsto_finsetSum (Finset.univ : Finset Γ) fun δ _ => hlim γ δ
  rw [show (S.card : ℝ) / ((Nat.card Γ : ℝ) ^ 2 * Nat.card A) = ∑ γ : Γ, ∑ δ : Γ,
      (if (γ, δ) ∈ S then 1 / (Nat.card A : ℝ) else 0) / (Nat.card Γ : ℝ) ^ 2 by
    rw [← Fintype.sum_prod_type (f := fun q : Γ × Γ =>
      (if q ∈ S then 1 / (Nat.card A : ℝ) else 0) / (Nat.card Γ : ℝ) ^ 2), ← Finset.sum_div,
      Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    field_simp]
  exact hsum.congr fun i => (commProb_eq_sum_pairCount π hπ i).symm

end Sequence

section Final

/-! ### The endgame after extraction -/

universe u

variable {A : Type*} [Group A] {K : ℕ → Type*} [∀ i, Group (K i)] (e : ∀ i, A →* K i)
  (hcen : ∀ i, (e i).range ≤ center (K i))

/-- `H₀ = A` in the strong form: every proper `H < A` has `[K i : Z̄(K i / e H)] → ∞`. Gives
both hypotheses of `tendsto_solCount_div`, and passes to subsequences
(`forall_ne_top_tendsto_comp`). -/
theorem dich_of_forall_ne_top (hcomm : ∀ i, commutator (K i) ≤ (e i).range)
    (hinf : ∀ H : Subgroup A, H ≠ ⊤ → Tendsto (fun i => zbarIndex e hcen i H) atTop atTop) :
    (∀ H : Subgroup A, H ∈ boundedZbar e hcen ∨
      Tendsto (fun i => zbarIndex e hcen i H) atTop atTop) ∧
    ∀ H ∈ boundedZbar e hcen, H = ⊤ := by
  refine ⟨fun H => ?_, fun H hH => ?_⟩
  · by_cases hH : H = ⊤
    · exact Or.inl (hH ▸ top_mem_boundedZbar e hcen hcomm)
    · exact Or.inr (hinf H hH)
  · by_contra hne
    obtain ⟨B, hB⟩ := hH
    obtain ⟨i, hi⟩ := ((hinf H hne).eventually_gt_atTop B).exists
    exact absurd (hB ⟨i, rfl⟩) (not_le.mpr hi)

theorem forall_ne_top_tendsto_comp
    (hinf : ∀ H : Subgroup A, H ≠ ⊤ → Tendsto (fun i => zbarIndex e hcen i H) atTop atTop)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) (H : Subgroup A) (hH : H ≠ ⊤) :
    Tendsto (fun n => zbarIndex (fun n => e (φ n)) (fun n => hcen (φ n)) n H) atTop atTop :=
  (hinf H hH).comp hφ.tendsto_atTop

variable {Γ : Type*} [Group Γ] [Finite Γ] [Finite A] {G : ℕ → Type u} [∀ i, Group (G i)]
  [∀ i, Finite (G i)] (π : ∀ i, G i →* Γ) (hπ : ∀ i, Function.Surjective (π i))
  (e : ∀ i, A →* (π i).ker) (hinj : ∀ i, Function.Injective (e i))
  (hcen : ∀ i, (e i).range ≤ center (π i).ker)
  (hcomm : ∀ i, commutator (π i).ker ≤ (e i).range) (htriv : ∀ i, TrivialAction (π i).ker (e i))

include hπ hinj hcomm htriv in
/-- **Browning §4.2 endgame (trivial action, `H₀ = K'`).** If `G i` acts trivially on
`K i / K i'` and every proper `H < K'` has `[K i : Z̄(K i / H)] → ∞`, then along a subsequence
`commProb (G i) → commProb (G i₀ / K i₀') / |K'|` for a fixed `i₀`. -/
theorem exists_subseq_tendsto_commProb_of_trivial
    (hinf : ∀ H : Subgroup A, H ≠ ⊤ → Tendsto (fun i => zbarIndex e hcen i H) atTop atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (H : Type u) (_ : Group H),
      Tendsto (fun n => ((commProb (G (φ n)) : ℚ) : ℝ)) atTop
        (𝓝 (((commProb H : ℚ) : ℝ) / Nat.card A)) := by
  classical
  let _ := Fintype.ofFinite Γ
  let Sf : ℕ → Finset (Γ × Γ) := fun i =>
    Finset.univ.filter fun q => ∃ a, (e i a : G i) = liftComm π hπ i q.1 q.2
  obtain ⟨φ, hφ, S, hS⟩ := exists_subseq_const Sf
  obtain ⟨hd, ht⟩ := dich_of_forall_ne_top (fun n => e (φ n)) (fun n => hcen (φ n))
    (fun n => hcomm (φ n)) (forall_ne_top_tendsto_comp e hcen hinf hφ)
  have hlim := tendsto_commProb_of_trivial (fun n => π (φ n)) (fun n => hπ (φ n))
    (fun n => e (φ n)) (fun n => hinj (φ n)) (fun n => hcen (φ n)) (fun n => hcomm (φ n))
    (fun n => htriv (φ n)) hd ht S (fun n γ δ => by
      rw [← hS n]
      exact Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _)))
  have := kerComm_normal (π (φ 0)) (e (φ 0)) (htriv (φ 0))
  refine ⟨φ, hφ, G (φ 0) ⧸ kerComm (π (φ 0)) (e (φ 0)), inferInstance, ?_⟩
  rw [commProb_quot_eq (hcen (φ 0)) (htriv (φ 0)) (hπ (φ 0))]
  convert hlim using 2
  rw [div_div]
  congr 2
  rw [← hS 0, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp only [Sf, liftComm]
  congr

end Final

end MathlibExt.GroupTheory.BrowningCommProb
