/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic

@[expose] public section

set_option autoImplicit false

/-!
# Orbit sums of a sum over a finite set of maps closed under composition

Let `G` be a finite set of maps `E → E`, and call `a` a left permutation of `G` (`LeftPerm`) when
it is injective and `a ∘ b ∈ G` for every `b ∈ G`. For a function
`P = Σ_k c_k m_k`, the average `Σ_{g ∈ G} P(g y)` depends only on the *orbit sums* of the
coefficients: if each term satisfies `m_k(z) = s_k · ρ_{O_k}(w_k z)` for a witness `w_k` that
is a left permutation of `G`, then

  `Σ_{g ∈ G} Σ_k c_k m_k(g y) = Σ_O (Σ_{k : O_k = O} c_k s_k) · Σ_{g ∈ G} ρ_O(g y)`.

This is the soundness step of the orbit-sum check of the class B certificates: the generator
certificate is expanded term by term, each monomial is sent to its orbit representative by a
symmetry, and only the orbit sums are compared. No group element is ever applied to the data.
-/

open Finset

namespace D4Packing.Capture.OrbitSum

variable {E : Type*}

/-- `a` permutes `G` by left composition: it is injective and `a ∘ b ∈ G` for `b ∈ G`. -/
def LeftPerm (G : Finset (E → E)) (a : E → E) : Prop :=
  Function.Injective a ∧ ∀ b ∈ G, a ∘ b ∈ G

lemma LeftPerm.comp {G : Finset (E → E)} {a a' : E → E} (h : LeftPerm G a)
    (h' : LeftPerm G a') : LeftPerm G (a ∘ a') :=
  ⟨h.1.comp h'.1, fun b hb => h.2 _ (h'.2 b hb)⟩

lemma leftPerm_id (G : Finset (E → E)) : LeftPerm G id :=
  ⟨Function.injective_id, fun _ hb => hb⟩

/-- Left composition by `a` maps `G` onto `G`. -/
theorem image_comp_eq [DecidableEq (E → E)] {G : Finset (E → E)} {a : E → E}
    (ha : LeftPerm G a) : G.image (fun b => a ∘ b) = G := by
  have hsub : G.image (fun b => a ∘ b) ⊆ G := by
    intro x hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hx
    exact ha.2 b hb
  have hinjOn : Set.InjOn (fun b => a ∘ b) (G : Set (E → E)) := by
    intro b _ b' _ h
    funext z
    exact ha.1 (congrFun h z)
  refine Finset.eq_of_subset_of_card_le hsub ?_
  rw [Finset.card_image_of_injOn hinjOn]

/-- Reindexing: `Σ_{b ∈ G} f(a (b y)) = Σ_{b ∈ G} f(b y)` when `a` permutes `G`. -/
theorem sum_comp_left {G : Finset (E → E)} {a : E → E} (ha : LeftPerm G a) (f : E → ℝ) (y : E) :
    ∑ b ∈ G, f (a (b y)) = ∑ b ∈ G, f (b y) := by
  classical
  have hinjOn : Set.InjOn (fun b => a ∘ b) (G : Set (E → E)) := by
    intro b _ b' _ h
    funext z
    exact ha.1 (congrFun h z)
  have h := Finset.sum_image (f := fun b : E → E => f (b y)) hinjOn
  rw [image_comp_eq ha] at h
  exact h.symm

/-- **Orbit sums.** If every term `m_k` is `s_k` times the representative `ρ_{O_k}` after a
witness `w_k` that permutes `G`, the `G`-sum of `Σ_k c_k m_k` is the orbit-sum combination of
the `G`-sums of the representatives. -/
theorem sum_orbit {ι κ : Type*} [DecidableEq κ] (G : Finset (E → E))
    (T : Finset ι) (c s : ι → ℝ) (m : ι → E → ℝ) (ρ : κ → E → ℝ) (O : ι → κ)
    (w : ι → E → E) (hw : ∀ k ∈ T, LeftPerm G (w k))
    (hm : ∀ k ∈ T, ∀ z, m k z = s k * ρ (O k) (w k z)) (y : E) :
    ∑ g ∈ G, ∑ k ∈ T, c k * m k (g y) =
      ∑ o ∈ T.image O, (∑ k ∈ T with O k = o, c k * s k) * ∑ g ∈ G, ρ o (g y) := by
  rw [Finset.sum_comm]
  have hk : ∀ k ∈ T, ∑ g ∈ G, c k * m k (g y) = c k * s k * ∑ g ∈ G, ρ (O k) (g y) := by
    intro k hkT
    have : ∀ g ∈ G, c k * m k (g y) = c k * s k * ρ (O k) (w k (g y)) := by
      intro g _
      rw [hm k hkT]
      rw [mul_assoc]
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum]
    congr 1
    exact sum_comp_left (hw k hkT) (ρ (O k)) y
  rw [Finset.sum_congr rfl hk]
  rw [← Finset.sum_fiberwise_of_maps_to (g := O) (t := T.image O)
    (fun k hk => Finset.mem_image_of_mem O hk)]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [(Finset.mem_filter.1 hk).2]

/-- If every orbit sum vanishes, so does the `G`-sum. -/
theorem sum_orbit_eq_zero {ι κ : Type*} [DecidableEq κ] (G : Finset (E → E))
    (T : Finset ι) (c s : ι → ℝ) (m : ι → E → ℝ) (ρ : κ → E → ℝ) (O : ι → κ)
    (w : ι → E → E) (hw : ∀ k ∈ T, LeftPerm G (w k))
    (hm : ∀ k ∈ T, ∀ z, m k z = s k * ρ (O k) (w k z))
    (h0 : ∀ o, ∑ k ∈ T with O k = o, c k * s k = 0) (y : E) :
    ∑ g ∈ G, ∑ k ∈ T, c k * m k (g y) = 0 := by
  rw [sum_orbit G T c s m ρ O w hw hm y]
  exact Finset.sum_eq_zero fun o _ => by rw [h0 o, zero_mul]

/-! ### Families closed under left composition -/

/-- `a` permutes the family `G` by left composition: `a ∘ G k = G (π k)` for a permutation `π`
of the indices. Unlike `LeftPerm`, the family may repeat maps. -/
def FamPerm {N : ℕ} (G : Fin N → E → E) (a : E → E) : Prop :=
  ∃ π : Equiv.Perm (Fin N), ∀ k, a ∘ G k = G (π k)

lemma FamPerm.comp {N : ℕ} {G : Fin N → E → E} {a a' : E → E} (h : FamPerm G a)
    (h' : FamPerm G a') : FamPerm G (a ∘ a') := by
  obtain ⟨π, hπ⟩ := h
  obtain ⟨π', hπ'⟩ := h'
  refine ⟨π'.trans π, fun k => ?_⟩
  rw [Function.comp_assoc, hπ' k, hπ]
  rfl

lemma famPerm_id {N : ℕ} (G : Fin N → E → E) : FamPerm G id :=
  ⟨Equiv.refl _, fun _ => rfl⟩

/-- Reindexing a family: `Σ_k f(a (G_k y)) = Σ_k f(G_k y)` when `a` permutes it. -/
theorem sum_fam_comp_left {N : ℕ} {G : Fin N → E → E} {a : E → E} (ha : FamPerm G a)
    (f : E → ℝ) (y : E) : ∑ k, f (a (G k y)) = ∑ k, f (G k y) := by
  obtain ⟨π, hπ⟩ := ha
  have : ∀ k, f (a (G k y)) = f (G (π k) y) := fun k => by rw [← hπ k]; rfl
  rw [Finset.sum_congr rfl fun k _ => this k]
  exact Equiv.sum_comp π (fun j => f (G j y))

/-- **Orbit sums over a family.** As `sum_orbit`, for a family `G` closed under the witnesses. -/
theorem sum_orbit_fam {ι κ : Type*} [DecidableEq κ] {N : ℕ} (G : Fin N → E → E)
    (T : Finset ι) (c s : ι → ℝ) (m : ι → E → ℝ) (ρ : κ → E → ℝ) (O : ι → κ)
    (w : ι → E → E) (hw : ∀ k ∈ T, FamPerm G (w k))
    (hm : ∀ k ∈ T, ∀ z, m k z = s k * ρ (O k) (w k z)) (y : E) :
    ∑ g, ∑ k ∈ T, c k * m k (G g y) =
      ∑ o ∈ T.image O, (∑ k ∈ T with O k = o, c k * s k) * ∑ g, ρ o (G g y) := by
  rw [Finset.sum_comm]
  have hk : ∀ k ∈ T, ∑ g, c k * m k (G g y) = c k * s k * ∑ g, ρ (O k) (G g y) := by
    intro k hkT
    have : ∀ g ∈ (Finset.univ : Finset (Fin N)),
        c k * m k (G g y) = c k * s k * ρ (O k) (w k (G g y)) := by
      intro g _
      rw [hm k hkT, mul_assoc]
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum]
    congr 1
    exact sum_fam_comp_left (hw k hkT) (ρ (O k)) y
  rw [Finset.sum_congr rfl hk]
  rw [← Finset.sum_fiberwise_of_maps_to (g := O) (t := T.image O)
    (fun k hk => Finset.mem_image_of_mem O hk)]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [(Finset.mem_filter.1 hk).2]

/-! ### Signed permutations of coordinates -/

/-- A signed permutation of `n` coordinates, as data: `(σ·y)_c = ± y_{p c}`, with sign `−` when
`neg c`. -/
structure SPerm (n : ℕ) where
  /-- The coordinate read at `c`. -/
  p : Fin n → Fin n
  /-- Whether the coordinate is negated. -/
  neg : Fin n → Bool
  deriving DecidableEq

namespace SPerm

variable {n : ℕ}

/-- The action on points: `(σ·y)_c = ± y_{p c}`. -/
def act (σ : SPerm n) (y : Fin n → ℝ) : Fin n → ℝ :=
  fun c => if σ.neg c then -y (σ.p c) else y (σ.p c)

/-- The data of `σ.act ∘ τ.act`. -/
def comp (σ τ : SPerm n) : SPerm n :=
  ⟨fun c => τ.p (σ.p c), fun c => xor (σ.neg c) (τ.neg (σ.p c))⟩

lemma act_comp (σ τ : SPerm n) (y : Fin n → ℝ) : σ.act (τ.act y) = (σ.comp τ).act y := by
  funext c
  simp only [act, comp]
  rcases Bool.eq_false_or_eq_true (σ.neg c) with h1 | h1 <;>
    rcases Bool.eq_false_or_eq_true (τ.neg (σ.p c)) with h2 | h2 <;> simp [h1, h2]

lemma act_injective (σ : SPerm n) (hp : Function.Surjective σ.p) : Function.Injective σ.act := by
  intro y y' h
  funext d
  obtain ⟨c, rfl⟩ := hp d
  have := congrFun h c
  simp only [act] at this
  split_ifs at this
  · exact neg_inj.1 this
  · exact this

/-- The identity. -/
def id' : SPerm n := ⟨id, fun _ => false⟩

lemma act_id' (y : Fin n → ℝ) : (id' : SPerm n).act y = y := by
  funext c
  simp [act, id']

/-- A signed permutation from two codes: `p c` is the `c`-th `w`-bit field of `P` (reduced mod
`n`) and the sign of `c` is bit `c` of `S`. Kernel evaluation uses only `Nat` arithmetic. -/
def ofCode (n : ℕ) [NeZero n] (w P S : ℕ) : SPerm n :=
  ⟨fun c => Fin.ofNat n ((P >>> (w * c.val)) % 2 ^ w), fun c => S.testBit c.val⟩

/-- A table `I` of indices below `N` with inverse `J`, and `t ∘ F k = F (I k)`: then `t` permutes
the family `k ↦ (F k).act`. All hypotheses are bounded `Nat` statements that `decide` checks
(entrywise, since the derived `DecidableEq` of `SPerm` does not reduce in the kernel). -/
theorem famPerm_of_table {N : ℕ} [NeZero N] (F : ℕ → SPerm n) (t : SPerm n) (I J : ℕ → ℕ)
    (hI : ∀ k < N, I k < N) (hJ : ∀ k < N, J k < N) (hJI : ∀ k < N, J (I k) = k)
    (hIJ : ∀ k < N, I (J k) = k)
    (h : ∀ k < N, ∀ c,
      (t.comp (F k)).p c = (F (I k)).p c ∧ (t.comp (F k)).neg c = (F (I k)).neg c) :
    FamPerm (fun k : Fin N => (F k).act) t.act := by
  let π : Equiv.Perm (Fin N) :=
    { toFun := fun k => ⟨I k, hI k k.2⟩
      invFun := fun k => ⟨J k, hJ k k.2⟩
      left_inv := fun k => Fin.ext (hJI k k.2)
      right_inv := fun k => Fin.ext (hIJ k k.2) }
  refine ⟨π, fun k => ?_⟩
  funext y
  change t.act ((F k).act y) = (F (I k)).act y
  rw [act_comp]
  funext c
  simp only [act, (h k k.2 c).1, (h k k.2 c).2]

/-- The finite set of maps of a list of signed permutations. -/
noncomputable def toFinset (L : List (SPerm n)) : Finset ((Fin n → ℝ) → (Fin n → ℝ)) := by
  classical
  exact (L.map act).toFinset

lemma mem_toFinset {L : List (SPerm n)} {σ : SPerm n} (h : σ ∈ L) : σ.act ∈ toFinset L := by
  classical
  simp only [toFinset, List.mem_toFinset, List.mem_map]
  exact ⟨σ, h, rfl⟩

/-- A signed permutation `t` with surjective `p` that maps the list `L` into itself by left
composition is a left permutation of its maps. The closure is witnessed by an index map. -/
theorem leftPerm_of_closed (L : List (SPerm n)) (t : SPerm n) (hp : Function.Surjective t.p)
    (hcl : ∀ σ ∈ L, t.comp σ ∈ L) : LeftPerm (toFinset L) t.act := by
  classical
  refine ⟨act_injective t hp, fun b hb => ?_⟩
  simp only [toFinset, List.mem_toFinset, List.mem_map] at hb
  obtain ⟨σ, hσ, rfl⟩ := hb
  have : t.act ∘ σ.act = (t.comp σ).act := funext fun y => act_comp t σ y
  rw [this]
  exact mem_toFinset (hcl σ hσ)

end SPerm

end D4Packing.Capture.OrbitSum
