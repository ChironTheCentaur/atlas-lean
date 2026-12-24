/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.PlusStateDLRConsistency
public import PhyslibExt.CondensedMatter.IsingModel.GKS
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Site-plane reflection positivity of the free Ising state on `ℤ^d`

Z. Qiu, *Universal rotational invariance of three-dimensional spin models* (arXiv:2612.26587),
Section `sec:models`: "For a site plane `b·x = k`, `k ∈ ℤ`, with `b` a signed coordinate or
face-diagonal vector, each nearest-neighbour step changes `b·x` by at most one. Conditionally on the
spins on the plane the two open halves are independent reflected copies. Thus for a bounded
observable `F` on the closed half we get `𝔼[(Θ F̄) F] = 𝔼|𝔼(F | S_plane)|² ≥ 0`."

This file proves that statement for the free-boundary box measures `freeMeasure d n β h` on
`Λ_n = [-n, n]^d` and for their chosen weak limit `freeState d β h`, for every real `β` and `h`
and every *site reflection* of `ℤ^d` (`SiteReflection`): an involution `θ` of the sites preserving
adjacency and every box `Λ_n`, with an integer height `ℓ` that `θ` negates, whose zero set `θ`
fixes pointwise, and which changes by at most one along a bond. The coordinate planes `x_i = 0`
and the face-diagonal planes `x_i = ± x_j` through the origin are instances (`coordRefl`,
`diagRefl`, `antiDiagRefl`).

The proof follows the quoted argument in a factorized form: with half-weights on the plane, the
free Boltzmann weight is `G(σ) G(θσ)` with `G` a function of the closed half (`halfEnergy`), and the
uniform counting measure is reflection positive (`sum_mul_comp_refl_nonneg`, which is
`𝔼|𝔼(φ | σ_plane)|² ≥ 0` written as a sum over plane configurations).

Main results:
* `sum_mul_comp_refl_nonneg`: `0 ≤ ∑_τ φ τ φ (τ ∘ θ)` for `φ` depending on a closed half;
* `freeMeasure_refl_nonneg`, `freeState_refl_nonneg`: `0 ≤ 𝔼[F(Θω) F(ω)]` for `F` depending on
  the closed half `{ℓ ≥ 0}`, in finite volume and in the free state;
* `freeMeasure_map_refl`, `freeState_map_refl`: both are invariant under `Θ ω = ω ∘ θ`.
-/

@[expose] public section

open MeasureTheory Finset
open scoped BigOperators BoundedContinuousFunction

namespace StatMech

namespace Ising

namespace Scaling

namespace LatticeReflection

open StatMech.Lattice

/-! ## A. Reflection positivity of the uniform counting measure -/

section Counting

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **Reflection positivity of the uniform measure.** Let `θ` be an involution of a finite set `X`
and `A ⊆ X` a closed half: every point outside `A` reflects into `A`, and a point of `A` whose
reflection is in `A` is fixed. Then `∑_τ φ τ φ (τ ∘ θ) ≥ 0` for every `φ` that depends only on the
spins in `A`. The sum equals `∑_q (∑_{a|_P = q} φ a)²` over configurations `q` of the plane
`P = A ∩ θ A`. -/
theorem sum_mul_comp_refl_nonneg
    (θ : X → X) (hθ : ∀ x, θ (θ x) = x) (A : Set X)
    (hcov : ∀ x, x ∉ A → θ x ∈ A)
    (hfix : ∀ x, x ∈ A → θ x ∈ A → θ x = x)
    (φ : (X → Bool) → ℝ) (hφ : ∀ τ τ' : X → Bool, (∀ x ∈ A, τ x = τ' x) → φ τ = φ τ') :
    0 ≤ ∑ τ : X → Bool, φ τ * φ (τ ∘ θ) := by
  classical
  let r : (X → Bool) → (A → Bool) := fun τ a => τ a
  let key : (A → Bool) → ({a : A // θ a ∈ A} → Bool) := fun a p => a p.1
  let gl : (A → Bool) × (A → Bool) → X → Bool := fun p x =>
    if hx : x ∈ A then p.1 ⟨x, hx⟩ else p.2 ⟨θ x, hcov x hx⟩
  let ext : (A → Bool) → X → Bool := fun a x => if hx : x ∈ A then a ⟨x, hx⟩ else false
  let ψ : (A → Bool) → ℝ := fun a => φ (ext a)
  have hψ : ∀ τ, φ τ = ψ (r τ) := fun τ => hφ _ _ (fun x hx => by simp [ext, r, hx])
  let S := (univ : Finset ((A → Bool) × (A → Bool))).filter (fun p => key p.1 = key p.2)
  have hstep1 : ∑ τ : X → Bool, φ τ * φ (τ ∘ θ) = ∑ p ∈ S, ψ p.1 * ψ p.2 := by
    refine Finset.sum_nbij' (fun τ => (r τ, r (τ ∘ θ))) gl ?_ ?_ ?_ ?_ ?_
    · intro τ _
      simp only [S, mem_filter, mem_univ, true_and]
      funext p
      simp only [key, r, Function.comp]
      rw [hfix p.1.1 p.1.2 p.2]
    · intro _ _; exact mem_univ _
    · intro τ _
      funext x
      by_cases hx : x ∈ A
      · simp [gl, r, hx]
      · simp [gl, r, hx, hθ]
    · intro p hp
      simp only [S, mem_filter, mem_univ, true_and] at hp
      ext a
      · simp [gl, r, a.2]
      · simp only [r, Function.comp, gl]
        by_cases ha : θ a.1 ∈ A
        · simp only [ha, ↓reduceDIte]
          have h1 := congrFun hp ⟨a, ha⟩
          simp only [key] at h1
          have : (⟨θ a.1, ha⟩ : A) = a := Subtype.ext (hfix a.1 a.2 ha)
          rw [this, h1]
        · simp only [ha, ↓reduceDIte]
          exact congrArg p.2 (Subtype.ext (hθ a.1))
    · intro τ _
      rw [hψ τ, hψ (τ ∘ θ)]
  rw [hstep1]
  have hstep2 : ∑ p ∈ S, ψ p.1 * ψ p.2 =
      ∑ q : {a : A // θ a ∈ A} → Bool, (∑ a : A → Bool, if key a = q then ψ a else 0) ^ 2 := by
    simp only [sq, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    simp only [S, Finset.sum_filter]
    rw [← Finset.univ_product_univ, Finset.sum_product]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [Finset.sum_eq_single (key a)]
    · by_cases hab : key a = key b
      · simp [hab]
      · simp [hab, Ne.symm hab]
    · intro q _ hq; simp [Ne.symm hq]
    · simp
  rw [hstep2]
  exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)

end Counting

/-! ## B. Site reflections of `ℤ^d` -/

variable {d : ℕ}

/-- A site reflection of `ℤ^d`: an involution `θ` of the sites that preserves adjacency and every
box `Λ_n`, together with an integer height `ℓ` with `ℓ ∘ θ = -ℓ`, whose zero set (the plane) `θ`
fixes pointwise, and which changes by at most one along a bond. The closed positive half is
`{ℓ ≥ 0}`. -/
structure SiteReflection (d : ℕ) where
  /-- The reflection of sites. -/
  θ : Site d → Site d
  /-- The signed height above the mirror plane. -/
  ℓ : Site d → ℤ
  invol : ∀ x, θ (θ x) = x
  ℓ_θ : ∀ x, ℓ (θ x) = - ℓ x
  fix : ∀ x, ℓ x = 0 → θ x = x
  adj : ∀ x y, (hypercubicLattice d).Adj x y → (hypercubicLattice d).Adj (θ x) (θ y)
  ℓ_adj : ∀ x y, (hypercubicLattice d).Adj x y → |ℓ x - ℓ y| ≤ 1
  mem_box : ∀ n x, x ∈ box d n → θ x ∈ box d n

/-- `F` depends only on the spins in `S`. -/
def DependsOn {α : Type*} (S : Set (Site d)) (F : ConfigSpace (Site d) → α) : Prop :=
  ∀ ω ω' : ConfigSpace (Site d), (∀ x ∈ S, ω x = ω' x) → F ω = F ω'

namespace SiteReflection

variable (R : SiteReflection d)

/-- The action `Θ ω = ω ∘ θ` of the reflection on configurations. -/
def act (ω : ConfigSpace (Site d)) : ConfigSpace (Site d) := ω ∘ R.θ

@[simp] lemma act_apply (ω : ConfigSpace (Site d)) (x : Site d) : R.act ω x = ω (R.θ x) := rfl

lemma act_act (ω : ConfigSpace (Site d)) : R.act (R.act ω) = ω := by
  funext x; simp [act, R.invol]

lemma continuous_act : Continuous R.act :=
  continuous_pi fun x => continuous_apply (R.θ x)

lemma measurable_act : Measurable R.act := R.continuous_act.measurable

/-- `F` depends only on the spins in the closed half `{ℓ ≥ 0}`. -/
def DependsOnHalf {α : Type*} (F : ConfigSpace (Site d) → α) : Prop :=
  DependsOn {x | 0 ≤ R.ℓ x} F

end SiteReflection

/-! ### The coordinate and face-diagonal reflections -/

lemma natAbs_sum_eq_of_perm_neg (σ : Equiv.Perm (Fin d)) (s : Fin d → ℤ)
    (hs : ∀ i, s i = 1 ∨ s i = -1) (x y : Site d) :
    (∑ i, ((s i * x (σ i)) - (s i * y (σ i))).natAbs) = ∑ i, (x i - y i).natAbs := by
  rw [← Equiv.sum_comp σ (fun i => (x i - y i).natAbs)]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rcases hs i with h | h <;> rw [h]
  · simp
  · rw [show (-1 * x (σ i) - -1 * y (σ i)) = -(x (σ i) - y (σ i)) by ring, Int.natAbs_neg]

/-- A signed permutation `x ↦ (i ↦ s i * x (σ i))` preserves adjacency. -/
lemma adj_signedPerm (σ : Equiv.Perm (Fin d)) (s : Fin d → ℤ)
    (hs : ∀ i, s i = 1 ∨ s i = -1) (x y : Site d) (h : (hypercubicLattice d).Adj x y) :
    (hypercubicLattice d).Adj (fun i => s i * x (σ i)) (fun i => s i * y (σ i)) := by
  rw [hypercubicLattice_adj] at h ⊢
  rw [← h]
  simpa only [mul_sub] using natAbs_sum_eq_of_perm_neg σ s hs x y

/-- A signed permutation preserves every box. -/
lemma mem_box_signedPerm (σ : Equiv.Perm (Fin d)) (s : Fin d → ℤ)
    (hs : ∀ i, s i = 1 ∨ s i = -1) (n : ℕ) (x : Site d) (h : x ∈ box d n) :
    (fun i => s i * x (σ i)) ∈ box d n := by
  rw [mem_box] at h ⊢
  intro i
  rcases hs i with hi | hi <;> simp [hi, h (σ i)]

/-- Along a bond each coordinate changes by at most one. -/
lemma abs_sub_le_one_of_adj {x y : Site d} (h : (hypercubicLattice d).Adj x y) (i : Fin d) :
    |x i - y i| ≤ 1 := by
  rw [hypercubicLattice_adj] at h
  have := Finset.single_le_sum (f := fun i => (x i - y i).natAbs) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i)
  rw [h] at this
  rw [Int.abs_eq_natAbs]; exact_mod_cast this

/-- Along a bond, `x_i ± x_j` (`i ≠ j`) changes by at most one. -/
lemma abs_two_sub_le_one_of_adj {x y : Site d} (h : (hypercubicLattice d).Adj x y) {i j : Fin d}
    (hij : i ≠ j) (c : ℤ) (hc : c = 1 ∨ c = -1) :
    |(x i + c * x j) - (y i + c * y j)| ≤ 1 := by
  rw [hypercubicLattice_adj] at h
  have h2 : (x i - y i).natAbs + (x j - y j).natAbs ≤ 1 := by
    rw [← h]
    have := Finset.sum_le_sum_of_subset (f := fun k => (x k - y k).natAbs)
      (Finset.subset_univ {i, j})
    rwa [Finset.sum_pair hij] at this
  rcases hc with rfl | rfl
  · rw [show ((x i + 1 * x j) - (y i + 1 * y j)) = (x i - y i) + (x j - y j) by ring]
    rw [abs_le]; constructor <;> omega
  · rw [show ((x i + -1 * x j) - (y i + -1 * y j)) = (x i - y i) - (x j - y j) by ring]
    rw [abs_le]; constructor <;> omega

/-- Reflection in the coordinate plane `x_i = 0`: `ℓ x = x_i`. -/
def coordRefl (i : Fin d) : SiteReflection d where
  θ x := Function.update x i (- x i)
  ℓ x := x i
  invol x := by funext k; by_cases hk : k = i <;> simp [Function.update, hk]
  ℓ_θ x := by simp
  fix x hx := by funext k; by_cases hk : k = i <;> simp [Function.update, hk, hx]
  adj x y h := by
    have := adj_signedPerm (Equiv.refl _) (fun k => if k = i then -1 else 1)
      (fun k => by by_cases hk : k = i <;> simp [hk]) x y h
    convert this using 1 <;> funext k <;> by_cases hk : k = i <;> simp [Function.update, hk]
  ℓ_adj x y h := abs_sub_le_one_of_adj h i
  mem_box n x h := by
    have := mem_box_signedPerm (Equiv.refl _) (fun k => if k = i then -1 else 1)
      (fun k => by by_cases hk : k = i <;> simp [hk]) n x h
    convert this using 1; funext k; by_cases hk : k = i <;> simp [Function.update, hk]

/-- Reflection in the face-diagonal plane `x_i = x_j` (`i ≠ j`): swap the two coordinates,
`ℓ x = x_i - x_j`. -/
def diagRefl {i j : Fin d} (hij : i ≠ j) : SiteReflection d where
  θ x := x ∘ Equiv.swap i j
  ℓ x := x i - x j
  invol x := by funext k; simp
  ℓ_θ x := by simp
  fix x hx := by
    funext k
    have : x i = x j := by omega
    by_cases hki : k = i
    · subst hki; simp [this]
    · by_cases hkj : k = j
      · subst hkj; simp [this]
      · simp [Equiv.swap_apply_of_ne_of_ne hki hkj]
  adj x y h := by
    simpa using adj_signedPerm (Equiv.swap i j) (fun _ => 1) (fun _ => Or.inl rfl) x y h
  ℓ_adj x y h := by
    have := abs_two_sub_le_one_of_adj h hij (-1) (Or.inr rfl)
    convert this using 2; ring
  mem_box n x h := by
    simpa using mem_box_signedPerm (Equiv.swap i j) (fun _ => 1) (fun _ => Or.inl rfl) n x h

/-- Reflection in the face-diagonal plane `x_i = -x_j` (`i ≠ j`):
`(x_i, x_j) ↦ (-x_j, -x_i)`, `ℓ x = x_i + x_j`. -/
def antiDiagRefl {i j : Fin d} (hij : i ≠ j) : SiteReflection d where
  θ x := fun k => (if k = i ∨ k = j then -1 else 1) * x (Equiv.swap i j k)
  ℓ x := x i + x j
  invol x := by
    funext k
    by_cases hki : k = i
    · subst hki; simp [hij, Ne.symm hij]
    · by_cases hkj : k = j
      · subst hkj; simp [hki]
      · simp [hki, hkj, Equiv.swap_apply_of_ne_of_ne hki hkj]
  ℓ_θ x := by simp [hij, Ne.symm hij]
  fix x hx := by
    funext k
    have : x i = - x j := by omega
    by_cases hki : k = i
    · subst hki; simp [this]
    · by_cases hkj : k = j
      · subst hkj; simp [hki, this]
      · simp [hki, hkj, Equiv.swap_apply_of_ne_of_ne hki hkj]
  adj x y h := adj_signedPerm (Equiv.swap i j) (fun k => if k = i ∨ k = j then -1 else 1)
    (fun k => by by_cases hk : k = i ∨ k = j <;> simp [hk]) x y h
  ℓ_adj x y h := by
    have := abs_two_sub_le_one_of_adj h hij 1 (Or.inl rfl)
    convert this using 2; ring
  mem_box n x h := mem_box_signedPerm (Equiv.swap i j) (fun k => if k = i ∨ k = j then -1 else 1)
    (fun k => by by_cases hk : k = i ∨ k = j <;> simp [hk]) n x h

/-! ## C. The free box measures -/

namespace SiteReflection

variable (R : SiteReflection d)

lemma mem_bondFinsetInternal_iff {n : ℕ} {e : Sym2 (Site d)} :
    e ∈ bondFinsetInternal d n ↔
      ∃ x y, e = s(x, y) ∧ (hypercubicLattice d).Adj x y ∧ x ∈ box d n ∧ y ∈ box d n := by
  unfold bondFinsetInternal bondPairsInternal
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, mem_boxFinset]
  constructor
  · rintro ⟨⟨x, y⟩, ⟨⟨hx, hy⟩, hxy⟩, rfl⟩; exact ⟨x, y, rfl, hxy, hx, hy⟩
  · rintro ⟨x, y, rfl, hxy, hx, hy⟩; exact ⟨⟨x, y⟩, ⟨⟨hx, hy⟩, hxy⟩, rfl⟩

lemma map_mem_bondFinsetInternal {n : ℕ} {e : Sym2 (Site d)} (he : e ∈ bondFinsetInternal d n) :
    e.map R.θ ∈ bondFinsetInternal d n := by
  obtain ⟨x, y, rfl, hxy, hx, hy⟩ := (mem_bondFinsetInternal_iff).1 he
  exact (mem_bondFinsetInternal_iff).2
    ⟨R.θ x, R.θ y, by simp, R.adj x y hxy, R.mem_box n x hx, R.mem_box n y hy⟩

lemma map_map_θ (e : Sym2 (Site d)) : (e.map R.θ).map R.θ = e := by
  induction e with | h x y => simp [R.invol]

lemma sum_boxFinset_comp (n : ℕ) (f : Site d → ℝ) :
    ∑ x ∈ boxFinset d n, f (R.θ x) = ∑ x ∈ boxFinset d n, f x := by
  refine Finset.sum_nbij' R.θ R.θ (fun x hx => ?_) (fun x hx => ?_) (fun x _ => R.invol x)
    (fun x _ => R.invol x) (fun _ _ => rfl)
  · rw [mem_boxFinset] at hx ⊢; exact R.mem_box n x hx
  · rw [mem_boxFinset] at hx ⊢; exact R.mem_box n x hx

lemma sum_bondFinsetInternal_comp (n : ℕ) (f : Sym2 (Site d) → ℝ) :
    ∑ e ∈ bondFinsetInternal d n, f (e.map R.θ) = ∑ e ∈ bondFinsetInternal d n, f e :=
  Finset.sum_nbij' (fun e => e.map R.θ) (fun e => e.map R.θ)
    (fun _ he => R.map_mem_bondFinsetInternal he) (fun _ he => R.map_mem_bondFinsetInternal he)
    (fun e _ => R.map_map_θ e) (fun e _ => R.map_map_θ e) (fun _ _ => rfl)

lemma bond_act (ω : ConfigSpace (Site d)) (e : Sym2 (Site d)) :
    bond (R.act ω) e = bond ω (e.map R.θ) := by
  induction e with | h x y => rfl

/-- Coefficient of the field term at `x` in the half energy: `1` above the plane, `1/2` on it. -/
noncomputable def siteCoef (x : Site d) : ℝ :=
  if 0 < R.ℓ x then 1 else if R.ℓ x = 0 then 1 / 2 else 0

/-- Coefficient of the bond `{x, y}` in the half energy: `1` if both ends are in the closed half,
`1/2` if both are on the plane. -/
noncomputable def pairCoef (x y : Site d) : ℝ :=
  (if 0 ≤ R.ℓ x ∧ 0 ≤ R.ℓ y then 1 else 0) - (if R.ℓ x = 0 ∧ R.ℓ y = 0 then 1 / 2 else 0)

lemma pairCoef_comm (x y : Site d) : R.pairCoef x y = R.pairCoef y x := by
  unfold pairCoef; simp only [and_comm]

/-- `pairCoef` on unordered pairs. -/
noncomputable def bondCoef (e : Sym2 (Site d)) : ℝ :=
  Sym2.lift ⟨R.pairCoef, R.pairCoef_comm⟩ e

lemma siteCoef_add (x : Site d) : R.siteCoef x + R.siteCoef (R.θ x) = 1 := by
  unfold siteCoef; rw [R.ℓ_θ]
  rcases lt_trichotomy (R.ℓ x) 0 with h | h | h
  · simp [h.not_gt, h.ne, h]
  · simp [h]; norm_num
  · simp [h, h.ne', h.le]

lemma bondCoef_add {n : ℕ} {e : Sym2 (Site d)} (he : e ∈ bondFinsetInternal d n) :
    R.bondCoef e + R.bondCoef (e.map R.θ) = 1 := by
  obtain ⟨x, y, rfl, hxy, -, -⟩ := (mem_bondFinsetInternal_iff).1 he
  have hl := R.ℓ_adj x y hxy
  rw [abs_le] at hl
  simp only [bondCoef, Sym2.map_mk, Sym2.lift_mk, pairCoef, R.ℓ_θ]
  split_ifs <;> first | (exfalso; omega) | norm_num

lemma bondCoef_eq_zero_of_not {e : Sym2 (Site d)} :
    (∃ x ∈ e, R.ℓ x < 0) → R.bondCoef e = 0 := by
  induction e with
  | h x y =>
    rintro ⟨z, hz, hzl⟩
    simp only [Sym2.mem_iff] at hz
    simp only [bondCoef, Sym2.lift_mk, pairCoef]
    rcases hz with rfl | rfl
    · simp [hzl.not_ge, hzl.ne]
    · simp [hzl.not_ge, hzl.ne]

/-- The half energy: field and bond terms of the closed half `{ℓ ≥ 0}`, with weight `1/2` on the
plane. `exp (halfEnergy ω) * exp (halfEnergy (Θ ω))` is the free Boltzmann weight. -/
noncomputable def halfEnergy (n : ℕ) (β h : ℝ) (ω : ConfigSpace (Site d)) : ℝ :=
  β * ∑ e ∈ bondFinsetInternal d n, R.bondCoef e * bond ω e
    + β * h * ∑ x ∈ boxFinset d n, R.siteCoef x * spin ω x

lemma halfEnergy_add_act (n : ℕ) (β h : ℝ) (ω : ConfigSpace (Site d)) :
    R.halfEnergy n β h ω + R.halfEnergy n β h (R.act ω) =
      β * ∑ e ∈ bondFinsetInternal d n, bond ω e + β * h * ∑ x ∈ boxFinset d n, spin ω x := by
  have hb : ∑ e ∈ bondFinsetInternal d n, R.bondCoef e * bond (R.act ω) e =
      ∑ e ∈ bondFinsetInternal d n, R.bondCoef (e.map R.θ) * bond ω e := by
    rw [← R.sum_bondFinsetInternal_comp n (fun e => R.bondCoef (e.map R.θ) * bond ω e)]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    rw [R.map_map_θ, R.bond_act]
  have hs : ∑ x ∈ boxFinset d n, R.siteCoef x * spin (R.act ω) x =
      ∑ x ∈ boxFinset d n, R.siteCoef (R.θ x) * spin ω x := by
    rw [← R.sum_boxFinset_comp n (fun x => R.siteCoef (R.θ x) * spin ω x)]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [R.invol]; rfl
  unfold halfEnergy
  rw [hb, hs]
  have hb' : ∑ e ∈ bondFinsetInternal d n, bond ω e =
      ∑ e ∈ bondFinsetInternal d n, (R.bondCoef e * bond ω e + R.bondCoef (e.map R.θ) * bond ω e) :=
    Finset.sum_congr rfl (fun e he => by rw [← add_mul, R.bondCoef_add he, one_mul])
  have hs' : ∑ x ∈ boxFinset d n, spin ω x =
      ∑ x ∈ boxFinset d n, (R.siteCoef x * spin ω x + R.siteCoef (R.θ x) * spin ω x) :=
    Finset.sum_congr rfl (fun x _ => by rw [← add_mul, R.siteCoef_add, one_mul])
  rw [hb', hs', Finset.sum_add_distrib, Finset.sum_add_distrib]
  ring

lemma halfEnergy_dependsOnHalf (n : ℕ) (β h : ℝ) : R.DependsOnHalf (R.halfEnergy n β h) := by
  intro ω ω' hω
  unfold halfEnergy
  congr 2
  · refine Finset.sum_congr rfl (fun e _ => ?_)
    by_cases hneg : ∃ x ∈ e, R.ℓ x < 0
    · rw [R.bondCoef_eq_zero_of_not hneg, zero_mul, zero_mul]
    · push Not at hneg
      congr 1
      induction e with
      | h x y =>
        have hx := hω x (hneg x (Sym2.mem_mk_left x y))
        have hy := hω y (hneg y (Sym2.mem_mk_right x y))
        simp [spin, hx, hy]
  · refine Finset.sum_congr rfl (fun x _ => ?_)
    by_cases hx : 0 ≤ R.ℓ x
    · simp [spin, hω x hx]
    · have : R.siteCoef x = 0 := by
        unfold siteCoef; push Not at hx; simp [hx.not_gt, hx.ne]
      rw [this, zero_mul, zero_mul]

/-- The reflection restricted to the box `Λ_n`. -/
def boxθ (n : ℕ) (x : {x // x ∈ box d n}) : {x // x ∈ box d n} :=
  ⟨R.θ x.1, R.mem_box n x.1 x.2⟩

lemma act_glue (n : ℕ) (τ : {x // x ∈ box d n} → Bool) :
    R.act (glue (minusField d) τ) = glue (minusField d) (τ ∘ R.boxθ n) := by
  funext x
  by_cases hx : x ∈ box d n
  · simp [act, glue, hx, R.mem_box n x hx, boxθ]
  · have : R.θ x ∉ box d n := fun h => hx (by simpa [R.invol] using R.mem_box n _ h)
    simp [act, glue, hx, this, minusField]

lemma freeWeight_eq (n : ℕ) (β h : ℝ) (τ : {x // x ∈ box d n} → Bool) :
    fvWeight (minusField d) n (bondFinsetInternal d n) β h τ =
      Real.exp (R.halfEnergy n β h (glue (minusField d) τ)) *
        Real.exp (R.halfEnergy n β h (glue (minusField d) (τ ∘ R.boxθ n))) := by
  rw [← Real.exp_add, ← R.act_glue, R.halfEnergy_add_act]
  unfold fvWeight fvEnergy
  congr 1; ring

lemma freeProb_comp (n : ℕ) (β h : ℝ) (τ : {x // x ∈ box d n} → Bool) :
    fvProb (minusField d) n (bondFinsetInternal d n) β h (τ ∘ R.boxθ n) =
      fvProb (minusField d) n (bondFinsetInternal d n) β h τ := by
  have hττ : (τ ∘ R.boxθ n) ∘ R.boxθ n = τ := by funext x; simp [boxθ, R.invol]
  unfold fvProb
  rw [R.freeWeight_eq, R.freeWeight_eq, hττ, mul_comm]

/-- **Reflection positivity of the free box measure** across a site plane, any `β`, `h`. -/
theorem freeMeasure_refl_nonneg (n : ℕ) (β h : ℝ) (F : ConfigSpace (Site d) → ℝ)
    (hF : R.DependsOnHalf F) :
    0 ≤ ∫ ω, F (R.act ω) * F ω ∂(freeMeasure d n β h : Measure (ConfigSpace (Site d))) := by
  classical
  change 0 ≤ ∫ ω, F (R.act ω) * F ω ∂(fvMeasure (minusField d) n (bondFinsetInternal d n) β h)
  rw [integral_fvMeasure_eq_sum]
  set Z := fvZ (minusField d) n (bondFinsetInternal d n) β h
  let φ : ({x // x ∈ box d n} → Bool) → ℝ := fun τ =>
    Real.exp (R.halfEnergy n β h (glue (minusField d) τ)) * F (glue (minusField d) τ)
  have hterm : ∀ τ, fvProb (minusField d) n (bondFinsetInternal d n) β h τ *
      (F (R.act (glue (minusField d) τ)) * F (glue (minusField d) τ)) =
      (φ τ * φ (τ ∘ R.boxθ n)) / Z := by
    intro τ
    unfold fvProb
    rw [R.freeWeight_eq, R.act_glue]
    simp only [φ]; ring
  simp_rw [hterm, ← Finset.sum_div]
  refine div_nonneg ?_ (fvZ_pos _ _ _ _ _).le
  have hglue : ∀ τ τ' : {x // x ∈ box d n} → Bool,
      (∀ x ∈ {x : {x // x ∈ box d n} | 0 ≤ R.ℓ x.1}, τ x = τ' x) →
      ∀ x, 0 ≤ R.ℓ x → glue (minusField d) τ x = glue (minusField d) τ' x := by
    intro τ τ' hτ x hx
    by_cases hb : x ∈ box d n
    · simp only [glue, hb, ↓reduceDIte]; exact hτ ⟨x, hb⟩ hx
    · simp [glue, hb]
  refine sum_mul_comp_refl_nonneg (R.boxθ n) (fun x => Subtype.ext (R.invol x.1))
    {x | 0 ≤ R.ℓ x.1} ?_ ?_ φ ?_
  · intro x hx
    simp only [Set.mem_ofPred_eq, not_le] at hx ⊢
    simp only [boxθ, R.ℓ_θ]; omega
  · intro x hx hθx
    simp only [Set.mem_ofPred_eq, boxθ, R.ℓ_θ] at hx hθx
    exact Subtype.ext (R.fix x.1 (by omega))
  · intro τ τ' hτ
    simp only [φ]
    rw [R.halfEnergy_dependsOnHalf n β h _ _ (hglue τ τ' hτ), hF _ _ (hglue τ τ' hτ)]

/-- The free box measure is invariant under the reflection. -/
theorem integral_freeMeasure_act (n : ℕ) (β h : ℝ) (g : ConfigSpace (Site d) → ℝ) :
    ∫ ω, g (R.act ω) ∂(freeMeasure d n β h : Measure (ConfigSpace (Site d))) =
      ∫ ω, g ω ∂(freeMeasure d n β h : Measure (ConfigSpace (Site d))) := by
  change ∫ ω, g (R.act ω) ∂(fvMeasure (minusField d) n (bondFinsetInternal d n) β h) =
    ∫ ω, g ω ∂(fvMeasure (minusField d) n (bondFinsetInternal d n) β h)
  rw [integral_fvMeasure_eq_sum, integral_fvMeasure_eq_sum]
  simp_rw [R.act_glue]
  refine Finset.sum_nbij' (fun τ => τ ∘ R.boxθ n) (fun τ => τ ∘ R.boxθ n)
    (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro τ _; funext x; simp [boxθ, R.invol]
  · intro τ _; funext x; simp [boxθ, R.invol]
  · intro τ _
    rw [← R.freeProb_comp n β h τ]

end SiteReflection

/-! ## D. The free state -/

namespace SiteReflection

variable (R : SiteReflection d)

/-- The bounded continuous function `ω ↦ F (Θ ω) * F ω`. -/
noncomputable def reflPairing (F : ConfigSpace (Site d) →ᵇ ℝ) : ConfigSpace (Site d) →ᵇ ℝ :=
  F.compContinuous ⟨R.act, R.continuous_act⟩ * F

@[simp] lemma reflPairing_apply (F : ConfigSpace (Site d) →ᵇ ℝ) (ω : ConfigSpace (Site d)) :
    R.reflPairing F ω = F (R.act ω) * F ω := rfl

/-- **Reflection positivity of the free state** across a site plane, any `β`, `h`:
`0 ≤ 𝔼[F(Θω) F(ω)]` for bounded continuous `F` depending on the closed half `{ℓ ≥ 0}`. -/
theorem freeState_refl_nonneg (β h : ℝ) (F : ConfigSpace (Site d) →ᵇ ℝ)
    (hF : R.DependsOnHalf F) :
    0 ≤ ∫ ω, F (R.act ω) * F ω ∂(freeState d β h : Measure (ConfigSpace (Site d))) := by
  obtain ⟨φ, -, hφ⟩ := freeState_isInfiniteVolumeState d β h
  have hlim := hφ.tendsto_integral (R.reflPairing F)
  simp only [reflPairing_apply] at hlim
  exact ge_of_tendsto' hlim (fun k => R.freeMeasure_refl_nonneg (φ k) β h F hF)

/-- The free state is invariant under the reflection, tested on bounded continuous functions. -/
theorem integral_freeState_act (β h : ℝ) (g : ConfigSpace (Site d) →ᵇ ℝ) :
    ∫ ω, g (R.act ω) ∂(freeState d β h : Measure (ConfigSpace (Site d))) =
      ∫ ω, g ω ∂(freeState d β h : Measure (ConfigSpace (Site d))) := by
  obtain ⟨φ, -, hφ⟩ := freeState_isInfiniteVolumeState d β h
  have h1 := hφ.tendsto_integral (g.compContinuous ⟨R.act, R.continuous_act⟩)
  have h2 := hφ.tendsto_integral g
  simp only [BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk,
    Function.comp_apply] at h1
  have heq : (fun k => ∫ ω, g (R.act ω) ∂((freeMeasure d (φ k) β h :
      ProbabilityMeasure (ConfigSpace (Site d))) : Measure (ConfigSpace (Site d)))) =
      fun k => ∫ ω, g ω ∂((freeMeasure d (φ k) β h :
        ProbabilityMeasure (ConfigSpace (Site d))) : Measure (ConfigSpace (Site d))) :=
    funext fun k => R.integral_freeMeasure_act (φ k) β h g
  exact tendsto_nhds_unique (heq ▸ h1) h2

/-- The free state is invariant under the reflection. -/
theorem freeState_map_act (β h : ℝ) :
    (freeState d β h : Measure (ConfigSpace (Site d))).map R.act =
      (freeState d β h : Measure (ConfigSpace (Site d))) := by
  set μ := (freeState d β h : Measure (ConfigSpace (Site d)))
  have : IsProbabilityMeasure (μ.map R.act) := inferInstance
  have hfm : (⟨μ.map R.act, inferInstance⟩ : FiniteMeasure (ConfigSpace (Site d)))
      = (⟨μ, inferInstance⟩ : FiniteMeasure (ConfigSpace (Site d))) := by
    refine FiniteMeasure.ext_of_forall_integral_eq (fun g => ?_)
    change ∫ y, g y ∂(μ.map R.act) = ∫ y, g y ∂μ
    rw [integral_map R.measurable_act.aemeasurable g.continuous.aestronglyMeasurable]
    exact R.integral_freeState_act β h g
  have := congrArg (fun ν : FiniteMeasure (ConfigSpace (Site d)) =>
    (ν : Measure (ConfigSpace (Site d)))) hfm
  simpa using this

theorem measurePreserving_act (β h : ℝ) :
    MeasurePreserving R.act (freeState d β h : Measure (ConfigSpace (Site d)))
      (freeState d β h : Measure (ConfigSpace (Site d))) :=
  ⟨R.measurable_act, R.freeState_map_act β h⟩

end SiteReflection

/-! ## E. Spin products determine a state -/

lemma spinProd_mul_spinProd (A B : Finset (Site d)) (s : ConfigSpace (Site d)) :
    spinProd A s * spinProd B s = spinProd (symmDiff A B) s := by
  classical
  unfold spinProd
  have hsq : ∀ x, spin s x * spin s x = 1 := spin_sq s
  have h1 : Disjoint (A \ B) (A ∩ B) := Finset.disjoint_sdiff_inter A B
  have h2 : Disjoint (B \ A) (A ∩ B) := by
    rw [Finset.inter_comm]; exact Finset.disjoint_sdiff_inter B A
  have h3 : Disjoint (A \ B) (B \ A) :=
    Finset.disjoint_left.mpr fun x hx hx' => (Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mp hx').1
  have hI : (∏ x ∈ A ∩ B, spin s x) * (∏ x ∈ A ∩ B, spin s x) = 1 := by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_eq_one fun x _ => hsq x
  have pA : ∏ x ∈ A, spin s x = (∏ x ∈ A \ B, spin s x) * ∏ x ∈ A ∩ B, spin s x := by
    rw [← Finset.prod_union h1, Finset.sdiff_union_inter]
  have pB : ∏ x ∈ B, spin s x = (∏ x ∈ B \ A, spin s x) * ∏ x ∈ A ∩ B, spin s x := by
    rw [← Finset.prod_union h2, Finset.inter_comm, Finset.sdiff_union_inter]
  rw [Finset.symmDiff_def, Finset.prod_union h3, pA, pB]
  calc (∏ x ∈ A \ B, spin s x) * (∏ x ∈ A ∩ B, spin s x) *
        ((∏ x ∈ B \ A, spin s x) * ∏ x ∈ A ∩ B, spin s x)
      = (∏ x ∈ A \ B, spin s x) * (∏ x ∈ B \ A, spin s x) *
          ((∏ x ∈ A ∩ B, spin s x) * ∏ x ∈ A ∩ B, spin s x) := by ring
    _ = _ := by rw [hI, mul_one]

lemma continuous_spinProd (A : Finset (Site d)) :
    Continuous (spinProd A : ConfigSpace (Site d) → ℝ) := by
  unfold spinProd
  refine continuous_finsetProd _ (fun x _ => ?_)
  exact (continuous_of_discreteTopology (f := fun b : Bool => if b then (1 : ℝ) else -1)).comp
    (continuous_apply x)

/-- A spin product as a continuous function. -/
noncomputable def spinProdCM (A : Finset (Site d)) : C(ConfigSpace (Site d), ℝ) :=
  ⟨spinProd A, continuous_spinProd A⟩

/-- The span of the spin products: a subalgebra of `C(ConfigSpace, ℝ)`. -/
noncomputable def spinProdAlg (d : ℕ) : Subalgebra ℝ C(ConfigSpace (Site d), ℝ) :=
  (Submodule.span ℝ (Set.range (spinProdCM (d := d)))).toSubalgebra
    (Submodule.subset_span ⟨∅, by ext s; simp [spinProdCM, spinProd]⟩)
    (fun x y hx hy => by
      have hxy := Submodule.mul_mem_mul hx hy
      rw [Submodule.span_mul_span] at hxy
      refine Submodule.span_mono ?_ hxy
      rintro _ ⟨_, ⟨A, rfl⟩, _, ⟨B, rfl⟩, rfl⟩
      exact ⟨symmDiff A B, by ext s; simp [spinProdCM, spinProd_mul_spinProd]⟩)

lemma spinProdAlg_separatesPoints (d : ℕ) : (spinProdAlg d).SeparatesPoints := by
  rintro ω₁ ω₂ hne
  obtain ⟨x, hx⟩ : ∃ x, ω₁ x ≠ ω₂ x := by
    by_contra hc
    exact hne (funext fun x => not_not.mp (fun h => hc ⟨x, h⟩))
  refine ⟨(spinProdCM {x} : ConfigSpace (Site d) → ℝ),
    ⟨spinProdCM {x}, Submodule.subset_span ⟨{x}, rfl⟩, rfl⟩, ?_⟩
  simp only [spinProdCM, ContinuousMap.coe_mk, spinProd, Finset.prod_singleton, spin]
  intro h
  apply hx
  by_cases h1 : ω₁ x <;> by_cases h2 : ω₂ x <;> simp_all <;> norm_num at h

lemma integrable_continuousMap (μ : Measure (ConfigSpace (Site d))) [IsFiniteMeasure μ]
    (f : C(ConfigSpace (Site d), ℝ)) : Integrable f μ :=
  (BoundedContinuousFunction.mkOfCompact f).integrable μ

/-- Two probability measures on configurations with the same spin-product expectations are
equal. -/
theorem probabilityMeasure_eq_of_integral_spinProd_eq
    (μ ν : Measure (ConfigSpace (Site d))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ A : Finset (Site d), ∫ ω, spinProd A ω ∂μ = ∫ ω, spinProd A ω ∂ν) : μ = ν := by
  have hspan : ∀ f ∈ Submodule.span ℝ (Set.range (spinProdCM (d := d))),
      ∫ ω, f ω ∂μ = ∫ ω, f ω ∂ν := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem _ hx => obtain ⟨A, rfl⟩ := hx; exact h A
    | zero => simp
    | add f g _ _ hf hg =>
      simp only [ContinuousMap.add_apply]
      rw [integral_add (integrable_continuousMap μ f) (integrable_continuousMap μ g),
        integral_add (integrable_continuousMap ν f) (integrable_continuousMap ν g), hf, hg]
    | smul c f _ hf =>
      simp only [ContinuousMap.smul_apply, smul_eq_mul]
      rw [integral_const_mul, integral_const_mul, hf]
  have hbound : ∀ (ρ : Measure (ConfigSpace (Site d))) [IsProbabilityMeasure ρ]
      (f : C(ConfigSpace (Site d), ℝ)), |∫ ω, f ω ∂ρ| ≤ ‖f‖ := by
    intro ρ _ f
    have := norm_integral_le_of_norm_le_const (μ := ρ) (f := fun ω => f ω) (C := ‖f‖)
      (ae_of_all _ (fun ω => ContinuousMap.norm_coe_le_norm f ω))
    simpa [probReal_univ] using this
  have hall : ∀ g : ConfigSpace (Site d) →ᵇ ℝ, ∫ ω, g ω ∂μ = ∫ ω, g ω ∂ν := by
    intro g
    have key : ∀ ε > 0, |∫ ω, g ω ∂μ - ∫ ω, g ω ∂ν| ≤ 2 * ε := by
      intro ε hε
      obtain ⟨p, hp⟩ := ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints
        (spinProdAlg d) (spinProdAlg_separatesPoints d) g.toContinuousMap ε hε
      have hpμν : ∫ ω, (p : C(ConfigSpace (Site d), ℝ)) ω ∂μ =
          ∫ ω, (p : C(ConfigSpace (Site d), ℝ)) ω ∂ν := hspan _ p.2
      set q : C(ConfigSpace (Site d), ℝ) := g.toContinuousMap - p
      have hq : ‖q‖ < ε := by rw [norm_sub_rev]; exact hp
      have hgμ : ∫ ω, g ω ∂μ = ∫ ω, q ω ∂μ + ∫ ω, (p : C(ConfigSpace (Site d), ℝ)) ω ∂μ := by
        rw [← integral_add (integrable_continuousMap μ q) (integrable_continuousMap μ _)]
        congr 1; funext ω; simp [q]
      have hgν : ∫ ω, g ω ∂ν = ∫ ω, q ω ∂ν + ∫ ω, (p : C(ConfigSpace (Site d), ℝ)) ω ∂ν := by
        rw [← integral_add (integrable_continuousMap ν q) (integrable_continuousMap ν _)]
        congr 1; funext ω; simp [q]
      rw [hgμ, hgν, hpμν, add_sub_add_right_eq_sub]
      calc |∫ ω, q ω ∂μ - ∫ ω, q ω ∂ν| ≤ |∫ ω, q ω ∂μ| + |∫ ω, q ω ∂ν| := abs_sub _ _
        _ ≤ ‖q‖ + ‖q‖ := add_le_add (hbound μ q) (hbound ν q)
        _ ≤ 2 * ε := by linarith
    by_contra hne
    have hpos : 0 < |∫ ω, g ω ∂μ - ∫ ω, g ω ∂ν| := abs_pos.2 (sub_ne_zero.2 hne)
    have := key (|∫ ω, g ω ∂μ - ∫ ω, g ω ∂ν| / 4) (by positivity)
    linarith
  have hfm : (⟨μ, inferInstance⟩ : FiniteMeasure (ConfigSpace (Site d)))
      = (⟨ν, inferInstance⟩ : FiniteMeasure (ConfigSpace (Site d))) :=
    FiniteMeasure.ext_of_forall_integral_eq (fun g => hall g)
  have := congrArg (fun ρ : FiniteMeasure (ConfigSpace (Site d)) =>
    (ρ : Measure (ConfigSpace (Site d)))) hfm
  simpa using this

end LatticeReflection

end Scaling

end Ising

end StatMech
