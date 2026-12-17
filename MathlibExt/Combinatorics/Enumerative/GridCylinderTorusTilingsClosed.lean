/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Fintype.Pi
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.SetTheory.Cardinal.Finite
public import MathlibExt.Combinatorics.Enumerative.GridCylinderTorusTilings
public import MathlibExt.Combinatorics.Enumerative.GridReflectionTilings
public import MathlibExt.Combinatorics.Enumerative.GridSecondReflectionTilings
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic

/-!
# Tilings of grids, cylinders, and tori: the closed statements

This file proves the fixed-point formulas of Kagey and Keehn for the tilings of the `n × m`
grid, cylinder and torus that were stated in
`WantedExt.Combinatorics.Enumerative.GridCylinderTorusTilingsWanted`, together with the three
Burnside counts (Theorems 32, 37 and 41).

## Method

Everything rests on one count. For a permutation `φ` of the cells and a permutation `σ` of the
tile designs, a tiling `F` with `F (φ c) = σ (F c)` is determined by its value at one cell of
each orbit of `φ`, and the value at a cell whose orbit has `k` elements can be any design fixed
by `σ ^ k` (`fixedTilingCount_eq_orbit_product`, Theorem 20 of the paper). Grouping the orbits by
an invariant class whose members all have the same orbit length gives `fixedTilingCount_classes`.

For each symmetry the orbit lengths are read off an explicit formula for the iterates of the
shifted cell map, and the sums over shifts are evaluated by the parity of the shift (for the
reflections and rotations through a centre) or by its additive order (for the glide reflections
and the diagonal reflections, where `φ(d)` shifts of order `d` give the totient weights).

The Burnside counts use the group of pairs (shift, symmetry): it is realised as a subgroup of
`Equiv.Perm cells × R`, acting on tilings, and Mathlib's Burnside lemma does the rest.

## References

* Peter Kagey, William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
  Journal of Integer Sequences 27 (2024), Article 24.6.1, Theorems 20, 22, 24, 29, 31, 32 and
  35 to 41. <https://cs.uwaterloo.ca/journals/JIS/VOL27/Kagey/kagey6.pdf>
-/

namespace MetaMathlibExt

@[expose] public section

/-! ### Definitions moved verbatim from the Wanted file -/

/-- **Cell map of the quarter-turn r.** For a natural number $n$, the quarter-turn $r$ acts on the
pairs $(x, y) \in \mathbb{Z}/n\mathbb{Z} \times \mathbb{Z}/n\mathbb{Z}$ (for $n \ge 1$, the cells
of the $n \times n$ grid) by $(x, y) \mapsto (-1 - y, x)$, that is,
$(x, y) \mapsto (n - 1 - y, x)$ modulo $n$.

Source: Peter Kagey, William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
        Journal of Integer Sequences 27 (2024), Article 24.6.1, Setting. -/
public def cellR (n : ℕ) (c : ZMod n × ZMod n) : ZMod n × ZMod n :=
  (-1 - c.2, c.1)

/-- **Cell map of the three-quarter turn r³.** For a natural number $n$, the three-quarter turn
$r^3$ acts on the pairs $(x, y) \in \mathbb{Z}/n\mathbb{Z} \times \mathbb{Z}/n\mathbb{Z}$ (for
$n \ge 1$, the cells of the $n \times n$ grid) by $(x, y) \mapsto (y, -1 - x)$, that is,
$(x, y) \mapsto (y, n - 1 - x)$ modulo $n$.

Source: Peter Kagey, William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
        Journal of Integer Sequences 27 (2024), Article 24.6.1, Setting. -/
public def cellR3 (n : ℕ) (c : ZMod n × ZMod n) : ZMod n × ZMod n :=
  (c.2, -1 - c.1)

/-- **Cell map of the diagonal reflection rf.** For a natural number $n$, the diagonal reflection
$rf$ acts on the pairs $(x, y) \in \mathbb{Z}/n\mathbb{Z} \times \mathbb{Z}/n\mathbb{Z}$ (for
$n \ge 1$, the cells of the $n \times n$ grid) by $(x, y) \mapsto (y, x)$.

Source: Peter Kagey, William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
        Journal of Integer Sequences 27 (2024), Article 24.6.1, Setting. -/
public def cellRF (n : ℕ) (c : ZMod n × ZMod n) : ZMod n × ZMod n :=
  (c.2, c.1)

/-- **Cell map of the antidiagonal reflection r³f.** For a natural number $n$, the antidiagonal
reflection $r^3 f$ acts on the pairs
$(x, y) \in \mathbb{Z}/n\mathbb{Z} \times \mathbb{Z}/n\mathbb{Z}$ (for $n \ge 1$, the cells of the
$n \times n$ grid) by $(x, y) \mapsto (-1 - y, -1 - x)$, that is,
$(x, y) \mapsto (n - 1 - y, n - 1 - x)$ modulo $n$.

Source: Peter Kagey, William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
        Journal of Integer Sequences 27 (2024), Article 24.6.1, Setting. -/
public def cellR3F (n : ℕ) (c : ZMod n × ZMod n) : ZMod n × ZMod n :=
  (-1 - c.2, -1 - c.1)

/-- **Orbit of a cell under a permutation.** Let $\alpha$ be a finite set, $\varphi$ a permutation
of $\alpha$ and $c \in \alpha$. The orbit of $c$ under $\varphi$ is the finite set
$\{\varphi^k(c) : k \in \mathbb{N}\}$ of images of $c$ under the nonnegative powers of $\varphi$.
Since $\alpha$ is finite, this is the orbit of $c$ under the cyclic group generated by $\varphi$.

A fixed point $c$ of $\varphi$ has the singleton orbit $\{c\}$; these one-cycles are kept.

Source: Peter Kagey, William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
        Journal of Integer Sequences 27 (2024), Article 24.6.1, Theorem 20. -/
public noncomputable def permOrbit {α : Type*} [Fintype α] [DecidableEq α]
    (φ : Equiv.Perm α) (c : α) : Finset α := by
  classical
  exact Finset.univ.filter fun d => ∃ k : ℕ, (φ ^ k) c = d

/-- **Orbits of a permutation.** Let $\alpha$ be a finite set and $\varphi$ a permutation of
$\alpha$. For $c \in \alpha$ let $O(c) = \{\varphi^k(c) : k \in \mathbb{N}\}$ be the orbit of $c$
under $\varphi$. The set of orbits of $\varphi$ is the set $\{O(c) : c \in \alpha\}$ of subsets of
$\alpha$, in which each orbit occurs once.

Fixed points of $\varphi$ contribute singleton orbits, which the paper's Theorem 20 needs.

Source: Peter Kagey, William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
        Journal of Integer Sequences 27 (2024), Article 24.6.1, Theorem 20. -/
public noncomputable def permOrbits {α : Type*} [Fintype α] [DecidableEq α]
    (φ : Equiv.Perm α) : Finset (Finset α) := by
  classical
  exact Finset.univ.image (permOrbit φ)

/-- **Action of the rectangle group on grid cells.** Let $n, m \in \mathbb{N}$ and consider the
pairs in $\mathbb{Z}/n\mathbb{Z} \times \mathbb{Z}/m\mathbb{Z}$ (for $n, m \ge 1$, the cells of the
$n \times m$ grid). Write the elements of the dihedral group of order $8$ as rotations $r_i$ and
reflections $sr_i$ for $i \in \mathbb{Z}/4\mathbb{Z}$. Each element acts on these pairs as follows:
$r_0$ by the identity, $r_i$ with $i \ne 0$ by the half-turn $(x, y) \mapsto (-1 - x, -1 - y)$,
$sr_0$ by the reflection $(x, y) \mapsto (-1 - x, y)$, and $sr_i$ with $i \ne 0$ by the reflection
$(x, y) \mapsto (x, -1 - y)$.

The paper's rectangle group $D_4 = \langle r^2, f \rangle$ is the subgroup
$\{r_0, r_2, sr_0, sr_2\}$, with $f = sr_0$, $r^2 = r_2$ and $r^2 f = sr_2$. On this subgroup the
assignment of cell maps is a homomorphism into maps under composition; the values at $r_1$, $r_3$,
$sr_1$ and $sr_3$ are never used.

Source: Peter Kagey, William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
        Journal of Integer Sequences 27 (2024), Article 24.6.1, Definitions 1.4.1 and 1.4.2 (the
        dihedral action on cells). -/
public def rectCellAction (n m : ℕ) : DihedralGroup 4 → ZMod n × ZMod m → ZMod n × ZMod m
  | .r i => if i = 0 then id else cellR2 n m
  | .sr i => if i = 0 then cellF n m else cellR2F n m

/-- **The dihedral action on the cells of the square grid.** For a natural number $n$, let $r$ and
$f$ be the maps of $(\mathbb{Z}/n\mathbb{Z})^2$ (for $n \ge 1$, the cells of the $n \times n$ grid)
given by $r(x, y) = (-1 - y, x)$ (the quarter-turn) and $f(x, y) = (-1 - x, y)$ (the
reflection). The dihedral group of order $8$ has the rotations $r_i$ and the reflections $sr_i$
for $i \in \mathbb{Z}/4\mathbb{Z}$. The action sends $r_i$ to the $i$-fold iterate $r^i$ and $sr_i$
to $f \circ r^i$, where $i$ is read as an integer in $\{0, 1, 2, 3\}$.

Since $f \circ r \circ f = r^{-1}$ on $(\mathbb{Z}/n\mathbb{Z})^2$, this assignment turns the
multiplication of the dihedral group into composition of maps.

Source: Peter Kagey, William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
        Journal of Integer Sequences 27 (2024), Article 24.6.1, Definition 1.4.2 (the dihedral
        action on cells). -/
public def squareCellAction (n : ℕ) : DihedralGroup 4 → ZMod n × ZMod n → ZMod n × ZMod n
  | .r i => (cellR n)^[i.val]
  | .sr i => cellF n n ∘ (cellR n)^[i.val]

end

namespace GridCylinderTorusTilingsClosed

open Function Finset

/-! ### Orbits of a permutation -/

section Orbits

variable {α : Type*} (φ : Equiv.Perm α)

theorem mem_permOrbit [Fintype α] [DecidableEq α] {c d : α} :
    d ∈ permOrbit φ c ↔ ∃ k : ℕ, (φ ^ k) c = d := by
  unfold permOrbit
  simp

theorem pow_apply_eq_iterate (k : ℕ) (c : α) : (φ ^ k) c = φ^[k] c := by
  rw [Equiv.Perm.coe_pow]

theorem minimalPeriod_pos [Finite α] (c : α) : 0 < minimalPeriod φ c := by
  have hfin : IsOfFinOrder φ := isOfFinOrder_of_finite φ
  apply IsPeriodicPt.minimalPeriod_pos hfin.orderOf_pos
  change φ^[orderOf φ] c = c
  rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one]
  rfl

theorem iterate_period_mul (c : α) (q : ℕ) : φ^[minimalPeriod φ c * q] c = c :=
  (isPeriodicPt_minimalPeriod φ c).mul_const q

/-- The `k`-th iterate returns iff the minimal period divides `k`. -/
theorem iterate_eq_self_iff (c : α) (k : ℕ) : φ^[k] c = c ↔ minimalPeriod φ c ∣ k :=
  isPeriodicPt_iff_minimalPeriod_dvd

/-- Some iterate goes back from `φ^[k] c` to `c`. -/
theorem exists_iterate_back [Finite α] (c : α) (k : ℕ) : ∃ j, φ^[j] (φ^[k] c) = c := by
  refine ⟨minimalPeriod φ c * k - k, ?_⟩
  rw [← iterate_add_apply, Nat.sub_add_cancel]
  · exact iterate_period_mul φ c k
  · exact Nat.le_mul_of_pos_left k (minimalPeriod_pos φ c)

theorem permOrbit_eq_of_mem [Fintype α] [DecidableEq α] {c d : α} (h : d ∈ permOrbit φ c) :
    permOrbit φ d = permOrbit φ c := by
  obtain ⟨k, rfl⟩ := (mem_permOrbit φ).1 h
  obtain ⟨j, hj⟩ := exists_iterate_back φ c k
  ext e
  simp only [mem_permOrbit, pow_apply_eq_iterate]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i + k, by rw [iterate_add_apply]⟩
  · rintro ⟨i, rfl⟩
    refine ⟨i + j, ?_⟩
    rw [iterate_add_apply, hj]

theorem self_mem_permOrbit [Fintype α] [DecidableEq α] (c : α) : c ∈ permOrbit φ c :=
  (mem_permOrbit φ).2 ⟨0, by simp⟩

theorem apply_mem_permOrbit [Fintype α] [DecidableEq α] (c : α) : φ c ∈ permOrbit φ c :=
  (mem_permOrbit φ).2 ⟨1, by simp⟩

theorem permOrbit_apply [Fintype α] [DecidableEq α] (c : α) : permOrbit φ (φ c) = permOrbit φ c :=
  permOrbit_eq_of_mem φ (apply_mem_permOrbit φ c)

/-- Two iterates that agree at `c` differ by a multiple of the minimal period. -/
theorem minimalPeriod_dvd_sub [Finite α] {c : α} {i j : ℕ} (hij : i ≤ j) (h : φ^[i] c = φ^[j] c) :
    minimalPeriod φ c ∣ j - i := by
  rw [← iterate_eq_self_iff]
  obtain ⟨l, hl⟩ := exists_iterate_back φ c i
  calc φ^[j - i] c = φ^[j - i] (φ^[l] (φ^[i] c)) := by rw [hl]
    _ = φ^[l] (φ^[j - i + i] c) := by
      rw [← iterate_add_apply, ← iterate_add_apply, ← iterate_add_apply]
      congr 1
      omega
    _ = c := by rw [Nat.sub_add_cancel hij, ← h, hl]

theorem card_permOrbit [Fintype α] [DecidableEq α] (c : α) :
    (permOrbit φ c).card = minimalPeriod φ c := by
  have hp := minimalPeriod_pos φ c
  have himage : permOrbit φ c = (range (minimalPeriod φ c)).image (fun k => φ^[k] c) := by
    ext d
    simp only [mem_permOrbit, pow_apply_eq_iterate, mem_image, mem_range]
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨k % minimalPeriod φ c, Nat.mod_lt _ hp, iterate_mod_minimalPeriod_eq⟩
    · rintro ⟨k, -, rfl⟩
      exact ⟨k, rfl⟩
  rw [himage, card_image_of_injOn, card_range]
  intro i hi j hj h
  simp only [coe_range, Set.mem_Iio] at hi hj
  rcases le_total i j with hij | hij
  · have hd := minimalPeriod_dvd_sub φ hij h
    by_contra hne
    have hpos : 0 < j - i := by omega
    have := Nat.le_of_dvd hpos hd
    omega
  · have hd := minimalPeriod_dvd_sub φ hij h.symm
    by_contra hne
    have hpos : 0 < i - j := by omega
    have := Nat.le_of_dvd hpos hd
    omega

end Orbits

/-! ### The orbit product -/

section OrbitProduct

variable {α T : Type*}

/-- A fixed tiling transports along iterates. -/
theorem fixed_iterate {φ : α → α} {σ : Equiv.Perm T} {F : α → T}
    (hF : ∀ c, F (φ c) = σ (F c)) (k : ℕ) (c : α) : F (φ^[k] c) = (σ ^ k) (F c) := by
  induction k generalizing c with
  | zero => simp
  | succ k ih => rw [iterate_succ_apply', hF, ih, pow_succ', Equiv.Perm.mul_apply]

/-- Powers of `σ` at a design fixed by `σ ^ p` only depend on the exponent modulo `p`. -/
theorem pow_apply_mul {σ : Equiv.Perm T} {p : ℕ} {d : T} (hd : (σ ^ p) d = d) (q : ℕ) :
    (σ ^ (p * q)) d = d := by
  induction q with
  | zero => simp
  | succ q ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hd, ih]

theorem mem_permOrbits [Fintype α] [DecidableEq α] (φ : Equiv.Perm α) {θ : Finset α} :
    θ ∈ permOrbits φ ↔ ∃ c, permOrbit φ c = θ := by
  unfold permOrbits
  simp

/-- A chosen cell of an orbit. -/
noncomputable def orbitRep [Fintype α] [DecidableEq α] (φ : Equiv.Perm α) (θ : permOrbits φ) :
    α :=
  Classical.choose ((mem_permOrbits φ).1 θ.2)

theorem permOrbit_orbitRep [Fintype α] [DecidableEq α] (φ : Equiv.Perm α) (θ : permOrbits φ) :
    permOrbit φ (orbitRep φ θ) = θ.1 :=
  Classical.choose_spec ((mem_permOrbits φ).1 θ.2)

theorem card_orbit [Fintype α] [DecidableEq α] (φ : Equiv.Perm α) (θ : permOrbits φ) :
    θ.1.card = minimalPeriod φ (orbitRep φ θ) := by
  rw [← permOrbit_orbitRep φ θ, card_permOrbit]

/-- The orbit of a cell, as an element of the set of orbits. -/
noncomputable def orbitOf [Fintype α] [DecidableEq α] (φ : Equiv.Perm α) (c : α) :
    permOrbits φ :=
  ⟨permOrbit φ c, (mem_permOrbits φ).2 ⟨c, rfl⟩⟩

theorem orbitOf_orbitRep [Fintype α] [DecidableEq α] (φ : Equiv.Perm α) (θ : permOrbits φ) :
    orbitOf φ (orbitRep φ θ) = θ :=
  Subtype.ext (permOrbit_orbitRep φ θ)

theorem orbitOf_apply [Fintype α] [DecidableEq α] (φ : Equiv.Perm α) (c : α) :
    orbitOf φ (φ c) = orbitOf φ c :=
  Subtype.ext (permOrbit_apply φ c)

theorem exists_idx [Fintype α] [DecidableEq α] (φ : Equiv.Perm α) (c : α) :
    ∃ k, φ^[k] (orbitRep φ (orbitOf φ c)) = c := by
  have hc : c ∈ permOrbit φ (orbitRep φ (orbitOf φ c)) := by
    rw [permOrbit_orbitRep]
    exact self_mem_permOrbit φ c
  obtain ⟨k, hk⟩ := (mem_permOrbit φ).1 hc
  exact ⟨k, by rw [← pow_apply_eq_iterate]; exact hk⟩

theorem mem_iff_orbitOf_eq [Fintype α] [DecidableEq α] (φ : Equiv.Perm α) (θ : permOrbits φ)
    (c : α) : c ∈ θ.1 ↔ orbitOf φ c = θ := by
  constructor
  · intro h
    apply Subtype.ext
    rw [← permOrbit_orbitRep φ θ] at h ⊢
    exact permOrbit_eq_of_mem φ h
  · rintro rfl
    exact self_mem_permOrbit φ c

/-- Different exponents reaching the same cell act equally on a design of the right period. -/
theorem pow_apply_eq_of_iterate_eq [Finite α] {φ : Equiv.Perm α} {σ : Equiv.Perm T} {x : α}
    {d : T} (hd : (σ ^ minimalPeriod φ x) d = d) {i j : ℕ} (h : φ^[i] x = φ^[j] x) :
    (σ ^ i) d = (σ ^ j) d := by
  wlog hij : i ≤ j generalizing i j
  · exact (this h.symm (le_of_not_ge hij)).symm
  obtain ⟨q, hq⟩ := minimalPeriod_dvd_sub φ hij h
  have hsub : (σ ^ (j - i)) d = d := by rw [hq]; exact pow_apply_mul hd q
  calc (σ ^ i) d = (σ ^ i) ((σ ^ (j - i)) d) := by rw [hsub]
    _ = (σ ^ j) d := by rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hij]

/-- **Fixed tilings by orbit representatives.** A fixed tiling is determined by its values at the
chosen cells of the orbits, and the value at the chosen cell of an orbit of length `k` is any
design fixed by `σ ^ k`. -/
noncomputable def orbitEquiv [Fintype α] [DecidableEq α] (φ : Equiv.Perm α) (σ : Equiv.Perm T) :
    {F : α → T // ∀ c, F (φ c) = σ (F c)} ≃
      ((θ : permOrbits φ) → {d : T // (σ ^ θ.1.card) d = d}) := by
  classical
  let idx (c : α) : ℕ := Classical.choose (exists_idx φ c)
  have hidx (c : α) : φ^[idx c] (orbitRep φ (orbitOf φ c)) = c :=
    Classical.choose_spec (exists_idx φ c)
  let ext (g : (θ : permOrbits φ) → {d : T // (σ ^ θ.1.card) d = d}) (c : α) : T :=
    (σ ^ idx c) (g (orbitOf φ c)).1
  have hext (g : (θ : permOrbits φ) → {d : T // (σ ^ θ.1.card) d = d}) (θ : permOrbits φ)
      (c : α) (hc : orbitOf φ c = θ) (k : ℕ) (hk : φ^[k] (orbitRep φ θ) = c) :
      ext g c = (σ ^ k) (g θ).1 := by
    subst hc
    apply pow_apply_eq_of_iterate_eq (φ := φ) (x := orbitRep φ (orbitOf φ c))
    · rw [← card_orbit]
      exact (g (orbitOf φ c)).2
    · rw [hidx, hk]
  refine
    { toFun := fun F θ => ⟨F.1 (orbitRep φ θ), ?_⟩
      invFun := fun g => ⟨ext g, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · rw [card_orbit, ← fixed_iterate F.2, iterate_minimalPeriod]
  · intro c
    have h1 := hext g (orbitOf φ c) (φ c) (orbitOf_apply φ c) (idx c + 1)
      (by rw [iterate_succ_apply', hidx])
    rw [h1, pow_succ', Equiv.Perm.mul_apply]
  · intro F
    apply Subtype.ext
    funext c
    change (σ ^ idx c) (F.1 (orbitRep φ (orbitOf φ c))) = F.1 c
    rw [← fixed_iterate F.2, hidx]
  · intro g
    funext θ
    apply Subtype.ext
    change ext g (orbitRep φ θ) = (g θ).1
    rw [hext g θ (orbitRep φ θ) (orbitOf_orbitRep φ θ) 0 rfl]
    rfl

/-- **Theorem 20 (orbit product).** -/
theorem orbit_product [Fintype α] [DecidableEq α] [Fintype T] [DecidableEq T]
    (φ : Equiv.Perm α) (σ : Equiv.Perm T) :
    fixedTilingCount φ σ = ∏ θ ∈ permOrbits φ, tileFixedCount σ θ.card := by
  classical
  rw [fixedTilingCount, Fintype.card_congr (orbitEquiv φ σ), Fintype.card_pi,
    ← Finset.prod_coe_sort (permOrbits φ)]
  rfl

/-- **Fixed tilings by classes of orbits.** Let `κ` be an invariant of the cells under `φ` such
that the orbit length of every cell is a function `j` of its class. Then the number of fixed
tilings is the product over the classes `i` of `t (j i) ^ (#{c | κ c = i} / j i)`. -/
theorem fixedTilingCount_classes [Fintype α] [DecidableEq α] [Fintype T] [DecidableEq T]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ : α → α) (hφ : Injective φ) (σ : Equiv.Perm T) (κ : α → ι) (hκ : ∀ c, κ (φ c) = κ c)
    (j : ι → ℕ) (hj : ∀ c, minimalPeriod φ c = j (κ c)) :
    fixedTilingCount φ σ = ∏ i, tileFixedCount σ (j i) ^ (#{c | κ c = i} / j i) := by
  classical
  let e : Equiv.Perm α := Equiv.ofBijective φ (Finite.injective_iff_bijective.mp hφ)
  have he : (⇑e : α → α) = φ := rfl
  have hκit (k : ℕ) (c : α) : κ (φ^[k] c) = κ c := by
    induction k with
    | zero => rfl
    | succ k ih => rw [iterate_succ_apply', hκ, ih]
  let g (θ : permOrbits e) : ι := κ (orbitRep e θ)
  have hgc (θ : permOrbits e) (c : α) (hc : orbitOf e c = θ) : κ c = g θ := by
    subst hc
    obtain ⟨k, hk⟩ := exists_idx e c
    change κ c = κ (orbitRep e (orbitOf e c))
    conv_lhs => rw [← hk]
    rw [he, hκit]
  have hcardθ (θ : permOrbits e) : θ.1.card = j (g θ) := by
    rw [card_orbit, he, hj]
  have hcount (i : ι) : #{c | κ c = i} = #{θ | g θ = i} * j i := by
    rw [card_eq_sum_card_fiberwise (f := orbitOf e) (t := univ)
      (fun _ _ => mem_coe.2 (mem_univ _))]
    have hfib (θ : permOrbits e) :
        #{c ∈ ({c | κ c = i} : Finset α) | orbitOf e c = θ} = if g θ = i then j i else 0 := by
      have hset : ({c ∈ ({c | κ c = i} : Finset α) | orbitOf e c = θ}) =
          if g θ = i then θ.1 else ∅ := by
        ext c
        simp only [mem_filter, mem_univ, true_and]
        split_ifs with h
        · rw [mem_iff_orbitOf_eq]
          exact ⟨fun h' => h'.2, fun hc => ⟨(hgc θ c hc).trans h, hc⟩⟩
        · simp only [notMem_empty, iff_false, not_and]
          intro hκc hc
          exact h ((hgc θ c hc).symm.trans hκc)
      rw [hset]
      split_ifs with h
      · rw [hcardθ, h]
      · rfl
    simp_rw [hfib]
    rw [sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul]
  have h1 : fixedTilingCount φ σ = fixedTilingCount e σ := rfl
  rw [h1, orbit_product, ← prod_coe_sort (permOrbits e), ← prod_fiberwise univ g]
  refine prod_congr rfl fun i _ => ?_
  rw [prod_congr rfl (fun θ hθ => by rw [hcardθ, (mem_filter.1 hθ).2]), prod_const]
  congr 1
  rw [hcount]
  rcases Nat.eq_zero_or_pos (j i) with h0 | hpos
  · have hzero : #{θ | g θ = i} = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]
      intro θ _ hθ
      have hc := hcardθ θ
      rw [hθ, h0] at hc
      have hne : θ.1.Nonempty :=
        ⟨orbitRep e θ, by rw [← permOrbit_orbitRep]; exact self_mem_permOrbit e _⟩
      rw [← card_pos, hc] at hne
      exact absurd hne (lt_irrefl 0)
    rw [hzero]
    simp
  · rw [Nat.mul_div_cancel _ hpos]

end OrbitProduct

/-! ### Consequences of the orbit product -/

section Consequences

variable {α T : Type*}

theorem tileFixedCount_of_dvd [Fintype T] [DecidableEq T] {σ : Equiv.Perm T} {p k : ℕ}
    (hσ : σ ^ p = 1) (hk : p ∣ k) : tileFixedCount σ k = Fintype.card T := by
  obtain ⟨q, rfl⟩ := hk
  unfold tileFixedCount
  rw [pow_mul, hσ, one_pow, Fintype.card_subtype]
  simp

theorem tileFixedCount_odd [Fintype T] [DecidableEq T] {σ : Equiv.Perm T} {k : ℕ}
    (hσ : σ ^ 2 = 1) (hk : Odd k) : tileFixedCount σ k = tileFixedCount σ 1 := by
  obtain ⟨q, rfl⟩ := hk
  unfold tileFixedCount
  rw [pow_succ, pow_mul, hσ, one_pow, one_mul, pow_one]

theorem minimalPeriod_eq_of_iff {f : α → α} {x : α} {q : ℕ} (h : ∀ k, f^[k] x = x ↔ q ∣ k) :
    minimalPeriod f x = q :=
  Nat.dvd_antisymm (isPeriodicPt_iff_minimalPeriod_dvd.1 ((h q).2 dvd_rfl))
    ((h _).1 (iterate_minimalPeriod))

/-- **Fixed tilings of an involution.** -/
theorem fixedTilingCount_involutive [Fintype α] [DecidableEq α] [Fintype T] [DecidableEq T]
    (φ : α → α) (hφ : Involutive φ) (σ : Equiv.Perm T) (hσ : σ ^ 2 = 1) :
    fixedTilingCount φ σ = tileFixedCount σ 1 ^ #{c | φ c = c} *
      Fintype.card T ^ ((Fintype.card α - #{c | φ c = c}) / 2) := by
  classical
  have hfix (c : α) : φ (φ c) = φ c ↔ φ c = c := by
    rw [hφ c]
    exact eq_comm
  rw [fixedTilingCount_classes φ hφ.injective σ (fun c => decide (φ c = c))
    (fun c => by simp only [hfix]) (fun b => if b then 1 else 2)]
  · rw [Fintype.prod_bool]
    simp only [↓reduceIte, Nat.div_one, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq,
      decide_eq_false_iff_not]
    rw [tileFixedCount_of_dvd hσ dvd_rfl, filter_not, card_sdiff_of_subset (filter_subset _ _),
      card_univ]
  · intro c
    by_cases hc : φ c = c
    · simp only [hc, decide_true, ↓reduceIte]
      exact minimalPeriod_eq_one_iff_isFixedPt.2 hc
    · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hd : minimalPeriod φ c ∣ 2 :=
        isPeriodicPt_iff_minimalPeriod_dvd.1 (show φ^[2] c = c from hφ c)
      rcases (Nat.dvd_prime Nat.prime_two).1 hd with h1 | h2
      · exact absurd (minimalPeriod_eq_one_iff_isFixedPt.1 h1) hc
      · exact h2

/-- **Fixed tilings of a map of order dividing four.** -/
theorem fixedTilingCount_orderFour [Fintype α] [DecidableEq α] [Fintype T] [DecidableEq T]
    (φ : α → α) (hφ : ∀ c, φ (φ (φ (φ c))) = c) (σ : Equiv.Perm T) (hσ : σ ^ 4 = 1) :
    fixedTilingCount φ σ = tileFixedCount σ 1 ^ #{c | φ c = c} *
      tileFixedCount σ 2 ^ ((#{c | φ (φ c) = c} - #{c | φ c = c}) / 2) *
      Fintype.card T ^ ((Fintype.card α - #{c | φ (φ c) = c}) / 4) := by
  classical
  have hinj : Injective φ := fun x y h => by
    have := congrArg (fun z => φ (φ (φ z))) h
    simpa only [hφ] using this
  have hfix (c : α) : φ (φ c) = φ c ↔ φ c = c := hinj.eq_iff
  have hfix2 (c : α) : φ (φ (φ c)) = φ c ↔ φ (φ c) = c := hinj.eq_iff
  have hsub (c : α) : φ c = c → φ (φ c) = c := fun h => by rw [h, h]
  let κ (c : α) : Fin 3 := if φ c = c then 0 else if φ (φ c) = c then 1 else 2
  let j (i : Fin 3) : ℕ := if i = 0 then 1 else if i = 1 then 2 else 4
  rw [fixedTilingCount_classes φ hinj σ κ (fun c => by simp only [κ, hfix, hfix2]) j]
  · rw [Fin.prod_univ_three]
    have e0 : #{c | κ c = 0} =
        #{c | φ c = c} := by
      congr 1
      ext c
      simp only [κ, mem_filter, mem_univ, true_and]
      by_cases h1 : φ c = c <;> by_cases h2 : φ (φ c) = c <;> simp [h1, h2]
    have e1 : #{c | κ c = 1} =
        #{c | φ (φ c) = c} - #{c | φ c = c} := by
      rw [← card_sdiff_of_subset (monotone_filter_right _ (fun c _ => hsub c))]
      congr 1
      ext c
      simp only [κ, mem_filter, mem_univ, true_and, mem_sdiff]
      by_cases h1 : φ c = c <;> by_cases h2 : φ (φ c) = c <;> simp [h1, h2]
    have e2 : #{c | κ c = 2} =
        Fintype.card α - #{c | φ (φ c) = c} := by
      rw [← card_univ, ← card_sdiff_of_subset (filter_subset _ _)]
      congr 1
      ext c
      simp only [κ, mem_filter, mem_univ, true_and, mem_sdiff]
      by_cases h1 : φ c = c <;> by_cases h2 : φ (φ c) = c <;> simp [h1, h2]
    have hj0 : j 0 = 1 := rfl
    have hj1 : j 1 = 2 := rfl
    have hj2 : j 2 = 4 := rfl
    rw [hj0, hj1, hj2, e0, e1, e2, Nat.div_one, tileFixedCount_of_dvd hσ dvd_rfl]
  · intro c
    have hd : minimalPeriod φ c ∣ 4 :=
      isPeriodicPt_iff_minimalPeriod_dvd.1 (show φ^[4] c = c from hφ c)
    have h1 : minimalPeriod φ c = 1 ↔ φ c = c := minimalPeriod_eq_one_iff_isFixedPt
    have h2 : minimalPeriod φ c ∣ 2 ↔ φ (φ c) = c :=
      (isPeriodicPt_iff_minimalPeriod_dvd (n := 2)).symm
    have hle : minimalPeriod φ c ≤ 4 := Nat.le_of_dvd (by norm_num) hd
    have hpos : 0 < minimalPeriod φ c := by
      have := Nat.pos_of_dvd_of_pos hd (by norm_num)
      exact this
    simp only [κ, j]
    by_cases hc1 : φ c = c
    · simp [hc1, h1.2 hc1]
    · by_cases hc2 : φ (φ c) = c
      · simp only [hc1, hc2, ↓reduceIte, ↓reduceIte]
        have := h2.2 hc2
        interval_cases h : minimalPeriod φ c <;> simp_all
      · simp only [hc1, hc2, ↓reduceIte]
        interval_cases h : minimalPeriod φ c <;> simp_all

/-- Fixed-tiling counts are invariant under relabelling the cells. -/
theorem fixedTilingCount_conj {β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] [Fintype T] [DecidableEq T] (e : α ≃ β) (φ : α → α) (σ : Equiv.Perm T) :
    fixedTilingCount φ σ = fixedTilingCount (fun b => e (φ (e.symm b))) σ := by
  unfold fixedTilingCount
  refine Fintype.card_congr
    { toFun := fun F => ⟨fun b => F.1 (e.symm b), fun b => by simpa using F.2 (e.symm b)⟩
      invFun := fun G => ⟨fun a => G.1 (e a), fun a => by simpa using G.2 (e a)⟩
      left_inv := fun F => by ext; simp
      right_inv := fun G => by ext; simp }

end Consequences

/-! ### Counting in `ZMod n` -/

section ZModCounts

/-- The number of solutions of `x = -1 - x - a` in `ZMod n`. -/
noncomputable def reflCount (n : ℕ) [NeZero n] (a : ZMod n) : ℕ := #{x : ZMod n | x = -1 - x - a}

theorem reflCount_odd (n : ℕ) [NeZero n] (hn : Odd n) (a : ZMod n) : reflCount n a = 1 := by
  have h := reflection_shift_solutions_odd n a hn
  rw [reflCount, card_eq_one]
  refine ⟨(((n + 1) / 2 : ℕ) : ZMod n) * (-1 - a), ?_⟩
  ext x
  simpa using Set.ext_iff.1 h x

theorem reflCount_even (n : ℕ) [NeZero n] (hn : Even n) (a : ZMod n) :
    reflCount n a = if Odd a.val then 2 else 0 := by
  split_ifs with ha
  · have h := reflection_shift_solutions_even_odd n a hn ha
    have hne : ((((-1 : ℤ) - a.val) / 2 : ℤ) : ZMod n) ≠
        ((((n : ℤ) - 1 - a.val) / 2 : ℤ) : ZMod n) := by
      obtain ⟨k, hk⟩ := hn
      obtain ⟨j, hj⟩ := ha
      have hu : ((-1 : ℤ) - a.val) / 2 = -(j : ℤ) - 1 := by rw [hj]; push_cast; omega
      have hv : ((n : ℤ) - 1 - a.val) / 2 = (k : ℤ) - j - 1 := by rw [hj, hk]; push_cast; omega
      intro heq
      rw [hu, hv] at heq
      push_cast at heq
      have hk0 : ((k : ℕ) : ZMod n) = 0 := by linear_combination -heq
      rw [ZMod.natCast_eq_zero_iff] at hk0
      have hkpos : 0 < k := by
        have := NeZero.ne n
        omega
      have := Nat.le_of_dvd hkpos hk0
      omega
    rw [reflCount, card_eq_two]
    refine ⟨_, _, hne, ?_⟩
    ext x
    simpa using Set.ext_iff.1 h x
  · have h := reflection_shift_solutions_even_even n a hn (Nat.not_odd_iff_even.1 ha)
    rw [reflCount, card_eq_zero, filter_eq_empty_iff]
    intro x _ hx
    exact (Set.ext_iff.1 h x).1 hx

/-- The fixed points of `x ↦ -1 - (x + a)` are the solutions counted by `reflCount`. -/
theorem card_refl_fixed (n : ℕ) [NeZero n] (a : ZMod n) :
    #{x : ZMod n | -1 - (x + a) = x} = reflCount n a := by
  rw [reflCount]
  congr 1
  ext x
  simp only [mem_filter, mem_univ, true_and]
  constructor <;> intro h <;> linear_combination -h

theorem card_odd_val (n : ℕ) [NeZero n] (hn : Even n) :
    #{a : ZMod n | Odd a.val} = n / 2 := by
  obtain ⟨k, hk⟩ := hn
  have hmap : ({a : ZMod n | Odd a.val} : Finset (ZMod n)).map
      ⟨ZMod.val, ZMod.val_injective n⟩ = (range n).filter Odd := by
    ext y
    simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coeFn_mk, mem_range]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨ZMod.val_lt a, ha⟩
    · rintro ⟨hy, hodd⟩
      exact ⟨(y : ZMod n), by rwa [ZMod.val_cast_of_lt hy], ZMod.val_cast_of_lt hy⟩
  rw [← card_map, hmap, hk]
  have key (k : ℕ) : #((range (k + k)).filter Odd) = k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [show k + 1 + (k + 1) = (k + k) + 1 + 1 by omega, range_add_one, range_add_one,
        filter_insert, filter_insert]
      have h1 : Odd (k + k + 1) := ⟨k, by ring⟩
      have h2 : ¬ Odd (k + k) := Nat.not_odd_iff_even.2 ⟨k, rfl⟩
      simp only [h1, h2, ↓reduceIte]
      rw [card_insert_of_notMem, ih]
      simp
  rw [key]
  omega

/-- A sum over `ZMod n`, `n` even, of a quantity depending only on the parity of `a.val`. -/
theorem sum_parity (n : ℕ) [NeZero n] (hn : Even n) (u v : ℕ) :
    ∑ a : ZMod n, (if Odd a.val then u else v) = n / 2 * u + n / 2 * v := by
  rw [sum_ite, sum_const, sum_const, smul_eq_mul, smul_eq_mul, card_odd_val n hn, filter_not,
    card_sdiff_of_subset (filter_subset _ _), card_odd_val n hn, card_univ, ZMod.card]
  obtain ⟨k, rfl⟩ := hn
  congr 2
  omega

theorem sum_reflCount_even (n : ℕ) [NeZero n] (hn : Even n) (g : ℕ → ℕ) :
    ∑ a : ZMod n, g (reflCount n a) = n / 2 * g 2 + n / 2 * g 0 := by
  simp_rw [reflCount_even n hn, apply_ite g]
  exact sum_parity n hn _ _

/-- In a cyclic group, exactly `φ(d)` elements have additive order `d`. -/
theorem sum_addOrderOf (n : ℕ) [NeZero n] (f : ℕ → ℕ) :
    ∑ a : ZMod n, f (addOrderOf a) = ∑ d ∈ n.divisors, Nat.totient d * f d := by
  classical
  calc
    _ = ∑ d ∈ n.divisors, ∑ a : ZMod n with addOrderOf a = d, f d := by
      rw [Finset.sum_fiberwise_eq_sum_filter']
      have mem (a : ZMod n) : addOrderOf a ∈ n.divisors :=
        Nat.mem_divisors.mpr ⟨by simpa using addOrderOf_dvd_card (x := a), NeZero.ne n⟩
      simp [mem]
    _ = _ := Finset.sum_congr rfl fun d hd => by
      have dvd : d ∣ Fintype.card (ZMod n) := by simpa using (Nat.mem_divisors.mp hd).1
      simp only [Finset.sum_const, smul_eq_mul, IsAddCyclic.card_addOrderOf_eq_totient dvd]

/-- Fixed points of a product map. -/
theorem card_fixed_prod {n m : ℕ} [NeZero n] [NeZero m] (f : ZMod n → ZMod n)
    (g : ZMod m → ZMod m) :
    #{c : ZMod n × ZMod m | (f c.1, g c.2) = c} = #{x | f x = x} * #{y | g y = y} := by
  rw [← card_product]
  congr 1
  ext c
  simp [Prod.ext_iff]

end ZModCounts

/-! ### The half-turn -/

section HalfTurn

variable {T : Type*} [Fintype T] [DecidableEq T]

/-- Fixed tilings of the shifted half-turn. -/
theorem r2_shift_count (n m : ℕ) [NeZero n] [NeZero m] (σ : Equiv.Perm T) (hσ : σ ^ 2 = 1)
    (a : ZMod n) (b : ZMod m) :
    fixedTilingCount (fun c => cellR2 n m (c.1 + a, c.2 + b)) σ =
      tileFixedCount σ 1 ^ (reflCount n a * reflCount m b) *
        Fintype.card T ^ ((n * m - reflCount n a * reflCount m b) / 2) := by
  have hinv : Involutive (fun c : ZMod n × ZMod m => cellR2 n m (c.1 + a, c.2 + b)) := by
    intro c
    simp only [cellR2]
    ext <;> ring
  rw [fixedTilingCount_involutive _ hinv σ hσ]
  have hfix : #{c : ZMod n × ZMod m | cellR2 n m (c.1 + a, c.2 + b) = c} =
      reflCount n a * reflCount m b := by
    rw [← card_refl_fixed, ← card_refl_fixed]
    exact card_fixed_prod (fun x => -1 - (x + a)) (fun y => -1 - (y + b))
  rw [hfix]
  simp

theorem r2_count_zero (n m : ℕ) [NeZero n] [NeZero m] (σ : Equiv.Perm T) (hσ : σ ^ 2 = 1) :
    fixedTilingCount (cellR2 n m) σ =
      tileFixedCount σ 1 ^ (reflCount n 0 * reflCount m 0) *
        Fintype.card T ^ ((n * m - reflCount n 0 * reflCount m 0) / 2) := by
  rw [← r2_shift_count n m σ hσ 0 0]
  simp

theorem reflCount_even_zero (n : ℕ) [NeZero n] (hn : Even n) : reflCount n 0 = 0 := by
  rw [reflCount_even n hn]
  simp

end HalfTurn

end GridCylinderTorusTilingsClosed

open GridCylinderTorusTilingsClosed

section HalfTurnTheorems

/-- **Rectangular-grid tilings fixed by the half-turn, $nm$ even.** Let $n$ and $m$ be positive
integers with $nm$ even, let $T$ be a finite set of tiles and let $\sigma$ be a permutation of $T$
with $\sigma^2 = 1$. Let $r^2$ be the half-turn of $\mathbb{Z}/n \times \mathbb{Z}/m$ given by
$r^2(x, y) = (-1 - x, -1 - y)$. Then the number of tilings
$F : \mathbb{Z}/n \times \mathbb{Z}/m \to T$ with $F(r^2(c)) = \sigma(F(c))$ for every cell $c$
equals $|T|^{nm/2}$.

Source: Peter Kagey, William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
        Journal of Integer Sequences 27 (2024), Article 24.6.1, Theorem 22. -/
public theorem rectangularGrid_r2_even {T : Type*} [Fintype T] [DecidableEq T]
    (n m : ℕ) [NeZero n] [NeZero m] (σ : Equiv.Perm T) (hσ : σ ^ 2 = 1)
    (heven : Even (n * m)) :
    fixedTilingCount (cellR2 n m) σ = Fintype.card T ^ (n * m / 2) := by
  rw [r2_count_zero n m σ hσ]
  have h0 : reflCount n 0 * reflCount m 0 = 0 := by
    rcases Nat.even_mul.1 heven with h | h
    · rw [reflCount_even_zero n h, zero_mul]
    · rw [reflCount_even_zero m h, mul_zero]
  rw [h0]
  simp

/-- **Rectangular-grid tilings fixed by the half-turn, $nm$ odd.** Let $n$ and $m$ be positive
integers with $nm$ odd, let $T$ be a finite set of tiles, let $\sigma$ be a permutation of $T$ with
$\sigma^2 = 1$, and let $t$ be the number of tiles $d \in T$ with $\sigma(d) = d$. Let $r^2$ be
the half-turn of $\mathbb{Z}/n \times \mathbb{Z}/m$ given by $r^2(x, y) = (-1 - x, -1 - y)$. Then
the number of tilings $F : \mathbb{Z}/n \times \mathbb{Z}/m \to T$ with
$F(r^2(c)) = \sigma(F(c))$ for every cell $c$ equals $|T|^{(nm-1)/2} \, t$.

Source: Peter Kagey, William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
        Journal of Integer Sequences 27 (2024), Article 24.6.1, Theorem 22. -/
public theorem rectangularGrid_r2_odd {T : Type*} [Fintype T] [DecidableEq T]
    (n m : ℕ) [NeZero n] [NeZero m] (σ : Equiv.Perm T) (hσ : σ ^ 2 = 1)
    (hodd : Odd (n * m)) :
    fixedTilingCount (cellR2 n m) σ =
      Fintype.card T ^ ((n * m - 1) / 2) * tileFixedCount σ 1 := by
  rw [r2_count_zero n m σ hσ, reflCount_odd n (Nat.odd_mul.1 hodd).1,
    reflCount_odd m (Nat.odd_mul.1 hodd).2]
  ring

end HalfTurnTheorems

namespace GridCylinderTorusTilingsClosed

open Function Finset

variable {T : Type*} [Fintype T] [DecidableEq T]

theorem cylinder_r2_sum (n m : ℕ) [NeZero n] [NeZero m] (σ : Equiv.Perm T) (hσ : σ ^ 2 = 1) :
    cylinderShiftSum n m (cellR2 n m) σ = ∑ a : ZMod n,
      (tileFixedCount σ 1 ^ (reflCount n a * reflCount m 0) *
        Fintype.card T ^ ((n * m - reflCount n a * reflCount m 0) / 2)) := by
  rw [cylinderShiftSum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← r2_shift_count n m σ hσ a 0]
  simp

theorem torus_r2_sum (n m : ℕ) [NeZero n] [NeZero m] (σ : Equiv.Perm T) (hσ : σ ^ 2 = 1) :
    torusShiftSum n m (cellR2 n m) σ = ∑ a : ZMod n, ∑ b : ZMod m,
      (tileFixedCount σ 1 ^ (reflCount n a * reflCount m b) *
        Fintype.card T ^ ((n * m - reflCount n a * reflCount m b) / 2)) := by
  rw [torusShiftSum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [← r2_shift_count n m σ hσ a b]

end GridCylinderTorusTilingsClosed

section HalfTurnSums

/-- **Cylinder fixed-tiling count for the half-turn when $m$ is odd and $n$ is even.** Let $T$ be
a finite set of tile designs, let $n, m \ge 1$ with $m$ odd and $n$ even, and let $\sigma$ be a
permutation of $T$ with $\sigma^2 = 1$. Let $r^2$ be the cell map
$(x, y) \mapsto (-1 - x, -1 - y)$ of $\mathbb{Z}/n \times \mathbb{Z}/m$, and let $t$ be the
number of designs fixed by $\sigma$. Then twice the cylinder shift sum of $r^2$ and $\sigma$
equals $n \left(|T|^{nm/2} + |T|^{(nm - 2)/2}\, t^2\right)$.

The identity is stated after multiplying by $2$, so that it involves no fractions.

Source: Peter Kagey, William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
        Journal of Integer Sequences 27 (2024), Article 24.6.1, Theorem 29. -/
public theorem cylinder_r2_m_odd_n_even {T : Type*} [Fintype T] [DecidableEq T]
    (n m : ℕ) [NeZero n] [NeZero m] (σ : Equiv.Perm T) (hσ : σ ^ 2 = 1)
    (hm : Odd m) (hn : Even n) :
    2 * cylinderShiftSum n m (cellR2 n m) σ =
      n * (Fintype.card T ^ (n * m / 2) +
        Fintype.card T ^ ((n * m - 2) / 2) * tileFixedCount σ 1 ^ 2) := by
  rw [cylinder_r2_sum n m σ hσ, reflCount_odd m hm,
    sum_reflCount_even n hn (fun k => tileFixedCount σ 1 ^ (k * 1) *
      Fintype.card T ^ ((n * m - k * 1) / 2))]
  obtain ⟨k, rfl⟩ := hn
  rw [show (k + k) / 2 = k by omega]
  simp only [mul_one, pow_zero, one_mul, Nat.sub_zero]
  ring

/-- **Cylinder fixed-tiling count for the half-turn when $m$ and $n$ are odd.** Let $T$ be a
finite set of tile designs, let $n, m \ge 1$ both be odd, and let $\sigma$ be a permutation of
$T$ with $\sigma^2 = 1$. Let $r^2$ be the cell map $(x, y) \mapsto (-1 - x, -1 - y)$ of
$\mathbb{Z}/n \times \mathbb{Z}/m$, and let $t$ be the number of designs fixed by $\sigma$. Then
the cylinder shift sum of $r^2$ and $\sigma$ equals $n \cdot |T|^{(nm - 1)/2} \cdot t$.

Source: Peter Kagey, William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
        Journal of Integer Sequences 27 (2024), Article 24.6.1, Theorem 29. -/
public theorem cylinder_r2_odd_odd {T : Type*} [Fintype T] [DecidableEq T]
    (n m : ℕ) [NeZero n] [NeZero m] (σ : Equiv.Perm T) (hσ : σ ^ 2 = 1)
    (hm : Odd m) (hn : Odd n) :
    cylinderShiftSum n m (cellR2 n m) σ =
      n * Fintype.card T ^ ((n * m - 1) / 2) * tileFixedCount σ 1 := by
  rw [cylinder_r2_sum n m σ hσ]
  simp only [reflCount_odd m hm, reflCount_odd n hn, Finset.sum_const, Finset.card_univ,
    ZMod.card, smul_eq_mul]
  ring

/-- **Half-turn fixed points on the rectangular torus, both sides even.** Let $T$ be a finite
set of tile designs, $\sigma$ a permutation of $T$ with $\sigma^2 = 1$, and $n, m$ positive even
integers. For a shift $(a, b) \in \mathbb{Z}/n \times \mathbb{Z}/m$, count the maps
$F : \mathbb{Z}/n \times \mathbb{Z}/m \to T$ with $F(-1-x-a, -1-y-b) = \sigma(F(x, y))$ for all
cells $(x, y)$, and let $\mathrm{fxpt}$ be the sum of these counts over all $nm$ shifts (the
torus fixed-point count of the half-turn $r^2$). Write $t_{\mathrm{id}} = |T|$ and let
$t_{r^2}$ be the number of designs $d \in T$ with $\sigma(d) = d$. Then
$$4\,\mathrm{fxpt} =
nm\left(3\,t_{\mathrm{id}}^{nm/2} + t_{\mathrm{id}}^{nm/2-2}\,t_{r^2}^4\right).$$

Source: Peter Kagey, William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
        Journal of Integer Sequences 27 (2024), Article 24.6.1, Theorem 35. -/
public theorem rectangularTorus_r2_even_even {T : Type*} [Fintype T] [DecidableEq T]
    (n m : ℕ) [NeZero n] [NeZero m] (σ : Equiv.Perm T) (hσ : σ ^ 2 = 1)
    (hn : Even n) (hm : Even m) :
    4 * torusShiftSum n m (cellR2 n m) σ =
      n * m * (3 * Fintype.card T ^ (n * m / 2) +
        Fintype.card T ^ (n * m / 2 - 2) * tileFixedCount σ 1 ^ 4) := by
  rw [torus_r2_sum n m σ hσ]
  set t := tileFixedCount σ 1
  set q := Fintype.card T
  let h (k : ℕ) := t ^ k * q ^ ((n * m - k) / 2)
  have inner (a : ZMod n) : ∑ b : ZMod m, t ^ (reflCount n a * reflCount m b) *
      q ^ ((n * m - reflCount n a * reflCount m b) / 2) =
      m / 2 * h (reflCount n a * 2) + m / 2 * h (reflCount n a * 0) :=
    sum_reflCount_even m hm (fun k => h (reflCount n a * k))
  simp_rw [inner]
  rw [sum_reflCount_even n hn (fun r => m / 2 * h (r * 2) + m / 2 * h (r * 0))]
  simp only [h, mul_zero, zero_mul, pow_zero, one_mul, Nat.sub_zero]
  have e4 : (n * m - 2 * 2) / 2 = n * m / 2 - 2 := by omega
  rw [show (2 : ℕ) * 2 = 4 by norm_num] at e4
  rw [show (2 : ℕ) * 2 = 4 by norm_num, e4]
  obtain ⟨k, rfl⟩ := hn
  obtain ⟨l, rfl⟩ := hm
  rw [show (k + k) / 2 = k by omega, show (l + l) / 2 = l by omega]
  ring

/-- **Half-turn fixed points on the rectangular torus, both sides odd.** Let $T$ be a finite
set of tile designs, $\sigma$ a permutation of $T$ with $\sigma^2 = 1$, and $n, m$ positive odd
integers. For a shift $(a, b) \in \mathbb{Z}/n \times \mathbb{Z}/m$, count the maps
$F : \mathbb{Z}/n \times \mathbb{Z}/m \to T$ with $F(-1-x-a, -1-y-b) = \sigma(F(x, y))$ for all
cells $(x, y)$, and let $\mathrm{fxpt}$ be the sum of these counts over all $nm$ shifts (the
torus fixed-point count of the half-turn $r^2$). Write $t_{\mathrm{id}} = |T|$ and let
$t_{r^2}$ be the number of designs $d \in T$ with $\sigma(d) = d$. Then
$$\mathrm{fxpt} = nm\,t_{\mathrm{id}}^{(nm-1)/2}\,t_{r^2}.$$

Source: Peter Kagey, William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
        Journal of Integer Sequences 27 (2024), Article 24.6.1, Theorem 35. -/
public theorem rectangularTorus_r2_odd_odd {T : Type*} [Fintype T] [DecidableEq T]
    (n m : ℕ) [NeZero n] [NeZero m] (σ : Equiv.Perm T) (hσ : σ ^ 2 = 1)
    (hn : Odd n) (hm : Odd m) :
    torusShiftSum n m (cellR2 n m) σ =
      n * m * Fintype.card T ^ ((n * m - 1) / 2) * tileFixedCount σ 1 := by
  rw [torus_r2_sum n m σ hσ]
  simp only [reflCount_odd m hm, reflCount_odd n hn, Finset.sum_const, Finset.card_univ,
    ZMod.card, smul_eq_mul]
  ring

/-- **Half-turn fixed points on the rectangular torus, $n$ even and $m$ odd.** Let $T$ be a
finite set of tile designs, $\sigma$ a permutation of $T$ with $\sigma^2 = 1$, $n$ a positive
even integer and $m$ a positive odd integer. For a shift
$(a, b) \in \mathbb{Z}/n \times \mathbb{Z}/m$, count the maps
$F : \mathbb{Z}/n \times \mathbb{Z}/m \to T$ with $F(-1-x-a, -1-y-b) = \sigma(F(x, y))$ for all
cells $(x, y)$, and let $\mathrm{fxpt}$ be the sum of these counts over all $nm$ shifts (the
torus fixed-point count of the half-turn $r^2$). Write $t_{\mathrm{id}} = |T|$ and let
$t_{r^2}$ be the number of designs $d \in T$ with $\sigma(d) = d$. Then
$$2\,\mathrm{fxpt} = nm\left(t_{\mathrm{id}}^{nm/2} + t_{\mathrm{id}}^{nm/2-1}\,t_{r^2}^2\right).$$

Source: Peter Kagey, William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
        Journal of Integer Sequences 27 (2024), Article 24.6.1, Theorem 35. -/
public theorem rectangularTorus_r2_even_odd {T : Type*} [Fintype T] [DecidableEq T]
    (n m : ℕ) [NeZero n] [NeZero m] (σ : Equiv.Perm T) (hσ : σ ^ 2 = 1)
    (hn : Even n) (hm : Odd m) :
    2 * torusShiftSum n m (cellR2 n m) σ =
      n * m * (Fintype.card T ^ (n * m / 2) +
        Fintype.card T ^ (n * m / 2 - 1) * tileFixedCount σ 1 ^ 2) := by
  rw [torus_r2_sum n m σ hσ]
  simp only [reflCount_odd m hm, mul_one, Finset.sum_const, Finset.card_univ, ZMod.card,
    smul_eq_mul]
  rw [← Finset.mul_sum, sum_reflCount_even n hn (fun k => tileFixedCount σ 1 ^ k *
      Fintype.card T ^ ((n * m - k) / 2))]
  have e2 : (n * m - 2) / 2 = n * m / 2 - 1 := by omega
  rw [e2]
  obtain ⟨k, rfl⟩ := hn
  rw [show (k + k) / 2 = k by omega]
  simp only [pow_zero, one_mul, Nat.sub_zero]
  ring

/-- **Half-turn fixed points on the rectangular torus, $n$ odd and $m$ even.** Let $T$ be a
finite set of tile designs, $\sigma$ a permutation of $T$ with $\sigma^2 = 1$, $n$ a positive
odd integer and $m$ a positive even integer. For a shift
$(a, b) \in \mathbb{Z}/n \times \mathbb{Z}/m$, count the maps
$F : \mathbb{Z}/n \times \mathbb{Z}/m \to T$ with $F(-1-x-a, -1-y-b) = \sigma(F(x, y))$ for all
cells $(x, y)$, and let $\mathrm{fxpt}$ be the sum of these counts over all $nm$ shifts (the
torus fixed-point count of the half-turn $r^2$). Write $t_{\mathrm{id}} = |T|$ and let
$t_{r^2}$ be the number of designs $d \in T$ with $\sigma(d) = d$. Then
$$2\,\mathrm{fxpt} = nm\left(t_{\mathrm{id}}^{nm/2} + t_{\mathrm{id}}^{nm/2-1}\,t_{r^2}^2\right).$$

Source: Peter Kagey, William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
        Journal of Integer Sequences 27 (2024), Article 24.6.1, Theorem 35. -/
public theorem rectangularTorus_r2_odd_even {T : Type*} [Fintype T] [DecidableEq T]
    (n m : ℕ) [NeZero n] [NeZero m] (σ : Equiv.Perm T) (hσ : σ ^ 2 = 1)
    (hn : Odd n) (hm : Even m) :
    2 * torusShiftSum n m (cellR2 n m) σ =
      n * m * (Fintype.card T ^ (n * m / 2) +
        Fintype.card T ^ (n * m / 2 - 1) * tileFixedCount σ 1 ^ 2) := by
  rw [torus_r2_sum n m σ hσ]
  simp only [reflCount_odd n hn, one_mul]
  simp_rw [sum_reflCount_even m hm (fun k => tileFixedCount σ 1 ^ k *
      Fintype.card T ^ ((n * m - k) / 2))]
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
  have e2 : (n * m - 2) / 2 = n * m / 2 - 1 := by omega
  rw [e2]
  obtain ⟨k, rfl⟩ := hm
  rw [show (k + k) / 2 = k by omega]
  simp only [pow_zero, one_mul, Nat.sub_zero]
  ring

/-- **Fixed tilings of the odd square torus under a half-turn.** Let $n$ be an odd positive
integer, $T$ a finite set of tile designs and $\sigma$ a permutation of $T$ with $\sigma^2 = 1$,
and write $t_1$ for the number of designs $d \in T$ with $\sigma(d) = d$. Let $S$ be the torus
shift sum of the half-turn cell map $r^2(x, y) = (-1-x, -1-y)$ on $(\mathbb{Z}/n\mathbb{Z})^2$,
that is, the sum over all shifts $(a, b) \in (\mathbb{Z}/n\mathbb{Z})^2$ of the number of tilings
$F : (\mathbb{Z}/n\mathbb{Z})^2 \to T$ with $F(r^2(c + (a, b))) = \sigma(F(c))$ for every cell
$c$. Then $S = n^2 \, |T|^{(n^2-1)/2} \, t_1$.

Source: Peter Kagey, William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
        Journal of Integer Sequences 27 (2024), Article 24.6.1, Theorem 38. -/
public theorem squareTorus_r2_odd {T : Type*} [Fintype T] [DecidableEq T]
    (n : ℕ) [NeZero n] (σ : Equiv.Perm T) (hσ : σ ^ 2 = 1) (hn : Odd n) :
    torusShiftSum n n (cellR2 n n) σ =
      n ^ 2 * Fintype.card T ^ ((n ^ 2 - 1) / 2) * tileFixedCount σ 1 := by
  rw [rectangularTorus_r2_odd_odd n n σ hσ hn hn, sq]

/-- **Fixed tilings of the even square torus under a half-turn.** Let $n$ be an even positive
integer, $T$ a finite set of tile designs and $\sigma$ a permutation of $T$ with $\sigma^2 = 1$,
and write $t_1$ for the number of designs $d \in T$ with $\sigma(d) = d$. Let $S$ be the torus
shift sum of the half-turn cell map $r^2(x, y) = (-1-x, -1-y)$ on $(\mathbb{Z}/n\mathbb{Z})^2$,
that is, the sum over all shifts $(a, b) \in (\mathbb{Z}/n\mathbb{Z})^2$ of the number of tilings
$F : (\mathbb{Z}/n\mathbb{Z})^2 \to T$ with $F(r^2(c + (a, b))) = \sigma(F(c))$ for every cell
$c$. Then $4S = n^2 \left(3 \, |T|^{n^2/2} + |T|^{n^2/2 - 2} \, t_1^4\right)$.

Multiplying by four replaces the paper's coefficients $3/4$ and $1/4$ by integers.

Source: Peter Kagey, William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
        Journal of Integer Sequences 27 (2024), Article 24.6.1, Theorem 38. -/
public theorem squareTorus_r2_even {T : Type*} [Fintype T] [DecidableEq T]
    (n : ℕ) [NeZero n] (σ : Equiv.Perm T) (hσ : σ ^ 2 = 1) (hn : Even n) :
    4 * torusShiftSum n n (cellR2 n n) σ =
      n ^ 2 * (3 * Fintype.card T ^ (n ^ 2 / 2) +
        Fintype.card T ^ (n ^ 2 / 2 - 2) * tileFixedCount σ 1 ^ 4) := by
  rw [rectangularTorus_r2_even_even n n σ hσ hn hn, sq]

end HalfTurnSums

namespace GridCylinderTorusTilingsClosed

open Function Finset

variable {T : Type*} [Fintype T] [DecidableEq T]

theorem odd_val_iff (n : ℕ) [NeZero n] (hn : Even n) (x : ZMod n) :
    Odd x.val ↔ ZMod.castHom (even_iff_two_dvd.mp hn) (ZMod 2) x = 1 := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val, ← Nat.not_even_iff_odd,
    ← ZMod.natCast_eq_zero_iff_even]
  generalize ((x.val : ℕ) : ZMod 2) = t
  revert t
  decide

theorem odd_val_sub_iff (n : ℕ) [NeZero n] (hn : Even n) (a b : ZMod n) :
    Odd (b - a).val ↔ Odd (a + b).val := by
  rw [odd_val_iff n hn, odd_val_iff n hn, map_sub, map_add]
  generalize ZMod.castHom (even_iff_two_dvd.mp hn) (ZMod 2) a = u
  generalize ZMod.castHom (even_iff_two_dvd.mp hn) (ZMod 2) b = v
  revert u v
  decide

/-- Fixed tilings of the shifted quarter-turn. -/
theorem r_shift_count (n : ℕ) [NeZero n] (σ : Equiv.Perm T) (hσ : σ ^ 4 = 1) (a b : ZMod n) :
    fixedTilingCount (fun c => cellR n (c.1 + a, c.2 + b)) σ =
      tileFixedCount σ 1 ^ reflCount n (a + b) *
        tileFixedCount σ 2 ^ ((reflCount n (a + b) * reflCount n (b - a) -
          reflCount n (a + b)) / 2) *
        Fintype.card T ^ ((n * n - reflCount n (a + b) * reflCount n (b - a)) / 4) := by
  have h4 : ∀ c : ZMod n × ZMod n, cellR n ((cellR n ((cellR n ((cellR n (c.1 + a, c.2 + b)).1
      + a, (cellR n (c.1 + a, c.2 + b)).2 + b)).1 + a, (cellR n ((cellR n (c.1 + a,
      c.2 + b)).1 + a, (cellR n (c.1 + a, c.2 + b)).2 + b)).2 + b)).1 + a, (cellR n
      ((cellR n ((cellR n (c.1 + a, c.2 + b)).1 + a, (cellR n (c.1 + a, c.2 + b)).2 + b)).1
      + a, (cellR n ((cellR n (c.1 + a, c.2 + b)).1 + a, (cellR n (c.1 + a,
      c.2 + b)).2 + b)).2 + b)).2 + b) = c := by
    intro c
    simp only [cellR]
    ext <;> ring
  rw [fixedTilingCount_orderFour _ h4 σ hσ]
  have hF1 : #{c : ZMod n × ZMod n | cellR n (c.1 + a, c.2 + b) = c} = reflCount n (a + b) := by
    rw [← card_refl_fixed]
    refine card_bij (fun c _ => c.1) ?_ ?_ ?_
    · intro c hc
      simp only [cellR, mem_filter, mem_univ, true_and, Prod.ext_iff] at hc ⊢
      rw [← hc.2] at hc
      linear_combination hc.1
    · intro c hc d hd h
      simp only [cellR, mem_filter, mem_univ, true_and, Prod.ext_iff] at hc hd
      ext
      · exact h
      · rw [← hc.2, ← hd.2, h]
    · intro x hx
      refine ⟨(x, x + a), ?_, rfl⟩
      simp only [cellR, mem_filter, mem_univ, true_and, Prod.ext_iff] at hx ⊢
      exact ⟨by linear_combination hx, trivial⟩
  have hF2 : #{c : ZMod n × ZMod n | cellR n ((cellR n (c.1 + a, c.2 + b)).1 + a,
      (cellR n (c.1 + a, c.2 + b)).2 + b) = c} = reflCount n (a + b) * reflCount n (b - a) := by
    rw [← card_refl_fixed, ← card_refl_fixed,
      ← card_fixed_prod (fun x => -1 - (x + (a + b))) (fun y => -1 - (y + (b - a)))]
    congr 1
    ext c
    simp only [cellR, mem_filter, mem_univ, true_and, Prod.ext_iff]
    constructor <;> rintro ⟨h1, h2⟩ <;>
      exact ⟨by linear_combination h1, by linear_combination h2⟩
  rw [hF1, hF2]
  simp

theorem r_shift_count_odd (n : ℕ) [NeZero n] (hn : Odd n) (σ : Equiv.Perm T) (hσ : σ ^ 4 = 1)
    (a b : ZMod n) :
    fixedTilingCount (fun c => cellR n (c.1 + a, c.2 + b)) σ =
      tileFixedCount σ 1 * Fintype.card T ^ ((n * n - 1) / 4) := by
  rw [r_shift_count n σ hσ, reflCount_odd n hn, reflCount_odd n hn]
  simp

theorem r_shift_count_even (n : ℕ) [NeZero n] (hn : Even n) (σ : Equiv.Perm T)
    (hσ : σ ^ 4 = 1) (a b : ZMod n) :
    fixedTilingCount (fun c => cellR n (c.1 + a, c.2 + b)) σ =
      if Odd (a + b).val then
        tileFixedCount σ 1 ^ 2 * tileFixedCount σ 2 * Fintype.card T ^ ((n * n - 4) / 4)
      else Fintype.card T ^ (n * n / 4) := by
  rw [r_shift_count n σ hσ, reflCount_even n hn, reflCount_even n hn]
  simp only [odd_val_sub_iff n hn]
  split_ifs <;> simp

/-- The three-quarter turn is conjugate to the quarter-turn by the swap of coordinates. -/
theorem r3_shift_count (n : ℕ) [NeZero n] (σ : Equiv.Perm T) (a b : ZMod n) :
    fixedTilingCount (fun c => cellR3 n (c.1 + a, c.2 + b)) σ =
      fixedTilingCount (fun c => cellR n (c.1 + b, c.2 + a)) σ := by
  rw [fixedTilingCount_conj (Equiv.prodComm (ZMod n) (ZMod n))]
  congr 1

theorem torus_r_eq_r3 (n : ℕ) [NeZero n] (σ : Equiv.Perm T) :
    torusShiftSum n n (cellR3 n) σ = torusShiftSum n n (cellR n) σ := by
  rw [torusShiftSum, torusShiftSum, Finset.sum_comm]
  simp only [r3_shift_count]

theorem sum_add_left (n : ℕ) [NeZero n] (G : ZMod n → ℕ) :
    ∑ a : ZMod n, ∑ b : ZMod n, G (a + b) = n * ∑ s : ZMod n, G s := by
  simp_rw [fun a => Fintype.sum_equiv (Equiv.addLeft a) (fun b => G (a + b)) G (fun _ => rfl)]
  simp

end GridCylinderTorusTilingsClosed

section Rotations

/-- **Square-grid tilings fixed by the quarter-turn for even $n$.** Let $n$ be an even positive
integer, let $T$ be a finite set and let $\sigma$ be a permutation of $T$ with $\sigma^4 = 1$.
Let $r$ be the quarter-turn of the grid $(\mathbb{Z}/n\mathbb{Z})^2$ given by
$r(x, y) = (-1 - y, x)$. Then the number of maps $F : (\mathbb{Z}/n\mathbb{Z})^2 \to T$ with
$F(r(c)) = \sigma(F(c))$ for every cell $c$ is $|T|^{n^2/4}$.

Source: Peter Kagey, William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
        Journal of Integer Sequences 27 (2024), Article 24.6.1, Theorem 24. -/
public theorem squareGrid_r_even {T : Type*} [Fintype T] [DecidableEq T]
    (n : ℕ) [NeZero n] (σ : Equiv.Perm T) (hσ : σ ^ 4 = 1) (heven : Even n) :
    fixedTilingCount (cellR n) σ = Fintype.card T ^ (n ^ 2 / 4) := by
  have h := r_shift_count_even n heven σ hσ 0 0
  simp only [add_zero, Prod.mk.eta, ZMod.val_zero] at h
  rw [show (fun c : ZMod n × ZMod n => cellR n c) = cellR n from rfl] at h
  rw [h]
  simp [sq]

/-- **Square-grid tilings fixed by the quarter-turn for odd $n$.** Let $n$ be an odd positive
integer, let $T$ be a finite set, let $\sigma$ be a permutation of $T$ with $\sigma^4 = 1$, and
write $t_\sigma$ for the number of elements $t \in T$ with $\sigma(t) = t$. Let $r$ be the
quarter-turn of the grid $(\mathbb{Z}/n\mathbb{Z})^2$ given by $r(x, y) = (-1 - y, x)$. Then the
number of maps $F : (\mathbb{Z}/n\mathbb{Z})^2 \to T$ with $F(r(c)) = \sigma(F(c))$ for every
cell $c$ is $|T|^{(n^2 - 1)/4} \cdot t_\sigma$.

Source: Peter Kagey, William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
        Journal of Integer Sequences 27 (2024), Article 24.6.1, Theorem 24. -/
public theorem squareGrid_r_odd {T : Type*} [Fintype T] [DecidableEq T]
    (n : ℕ) [NeZero n] (σ : Equiv.Perm T) (hσ : σ ^ 4 = 1) (hodd : Odd n) :
    fixedTilingCount (cellR n) σ =
      Fintype.card T ^ ((n ^ 2 - 1) / 4) * tileFixedCount σ 1 := by
  have h := r_shift_count_odd n hodd σ hσ 0 0
  simp only [add_zero, Prod.mk.eta] at h
  rw [show (fun c : ZMod n × ZMod n => cellR n c) = cellR n from rfl] at h
  rw [h, sq, mul_comm]

/-- **Square-grid tilings fixed by the rotation $r^3$, even $n$.** Let $n$ be an even positive
integer, let $T$ be a finite set of tile designs, and let $\sigma$ be a permutation of $T$ with
$\sigma^4 = 1$. Let $r^3$ be the cell map $(x, y) \mapsto (y, -1-x)$ of the $n \times n$ grid
$(\mathbb{Z}/n\mathbb{Z})^2$. Then the number of tilings $F : (\mathbb{Z}/n\mathbb{Z})^2 \to T$
with $F(r^3(c)) = \sigma(F(c))$ for every cell $c$ equals $|T|^{n^2/4}$.

Source: Peter Kagey, William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
        Journal of Integer Sequences 27 (2024), Article 24.6.1, Theorem 24. -/
public theorem squareGrid_r3_even {T : Type*} [Fintype T] [DecidableEq T]
    (n : ℕ) [NeZero n] (σ : Equiv.Perm T) (hσ : σ ^ 4 = 1) (heven : Even n) :
    fixedTilingCount (cellR3 n) σ = Fintype.card T ^ (n ^ 2 / 4) := by
  have h := r3_shift_count n σ 0 0
  simp only [add_zero, Prod.mk.eta] at h
  rw [show (fun c : ZMod n × ZMod n => cellR3 n c) = cellR3 n from rfl,
    show (fun c : ZMod n × ZMod n => cellR n c) = cellR n from rfl] at h
  rw [h, squareGrid_r_even n σ hσ heven]

/-- **Square-grid tilings fixed by the rotation $r^3$, odd $n$.** Let $n$ be an odd positive
integer, let $T$ be a finite set of tile designs, and let $\sigma$ be a permutation of $T$ with
$\sigma^4 = 1$. Let $r^3$ be the cell map $(x, y) \mapsto (y, -1-x)$ of the $n \times n$ grid
$(\mathbb{Z}/n\mathbb{Z})^2$. Then the number of tilings $F : (\mathbb{Z}/n\mathbb{Z})^2 \to T$
with $F(r^3(c)) = \sigma(F(c))$ for every cell $c$ equals $|T|^{(n^2-1)/4} \, t$, where $t$ is the
number of designs in $T$ fixed by $\sigma$.

Source: Peter Kagey, William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
        Journal of Integer Sequences 27 (2024), Article 24.6.1, Theorem 24. -/
public theorem squareGrid_r3_odd {T : Type*} [Fintype T] [DecidableEq T]
    (n : ℕ) [NeZero n] (σ : Equiv.Perm T) (hσ : σ ^ 4 = 1) (hodd : Odd n) :
    fixedTilingCount (cellR3 n) σ =
      Fintype.card T ^ ((n ^ 2 - 1) / 4) * tileFixedCount σ 1 := by
  have h := r3_shift_count n σ 0 0
  simp only [add_zero, Prod.mk.eta] at h
  rw [show (fun c : ZMod n × ZMod n => cellR3 n c) = cellR3 n from rfl,
    show (fun c : ZMod n × ZMod n => cellR n c) = cellR n from rfl] at h
  rw [h, squareGrid_r_odd n σ hσ hodd]

/-- **Fixed tilings of the odd square torus under a quarter-turn.** Let $n$ be an odd positive
integer, $T$ a finite set of tile designs and $\sigma$ a permutation of $T$ with $\sigma^4 = 1$,
and write $t_1$ for the number of designs $d \in T$ with $\sigma(d) = d$. Let $S$ be the torus
shift sum of the quarter-turn cell map $r(x, y) = (-1-y, x)$ on $(\mathbb{Z}/n\mathbb{Z})^2$, that
is, the sum over all shifts $(a, b) \in (\mathbb{Z}/n\mathbb{Z})^2$ of the number of tilings
$F : (\mathbb{Z}/n\mathbb{Z})^2 \to T$ with $F(r(c + (a, b))) = \sigma(F(c))$ for every cell $c$.
Then $S = n^2 \, |T|^{(n^2-1)/4} \, t_1$.

Source: Peter Kagey, William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
        Journal of Integer Sequences 27 (2024), Article 24.6.1, Theorem 39. -/
public theorem squareTorus_r_odd {T : Type*} [Fintype T] [DecidableEq T]
    (n : ℕ) [NeZero n] (σ : Equiv.Perm T) (hσ : σ ^ 4 = 1) (hn : Odd n) :
    torusShiftSum n n (cellR n) σ =
      n ^ 2 * Fintype.card T ^ ((n ^ 2 - 1) / 4) * tileFixedCount σ 1 := by
  rw [torusShiftSum]
  simp only [r_shift_count_odd n hn σ hσ, Finset.sum_const, Finset.card_univ, ZMod.card,
    smul_eq_mul]
  rw [sq n]
  ring

/-- **Square-torus fixed points of the rotation $r$, even $n$.** Let $n$ be an even positive
integer, let $T$ be a finite set of tile designs, and let $\sigma$ be a permutation of $T$ with
$\sigma^4 = 1$. For $k \ge 1$ let $t_k$ be the number of designs in $T$ fixed by $\sigma^k$. Let
$r$ be the cell map $(x, y) \mapsto (-1-y, x)$ of $(\mathbb{Z}/n\mathbb{Z})^2$, and let $S$ be the
sum, over all shifts $v \in (\mathbb{Z}/n\mathbb{Z})^2$, of the number of tilings
$F : (\mathbb{Z}/n\mathbb{Z})^2 \to T$ with $F(r(c + v)) = \sigma(F(c))$ for every cell $c$. Then
$$2S = n^2 \left( |T|^{n^2/4} + |T|^{(n^2-4)/4} \, t_1^2 \, t_2 \right).$$

Source: Peter Kagey, William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
        Journal of Integer Sequences 27 (2024), Article 24.6.1, Theorem 39. -/
public theorem squareTorus_r_even {T : Type*} [Fintype T] [DecidableEq T]
    (n : ℕ) [NeZero n] (σ : Equiv.Perm T) (hσ : σ ^ 4 = 1) (hn : Even n) :
    2 * torusShiftSum n n (cellR n) σ =
      n ^ 2 * (Fintype.card T ^ (n ^ 2 / 4) +
        Fintype.card T ^ ((n ^ 2 - 4) / 4) *
          tileFixedCount σ 1 ^ 2 * tileFixedCount σ 2) := by
  rw [torusShiftSum]
  simp only [r_shift_count_even n hn σ hσ]
  rw [sum_add_left n (fun s => if Odd s.val then
      tileFixedCount σ 1 ^ 2 * tileFixedCount σ 2 * Fintype.card T ^ ((n * n - 4) / 4)
    else Fintype.card T ^ (n * n / 4)), sum_parity n hn, sq n]
  obtain ⟨k, rfl⟩ := hn
  rw [show (k + k) / 2 = k by omega]
  ring

/-- **Fixed tilings of the odd square torus under a three-quarter turn.** Let $n$ be an odd
positive integer, $T$ a finite set of tile designs and $\sigma$ a permutation of $T$ with
$\sigma^4 = 1$, and write $t_1$ for the number of designs $d \in T$ with $\sigma(d) = d$. Let $S$
be the torus shift sum of the three-quarter-turn cell map $r^3(x, y) = (y, -1-x)$ on
$(\mathbb{Z}/n\mathbb{Z})^2$, that is, the sum over all shifts
$(a, b) \in (\mathbb{Z}/n\mathbb{Z})^2$ of the number of tilings
$F : (\mathbb{Z}/n\mathbb{Z})^2 \to T$ with $F(r^3(c + (a, b))) = \sigma(F(c))$ for every cell
$c$. Then $S = n^2 \, |T|^{(n^2-1)/4} \, t_1$.

Source: Peter Kagey, William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
        Journal of Integer Sequences 27 (2024), Article 24.6.1, Theorem 39. -/
public theorem squareTorus_r3_odd {T : Type*} [Fintype T] [DecidableEq T]
    (n : ℕ) [NeZero n] (σ : Equiv.Perm T) (hσ : σ ^ 4 = 1) (hn : Odd n) :
    torusShiftSum n n (cellR3 n) σ =
      n ^ 2 * Fintype.card T ^ ((n ^ 2 - 1) / 4) * tileFixedCount σ 1 := by
  rw [torus_r_eq_r3, squareTorus_r_odd n σ hσ hn]

/-- **Fixed tilings of the even square torus under a three-quarter turn.** Let $n$ be an even
positive integer, $T$ a finite set of tile designs and $\sigma$ a permutation of $T$ with
$\sigma^4 = 1$, and for $k = 1, 2$ write $t_k$ for the number of designs $d \in T$ with
$\sigma^k(d) = d$. Let $S$ be the torus shift sum of the three-quarter-turn cell map
$r^3(x, y) = (y, -1-x)$ on $(\mathbb{Z}/n\mathbb{Z})^2$, that is, the sum over all shifts
$(a, b) \in (\mathbb{Z}/n\mathbb{Z})^2$ of the number of tilings
$F : (\mathbb{Z}/n\mathbb{Z})^2 \to T$ with $F(r^3(c + (a, b))) = \sigma(F(c))$ for every cell
$c$. Then $2S = n^2 \left(|T|^{n^2/4} + |T|^{(n^2-4)/4} \, t_1^2 \, t_2\right)$.

Source: Peter Kagey, William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
        Journal of Integer Sequences 27 (2024), Article 24.6.1, Theorem 39. -/
public theorem squareTorus_r3_even {T : Type*} [Fintype T] [DecidableEq T]
    (n : ℕ) [NeZero n] (σ : Equiv.Perm T) (hσ : σ ^ 4 = 1) (hn : Even n) :
    2 * torusShiftSum n n (cellR3 n) σ =
      n ^ 2 * (Fintype.card T ^ (n ^ 2 / 4) +
        Fintype.card T ^ ((n ^ 2 - 4) / 4) *
          tileFixedCount σ 1 ^ 2 * tileFixedCount σ 2) := by
  rw [torus_r_eq_r3, squareTorus_r_even n σ hσ hn]

end Rotations

namespace GridCylinderTorusTilingsClosed

open Function Finset

variable {T : Type*} [Fintype T] [DecidableEq T]

/-- **Fixed tilings with two classes of orbit lengths.** -/
theorem fixedTilingCount_twoClass {α : Type*} [Fintype α] [DecidableEq α]
    (φ : α → α) (hφ : Injective φ) (σ : Equiv.Perm T) (P : α → Prop) [DecidablePred P]
    (hP : ∀ c, P (φ c) ↔ P c) (j₁ j₂ : ℕ)
    (hj : ∀ c, minimalPeriod φ c = if P c then j₁ else j₂) :
    fixedTilingCount φ σ = tileFixedCount σ j₁ ^ (#{c | P c} / j₁) *
      tileFixedCount σ j₂ ^ (#{c | ¬ P c} / j₂) := by
  rw [fixedTilingCount_classes φ hφ σ (fun c => decide (P c)) (fun c => by simp only [hP])
    (fun b => if b then j₁ else j₂)]
  · rw [Fintype.prod_bool]
    simp only [↓reduceIte, Bool.false_eq_true, decide_eq_true_eq, decide_eq_false_iff_not]
  · intro c
    rw [hj]
    by_cases h : P c <;> simp [h]

/-- Iterates of the shifted reflection `f`, a glide reflection of the torus. -/
theorem f_iterate (n m : ℕ) (a : ZMod n) (b : ZMod m) (k : ℕ) (c : ZMod n × ZMod m) :
    (fun c => cellF n m (c.1 + a, c.2 + b))^[k] c =
      (if Even k then c.1 else -1 - (c.1 + a), c.2 + k • b) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply', ih]
    by_cases hk : Even k
    · have hk' : ¬ Even (k + 1) := by simpa [Nat.even_add_one] using hk
      simp only [cellF, hk, hk', ↓reduceIte, succ_nsmul, add_assoc]
    · have hk' : Even (k + 1) := by simpa [Nat.even_add_one] using hk
      simp only [cellF, hk, hk', ↓reduceIte, succ_nsmul]
      ext <;> simp only <;> ring

/-- Fixed tilings of the glide reflection `(x, y) ↦ (-1 - (x + a), y + b)`. -/
theorem f_shift_count (n m : ℕ) [NeZero n] [NeZero m] (σ : Equiv.Perm T) (hσ : σ ^ 2 = 1)
    (a : ZMod n) (b : ZMod m) :
    fixedTilingCount (fun c => cellF n m (c.1 + a, c.2 + b)) σ =
      tileFixedCount σ (addOrderOf b) ^ (reflCount n a * m / addOrderOf b) *
        Fintype.card T ^ ((n * m - reflCount n a * m) / Nat.lcm 2 (addOrderOf b)) := by
  set φ := fun c : ZMod n × ZMod m => cellF n m (c.1 + a, c.2 + b) with hφdef
  have hinj : Injective φ := by
    intro c d h
    simp only [φ, cellF, Prod.mk.injEq] at h
    ext
    · linear_combination -h.1
    · linear_combination h.2
  let P (c : ZMod n × ZMod m) : Prop := -1 - (c.1 + a) = c.1
  have hP (c : ZMod n × ZMod m) : P (φ c) ↔ P c := by
    simp only [P, φ, cellF]
    constructor <;> intro h <;> linear_combination -h
  rw [fixedTilingCount_twoClass φ hinj σ P hP (addOrderOf b) (Nat.lcm 2 (addOrderOf b))]
  · have hcardP : #{c : ZMod n × ZMod m | P c} = reflCount n a * m := by
      have hset : ({c : ZMod n × ZMod m | P c} : Finset _) =
          ({x : ZMod n | -1 - (x + a) = x} : Finset _) ×ˢ univ := by
        ext c
        simp [P]
      rw [hset, card_product, card_refl_fixed, card_univ, ZMod.card]
    have hcardN : #{c : ZMod n × ZMod m | ¬ P c} = n * m - reflCount n a * m := by
      rw [filter_not, card_sdiff_of_subset (filter_subset _ _), hcardP, card_univ]
      simp
    rw [hcardP, hcardN, tileFixedCount_of_dvd hσ (Nat.dvd_lcm_left 2 _)]
  · intro c
    apply minimalPeriod_eq_of_iff
    intro k
    rw [f_iterate, Prod.ext_iff]
    simp only [add_eq_left, ← addOrderOf_dvd_iff_nsmul_eq_zero]
    by_cases hc : P c
    · simp only [hc, ↓reduceIte]
      have : (if Even k then c.1 else -1 - (c.1 + a)) = c.1 := by split_ifs <;> [rfl; exact hc]
      simp [this]
    · simp only [hc, ↓reduceIte, Nat.lcm_dvd_iff, ← even_iff_two_dvd]
      by_cases hk : Even k
      · simp [hk]
      · simpa [hk] using fun h => absurd h hc

end GridCylinderTorusTilingsClosed

namespace GridCylinderTorusTilingsClosed

open Function Finset

variable {T : Type*} [Fintype T] [DecidableEq T]

/-- The reflection `r²f` is conjugate to `f` by the swap of the two coordinates. -/
theorem r2f_shift_count (n m : ℕ) [NeZero n] [NeZero m] (σ : Equiv.Perm T) (hσ : σ ^ 2 = 1)
    (a : ZMod n) (b : ZMod m) :
    fixedTilingCount (fun c => cellR2F n m (c.1 + a, c.2 + b)) σ =
      tileFixedCount σ (addOrderOf a) ^ (reflCount m b * n / addOrderOf a) *
        Fintype.card T ^ ((m * n - reflCount m b * n) / Nat.lcm 2 (addOrderOf a)) := by
  rw [fixedTilingCount_conj (Equiv.prodComm (ZMod n) (ZMod m)), ← f_shift_count m n σ hσ b a]
  rfl

theorem torus_f_sum (n m : ℕ) [NeZero n] [NeZero m] (σ : Equiv.Perm T) (hσ : σ ^ 2 = 1) :
    torusShiftSum n m (cellF n m) σ = ∑ b : ZMod m, ∑ a : ZMod n,
      tileFixedCount σ (addOrderOf b) ^ (reflCount n a * m / addOrderOf b) *
        Fintype.card T ^ ((n * m - reflCount n a * m) / Nat.lcm 2 (addOrderOf b)) := by
  rw [torusShiftSum, Finset.sum_comm]
  simp only [f_shift_count n m σ hσ]

theorem torus_r2f_sum (n m : ℕ) [NeZero n] [NeZero m] (σ : Equiv.Perm T) (hσ : σ ^ 2 = 1) :
    torusShiftSum n m (cellR2F n m) σ = ∑ a : ZMod n, ∑ b : ZMod m,
      tileFixedCount σ (addOrderOf a) ^ (reflCount m b * n / addOrderOf a) *
        Fintype.card T ^ ((m * n - reflCount m b * n) / Nat.lcm 2 (addOrderOf a)) := by
  rw [torusShiftSum]
  simp only [r2f_shift_count n m σ hσ]

/-- The even glide sum, for either axis. -/
theorem glide_sum_even (n m : ℕ) [NeZero n] [NeZero m] (hn : Even n) (σ : Equiv.Perm T) :
    2 * ∑ b : ZMod m, ∑ a : ZMod n,
      tileFixedCount σ (addOrderOf b) ^ (reflCount n a * m / addOrderOf b) *
        Fintype.card T ^ ((n * m - reflCount n a * m) / Nat.lcm 2 (addOrderOf b)) =
      n * ∑ c ∈ m.divisors, Nat.totient c *
        (Fintype.card T ^ (n * m / Nat.lcm 2 c) +
          Fintype.card T ^ ((n - 2) * m / Nat.lcm 2 c) * tileFixedCount σ c ^ (2 * m / c)) := by
  let F (c : ℕ) : ℕ := n * (Fintype.card T ^ (n * m / Nat.lcm 2 c) +
    tileFixedCount σ c ^ (2 * m / c) * Fintype.card T ^ ((n * m - 2 * m) / Nat.lcm 2 c))
  calc _ = ∑ b : ZMod m, F (addOrderOf b) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [sum_reflCount_even n hn (fun k => tileFixedCount σ (addOrderOf b) ^
          (k * m / addOrderOf b) * Fintype.card T ^ ((n * m - k * m) / Nat.lcm 2 (addOrderOf b)))]
        obtain ⟨k, rfl⟩ := hn
        rw [show (k + k) / 2 = k by omega]
        simp only [F, zero_mul, Nat.zero_div, pow_zero, one_mul, Nat.sub_zero]
        ring
    _ = ∑ c ∈ m.divisors, Nat.totient c * F c := sum_addOrderOf m F
    _ = _ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        simp only [F]
        rw [Nat.sub_mul]
        ring

/-- The odd glide sum, for either axis. -/
theorem glide_sum_odd (n m : ℕ) [NeZero n] [NeZero m] (hn : Odd n) (σ : Equiv.Perm T) :
    ∑ b : ZMod m, ∑ a : ZMod n,
      tileFixedCount σ (addOrderOf b) ^ (reflCount n a * m / addOrderOf b) *
        Fintype.card T ^ ((n * m - reflCount n a * m) / Nat.lcm 2 (addOrderOf b)) =
      n * ∑ c ∈ m.divisors, Nat.totient c *
        Fintype.card T ^ ((n - 1) * m / Nat.lcm 2 c) * tileFixedCount σ c ^ (m / c) := by
  let F (c : ℕ) : ℕ := n * (tileFixedCount σ c ^ (m / c) *
    Fintype.card T ^ ((n * m - m) / Nat.lcm 2 c))
  calc _ = ∑ b : ZMod m, F (addOrderOf b) := by
        refine Finset.sum_congr rfl fun b _ => ?_
        simp only [F, reflCount_odd n hn, one_mul, Finset.sum_const, Finset.card_univ, ZMod.card,
          smul_eq_mul]
    _ = ∑ c ∈ m.divisors, Nat.totient c * F c := sum_addOrderOf m F
    _ = _ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        simp only [F]
        rw [Nat.sub_mul, one_mul]
        ring

end GridCylinderTorusTilingsClosed

section Glides

/-- **Torus fixed-tiling sum for the reflection $f$, $n$ even.** Let $n$ and $m$ be positive
integers with $n$ even, let $T$ be a finite set of tiles, let $\sigma$ be a permutation of $T$ with
$\sigma^2 = 1$, and for $k \ge 0$ let $t_k$ be the number of tiles $d \in T$ with
$\sigma^k(d) = d$. Let $f(x, y) = (-1 - x, y)$ on $\mathbb{Z}/n \times \mathbb{Z}/m$, and for
$(a, b) \in \mathbb{Z}/n \times \mathbb{Z}/m$ let $N(a, b)$ be the number of tilings
$F : \mathbb{Z}/n \times \mathbb{Z}/m \to T$ with $F(f(x + a, y + b)) = \sigma(F(x, y))$ for every
cell $(x, y)$. Then, with $\varphi$ Euler's totient function,
$$2 \sum_{a \in \mathbb{Z}/n} \sum_{b \in \mathbb{Z}/m} N(a, b) =
n \sum_{c \mid m} \varphi(c) \left(|T|^{nm / \operatorname{lcm}(2, c)} +
t_c^{2m/c} \, |T|^{(n-2)m / \operatorname{lcm}(2, c)}\right).$$

Source: Peter Kagey, William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
        Journal of Integer Sequences 27 (2024), Article 24.6.1, Theorem 36. -/
public theorem rectangularTorus_f_even {T : Type*} [Fintype T] [DecidableEq T]
    (n m : ℕ) [NeZero n] [NeZero m] (σ : Equiv.Perm T) (hσ : σ ^ 2 = 1)
    (hn : Even n) :
    2 * torusShiftSum n m (cellF n m) σ =
      n * ∑ c ∈ m.divisors, Nat.totient c *
        (Fintype.card T ^ (n * m / Nat.lcm 2 c) +
          Fintype.card T ^ ((n - 2) * m / Nat.lcm 2 c) *
            tileFixedCount σ c ^ (2 * m / c)) := by
  rw [torus_f_sum n m σ hσ, glide_sum_even n m hn σ]

/-- **Torus fixed-tiling sum for the reflection $f$, $n$ odd.** Let $n$ and $m$ be positive
integers with $n$ odd, let $T$ be a finite set of tiles, let $\sigma$ be a permutation of $T$ with
$\sigma^2 = 1$, and for $k \ge 0$ let $t_k$ be the number of tiles $d \in T$ with
$\sigma^k(d) = d$. Let $f(x, y) = (-1 - x, y)$ on $\mathbb{Z}/n \times \mathbb{Z}/m$, and for
$(a, b) \in \mathbb{Z}/n \times \mathbb{Z}/m$ let $N(a, b)$ be the number of tilings
$F : \mathbb{Z}/n \times \mathbb{Z}/m \to T$ with $F(f(x + a, y + b)) = \sigma(F(x, y))$ for every
cell $(x, y)$. Then, with $\varphi$ Euler's totient function,
$$\sum_{a \in \mathbb{Z}/n} \sum_{b \in \mathbb{Z}/m} N(a, b) =
n \sum_{c \mid m} \varphi(c) \, |T|^{(n-1)m / \operatorname{lcm}(2, c)} \, t_c^{m/c}.$$

Source: Peter Kagey, William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
        Journal of Integer Sequences 27 (2024), Article 24.6.1, Theorem 36. -/
public theorem rectangularTorus_f_odd {T : Type*} [Fintype T] [DecidableEq T]
    (n m : ℕ) [NeZero n] [NeZero m] (σ : Equiv.Perm T) (hσ : σ ^ 2 = 1)
    (hn : Odd n) :
    torusShiftSum n m (cellF n m) σ =
      n * ∑ c ∈ m.divisors, Nat.totient c *
        Fintype.card T ^ ((n - 1) * m / Nat.lcm 2 c) *
          tileFixedCount σ c ^ (m / c) := by
  rw [torus_f_sum n m σ hσ, glide_sum_odd n m hn σ]

/-- **Fixed points of $r^2 f$ on the rectangular torus, $m$ even.** Let $T$ be a finite set of
tile designs, $\sigma$ a permutation of $T$ with $\sigma^2 = 1$, $n$ a positive integer and $m$ a
positive even integer. For a shift $(a, b) \in \mathbb{Z}/n \times \mathbb{Z}/m$, count the maps
$F : \mathbb{Z}/n \times \mathbb{Z}/m \to T$ with $F(x+a, -1-y-b) = \sigma(F(x, y))$ for all
cells $(x, y)$, and let $\mathrm{fxpt}$ be the sum of these counts over all $nm$ shifts (the
torus fixed-point count of the reflection $r^2 f$). Write $t_{\mathrm{id}} = |T|$, let
$t_{(r^2f)^d}$ be the number of designs $e \in T$ with $\sigma^d(e) = e$, and let $\varphi$ be
Euler's totient function. Then, with $d$ running over the positive divisors of $n$,
$$2\,\mathrm{fxpt} = m \sum_{d \mid n} \varphi(d)\left(
t_{\mathrm{id}}^{nm/\operatorname{lcm}(d,2)} +
t_{\mathrm{id}}^{n(m-2)/\operatorname{lcm}(d,2)}\,t_{(r^2f)^d}^{2n/d}\right).$$

Source: Peter Kagey, William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
        Journal of Integer Sequences 27 (2024), Article 24.6.1, Theorem 36. -/
public theorem rectangularTorus_r2f_even {T : Type*} [Fintype T] [DecidableEq T]
    (n m : ℕ) [NeZero n] [NeZero m] (σ : Equiv.Perm T) (hσ : σ ^ 2 = 1)
    (hm : Even m) :
    2 * torusShiftSum n m (cellR2F n m) σ =
      m * ∑ d ∈ n.divisors, Nat.totient d *
        (Fintype.card T ^ (n * m / Nat.lcm d 2) +
          Fintype.card T ^ (n * (m - 2) / Nat.lcm d 2) *
            tileFixedCount σ d ^ (2 * n / d)) := by
  rw [torus_r2f_sum n m σ hσ, glide_sum_even m n hm σ]
  congr 1
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Nat.lcm_comm, mul_comm m n, mul_comm (m - 2) n]

/-- **Fixed points of $r^2 f$ on the rectangular torus, $m$ odd.** Let $T$ be a finite set of
tile designs, $\sigma$ a permutation of $T$ with $\sigma^2 = 1$, $n$ a positive integer and $m$ a
positive odd integer. For a shift $(a, b) \in \mathbb{Z}/n \times \mathbb{Z}/m$, count the maps
$F : \mathbb{Z}/n \times \mathbb{Z}/m \to T$ with $F(x+a, -1-y-b) = \sigma(F(x, y))$ for all
cells $(x, y)$, and let $\mathrm{fxpt}$ be the sum of these counts over all $nm$ shifts (the
torus fixed-point count of the reflection $r^2 f$). Write $t_{\mathrm{id}} = |T|$, let
$t_{(r^2f)^d}$ be the number of designs $e \in T$ with $\sigma^d(e) = e$, and let $\varphi$ be
Euler's totient function. Then, with $d$ running over the positive divisors of $n$,
$$\mathrm{fxpt} = m \sum_{d \mid n} \varphi(d)\,
t_{\mathrm{id}}^{n(m-1)/\operatorname{lcm}(d,2)}\,t_{(r^2f)^d}^{n/d}.$$

Source: Peter Kagey, William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
        Journal of Integer Sequences 27 (2024), Article 24.6.1, Theorem 36. -/
public theorem rectangularTorus_r2f_odd {T : Type*} [Fintype T] [DecidableEq T]
    (n m : ℕ) [NeZero n] [NeZero m] (σ : Equiv.Perm T) (hσ : σ ^ 2 = 1)
    (hm : Odd m) :
    torusShiftSum n m (cellR2F n m) σ =
      m * ∑ d ∈ n.divisors, Nat.totient d *
        Fintype.card T ^ (n * (m - 1) / Nat.lcm d 2) *
          tileFixedCount σ d ^ (n / d) := by
  rw [torus_r2f_sum n m σ hσ, glide_sum_odd m n hm σ]
  congr 1
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Nat.lcm_comm, mul_comm (m - 1) n]

/-- **Cylinder fixed-tiling count for the reflection $r^2 f$ when $m$ is odd.** Let $T$ be a
finite set of tile designs, let $n, m \ge 1$ with $m$ odd, and let $\sigma$ be a permutation of
$T$ with $\sigma^2 = 1$. Let $r^2 f$ be the cell map $(x, y) \mapsto (x, -1 - y)$ of
$\mathbb{Z}/n \times \mathbb{Z}/m$, and for $k \ge 0$ let $t_k$ be the number of designs fixed
by $\sigma^k$. Then the cylinder shift sum of $r^2 f$ and $\sigma$ equals
$\sum_{d \mid n} \varphi(d)\, |T|^{(nm - n) / \operatorname{lcm}(d, 2)}\, t_d^{\,n/d}$, where
$d$ runs over the positive divisors of $n$ and $\varphi$ is Euler's totient function.

Source: Peter Kagey, William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
        Journal of Integer Sequences 27 (2024), Article 24.6.1, Theorem 31. -/
public theorem cylinder_r2f_odd {T : Type*} [Fintype T] [DecidableEq T]
    (n m : ℕ) [NeZero n] [NeZero m] (σ : Equiv.Perm T) (hσ : σ ^ 2 = 1)
    (hm : Odd m) :
    cylinderShiftSum n m (cellR2F n m) σ =
      ∑ d ∈ n.divisors,
        Nat.totient d * Fintype.card T ^ ((n * m - n) / Nat.lcm d 2) *
          tileFixedCount σ d ^ (n / d) := by
  rw [cylinderShiftSum]
  have h (a : ZMod n) : fixedTilingCount (fun c => cellR2F n m (c.1 + a, c.2)) σ =
      fixedTilingCount (fun c => cellR2F n m (c.1 + a, c.2 + 0)) σ := by simp
  simp only [h, r2f_shift_count n m σ hσ, reflCount_odd m hm, one_mul]
  let F (d : ℕ) : ℕ := tileFixedCount σ d ^ (n / d) * Fintype.card T ^ ((m * n - n) / Nat.lcm 2 d)
  calc _ = ∑ a : ZMod n, F (addOrderOf a) := rfl
    _ = ∑ d ∈ n.divisors, Nat.totient d * F d := sum_addOrderOf n F
    _ = _ := by
        refine Finset.sum_congr rfl fun d _ => ?_
        simp only [F]
        rw [Nat.lcm_comm, mul_comm m n]
        ring

/-- **Square-grid tilings fixed by the reflection $r^2f$, odd $n$.** Let $n$ be an odd positive
integer, let $T$ be a finite set of tile designs, and let $\sigma$ be a permutation of $T$ with
$\sigma^2 = 1$. Let $r^2f$ be the cell map $(x, y) \mapsto (x, -1-y)$ of the $n \times n$ grid
$(\mathbb{Z}/n\mathbb{Z})^2$. Then the number of tilings $F : (\mathbb{Z}/n\mathbb{Z})^2 \to T$
with $F(r^2f(c)) = \sigma(F(c))$ for every cell $c$ equals $|T|^{(n^2-n)/2} \, t^n$, where $t$ is
the number of designs in $T$ fixed by $\sigma$.

Source: Peter Kagey, William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
        Journal of Integer Sequences 27 (2024), Article 24.6.1, Theorem 24. -/
public theorem squareGrid_r2f_odd {T : Type*} [Fintype T] [DecidableEq T]
    (n : ℕ) [NeZero n] (σ : Equiv.Perm T) (hσ : σ ^ 2 = 1) (hodd : Odd n) :
    fixedTilingCount (cellR2F n n) σ =
      Fintype.card T ^ ((n ^ 2 - n) / 2) * tileFixedCount σ 1 ^ n := by
  have h := r2f_shift_count n n σ hσ 0 0
  simp only [add_zero, Prod.mk.eta, addOrderOf_zero, reflCount_odd n hodd, one_mul,
    Nat.div_one, Nat.lcm_one_right] at h
  rw [show (fun c : ZMod n × ZMod n => cellR2F n n c) = cellR2F n n from rfl] at h
  rw [h, sq n, mul_comm]

/-- **Square-torus fixed points of the reflection $f$, even $n$.** Let $n$ be an even positive
integer, let $T$ be a finite set of tile designs, and let $\sigma$ be a permutation of $T$ with
$\sigma^2 = 1$. For $k \ge 1$ let $t_k$ be the number of designs in $T$ fixed by $\sigma^k$. Let
$f$ be the cell map $(x, y) \mapsto (-1-x, y)$ of $(\mathbb{Z}/n\mathbb{Z})^2$, and let $S$ be the
sum, over all shifts $v \in (\mathbb{Z}/n\mathbb{Z})^2$, of the number of tilings
$F : (\mathbb{Z}/n\mathbb{Z})^2 \to T$ with $F(f(c + v)) = \sigma(F(c))$ for every cell $c$.
Then $2S = n \sum_{d \mid n} \varphi(d) \, (a_d + b_d)$, where $d$ runs over the positive
divisors of $n$, $\varphi$ is Euler's totient function, $\ell_d = \operatorname{lcm}(2, d)$,
$a_d = |T|^{n^2/\ell_d}$ and $b_d = |T|^{(n^2-2n)/\ell_d} \, t_d^{2n/d}$.

Source: Peter Kagey, William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
        Journal of Integer Sequences 27 (2024), Article 24.6.1, Theorem 38. -/
public theorem squareTorus_f_even {T : Type*} [Fintype T] [DecidableEq T]
    (n : ℕ) [NeZero n] (σ : Equiv.Perm T) (hσ : σ ^ 2 = 1) (hn : Even n) :
    2 * torusShiftSum n n (cellF n n) σ =
      n * ∑ d ∈ n.divisors, Nat.totient d *
        (Fintype.card T ^ (n ^ 2 / Nat.lcm 2 d) +
          Fintype.card T ^ ((n ^ 2 - 2 * n) / Nat.lcm 2 d) *
            tileFixedCount σ d ^ (2 * n / d)) := by
  rw [rectangularTorus_f_even n n σ hσ hn, sq n, Nat.sub_mul]

/-- **Square-torus fixed points of the reflection $f$, odd $n$.** Let $n$ be an odd positive
integer, let $T$ be a finite set of tile designs, and let $\sigma$ be a permutation of $T$ with
$\sigma^2 = 1$. For $k \ge 1$ let $t_k$ be the number of designs in $T$ fixed by $\sigma^k$. Let
$f$ be the cell map $(x, y) \mapsto (-1-x, y)$ of $(\mathbb{Z}/n\mathbb{Z})^2$, and let $S$ be the
sum, over all shifts $v \in (\mathbb{Z}/n\mathbb{Z})^2$, of the number of tilings
$F : (\mathbb{Z}/n\mathbb{Z})^2 \to T$ with $F(f(c + v)) = \sigma(F(c))$ for every cell $c$.
Writing $\varphi$ for Euler's totient function,
$$S = n \sum_{d \mid n} \varphi(d) \, |T|^{(n^2-n)/\operatorname{lcm}(2, d)} \, t_d^{n/d},$$
where $d$ runs over the positive divisors of $n$.

Source: Peter Kagey, William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
        Journal of Integer Sequences 27 (2024), Article 24.6.1, Theorem 38. -/
public theorem squareTorus_f_odd {T : Type*} [Fintype T] [DecidableEq T]
    (n : ℕ) [NeZero n] (σ : Equiv.Perm T) (hσ : σ ^ 2 = 1) (hn : Odd n) :
    torusShiftSum n n (cellF n n) σ =
      n * ∑ d ∈ n.divisors, Nat.totient d *
        Fintype.card T ^ ((n ^ 2 - n) / Nat.lcm 2 d) *
          tileFixedCount σ d ^ (n / d) := by
  rw [rectangularTorus_f_odd n n σ hσ hn, sq n, Nat.sub_mul, one_mul]

/-- **Fixed tilings of the even square torus under the reflection $r^2 f$.** Let $n$ be an even
positive integer, $T$ a finite set of tile designs and $\sigma$ a permutation of $T$ with
$\sigma^2 = 1$; for $k \in \mathbb{N}$ write $t_k$ for the number of designs $d \in T$ with
$\sigma^k(d) = d$, and let $\varphi$ be Euler's totient function. Let $S$ be the torus shift sum
of the cell map $g(x, y) = (x, -1-y)$ of $r^2 f$ on $(\mathbb{Z}/n\mathbb{Z})^2$, that is, the
sum over all shifts $(a, b) \in (\mathbb{Z}/n\mathbb{Z})^2$ of the number of tilings
$F : (\mathbb{Z}/n\mathbb{Z})^2 \to T$ with $F(g(c + (a, b))) = \sigma(F(c))$ for every cell $c$.
Then $2S = n \sum_{d \mid n} \varphi(d) \left(|T|^{n^2/\operatorname{lcm}(2, d)} + |T|^{(n^2-2n)/
\operatorname{lcm}(2, d)} \, t_d^{2n/d}\right)$.

Source: Peter Kagey, William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
        Journal of Integer Sequences 27 (2024), Article 24.6.1, Theorem 38. -/
public theorem squareTorus_r2f_even {T : Type*} [Fintype T] [DecidableEq T]
    (n : ℕ) [NeZero n] (σ : Equiv.Perm T) (hσ : σ ^ 2 = 1) (hn : Even n) :
    2 * torusShiftSum n n (cellR2F n n) σ =
      n * ∑ d ∈ n.divisors, Nat.totient d *
        (Fintype.card T ^ (n ^ 2 / Nat.lcm 2 d) +
          Fintype.card T ^ ((n ^ 2 - 2 * n) / Nat.lcm 2 d) *
            tileFixedCount σ d ^ (2 * n / d)) := by
  rw [rectangularTorus_r2f_even n n σ hσ hn]
  congr 1
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Nat.lcm_comm, sq n, Nat.mul_sub, mul_comm n 2]

/-- **Fixed tilings of the odd square torus under the reflection $r^2 f$.** Let $n$ be an odd
positive integer, $T$ a finite set of tile designs and $\sigma$ a permutation of $T$ with
$\sigma^2 = 1$; for $k \in \mathbb{N}$ write $t_k$ for the number of designs $d \in T$ with
$\sigma^k(d) = d$, and let $\varphi$ be Euler's totient function. Let $S$ be the torus shift sum
of the cell map $g(x, y) = (x, -1-y)$ of $r^2 f$ on $(\mathbb{Z}/n\mathbb{Z})^2$, that is, the
sum over all shifts $(a, b) \in (\mathbb{Z}/n\mathbb{Z})^2$ of the number of tilings
$F : (\mathbb{Z}/n\mathbb{Z})^2 \to T$ with $F(g(c + (a, b))) = \sigma(F(c))$ for every cell $c$.
Then $S = n \sum_{d \mid n} \varphi(d) \, |T|^{(n^2-n)/\operatorname{lcm}(2, d)} \, t_d^{n/d}$.

Source: Peter Kagey, William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
        Journal of Integer Sequences 27 (2024), Article 24.6.1, Theorem 38. -/
public theorem squareTorus_r2f_odd {T : Type*} [Fintype T] [DecidableEq T]
    (n : ℕ) [NeZero n] (σ : Equiv.Perm T) (hσ : σ ^ 2 = 1) (hn : Odd n) :
    torusShiftSum n n (cellR2F n n) σ =
      n * ∑ d ∈ n.divisors, Nat.totient d *
        Fintype.card T ^ ((n ^ 2 - n) / Nat.lcm 2 d) *
          tileFixedCount σ d ^ (n / d) := by
  rw [rectangularTorus_r2f_odd n n σ hσ hn]
  congr 1
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Nat.lcm_comm, sq n, Nat.mul_sub, mul_one]

end Glides

namespace GridCylinderTorusTilingsClosed

open Function Finset

variable {T : Type*} [Fintype T] [DecidableEq T]

/-- Iterates of the shifted diagonal reflection: two steps translate by `(a + b, a + b)`. -/
theorem rf_iterate (n : ℕ) (a b : ZMod n) (j : ℕ) (c : ZMod n × ZMod n) :
    (fun c => cellRF n (c.1 + a, c.2 + b))^[2 * j] c =
        (c.1 + j * (a + b), c.2 + j * (a + b)) ∧
      (fun c => cellRF n (c.1 + a, c.2 + b))^[2 * j + 1] c =
        (c.2 + b + j * (a + b), c.1 + a + j * (a + b)) := by
  induction j with
  | zero => simp [cellRF]
  | succ j ih =>
    have h1 := ih.2
    have h2 : (fun c => cellRF n (c.1 + a, c.2 + b))^[2 * (j + 1)] c =
        (c.1 + (j + 1 : ℕ) * (a + b), c.2 + (j + 1 : ℕ) * (a + b)) := by
      rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, iterate_succ_apply', h1]
      simp only [cellRF, Nat.cast_add, Nat.cast_one, Prod.mk.injEq]
      constructor <;> ring
    refine ⟨h2, ?_⟩
    rw [iterate_succ_apply', h2]
    simp only [cellRF, Prod.mk.injEq]
    constructor <;> ring

/-- Two linear relations of odd period force equality: if `(2j+1)s = 0` and `(2e+1)s = 0` then
`j s = e s`. -/
theorem mul_eq_of_odd_relations {n : ℕ} {s : ZMod n} {j e : ℕ}
    (h1 : (2 * j + 1 : ℕ) * s = 0) (h2 : (2 * e + 1 : ℕ) * s = 0) : (j : ZMod n) * s = e * s := by
  push_cast at h1 h2
  linear_combination ((e : ZMod n) + 1) * h1 - ((e : ZMod n) + 1) * h2 - ((j : ZMod n) - e) * h2

/-- Fixed tilings of the shifted diagonal reflection. -/
theorem rf_shift_count (n : ℕ) [NeZero n] (σ : Equiv.Perm T) (hσ : σ ^ 2 = 1) (a b : ZMod n) :
    fixedTilingCount (fun c => cellRF n (c.1 + a, c.2 + b)) σ =
      if Odd (addOrderOf (a + b)) then
        tileFixedCount σ 1 ^ (n / addOrderOf (a + b)) *
          Fintype.card T ^ ((n * n - n) / (2 * addOrderOf (a + b)))
      else Fintype.card T ^ (n * n / (2 * addOrderOf (a + b))) := by
  set s := a + b with hs
  set o := addOrderOf s with ho
  set φ := fun c : ZMod n × ZMod n => cellRF n (c.1 + a, c.2 + b) with hφdef
  have hos : ((o : ℕ) : ZMod n) * s = 0 := by rw [← nsmul_eq_mul]; exact addOrderOf_nsmul_eq_zero s
  have hdvd (k : ℕ) : ((k : ℕ) : ZMod n) * s = 0 ↔ o ∣ k := by
    rw [← nsmul_eq_mul, addOrderOf_dvd_iff_nsmul_eq_zero]
  have hopos : 0 < o := addOrderOf_pos s
  let e : ℕ := (o - 1) / 2
  let P (c : ZMod n × ZMod n) : Prop := Odd o ∧ c.1 - c.2 = b + (e : ZMod n) * s
  have hinj : Injective φ := by
    intro c d h
    simp only [φ, cellRF, Prod.mk.injEq] at h
    ext
    · linear_combination h.2
    · linear_combination h.1
  have hoe (hodd : Odd o) : (2 * e + 1 : ℕ) = o := by
    obtain ⟨r, hr⟩ := hodd
    simp only [e]
    omega
  have hP (c : ZMod n × ZMod n) : P (φ c) ↔ P c := by
    simp only [P, φ, cellRF]
    constructor
    · rintro ⟨hodd, h⟩
      refine ⟨hodd, ?_⟩
      have h2 : ((2 * e + 1 : ℕ) : ZMod n) * s = 0 := by rw [hoe hodd]; exact hos
      push_cast at h2
      linear_combination -h - h2
    · rintro ⟨hodd, h⟩
      refine ⟨hodd, ?_⟩
      have h2 : ((2 * e + 1 : ℕ) : ZMod n) * s = 0 := by rw [hoe hodd]; exact hos
      push_cast at h2
      linear_combination -h - h2
  have hodd_iter (c : ZMod n × ZMod n) (j : ℕ)
      (h1 : c.2 + b + (j : ZMod n) * (a + b) = c.1)
      (h2 : c.1 + a + (j : ZMod n) * (a + b) = c.2) : P c := by
    have h3 : ((2 * j + 1 : ℕ) : ZMod n) * s = 0 := by
      push_cast
      linear_combination h1 + h2 + (2 * (j : ZMod n) + 1) * hs
    have hodd : Odd o := Odd.of_dvd_nat (odd_two_mul_add_one j) ((hdvd _).1 h3)
    have hje := mul_eq_of_odd_relations h3 (by rw [hoe hodd]; exact hos)
    exact ⟨hodd, by linear_combination -h1 + hje + (j : ZMod n) * hs⟩
  rw [fixedTilingCount_twoClass φ hinj σ P hP o (2 * o)]
  · have ht2 : tileFixedCount σ (2 * o) = Fintype.card T :=
      tileFixedCount_of_dvd hσ (dvd_mul_right 2 o)
    have hcardN (m : ℕ) (hm : #{c | P c} = m) : #{c | ¬ P c} = n * n - m := by
      rw [filter_not, card_sdiff_of_subset (filter_subset _ _), hm, card_univ]
      simp
    by_cases hodd : Odd o
    · have hcardP : #{c | P c} = n := by
        have hset : ({c | P c} : Finset (ZMod n × ZMod n)) =
            univ.image (fun y : ZMod n => (y + b + (e : ZMod n) * s, y)) := by
          ext c
          simp only [P, mem_filter, mem_univ, true_and, mem_image, hodd]
          constructor
          · intro h
            exact ⟨c.2, Prod.ext (by simp only; linear_combination -h) rfl⟩
          · rintro ⟨y, rfl⟩
            ring
        rw [hset, card_image_of_injective _ (fun y z h => (Prod.mk.inj h).2), card_univ,
          ZMod.card]
      simp only [hodd, ↓reduceIte]
      rw [hcardP, hcardN n hcardP, ht2, tileFixedCount_odd hσ hodd]
    · have hcardP : #{c | P c} = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]
        intro c _ h
        exact hodd h.1
      simp only [hodd, ↓reduceIte]
      rw [hcardP, hcardN 0 hcardP, ht2]
      simp
  · intro c
    apply minimalPeriod_eq_of_iff
    intro k
    obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
    · rw [(rf_iterate n a b j c).1, Prod.ext_iff]
      simp only [add_eq_left, and_self]
      rw [← hs, hdvd]
      split_ifs with hPc
      · exact (Nat.Coprime.dvd_mul_left (Nat.coprime_two_left.2 hPc.1).symm).symm
      · exact (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 2)).symm
    · rw [(rf_iterate n a b j c).2, Prod.ext_iff]
      simp only
      split_ifs with hPc
      · constructor
        · rintro ⟨h1, h2⟩
          rw [← hdvd]
          push_cast
          linear_combination h1 + h2 + (2 * (j : ZMod n) + 1) * hs
        · intro h
          have h3 := (hdvd _).2 h
          have hje := mul_eq_of_odd_relations h3 (by rw [hoe hPc.1]; exact hos)
          have hP2 := hPc.2
          push_cast at h3
          constructor
          · linear_combination -hP2 + hje - (j : ZMod n) * hs
          · linear_combination hP2 + h3 - hje - ((j : ZMod n) + 1) * hs
      · constructor
        · rintro ⟨h1, h2⟩
          exact absurd (hodd_iter c j h1 h2) hPc
        · intro h
          have := (dvd_mul_right 2 o).trans h
          omega

end GridCylinderTorusTilingsClosed

namespace GridCylinderTorusTilingsClosed

open Function Finset

variable {T : Type*} [Fintype T] [DecidableEq T]

/-- The anti-diagonal reflection is conjugate to the diagonal one by `(x, y) ↦ (x, -1 - y)`. -/
theorem r3f_shift_count (n : ℕ) [NeZero n] (σ : Equiv.Perm T) (a b : ZMod n) :
    fixedTilingCount (fun c => cellR3F n (c.1 + a, c.2 + b)) σ =
      fixedTilingCount (fun c => cellRF n (c.1 + a, c.2 + -b)) σ := by
  rw [fixedTilingCount_conj ((Equiv.refl (ZMod n)).prodCongr (Equiv.subLeft (-1 : ZMod n)))]
  congr 1
  funext c
  simp only [cellR3F, cellRF, Equiv.prodCongr_apply, Equiv.prodCongr_symm, Equiv.refl_symm,
    Equiv.refl_apply, Prod.map, Equiv.subLeft_apply, Equiv.subLeft_symm_apply, Prod.mk.injEq]
  constructor <;> ring

theorem torus_rf_eq_r3f (n : ℕ) [NeZero n] (σ : Equiv.Perm T) :
    torusShiftSum n n (cellR3F n) σ = torusShiftSum n n (cellRF n) σ := by
  rw [torusShiftSum, torusShiftSum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [r3f_shift_count]
  exact Fintype.sum_equiv (Equiv.neg (ZMod n)) _ _ (fun _ => rfl)

/-- The divisor-sum form of the diagonal-reflection torus count. -/
theorem torus_rf_sum (n : ℕ) [NeZero n] (σ : Equiv.Perm T) (hσ : σ ^ 2 = 1) :
    torusShiftSum n n (cellRF n) σ = n *
      ((∑ d ∈ n.divisors.filter Odd,
          Nat.totient d * Fintype.card T ^ ((n ^ 2 - n) / (2 * d)) *
            tileFixedCount σ 1 ^ (n / d)) +
        ∑ d ∈ n.divisors.filter Even,
          Nat.totient d * Fintype.card T ^ (n ^ 2 / (2 * d))) := by
  let H (d : ℕ) : ℕ := if Odd d then
      tileFixedCount σ 1 ^ (n / d) * Fintype.card T ^ ((n * n - n) / (2 * d))
    else Fintype.card T ^ (n * n / (2 * d))
  rw [torusShiftSum]
  simp only [rf_shift_count n σ hσ]
  rw [sum_add_left n (fun s => H (addOrderOf s)), sum_addOrderOf n H,
    ← Finset.sum_filter_add_sum_filter_not n.divisors Odd]
  congr 2
  · refine Finset.sum_congr rfl fun d hd => ?_
    simp only [H, (mem_filter.1 hd).2, ↓reduceIte, sq n]
    ring
  · rw [show n.divisors.filter (fun d => ¬ Odd d) = n.divisors.filter Even from
      filter_congr fun d _ => Nat.not_odd_iff_even]
    refine Finset.sum_congr rfl fun d hd => ?_
    simp only [H, Nat.not_odd_iff_even.2 (mem_filter.1 hd).2, ↓reduceIte, sq n]

end GridCylinderTorusTilingsClosed

section Diagonals

/-- **Square-grid tilings fixed by the diagonal reflection $rf$.** Let $n$ be a positive integer,
let $T$ be a finite set of tile designs, and let $\sigma$ be a permutation of $T$ with
$\sigma^2 = 1$. Let $rf$ be the cell map $(x, y) \mapsto (y, x)$ of the $n \times n$ grid
$(\mathbb{Z}/n\mathbb{Z})^2$. Then the number of tilings $F : (\mathbb{Z}/n\mathbb{Z})^2 \to T$
with $F(rf(c)) = \sigma(F(c))$ for every cell $c$ equals $|T|^{(n^2-n)/2} \, t^n$, where $t$ is
the number of designs in $T$ fixed by $\sigma$.

Source: Peter Kagey, William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
        Journal of Integer Sequences 27 (2024), Article 24.6.1, Theorem 24. -/
public theorem squareGrid_rf {T : Type*} [Fintype T] [DecidableEq T]
    (n : ℕ) [NeZero n] (σ : Equiv.Perm T) (hσ : σ ^ 2 = 1) :
    fixedTilingCount (cellRF n) σ =
      Fintype.card T ^ ((n ^ 2 - n) / 2) * tileFixedCount σ 1 ^ n := by
  have h := rf_shift_count n σ hσ 0 0
  simp only [add_zero, Prod.mk.eta, addOrderOf_zero, odd_one, ↓reduceIte, Nat.div_one,
    mul_one] at h
  rw [show (fun c : ZMod n × ZMod n => cellRF n c) = cellRF n from rfl] at h
  rw [h, sq n, mul_comm]

/-- **Square-grid tilings fixed by the diagonal reflection $r^3f$.** Let $n$ be a positive
integer, let $T$ be a finite set of tile designs, and let $\sigma$ be a permutation of $T$ with
$\sigma^2 = 1$. Let $r^3f$ be the cell map $(x, y) \mapsto (-1-y, -1-x)$ of the $n \times n$ grid
$(\mathbb{Z}/n\mathbb{Z})^2$. Then the number of tilings $F : (\mathbb{Z}/n\mathbb{Z})^2 \to T$
with $F(r^3f(c)) = \sigma(F(c))$ for every cell $c$ equals $|T|^{(n^2-n)/2} \, t^n$, where $t$ is
the number of designs in $T$ fixed by $\sigma$.

Source: Peter Kagey, William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
        Journal of Integer Sequences 27 (2024), Article 24.6.1, Theorem 24. -/
public theorem squareGrid_r3f {T : Type*} [Fintype T] [DecidableEq T]
    (n : ℕ) [NeZero n] (σ : Equiv.Perm T) (hσ : σ ^ 2 = 1) :
    fixedTilingCount (cellR3F n) σ =
      Fintype.card T ^ ((n ^ 2 - n) / 2) * tileFixedCount σ 1 ^ n := by
  have h := r3f_shift_count n σ 0 0
  simp only [add_zero, Prod.mk.eta, neg_zero] at h
  rw [show (fun c : ZMod n × ZMod n => cellR3F n c) = cellR3F n from rfl,
    show (fun c : ZMod n × ZMod n => cellRF n c) = cellRF n from rfl] at h
  rw [h, squareGrid_rf n σ hσ]

/-- **Fixed tilings of the square torus under the diagonal reflection.** Let $n$ be a positive
integer, $T$ a finite set of tile designs and $\sigma$ a permutation of $T$ with $\sigma^2 = 1$;
write $t_1$ for the number of designs $d \in T$ with $\sigma(d) = d$, and let $\varphi$ be Euler's
totient function. Let $S$ be the torus shift sum of the cell map $g(x, y) = (y, x)$ of $rf$ on
$(\mathbb{Z}/n\mathbb{Z})^2$, that is, the sum over all shifts
$(a, b) \in (\mathbb{Z}/n\mathbb{Z})^2$ of the number of tilings
$F : (\mathbb{Z}/n\mathbb{Z})^2 \to T$ with $F(g(c + (a, b))) = \sigma(F(c))$ for every cell $c$.
Then $S = n \left(\sum_{d \mid n,\ d \text{ odd}} \varphi(d) \, |T|^{(n^2-n)/(2d)} \, t_1^{n/d} +
\sum_{d \mid n,\ d \text{ even}} \varphi(d) \, |T|^{n^2/(2d)}\right)$.

The paper writes this as a single divisor sum with a summand depending on the parity of $d$.

Source: Peter Kagey, William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
        Journal of Integer Sequences 27 (2024), Article 24.6.1, Theorem 40. -/
public theorem squareTorus_rf {T : Type*} [Fintype T] [DecidableEq T]
    (n : ℕ) [NeZero n] (σ : Equiv.Perm T) (hσ : σ ^ 2 = 1) :
    torusShiftSum n n (cellRF n) σ = n *
      ((∑ d ∈ n.divisors.filter Odd,
          Nat.totient d * Fintype.card T ^ ((n ^ 2 - n) / (2 * d)) *
            tileFixedCount σ 1 ^ (n / d)) +
        ∑ d ∈ n.divisors.filter Even,
          Nat.totient d * Fintype.card T ^ (n ^ 2 / (2 * d))) :=
  torus_rf_sum n σ hσ

/-- **Fixed tilings of the square torus under the anti-diagonal reflection.** Let $n$ be a
positive integer, $T$ a finite set of tile designs and $\sigma$ a permutation of $T$ with
$\sigma^2 = 1$; write $t_1$ for the number of designs $d \in T$ with $\sigma(d) = d$, and let
$\varphi$ be Euler's totient function. Let $S$ be the torus shift sum of the cell map
$g(x, y) = (-1-y, -1-x)$ of $r^3 f$ on $(\mathbb{Z}/n\mathbb{Z})^2$, that is, the sum over all
shifts $(a, b) \in (\mathbb{Z}/n\mathbb{Z})^2$ of the number of tilings
$F : (\mathbb{Z}/n\mathbb{Z})^2 \to T$ with $F(g(c + (a, b))) = \sigma(F(c))$ for every cell $c$.
Then $S = n \left(\sum_{d \mid n,\ d \text{ odd}} \varphi(d) \, |T|^{(n^2-n)/(2d)} \, t_1^{n/d} +
\sum_{d \mid n,\ d \text{ even}} \varphi(d) \, |T|^{n^2/(2d)}\right)$.

Source: Peter Kagey, William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
        Journal of Integer Sequences 27 (2024), Article 24.6.1, Theorem 40. -/
public theorem squareTorus_r3f {T : Type*} [Fintype T] [DecidableEq T]
    (n : ℕ) [NeZero n] (σ : Equiv.Perm T) (hσ : σ ^ 2 = 1) :
    torusShiftSum n n (cellR3F n) σ = n *
      ((∑ d ∈ n.divisors.filter Odd,
          Nat.totient d * Fintype.card T ^ ((n ^ 2 - n) / (2 * d)) *
            tileFixedCount σ 1 ^ (n / d)) +
        ∑ d ∈ n.divisors.filter Even,
          Nat.totient d * Fintype.card T ^ (n ^ 2 / (2 * d))) := by
  rw [torus_rf_eq_r3f, torus_rf_sum n σ hσ]

/-- **Fixed tilings as a product over orbits.** Let $\alpha$ be a finite set of cells, $T$ a
finite set of tile designs, $\varphi$ a permutation of $\alpha$ and $\sigma$ a permutation of
$T$. The number of tilings $F : \alpha \to T$ with $F(\varphi(c)) = \sigma(F(c))$ for every
cell $c$ equals $\prod_{\theta} t(|\theta|)$, where $\theta$ runs over the orbits of $\varphi$
on $\alpha$, fixed cells included as orbits of size one, and $t(k)$ is the number of designs
fixed by $\sigma^k$.

No order hypothesis on $\sigma$ is needed.

Source: Peter Kagey, William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
        Journal of Integer Sequences 27 (2024), Article 24.6.1, Theorem 20. -/
public theorem fixedTilingCount_eq_orbit_product {α T : Type*}
    [Fintype α] [DecidableEq α] [Fintype T] [DecidableEq T]
    (φ : Equiv.Perm α) (σ : Equiv.Perm T) :
    fixedTilingCount φ σ =
      ∏ θ ∈ permOrbits φ, tileFixedCount σ θ.card :=
  orbit_product φ σ

end Diagonals

namespace GridCylinderTorusTilingsClosed

open Function Finset

/-! ### Burnside counting with translations -/

section Burnside

/-- Tilings as a type synonym, acted on by pairs (cell permutation, design symmetry). -/
def Til (C T : Type*) := C → T

instance tilAction {C T G : Type*} [Group G] [MulAction G T] :
    MulAction (Equiv.Perm C × G) (Til C T) where
  smul p F := fun c => p.2 • (F : C → T) (p.1⁻¹ c)
  one_smul F := funext fun c => by
    change (1 : G) • F ((1 : Equiv.Perm C)⁻¹ c) = F c
    simp
  mul_smul p q F := funext fun c => by
    change (p.2 * q.2) • F ((p.1 * q.1)⁻¹ c) = p.2 • (q.2 • F (q.1⁻¹ (p.1⁻¹ c)))
    rw [mul_inv_rev, Equiv.Perm.mul_apply, mul_smul]

instance tilFintype {C T : Type*} [Fintype C] [DecidableEq C] [Fintype T] :
    Fintype (Til C T) := inferInstanceAs (Fintype (C → T))

theorem til_smul_apply {C T G : Type*} [Group G] [MulAction G T] (p : Equiv.Perm C × G)
    (F : Til C T) (c : C) : (p • F) c = p.2 • F (p.1⁻¹ c) := rfl

variable {C V G : Type*} [AddGroup V] [Group G]

/-- The cell map `c ↦ act g (τ v c)` as a permutation. -/
def rho (τ : V → C → C) (hτ0 : ∀ c, τ 0 c = c) (hτadd : ∀ v w c, τ w (τ v c) = τ (v + w) c)
    (act : G → C → C) (hone : ∀ c, act 1 c = c) (hmul : ∀ g h c, act (h * g) c = act h (act g c))
    (v : V) (g : G) : Equiv.Perm C where
  toFun c := act g (τ v c)
  invFun c := τ (-v) (act g⁻¹ c)
  left_inv c := by
    simp only
    rw [← hmul, inv_mul_cancel, hone, hτadd, add_neg_cancel, hτ0]
  right_inv c := by
    simp only
    rw [hτadd, neg_add_cancel, hτ0, ← hmul, mul_inv_cancel, hone]

theorem burnside_core [Fintype C] [DecidableEq C] [Fintype V] [Fintype G] {T : Type*} [Fintype T]
    [DecidableEq T] [MulAction G T]
    (τ : V → C → C) (hτ0 : ∀ c, τ 0 c = c) (hτadd : ∀ v w c, τ w (τ v c) = τ (v + w) c)
    (hτinj : ∀ v w, (∀ c, τ v c = τ w c) → v = w)
    (act : G → C → C) (hone : ∀ c, act 1 c = c) (hmul : ∀ g h c, act (h * g) c = act h (act g c))
    (hshift : ∀ g w, ∃ w', ∀ c, τ w (act g c) = act g (τ w' c)) :
    Nat.card (Quot fun F F' : C → T => ∃ v : V, ∃ g : G, ∀ c, F' c = g⁻¹ • F (act g (τ v c))) *
        (Fintype.card V * Fintype.card G) =
      ∑ v : V, ∑ g : G,
        fixedTilingCount (fun c => act g (τ v c)) (MulAction.toPerm g : Equiv.Perm T) := by
  classical
  set ρ := rho τ hτ0 hτadd act hone hmul with hρ
  have hρapp : ∀ v g c, ρ v g c = act g (τ v c) := fun _ _ _ => rfl
  let e : V × G → Equiv.Perm C × G := fun p => ((ρ p.1 p.2)⁻¹, p.2⁻¹)
  have he_mul : ∀ p q : V × G, ∃ r : V × G, e p * e q = e r := by
    rintro ⟨v, g⟩ ⟨w, h⟩
    obtain ⟨w', hw'⟩ := hshift g w
    refine ⟨(v + w', h * g), ?_⟩
    simp only [e, Prod.mk_mul_mk, mul_inv_rev, Prod.mk.injEq, and_true]
    rw [← mul_inv_rev]
    congr 1
    ext c
    simp only [Equiv.Perm.mul_apply, hρapp, hw', hmul, hτadd]
  have he_one : e (0, 1) = 1 := by
    simp only [e, inv_one, Prod.mk_eq_one, and_true]
    rw [inv_eq_one]
    ext c
    simp [hρapp, hτ0, hone]
  let M : Submonoid (Equiv.Perm C × G) :=
    { carrier := Set.range e
      mul_mem' := by
        rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
        obtain ⟨r, hr⟩ := he_mul p q
        exact ⟨r, hr.symm⟩
      one_mem' := ⟨(0, 1), he_one⟩ }
  let H : Subgroup (Equiv.Perm C × G) :=
    { M with
      inv_mem' := by
        intro x hx
        have hfin : IsOfFinOrder x := isOfFinOrder_of_finite x
        have : x⁻¹ = x ^ (orderOf x - 1) := by
          rw [eq_comm, ← mul_right_inj x, mul_inv_cancel, ← pow_succ',
            Nat.sub_add_cancel hfin.orderOf_pos, pow_orderOf_eq_one]
        rw [this]
        exact M.pow_mem hx _ }
  have hmemH : ∀ x, x ∈ H ↔ ∃ p, e p = x := fun _ => Iff.rfl
  -- e is injective
  have he_inj : Injective e := by
    rintro ⟨v, g⟩ ⟨w, h⟩ hvw
    simp only [e, Prod.mk.injEq, inv_inj] at hvw
    obtain ⟨h1, rfl⟩ := hvw
    have : v = w := hτinj v w fun c => by
      have := congrArg (fun π : Equiv.Perm C => act g⁻¹ (π c)) h1
      simpa [hρapp, ← hmul, hone] using this
    rw [this]
  let eH : V × G → H := fun p => ⟨e p, (hmemH _).2 ⟨p, rfl⟩⟩
  have heH : Bijective eH := by
    refine ⟨fun p q hpq => he_inj (congrArg Subtype.val hpq), ?_⟩
    rintro ⟨x, hx⟩
    obtain ⟨p, rfl⟩ := (hmemH _).1 hx
    exact ⟨p, rfl⟩
  -- Burnside
  have hB := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group H (Til C T)
  have hcardH : Fintype.card H = Fintype.card V * Fintype.card G := by
    rw [← Fintype.card_prod]
    exact (Fintype.card_of_bijective heH).symm
  have hfix : ∀ p : V × G, Fintype.card (MulAction.fixedBy (Til C T) (eH p)) =
      fixedTilingCount (fun c => act p.2 (τ p.1 c)) (MulAction.toPerm p.2 : Equiv.Perm T) := by
    rintro ⟨v, g⟩
    unfold fixedTilingCount
    refine Fintype.card_congr (Equiv.subtypeEquivRight fun F => ?_)
    simp only [MulAction.mem_fixedBy, MulAction.toPerm_apply]
    constructor
    · intro hF c
      have := congrFun hF c
      change (e (v, g)).2 • F ((e (v, g)).1⁻¹ c) = F c at this
      simp only [e, inv_inv, hρapp] at this
      rw [← this, smul_inv_smul]
    · intro hF
      funext c
      change (e (v, g)).2 • F ((e (v, g)).1⁻¹ c) = F c
      simp only [e, inv_inv, hρapp, hF, inv_smul_smul]
  have hsum : ∑ h : H, Fintype.card (MulAction.fixedBy (Til C T) h) =
      ∑ v : V, ∑ g : G,
        fixedTilingCount (fun c => act g (τ v c)) (MulAction.toPerm g : Equiv.Perm T) := by
    rw [← Fintype.sum_prod_type']
    exact (Fintype.sum_bijective eH heH _ _ fun p => (hfix p).symm).symm
  have hquot : Nat.card (Quot fun F F' : C → T =>
      ∃ v : V, ∃ g : G, ∀ c, F' c = g⁻¹ • F (act g (τ v c))) =
      Fintype.card (Quotient (MulAction.orbitRel H (Til C T))) := by
    rw [← Nat.card_eq_fintype_card]
    refine Nat.card_congr (Quot.congrRight fun F F' => ?_)
    change _ ↔ F ∈ MulAction.orbit (α := Til C T) H F'
    refine Iff.trans ?_ (MulAction.mem_orbit_symm (α := Til C T))
    refine Iff.trans ?_ (MulAction.mem_orbit_iff (α := Til C T)).symm
    constructor
    · rintro ⟨v, g, hF⟩
      refine ⟨eH (v, g), funext fun c => ?_⟩
      change (e (v, g)).2 • F ((e (v, g)).1⁻¹ c) = F' c
      rw [hF c]
      simp only [e, inv_inv, hρapp]
    · rintro ⟨⟨x, hx⟩, hxF⟩
      obtain ⟨⟨v, g⟩, rfl⟩ := (hmemH _).1 hx
      refine ⟨v, g, fun c => ?_⟩
      rw [← hxF]
      change (e (v, g)).2 • F ((e (v, g)).1⁻¹ c) = _
      simp only [e, inv_inv, hρapp]
  rw [hquot, ← hcardH, ← hB, hsum]

theorem cellR_four (n : ℕ) (c : ZMod n × ZMod n) : (cellR n)^[4] c = c := by
  refine Prod.ext ?_ ?_ <;> simp [cellR]

theorem cellR_mod (n : ℕ) (k : ℕ) (c : ZMod n × ZMod n) :
    (cellR n)^[k] c = (cellR n)^[k % 4] c :=
  (Function.IsPeriodicPt.iterate_mod_apply (cellR_four n c) k).symm

theorem cellR_cellF (n : ℕ) (k : ℕ) (c : ZMod n × ZMod n) :
    (cellR n)^[k] (cellF n n c) = cellF n n ((cellR n)^[3 * k] c) := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, show 3 * (k + 1) = 3 + 3 * k by ring,
      Function.iterate_add_apply]
    refine Prod.ext ?_ ?_ <;> simp [cellR, cellF]

theorem cellF_cellF (n : ℕ) (c : ZMod n × ZMod n) : cellF n n (cellF n n c) = c := by
  refine Prod.ext ?_ ?_ <;> simp [cellF]

theorem square_hmul (n : ℕ) (g h : DihedralGroup 4) (c : ZMod n × ZMod n) :
    squareCellAction n (h * g) c = squareCellAction n h (squareCellAction n g c) := by
  have i1 : ∀ i j : ZMod 4, (i + j).val % 4 = (i.val + j.val) % 4 := by decide
  have i2 : ∀ i j : ZMod 4, (j - i).val % 4 = (3 * i.val + j.val) % 4 := by decide
  rcases g with j | j <;> rcases h with i | i
  · simp only [DihedralGroup.r_mul_r, squareCellAction]
    rw [← Function.iterate_add_apply, cellR_mod, i1, ← cellR_mod]
  · simp only [DihedralGroup.sr_mul_r, squareCellAction, Function.comp_apply]
    rw [← Function.iterate_add_apply, cellR_mod n (i + j).val, i1, ← cellR_mod]
  · simp only [DihedralGroup.r_mul_sr, squareCellAction, Function.comp_apply]
    rw [cellR_cellF, ← Function.iterate_add_apply, cellR_mod n (j - i).val, i2, ← cellR_mod]
  · simp only [DihedralGroup.sr_mul_sr, squareCellAction, Function.comp_apply]
    rw [cellR_cellF, cellF_cellF, ← Function.iterate_add_apply, cellR_mod n (j - i).val, i2,
      ← cellR_mod]

theorem shiftCompat_comp {C : Type*} [AddCommGroup C] {f g : C → C}
    (hf : ∀ w, ∃ w', ∀ c, f c + w = f (c + w')) (hg : ∀ w, ∃ w', ∀ c, g c + w = g (c + w')) :
    ∀ w, ∃ w', ∀ c, f (g c) + w = f (g (c + w')) := by
  intro w
  obtain ⟨w1, h1⟩ := hf w
  obtain ⟨w2, h2⟩ := hg w1
  exact ⟨w2, fun c => by rw [h1, h2]⟩

theorem shiftCompat_iterate {C : Type*} [AddCommGroup C] {f : C → C}
    (hf : ∀ w, ∃ w', ∀ c, f c + w = f (c + w')) (k : ℕ) :
    ∀ w, ∃ w', ∀ c, f^[k] c + w = f^[k] (c + w') := by
  induction k with
  | zero => exact fun w => ⟨w, fun c => rfl⟩
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    exact shiftCompat_comp hf ih

theorem square_shift (n : ℕ) (g : DihedralGroup 4) (w : ZMod n × ZMod n) :
    ∃ w', ∀ c, squareCellAction n g c + w = squareCellAction n g (c + w') := by
  have hR : ∀ w : ZMod n × ZMod n, ∃ w', ∀ c, cellR n c + w = cellR n (c + w') :=
    fun w => ⟨(w.2, -w.1), fun c => Prod.ext (by simp [cellR]; ring) (by simp [cellR])⟩
  have hF : ∀ w : ZMod n × ZMod n, ∃ w', ∀ c, cellF n n c + w = cellF n n (c + w') :=
    fun w => ⟨(-w.1, w.2), fun c => Prod.ext (by simp [cellF]; ring) (by simp [cellF])⟩
  rcases g with i | i
  · exact shiftCompat_iterate hR i.val w
  · exact shiftCompat_comp hF (shiftCompat_iterate hR i.val) w

theorem zmod4_two_ne : (2 : ZMod 4) ≠ 0 := by decide
theorem zmod4_two_add : (2 + 2 : ZMod 4) = 0 := by decide
theorem zmod4_neg_two : (-2 : ZMod 4) = 2 := by decide

theorem rect_hmul (n m : ℕ) (R : Subgroup (DihedralGroup 4))
    (hR : ∀ g ∈ R, g = .r 0 ∨ g = .r 2 ∨ g = .sr 0 ∨ g = .sr 2) (g h : R) (c : ZMod n × ZMod m) :
    rectCellAction n m ↑(h * g) c = rectCellAction n m ↑h (rectCellAction n m ↑g c) := by
  rw [Subgroup.coe_mul]
  rcases hR g g.2 with hg | hg | hg | hg <;> rcases hR h h.2 with hh | hh | hh | hh <;>
    rw [hg, hh] <;>
    simp only [rectCellAction, DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr,
      DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr, zmod4_two_ne, zmod4_two_add,
      zmod4_neg_two, add_zero, zero_add, sub_zero, zero_sub, sub_self, ↓reduceIte, id] <;>
    refine Prod.ext ?_ ?_ <;> simp [cellR2, cellF, cellR2F]

theorem rect_one (n m : ℕ) (R : Subgroup (DihedralGroup 4)) (c : ZMod n × ZMod m) :
    rectCellAction n m ↑(1 : R) c = c := rfl

theorem rect_shift (n m : ℕ) (R : Subgroup (DihedralGroup 4))
    (hR : ∀ g ∈ R, g = .r 0 ∨ g = .r 2 ∨ g = .sr 0 ∨ g = .sr 2) (g : R) (w : ZMod n × ZMod m) :
    ∃ w' : ZMod n × ZMod m, ∀ c, rectCellAction n m ↑g c + w = rectCellAction n m ↑g (c + w') := by
  rcases hR g g.2 with hg | hg | hg | hg <;> rw [hg] <;>
    simp only [rectCellAction, zmod4_two_ne, ↓reduceIte, id]
  · exact ⟨w, fun c => rfl⟩
  · exact ⟨-w, fun c => Prod.ext (by simp [cellR2]; ring) (by simp [cellR2]; ring)⟩
  · exact ⟨(-w.1, w.2), fun c => Prod.ext (by simp [cellF]; ring) rfl⟩
  · exact ⟨(w.1, -w.2), fun c => Prod.ext rfl (by simp [cellR2F]; ring)⟩

theorem cyl_shift (n m : ℕ) (R : Subgroup (DihedralGroup 4))
    (hR : ∀ g ∈ R, g = .r 0 ∨ g = .r 2 ∨ g = .sr 0 ∨ g = .sr 2) (g : R) (a : ZMod n) :
    ∃ a' : ZMod n, ∀ c : ZMod n × ZMod m, ((rectCellAction n m ↑g c).1 + a,
      (rectCellAction n m ↑g c).2) = rectCellAction n m ↑g (c.1 + a', c.2) := by
  rcases hR g g.2 with hg | hg | hg | hg <;> rw [hg] <;>
    simp only [rectCellAction, zmod4_two_ne, ↓reduceIte, id]
  · exact ⟨a, fun c => rfl⟩
  · exact ⟨-a, fun c => Prod.ext (by simp [cellR2]; ring) rfl⟩
  · exact ⟨-a, fun c => Prod.ext (by simp [cellF]; ring) rfl⟩
  · exact ⟨a, fun c => rfl⟩

end Burnside

end GridCylinderTorusTilingsClosed

section BurnsideTheorems

/-- **Burnside count of cylinder tilings under rectangle symmetries.** Let $T$ be a finite set of
tile designs, let $n, m \ge 1$, and let $R$ be a subgroup of the dihedral group
$\langle r, f \rangle$ of order $8$ that is contained in the rectangle group
$\lbrace 1, r^2, f, r^2 f \rbrace$ and acts on $T$. For $g \in R$ let $\phi_g$ be its cell map on
$\mathbb{Z}/n\mathbb{Z} \times \mathbb{Z}/m\mathbb{Z}$: $\phi_1(x, y) = (x, y)$,
$\phi_{r^2}(x, y) = (-1 - x, -1 - y)$, $\phi_f(x, y) = (-1 - x, y)$ and
$\phi_{r^2 f}(x, y) = (x, -1 - y)$. Consider the equivalence relation on tilings
$F : \mathbb{Z}/n\mathbb{Z} \times \mathbb{Z}/m\mathbb{Z} \to T$ generated by relating $F$ to $F'$
whenever there are $a \in \mathbb{Z}/n\mathbb{Z}$ and $g \in R$ with
$F'(x, y) = g^{-1} \cdot F(\phi_g(x + a, y))$ for every cell $(x, y)$. For $g \in R$ let $N_g$ be
the sum over $a \in \mathbb{Z}/n\mathbb{Z}$ of the number of tilings $F$ with
$F(\phi_g(x + a, y)) = g \cdot F(x, y)$ for every cell $(x, y)$. Then the number of equivalence
classes is $\frac{1}{n|R|} \sum_{g \in R} N_g$.

As in the paper, the tile designs form an $R$-set: only the subgroup $R$ acts on $T$.

Source: Peter Kagey, William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
        Journal of Integer Sequences 27 (2024), Article 24.6.1, Theorem 32
        (`jis-2024-24.6.1-thm-32`). -/
public theorem cylinder_distinctTilings_burnside {T : Type*} [Fintype T] [DecidableEq T]
    (n m : ℕ) [NeZero n] [NeZero m]
    (R : Subgroup (DihedralGroup 4)) [DecidablePred (· ∈ R)] [MulAction R T]
    (hR : ∀ g ∈ R, g = .r 0 ∨ g = .r 2 ∨ g = .sr 0 ∨ g = .sr 2) :
    (Nat.card (Quot fun F F' : ZMod n × ZMod m → T =>
        ∃ a : ZMod n, ∃ g : R, ∀ c, F' c = g⁻¹ • F (rectCellAction n m g (c.1 + a, c.2))) : ℚ) =
      1 / (n * Nat.card R) * ∑ g : R,
        (cylinderShiftSum n m (rectCellAction n m g) (MulAction.toPerm g : Equiv.Perm T) : ℚ) := by
  have hcore := burnside_core (C := ZMod n × ZMod m) (V := ZMod n) (G := R) (T := T)
    (fun a c => (c.1 + a, c.2)) (fun c => by simp) (fun v w c => by simp [add_assoc])
    (fun v w h => by simpa using congrArg Prod.fst (h 0))
    (fun g => rectCellAction n m ↑g) (rect_one n m R) (fun g h c => rect_hmul n m R hR g h c)
    (cyl_shift n m R hR)
  have hn : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  have hR0 : (Nat.card R : ℚ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  rw [ZMod.card, ← Nat.card_eq_fintype_card (α := R)] at hcore
  have hsum : ∑ g : R, cylinderShiftSum n m (rectCellAction n m g)
      (MulAction.toPerm g : Equiv.Perm T) = ∑ a : ZMod n, ∑ g : R,
        fixedTilingCount (fun c => rectCellAction n m g (c.1 + a, c.2))
          (MulAction.toPerm g : Equiv.Perm T) := by
    unfold cylinderShiftSum
    exact Finset.sum_comm
  rw [← Nat.cast_sum, hsum, ← hcore]
  push_cast
  field_simp

/-- **Burnside count of torus tilings under the rectangle group.** Let $T$ be a finite set of tile
designs and let $n, m \ge 1$. Let $R$ be a subgroup of the dihedral group of order $8$, whose
elements are the rotations $r_i$ and reflections $sr_i$ for $i \in \mathbb{Z}/4\mathbb{Z}$, such
that every element of $R$ is one of $r_0$, $r_2$, $sr_0$, $sr_2$, and let $R$ act on $T$. Tilings
of the $n \times m$ torus are maps $F : \mathbb{Z}/n\mathbb{Z} \times \mathbb{Z}/m\mathbb{Z} \to T$.
Identify tilings under the equivalence relation generated by
$F \sim \bigl(c \mapsto g^{-1} \cdot F(g \cdot (c + v))\bigr)$ for
$v \in \mathbb{Z}/n\mathbb{Z} \times \mathbb{Z}/m\mathbb{Z}$ and $g \in R$, where $g$ acts on cells
by the rectangle-group cell action. Then the number of equivalence classes is

$$\frac{1}{n m \lvert R \rvert} \sum_{g \in R} \mathrm{fix}_g,$$

where $\mathrm{fix}_g$ is the torus shift sum of the cell map of $g$ and the permutation
$t \mapsto g \cdot t$ of $T$, that is, the number of pairs $(v, F)$ of a shift
$v \in \mathbb{Z}/n\mathbb{Z} \times \mathbb{Z}/m\mathbb{Z}$ and a tiling $F$ with
$F(g \cdot (c + v)) = g \cdot F(c)$ for every cell $c$.

Source: Peter Kagey, William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
        Journal of Integer Sequences 27 (2024), Article 24.6.1, Theorem 37
        (`jis-2024-24.6.1-thm-37`). -/
public theorem rectTorus_distinctTilings_burnside {T : Type*} [Fintype T]
    [DecidableEq T] (n m : ℕ) [NeZero n] [NeZero m]
    (R : Subgroup (DihedralGroup 4)) [DecidablePred (· ∈ R)] [MulAction R T]
    (hR : ∀ g ∈ R, g = .r 0 ∨ g = .r 2 ∨ g = .sr 0 ∨ g = .sr 2) :
    (Nat.card (Quot fun F F' : ZMod n × ZMod m → T =>
        ∃ v : ZMod n × ZMod m, ∃ g : R, ∀ c, F' c = g⁻¹ • F (rectCellAction n m g (c + v))) : ℚ) =
      1 / (n * m * Nat.card R) * ∑ g : R,
        (torusShiftSum n m (rectCellAction n m g) (MulAction.toPerm g : Equiv.Perm T) : ℚ) := by
  have hcore := burnside_core (C := ZMod n × ZMod m) (V := ZMod n × ZMod m) (G := R) (T := T)
    (fun v c => c + v) (fun c => by simp) (fun v w c => by simp [add_assoc])
    (fun v w h => by simpa using h 0)
    (fun g => rectCellAction n m ↑g) (rect_one n m R) (fun g h c => rect_hmul n m R hR g h c)
    (rect_shift n m R hR)
  have hn : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  have hm : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne m)
  have hR0 : (Nat.card R : ℚ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  rw [Fintype.card_prod, ZMod.card, ZMod.card, ← Nat.card_eq_fintype_card (α := R)] at hcore
  have hsum : ∑ g : R, torusShiftSum n m (rectCellAction n m g)
      (MulAction.toPerm g : Equiv.Perm T) = ∑ v : ZMod n × ZMod m, ∑ g : R,
        fixedTilingCount (fun c => rectCellAction n m g (c + v))
          (MulAction.toPerm g : Equiv.Perm T) := by
    unfold torusShiftSum
    rw [Finset.sum_comm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    rfl
  rw [← Nat.cast_sum, hsum, ← hcore]
  push_cast
  field_simp

/-- **Burnside count of tilings of the square torus.** Let $n$ be a positive integer and let $T$
be a finite set of tile designs. Let $\rho(x, y) = (-1-y, x)$ and $\phi(x, y) = (-1-x, y)$ on the
cells $(\mathbb{Z}/n\mathbb{Z})^2$ of the $n \times n$ torus, and let the dihedral group
$D_8 = \langle r, f \rangle$ of the square act on cells by $r^i \cdot c = \rho^i(c)$ and
$fr^i \cdot c = \phi(\rho^i(c))$ for $i \in \mathbb{Z}/4\mathbb{Z}$. Let $R$ be a subgroup of
$D_8$ that acts on $T$, and write $g \cdot d$ for the action of $g \in R$ on a design $d \in T$.
Call two tilings $F, F' : (\mathbb{Z}/n\mathbb{Z})^2 \to T$ equivalent when they are related by
the equivalence relation generated by: $F'(c) = g^{-1} \cdot F(g \cdot (c + v))$ for every cell
$c$, for some $v \in (\mathbb{Z}/n\mathbb{Z})^2$ and $g \in R$. Then the number of equivalence
classes is
$$\frac{1}{n^2 |R|} \sum_{g \in R} \sum_{v \in (\mathbb{Z}/n\mathbb{Z})^2} N(g, v),$$
where $N(g, v)$ is the number of tilings $F$ with $F(g \cdot (c + v)) = g \cdot F(c)$ for every
cell $c$; the inner sum is the torus shift sum of $g$.

Source: Peter Kagey, William Keehn, *Counting Tilings of the n × m Grid, Cylinder, and Torus*,
        Journal of Integer Sequences 27 (2024), Article 24.6.1, Theorem 41
        (`jis-2024-24.6.1-thm-41`). -/
public theorem squareTorus_distinctTilings_burnside {T : Type*} [Fintype T]
    [DecidableEq T] (n : ℕ) [NeZero n]
    (R : Subgroup (DihedralGroup 4)) [DecidablePred (· ∈ R)] [MulAction R T] :
    (Nat.card (Quot fun F F' : ZMod n × ZMod n → T =>
        ∃ v : ZMod n × ZMod n, ∃ g : R, ∀ c, F' c = g⁻¹ • F (squareCellAction n g (c + v))) : ℚ) =
      1 / (n ^ 2 * Nat.card R) * ∑ g : R,
        (torusShiftSum n n (squareCellAction n g) (MulAction.toPerm g : Equiv.Perm T) : ℚ) := by
  have hcore := burnside_core (C := ZMod n × ZMod n) (V := ZMod n × ZMod n) (G := R) (T := T)
    (fun v c => c + v) (fun c => by simp) (fun v w c => by simp [add_assoc])
    (fun v w h => by simpa using h 0)
    (fun g => squareCellAction n ↑g) (fun c => rfl)
    (fun g h c => by rw [Subgroup.coe_mul]; exact square_hmul n g h c)
    (fun g => square_shift n g)
  have hn : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  have hR0 : (Nat.card R : ℚ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  rw [Fintype.card_prod, ZMod.card, ← Nat.card_eq_fintype_card (α := R)] at hcore
  have hsum : ∑ g : R, torusShiftSum n n (squareCellAction n g)
      (MulAction.toPerm g : Equiv.Perm T) = ∑ v : ZMod n × ZMod n, ∑ g : R,
        fixedTilingCount (fun c => squareCellAction n g (c + v))
          (MulAction.toPerm g : Equiv.Perm T) := by
    unfold torusShiftSum
    rw [Finset.sum_comm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    rfl
  rw [← Nat.cast_sum, hsum, ← hcore]
  push_cast
  field_simp

end BurnsideTheorems

end MetaMathlibExt
