/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Percolation.PcNontrivial
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.Linarith.NNRealPreprocessor

/-!
# Half-space and slab percolation on `ℤ^d`

This module sets up Bernoulli bond percolation restricted to an arbitrary subset `A ⊆ ℤ^d`, and
specializes it to the upper half-space `ℍ_d = {x ∈ ℤ^d : x_{d-1} ≥ 0}` and the thickness-`k` slab
`S(d, k) = {x ∈ ℤ^d : 0 ≤ x_{d-1} ≤ k}` (for `d = 3`, `ℍ_3 = ℤ² × ℤ_{≥ 0}` and
`S(3, k) = ℤ² × {0, ..., k}`). These are the geometric objects of the Grimmett–Marstrand slab
theorem (`lim_{k → ∞} p_c(S(d, k)) = p_c(ℤ^d)`) and the Barsky–Grimmett–Newman half-space
critical continuity theorem (`θ_{ℍ_d}(p_c(ℤ^d)) = 0`).

## Main definitions

* `StatMech.Percolation.clusterInSet`, `percolationEventInSet`, `thetaInSet`, `pcInSet`:
  open cluster, percolation event, percolation probability, and critical point restricted to a set
  `A ⊆ ℤ^d`.
* `StatMech.Percolation.halfSpaceVerts`, `thetaHalfSpace`, `pcHalfSpace`: percolation in `ℍ_d`.
* `StatMech.Percolation.slabVerts`, `thetaSlab`, `pcSlab`: percolation in the slab `S(d, k)`.

## Main results

* `StatMech.Percolation.measurableSet_percolationEventInSet`: measurability of `{0 ↔ ∞ in A}`
  for every `A ⊆ ℤ^d`.
* `StatMech.Percolation.thetaInSet_mono`, `pcInSet_antitone`: set monotonicity of `θ_A` and
  antitonicity of `p_c(A)`.
* `StatMech.Percolation.thetaSlab_zero_eq_theta`, `pcSlab_zero_eq_pc`: exact identification of the
  zero-thickness slab `S(d + 1, 0)` with `ℤ^d`.
* `StatMech.Percolation.theta_le_theta_succ`, `pc_succ_le_pc`: general dimension monotonicity
  `θ_d(p) ≤ θ_{d+1}(p)` and `p_c(d + 1) ≤ p_c(d)` for all `d : ℕ`.
* `StatMech.Percolation.pc_le_pcHalfSpace`, `pcHalfSpace_le_pcSlab`, `pcSlab_antitone`,
  `tendsto_pcSlab_iInf`: the comparison chain
  `p_c(d + 1) ≤ p_c(ℍ_{d+1}) ≤ ⨅ k, p_c(S(d + 1, k)) ≤ p_c(S(d + 1, k)) ≤ p_c(d)`.

## References

* G. R. Grimmett and J. M. Marstrand, *The supercritical phase of percolation is well behaved*,
  Proc. Roy. Soc. London Ser. A 430 (1990), 439–457.
* D. J. Barsky, G. R. Grimmett, and C. M. Newman, *Percolation in half-spaces: equality of
  critical densities and continuity of the percolation probability*, Probab. Theory Relat. Fields
  90 (1991), 111–148.
* G. Grimmett, *Percolation*, 2nd ed., Springer, 1999, Chapter 7.
-/

@[expose] public section

open MeasureTheory Set Finset Filter Topology
open scoped NNReal ENNReal

namespace StatMech
namespace Percolation

open StatMech.Lattice

/-! ## A. Percolation restricted to a subset `A ⊆ ℤ^d` -/

/-- The open cluster of `x` restricted to paths staying inside `A ⊆ ℤ^d`. -/
def clusterInSet (d : ℕ) (A : Set (Site d)) (ω : ConfigSpace (Sym2 (Site d))) (x : Site d) :
    Set (Site d) :=
  {y | ∃ (hx : x ∈ A) (hy : y ∈ A), ConnectedWithin d ω A ⟨x, hx⟩ ⟨y, hy⟩}

/-- The percolation event `{0 ↔ ∞ inside A}`: the open cluster of the origin inside `A` is
infinite. -/
def percolationEventInSet (d : ℕ) (A : Set (Site d)) : Set (ConfigSpace (Sym2 (Site d))) :=
  {ω | (clusterInSet d A ω (origin d)).Infinite}

/-- The percolation probability `θ_A(p) = ℙ_p(0 ↔ ∞ inside A)`. -/
noncomputable def thetaInSet (d : ℕ) (A : Set (Site d)) (p : ℝ≥0) (hp : p ≤ 1) : ℝ :=
  (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real (percolationEventInSet d A)

/-- The subcritical set `{p ∈ [0, 1] : θ_A(p) = 0}` for percolation inside `A`. -/
def subcriticalSetInSet (d : ℕ) (A : Set (Site d)) : Set ℝ≥0 :=
  {p : ℝ≥0 | ∃ hp : p ≤ 1, thetaInSet d A p hp = 0}

/-- The critical probability `p_c(A) = sup {p ∈ [0, 1] : θ_A(p) = 0}` for percolation inside `A`. -/
noncomputable def pcInSet (d : ℕ) (A : Set (Site d)) : ℝ≥0 :=
  sSup (subcriticalSetInSet d A)

@[simp]
lemma mem_clusterInSet {d : ℕ} {A : Set (Site d)} {ω : ConfigSpace (Sym2 (Site d))}
    {x y : Site d} :
    y ∈ clusterInSet d A ω x ↔
      ∃ (hx : x ∈ A) (hy : y ∈ A), ConnectedWithin d ω A ⟨x, hx⟩ ⟨y, hy⟩ :=
  Iff.rfl

@[simp]
lemma mem_percolationEventInSet {d : ℕ} {A : Set (Site d)} {ω : ConfigSpace (Sym2 (Site d))} :
    ω ∈ percolationEventInSet d A ↔ (clusterInSet d A ω (origin d)).Infinite :=
  Iff.rfl

lemma clusterInSet_mono {d : ℕ} {A B : Set (Site d)} (hAB : A ⊆ B)
    (ω : ConfigSpace (Sym2 (Site d))) (x : Site d) :
    clusterInSet d A ω x ⊆ clusterInSet d B ω x := by
  rintro y ⟨hx, hy, hconn⟩
  exact ⟨hAB hx, hAB hy, connectedWithin_mono_set ω hAB hconn⟩

lemma clusterInSet_univ {d : ℕ} (ω : ConfigSpace (Sym2 (Site d))) (x : Site d) :
    clusterInSet d Set.univ ω x = cluster d ω x := by
  ext y
  simp only [mem_clusterInSet, Set.mem_univ, exists_true_left, mem_cluster]
  constructor
  · intro h
    exact h.connected
  · intro h
    let f : openSubgraph d ω →g (openSubgraph d ω).induce Set.univ :=
      { toFun := fun z => ⟨z, trivial⟩
        map_rel' := fun hab => hab }
    exact h.map f

lemma percolationEventInSet_univ (d : ℕ) :
    percolationEventInSet d Set.univ = percolationEvent d := by
  ext ω
  simp [percolationEventInSet, percolationEvent, clusterInSet_univ]

lemma thetaInSet_univ (d : ℕ) (p : ℝ≥0) (hp : p ≤ 1) :
    thetaInSet d Set.univ p hp = theta d p hp := by
  simp [thetaInSet, theta, percolationEventInSet_univ]

lemma pcInSet_univ (d : ℕ) : pcInSet d Set.univ = pc d := by
  simp [pcInSet, pc, subcriticalSetInSet, subcriticalSet, thetaInSet_univ]

lemma percolationEventInSet_mono {d : ℕ} {A B : Set (Site d)} (hAB : A ⊆ B) :
    percolationEventInSet d A ⊆ percolationEventInSet d B :=
  fun ω hω => hω.mono (clusterInSet_mono hAB ω (origin d))

lemma percolationEventInSet_subset_full {d : ℕ} (A : Set (Site d)) :
    percolationEventInSet d A ⊆ percolationEvent d := by
  rw [← percolationEventInSet_univ]
  exact percolationEventInSet_mono (Set.subset_univ A)

lemma thetaInSet_nonneg (d : ℕ) (A : Set (Site d)) (p : ℝ≥0) (hp : p ≤ 1) :
    0 ≤ thetaInSet d A p hp :=
  ENNReal.toReal_nonneg

lemma thetaInSet_mono {d : ℕ} {A B : Set (Site d)} (hAB : A ⊆ B)
    (p : ℝ≥0) (hp : p ≤ 1) :
    thetaInSet d A p hp ≤ thetaInSet d B p hp :=
  measureReal_mono (percolationEventInSet_mono hAB)

lemma thetaInSet_le_theta {d : ℕ} (A : Set (Site d)) (p : ℝ≥0) (hp : p ≤ 1) :
    thetaInSet d A p hp ≤ theta d p hp := by
  rw [← thetaInSet_univ]
  exact thetaInSet_mono (Set.subset_univ A) p hp

lemma thetaInSet_zero (d : ℕ) (A : Set (Site d)) :
    thetaInSet d A 0 (by norm_num) = 0 := by
  apply le_antisymm _ (thetaInSet_nonneg d A 0 (by norm_num))
  refine (thetaInSet_le_theta A 0 (by norm_num)).trans ?_
  by_cases hd : 0 < d
  · have h := theta_eq_zero_of_lt hd 0 (by norm_num) (by simp)
    linarith
  · have hd0 : d = 0 := by omega
    subst hd0
    have hempty : percolationEvent 0 = ∅ := by
      ext ω
      simp only [mem_percolationEvent, Set.mem_empty_iff_false, iff_false, Set.not_infinite]
      exact Set.toFinite _
    simp [theta, hempty]

lemma zero_mem_subcriticalSetInSet (d : ℕ) (A : Set (Site d)) :
    (0 : ℝ≥0) ∈ subcriticalSetInSet d A :=
  ⟨by norm_num, thetaInSet_zero d A⟩

lemma subcriticalSetInSet_bddAbove (d : ℕ) (A : Set (Site d)) :
    BddAbove (subcriticalSetInSet d A) :=
  ⟨1, fun _ h => h.1⟩

lemma pcInSet_le_one (d : ℕ) (A : Set (Site d)) : pcInSet d A ≤ 1 :=
  csSup_le ⟨0, zero_mem_subcriticalSetInSet d A⟩ fun _ h => h.1

lemma le_pcInSet_of_mem_subcriticalSet {d : ℕ} {A : Set (Site d)} {p : ℝ≥0}
    (hp : p ∈ subcriticalSetInSet d A) : p ≤ pcInSet d A :=
  le_csSup (subcriticalSetInSet_bddAbove d A) hp

/-- Critical probability is antitone in the allowed vertex set: `A ⊆ B → p_c(B) ≤ p_c(A)`. -/
theorem pcInSet_antitone {d : ℕ} {A B : Set (Site d)} (hAB : A ⊆ B) :
    pcInSet d B ≤ pcInSet d A := by
  apply csSup_le_csSup (subcriticalSetInSet_bddAbove d A) ⟨0, zero_mem_subcriticalSetInSet d B⟩
  intro p hp
  rcases hp with ⟨hp1, hzero⟩
  refine ⟨hp1, le_antisymm ?_ (thetaInSet_nonneg d A p hp1)⟩
  calc thetaInSet d A p hp1 ≤ thetaInSet d B p hp1 := thetaInSet_mono hAB p hp1
    _ = 0 := hzero

/-! ## B. Measurability of induced-set percolation events -/

/-- The event that a finite list of vertices forms a valid open walk inside `A` from `x` to `y`. -/
private def walkListEvent (d : ℕ) (A : Set (Site d)) (x y : Site d) (l : List (Site d)) :
    Set (ConfigSpace (Sym2 (Site d))) :=
  {ω | l.head? = some x ∧ l.getLast? = some y ∧ (∀ u ∈ l, u ∈ A) ∧
    l.IsChain (fun a b => IsOpenEdge d ω a b)}

private lemma measurableSet_listChain_openEdge (d : ℕ) :
    ∀ l : List (Site d),
      MeasurableSet {ω : ConfigSpace (Sym2 (Site d)) | l.IsChain (fun a b => IsOpenEdge d ω a b)}
  | [] => by simp
  | [_] => by simp
  | a :: b :: t => by
    have hset :
        {ω : ConfigSpace (Sym2 (Site d)) |
          (a :: b :: t).IsChain (fun u v => IsOpenEdge d ω u v)} =
          {ω | (hypercubicLattice d).Adj a b} ∩ {ω | ω s(a, b) = true} ∩
            {ω | (b :: t).IsChain (fun u v => IsOpenEdge d ω u v)} := by
      ext ω
      simp [IsOpenEdge, and_assoc]
    rw [hset]
    refine ((MeasurableSet.const _).inter ?_).inter (measurableSet_listChain_openEdge d (b :: t))
    change MeasurableSet ((fun ω : ConfigSpace (Sym2 (Site d)) => ω s(a, b)) ⁻¹' {true})
    exact (measurable_pi_apply s(a, b)) (measurableSet_singleton true)

private lemma measurableSet_walkListEvent (d : ℕ) (A : Set (Site d)) (x y : Site d)
    (l : List (Site d)) :
    MeasurableSet (walkListEvent d A x y l) := by
  have hset :
      walkListEvent d A x y l =
        {ω | l.head? = some x ∧ l.getLast? = some y ∧ ∀ u ∈ l, u ∈ A} ∩
          {ω | l.IsChain (fun a b => IsOpenEdge d ω a b)} := by
    ext ω
    simp [walkListEvent, and_assoc]
  rw [hset]
  exact (MeasurableSet.const _).inter (measurableSet_listChain_openEdge d l)

private lemma walk_to_walkListEvent {d : ℕ} {A : Set (Site d)} {ω : ConfigSpace (Sym2 (Site d))}
    {x y : A} (p : (openSubgraphInduce d ω A).Walk x y) :
    ∃ l : List (Site d), ω ∈ walkListEvent d A x.1 y.1 l := by
  induction p with
  | @nil u =>
    exact ⟨[u.1], by simp [walkListEvent, u.2]⟩
  | @cons u v w huv p ih =>
    rcases ih with ⟨l, hhead, hlast, hA, hchain⟩
    cases l with
    | nil => simp at hhead
    | cons a t =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      refine ⟨u.1 :: v.1 :: t, rfl, ?_, ?_, ?_⟩
      · simpa using hlast
      · intro z hz
        simp only [List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact u.2
        · exact hA z (List.mem_cons.mpr hz)
      · exact List.isChain_cons_cons.mpr ⟨huv, hchain⟩

private lemma walkListEvent_to_connectedWithin {d : ℕ} {A : Set (Site d)}
    {ω : ConfigSpace (Sym2 (Site d))} :
    ∀ (l : List (Site d)) (x y : Site d),
      ω ∈ walkListEvent d A x y l →
        ∃ (hx : x ∈ A) (hy : y ∈ A), ConnectedWithin d ω A ⟨x, hx⟩ ⟨y, hy⟩
  | [], _, _, h => by simp [walkListEvent] at h
  | [a], x, y, h => by
    rcases h with ⟨hhead, hlast, hA, _⟩
    simp only [List.head?_cons, Option.some.injEq, List.getLast?_singleton] at hhead hlast
    subst hhead; subst hlast
    exact ⟨hA a (by simp), hA a (by simp), connectedWithin_refl ω A _⟩
  | a :: b :: t, x, y, h => by
    rcases h with ⟨hhead, hlast, hA, hchain⟩
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    have hchain' := List.isChain_cons_cons.mp hchain
    have htail : ω ∈ walkListEvent d A b y (b :: t) := by
      refine ⟨rfl, ?_, ?_, hchain'.2⟩
      · simpa using hlast
      · intro z hz
        exact hA z (List.mem_cons_of_mem a hz)
    rcases walkListEvent_to_connectedWithin (b :: t) b y htail with ⟨hb, hy, hconn⟩
    have ha : a ∈ A := hA a (by simp)
    have hadj : (openSubgraphInduce d ω A).Adj ⟨a, ha⟩ ⟨b, hb⟩ := hchain'.1
    exact ⟨ha, hy, (SimpleGraph.Adj.reachable hadj).trans hconn⟩

/-- Every induced-set percolation event `{0 ↔ ∞ inside A}` is measurable. -/
theorem measurableSet_percolationEventInSet (d : ℕ) (A : Set (Site d)) :
    MeasurableSet (percolationEventInSet d A) := by
  have heq :
      percolationEventInSet d A =
        ⋂ n : ℕ, ⋃ v : Site d, ⋃ (_ : v ∉ box d n), ⋃ l : List (Site d),
          walkListEvent d A (origin d) v l := by
    ext ω
    simp only [mem_percolationEventInSet, Set.mem_iInter, Set.mem_iUnion]
    constructor
    · intro hinf n
      have hne : (clusterInSet d A ω (origin d) \ box d n).Nonempty :=
        (hinf.sdiff (box_finite d n)).nonempty
      rcases hne with ⟨v, hvcl, hvbox⟩
      rcases hvcl with ⟨h0, hv, hconn⟩
      rcases hconn with ⟨p⟩
      rcases walk_to_walkListEvent p with ⟨l, hl⟩
      exact ⟨v, hvbox, l, hl⟩
    · intro h hfin
      have hsub : ∃ n : ℕ, clusterInSet d A ω (origin d) ⊆ box d n := by
        have hboxcover : ∀ x : Site d, ∃ m : ℕ, x ∈ box d m := by
          intro x
          refine ⟨Finset.univ.sup (fun i => (x i).natAbs), ?_⟩
          intro i
          exact Finset.le_sup (f := fun j => (x j).natAbs) (Finset.mem_univ i)
        classical
        let F : Finset (Site d) := hfin.toFinset
        refine ⟨F.sup (fun x => Finset.univ.sup (fun i => (x i).natAbs)), ?_⟩
        intro x hx i
        have hxF : x ∈ F := (Set.Finite.mem_toFinset hfin).mpr hx
        exact (Finset.le_sup (f := fun j => (x j).natAbs) (Finset.mem_univ i)).trans
          (Finset.le_sup (f := fun y => Finset.univ.sup (fun j => (y j).natAbs)) hxF)
      rcases hsub with ⟨n, hn⟩
      rcases h n with ⟨v, hvbox, l, hl⟩
      exact hvbox (hn (walkListEvent_to_connectedWithin l (origin d) v hl))
  rw [heq]
  exact MeasurableSet.iInter fun _ =>
    MeasurableSet.iUnion fun v =>
      MeasurableSet.iUnion fun _ =>
        MeasurableSet.iUnion fun l => measurableSet_walkListEvent d A (origin d) v l

/-! ## C. Half-spaces `ℍ_d` and slabs `S(d, k)` -/

/-- The upper half-space `ℍ_d = {x ∈ ℤ^d : x_{d-1} ≥ 0}` (for `d = 3`, `ℤ² × ℤ_{≥ 0}`). -/
def halfSpaceVerts (d : ℕ) : Set (Site d) :=
  {x | ∀ h : 0 < d, 0 ≤ x ⟨d - 1, by omega⟩}

/-- The thickness-`k` slab `S(d, k) = {x ∈ ℤ^d : 0 ≤ x_{d-1} ≤ k}` (for `d = 3`,
`ℤ² × {0, ..., k}`). -/
def slabVerts (d k : ℕ) : Set (Site d) :=
  {x | ∀ h : 0 < d, 0 ≤ x ⟨d - 1, by omega⟩ ∧ x ⟨d - 1, by omega⟩ ≤ (k : ℤ)}

/-- The half-space percolation event `{0 ↔ ∞ in ℍ_d}`. -/
def halfSpacePercolationEvent (d : ℕ) : Set (ConfigSpace (Sym2 (Site d))) :=
  percolationEventInSet d (halfSpaceVerts d)

/-- The slab percolation event `{0 ↔ ∞ in S(d, k)}`. -/
def slabPercolationEvent (d k : ℕ) : Set (ConfigSpace (Sym2 (Site d))) :=
  percolationEventInSet d (slabVerts d k)

/-- The half-space percolation probability `θ_{ℍ_d}(p)`. -/
noncomputable def thetaHalfSpace (d : ℕ) (p : ℝ≥0) (hp : p ≤ 1) : ℝ :=
  thetaInSet d (halfSpaceVerts d) p hp

/-- The thickness-`k` slab percolation probability `θ_{S(d, k)}(p)`. -/
noncomputable def thetaSlab (d k : ℕ) (p : ℝ≥0) (hp : p ≤ 1) : ℝ :=
  thetaInSet d (slabVerts d k) p hp

/-- The half-space critical probability `p_c(ℍ_d)`. -/
noncomputable def pcHalfSpace (d : ℕ) : ℝ≥0 :=
  pcInSet d (halfSpaceVerts d)

/-- The thickness-`k` slab critical probability `p_c(S(d, k))`. -/
noncomputable def pcSlab (d k : ℕ) : ℝ≥0 :=
  pcInSet d (slabVerts d k)

lemma slabVerts_mono {d k l : ℕ} (hkl : k ≤ l) :
    slabVerts d k ⊆ slabVerts d l := by
  intro x hx h
  have hxk := hx h
  exact ⟨hxk.1, hxk.2.trans (by exact_mod_cast hkl)⟩

lemma slabVerts_subset_halfSpaceVerts (d k : ℕ) :
    slabVerts d k ⊆ halfSpaceVerts d :=
  fun _ hx h => (hx h).1

lemma thetaSlab_mono_width {d k l : ℕ} (hkl : k ≤ l) (p : ℝ≥0) (hp : p ≤ 1) :
    thetaSlab d k p hp ≤ thetaSlab d l p hp :=
  thetaInSet_mono (slabVerts_mono hkl) p hp

lemma thetaSlab_le_thetaHalfSpace (d k : ℕ) (p : ℝ≥0) (hp : p ≤ 1) :
    thetaSlab d k p hp ≤ thetaHalfSpace d p hp :=
  thetaInSet_mono (slabVerts_subset_halfSpaceVerts d k) p hp

lemma thetaHalfSpace_le_theta (d : ℕ) (p : ℝ≥0) (hp : p ≤ 1) :
    thetaHalfSpace d p hp ≤ theta d p hp :=
  thetaInSet_le_theta (halfSpaceVerts d) p hp

/-- `p_c(ℤ^d) ≤ p_c(ℍ_d)`. -/
theorem pc_le_pcHalfSpace (d : ℕ) : pc d ≤ pcHalfSpace d := by
  rw [← pcInSet_univ]
  exact pcInSet_antitone (Set.subset_univ _)

/-- `p_c(ℍ_d) ≤ p_c(S(d, k))` for every slab thickness `k`. -/
theorem pcHalfSpace_le_pcSlab (d k : ℕ) : pcHalfSpace d ≤ pcSlab d k :=
  pcInSet_antitone (slabVerts_subset_halfSpaceVerts d k)

/-- Slab critical probabilities are antitone in the thickness `k`. -/
theorem pcSlab_antitone (d : ℕ) : Antitone (pcSlab d) :=
  fun _ _ hkl => pcInSet_antitone (slabVerts_mono hkl)

/-- The decreasing sequence of slab critical probabilities converges to its infimum. -/
theorem tendsto_pcSlab_iInf (d : ℕ) :
    Tendsto (pcSlab d) atTop (nhds (⨅ k, pcSlab d k)) :=
  tendsto_atTop_ciInf (pcSlab_antitone d) (OrderBot.bddBelow _)

/-- `p_c(ℤ^d) ≤ p_c(ℍ_d) ≤ ⨅ k, p_c(S(d, k))`. -/
theorem pcHalfSpace_le_iInf_pcSlab (d : ℕ) :
    pcHalfSpace d ≤ ⨅ k, pcSlab d k :=
  le_ciInf (pcHalfSpace_le_pcSlab d)

/-! ## D. Exact slice identification `S(d + 1, 0) ≅ ℤ^d` and dimension monotonicity -/

/-- Embed `ℤ^d` into `ℤ^{d+1}` as the hyperplane `x_d = 0`. -/
def embedZeroLast {d : ℕ} (x : Site d) : Site (d + 1) :=
  Fin.snoc (α := fun _ => ℤ) x 0

lemma embedZeroLast_injective (d : ℕ) : Function.Injective (@embedZeroLast d) := by
  intro x y hxy
  funext i
  have hi := congrFun hxy i.castSucc
  simpa [embedZeroLast, Fin.snoc_castSucc] using hi

@[simp]
lemma embedZeroLast_origin (d : ℕ) : embedZeroLast (origin d) = origin (d + 1) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [embedZeroLast, origin]
  · simp [embedZeroLast, origin, Fin.snoc_castSucc]

lemma embedZeroLast_mem_slabZero {d : ℕ} (x : Site d) :
    embedZeroLast x ∈ slabVerts (d + 1) 0 := by
  intro _
  have hlast : (⟨d + 1 - 1, by omega⟩ : Fin (d + 1)) = Fin.last d := by
    ext; simp [Fin.last]
  rw [hlast]
  simp [embedZeroLast]

lemma mem_slabZero_iff_exists_embedZeroLast {d : ℕ} {y : Site (d + 1)} :
    y ∈ slabVerts (d + 1) 0 ↔ ∃ x : Site d, embedZeroLast x = y := by
  constructor
  · intro hy
    have h0 := hy (Nat.succ_pos d)
    have hlast : (⟨d + 1 - 1, by omega⟩ : Fin (d + 1)) = Fin.last d := by
      ext; simp [Fin.last]
    rw [hlast] at h0
    have hy0 : y (Fin.last d) = 0 := by omega
    refine ⟨Fin.init y, ?_⟩
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [embedZeroLast, hy0]
    · simp [embedZeroLast, Fin.init, Fin.snoc_castSucc]
  · rintro ⟨x, rfl⟩
    exact embedZeroLast_mem_slabZero x

lemma embedZeroLast_adj_iff {d : ℕ} (x y : Site d) :
    (hypercubicLattice (d + 1)).Adj (embedZeroLast x) (embedZeroLast y) ↔
      (hypercubicLattice d).Adj x y := by
  simp only [hypercubicLattice_adj, Fin.sum_univ_castSucc, embedZeroLast, Fin.snoc_castSucc,
    Fin.snoc_last, sub_self, Int.natAbs_zero, add_zero]

/-- Edge embedding induced by `embedZeroLast`. -/
def edgeEmbedZeroLast (d : ℕ) : Sym2 (Site d) → Sym2 (Site (d + 1)) :=
  Sym2.map (@embedZeroLast d)

lemma edgeEmbedZeroLast_injective (d : ℕ) : Function.Injective (edgeEmbedZeroLast d) :=
  Sym2.map.injective (embedZeroLast_injective d)

/-- Restrict a bond configuration on `ℤ^{d+1}` to the hyperplane `x_d = 0`. -/
def restrictZeroLast (d : ℕ) (ω : ConfigSpace (Sym2 (Site (d + 1)))) :
    ConfigSpace (Sym2 (Site d)) :=
  fun e => ω (edgeEmbedZeroLast d e)

lemma measurePreserving_restrictZeroLast (d : ℕ) (p : ℝ≥0) (hp : p ≤ 1) :
    MeasurePreserving (restrictZeroLast d)
      (bernoulliProductMeasure (E := Sym2 (Site (d + 1))) p hp)
      (bernoulliProductMeasure (E := Sym2 (Site d)) p hp) := by
  refine ⟨measurable_pi_iff.mpr fun _ => measurable_pi_apply _, ?_⟩
  unfold bernoulliProductMeasure restrictZeroLast
  exact Measure.map_infinitePi_infinitePi_of_inj (edgeEmbedZeroLast_injective d)

lemma preimage_percolationEvent_restrictZeroLast (d : ℕ) :
    restrictZeroLast d ⁻¹' percolationEvent d = slabPercolationEvent (d + 1) 0 := by
  ext ω
  simp only [Set.mem_preimage, mem_percolationEvent, slabPercolationEvent,
    mem_percolationEventInSet]
  have himg :
      embedZeroLast '' cluster d (restrictZeroLast d ω) (origin d) =
        clusterInSet (d + 1) (slabVerts (d + 1) 0) ω (origin (d + 1)) := by
    let eIso :
        openSubgraph d (restrictZeroLast d ω) ≃g
          openSubgraphInduce (d + 1) ω (slabVerts (d + 1) 0) :=
      { toFun := fun x => ⟨embedZeroLast x, embedZeroLast_mem_slabZero x⟩
        invFun := fun y => Fin.init y.1
        left_inv := fun x => by
          funext i
          simp [Fin.init, embedZeroLast, Fin.snoc_castSucc]
        right_inv := fun y => by
          ext i
          dsimp only
          rcases mem_slabZero_iff_exists_embedZeroLast.mp y.2 with ⟨x, hx⟩
          have hinit : Fin.init y.1 = x := by
            rw [← hx]
            funext j
            simp [Fin.init, embedZeroLast, Fin.snoc_castSucc]
          rw [hinit, hx]
        map_rel_iff' := fun {x y} => by
          change (hypercubicLattice (d + 1)).Adj (embedZeroLast x) (embedZeroLast y) ∧
              ω s(embedZeroLast x, embedZeroLast y) = true ↔
            (hypercubicLattice d).Adj x y ∧ ω (Sym2.map embedZeroLast s(x, y)) = true
          rw [embedZeroLast_adj_iff]
          rfl }
    ext z
    simp only [Set.mem_image, mem_cluster, mem_clusterInSet]
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨embedZeroLast_origin d ▸ embedZeroLast_mem_slabZero (origin d),
        embedZeroLast_mem_slabZero x, ?_⟩
      have hmap : ConnectedWithin (d + 1) ω (slabVerts (d + 1) 0)
          (eIso (origin d)) (eIso x) := hx.map eIso.toHom
      simpa [eIso, embedZeroLast_origin] using hmap
    · rintro ⟨h0, hz, hconn⟩
      rcases mem_slabZero_iff_exists_embedZeroLast.mp hz with ⟨x, rfl⟩
      refine ⟨x, ?_, rfl⟩
      have hconn' : ConnectedWithin (d + 1) ω (slabVerts (d + 1) 0)
          (eIso (origin d)) (eIso x) := by
        simpa [eIso, embedZeroLast_origin] using hconn
      have hback := hconn'.map eIso.symm.toHom
      simpa [Connected] using hback
  rw [← himg]
  exact Set.infinite_image_iff (embedZeroLast_injective d).injOn |>.symm

/-- The zero-thickness slab `S(d + 1, 0) ⊆ ℤ^{d+1}` has the exact percolation probability
of `ℤ^d`. -/
theorem thetaSlab_zero_eq_theta (d : ℕ) (p : ℝ≥0) (hp : p ≤ 1) :
    thetaSlab (d + 1) 0 p hp = theta d p hp := by
  have hmeas : MeasurableSet (percolationEvent d) := by
    rw [← percolationEventInSet_univ]
    exact measurableSet_percolationEventInSet d Set.univ
  have hpre := (measurePreserving_restrictZeroLast d p hp).measureReal_preimage
    hmeas.nullMeasurableSet
  rw [preimage_percolationEvent_restrictZeroLast] at hpre
  exact hpre

/-- The zero-thickness slab `S(d + 1, 0)` has the exact critical probability of `ℤ^d`. -/
theorem pcSlab_zero_eq_pc (d : ℕ) : pcSlab (d + 1) 0 = pc d := by
  have hsub : subcriticalSetInSet (d + 1) (slabVerts (d + 1) 0) = subcriticalSet d := by
    ext p
    simp only [subcriticalSetInSet, subcriticalSet, Set.mem_ofPred_eq]
    constructor <;> rintro ⟨hp, h⟩ <;> refine ⟨hp, ?_⟩
    · rwa [← thetaSlab_zero_eq_theta d p hp]
    · exact (thetaSlab_zero_eq_theta d p hp).trans h
  rw [pcSlab, pcInSet, pc, hsub]

/-- **Monotonicity of percolation probability in dimension:** `θ_d(p) ≤ θ_{d+1}(p)` for all `d`. -/
theorem theta_le_theta_succ (d : ℕ) (p : ℝ≥0) (hp : p ≤ 1) :
    theta d p hp ≤ theta (d + 1) p hp := by
  rw [← thetaSlab_zero_eq_theta d p hp]
  exact (thetaSlab_le_thetaHalfSpace (d + 1) 0 p hp).trans (thetaHalfSpace_le_theta (d + 1) p hp)

/-- **Antitonicity of the critical probability in dimension:** `p_c(d + 1) ≤ p_c(d)` for all `d`. -/
theorem pc_succ_le_pc (d : ℕ) : pc (d + 1) ≤ pc d := by
  rw [← pcSlab_zero_eq_pc d]
  exact (pc_le_pcHalfSpace (d + 1)).trans (pcHalfSpace_le_pcSlab (d + 1) 0)

/-- Every slab `S(d + 1, k)` has critical probability at most `p_c(d)`. -/
theorem pcSlab_le_pc_pred (d k : ℕ) : pcSlab (d + 1) k ≤ pc d := by
  rw [← pcSlab_zero_eq_pc d]
  exact pcSlab_antitone (d + 1) (Nat.zero_le k)

/-- The slab critical infimum in `ℤ^{d+1}` is sandwiched between `p_c(ℍ_{d+1})` and `p_c(d)`. -/
theorem iInf_pcSlab_le_pc_pred (d : ℕ) : (⨅ k, pcSlab (d + 1) k) ≤ pc d :=
  (ciInf_le (OrderBot.bddBelow _) 0).trans (pcSlab_le_pc_pred d 0)

end Percolation
end StatMech
