/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.Lattice.CrossingParity
public import MathlibExt.Probability.Percolation.TwoDimensional.KestenCrossingDecay
public import MathlibExt.Probability.Percolation.TwoDimensional.KestenPcLeHalf
public import MathlibExt.Probability.Percolation.Universality.FrameChangeIso
public import MathlibExt.Probability.Percolation.Universality.KestenHalf
public import MathlibExt.Probability.Percolation.VanDenBergKeane

/-!
# Exact planar crossing duality on `ℤ²`, `ℤ/2ℤ` winding number, and `p_c(ℤ²) ≤ 1/2`

This module proves three foundational results for two-dimensional bond percolation on `ℤ²`:

1. **Exact planar crossing duality** (`planar_crossing_dichotomy`): for every `n : ℕ` and bond
   configuration `ω : ConfigSpace (Sym2 (Site 2))`, there is NO open primal left–right crossing of
   `[0, n + 1] × [0, n]` if and only if there IS a face-open dual bottom–top crossing of
   `[0, n] × [-1, n]` (i.e. `VerticalCrossing (fci_faceDualConfig ω) 0 n (-1) n`).
   - The `→` direction uses elementary directed Euler degree counting (`outDeg - inDeg = 0` at
     every interior face, telescoping sum `∑ (outDeg - inDeg) = 1` along the bottom boundary, and
     `∑_R (outDeg - inDeg) ≤ 0` on the reachable set `R`).
   - The `←` direction uses the `ℤ/2ℤ` winding number `windWalk w f` of a closed primal walk `w`
     around a face `f`, whose adjacent-face change equals edge-crossing parity mod 2 via
     `StatMech.Lattice.crossCount_even_of_loop`.
2. **Exact self-duality identity at `p = 1/2`** (`halfMeasure_horizontalCrossing_rect_eq_half`):
   `ℙ_{1/2}(HorizontalCrossing [0, n + 1] × [0, n]) = 1 / 2` for every `n : ℕ`.
3. **Unconditional upper half of Kesten's theorem** (`pc_two_le_half`): `p_c(2) ≤ 1 / 2`.

## Main results

* `StatMech.TwoDim.windWalk` and `StatMech.TwoDim.windWalk_adj`: `ℤ/2ℤ` winding number of a closed
  primal walk and its adjacent-face coboundary identity.
* `StatMech.TwoDim.windWalk_eq_zero_of_not_mem_box`: vanishing of `windWalk` outside any box
  containing the walk.
* `StatMech.TwoDim.planar_crossing_dichotomy`: exact primal/dual crossing dichotomy on
  `[0, n + 1] × [0, n]`.
* `StatMech.TwoDim.halfMeasure_horizontalCrossing_rect_eq_half`:
  `halfMeasure.real (StatMech.RSW.Box.horizontalCrossingEvent 0 (n + 1) 0 n) = 1 / 2`.
* `StatMech.TwoDim.pc_two_le_half`: `pc 2 ≤ 1 / 2`.

## References

* H. Kesten, *The critical probability of bond percolation on the square lattice equals 1/2*,
  Comm. Math. Phys. 74 (1980), 41–59.
* B. Bollobás and O. Riordan, *Percolation*, Cambridge University Press (2006), Chapter 3.
* G. Grimmett, *Percolation*, 2nd ed., Springer (1999), Chapter 11.
-/

@[expose] public section

open MeasureTheory Set Finset Filter Topology SimpleGraph
open scoped ENNReal NNReal BigOperators

namespace StatMech
namespace TwoDim

open StatMech.Lattice StatMech.Percolation StatMech.Universality StatMech.RSW.Box

/-! ## A. Elementary lattice segment walks -/

section SegmentWalks

lemma site2_eta (v : Site 2) : v = ![v 0, v 1] := by
  funext i; fin_cases i <;> rfl

/-- Unit horizontal step `![x, y] → ![x + 1, y]` in `hypercubicLattice 2`. -/
lemma latAdj_stepRight (x y : ℤ) : (hypercubicLattice 2).Adj ![x, y] ![x + 1, y] := by
  rw [hypercubicLattice_adj, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  omega

/-- Unit vertical step `![x, y] → ![x, y + 1]` in `hypercubicLattice 2`. -/
lemma latAdj_stepUp (x y : ℤ) : (hypercubicLattice 2).Adj ![x, y] ![x, y + 1] := by
  rw [hypercubicLattice_adj, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  omega

/-- Straight horizontal walk from `![x₀, y]` to `![x₀ + k, y]` of length `k : ℕ`. -/
def horizWalkPos (x₀ y : ℤ) : (k : ℕ) → (hypercubicLattice 2).Walk ![x₀, y] ![x₀ + k, y]
  | 0 => SimpleGraph.Walk.nil.copy rfl (by simp)
  | k + 1 =>
    (horizWalkPos x₀ y k).append
      (SimpleGraph.Walk.cons
        (by
          have h := latAdj_stepRight (x₀ + k) y
          rwa [show x₀ + (k : ℤ) + 1 = x₀ + ((k + 1 : ℕ) : ℤ) by push_cast; ring] at h)
        SimpleGraph.Walk.nil)

/-- Straight vertical walk from `![x, y₀]` to `![x, y₀ + k]` of length `k : ℕ`. -/
def vertWalkPos (x y₀ : ℤ) : (k : ℕ) → (hypercubicLattice 2).Walk ![x, y₀] ![x, y₀ + k]
  | 0 => SimpleGraph.Walk.nil.copy rfl (by simp)
  | k + 1 =>
    (vertWalkPos x y₀ k).append
      (SimpleGraph.Walk.cons
        (by
          have h := latAdj_stepUp x (y₀ + k)
          rwa [show y₀ + (k : ℤ) + 1 = y₀ + ((k + 1 : ℕ) : ℤ) by push_cast; ring] at h)
        SimpleGraph.Walk.nil)

lemma horizWalkPos_edges (x₀ y : ℤ) (k : ℕ) :
    (horizWalkPos x₀ y k).edges =
      (List.range k).map (fun i : ℕ => s(![x₀ + i, y], ![x₀ + i + 1, y])) := by
  induction k with
  | zero => simp [horizWalkPos]
  | succ k ih =>
    simp only [horizWalkPos, SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_cons,
      SimpleGraph.Walk.edges_nil, ih, List.range_succ, List.map_append, List.map_singleton]
    congr 2
    push_cast
    ring_nf

lemma vertWalkPos_edges (x y₀ : ℤ) (k : ℕ) :
    (vertWalkPos x y₀ k).edges =
      (List.range k).map (fun i : ℕ => s(![x, y₀ + i], ![x, y₀ + i + 1])) := by
  induction k with
  | zero => simp [vertWalkPos]
  | succ k ih =>
    simp only [vertWalkPos, SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_cons,
      SimpleGraph.Walk.edges_nil, ih, List.range_succ, List.map_append, List.map_singleton]
    congr 2
    push_cast
    ring_nf

/-- Straight horizontal walk from `![x₁, y]` to `![x₂, y]` for arbitrary integers `x₁, x₂`. -/
def horizWalk (x₁ x₂ y : ℤ) : (hypercubicLattice 2).Walk ![x₁, y] ![x₂, y] :=
  if h : x₁ ≤ x₂ then
    (horizWalkPos x₁ y (x₂ - x₁).toNat).copy rfl (by
      ext i; fin_cases i
      · simp; omega
      · simp)
  else
    ((horizWalkPos x₂ y (x₁ - x₂).toNat).copy rfl (by
      ext i; fin_cases i
      · simp; omega
      · simp)).reverse

/-- Straight vertical walk from `![x, y₁]` to `![x, y₂]` for arbitrary integers `y₁, y₂`. -/
def vertWalk (x y₁ y₂ : ℤ) : (hypercubicLattice 2).Walk ![x, y₁] ![x, y₂] :=
  if h : y₁ ≤ y₂ then
    (vertWalkPos x y₁ (y₂ - y₁).toNat).copy rfl (by
      ext i; fin_cases i
      · simp
      · simp; omega)
  else
    ((vertWalkPos x y₂ (y₁ - y₂).toNat).copy rfl (by
      ext i; fin_cases i
      · simp
      · simp; omega)).reverse

lemma mem_horizWalk_edges_iff {x₁ x₂ y : ℤ} {e : Sym2 (Site 2)} :
    e ∈ (horizWalk x₁ x₂ y).edges ↔
      ∃ t : ℤ, min x₁ x₂ ≤ t ∧ t < max x₁ x₂ ∧ e = s(![t, y], ![t + 1, y]) := by
  unfold horizWalk
  split_ifs with h
  · rw [SimpleGraph.Walk.edges_copy, horizWalkPos_edges, List.mem_map]
    constructor
    · rintro ⟨i, hi, rfl⟩
      rw [List.mem_range] at hi
      refine ⟨x₁ + i, ?_, ?_, rfl⟩ <;> omega
    · rintro ⟨t, ht1, ht2, rfl⟩
      refine ⟨(t - x₁).toNat, ?_, ?_⟩
      · rw [List.mem_range]; omega
      · have ht : x₁ + ((t - x₁).toNat : ℤ) = t := by omega
        rw [ht]
  · rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse, SimpleGraph.Walk.edges_copy,
      horizWalkPos_edges, List.mem_map]
    constructor
    · rintro ⟨i, hi, rfl⟩
      rw [List.mem_range] at hi
      refine ⟨x₂ + i, ?_, ?_, rfl⟩ <;> omega
    · rintro ⟨t, ht1, ht2, rfl⟩
      refine ⟨(t - x₂).toNat, ?_, ?_⟩
      · rw [List.mem_range]; omega
      · have ht : x₂ + ((t - x₂).toNat : ℤ) = t := by omega
        rw [ht]

lemma mem_vertWalk_edges_iff {x y₁ y₂ : ℤ} {e : Sym2 (Site 2)} :
    e ∈ (vertWalk x y₁ y₂).edges ↔
      ∃ t : ℤ, min y₁ y₂ ≤ t ∧ t < max y₁ y₂ ∧ e = s(![x, t], ![x, t + 1]) := by
  unfold vertWalk
  split_ifs with h
  · rw [SimpleGraph.Walk.edges_copy, vertWalkPos_edges, List.mem_map]
    constructor
    · rintro ⟨i, hi, rfl⟩
      rw [List.mem_range] at hi
      refine ⟨y₁ + i, ?_, ?_, rfl⟩ <;> omega
    · rintro ⟨t, ht1, ht2, rfl⟩
      refine ⟨(t - y₁).toNat, ?_, ?_⟩
      · rw [List.mem_range]; omega
      · have ht : y₁ + ((t - y₁).toNat : ℤ) = t := by omega
        rw [ht]
  · rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse, SimpleGraph.Walk.edges_copy,
      vertWalkPos_edges, List.mem_map]
    constructor
    · rintro ⟨i, hi, rfl⟩
      rw [List.mem_range] at hi
      refine ⟨y₂ + i, ?_, ?_, rfl⟩ <;> omega
    · rintro ⟨t, ht1, ht2, rfl⟩
      refine ⟨(t - y₂).toNat, ?_, ?_⟩
      · rw [List.mem_range]; omega
      · have ht : y₂ + ((t - y₂).toNat : ℤ) = t := by omega
        rw [ht]

lemma horizWalkPos_edges_nodup (x₀ y : ℤ) (k : ℕ) : (horizWalkPos x₀ y k).edges.Nodup := by
  rw [horizWalkPos_edges]
  refine List.Nodup.map ?_ List.nodup_range
  intro i j hij
  rw [Sym2.eq_iff] at hij
  rcases hij with ⟨h1, _⟩ | ⟨h1, h2⟩
  · have h1' := congrFun h1 0
    simp at h1'
    omega
  · have h1' := congrFun h1 0
    have h2' := congrFun h2 0
    simp at h1' h2'
    omega

lemma horizWalk_edges_nodup (x₁ x₂ y : ℤ) : (horizWalk x₁ x₂ y).edges.Nodup := by
  unfold horizWalk
  split_ifs
  · rw [SimpleGraph.Walk.edges_copy]; exact horizWalkPos_edges_nodup _ _ _
  · rw [SimpleGraph.Walk.edges_reverse, List.nodup_reverse, SimpleGraph.Walk.edges_copy]
    exact horizWalkPos_edges_nodup _ _ _

lemma vertWalkPos_edges_nodup (x y₀ : ℤ) (k : ℕ) : (vertWalkPos x y₀ k).edges.Nodup := by
  rw [vertWalkPos_edges]
  refine List.Nodup.map ?_ List.nodup_range
  intro i j hij
  rw [Sym2.eq_iff] at hij
  rcases hij with ⟨h1, _⟩ | ⟨h1, h2⟩
  · have h1' := congrFun h1 1
    simp at h1'
    omega
  · have h1' := congrFun h1 1
    have h2' := congrFun h2 1
    simp at h1' h2'
    omega

lemma vertWalk_edges_nodup (x y₁ y₂ : ℤ) : (vertWalk x y₁ y₂).edges.Nodup := by
  unfold vertWalk
  split_ifs
  · rw [SimpleGraph.Walk.edges_copy]; exact vertWalkPos_edges_nodup _ _ _
  · rw [SimpleGraph.Walk.edges_reverse, List.nodup_reverse, SimpleGraph.Walk.edges_copy]
    exact vertWalkPos_edges_nodup _ _ _

end SegmentWalks

/-! ## B. Directed Euler degree counting and primal-to-dual crossing implication -/

section PlanarDualityEuler

private def dualBoxFinset (n : ℕ) : Finset (Site 2) :=
  ((Finset.Icc (0 : ℤ) (n : ℤ)) ×ˢ (Finset.Icc (-1 : ℤ) (n : ℤ))).image
    (fun p => ![p.1, p.2])

private lemma mem_dualBoxFinset {n : ℕ} {f : Site 2} :
    f ∈ dualBoxFinset n ↔ 0 ≤ f 0 ∧ f 0 ≤ n ∧ -1 ≤ f 1 ∧ f 1 ≤ n := by
  unfold dualBoxFinset
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨a, b⟩, hab, rfl⟩
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hab
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨hab.1.1, hab.1.2, hab.2.1, hab.2.2⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨(f 0, f 1), ?_, (site2_eta f).symm⟩
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩

private def dartAdj (c : Site 2 → Bool) (n : ℕ) (f g : Site 2) : Prop :=
  f ∈ dualBoxFinset n ∧ g ∈ dualBoxFinset n ∧
    ((g = ![f 0, f 1 + 1] ∧ c ![f 0, f 1 + 1] = true ∧ c ![f 0 + 1, f 1 + 1] = false) ∨
     (g = ![f 0, f 1 - 1] ∧ c ![f 0 + 1, f 1] = true ∧ c ![f 0, f 1] = false) ∨
     (g = ![f 0 + 1, f 1] ∧ 0 ≤ f 1 ∧ f 1 < n ∧
        c ![f 0 + 1, f 1 + 1] = true ∧ c ![f 0 + 1, f 1] = false) ∨
     (g = ![f 0 - 1, f 1] ∧ 0 ≤ f 1 ∧ f 1 < n ∧
        c ![f 0, f 1] = true ∧ c ![f 0, f 1 + 1] = false))

private lemma dartAdj_latAdj {c : Site 2 → Bool} {n : ℕ} {f g : Site 2}
    (h : dartAdj c n f g) : (hypercubicLattice 2).Adj f g := by
  rcases h with ⟨_, _, ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _, _, _⟩ | ⟨rfl, _, _, _, _⟩⟩ <;>
    (rw [hypercubicLattice_adj, Fin.sum_univ_two]; simp)

private lemma dartAdj_sharedEdge_diff {c : Site 2 → Bool} {n : ℕ} {f g : Site 2}
    (h : dartAdj c n f g) :
    ∃ p q : Site 2, sharedPrimalEdge f g = s(p, q) ∧
      p ∈ rect 0 (n + 1) 0 n ∧ q ∈ rect 0 (n + 1) 0 n ∧ c p = true ∧ c q = false := by
  rcases h with ⟨hf, hg, hdir⟩
  set a : ℤ := f 0
  set b : ℤ := f 1
  have hf_eq : f = ![a, b] := site2_eta f
  rw [mem_dualBoxFinset] at hf hg
  rcases hdir with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, hy0, hyn, h1, h2⟩ | ⟨rfl, hy0, hyn, h1, h2⟩
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hg
    refine ⟨![a, b + 1], ![a + 1, b + 1], ?_, ?_, ?_, h1, h2⟩
    · rw [hf_eq, sharedPrimalEdge_top]; rfl
    · rw [mem_rect]; simp; omega
    · rw [mem_rect]; simp; omega
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hg
    refine ⟨![a + 1, b], ![a, b], ?_, ?_, ?_, h1, h2⟩
    · rw [hf_eq, sharedPrimalEdge_bottom, Sym2.eq_swap]; rfl
    · rw [mem_rect]; simp; omega
    · rw [mem_rect]; simp; omega
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hg
    refine ⟨![a + 1, b + 1], ![a + 1, b], ?_, ?_, ?_, h1, h2⟩
    · rw [hf_eq, sharedPrimalEdge_right, Sym2.eq_swap]; rfl
    · rw [mem_rect]; simp; omega
    · rw [mem_rect]; simp; omega
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hg
    refine ⟨![a, b], ![a, b + 1], ?_, ?_, ?_, h1, h2⟩
    · rw [hf_eq, sharedPrimalEdge_left]; rfl
    · rw [mem_rect]; simp; omega
    · rw [mem_rect]; simp; omega

private lemma four_bool_balance (c00 c10 c11 c01 : Bool) :
    ((if c01 = true ∧ c11 = false then (1 : ℤ) else 0) +
      (if c10 = true ∧ c00 = false then 1 else 0) +
      (if c11 = true ∧ c10 = false then 1 else 0) +
      (if c00 = true ∧ c01 = false then 1 else 0)) -
    ((if c00 = true ∧ c10 = false then (1 : ℤ) else 0) +
      (if c11 = true ∧ c01 = false then 1 else 0) +
      (if c01 = true ∧ c00 = false then 1 else 0) +
      (if c10 = true ∧ c11 = false then 1 else 0)) = 0 := by
  cases c00 <;> cases c10 <;> cases c11 <;> cases c01 <;> decide

private lemma bool_diff_balance (a b : Bool) :
    (if a = true ∧ b = false then (1 : ℤ) else 0) -
      (if b = true ∧ a = false then (1 : ℤ) else 0) =
    (if a = true then (1 : ℤ) else 0) - (if b = true then (1 : ℤ) else 0) := by
  cases a <;> cases b <;> decide

private noncomputable def outDegZ (c : Site 2 → Bool) (n : ℕ) (f : Site 2) : ℤ := by
  classical
  exact (((dualBoxFinset n).filter (fun g => dartAdj c n f g)).card : ℤ)

private noncomputable def inDegZ (c : Site 2 → Bool) (n : ℕ) (f : Site 2) : ℤ := by
  classical
  exact (((dualBoxFinset n).filter (fun g => dartAdj c n g f)).card : ℤ)

private lemma deg_balance_interior (c : Site 2 → Bool) (n : ℕ)
    (hL : ∀ y : ℤ, 0 ≤ y → y ≤ n → c ![0, y] = true)
    (hR : ∀ y : ℤ, 0 ≤ y → y ≤ n → c ![(n : ℤ) + 1, y] = false)
    {f : Site 2} (hf : f ∈ dualBoxFinset n) (hbot : 0 ≤ f 1) (htop : f 1 < n) :
    outDegZ c n f - inDegZ c n f = 0 := by
  classical
  have hfm := mem_dualBoxFinset.mp hf
  set a : ℤ := f 0
  set b : ℤ := f 1
  have hf_eq : f = ![a, b] := site2_eta f
  let fN : Site 2 := ![a, b + 1]
  let fS : Site 2 := ![a, b - 1]
  let fE : Site 2 := ![a + 1, b]
  let fW : Site 2 := ![a - 1, b]
  have hNE : fN ≠ fE := fun h => by have := congrFun h 0; simp [fN, fE] at this
  have hNS : fN ≠ fS := fun h => by have := congrFun h 1; simp [fN, fS] at this; omega
  have hNW : fN ≠ fW := fun h => by have := congrFun h 0; simp [fN, fW] at this; omega
  have hES : fE ≠ fS := fun h => by have := congrFun h 0; simp [fE, fS] at this
  have hEW : fE ≠ fW := fun h => by have := congrFun h 0; simp [fE, fW] at this; omega
  have hSW : fS ≠ fW := fun h => by have := congrFun h 0; simp [fS, fW] at this; omega
  have hN_in : fN ∈ dualBoxFinset n := by rw [mem_dualBoxFinset]; simp [fN]; omega
  have hS_in : fS ∈ dualBoxFinset n := by rw [mem_dualBoxFinset]; simp [fS]; omega
  have hout_sub : (dualBoxFinset n).filter (fun g => dartAdj c n f g) ⊆ {fN, fS, fE, fW} := by
    intro g hg
    rw [Finset.mem_filter] at hg
    rcases hg.2.2.2 with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _, _, _⟩ | ⟨rfl, _, _, _, _⟩ <;>
      simp [fN, fS, fE, fW, a, b]
  have hin_sub : (dualBoxFinset n).filter (fun g => dartAdj c n g f) ⊆ {fN, fS, fE, fW} := by
    intro g hg
    rw [Finset.mem_filter] at hg
    set gx : ℤ := g 0
    set gy : ℤ := g 1
    have hg_eq : g = ![gx, gy] := site2_eta g
    rcases hg.2.2.2 with ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _, _, _⟩ | ⟨h1, _, _, _, _⟩
    · have h0 := congrFun h1 0; have h1' := congrFun h1 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1'
      have : g = fS := by rw [hg_eq]; ext i; fin_cases i <;> simp [fS] <;> omega
      simp [this]
    · have h0 := congrFun h1 0; have h1' := congrFun h1 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1'
      have : g = fN := by rw [hg_eq]; ext i; fin_cases i <;> simp [fN] <;> omega
      simp [this]
    · have h0 := congrFun h1 0; have h1' := congrFun h1 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1'
      have : g = fW := by rw [hg_eq]; ext i; fin_cases i <;> simp [fW] <;> omega
      simp [this]
    · have h0 := congrFun h1 0; have h1' := congrFun h1 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1'
      have : g = fE := by rw [hg_eq]; ext i; fin_cases i <;> simp [fE] <;> omega
      simp [this]
  have hcard_eq : ∀ S : Finset (Site 2), S ⊆ {fN, fS, fE, fW} →
      (S.card : ℤ) = (if fN ∈ S then 1 else 0) + (if fS ∈ S then 1 else 0) +
        (if fE ∈ S then 1 else 0) + (if fW ∈ S then 1 else 0) := by
    intro S hS
    have h1 : S = ({fN, fS, fE, fW} : Finset (Site 2)).filter (· ∈ S) := by
      ext x; simp only [Finset.mem_filter]; exact ⟨fun hx => ⟨hS hx, hx⟩, fun hx => hx.2⟩
    conv_lhs => rw [h1]
    rw [Finset.card_filter]
    push_cast
    rw [Finset.sum_insert (by simp [hNS, hNE, hNW]),
      Finset.sum_insert (by simp [hES.symm, hSW]),
      Finset.sum_insert (by simp [hEW]), Finset.sum_singleton]
    ring
  unfold outDegZ inDegZ
  rw [hcard_eq _ hout_sub, hcard_eq _ hin_sub]
  have houtN : (fN ∈ (dualBoxFinset n).filter (fun g => dartAdj c n f g)) ↔
      (c ![a, b + 1] = true ∧ c ![a + 1, b + 1] = false) := by
    simp only [Finset.mem_filter, hN_in, true_and, dartAdj, hf]
    constructor
    · rintro (⟨_, h1, h2⟩ | ⟨h, _, _⟩ | ⟨h, _, _, _, _⟩ | ⟨h, _, _, _, _⟩)
      · exact ⟨h1, h2⟩
      · exact absurd h hNS
      · exact absurd h hNE
      · exact absurd h hNW
    · exact fun h => Or.inl ⟨rfl, h.1, h.2⟩
  have houtS : (fS ∈ (dualBoxFinset n).filter (fun g => dartAdj c n f g)) ↔
      (c ![a + 1, b] = true ∧ c ![a, b] = false) := by
    simp only [Finset.mem_filter, hS_in, true_and, dartAdj, hf]
    constructor
    · rintro (⟨h, _, _⟩ | ⟨_, h1, h2⟩ | ⟨h, _, _, _, _⟩ | ⟨h, _, _, _, _⟩)
      · exact absurd h hNS.symm
      · exact ⟨h1, h2⟩
      · exact absurd h hES.symm
      · exact absurd h hSW
    · exact fun h => Or.inr (Or.inl ⟨rfl, h.1, h.2⟩)
  have houtE : (fE ∈ (dualBoxFinset n).filter (fun g => dartAdj c n f g)) ↔
      (c ![a + 1, b + 1] = true ∧ c ![a + 1, b] = false) := by
    simp only [Finset.mem_filter, dartAdj, hf, true_and, and_self_left]
    constructor
    · rintro ⟨_, ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, _, _, h1, h2⟩ | ⟨h, _, _, _, _⟩⟩
      · exact absurd h hNE.symm
      · exact absurd h hES
      · exact ⟨h1, h2⟩
      · exact absurd h hEW
    · rintro ⟨h1, h2⟩
      have ha_lt : a < n := by
        by_contra hge
        have ha_eq : a = n := by omega
        have hfalse := hR (b + 1) (by omega) (by omega)
        rw [ha_eq] at h1
        exact Bool.noConfusion (h1.symm.trans hfalse)
      have hEin : fE ∈ dualBoxFinset n := by rw [mem_dualBoxFinset]; simp [fE]; omega
      exact ⟨hEin, Or.inr (Or.inr (Or.inl ⟨rfl, hbot, htop, h1, h2⟩))⟩
  have houtW : (fW ∈ (dualBoxFinset n).filter (fun g => dartAdj c n f g)) ↔
      (c ![a, b] = true ∧ c ![a, b + 1] = false) := by
    simp only [Finset.mem_filter, dartAdj, hf, true_and, and_self_left]
    constructor
    · rintro ⟨_, ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _, _, _⟩ | ⟨_, _, _, h1, h2⟩⟩
      · exact absurd h hNW.symm
      · exact absurd h hSW.symm
      · exact absurd h hEW.symm
      · exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      have ha_pos : 0 < a := by
        by_contra hle
        have ha_eq : a = 0 := by omega
        have htrue := hL (b + 1) (by omega) (by omega)
        rw [ha_eq] at h2
        exact Bool.noConfusion (h2.symm.trans htrue)
      have hWin : fW ∈ dualBoxFinset n := by rw [mem_dualBoxFinset]; simp [fW]; omega
      exact ⟨hWin, Or.inr (Or.inr (Or.inr ⟨rfl, hbot, htop, h1, h2⟩))⟩
  have hinS : (fS ∈ (dualBoxFinset n).filter (fun g => dartAdj c n g f)) ↔
      (c ![a, b] = true ∧ c ![a + 1, b] = false) := by
    simp only [Finset.mem_filter, hS_in, true_and, dartAdj, hf]
    constructor
    · rintro (⟨_, h1, h2⟩ | ⟨h, _, _⟩ | ⟨h, _, _, _, _⟩ | ⟨h, _, _, _, _⟩)
      · simpa [fS] using And.intro h1 h2
      · exfalso; have := congrFun h 1; simp [fS] at this; omega
      · exfalso; have := congrFun h 0; simp [fS] at this; omega
      · exfalso; have := congrFun h 0; simp [fS] at this; omega
    · rintro ⟨h1, h2⟩
      refine Or.inl ⟨?_, by simpa [fS] using h1, by simpa [fS] using h2⟩
      rw [hf_eq]; ext i; fin_cases i <;> simp [fS]
  have hinN : (fN ∈ (dualBoxFinset n).filter (fun g => dartAdj c n g f)) ↔
      (c ![a + 1, b + 1] = true ∧ c ![a, b + 1] = false) := by
    simp only [Finset.mem_filter, hN_in, true_and, dartAdj, hf]
    constructor
    · rintro (⟨h, _, _⟩ | ⟨_, h1, h2⟩ | ⟨h, _, _, _, _⟩ | ⟨h, _, _, _, _⟩)
      · exfalso; have := congrFun h 1; simp [fN] at this; omega
      · simpa [fN] using And.intro h1 h2
      · exfalso; have := congrFun h 0; simp [fN] at this; omega
      · exfalso; have := congrFun h 0; simp [fN] at this; omega
    · rintro ⟨h1, h2⟩
      refine Or.inr (Or.inl ⟨?_, by simpa [fN] using h1, by simpa [fN] using h2⟩)
      rw [hf_eq]; ext i; fin_cases i <;> simp [fN]
  have hinW : (fW ∈ (dualBoxFinset n).filter (fun g => dartAdj c n g f)) ↔
      (c ![a, b + 1] = true ∧ c ![a, b] = false) := by
    simp only [Finset.mem_filter, dartAdj, hf, true_and, and_self_left]
    constructor
    · rintro ⟨_, ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, _, _, h1, h2⟩ | ⟨h, _, _, _, _⟩⟩
      · exfalso; have := congrFun h 0; simp [fW] at this; omega
      · exfalso; have := congrFun h 0; simp [fW] at this; omega
      · simpa [fW] using And.intro h1 h2
      · exfalso; have := congrFun h 0; simp [fW] at this; omega
    · rintro ⟨h1, h2⟩
      have ha_pos : 0 < a := by
        by_contra hle
        have ha_eq : a = 0 := by omega
        have htrue := hL b (by omega) (by omega)
        rw [ha_eq] at h2
        exact Bool.noConfusion (h2.symm.trans htrue)
      have hWin : fW ∈ dualBoxFinset n := by rw [mem_dualBoxFinset]; simp [fW]; omega
      refine ⟨hWin, Or.inr (Or.inr (Or.inl ⟨?_, ?_, ?_, ?_, ?_⟩))⟩
      · rw [hf_eq]; ext i; fin_cases i <;> simp [fW]
      · simpa [fW] using hbot
      · simpa [fW] using htop
      · simpa [fW] using h1
      · simpa [fW] using h2
  have hinE : (fE ∈ (dualBoxFinset n).filter (fun g => dartAdj c n g f)) ↔
      (c ![a + 1, b] = true ∧ c ![a + 1, b + 1] = false) := by
    simp only [Finset.mem_filter, dartAdj, hf, true_and, and_self_left]
    constructor
    · rintro ⟨_, ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _, _, _⟩ | ⟨_, _, _, h1, h2⟩⟩
      · exfalso; have := congrFun h 0; simp [fE] at this; omega
      · exfalso; have := congrFun h 0; simp [fE] at this; omega
      · exfalso; have := congrFun h 0; simp [fE] at this; omega
      · simpa [fE] using And.intro h1 h2
    · rintro ⟨h1, h2⟩
      have ha_lt : a < n := by
        by_contra hge
        have ha_eq : a = n := by omega
        have hfalse := hR b (by omega) (by omega)
        rw [ha_eq] at h1
        exact Bool.noConfusion (h1.symm.trans hfalse)
      have hEin : fE ∈ dualBoxFinset n := by rw [mem_dualBoxFinset]; simp [fE]; omega
      refine ⟨hEin, Or.inr (Or.inr (Or.inr ⟨?_, ?_, ?_, ?_, ?_⟩))⟩
      · rw [hf_eq]; ext i; fin_cases i <;> simp [fE]
      · simpa [fE] using hbot
      · simpa [fE] using htop
      · simpa [fE] using h1
      · simpa [fE] using h2
  simp only [houtN, houtS, houtE, houtW, hinN, hinS, hinE, hinW]
  have hbal := four_bool_balance (c ![a, b]) (c ![a + 1, b]) (c ![a + 1, b + 1]) (c ![a, b + 1])
  linarith

private lemma deg_balance_bot (c : Site 2 → Bool) (n : ℕ) (a : ℤ)
    (ha0 : 0 ≤ a) (han : a ≤ n) :
    outDegZ c n ![a, -1] - inDegZ c n ![a, -1] =
    (if c ![a, 0] = true then (1 : ℤ) else 0) - (if c ![a + 1, 0] = true then 1 else 0) := by
  classical
  have hf : (![a, -1] : Site 2) ∈ dualBoxFinset n := by rw [mem_dualBoxFinset]; simp; omega
  have hfN : (![a, 0] : Site 2) ∈ dualBoxFinset n := by rw [mem_dualBoxFinset]; simp; omega
  have hout_eq : (dualBoxFinset n).filter (fun g => dartAdj c n ![a, -1] g) =
      if c ![a, 0] = true ∧ c ![a + 1, 0] = false then {![a, 0]} else ∅ := by
    ext g
    simp only [Finset.mem_filter, dartAdj, hf, true_and, and_self_left]
    split_ifs with h
    · simp only [Finset.mem_singleton]
      constructor
      · rintro ⟨hg, ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨_, hy, _, _, _⟩ | ⟨_, hy, _, _, _⟩⟩
        · simp
        · rw [mem_dualBoxFinset] at hg; simp at hg
        · simp at hy
        · simp at hy
      · rintro rfl
        exact ⟨hfN, Or.inl ⟨by simp, by simpa using h.1, by simpa using h.2⟩⟩
    · simp only [Finset.notMem_empty, iff_false]
      rintro ⟨hg, ⟨rfl, h1, h2⟩ | ⟨rfl, _, _⟩ | ⟨_, hy, _, _, _⟩ | ⟨_, hy, _, _, _⟩⟩
      · exact h ⟨by simpa using h1, by simpa using h2⟩
      · rw [mem_dualBoxFinset] at hg; simp at hg
      · simp at hy
      · simp at hy
  have hin_eq : (dualBoxFinset n).filter (fun g => dartAdj c n g ![a, -1]) =
      if c ![a + 1, 0] = true ∧ c ![a, 0] = false then {![a, 0]} else ∅ := by
    ext g
    simp only [Finset.mem_filter, dartAdj, hf, true_and, and_self_left]
    split_ifs with h
    · simp only [Finset.mem_singleton]
      constructor
      · rintro ⟨hg, ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨h1, hy, _, _, _⟩ | ⟨h1, hy, _, _, _⟩⟩
        · have := congrFun h1 1; rw [mem_dualBoxFinset] at hg; simp at this hg; omega
        · have hx := congrFun h1 0; have hy := congrFun h1 1; simp at hx hy
          set gx := g 0; set gy := g 1
          rw [site2_eta g]; ext i; fin_cases i <;> simp <;> omega
        · have := congrFun h1 1; simp at this hy; omega
        · have := congrFun h1 1; simp at this hy; omega
      · rintro rfl
        exact ⟨hfN, Or.inr (Or.inl ⟨by simp, by simpa using h.1, by simpa using h.2⟩)⟩
    · simp only [Finset.notMem_empty, iff_false]
      rintro ⟨hg, ⟨h1, _, _⟩ | ⟨h1, h2, h3⟩ | ⟨h1, hy, _, _, _⟩ | ⟨h1, hy, _, _, _⟩⟩
      · have := congrFun h1 1; rw [mem_dualBoxFinset] at hg; simp at this hg; omega
      · have hx := congrFun h1 0; have hy := congrFun h1 1; simp at hx hy
        have hg0 : g 0 = a := hx.symm
        have hg1 : g 1 = 0 := by omega
        rw [hg0, hg1] at h2 h3
        exact h ⟨h2, h3⟩
      · have := congrFun h1 1; simp at this hy; omega
      · have := congrFun h1 1; simp at this hy; omega
  unfold outDegZ inDegZ
  rw [hout_eq, hin_eq]
  have h1 : (((if c ![a, 0] = true ∧ c ![a + 1, 0] = false then ({![a, 0]} : Finset (Site 2))
      else ∅).card : ℤ)) = if c ![a, 0] = true ∧ c ![a + 1, 0] = false then 1 else 0 := by
    split_ifs <;> simp
  have h2 : (((if c ![a + 1, 0] = true ∧ c ![a, 0] = false then ({![a, 0]} : Finset (Site 2))
      else ∅).card : ℤ)) = if c ![a + 1, 0] = true ∧ c ![a, 0] = false then 1 else 0 := by
    split_ifs <;> simp
  rw [h1, h2]
  exact bool_diff_balance (c ![a, 0]) (c ![a + 1, 0])

private theorem exists_dartPath_bottom_to_top (c : Site 2 → Bool) (n : ℕ)
    (hL : ∀ y : ℤ, 0 ≤ y → y ≤ n → c ![0, y] = true)
    (hR : ∀ y : ℤ, 0 ≤ y → y ≤ n → c ![(n : ℤ) + 1, y] = false) :
    ∃ a₀ a₁ : ℤ, 0 ≤ a₀ ∧ a₀ ≤ n ∧ 0 ≤ a₁ ∧ a₁ ≤ n ∧
      Relation.ReflTransGen (dartAdj c n) ![a₀, -1] ![a₁, n] := by
  classical
  let R : Finset (Site 2) := (dualBoxFinset n).filter (fun g =>
    ∃ a₀ : ℤ, 0 ≤ a₀ ∧ a₀ ≤ n ∧ Relation.ReflTransGen (dartAdj c n) ![a₀, -1] g)
  by_contra hno
  push Not at hno
  have hR_closed : ∀ f ∈ R, ∀ g ∈ dualBoxFinset n, dartAdj c n f g → g ∈ R := by
    intro f hf g hg hfg
    rw [Finset.mem_filter] at hf ⊢
    obtain ⟨a₀, ha0, han, hpath⟩ := hf.2
    exact ⟨hg, a₀, ha0, han, hpath.tail hfg⟩
  have hsum_le_zero : ∑ f ∈ R, (outDegZ c n f - inDegZ c n f) ≤ 0 := by
    have hout_eq :
        ∑ f ∈ R, outDegZ c n f =
        ∑ f ∈ R, ∑ g ∈ R, if dartAdj c n f g then (1 : ℤ) else 0 := by
      refine Finset.sum_congr rfl fun f hf => ?_
      unfold outDegZ
      have hfilt : (dualBoxFinset n).filter (fun g => dartAdj c n f g) =
          R.filter (fun g => dartAdj c n f g) := by
        ext g
        simp only [Finset.mem_filter]
        exact ⟨fun ⟨hg, hfg⟩ => ⟨hR_closed f hf g hg hfg, hfg⟩,
          fun ⟨hg, hfg⟩ => ⟨(Finset.mem_filter.mp hg).1, hfg⟩⟩
      rw [hfilt, Finset.card_filter]
      push_cast
      rfl
    have hin_ge :
        ∑ f ∈ R, ∑ g ∈ R, (if dartAdj c n g f then (1 : ℤ) else 0) ≤
        ∑ f ∈ R, inDegZ c n f := by
      refine Finset.sum_le_sum fun f _ => ?_
      unfold inDegZ
      rw [Finset.card_filter]
      push_cast
      have hsub : R ⊆ dualBoxFinset n := Finset.filter_subset _ _
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by split_ifs <;> norm_num)
    have hcomm :
        ∑ f ∈ R, ∑ g ∈ R, (if dartAdj c n f g then (1 : ℤ) else 0) =
        ∑ f ∈ R, ∑ g ∈ R, (if dartAdj c n g f then (1 : ℤ) else 0) :=
      Finset.sum_comm
    rw [Finset.sum_sub_distrib, hout_eq, hcomm]
    linarith
  let Vbot : Finset (Site 2) := (Finset.range (n + 1)).image (fun i : ℕ => ![(i : ℤ), -1])
  have hVbot_sub : Vbot ⊆ R := by
    intro f hf
    rw [Finset.mem_image] at hf
    rcases hf with ⟨i, hi, rfl⟩
    rw [Finset.mem_range] at hi
    rw [Finset.mem_filter]
    refine ⟨by rw [mem_dualBoxFinset]; simp; omega, (i : ℤ), by omega, by omega,
      Relation.ReflTransGen.refl⟩
  have hR_no_top : ∀ f ∈ R, f 1 < n := by
    intro f hf
    rw [Finset.mem_filter] at hf
    have hfm := mem_dualBoxFinset.mp hf.1
    by_contra hge
    have hf1 : f 1 = n := by omega
    obtain ⟨a₀, ha0, han, hpath⟩ := hf.2
    set a₁ : ℤ := f 0
    have hf_eq : f = ![a₁, (n : ℤ)] := by rw [site2_eta f, hf1]
    rw [hf_eq] at hpath
    exact hno a₀ a₁ ha0 han hfm.1 hfm.2.1 hpath
  have hint_zero : ∀ f ∈ R \ Vbot, outDegZ c n f - inDegZ c n f = 0 := by
    intro f hf
    rw [Finset.mem_sdiff] at hf
    have hfin : f ∈ dualBoxFinset n := (Finset.mem_filter.mp hf.1).1
    have hfm := mem_dualBoxFinset.mp hfin
    have hf_not_bot : f 1 ≠ -1 := by
      intro hneg
      apply hf.2
      rw [Finset.mem_image]
      set fx := f 0
      refine ⟨fx.toNat, ?_, ?_⟩
      · rw [Finset.mem_range]; omega
      · rw [site2_eta f, hneg]; ext i; fin_cases i <;> simp; omega
    exact deg_balance_interior c n hL hR hfin (by omega) (hR_no_top f hf.1)
  have hbot_sum : ∑ f ∈ Vbot, (outDegZ c n f - inDegZ c n f) = 1 := by
    have hinj : Set.InjOn (fun i : ℕ => (![(i : ℤ), -1] : Site 2)) (Finset.range (n + 1)) := by
      intro i _ j _ hij
      have := congrFun hij 0
      simpa only [Matrix.cons_val_zero, Nat.cast_inj] using this
    rw [Finset.sum_image hinj]
    have hrew :
        ∑ i ∈ Finset.range (n + 1), (outDegZ c n ![(i : ℤ), -1] - inDegZ c n ![(i : ℤ), -1]) =
        ∑ i ∈ Finset.range (n + 1),
          ((if c ![(i : ℤ), 0] = true then (1 : ℤ) else 0) -
           (if c ![((i + 1 : ℕ) : ℤ), 0] = true then 1 else 0)) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      simpa [Nat.cast_add, Nat.cast_one] using deg_balance_bot c n (i : ℤ) (by omega) (by omega)
    rw [hrew, Finset.sum_range_sub' (fun i : ℕ => if c ![(i : ℤ), 0] = true then (1 : ℤ) else 0)]
    have h0 : c ![(0 : ℤ), 0] = true := hL 0 le_rfl (by omega)
    have hn1 : c ![(n : ℤ) + 1, 0] = false := hR 0 le_rfl (by omega)
    simp [h0, hn1]
  have hsplit : ∑ f ∈ R, (outDegZ c n f - inDegZ c n f) = 1 := by
    rw [← Finset.sum_sdiff hVbot_sub, Finset.sum_eq_zero hint_zero, zero_add, hbot_sum]
  omega

/-- **Planar crossing duality (`→`):** if `[0, n + 1] × [0, n]` has no open primal left–right
crossing in `ω`, then `[0, n] × [-1, n]` has an open vertical crossing in `fci_faceDualConfig ω`. -/
theorem dualVerticalCrossing_of_not_horizontalCrossing
    (ω : ConfigSpace (Sym2 (Site 2))) (n : ℕ)
    (hnoH : ¬ StatMech.RSW.Box.HorizontalCrossing ω 0 (n + 1) 0 n) :
    StatMech.RSW.Box.VerticalCrossing (fci_faceDualConfig ω) 0 n (-1) n := by
  classical
  let boxP := StatMech.RSW.Box.rect 0 ((n : ℤ) + 1) 0 (n : ℤ)
  let c : Site 2 → Bool := fun v => decide (∃ h : v ∈ boxP,
    ∃ u : StatMech.RSW.Box.leftSide 0 ((n : ℤ) + 1) 0 (n : ℤ),
      ConnectedWithin 2 ω boxP ⟨u.1, u.2.1⟩ ⟨v, h⟩)
  have hL : ∀ y : ℤ, 0 ≤ y → y ≤ n → c ![0, y] = true := by
    intro y hy0 hyn
    have hv : (![0, y] : Site 2) ∈ boxP := by rw [mem_rect]; simp; omega
    have hside : (![0, y] : Site 2) ∈ StatMech.RSW.Box.leftSide 0 ((n : ℤ) + 1) 0 (n : ℤ) :=
      ⟨hv, by simp⟩
    simp only [c, decide_eq_true_eq]
    exact ⟨hv, ⟨![0, y], hside⟩, SimpleGraph.Reachable.refl _⟩
  have hR : ∀ y : ℤ, 0 ≤ y → y ≤ n → c ![(n : ℤ) + 1, y] = false := by
    intro y hy0 hyn
    simp only [c, decide_eq_false_iff_not]
    rintro ⟨hv, u, hconn⟩
    exact hnoH ⟨u, ⟨![(n : ℤ) + 1, y], hv, by simp⟩, hconn⟩
  obtain ⟨a₀, a₁, ha0, ha0n, ha1, ha1n, hpath⟩ := exists_dartPath_bottom_to_top c n hL hR
  have hbot : (![a₀, -1] : Site 2) ∈ StatMech.RSW.Box.bottomSide 0 (n : ℤ) (-1) (n : ℤ) :=
    ⟨by rw [mem_rect]; simp; omega, by simp⟩
  have htop : (![a₁, (n : ℤ)] : Site 2) ∈ StatMech.RSW.Box.topSide 0 (n : ℤ) (-1) (n : ℤ) :=
    ⟨by rw [mem_rect]; simp; omega, by simp⟩
  refine ⟨⟨![a₀, -1], hbot⟩, ⟨![a₁, (n : ℤ)], htop⟩, ?_⟩
  have hstep : ∀ f g : Site 2, dartAdj c n f g →
      ∃ (hf : f ∈ StatMech.RSW.Box.rect 0 (n : ℤ) (-1) (n : ℤ))
        (hg : g ∈ StatMech.RSW.Box.rect 0 (n : ℤ) (-1) (n : ℤ)),
        (openSubgraphInduce 2 (fci_faceDualConfig ω)
          (StatMech.RSW.Box.rect 0 (n : ℤ) (-1) (n : ℤ))).Adj ⟨f, hf⟩ ⟨g, hg⟩ := by
    intro f g hfg
    have hfm : f ∈ StatMech.RSW.Box.rect 0 (n : ℤ) (-1) (n : ℤ) := mem_dualBoxFinset.mp hfg.1
    have hgm : g ∈ StatMech.RSW.Box.rect 0 (n : ℤ) (-1) (n : ℤ) := mem_dualBoxFinset.mp hfg.2.1
    refine ⟨hfm, hgm, ?_⟩
    rw [openSubgraphInduce_adj, ← fci_faceOpenDual_eq_openSubgraph, fci_faceOpenDual_adj]
    refine ⟨dartAdj_latAdj hfg, ?_⟩
    obtain ⟨p, q, hpq, hpbox, hqbox, hcp, hcq⟩ := dartAdj_sharedEdge_diff hfg
    rw [hpq]
    by_contra hopen
    have htrue : ω s(p, q) = true := by cases h : ω s(p, q) <;> simp_all
    have hlat : (hypercubicLattice 2).Adj p q := by
      obtain ⟨p', q', hpq', hadj'⟩ := sharedPrimalEdge_isLatticeEdge (dartAdj_latAdj hfg)
      rw [hpq] at hpq'
      rw [Sym2.eq_iff] at hpq'
      rcases hpq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hadj'
      · exact hadj'.symm
    have hcp' : ∃ h : p ∈ boxP, ∃ u : StatMech.RSW.Box.leftSide 0 ((n : ℤ) + 1) 0 (n : ℤ),
        ConnectedWithin 2 ω boxP ⟨u.1, u.2.1⟩ ⟨p, h⟩ := by
      simpa only [c, decide_eq_true_eq] using hcp
    obtain ⟨_, u, hconn⟩ := hcp'
    have hqreach : ConnectedWithin 2 ω boxP ⟨u.1, u.2.1⟩ ⟨q, hqbox⟩ :=
      hconn.trans (SimpleGraph.Adj.reachable ⟨hlat, htrue⟩)
    have hcq_true : c q = true := by
      simp only [c, decide_eq_true_eq]
      exact ⟨hqbox, u, hqreach⟩
    exact Bool.noConfusion (hcq.symm.trans hcq_true)
  have hlift : ∀ {u v : Site 2} (hu : u ∈ StatMech.RSW.Box.rect 0 (n : ℤ) (-1) (n : ℤ))
      (hv : v ∈ StatMech.RSW.Box.rect 0 (n : ℤ) (-1) (n : ℤ)),
      Relation.ReflTransGen (dartAdj c n) u v →
      ConnectedWithin 2 (fci_faceDualConfig ω)
        (StatMech.RSW.Box.rect 0 (n : ℤ) (-1) (n : ℤ)) ⟨u, hu⟩ ⟨v, hv⟩ := by
    intro u v hu hv hr
    induction hr with
    | refl => exact SimpleGraph.Reachable.refl _
    | tail _ hstep' ih =>
      obtain ⟨hb, hc, hadj⟩ := hstep _ _ hstep'
      exact (ih hb).trans hadj.reachable
  exact hlift hbot.1 htop.1 hpath

end PlanarDualityEuler

/-! ## C. `ℤ/2ℤ` winding number of a closed primal walk -/

section WindingNumber

/-- Parity in `ZMod 2` of the occurrences of edge `e` in a walk's edge list. -/
noncomputable def edgeCountZ2 (l : List (Sym2 (Site 2))) (e : Sym2 (Site 2)) : ZMod 2 := by
  classical
  exact (l.count e : ZMod 2)

lemma edgeCountZ2_eq_zero_of_notMem {l : List (Sym2 (Site 2))} {e : Sym2 (Site 2)} (h : e ∉ l) :
    edgeCountZ2 l e = 0 := by
  classical
  unfold edgeCountZ2
  simp [List.count_eq_zero.mpr h]

lemma edgeCountZ2_eq_one_of_nodup_mem {l : List (Sym2 (Site 2))} {e : Sym2 (Site 2)}
    (hn : l.Nodup) (hm : e ∈ l) : edgeCountZ2 l e = 1 := by
  classical
  unfold edgeCountZ2
  simp only [List.Nodup.count hn, hm, ↓reduceIte, Nat.cast_one]

lemma edgeCountZ2_append (l₁ l₂ : List (Sym2 (Site 2))) (e : Sym2 (Site 2)) :
    edgeCountZ2 (l₁ ++ l₂) e = edgeCountZ2 l₁ e + edgeCountZ2 l₂ e := by
  classical
  unfold edgeCountZ2
  rw [List.count_append, Nat.cast_add]

private noncomputable def bdEdgeZ2 (U : Set (Site 2)) (e : Sym2 (Site 2)) : ZMod 2 := by
  classical
  exact if bdEdge U e then 1 else 0

/-- Indicator in `ZMod 2` that `e` is a horizontal primal edge strictly above face `f = (a, b)`:
`e = s(![a, y], ![a + 1, y])` with `b < y`. -/
noncomputable def windEdge (f : Site 2) (e : Sym2 (Site 2)) : ZMod 2 := by
  classical
  exact if ∃ y : ℤ, f 1 < y ∧ e = s(![f 0, y], ![f 0 + 1, y]) then 1 else 0

/-- The `ℤ/2ℤ` winding number of a primal lattice walk `w` around face `f`: parity of the number
of horizontal edges of `w` lying directly above `f`. -/
noncomputable def windWalk {u v : Site 2} (w : (hypercubicLattice 2).Walk u v) (f : Site 2) :
    ZMod 2 :=
  (w.edges.map (windEdge f)).sum

private lemma windEdge_north_add (a b : ℤ) (e : Sym2 (Site 2)) :
    windEdge ![a, b] e + windEdge ![a, b + 1] e =
      (by classical
          exact if e = sharedPrimalEdge ![a, b] ![a, b + 1] then (1 : ZMod 2) else 0) := by
  classical
  have hsh : sharedPrimalEdge ![a, b] ![a, b + 1] = s(![a, b + 1], ![a + 1, b + 1]) := by
    rw [sharedPrimalEdge_top]; rfl
  rw [hsh]
  unfold windEdge
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  by_cases he : e = s(![a, b + 1], ![a + 1, b + 1])
  · subst he
    have h1 : ∃ y : ℤ, b < y ∧ s(![a, b + 1], ![a + 1, b + 1]) = s(![a, y], ![a + 1, y]) :=
      ⟨b + 1, by omega, rfl⟩
    have h2 : ¬ ∃ y : ℤ, b + 1 < y ∧ s(![a, b + 1], ![a + 1, b + 1]) = s(![a, y], ![a + 1, y]) := by
      rintro ⟨y, hy, heq⟩
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h, _⟩ | ⟨h, _⟩
      · have := congrFun h 1; simp at this; omega
      · have := congrFun h 0; simp at this
    simp only [h1, h2, ↓reduceIte, add_zero]
  · have hiff : (∃ y : ℤ, b < y ∧ e = s(![a, y], ![a + 1, y])) ↔
        (∃ y : ℤ, b + 1 < y ∧ e = s(![a, y], ![a + 1, y])) := by
      constructor
      · rintro ⟨y, hy, rfl⟩
        refine ⟨y, ?_, rfl⟩
        by_contra hle
        have : y = b + 1 := by omega
        subst this
        exact he rfl
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y, by omega, rfl⟩
    by_cases h : ∃ y : ℤ, b + 1 < y ∧ e = s(![a, y], ![a + 1, y])
    · have h' : ∃ y : ℤ, b < y ∧ e = s(![a, y], ![a + 1, y]) := hiff.mpr h
      simp only [h, h', he, ↓reduceIte]
      decide
    · have h' : ¬ ∃ y : ℤ, b < y ∧ e = s(![a, y], ![a + 1, y]) := fun hx => h (hiff.mp hx)
      simp [h, h', he]

private lemma windEdge_east_horiz (a b x0 y0 : ℤ) :
    let U : Set (Site 2) := {v | v 0 = a + 1 ∧ b < v 1}
    windEdge ![a, b] s(![x0, y0], ![x0 + 1, y0]) +
      windEdge ![a + 1, b] s(![x0, y0], ![x0 + 1, y0]) +
      (by classical exact if s(![x0, y0], ![x0 + 1, y0]) =
          sharedPrimalEdge ![a, b] ![a + 1, b] then (1 : ZMod 2) else 0) =
    bdEdgeZ2 U s(![x0, y0], ![x0 + 1, y0]) := by
  classical
  intro U
  have hsh : sharedPrimalEdge ![a, b] ![a + 1, b] = s(![a + 1, b], ![a + 1, b + 1]) := by
    rw [sharedPrimalEdge_right]; rfl
  rw [hsh]
  have hnotV : s(![x0, y0], ![x0 + 1, y0]) ≠ s(![a + 1, b], ![a + 1, b + 1]) := by
    intro h; rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      (have := congrFun h1 0; have := congrFun h2 0; simp at *; omega)
  have hW1 : (∃ t : ℤ, b < t ∧ s(![x0, y0], ![x0 + 1, y0]) = s(![a, t], ![a + 1, t])) ↔
      (x0 = a ∧ b < y0) := by
    constructor
    · rintro ⟨t, ht, heq⟩; rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        (have := congrFun h1 0; have := congrFun h2 0; have := congrFun h1 1; simp at *; omega)
    · rintro ⟨rfl, hy⟩; exact ⟨y0, hy, rfl⟩
  have hW2 : (∃ t : ℤ, b < t ∧ s(![x0, y0], ![x0 + 1, y0]) = s(![a + 1, t], ![a + 1 + 1, t])) ↔
      (x0 = a + 1 ∧ b < y0) := by
    constructor
    · rintro ⟨t, ht, heq⟩; rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        (have := congrFun h1 0; have := congrFun h2 0; have := congrFun h1 1; simp at *; omega)
    · rintro ⟨rfl, hy⟩; exact ⟨y0, hy, rfl⟩
  have hbd : bdEdge U s(![x0, y0], ![x0 + 1, y0]) ↔
      (x0 = a ∧ b < y0) ∨ (x0 = a + 1 ∧ b < y0) := by
    rw [bdEdge_mk]; simp only [U, Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor
    · intro h
      by_cases hb : b < y0
      · by_cases hxa : x0 = a
        · exact Or.inl ⟨hxa, hb⟩
        · by_cases hxa1 : x0 = a + 1
          · exact Or.inr ⟨hxa1, hb⟩
          · exfalso
            have h1 : ¬ (x0 = a + 1 ∧ b < y0) := fun k => hxa1 k.1
            have h2 : ¬ (x0 + 1 = a + 1 ∧ b < y0) := fun k => hxa (by omega)
            exact h1 (h.mpr h2)
      · exfalso
        have h1 : ¬ (x0 = a + 1 ∧ b < y0) := fun k => hb k.2
        have h2 : ¬ (x0 + 1 = a + 1 ∧ b < y0) := fun k => hb k.2
        exact h1 (h.mpr h2)
    · rintro (⟨rfl, hb⟩ | ⟨rfl, hb⟩)
      · exact ⟨fun k => by omega, fun k => by exfalso; exact k ⟨rfl, hb⟩⟩
      · exact ⟨fun _ k => by omega, fun _ => ⟨rfl, hb⟩⟩
  unfold windEdge bdEdgeZ2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hW1, hW2, hnotV, ↓reduceIte, add_zero, hbd]
  by_cases h1 : x0 = a ∧ b < y0 <;> by_cases h2 : x0 = a + 1 ∧ b < y0
  · omega
  · simp only [eq_true h1, eq_false h2, or_false, ↓reduceIte, add_zero]
  · simp only [eq_false h1, eq_true h2, false_or, ↓reduceIte, zero_add]
  · simp only [eq_false h1, eq_false h2, or_self, ↓reduceIte, add_zero]

private lemma windEdge_east_vert (a b x0 y0 : ℤ) :
    let U : Set (Site 2) := {v | v 0 = a + 1 ∧ b < v 1}
    windEdge ![a, b] s(![x0, y0], ![x0, y0 + 1]) +
      windEdge ![a + 1, b] s(![x0, y0], ![x0, y0 + 1]) +
      (by classical exact if s(![x0, y0], ![x0, y0 + 1]) =
          sharedPrimalEdge ![a, b] ![a + 1, b] then (1 : ZMod 2) else 0) =
    bdEdgeZ2 U s(![x0, y0], ![x0, y0 + 1]) := by
  classical
  intro U
  have hsh : sharedPrimalEdge ![a, b] ![a + 1, b] = s(![a + 1, b], ![a + 1, b + 1]) := by
    rw [sharedPrimalEdge_right]; rfl
  rw [hsh]
  have hW1 : ¬ ∃ t : ℤ, b < t ∧ s(![x0, y0], ![x0, y0 + 1]) = s(![a, t], ![a + 1, t]) := by
    rintro ⟨t, _, heq⟩; rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      (have := congrFun h1 0; have := congrFun h2 0; simp at *; omega)
  have hW2 : ¬ ∃ t : ℤ, b < t ∧ s(![x0, y0], ![x0, y0 + 1]) = s(![a + 1, t], ![a + 1 + 1, t]) := by
    rintro ⟨t, _, heq⟩; rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      (have := congrFun h1 0; have := congrFun h2 0; simp at *; omega)
  have hV : s(![x0, y0], ![x0, y0 + 1]) = s(![a + 1, b], ![a + 1, b + 1]) ↔
      (x0 = a + 1 ∧ y0 = b) := by
    constructor
    · intro heq; rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        (have := congrFun h1 0; have := congrFun h1 1; have := congrFun h2 1; simp at *; omega)
    · rintro ⟨rfl, rfl⟩; rfl
  have hbd : bdEdge U s(![x0, y0], ![x0, y0 + 1]) ↔ (x0 = a + 1 ∧ y0 = b) := by
    rw [bdEdge_mk]; simp only [U, Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor
    · intro h
      by_cases hx0 : x0 = a + 1
      · by_cases hy0 : y0 = b
        · exact ⟨hx0, hy0⟩
        · exfalso
          have hiff : b < y0 ↔ b < y0 + 1 := by omega
          by_cases hb : b < y0
          · exact h.mp ⟨hx0, hb⟩ ⟨hx0, hiff.mp hb⟩
          · exact hb (h.mpr (fun k => hb (hiff.mpr k.2))).2
      · exfalso
        exact hx0 (h.mpr (fun k => hx0 k.1)).1
    · rintro ⟨rfl, rfl⟩
      exact ⟨fun k => by omega, fun k => by exfalso; exact k ⟨rfl, by omega⟩⟩
  unfold windEdge bdEdgeZ2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hW1, hW2, ↓reduceIte, zero_add, hV, hbd]

private lemma windEdge_east_add (a b : ℤ) {x y : Site 2} (hadj : (hypercubicLattice 2).Adj x y) :
    let U : Set (Site 2) := {v | v 0 = a + 1 ∧ b < v 1}
    windEdge ![a, b] s(x, y) + windEdge ![a + 1, b] s(x, y) +
      (by classical
          exact if s(x, y) = sharedPrimalEdge ![a, b] ![a + 1, b] then (1 : ZMod 2) else 0) =
    bdEdgeZ2 U s(x, y) := by
  have hstep :
      (x 1 = y 1 ∧ (y 0 = x 0 + 1 ∨ x 0 = y 0 + 1)) ∨
      (x 0 = y 0 ∧ (y 1 = x 1 + 1 ∨ x 1 = y 1 + 1)) := by
    rw [hypercubicLattice_adj, Fin.sum_univ_two] at hadj
    omega
  set x0 := x 0; set x1 := x 1; set y0 := y 0; set y1 := y 1
  have hx_eta : x = ![x0, x1] := site2_eta x
  have hy_eta : y = ![y0, y1] := site2_eta y
  rcases hstep with ⟨hy, hx | hx⟩ | ⟨hx, hy | hy⟩
  · have hxy : s(x, y) = s(![x0, x1], ![x0 + 1, x1]) := by rw [hx_eta, hy_eta, hx, ← hy]
    rw [hxy]; exact windEdge_east_horiz a b x0 x1
  · have hxy : s(x, y) = s(![y0, y1], ![y0 + 1, y1]) := by
      rw [Sym2.eq_swap, hx_eta, hy_eta, hx, hy]
    rw [hxy]; exact windEdge_east_horiz a b y0 y1
  · have hxy : s(x, y) = s(![x0, x1], ![x0, x1 + 1]) := by rw [hx_eta, hy_eta, ← hx, hy]
    rw [hxy]; exact windEdge_east_vert a b x0 x1
  · have hxy : s(x, y) = s(![y0, y1], ![y0, y1 + 1]) := by
      rw [Sym2.eq_swap, hx_eta, hy_eta, hx, hy]
    rw [hxy]; exact windEdge_east_vert a b y0 y1

private lemma list_sum_ite_eq_edgeCountZ2 (l : List (Sym2 (Site 2))) (a : Sym2 (Site 2)) :
    (l.map (fun x => by classical exact if x = a then (1 : ZMod 2) else 0)).sum =
      edgeCountZ2 l a := by
  classical
  unfold edgeCountZ2
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.count_cons, ih]
    by_cases h : x = a
    · subst h; simp [add_comm]
    · simp [h, beq_iff_eq]

private lemma list_sum_bdEdgeZ2_eq_crossCount {u v : Site 2}
    (w : (hypercubicLattice 2).Walk u v) (U : Set (Site 2)) :
    (w.edges.map (bdEdgeZ2 U)).sum = (crossCount U w : ZMod 2) := by
  classical
  induction w with
  | nil => simp [crossCount]
  | @cons a b c hab p ih =>
    rw [SimpleGraph.Walk.edges_cons, List.map_cons, List.sum_cons, ih, crossCount_cons]
    unfold bdEdgeZ2
    by_cases h : bdEdge U s(a, b) <;> simp [h]

private lemma list_map_add_sum {α : Type*} (l : List α) (f g : α → ZMod 2) :
    (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

/-- **Adjacent-face coboundary identity for `windWalk`:** for any closed walk `w` on `ℤ²` and any
pair of adjacent faces `f, g`, `windWalk w f + windWalk w g` equals the number of times `w`
traverses `sharedPrimalEdge f g` modulo `2`. -/
theorem windWalk_adj {u : Site 2} (w : (hypercubicLattice 2).Walk u u)
    {f g : Site 2} (hadj : (hypercubicLattice 2).Adj f g) :
    windWalk w f + windWalk w g = edgeCountZ2 w.edges (sharedPrimalEdge f g) := by
  have hstep :
      (f 0 = g 0 ∧ (g 1 = f 1 + 1 ∨ f 1 = g 1 + 1)) ∨
      (f 1 = g 1 ∧ (g 0 = f 0 + 1 ∨ f 0 = g 0 + 1)) := by
    rw [hypercubicLattice_adj, Fin.sum_univ_two] at hadj
    omega
  have hnorth : ∀ (a b : ℤ),
      windWalk w ![a, b] + windWalk w ![a, b + 1] =
        edgeCountZ2 w.edges (sharedPrimalEdge ![a, b] ![a, b + 1]) := by
    intro a b
    unfold windWalk
    rw [← list_map_add_sum]
    have hcongr : w.edges.map (fun e => windEdge ![a, b] e + windEdge ![a, b + 1] e) =
        w.edges.map (fun e => by
          classical exact if e = sharedPrimalEdge ![a, b] ![a, b + 1] then (1 : ZMod 2) else 0) :=
      List.map_congr_left fun e _ => windEdge_north_add a b e
    rw [hcongr, list_sum_ite_eq_edgeCountZ2]
  have heast : ∀ (a b : ℤ),
      windWalk w ![a, b] + windWalk w ![a + 1, b] =
        edgeCountZ2 w.edges (sharedPrimalEdge ![a, b] ![a + 1, b]) := by
    intro a b
    let U : Set (Site 2) := {v | v 0 = a + 1 ∧ b < v 1}
    have hcongr :
        w.edges.map (fun e => windEdge ![a, b] e + windEdge ![a + 1, b] e +
          (by classical
              exact if e = sharedPrimalEdge ![a, b] ![a + 1, b] then (1 : ZMod 2) else 0)) =
        w.edges.map (bdEdgeZ2 U) := by
      refine List.map_congr_left fun e he => ?_
      induction e using Sym2.inductionOn with
      | _ x y =>
        exact windEdge_east_add a b (w.adj_of_mem_edges he)
    have hsum_eq := congrArg List.sum hcongr
    rw [list_map_add_sum, list_map_add_sum, list_sum_ite_eq_edgeCountZ2,
      list_sum_bdEdgeZ2_eq_crossCount] at hsum_eq
    have heven : Even (crossCount U w) := crossCount_even_of_loop U w
    have hzero : (crossCount U w : ZMod 2) = 0 := by
      rcases heven with ⟨k, hk⟩
      rw [hk, ← two_mul, Nat.cast_mul, Nat.cast_ofNat]
      have h2 : (2 : ZMod 2) = 0 := by decide
      rw [h2, zero_mul]
    rw [hzero] at hsum_eq
    change windWalk w ![a, b] + windWalk w ![a + 1, b] +
      edgeCountZ2 w.edges (sharedPrimalEdge ![a, b] ![a + 1, b]) = 0 at hsum_eq
    have hadd_self : ∀ z : ZMod 2, z + z = 0 := by decide
    have := congrArg (· + edgeCountZ2 w.edges (sharedPrimalEdge ![a, b] ![a + 1, b])) hsum_eq
    simpa [add_assoc, hadd_self] using this
  set f0 := f 0; set f1 := f 1; set g0 := g 0; set g1 := g 1
  have hf_eta : f = ![f0, f1] := site2_eta f
  have hg_eta : g = ![g0, g1] := site2_eta g
  rcases hstep with ⟨h0, h1 | h1⟩ | ⟨h1, h0 | h0⟩
  · have hg : g = ![f0, f1 + 1] := by rw [hg_eta, ← h0, h1]
    rw [hf_eta, hg]; exact hnorth f0 f1
  · have hf : f = ![g0, g1 + 1] := by rw [hf_eta, h0, h1]
    rw [add_comm, sharedPrimalEdge_comm_of_adj hadj, hf, hg_eta]; exact hnorth g0 g1
  · have hg : g = ![f0 + 1, f1] := by rw [hg_eta, h0, ← h1]
    rw [hf_eta, hg]; exact heast f0 f1
  · have hf : f = ![g0 + 1, g1] := by rw [hf_eta, h0, h1]
    rw [add_comm, sharedPrimalEdge_comm_of_adj hadj, hf, hg_eta]; exact heast g0 g1

/-- Along any dual walk that never crosses an edge of a closed primal walk `w`, the `ℤ/2ℤ` winding
number `windWalk w` is constant. -/
theorem windWalk_eq_of_avoiding_dualWalk {u : Site 2} (w : (hypercubicLattice 2).Walk u u)
    {f g : Site 2} (D : (hypercubicLattice 2).Walk f g)
    (havoid : ∀ {a b : Site 2}, s(a, b) ∈ D.edges → sharedPrimalEdge a b ∉ w.edges) :
    windWalk w f = windWalk w g := by
  induction D with
  | nil => rfl
  | @cons a b c hab q ih =>
    have hnot : sharedPrimalEdge a b ∉ w.edges := havoid (by simp)
    have hadj := windWalk_adj w hab
    rw [edgeCountZ2_eq_zero_of_notMem hnot] at hadj
    have heq_ab : windWalk w a = windWalk w b := by
      have hself : ∀ z : ZMod 2, z + z = 0 := by decide
      have := congrArg (· + windWalk w b) hadj
      simpa [add_assoc, hself] using this
    exact heq_ab.trans (ih (fun h => havoid (by simp [h])))

/-- If a closed primal walk `w` has all vertices inside `box 2 R`, then `windWalk w f = 0` for
every face `f ∉ box 2 R`. -/
theorem windWalk_eq_zero_of_not_mem_box {u : Site 2} (w : (hypercubicLattice 2).Walk u u)
    {R : ℕ} (hsupp : ∀ v ∈ w.support, v ∈ box 2 R) {f : Site 2} (hf : f ∉ box 2 R) :
    windWalk w f = 0 := by
  classical
  have hout : (R : ℤ) < f 0 ∨ f 0 < -(R : ℤ) ∨ (R : ℤ) < f 1 ∨ f 1 < -(R : ℤ) := by
    by_contra h
    push Not at h
    apply hf
    intro i; fin_cases i
    · change (f 0).natAbs ≤ R; omega
    · change (f 1).natAbs ≤ R; omega
  have hvert_bounds : ∀ e ∈ w.edges, ∀ v ∈ e,
      -(R : ℤ) ≤ v 0 ∧ v 0 ≤ R ∧ -(R : ℤ) ≤ v 1 ∧ v 1 ≤ R := by
    intro e he v hv
    have hvb := hsupp v (w.mem_support_of_mem_edges he hv)
    have h0 : (v 0).natAbs ≤ R := hvb 0
    have h1 : (v 1).natAbs ≤ R := hvb 1
    omega
  rcases hout with hxhi | hxlo | hyhi | hylo
  · unfold windWalk
    refine List.sum_eq_zero fun z hz => ?_
    rw [List.mem_map] at hz; rcases hz with ⟨e, he, rfl⟩
    unfold windEdge
    split_ifs with h
    · exfalso
      rcases h with ⟨y, _, rfl⟩
      have := hvert_bounds _ he ![f 0, y] (Sym2.mem_mk_left _ _)
      simp at this; omega
    · rfl
  · unfold windWalk
    refine List.sum_eq_zero fun z hz => ?_
    rw [List.mem_map] at hz; rcases hz with ⟨e, he, rfl⟩
    unfold windEdge
    split_ifs with h
    · exfalso
      rcases h with ⟨y, _, rfl⟩
      have := hvert_bounds _ he ![f 0, y] (Sym2.mem_mk_left _ _)
      simp at this; omega
    · rfl
  · unfold windWalk
    refine List.sum_eq_zero fun z hz => ?_
    rw [List.mem_map] at hz; rcases hz with ⟨e, he, rfl⟩
    unfold windEdge
    split_ifs with h
    · exfalso
      rcases h with ⟨y, hy, rfl⟩
      have := hvert_bounds _ he ![f 0, y] (Sym2.mem_mk_left _ _)
      simp at this; omega
    · rfl
  · let H : Set (Site 2) := {v | v 0 ≤ f 0}
    have hcongr : w.edges.map (windEdge f) = w.edges.map (bdEdgeZ2 H) := by
      refine List.map_congr_left fun e he => ?_
      induction e using Sym2.inductionOn with
      | _ x y =>
        have hadj := w.adj_of_mem_edges he
        have hbx := hvert_bounds _ he x (Sym2.mem_mk_left _ _)
        have hby := hvert_bounds _ he y (Sym2.mem_mk_right _ _)
        have hstep :
            (x 1 = y 1 ∧ (y 0 = x 0 + 1 ∨ x 0 = y 0 + 1)) ∨
            (x 0 = y 0 ∧ (y 1 = x 1 + 1 ∨ x 1 = y 1 + 1)) := by
          rw [hypercubicLattice_adj, Fin.sum_univ_two] at hadj; omega
        set x0 := x 0; set x1 := x 1; set y0 := y 0; set y1 := y 1
        have hx_eta : x = ![x0, x1] := site2_eta x
        have hy_eta : y = ![y0, y1] := site2_eta y
        unfold windEdge bdEdgeZ2
        have hiff : (∃ t : ℤ, f 1 < t ∧ s(x, y) = s(![f 0, t], ![f 0 + 1, t])) ↔
            bdEdge H s(x, y) := by
          rw [bdEdge_mk]; simp only [H, Set.mem_ofPred_eq]
          rcases hstep with ⟨hy1, hx0 | hx0⟩ | ⟨hx0, _⟩
          · constructor
            · rintro ⟨t, _, heq⟩; rw [Sym2.eq_iff] at heq
              rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
                (have := congrFun h1 0; have := congrFun h2 0; simp at *; omega)
            · intro hbd
              have hfx : x0 = f 0 := by
                by_contra hne
                by_cases hle : x0 ≤ f 0
                · exact hbd.mp hle (by omega)
                · exact hle (hbd.mpr (by omega))
              refine ⟨x1, by omega, ?_⟩
              rw [hx_eta, hy_eta, hx0, ← hy1, hfx]
          · constructor
            · rintro ⟨t, _, heq⟩; rw [Sym2.eq_iff] at heq
              rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
                (have := congrFun h1 0; have := congrFun h2 0; simp at *; omega)
            · intro hbd
              have hfy : y0 = f 0 := by
                by_contra hne
                by_cases hle : y0 ≤ f 0
                · exact hbd.mp (by omega) hle
                · have := hbd.mpr hle; omega
              refine ⟨y1, by omega, ?_⟩
              rw [Sym2.eq_swap, hx_eta, hy_eta, hx0, hy1, hfy]
          · constructor
            · rintro ⟨t, _, heq⟩; rw [Sym2.eq_iff] at heq
              rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
                (have := congrFun h1 0; have := congrFun h2 0; simp at *; omega)
            · intro hbd; exfalso
              by_cases hle : x0 ≤ f 0
              · exact hbd.mp hle (by omega)
              · exact hle (hbd.mpr (by omega))
        exact if_congr hiff rfl rfl
    unfold windWalk
    rw [hcongr, list_sum_bdEdgeZ2_eq_crossCount]
    rcases crossCount_even_of_loop H w with ⟨k, hk⟩
    rw [hk, ← two_mul, Nat.cast_mul, Nat.cast_ofNat]
    have h2 : (2 : ZMod 2) = 0 := by decide
    rw [h2, zero_mul]

/-- **Planar crossing duality (`←`):** a primal horizontal crossing of `[0, n + 1] × [0, n]` and
a face-open dual vertical crossing of `[0, n] × [-1, n]` cannot coexist. -/
theorem not_dualVerticalCrossing_of_horizontalCrossing
    (ω : ConfigSpace (Sym2 (Site 2))) (n : ℕ)
    (hH : StatMech.RSW.Box.HorizontalCrossing ω 0 (n + 1) 0 n)
    (hV : StatMech.RSW.Box.VerticalCrossing (fci_faceDualConfig ω) 0 n (-1) n) :
    False := by
  classical
  obtain ⟨u, v, ⟨p⟩⟩ := hH
  obtain ⟨f₀, f₁, ⟨D⟩⟩ := hV
  let homP : openSubgraphInduce 2 ω (StatMech.RSW.Box.rect 0 ((n : ℤ) + 1) 0 (n : ℤ)) →g
      hypercubicLattice 2 := ⟨Subtype.val, fun h => h.1⟩
  let homD : openSubgraphInduce 2 (fci_faceDualConfig ω)
      (StatMech.RSW.Box.rect 0 (n : ℤ) (-1) (n : ℤ)) →g
      hypercubicLattice 2 := ⟨Subtype.val, fun h => h.1⟩
  let pL : (hypercubicLattice 2).Walk u.1 v.1 := p.map homP
  let DL : (hypercubicLattice 2).Walk f₀.1 f₁.1 := D.map homD
  have hu0 : u.1 0 = 0 := u.2.2
  have hu_rect := u.2.1; rw [mem_rect] at hu_rect
  have hv0 : v.1 0 = (n : ℤ) + 1 := v.2.2
  have hv_rect := v.2.1; rw [mem_rect] at hv_rect
  set uy : ℤ := u.1 1
  set vy : ℤ := v.1 1
  have hu_eta : u.1 = ![0, uy] := by rw [site2_eta u.1, hu0]
  have hv_eta : v.1 = ![(n : ℤ) + 1, vy] := by rw [site2_eta v.1, hv0]
  let Q1 := horizWalk ((n : ℤ) + 1) ((n : ℤ) + 2) vy
  let Q2 := vertWalk ((n : ℤ) + 2) vy (-2)
  let Q3 := horizWalk ((n : ℤ) + 2) (-1) (-2)
  let Q4 := vertWalk (-1) (-2) uy
  let Q5 := horizWalk (-1) 0 uy
  let Q : (hypercubicLattice 2).Walk v.1 u.1 :=
    (((Q1.append Q2).append Q3).append (Q4.append Q5)).copy hv_eta.symm hu_eta.symm
  let C : (hypercubicLattice 2).Walk u.1 u.1 := pL.append Q
  have hpL_open : ∀ e ∈ pL.edges, ω e = true := by
    intro e he
    rw [SimpleGraph.Walk.edges_map, List.mem_map] at he
    rcases he with ⟨e', he', rfl⟩
    induction e' using Sym2.inductionOn with
    | _ x y => exact (p.adj_of_mem_edges he').2
  have hpL_rect : ∀ w ∈ pL.support, w ∈ StatMech.RSW.Box.rect 0 ((n : ℤ) + 1) 0 (n : ℤ) := by
    intro w hw
    rw [SimpleGraph.Walk.support_map, List.mem_map] at hw
    rcases hw with ⟨x, _, rfl⟩
    exact x.2
  have hDL_rect : ∀ a b : Site 2, s(a, b) ∈ DL.edges →
      a ∈ StatMech.RSW.Box.rect 0 (n : ℤ) (-1) (n : ℤ) ∧
      b ∈ StatMech.RSW.Box.rect 0 (n : ℤ) (-1) (n : ℤ) ∧
      (hypercubicLattice 2).Adj a b ∧ ω (sharedPrimalEdge a b) = false := by
    intro a b hab
    rw [SimpleGraph.Walk.edges_map, List.mem_map] at hab
    rcases hab with ⟨e', he', heq⟩
    induction e' using Sym2.inductionOn with
    | _ x y =>
      have hadj := D.adj_of_mem_edges he'
      rw [openSubgraphInduce_adj, ← fci_faceOpenDual_eq_openSubgraph, fci_faceOpenDual_adj] at hadj
      change s(x.1, y.1) = s(a, b) at heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨x.2, y.2, hadj.1, hadj.2⟩
      · exact ⟨y.2, x.2, hadj.1.symm, by rw [← sharedPrimalEdge_comm_of_adj hadj.1]; exact hadj.2⟩
  have havoid : ∀ {a b : Site 2}, s(a, b) ∈ DL.edges → sharedPrimalEdge a b ∉ C.edges := by
    intro a b hab hmem
    obtain ⟨ha, hb, hadj, hclosed⟩ := hDL_rect a b hab
    rw [SimpleGraph.Walk.edges_append, List.mem_append] at hmem
    rcases hmem with hp | hq
    · exact Bool.noConfusion (hclosed.symm.trans (hpL_open _ hp))
    · have hsh_bounds : ∃ p₁ p₂ : Site 2, sharedPrimalEdge a b = s(p₁, p₂) ∧
          0 ≤ p₁ 0 ∧ p₁ 0 ≤ (n : ℤ) + 1 ∧ -1 ≤ p₁ 1 ∧ p₁ 1 ≤ (n : ℤ) + 1 ∧
          0 ≤ p₂ 0 ∧ p₂ 0 ≤ (n : ℤ) + 1 ∧ -1 ≤ p₂ 1 ∧ p₂ 1 ≤ (n : ℤ) + 1 := by
        rw [mem_rect] at ha hb
        unfold sharedPrimalEdge
        split_ifs
        · refine ⟨![a 0, max (a 1) (b 1)], ![a 0 + 1, max (a 1) (b 1)], rfl, ?_⟩
          simp; omega
        · refine ⟨![max (a 0) (b 0), a 1], ![max (a 0) (b 0), a 1 + 1], rfl, ?_⟩
          simp; omega
      obtain ⟨p₁, p₂, hsp, hp1⟩ := hsh_bounds
      rw [hsp] at hq
      simp only [Q, SimpleGraph.Walk.edges_copy, SimpleGraph.Walk.edges_append, List.mem_append,
        Q1, Q2, Q3, Q4, Q5, mem_horizWalk_edges_iff, mem_vertWalk_edges_iff] at hq
      rcases hq with (((⟨t, ht1, ht2, heq⟩ | ⟨t, ht1, ht2, heq⟩) | ⟨t, ht1, ht2, heq⟩) |
        (⟨t, ht1, ht2, heq⟩ | ⟨t, ht1, ht2, heq⟩)) <;>
        (rw [Sym2.eq_iff] at heq; rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          (have := congrFun h1 0; have := congrFun h2 0; have := congrFun h1 1;
           have := congrFun h2 1; simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at *;
           omega))
  have hwind_eq : windWalk C f₀.1 = windWalk C f₁.1 := windWalk_eq_of_avoiding_dualWalk C DL havoid
  have hC_y_le : ∀ e ∈ C.edges, ∀ w ∈ e, w 1 ≤ (n : ℤ) := by
    intro e he w hw
    rw [SimpleGraph.Walk.edges_append, List.mem_append] at he
    rcases he with hp | hq
    · have := hpL_rect w (pL.mem_support_of_mem_edges hp hw)
      rw [mem_rect] at this; exact this.2.2.2
    · simp only [Q, SimpleGraph.Walk.edges_copy, SimpleGraph.Walk.edges_append, List.mem_append,
        Q1, Q2, Q3, Q4, Q5, mem_horizWalk_edges_iff, mem_vertWalk_edges_iff] at hq
      rcases hq with (((⟨t, ht1, ht2, rfl⟩ | ⟨t, ht1, ht2, rfl⟩) | ⟨t, ht1, ht2, rfl⟩) |
        (⟨t, ht1, ht2, rfl⟩ | ⟨t, ht1, ht2, rfl⟩)) <;>
        (rw [Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> simp <;> omega)
  have hwind_top : windWalk C f₁.1 = 0 := by
    unfold windWalk
    refine List.sum_eq_zero fun z hz => ?_
    rw [List.mem_map] at hz; rcases hz with ⟨e, he, rfl⟩
    unfold windEdge
    split_ifs with h
    · exfalso
      rcases h with ⟨y, hy, rfl⟩
      have := hC_y_le _ he ![f₁.1 0, y] (Sym2.mem_mk_left _ _)
      have hf1 : f₁.1 1 = n := f₁.2.2
      simp at this; omega
    · rfl
  have hsupp_edge : ∀ {a b : Site 2} (t : (hypercubicLattice 2).Walk a b) (m : Site 2),
      m ∈ t.support → m = b ∨ ∃ e ∈ t.edges, m ∈ e := by
    intro a b t
    induction t with
    | nil => intro m hm; exact Or.inl (by simpa using hm)
    | @cons p' q' s' hpq rest ihr =>
      intro m hm
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hm
      rcases hm with rfl | hrest
      · exact Or.inr ⟨s(m, q'), by simp, Sym2.mem_mk_left _ _⟩
      · rcases ihr m hrest with rfl | ⟨e, he, hme⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨e, by simp [he], hme⟩
  have hC_box : ∀ w ∈ C.support, w ∈ box 2 (n + 2) := by
    intro w hw
    rw [SimpleGraph.Walk.support_append, List.mem_append] at hw
    rcases hw with hp | hq
    · have := hpL_rect w hp; rw [mem_rect] at this
      intro i; fin_cases i
      · change (w 0).natAbs ≤ n + 2; omega
      · change (w 1).natAbs ≤ n + 2; omega
    · rcases hsupp_edge Q w (List.mem_of_mem_tail hq) with rfl | ⟨e, he, hwe⟩
      · intro i; fin_cases i
        · change (u.1 0).natAbs ≤ n + 2; omega
        · change (u.1 1).natAbs ≤ n + 2; omega
      · simp only [Q, SimpleGraph.Walk.edges_copy, SimpleGraph.Walk.edges_append, List.mem_append,
          Q1, Q2, Q3, Q4, Q5, mem_horizWalk_edges_iff, mem_vertWalk_edges_iff] at he
        rcases he with (((⟨t, ht1, ht2, rfl⟩ | ⟨t, ht1, ht2, rfl⟩) | ⟨t, ht1, ht2, rfl⟩) |
          (⟨t, ht1, ht2, rfl⟩ | ⟨t, ht1, ht2, rfl⟩)) <;>
          (rw [Sym2.mem_iff] at hwe; rcases hwe with rfl | rfl <;>
            (intro i; fin_cases i <;> simp <;> omega))
  have hf0_rect := f₀.2.1; rw [mem_rect] at hf0_rect
  have hf0_y : f₀.1 1 = -1 := f₀.2.2
  set a₀ : ℤ := f₀.1 0
  have hf0_eq : f₀.1 = ![a₀, -1] := by rw [site2_eta f₀.1, hf0_y]
  have hbelow_out : (![a₀, -((n : ℤ) + 3)] : Site 2) ∉ box 2 (n + 2) := by
    intro h; have h1 : (-((n : ℤ) + 3)).natAbs ≤ n + 2 := h 1; omega
  have hwind_below : windWalk C ![a₀, -((n : ℤ) + 3)] = 0 :=
    windWalk_eq_zero_of_not_mem_box C hC_box hbelow_out
  have hwalk_low : windWalk C ![a₀, -3] = 0 := by
    rw [← hwind_below]
    symm
    refine windWalk_eq_of_avoiding_dualWalk C (vertWalk a₀ (-((n : ℤ) + 3)) (-3)) ?_
    intro x y hxy hmem
    rw [mem_vertWalk_edges_iff] at hxy
    rcases hxy with ⟨t, ht1, ht2, heq⟩
    have hsh : sharedPrimalEdge x y = s(![a₀, t + 1], ![a₀ + 1, t + 1]) := by
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [sharedPrimalEdge_top]; rfl
      · rw [sharedPrimalEdge_comm_of_adj (latAdj_stepUp a₀ t).symm, sharedPrimalEdge_top]; rfl
    rw [hsh, SimpleGraph.Walk.edges_append, List.mem_append] at hmem
    rcases hmem with hp | hq
    · have := hpL_rect ![a₀, t + 1] (pL.mem_support_of_mem_edges hp (Sym2.mem_mk_left _ _))
      rw [mem_rect] at this; simp at this; omega
    · simp only [Q, SimpleGraph.Walk.edges_copy, SimpleGraph.Walk.edges_append, List.mem_append,
        Q1, Q2, Q3, Q4, Q5, mem_horizWalk_edges_iff, mem_vertWalk_edges_iff] at hq
      rcases hq with (((⟨s, hs1, hs2, heq'⟩ | ⟨s, hs1, hs2, heq'⟩) | ⟨s, hs1, hs2, heq'⟩) |
        (⟨s, hs1, hs2, heq'⟩ | ⟨s, hs1, hs2, heq'⟩)) <;>
        (rw [Sym2.eq_iff] at heq'; rcases heq' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          (have := congrFun h1 1; have := congrFun h2 1;
           simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at *; omega))
  have hadj1 := windWalk_adj C (latAdj_stepUp a₀ (-3))
  have hadj2 := windWalk_adj C (latAdj_stepUp a₀ (-2))
  have hsh1 : sharedPrimalEdge ![a₀, -3] ![a₀, -3 + 1] = s(![a₀, -2], ![a₀ + 1, -2]) := by
    rw [sharedPrimalEdge_top]; simp [faceCorner01, faceCorner11]
  have hsh2 : sharedPrimalEdge ![a₀, -2] ![a₀, -2 + 1] = s(![a₀, -1], ![a₀ + 1, -1]) := by
    rw [sharedPrimalEdge_top]; simp [faceCorner01, faceCorner11]
  have hcnt1 : edgeCountZ2 C.edges s(![a₀, -2], ![a₀ + 1, -2]) = 1 := by
    have hnot_p : s(![a₀, -2], ![a₀ + 1, -2]) ∉ pL.edges := fun h => by
      have := hpL_rect ![a₀, -2] (pL.mem_support_of_mem_edges h (Sym2.mem_mk_left _ _))
      rw [mem_rect] at this; simp at this
    have hnot_1 : s(![a₀, -2], ![a₀ + 1, -2]) ∉ Q1.edges := by
      simp only [Q1, mem_horizWalk_edges_iff]; rintro ⟨t, _, _, heq⟩
      rw [Sym2.eq_iff] at heq; rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        (have := congrFun h1 1; simp at *; omega)
    have hnot_2 : s(![a₀, -2], ![a₀ + 1, -2]) ∉ Q2.edges := by
      simp only [Q2, mem_vertWalk_edges_iff]; rintro ⟨t, _, _, heq⟩
      rw [Sym2.eq_iff] at heq; rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        (have := congrFun h1 0; have := congrFun h2 0; simp at *; omega)
    have hnot_4 : s(![a₀, -2], ![a₀ + 1, -2]) ∉ Q4.edges := by
      simp only [Q4, mem_vertWalk_edges_iff]; rintro ⟨t, _, _, heq⟩
      rw [Sym2.eq_iff] at heq; rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        (have := congrFun h1 0; have := congrFun h2 0; simp at *; omega)
    have hnot_5 : s(![a₀, -2], ![a₀ + 1, -2]) ∉ Q5.edges := by
      simp only [Q5, mem_horizWalk_edges_iff]; rintro ⟨t, _, _, heq⟩
      rw [Sym2.eq_iff] at heq; rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        (have := congrFun h1 1; simp at *; omega)
    have hmem_3 : s(![a₀, -2], ![a₀ + 1, -2]) ∈ Q3.edges := by
      simp only [Q3, mem_horizWalk_edges_iff]
      exact ⟨a₀, by omega, by omega, rfl⟩
    have hcnt_3 : edgeCountZ2 Q3.edges s(![a₀, -2], ![a₀ + 1, -2]) = 1 :=
      edgeCountZ2_eq_one_of_nodup_mem (horizWalk_edges_nodup _ _ _) hmem_3
    simp only [C, Q, SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_copy,
      edgeCountZ2_append, edgeCountZ2_eq_zero_of_notMem hnot_p,
      edgeCountZ2_eq_zero_of_notMem hnot_1, edgeCountZ2_eq_zero_of_notMem hnot_2,
      edgeCountZ2_eq_zero_of_notMem hnot_4, edgeCountZ2_eq_zero_of_notMem hnot_5,
      hcnt_3, zero_add, add_zero]
  have hcnt2 : edgeCountZ2 C.edges s(![a₀, -1], ![a₀ + 1, -1]) = 0 := by
    refine edgeCountZ2_eq_zero_of_notMem fun hmem => ?_
    rw [SimpleGraph.Walk.edges_append, List.mem_append] at hmem
    rcases hmem with hp | hq
    · have := hpL_rect ![a₀, -1] (pL.mem_support_of_mem_edges hp (Sym2.mem_mk_left _ _))
      rw [mem_rect] at this; simp at this
    · simp only [Q, SimpleGraph.Walk.edges_copy, SimpleGraph.Walk.edges_append, List.mem_append,
        Q1, Q2, Q3, Q4, Q5, mem_horizWalk_edges_iff, mem_vertWalk_edges_iff] at hq
      rcases hq with (((⟨t, ht1, ht2, heq⟩ | ⟨t, ht1, ht2, heq⟩) | ⟨t, ht1, ht2, heq⟩) |
        (⟨t, ht1, ht2, heq⟩ | ⟨t, ht1, ht2, heq⟩)) <;>
        (rw [Sym2.eq_iff] at heq; rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          (have := congrFun h1 0; have := congrFun h2 0; have := congrFun h1 1;
           have := congrFun h2 1; simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at *;
           omega))
  rw [hsh1, hcnt1, hwalk_low, zero_add] at hadj1
  rw [hsh2, hcnt2] at hadj2
  have hm2 : windWalk C ![a₀, -2] = 1 := by simpa using hadj1
  have hz : ∀ z : ZMod 2, 1 + z = 0 → z = 1 := by decide
  have hm1 : windWalk C ![a₀, -1] = 1 := hz _ (by rw [← hm2]; simpa using hadj2)
  rw [hf0_eq, hm1, hwind_top] at hwind_eq
  exact absurd hwind_eq (by decide)

/-- **Exact planar crossing dichotomy on `[0, n + 1] × [0, n]`:** there is no open primal
left–right crossing of `[0, n + 1] × [0, n]` iff there is a face-open dual bottom–top crossing
of `[0, n] × [-1, n]`. -/
theorem planar_crossing_dichotomy (ω : ConfigSpace (Sym2 (Site 2))) (n : ℕ) :
    ¬ StatMech.RSW.Box.HorizontalCrossing ω 0 (n + 1) 0 n ↔
      StatMech.RSW.Box.VerticalCrossing (fci_faceDualConfig ω) 0 n (-1) n :=
  ⟨dualVerticalCrossing_of_not_horizontalCrossing ω n,
   fun hV hH => not_dualVerticalCrossing_of_horizontalCrossing ω n hH hV⟩

end WindingNumber

/-! ## D. Exact self-duality at `p = 1/2` and unconditional `p_c(ℤ²) ≤ 1/2` -/

section SelfDualityAndPcUpper

/-- Lattice automorphism `(x, y) ↦ (y + 1, x)` mapping `[0, n] × [-1, n]` onto
`[0, n + 1] × [0, n]`, sending bottom/top sides to left/right sides. -/
def swapShiftSite : Site 2 ≃ Site 2 where
  toFun p := ![p 1 + 1, p 0]
  invFun q := ![q 1, q 0 - 1]
  left_inv p := by ext i; fin_cases i <;> simp
  right_inv q := by ext i; fin_cases i <;> simp

private lemma swapShiftSite_adj (p q : Site 2) :
    (hypercubicLattice 2).Adj (swapShiftSite p) (swapShiftSite q) ↔
      (hypercubicLattice 2).Adj p q := by
  simp only [hypercubicLattice_adj, Fin.sum_univ_two, swapShiftSite, Equiv.coe_fn_mk,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  omega

/-- Edge permutation induced by `swapShiftSite`. -/
def swapShiftEdge : Sym2 (Site 2) ≃ Sym2 (Site 2) where
  toFun := Sym2.map swapShiftSite
  invFun := Sym2.map swapShiftSite.symm
  left_inv e := by
    induction e using Sym2.inductionOn with
    | _ x y => simp
  right_inv e := by
    induction e using Sym2.inductionOn with
    | _ x y => simp

/-- Configuration pullback under `swapShiftSite`. -/
def swapShiftConfig (ω : ConfigSpace (Sym2 (Site 2))) : ConfigSpace (Sym2 (Site 2)) :=
  fun e => ω (swapShiftEdge.symm e)

lemma swapShiftConfig_measurePreserving (p : ℝ≥0) (hp : p ≤ 1) :
    MeasurePreserving swapShiftConfig
      (bernoulliProductMeasure (E := Sym2 (Site 2)) p hp)
      (bernoulliProductMeasure (E := Sym2 (Site 2)) p hp) := by
  have heq : swapShiftConfig = Equiv.piCongrLeft (fun _ => Bool) swapShiftEdge := by
    funext ω e
    simp [swapShiftConfig, Equiv.piCongrLeft_apply]
  rw [heq]
  refine ⟨(MeasurableEquiv.piCongrLeft (fun _ => Bool) swapShiftEdge).measurable, ?_⟩
  unfold bernoulliProductMeasure
  exact Measure.infinitePi_map_piCongrLeft
    (fun _ : Sym2 (Site 2) => bernoulliMeasure p hp) swapShiftEdge

lemma swapShiftConfig_preimage_horizontal (n : ℕ) :
    swapShiftConfig ⁻¹' StatMech.RSW.Box.horizontalCrossingEvent 0 ((n : ℤ) + 1) 0 (n : ℤ) =
      StatMech.RSW.Box.verticalCrossingEvent 0 (n : ℤ) (-1) (n : ℤ) := by
  ext ω
  simp only [Set.mem_preimage, StatMech.RSW.Box.mem_horizontalCrossingEvent,
    StatMech.RSW.Box.mem_verticalCrossingEvent]
  have hmem : ∀ x : Site 2,
      swapShiftSite x ∈ StatMech.RSW.Box.rect 0 ((n : ℤ) + 1) 0 (n : ℤ) ↔
        x ∈ StatMech.RSW.Box.rect 0 (n : ℤ) (-1) (n : ℤ) := by
    intro x; simp only [mem_rect, swapShiftSite, Equiv.coe_fn_mk, Matrix.cons_val_zero,
      Matrix.cons_val_one]; omega
  let hiso :
      openSubgraphInduce 2 ω (StatMech.RSW.Box.rect 0 (n : ℤ) (-1) (n : ℤ)) ≃g
      openSubgraphInduce 2 (swapShiftConfig ω)
        (StatMech.RSW.Box.rect 0 ((n : ℤ) + 1) 0 (n : ℤ)) :=
    { toFun := fun x => ⟨swapShiftSite x.1, (hmem x.1).mpr x.2⟩
      invFun := fun y => ⟨swapShiftSite.symm y.1, (hmem _).mp (by simp [y.2])⟩
      left_inv := fun x => Subtype.ext (swapShiftSite.left_inv x.1)
      right_inv := fun y => Subtype.ext (swapShiftSite.right_inv y.1)
      map_rel_iff' := by
        intro x y
        change ((hypercubicLattice 2).Adj (swapShiftSite x.1) (swapShiftSite y.1) ∧
          ω s(swapShiftSite.symm (swapShiftSite x.1),
            swapShiftSite.symm (swapShiftSite y.1)) = true) ↔
          ((hypercubicLattice 2).Adj x.1 y.1 ∧ ω s(x.1, y.1) = true)
        rw [swapShiftSite_adj, Equiv.symm_apply_apply, Equiv.symm_apply_apply] }
  constructor
  · rintro ⟨u, v, hconn⟩
    have hu : swapShiftSite.symm u.1 ∈ StatMech.RSW.Box.bottomSide 0 (n : ℤ) (-1) (n : ℤ) := by
      refine ⟨(hmem _).mp (by simp [u.2.1]), ?_⟩
      simp [swapShiftSite, u.2.2]
    have hv : swapShiftSite.symm v.1 ∈ StatMech.RSW.Box.topSide 0 (n : ℤ) (-1) (n : ℤ) := by
      refine ⟨(hmem _).mp (by simp [v.2.1]), ?_⟩
      simp [swapShiftSite, v.2.2]
    refine ⟨⟨swapShiftSite.symm u.1, hu⟩, ⟨swapShiftSite.symm v.1, hv⟩, ?_⟩
    exact hconn.map hiso.symm.toHom
  · rintro ⟨u, v, hconn⟩
    have hu : swapShiftSite u.1 ∈ StatMech.RSW.Box.leftSide 0 ((n : ℤ) + 1) 0 (n : ℤ) := by
      refine ⟨(hmem u.1).mpr u.2.1, ?_⟩
      simp [swapShiftSite, u.2.2]
    have hv : swapShiftSite v.1 ∈ StatMech.RSW.Box.rightSide 0 ((n : ℤ) + 1) 0 (n : ℤ) := by
      refine ⟨(hmem v.1).mpr v.2.1, ?_⟩
      simp [swapShiftSite, v.2.2]
    refine ⟨⟨swapShiftSite u.1, hu⟩, ⟨swapShiftSite v.1, hv⟩, ?_⟩
    exact hconn.map hiso.toHom

/-- **Exact self-duality of critical bond percolation on `ℤ²`:** for every `n : ℕ`, the
probability under `ℙ_{1/2}` of an open left–right crossing of `[0, n + 1] × [0, n]` equals
`1 / 2`. -/
theorem halfMeasure_horizontalCrossing_rect_eq_half (n : ℕ) :
    halfMeasure.real (StatMech.RSW.Box.horizontalCrossingEvent 0 ((n : ℤ) + 1) 0 (n : ℤ)) =
      1 / 2 := by
  let H := StatMech.RSW.Box.horizontalCrossingEvent 0 ((n : ℤ) + 1) 0 (n : ℤ)
  have hHm : MeasurableSet H :=
    StatMech.RSW.Box.measurableSet_horizontalCrossingEvent 0 ((n : ℤ) + 1) 0 (n : ℤ)
  have hcompl : Hᶜ = (swapShiftConfig ∘ fci_faceDualConfig) ⁻¹' H := by
    ext ω
    simp only [Set.mem_compl_iff, Set.mem_preimage, Function.comp_apply, H]
    rw [← Set.mem_preimage (f := swapShiftConfig), swapShiftConfig_preimage_horizontal n,
      StatMech.RSW.Box.mem_horizontalCrossingEvent, StatMech.RSW.Box.mem_verticalCrossingEvent]
    exact planar_crossing_dichotomy ω n
  have hpres : MeasurePreserving (swapShiftConfig ∘ fci_faceDualConfig) halfMeasure halfMeasure :=
    (swapShiftConfig_measurePreserving (2⁻¹ : ℝ≥0) half_le_one).comp
      fci_faceDualConfig_measurePreserving
  have hpre : halfMeasure.real ((swapShiftConfig ∘ fci_faceDualConfig) ⁻¹' H) =
      halfMeasure.real H := hpres.measureReal_preimage hHm.nullMeasurableSet
  rw [← hcompl, measureReal_compl hHm, probReal_univ] at hpre
  linarith

private lemma horizontalCrossingEvent_isIncreasing (x₁ x₂ y₁ y₂ : ℤ) :
    IsIncreasing (StatMech.RSW.Box.horizontalCrossingEvent x₁ x₂ y₁ y₂) := by
  intro ω₁ ω₂ hle hcross
  rcases hcross with ⟨u, v, hconn⟩
  refine ⟨u, v, ?_⟩
  let hom : openSubgraphInduce 2 ω₁ (StatMech.RSW.Box.rect x₁ x₂ y₁ y₂) →g
      openSubgraphInduce 2 ω₂ (StatMech.RSW.Box.rect x₁ x₂ y₁ y₂) :=
    ⟨id, fun {a b} hab => by
      rw [openSubgraphInduce_adj] at hab ⊢
      refine ⟨hab.1, ?_⟩
      have h1 := hle s(a.1, b.1)
      rw [hab.2] at h1
      cases h2 : ω₂ s(a.1, b.1) with
      | true => exact h2
      | false =>
        rw [h2] at h1
        have htf : ¬ (true ≤ false) := by decide
        exact absurd h1 htf⟩
  exact hconn.map hom

private lemma bernoulli_mono_of_increasing {A : Set (ConfigSpace (Sym2 (Site 2)))}
    (hAm : MeasurableSet A) (hinc : IsIncreasing A) {p q : ℝ≥0} (hp : p ≤ 1) (hq : q ≤ 1)
    (hpq : p ≤ q) :
    (bernoulliProductMeasure (E := Sym2 (Site 2)) p hp).real A ≤
      (bernoulliProductMeasure (E := Sym2 (Site 2)) q hq).real A := by
  have hmp := map_uniformProduct_threshConfig (d := 2) hp
  have hmq := map_uniformProduct_threshConfig (d := 2) hq
  rw [Measure.real, Measure.real, ← hmp, ← hmq,
    Measure.map_apply (measurable_threshConfig p) hAm,
    Measure.map_apply (measurable_threshConfig q) hAm]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_)
  intro u hu
  exact hinc (threshConfig_mono hpq u) hu

/-- **Unconditional upper half of Kesten's theorem:** `p_c(ℤ²) ≤ 1 / 2`. -/
theorem pc_two_le_half : pc 2 ≤ (1 / 2 : ℝ≥0) := by
  let cross : ℝ≥0 → ℕ → ℝ := fun p n =>
    if hp : p ≤ 1 then
      (bernoulliProductMeasure (E := Sym2 (Site 2)) p hp).real
        (StatMech.RSW.Box.horizontalCrossingEvent 0 ((n : ℤ) + 1) 0 (n : ℤ))
    else 1
  refine kesten_pc_le_half cross ?_ ?_ ?_
  · intro n p q hpq
    dsimp only [cross]
    split_ifs with hp hq hq
    · exact bernoulli_mono_of_increasing
        (StatMech.RSW.Box.measurableSet_horizontalCrossingEvent 0 ((n : ℤ) + 1) 0 (n : ℤ))
        (horizontalCrossingEvent_isIncreasing 0 ((n : ℤ) + 1) 0 (n : ℤ))
        hp hq hpq
    · exact measureReal_le_one
    · exfalso; exact hp (hpq.trans hq)
    · exact le_rfl
  · intro n
    have hhalf : (1 / 2 : ℝ≥0) ≤ 1 := by norm_num
    have hhalf_eq : (1 / 2 : ℝ≥0) = (2⁻¹ : ℝ≥0) := by norm_num
    dsimp only [cross]
    simp only [hhalf, ↓reduceDIte]
    simpa only [hhalf_eq, halfMeasure] using halfMeasure_horizontalCrossing_rect_eq_half n
  · intro p hp hexp
    have hfun : cross p = fun n : ℕ =>
        (bernoulliProductMeasure (E := Sym2 (Site 2)) p hp).real
          (StatMech.RSW.Box.horizontalCrossingEvent 0 ((n : ℤ) + 1) 0 (n : ℤ)) := by
      funext n; dsimp only [cross]; simp only [hp, ↓reduceDIte]
    rw [hfun]
    have hsq : Tendsto (fun n : ℕ =>
        (bernoulliProductMeasure (E := Sym2 (Site 2)) p hp).real
          (StatMech.RSW.Box.horizontalCrossingEvent 0 (n : ℤ) 0 (n : ℤ))) atTop (𝓝 0) := by
      obtain ⟨c, hc, C, hC, hb⟩ := hexp
      exact kcd_horizontal_tendsto_zero_of_exp p hp ⟨c, hc, C, hC, fun n _ => hb n⟩
    have hle : ∀ n : ℕ,
        (bernoulliProductMeasure (E := Sym2 (Site 2)) p hp).real
          (StatMech.RSW.Box.horizontalCrossingEvent 0 ((n : ℤ) + 1) 0 (n : ℤ)) ≤
        (bernoulliProductMeasure (E := Sym2 (Site 2)) p hp).real
          (StatMech.RSW.Box.horizontalCrossingEvent 0 (n : ℤ) 0 (n : ℤ)) := by
      intro n
      refine measureReal_mono ?_
      intro ω hω
      obtain ⟨u, v, ⟨w⟩⟩ := hω
      have hfirst : ∀ {a b : StatMech.RSW.Box.rect 0 ((n : ℤ) + 1) 0 (n : ℤ)}
          (q : (openSubgraphInduce 2 ω
            (StatMech.RSW.Box.rect 0 ((n : ℤ) + 1) 0 (n : ℤ))).Walk a b)
          (ha_le : a.1 0 ≤ n), (n : ℤ) ≤ b.1 0 →
          ∃ (y : StatMech.RSW.Box.rightSide 0 (n : ℤ) 0 (n : ℤ)),
            ConnectedWithin 2 ω (StatMech.RSW.Box.rect 0 (n : ℤ) 0 (n : ℤ))
              ⟨a.1, by rw [mem_rect]; have ha := a.2; rw [mem_rect] at ha; omega⟩
              ⟨y.1, y.2.1⟩ := by
        intro a b q
        induction q with
        | @nil c =>
          intro hc hb
          have hc0 : c.1 0 = n := by omega
          have hrect : c.1 ∈ StatMech.RSW.Box.rect 0 (n : ℤ) 0 (n : ℤ) := by
            have := c.2; rw [mem_rect] at this ⊢; omega
          exact ⟨⟨c.1, hrect, hc0⟩, SimpleGraph.Reachable.refl _⟩
        | @cons x y z hxy rest ih =>
          intro hx hz
          by_cases hxn : x.1 0 = n
          · have hrect : x.1 ∈ StatMech.RSW.Box.rect 0 (n : ℤ) 0 (n : ℤ) := by
              have := x.2; rw [mem_rect] at this ⊢; omega
            exact ⟨⟨x.1, hrect, hxn⟩, SimpleGraph.Reachable.refl _⟩
          · rw [openSubgraphInduce_adj] at hxy
            have hy0 : y.1 0 ≤ n := by
              have hadj := hxy.1
              rw [hypercubicLattice_adj, Fin.sum_univ_two] at hadj
              omega
            obtain ⟨w_end, hreach⟩ := ih hy0 hz
            have hx_rect : x.1 ∈ StatMech.RSW.Box.rect 0 (n : ℤ) 0 (n : ℤ) := by
              have := x.2; rw [mem_rect] at this ⊢; omega
            have hy_rect : y.1 ∈ StatMech.RSW.Box.rect 0 (n : ℤ) 0 (n : ℤ) := by
              have := y.2; rw [mem_rect] at this ⊢; omega
            have hxy' : (openSubgraphInduce 2 ω
                (StatMech.RSW.Box.rect 0 (n : ℤ) 0 (n : ℤ))).Adj
                ⟨x.1, hx_rect⟩ ⟨y.1, hy_rect⟩ := by
              rw [openSubgraphInduce_adj]; exact hxy
            exact ⟨w_end, hxy'.reachable.trans hreach⟩
      have hu_rect : u.1 ∈ StatMech.RSW.Box.rect 0 (n : ℤ) 0 (n : ℤ) := by
        have := u.2.1; rw [mem_rect] at this ⊢; have := u.2.2; omega
      have hu0 : (⟨u.1, u.2.1⟩ : StatMech.RSW.Box.rect 0 ((n : ℤ) + 1) 0 (n : ℤ)).1 0 ≤ n := by
        change u.1 0 ≤ n; have := u.2.2; omega
      have hv0 : (n : ℤ) ≤
          (⟨v.1, v.2.1⟩ : StatMech.RSW.Box.rect 0 ((n : ℤ) + 1) 0 (n : ℤ)).1 0 := by
        change (n : ℤ) ≤ v.1 0; have := v.2.2; omega
      obtain ⟨y_end, hreach⟩ := hfirst w hu0 hv0
      exact ⟨⟨u.1, hu_rect, u.2.2⟩, y_end, hreach⟩
    exact squeeze_zero (fun _ => measureReal_nonneg) hle hsq

end SelfDualityAndPcUpper

end TwoDim
end StatMech
