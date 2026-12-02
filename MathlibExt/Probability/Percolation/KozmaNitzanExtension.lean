/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Percolation.KozmaNitzanBridge

/-!
# Kozma–Nitzan finite-graph extension lemma and `(d + 6)`-step coarse relay lemma

This module proves the two core finite-graph renormalization estimates used in the Kozma–Nitzan
proof of `θ_d(p_c(d)) = 0` (`d ≥ 2`) and slab percolation below `p₀`:

1. **Core Extension Lemma (`kn_extension_lemma`):** inside any finite lattice subgraph `(V, F)`
   with a fresh vertex region `H ⊆ V` of constant edge weight `q`, if a box `B` satisfies
   `B.expand W ⊆ H`, `o ∉ B.expand W`, and every `a ∈ B.expand W` can reach a target `T` via some
   orthant-face at scale `ℓ ∈ {r, 2 r}` inside `H`, then
   `knProb p (o ↔ B ∧ o ↮ T) ≤ β`.
   The 4-term proof combines a pigeonhole shell layer `j_* ∈ {1..R}`, exterior edge-closing,
   `knHarris_fkg` + Markov on seed quality, Binomial Chebyshev on `K₁` well-separated seeds, and
   `kozmaNitzan_failure_comparison_of_le`.
2. **Coarse-Cube Relay Lemma (`kn_relay_lemma` & `kn_root_relay_lemma`):** for adjacent coarse
   cubes `Q(w) = center(w) + [-6 r, 6 r]^d` and `Q(w')` (shifted by `12 r + 1` along any coordinate
   `dir : Fin d`), 6 translation steps at scale `2 r` followed by `d` coordinate contraction steps
   at scale `r` yield `knProb p (o ↔ I(w) ∧ o ↮ I(w')) ≤ (d + 6) * β` whenever `o ∉ Q(w) ∪ Q(w')`,
   and `knProb p (0 ↮ I(e_dir)) ≤ (d + 7) * β` at the root when `B(m)` is forced open.
-/

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal BigOperators

namespace StatMech
namespace Percolation

open StatMech.Lattice

/-! ## A. Axis-aligned integer boxes, expansion, inner boundary, and inward-clamped seeds -/

section IntegerBoxes

/-- An axis-aligned integer box `∏_k [lo k, hi k] ⊆ ℤ^d`. -/
@[ext]
structure IntBox (d : ℕ) where
  lo : Fin d → ℤ
  hi : Fin d → ℤ
  le : ∀ k, lo k ≤ hi k

/-- Finite set of lattice sites in an `IntBox`. -/
def IntBox.toFinset {d : ℕ} (B : IntBox d) : Finset (Site d) :=
  Fintype.piFinset fun k => Finset.Icc (B.lo k) (B.hi k)

lemma IntBox.mem_toFinset {d : ℕ} {B : IntBox d} {x : Site d} :
    x ∈ B.toFinset ↔ ∀ k, B.lo k ≤ x k ∧ x k ≤ B.hi k := by
  simp [IntBox.toFinset]

/-- Centered cube `c + [-R, R]^d` as an `IntBox`. -/
def IntBox.cube {d : ℕ} (c : Site d) (R : ℕ) : IntBox d where
  lo k := c k - (R : ℤ)
  hi k := c k + (R : ℤ)
  le k := by omega

lemma IntBox.mem_cube_toFinset {d : ℕ} {c : Site d} {R : ℕ} {x : Site d} :
    x ∈ (IntBox.cube c R).toFinset ↔ ∀ k, c k - (R : ℤ) ≤ x k ∧ x k ≤ c k + (R : ℤ) :=
  IntBox.mem_toFinset

lemma IntBox.cube_toFinset_eq_image_boxFinset {d : ℕ} (c : Site d) (R : ℕ) :
    (IntBox.cube c R).toFinset = (boxFinset d R).image (c + ·) := by
  ext x
  simp only [IntBox.mem_cube_toFinset, Finset.mem_image, mem_boxFinset, mem_box]
  constructor
  · intro hx
    refine ⟨x - c, fun k => ?_, add_sub_cancel c x⟩
    have hk := hx k
    change (x k - c k).natAbs ≤ R
    omega
  · rintro ⟨y, hy, rfl⟩ k
    have hk := hy k
    change c k - (R : ℤ) ≤ c k + y k ∧ c k + y k ≤ c k + (R : ℤ)
    omega

/-- Expanding an `IntBox` by `t` on every side. -/
def IntBox.expand {d : ℕ} (B : IntBox d) (t : ℕ) : IntBox d where
  lo k := B.lo k - (t : ℤ)
  hi k := B.hi k + (t : ℤ)
  le k := by have := B.le k; omega

lemma IntBox.mem_expand {d : ℕ} {B : IntBox d} {t : ℕ} {x : Site d} :
    x ∈ (B.expand t).toFinset ↔ ∀ k, B.lo k - (t : ℤ) ≤ x k ∧ x k ≤ B.hi k + (t : ℤ) :=
  IntBox.mem_toFinset

lemma IntBox.expand_zero_toFinset {d : ℕ} (B : IntBox d) :
    (B.expand 0).toFinset = B.toFinset := by
  ext x; simp [IntBox.mem_toFinset, IntBox.expand]

lemma IntBox.expand_mono {d : ℕ} (B : IntBox d) {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) :
    (B.expand t₁).toFinset ⊆ (B.expand t₂).toFinset := by
  intro x hx
  rw [IntBox.mem_expand] at hx ⊢
  intro k
  have hk := hx k
  omega

lemma IntBox.subset_expand {d : ℕ} (B : IntBox d) (t : ℕ) :
    B.toFinset ⊆ (B.expand t).toFinset := by
  rw [← B.expand_zero_toFinset]
  exact B.expand_mono (Nat.zero_le t)

/-- Inner boundary of `B`: vertices of `B` lying on at least one bounding hyperplane. -/
def IntBox.innerBoundary {d : ℕ} (B : IntBox d) : Finset (Site d) :=
  B.toFinset.filter fun x => ∃ k : Fin d, x k = B.lo k ∨ x k = B.hi k

lemma IntBox.mem_innerBoundary {d : ℕ} {B : IntBox d} {x : Site d} :
    x ∈ B.innerBoundary ↔ x ∈ B.toFinset ∧ ∃ k : Fin d, x k = B.lo k ∨ x k = B.hi k := by
  simp [IntBox.innerBoundary]

lemma IntBox.mem_innerBoundary_of_adj_outside {d : ℕ} {B : IntBox d} {x y : Site d}
    (hx : x ∈ B.toFinset) (hy : y ∉ B.toFinset) (hadj : (hypercubicLattice d).Adj x y) :
    x ∈ B.innerBoundary := by
  rw [IntBox.mem_innerBoundary]
  refine ⟨hx, ?_⟩
  rw [IntBox.mem_toFinset] at hx hy
  push Not at hy
  rcases hy with ⟨k, hk⟩
  have hdiff : (x k - y k).natAbs ≤ 1 := by
    rw [hypercubicLattice_adj] at hadj
    have hle : (x k - y k).natAbs ≤ ∑ j : Fin d, (x j - y j).natAbs :=
      Finset.single_le_sum (f := fun j => (x j - y j).natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
    omega
  have hxk := hx k
  refine ⟨k, ?_⟩
  by_cases hlo : B.lo k ≤ y k
  · have hhi := hk hlo; omega
  · omega

lemma IntBox.adj_mem_expand_one {d : ℕ} {B : IntBox d} {x y : Site d}
    (hx : x ∈ B.toFinset) (hadj : (hypercubicLattice d).Adj x y) :
    y ∈ (B.expand 1).toFinset := by
  rw [IntBox.mem_toFinset] at hx
  rw [IntBox.mem_expand]
  intro k
  have hdiff : (x k - y k).natAbs ≤ 1 := by
    rw [hypercubicLattice_adj] at hadj
    have hle : (x k - y k).natAbs ≤ ∑ j : Fin d, (x j - y j).natAbs :=
      Finset.single_le_sum (f := fun j => (x j - y j).natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
    omega
  have hxk := hx k
  omega

/-- Any two vertices in an `IntBox` are connected in `knConn` if all edges of the box are open. -/
lemma IntBox.knConn_of_allOpen {d : ℕ} (B : IntBox d)
    (V : Finset (Site d)) (F : Finset (Sym2 (Site d))) (hF : F ⊆ latEdges V)
    (hBV : B.toFinset ⊆ V) (hBF : latEdges B.toFinset ⊆ F)
    (ω : ↥F → Bool)
    (hopen : ∀ e : ↥F, e.1 ∈ latEdges B.toFinset → ω e = true)
    {u v : Site d} (hu : u ∈ B.toFinset) (hv : v ∈ B.toFinset) :
    knConn (latEnds V F hF) ω ⟨u, hBV hu⟩ ⟨v, hBV hv⟩ := by
  suffices ∀ n : ℕ, ∀ (u : Site d) (hu' : u ∈ B.toFinset),
      (∑ k : Fin d, (u k - v k).natAbs) = n →
      knConn (latEnds V F hF) ω ⟨u, hBV hu'⟩ ⟨v, hBV hv⟩ from
    this _ u hu rfl
  intro n
  induction n with
  | zero =>
    intro u hu hsum
    have heq : u = v := by
      funext k
      have hk0 : (u k - v k).natAbs = 0 :=
        Nat.eq_zero_of_le_zero ((Finset.single_le_sum (f := fun j => (u j - v j).natAbs)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)).trans hsum.le)
      omega
    subst heq
    exact knConn_refl _ _ _
  | succ n ih =>
    intro u hu hsum
    have hex : ∃ k : Fin d, u k ≠ v k := by
      by_contra hall
      push Not at hall
      have h0 : ∑ k : Fin d, (u k - v k).natAbs = 0 :=
        Finset.sum_eq_zero fun k _ => by rw [hall k]; simp
      omega
    rcases hex with ⟨k₀, hk₀⟩
    let step : ℤ := if u k₀ < v k₀ then 1 else -1
    let u' : Site d := Function.update u k₀ (u k₀ + step)
    have hu'B : u' ∈ B.toFinset := by
      rw [IntBox.mem_toFinset] at hu hv ⊢
      intro k
      by_cases hk : k = k₀
      · subst hk
        simp only [u', Function.update_self, step]
        have h1 := hu k; have h2 := hv k
        split_ifs <;> omega
      · simp only [u', Function.update_of_ne hk]; exact hu k
    have hadj : (hypercubicLattice d).Adj u u' := by
      rw [hypercubicLattice_adj]
      have hterm : ∀ k : Fin d, (u k - u' k).natAbs = if k = k₀ then 1 else 0 := by
        intro k
        by_cases hk : k = k₀
        · subst hk; simp only [u', Function.update_self, step, ↓reduceIte]; split_ifs <;> omega
        · simp [u', hk]
      simp_rw [hterm]
      simp
    have hsum' : ∑ k : Fin d, (u' k - v k).natAbs = n := by
      have hsub : (∑ k : Fin d, (u' k - v k).natAbs) + 1 =
          ∑ k : Fin d, (u k - v k).natAbs := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)]
        have hrest : ∑ k ∈ Finset.univ.erase k₀, (u' k - v k).natAbs =
            ∑ k ∈ Finset.univ.erase k₀, (u k - v k).natAbs :=
          Finset.sum_congr rfl fun k hk => by
            simp [u', (Finset.mem_erase.mp hk).1]
        rw [hrest]
        have h0 : (u' k₀ - v k₀).natAbs + 1 = (u k₀ - v k₀).natAbs := by
          simp only [u', Function.update_self, step]
          split_ifs <;> omega
        omega
      omega
    have hmemF : s(u, u') ∈ F := hBF (latEdges_mem_of_adj hu hu'B hadj)
    have hstep : knAdj (latEnds V F hF) ω ⟨u, hBV hu⟩ ⟨u', hBV hu'B⟩ := by
      rw [knAdj_latEnds_iff]
      exact ⟨hadj, hmemF, hopen ⟨s(u, u'), hmemF⟩ (latEdges_mem_of_adj hu hu'B hadj)⟩
    exact Relation.ReflTransGen.head hstep (ih u' hu'B hsum')

/-- Clamping an integer coordinate inward by `m` inside `[lo, hi]`. -/
def clampCoord (lo hi : ℤ) (m : ℕ) (x : ℤ) : ℤ :=
  if x < lo + (m : ℤ) then lo + (m : ℤ) else if hi - (m : ℤ) < x then hi - (m : ℤ) else x

/-- Inward-clamped seed center for a boundary site `u` of `B`. -/
def seedCenter {d : ℕ} (B : IntBox d) (m : ℕ) (u : Site d) : Site d :=
  fun k => clampCoord (B.lo k) (B.hi k) m (u k)

lemma seedCenter_dist_le {d : ℕ} (B : IntBox d) (m : ℕ) {u : Site d} (hu : u ∈ B.toFinset)
    (k : Fin d) : (u k - seedCenter B m u k).natAbs ≤ m := by
  have hk := (IntBox.mem_toFinset.mp hu) k
  dsimp only [seedCenter, clampCoord]
  split_ifs <;> omega

lemma mem_seedBox_self {d : ℕ} (B : IntBox d) (m : ℕ) {u : Site d} (hu : u ∈ B.toFinset) :
    u ∈ (IntBox.cube (seedCenter B m u) m).toFinset := by
  rw [IntBox.mem_cube_toFinset]
  intro k
  have hd := seedCenter_dist_le B m hu k
  omega

lemma seedBox_subset_box {d : ℕ} {B : IntBox d} {m : ℕ}
    (hwide : ∀ k, B.lo k + (m : ℤ) ≤ B.hi k - (m : ℤ)) (u : Site d) :
    (IntBox.cube (seedCenter B m u) m).toFinset ⊆ B.toFinset := by
  intro x hx
  rw [IntBox.mem_cube_toFinset] at hx
  rw [IntBox.mem_toFinset]
  intro k
  have hxk := hx k
  have hw := hwide k
  dsimp only [seedCenter, clampCoord] at hxk
  split_ifs at hxk <;> omega

lemma seedBox_disjoint_inner {d : ℕ} {B_prev : IntBox d} {m : ℕ}
    {u : Site d} (hu : u ∈ (B_prev.expand (2 * m + 3)).innerBoundary) :
    Disjoint (IntBox.cube (seedCenter (B_prev.expand (2 * m + 3)) m u) m).toFinset
      B_prev.toFinset := by
  rw [Finset.disjoint_left]
  intro x hxS hxP
  rw [IntBox.mem_innerBoundary] at hu
  rcases hu.2 with ⟨k₀, hlo | hhi⟩
  · have hxk := (IntBox.mem_cube_toFinset.mp hxS) k₀
    have hpk := (IntBox.mem_toFinset.mp hxP) k₀
    dsimp only [seedCenter, clampCoord, IntBox.expand] at hxk hlo
    have hle := B_prev.le k₀
    rw [hlo] at hxk
    split_ifs at hxk <;> omega
  · have hxk := (IntBox.mem_cube_toFinset.mp hxS) k₀
    have hpk := (IntBox.mem_toFinset.mp hxP) k₀
    dsimp only [seedCenter, clampCoord, IntBox.expand] at hxk hhi
    have hle := B_prev.le k₀
    rw [hhi] at hxk
    split_ifs at hxk <;> omega

lemma seedBox_disjoint_of_separated {d : ℕ} {B : IntBox d} {m : ℕ}
    {u₁ u₂ : Site d} (hu₁ : u₁ ∈ B.toFinset) (hu₂ : u₂ ∈ B.toFinset)
    (hsep : siteSeparated (4 * m + 2) u₁ u₂) :
    Disjoint (IntBox.cube (seedCenter B m u₁) m).toFinset
      (IntBox.cube (seedCenter B m u₂) m).toFinset := by
  rcases hsep with ⟨k, hk⟩
  have h1 := seedCenter_dist_le B m hu₁ k
  have h2 := seedCenter_dist_le B m hu₂ k
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  have hb1 := (IntBox.mem_cube_toFinset.mp hx1) k
  have hb2 := (IntBox.mem_cube_toFinset.mp hx2) k
  omega

lemma seedBox_latEdges_disjoint_of_separated {d : ℕ} {B : IntBox d} {m : ℕ}
    {u₁ u₂ : Site d} (hu₁ : u₁ ∈ B.toFinset) (hu₂ : u₂ ∈ B.toFinset)
    (hsep : siteSeparated (4 * m + 2) u₁ u₂) :
    Disjoint (latEdges (IntBox.cube (seedCenter B m u₁) m).toFinset)
      (latEdges (IntBox.cube (seedCenter B m u₂) m).toFinset) := by
  have hd := seedBox_disjoint_of_separated hu₁ hu₂ hsep
  rw [Finset.disjoint_left] at hd ⊢
  intro e he1 he2
  rcases mem_latEdges_iff.mp he1 with ⟨x₁, hx₁, y₁, hy₁, _, rfl⟩
  rcases mem_latEdges_iff.mp he2 with ⟨x₂, hx₂, y₂, hy₂, _, heq⟩
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hd hx₁ hx₂
  · exact hd hx₁ hy₂

end IntegerBoxes

/-! ## B. Renormalization parameter package and the Core Extension Lemma -/

section CoreExtension

/-- Quantitative parameter bundle for the Kozma–Nitzan extension and relay lemmas at a single
sub-threshold density `q ∈ (0, 1)`. -/
structure KNScaleParams (d : ℕ) where
  m : ℕ
  hm : 1 ≤ m
  q : ℝ≥0
  hq : q ≤ 1
  hq_pos : 0 < q
  hq_lt1 : q < 1
  β : ℝ
  hβ : 0 < β
  τ : ℝ
  hτ_pos : 0 < τ
  hτ_lt : τ < β / 4
  γ : ℝ
  hγ_pos : 0 < γ
  hγ_tau : 2 * γ / τ < β / 4
  hγ_le_β : γ ≤ β
  K₁ : ℕ
  hK₁_pos : 0 < K₁
  hK₁_cheb : 4 / ((K₁ : ℝ) * (q : ℝ) ^ (latEdges (boxFinset d m)).card) < β / 4
  R : ℕ
  hR_pos : 0 < R
  hR_close :
    1 / ((1 - (q : ℝ)) ^ (2 * d * ((2 * (4 * m + 2) + 1) ^ d * K₁)) * (R : ℝ)) < β / 4
  r : ℕ
  hmr : m ≤ r
  hr_W : (2 * d + 20) * (R * (2 * m + 3)) + 20 ≤ r
  horth : ∀ ℓ : ℕ, (ℓ = r ∨ ℓ = 2 * r) → ∀ (i : Fin d) (s : Bool) (σ : Fin d → Bool),
    1 - γ ≤ (bernoulliProductMeasure (E := Sym2 (Site d)) q hq).real
      (orthantReachEvent d m ℓ i s σ)

/-- Shell thickness `Δ = 2 m + 3`. -/
def KNScaleParams.Δ {d : ℕ} (P : KNScaleParams d) : ℕ := 2 * P.m + 3

/-- Total shell collar width `W = R * Δ`. -/
def KNScaleParams.W {d : ℕ} (P : KNScaleParams d) : ℕ := P.R * P.Δ

/-- Separation threshold `s₀ = 4 m + 2` ensuring pairwise disjoint inward-clamped `m`-boxes. -/
def KNScaleParams.s₀ {d : ℕ} (P : KNScaleParams d) : ℕ := 4 * P.m + 2

/-- Boundary-reach threshold `L = (2 s₀ + 1)^d * K₁`. -/
def KNScaleParams.L {d : ℕ} (P : KNScaleParams d) : ℕ := (2 * P.s₀ + 1) ^ d * P.K₁

/-- Probability `c_m = q^{|E(B(m))|}` that a seed box `a + B(m)` is completely open. -/
noncomputable def KNScaleParams.cm {d : ℕ} (P : KNScaleParams d) : ℝ :=
  (P.q : ℝ) ^ (latEdges (boxFinset d P.m)).card

lemma KNScaleParams.cm_pos {d : ℕ} (P : KNScaleParams d) : 0 < P.cm := by
  unfold KNScaleParams.cm
  exact pow_pos (by exact_mod_cast P.hq_pos) _

/-- First interior step along a finite-graph open path from `o ∉ B_curr` to `z ∈ B_prev`:
there is a first edge `(u, w)` with `u, w ∈ B_curr`, whose tail `u` is reached from `o` using
only edges with at least one endpoint outside `B_curr`, and both `u, w` lie in `B_curr \ B_prev`. -/
private lemma first_interior_step_of_knConn {d : ℕ}
    (V : Finset (Site d)) (F : Finset (Sym2 (Site d))) (hF : F ⊆ latEdges V)
    (B_prev : IntBox d) (Δ : ℕ) (hΔ : 2 ≤ Δ)
    (ω : ↥F → Bool)
    (E_out : Finset ↥F)
    (hE_out : ∀ e : ↥F, e ∈ E_out ↔
      (latEnds V F hF e).1.1 ∉ (B_prev.expand Δ).toFinset ∨
      (latEnds V F hF e).2.1 ∉ (B_prev.expand Δ).toFinset)
    {o z : ↥V} (ho : o.1 ∉ (B_prev.expand Δ).toFinset) (hz : z.1 ∈ B_prev.toFinset)
    (hconn : knConn (latEnds V F hF) ω o z) :
    ∃ (u w : ↥V),
      u.1 ∈ (B_prev.expand Δ).innerBoundary ∧
      u.1 ∈ (B_prev.expand Δ).toFinset \ B_prev.toFinset ∧
      w.1 ∈ (B_prev.expand Δ).toFinset \ B_prev.toFinset ∧
      (hypercubicLattice d).Adj u.1 w.1 ∧
      (∃ h : s(u.1, w.1) ∈ F, ω ⟨s(u.1, w.1), h⟩ = true) ∧
      knConn (latEnds V F hF) (fun e => if e ∈ E_out then ω e else false) o u := by
  classical
  let B_curr := B_prev.expand Δ
  let ω_out : ↥F → Bool := fun e => if e ∈ E_out then ω e else false
  -- Walk induction: if `a` is reached from `o` via `ω_out` and `a ∉ B_curr` (or `a ∈ B_curr`
  -- with an `E_out` reach), find the first step with both endpoints in `B_curr`
  suffices hgen : ∀ {x y : ↥V}, knConn (latEnds V F hF) ω x y →
      x.1 ∉ B_curr.toFinset → y.1 ∈ B_prev.toFinset →
      ∃ (u w : ↥V),
        u.1 ∈ B_curr.innerBoundary ∧
        u.1 ∈ B_curr.toFinset \ B_prev.toFinset ∧
        w.1 ∈ B_curr.toFinset \ B_prev.toFinset ∧
        (hypercubicLattice d).Adj u.1 w.1 ∧
        (∃ h : s(u.1, w.1) ∈ F, ω ⟨s(u.1, w.1), h⟩ = true) ∧
        knConn (latEnds V F hF) ω_out x u from
    hgen hconn ho hz
  -- Induct on the length of a reverse walk by `ReflTransGen.head_induction_on`
  intro x y hxy hxout hyin
  -- Track whether we are outside `B_curr` at `x` and step forward
  have hstep_gen : ∀ {a b : ↥V}, knConn (latEnds V F hF) ω a b →
      (a.1 ∉ B_curr.toFinset ∨ a.1 ∈ B_curr.innerBoundary) →
      b.1 ∈ B_prev.toFinset →
      ∃ (u w : ↥V),
        u.1 ∈ B_curr.innerBoundary ∧
        u.1 ∈ B_curr.toFinset \ B_prev.toFinset ∧
        w.1 ∈ B_curr.toFinset \ B_prev.toFinset ∧
        (hypercubicLattice d).Adj u.1 w.1 ∧
        (∃ h : s(u.1, w.1) ∈ F, ω ⟨s(u.1, w.1), h⟩ = true) ∧
        knConn (latEnds V F hF) ω_out a u := by
    intro a b hab
    refine Relation.ReflTransGen.head_induction_on hab ?_ ?_
    · intro ha hb
      rcases ha with hout | hinB
      · exact absurd (B_prev.subset_expand Δ hb) hout
      · rw [IntBox.mem_innerBoundary] at hinB
        rcases hinB.2 with ⟨k, hlo | hhi⟩
        · have h1 := (IntBox.mem_toFinset.mp hb) k
          dsimp only [B_curr, IntBox.expand] at hlo; omega
        · have h1 := (IntBox.mem_toFinset.mp hb) k
          dsimp only [B_curr, IntBox.expand] at hhi; omega
    · intro a c hac hcb ih ha hb
      have hadj_ac := (knAdj_latEnds_iff V F hF ω a c).mp hac
      rcases hadj_ac with ⟨hadj, hmem, hopen⟩
      by_cases ha_in : a.1 ∈ B_curr.toFinset
      · -- `a ∈ B_curr` so `a ∈ B_curr.innerBoundary`
        have ha_bd : a.1 ∈ B_curr.innerBoundary := by
          rcases ha with hout | hbd
          · exact absurd ha_in hout
          · exact hbd
        by_cases hc_in : c.1 ∈ B_curr.toFinset
        · -- Both `a, c ∈ B_curr`: `(a, c)` is our first interior step!
          have ha_notP : a.1 ∉ B_prev.toFinset := by
            intro haP
            rcases (IntBox.mem_innerBoundary.mp ha_bd).2 with ⟨k, hlo | hhi⟩ <;>
              have h1 := (IntBox.mem_toFinset.mp haP) k <;>
              dsimp only [B_curr, IntBox.expand] at * <;> omega
          have hc_notP : c.1 ∉ B_prev.toFinset := by
            intro hcP
            have ha1 := IntBox.adj_mem_expand_one hcP hadj.symm
            rcases (IntBox.mem_innerBoundary.mp ha_bd).2 with ⟨k, hlo | hhi⟩ <;>
              have h1 := (IntBox.mem_expand.mp ha1) k <;>
              dsimp only [B_curr, IntBox.expand] at * <;> omega
          exact ⟨a, c, ha_bd, Finset.mem_sdiff.mpr ⟨ha_in, ha_notP⟩,
            Finset.mem_sdiff.mpr ⟨hc_in, hc_notP⟩, hadj, ⟨hmem, hopen⟩, knConn_refl _ _ _⟩
        · -- `c ∉ B_curr`: edge `s(a, c)` is in `E_out`, recurse from `c`
          obtain ⟨u, w, h1, h2, h3, h4, h5, hcu⟩ := ih (Or.inl hc_in) hb
          have he_out : (⟨s(a.1, c.1), hmem⟩ : ↥F) ∈ E_out := by
            rw [hE_out]
            have hspec := (latEnds_spec V F hF ⟨s(a.1, c.1), hmem⟩).2
            rw [Sym2.eq_iff] at hspec
            rcases hspec with ⟨_, h2'⟩ | ⟨_, h1'⟩
            · right; rw [← h2']; exact hc_in
            · left; rw [← h1']; exact hc_in
          have hstep_out : knAdj (latEnds V F hF) ω_out a c := by
            rw [knAdj_latEnds_iff]
            exact ⟨hadj, hmem, by simp [ω_out, he_out, hopen]⟩
          exact ⟨u, w, h1, h2, h3, h4, h5, Relation.ReflTransGen.head hstep_out hcu⟩
      · -- `a ∉ B_curr`: edge `s(a, c)` is in `E_out`
        have he_out : (⟨s(a.1, c.1), hmem⟩ : ↥F) ∈ E_out := by
          rw [hE_out]
          have hspec := (latEnds_spec V F hF ⟨s(a.1, c.1), hmem⟩).2
          rw [Sym2.eq_iff] at hspec
          rcases hspec with ⟨h1', _⟩ | ⟨h2', _⟩
          · left; rw [← h1']; exact ha_in
          · right; rw [← h2']; exact ha_in
        have hstep_out : knAdj (latEnds V F hF) ω_out a c := by
          rw [knAdj_latEnds_iff]
          exact ⟨hadj, hmem, by simp [ω_out, he_out, hopen]⟩
        have hc_cond : c.1 ∉ B_curr.toFinset ∨ c.1 ∈ B_curr.innerBoundary := by
          by_cases hc_in : c.1 ∈ B_curr.toFinset
          · exact Or.inr (IntBox.mem_innerBoundary_of_adj_outside hc_in ha_in hadj.symm)
          · exact Or.inl hc_in
        obtain ⟨u, w, h1, h2, h3, h4, h5, hcu⟩ := ih hc_cond hb
        exact ⟨u, w, h1, h2, h3, h4, h5, Relation.ReflTransGen.head hstep_out hcu⟩
  exact hstep_gen hxy (Or.inl hxout) hyin

/-- **Core Extension Lemma (Kozma–Nitzan finite-graph gluing):**
in any finite lattice subgraph `(V, F)` with a fresh vertex region `H ⊆ V` where every edge in
`latEdges H` belongs to `F` with constant probability `q`, if a box `B` satisfies
`(B.expand P.W).toFinset ⊆ H`, `o.1 ∉ (B.expand P.W).toFinset`, and every `a ∈ (B.expand P.W)`
admits an orthant-face at scale `ℓ ∈ {r, 2 r}` with `a + B(ℓ) ⊆ H` and `a + orthantFace ⊆ T`,
then `knProb p (o ↔ B ∧ o ↮ T) ≤ β`. -/
theorem kn_extension_lemma {d : ℕ} (P : KNScaleParams d)
    (V : Finset (Site d)) (F : Finset (Sym2 (Site d))) (hF : F ⊆ latEdges V)
    (p : ↥F → ℝ) (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1)
    (H : Finset (Site d)) (hHV : H ⊆ V) (hHF : latEdges H ⊆ F)
    (hpH : ∀ e : ↥F, e.1 ∈ latEdges H → p e = (P.q : ℝ))
    (o : ↥V) (B : IntBox d)
    (hBW_H : (B.expand P.W).toFinset ⊆ H)
    (ho_out : o.1 ∉ (B.expand P.W).toFinset)
    (T : Finset ↥V)
    (hreach : ∀ a ∈ (B.expand P.W).toFinset,
      ∃ (ℓ : ℕ), (ℓ = P.r ∨ ℓ = 2 * P.r) ∧
      ∃ (i : Fin d) (s : Bool) (σ : Fin d → Bool),
        (boxFinset d ℓ).image (a + ·) ⊆ H ∧
        ∀ y ∈ orthantFace d ℓ i s σ, ∃ hy : a + y ∈ V, (⟨a + y, hy⟩ : ↥V) ∈ T) :
    let Bsub : Finset ↥V := Finset.univ.filter fun v : ↥V => v.1 ∈ B.toFinset
    knProb p (fun ω => knConnSet (latEnds V F hF) ω o Bsub ∧
      ¬ knConnSet (latEnds V F hF) ω o T) ≤ P.β := by
  classical
  intro Bsub
  let ends := latEnds V F hF
  -- Nested shells `B_j := B.expand (j * Δ)` for `j = 0, ..., R`
  let Bj : ℕ → IntBox d := fun j => B.expand (j * P.Δ)
  let BsubJ : ℕ → Finset ↥V := fun j => Finset.univ.filter fun v : ↥V => v.1 ∈ (Bj j).toFinset
  have hBsub0 : BsubJ 0 = Bsub := by
    ext v; simp [BsubJ, Bsub, Bj, IntBox.expand_zero_toFinset]
  have hBj_mono : ∀ {j₁ j₂ : ℕ}, j₁ ≤ j₂ → (Bj j₁).toFinset ⊆ (Bj j₂).toFinset :=
    fun hj => B.expand_mono (Nat.mul_le_mul_right P.Δ hj)
  have hBsubJ_mono : ∀ {j₁ j₂ : ℕ}, j₁ ≤ j₂ → BsubJ j₁ ⊆ BsubJ j₂ := by
    intro j₁ j₂ hj v hv
    simp only [BsubJ, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    exact hBj_mono hj hv
  -- Step 1: Pigeonhole layer `j_* ∈ {1, ..., R}` with `ℙ(o ↔ B_{j_*} ∧ o ↮ B_{j_* - 1}) ≤ 1 / R`
  have hpigeon : ∃ j ∈ Finset.Icc 1 P.R,
      knProb p (fun ω => knConnSet ends ω o (BsubJ j) ∧ ¬ knConnSet ends ω o (BsubJ (j - 1))) ≤
        1 / (P.R : ℝ) := by
    have hsum_le :
        ∑ j ∈ Finset.Icc 1 P.R,
          knProb p (fun ω => knConnSet ends ω o (BsubJ j) ∧
            ¬ knConnSet ends ω o (BsubJ (j - 1))) ≤ 1 := by
      simp_rw [knProb_eq_knExp]
      rw [← knExp_sum]
      simpa only [knExp_const] using knExp_mono hp (Y := fun _ => (1 : ℝ)) fun ω => by
        -- At most one `j ∈ Icc 1 R` satisfies `o ↔ B_j ∧ o ↮ B_{j-1}`
        have hpair : ∀ j₁ ∈ Finset.Icc 1 P.R, ∀ j₂ ∈ Finset.Icc 1 P.R, j₁ ≠ j₂ →
            ¬ ((knConnSet ends ω o (BsubJ j₁) ∧ ¬ knConnSet ends ω o (BsubJ (j₁ - 1))) ∧
               (knConnSet ends ω o (BsubJ j₂) ∧ ¬ knConnSet ends ω o (BsubJ (j₂ - 1)))) := by
          intro j₁ _ j₂ _ hne ⟨⟨h1, hn1⟩, ⟨h2, hn2⟩⟩
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hsub : BsubJ j₁ ⊆ BsubJ (j₂ - 1) := hBsubJ_mono (by omega)
            rcases h1 with ⟨v, hv, hcv⟩
            exact hn2 ⟨v, hsub hv, hcv⟩
          · have hsub : BsubJ j₂ ⊆ BsubJ (j₁ - 1) := hBsubJ_mono (by omega)
            rcases h2 with ⟨v, hv, hcv⟩
            exact hn1 ⟨v, hsub hv, hcv⟩
        have hcard : ((Finset.Icc 1 P.R).filter fun j =>
            knConnSet ends ω o (BsubJ j) ∧ ¬ knConnSet ends ω o (BsubJ (j - 1))).card ≤ 1 := by
          rw [Finset.card_le_one]
          intro j₁ hj₁ j₂ hj₂
          by_contra hne
          exact hpair j₁ (Finset.mem_filter.mp hj₁).1 j₂ (Finset.mem_filter.mp hj₂).1 hne
            ⟨(Finset.mem_filter.mp hj₁).2, (Finset.mem_filter.mp hj₂).2⟩
        rw [Finset.sum_boole]
        exact_mod_cast hcard
    by_contra hall
    push Not at hall
    have hne : (Finset.Icc 1 P.R).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, P.hR_pos⟩⟩
    have hlt := Finset.sum_lt_sum_of_nonempty hne fun j hj => hall j hj
    have hcardR : ((Finset.Icc 1 P.R).card : ℝ) = (P.R : ℝ) := by
      have : (Finset.Icc 1 P.R).card = P.R := by simp
      exact_mod_cast this
    have hRpos : (0 : ℝ) < (P.R : ℝ) := Nat.cast_pos.mpr P.hR_pos
    have hsum1 : ∑ _j ∈ Finset.Icc 1 P.R, (1 : ℝ) / (P.R : ℝ) = 1 := by
      rw [Finset.sum_const, nsmul_eq_mul, hcardR, mul_one_div_cancel hRpos.ne']
    linarith
  obtain ⟨j, hjIcc, hj_prob⟩ := hpigeon
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hjIcc).1
  have hjR : j ≤ P.R := (Finset.mem_Icc.mp hjIcc).2
  let B_prev : IntBox d := Bj (j - 1)
  let B_curr : IntBox d := Bj j
  have hBcurr_eq : B_curr = B_prev.expand P.Δ := by
    ext k
    · dsimp only [B_curr, B_prev, Bj, IntBox.expand]
      have hsub : (j - 1) * P.Δ + P.Δ = j * P.Δ := by
        rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hj1]
      omega
    · dsimp only [B_curr, B_prev, Bj, IntBox.expand]
      have hsub : (j - 1) * P.Δ + P.Δ = j * P.Δ := by
        rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hj1]
      omega
  have hBcurr_sub_W : B_curr.toFinset ⊆ (B.expand P.W).toFinset :=
    B.expand_mono (Nat.mul_le_mul_right P.Δ hjR)
  have hBcurr_sub_H : B_curr.toFinset ⊆ H := hBcurr_sub_W.trans hBW_H
  have hBcurr_sub_V : B_curr.toFinset ⊆ V := hBcurr_sub_H.trans hHV
  have ho_not_curr : o.1 ∉ B_curr.toFinset := fun h => ho_out (hBcurr_sub_W h)
  -- Partition relevant edges into disjoint `E_out` and `E_shell`
  let E_out : Finset ↥F := Finset.univ.filter fun e =>
    (ends e).1.1 ∉ B_curr.toFinset ∨ (ends e).2.1 ∉ B_curr.toFinset
  let shellVerts : Finset (Site d) := B_curr.toFinset \ B_prev.toFinset
  let E_shell : Finset ↥F := Finset.univ.filter fun e => e.1 ∈ latEdges shellVerts
  have hE_disj : Disjoint E_out E_shell := by
    rw [Finset.disjoint_left]
    intro e heO heS
    have hO := (Finset.mem_filter.mp heO).2
    have hS := (Finset.mem_filter.mp heS).2
    rcases mem_latEdges_iff.mp hS with ⟨x, hx, y, hy, _, hxy⟩
    have hspec := (latEnds_spec V F hF e).2
    rw [hxy, Sym2.eq_iff] at hspec
    have hxC : x ∈ B_curr.toFinset := (Finset.mem_sdiff.mp hx).1
    have hyC : y ∈ B_curr.toFinset := (Finset.mem_sdiff.mp hy).1
    dsimp only [ends] at hO
    rcases hspec with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases hO with h | h
      · exact h (by rw [← h1]; exact hxC)
      · exact h (by rw [← h2]; exact hyC)
    · rcases hO with h | h
      · exact h (by rw [← h2]; exact hyC)
      · exact h (by rw [← h1]; exact hxC)
  have hp_shell : ∀ e ∈ E_shell, p e = (P.q : ℝ) := by
    intro e he
    have hS : e.1 ∈ latEdges shellVerts := (Finset.mem_filter.mp he).2
    exact hpH e (latEdges_mono (Finset.sdiff_subset.trans hBcurr_sub_H) hS)
  -- Exterior-reached inner-boundary set `U_of η_out` depending ONLY on `η_out : ↥E_out → Bool`
  let outConfig : (↥E_out → Bool) → (↥F → Bool) :=
    fun η e => if h : e ∈ E_out then η ⟨e, h⟩ else false
  let U_of : (↥E_out → Bool) → Finset (Site d) := fun η =>
    B_curr.innerBoundary.filter fun u =>
      ∃ hu : u ∈ V, knConn ends (outConfig η) o ⟨u, hu⟩
  let U_of_ω : (↥F → Bool) → Finset (Site d) := fun ω => U_of (fun e => ω e.1)
  have hU_sub_bd : ∀ η, U_of η ⊆ B_curr.innerBoundary := fun _ => Finset.filter_subset _ _
  have hU_sub_curr : ∀ η, U_of η ⊆ B_curr.toFinset := fun η =>
    (hU_sub_bd η).trans (Finset.filter_subset _ _)
  -- Helper: `o ↔ B_prev` forces `1 ≤ |U_of_ω ω|`
  have hBprev_nonempty_U : ∀ ω, knConnSet ends ω o (BsubJ (j - 1)) → 1 ≤ (U_of_ω ω).card := by
    intro ω ⟨z, hz, hconn⟩
    have hzP : z.1 ∈ B_prev.toFinset := (Finset.mem_filter.mp hz).2
    have hΔ2 : 2 ≤ P.Δ := by unfold KNScaleParams.Δ; omega
    obtain ⟨u, _, hubd, _, _, _, _, hcou⟩ :=
      first_interior_step_of_knConn V F hF B_prev P.Δ hΔ2 ω E_out
        (fun e => by simp [E_out, ends, hBcurr_eq])
        (by rwa [← hBcurr_eq]) hzP hconn
    have huU : u.1 ∈ U_of_ω ω := by
      rw [Finset.mem_filter]
      refine ⟨by rwa [← hBcurr_eq] at hubd, u.2, ?_⟩
      convert hcou using 2
      simp [outConfig]
    exact Finset.one_le_card.mpr ⟨u.1, huU⟩
  -- TERM 1: `ℙ(o ↔ B ∧ |U| < L) ≤ 1 / ((1 - q)^{2 d L} * R) < β / 4`
  have hTerm1 : knProb p (fun ω => knConnSet ends ω o Bsub ∧ (U_of_ω ω).card < P.L) < P.β / 4 := by
    let closeEdges : Finset (Site d) → Finset ↥F := fun U =>
      E_shell.filter fun e => (ends e).1.1 ∈ U ∨ (ends e).2.1 ∈ U
    have hclose_card : ∀ U : Finset (Site d), (closeEdges U).card ≤ 2 * d * U.card := by
      intro U
      let cand : Finset (Sym2 (Site d)) :=
        U.biUnion fun u => (Finset.univ : Finset (Fin d × Bool)).image fun dir =>
          s(u, coordShift u dir.1 (stepSign dir.2))
      have hinj : (closeEdges U).card ≤ ((closeEdges U).image Subtype.val).card := by
        rw [Finset.card_image_of_injective _ Subtype.val_injective]
      have hsub : (closeEdges U).image Subtype.val ⊆ cand := by
        intro e he
        rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
        have hUmem := (Finset.mem_filter.mp he').2
        obtain ⟨hadj, heq⟩ := latEnds_spec V F hF e'
        rcases hUmem with h1 | h2
        · obtain ⟨k, b, hcb⟩ := adj_exists_dir hadj
          rw [Finset.mem_biUnion]
          refine ⟨(ends e').1.1, h1, Finset.mem_image.mpr ⟨(k, b), Finset.mem_univ _, ?_⟩⟩
          rw [← hcb, ← heq]
        · obtain ⟨k, b, hcb⟩ := adj_exists_dir hadj.symm
          rw [Finset.mem_biUnion]
          refine ⟨(ends e').2.1, h2, Finset.mem_image.mpr ⟨(k, b), Finset.mem_univ _, ?_⟩⟩
          rw [← hcb, Sym2.eq_swap, ← heq]
      have hcand_le : cand.card ≤ 2 * d * U.card := by
        calc cand.card
            ≤ ∑ u ∈ U, ((Finset.univ : Finset (Fin d × Bool)).image fun dir =>
                s(u, coordShift u dir.1 (stepSign dir.2))).card := Finset.card_biUnion_le
          _ ≤ ∑ _u ∈ U, (Finset.univ : Finset (Fin d × Bool)).card :=
                Finset.sum_le_sum fun _ _ => Finset.card_image_le
          _ = 2 * d * U.card := by
                rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_prod,
                  Fintype.card_fin, Fintype.card_bool]
                ring
      exact hinj.trans ((Finset.card_le_card hsub).trans hcand_le)
    have h1q_nonneg : 0 ≤ 1 - (P.q : ℝ) := by
      have : (P.q : ℝ) ≤ 1 := by exact_mod_cast P.hq
      linarith
    have h1q_le1 : 1 - (P.q : ℝ) ≤ 1 := by
      have : (0 : ℝ) ≤ (P.q : ℝ) := P.q.coe_nonneg
      linarith
    have hclose_prob :
        (1 - (P.q : ℝ)) ^ (2 * d * P.L) *
          knProb p (fun ω => 1 ≤ (U_of_ω ω).card ∧ (U_of_ω ω).card < P.L) ≤
        knProb p (fun ω =>
          knConnSet ends ω o (BsubJ j) ∧ ¬ knConnSet ends ω o (BsubJ (j - 1))) := by
      rw [knProb_of_sub_eq_sum E_out p (fun η => 1 ≤ (U_of η).card ∧ (U_of η).card < P.L),
        knProb_eq_sum_fix E_out p, Finset.mul_sum]
      refine Finset.sum_le_sum fun η _ => ?_
      by_cases hA : 1 ≤ (U_of η).card ∧ (U_of η).card < P.L
      · rw [ite_eq_left hA, mul_comm ((1 - (P.q : ℝ)) ^ _)]
        refine mul_le_mul_of_nonneg_left ?_ (knSubWeight_nonneg hp E_out η)
        -- Under `knFix E_out η p`, closing `closeEdges (U_of η)` forces `o ↔ B_curr ∧ o ↮ B_prev`
        have hsub_ev :
            knProb (knFix E_out η p) (fun ω => ∀ e ∈ closeEdges (U_of η), ω e = false) ≤
            knProb (knFix E_out η p)
              (fun ω => knConnSet ends ω o (BsubJ j) ∧ ¬ knConnSet ends ω o (BsubJ (j - 1))) := by
          rw [knProb_fix_congr E_out η p
            (P := fun ω => knConnSet ends ω o (BsubJ j) ∧ ¬ knConnSet ends ω o (BsubJ (j - 1)))
            (Q := fun ω => (∀ e : ↥E_out, ω e.1 = η e) ∧
              knConnSet ends ω o (BsubJ j) ∧ ¬ knConnSet ends ω o (BsubJ (j - 1)))
            (fun ω hω => ⟨fun h => ⟨hω, h⟩, fun h => h.2⟩)]
          rw [knProb_fix_congr E_out η p
            (P := fun ω => ∀ e ∈ closeEdges (U_of η), ω e = false)
            (Q := fun ω => (∀ e : ↥E_out, ω e.1 = η e) ∧
              ∀ e ∈ closeEdges (U_of η), ω e = false)
            (fun ω hω => ⟨fun h => ⟨hω, h⟩, fun h => h.2⟩)]
          refine knProb_mono (knFix_bounds hp E_out η) fun ω ⟨hmatch, hclosed⟩ => ⟨hmatch, ?_, ?_⟩
          · -- `1 ≤ |U_of η|` gives a vertex in `B_curr` reachable via `E_out`
            obtain ⟨u, hu⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hA.1)
            have huC : u ∈ B_curr.toFinset := hU_sub_curr η hu
            rcases (Finset.mem_filter.mp hu).2 with ⟨huV, hconn_out⟩
            refine ⟨⟨u, huV⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huC⟩, ?_⟩
            refine knConn_mono (fun e he => ?_) hconn_out
            dsimp only [outConfig] at he
            split_ifs at he with heO
            exact (hmatch ⟨e, heO⟩).trans he
          · -- Closing `closeEdges (U_of η)` blocks every path from `o` to `B_prev`
            rintro ⟨z, hz, hconn⟩
            have hzP : z.1 ∈ B_prev.toFinset := (Finset.mem_filter.mp hz).2
            have hΔ2 : 2 ≤ P.Δ := by unfold KNScaleParams.Δ; omega
            obtain ⟨u, w, hubd, huS, hwS, hadj, ⟨hmem, hopen⟩, hcou⟩ :=
              first_interior_step_of_knConn V F hF B_prev P.Δ hΔ2 ω E_out
                (fun e => by simp [E_out, ends, hBcurr_eq])
                (by rwa [← hBcurr_eq]) hzP hconn
            have huU : u.1 ∈ U_of η := by
              rw [Finset.mem_filter]
              refine ⟨by rwa [← hBcurr_eq] at hubd, u.2, ?_⟩
              convert hcou using 2
              rename_i e
              by_cases heO : e ∈ E_out
              · simp [outConfig, heO, hmatch ⟨e, heO⟩]
              · simp [outConfig, heO]
            have he_shell : (⟨s(u.1, w.1), hmem⟩ : ↥F) ∈ E_shell := by
              rw [Finset.mem_filter]
              refine ⟨Finset.mem_univ _, latEdges_mem_of_adj ?_ ?_ hadj⟩
              · rwa [← hBcurr_eq] at huS
              · rwa [← hBcurr_eq] at hwS
            have he_close : (⟨s(u.1, w.1), hmem⟩ : ↥F) ∈ closeEdges (U_of η) := by
              rw [Finset.mem_filter]
              refine ⟨he_shell, ?_⟩
              have hspec := (latEnds_spec V F hF ⟨s(u.1, w.1), hmem⟩).2
              rw [Sym2.eq_iff] at hspec
              dsimp only [ends]
              rcases hspec with ⟨h1, _⟩ | ⟨h2, _⟩
              · left; rw [← h1]; exact huU
              · right; rw [← h2]; exact huU
            have hc := hclosed _ he_close
            rw [hopen] at hc; cases hc
        have hprod : knProb (knFix E_out η p) (fun ω => ∀ e ∈ closeEdges (U_of η), ω e = false) =
            (1 - (P.q : ℝ)) ^ (closeEdges (U_of η)).card := by
          rw [knProb_allClosed]
          calc ∏ e ∈ closeEdges (U_of η), (1 - knFix E_out η p e)
              = ∏ _e ∈ closeEdges (U_of η), (1 - (P.q : ℝ)) := by
                  refine Finset.prod_congr rfl fun e he => ?_
                  have heS : e ∈ E_shell := (Finset.mem_filter.mp he).1
                  have heNotO : e ∉ E_out := Finset.disjoint_right.mp hE_disj heS
                  simp [knFix, heNotO, hp_shell e heS]
            _ = (1 - (P.q : ℝ)) ^ (closeEdges (U_of η)).card := by rw [Finset.prod_const]
        have hpow : (1 - (P.q : ℝ)) ^ (2 * d * P.L) ≤
            (1 - (P.q : ℝ)) ^ (closeEdges (U_of η)).card :=
          pow_le_pow_of_le_one h1q_nonneg h1q_le1
            ((hclose_card (U_of η)).trans (Nat.mul_le_mul_left _ hA.2.le))
        exact hpow.trans (hprod ▸ hsub_ev)
      · rw [ite_eq_right hA, mul_zero]
        exact mul_nonneg (knSubWeight_nonneg hp E_out η) (knProb_nonneg (knFix_bounds hp E_out η) _)
    have hmono1 : knProb p (fun ω => knConnSet ends ω o Bsub ∧ (U_of_ω ω).card < P.L) ≤
        knProb p (fun ω => 1 ≤ (U_of_ω ω).card ∧ (U_of_ω ω).card < P.L) := by
      refine knProb_mono hp fun ω ⟨hB, hlt⟩ => ⟨?_, hlt⟩
      have hBprev : knConnSet ends ω o (BsubJ (j - 1)) := by
        rcases hB with ⟨v, hv, hcv⟩
        rw [← hBsub0] at hv
        exact ⟨v, hBsubJ_mono (Nat.zero_le _) hv, hcv⟩
      exact hBprev_nonempty_U ω hBprev
    have hq_lt1R : (P.q : ℝ) < 1 := by exact_mod_cast P.hq_lt1
    have hpos_c : 0 < (1 - (P.q : ℝ)) ^ (2 * d * P.L) := pow_pos (by linarith) _
    have hRpos : (0 : ℝ) < (P.R : ℝ) := Nat.cast_pos.mpr P.hR_pos
    have hmul_le : (1 - (P.q : ℝ)) ^ (2 * d * P.L) *
        knProb p (fun ω => knConnSet ends ω o Bsub ∧ (U_of_ω ω).card < P.L) ≤ 1 / (P.R : ℝ) :=
      (mul_le_mul_of_nonneg_left hmono1 hpos_c.le).trans (hclose_prob.trans hj_prob)
    have hle_div :
        knProb p (fun ω => knConnSet ends ω o Bsub ∧ (U_of_ω ω).card < P.L) ≤
          1 / ((1 - (P.q : ℝ)) ^ (2 * d * P.L) * (P.R : ℝ)) := by
      rw [le_div_iff₀ (mul_pos hpos_c hRpos)]
      have h2 := mul_le_mul_of_nonneg_right hmul_le hRpos.le
      rw [one_div_mul_cancel hRpos.ne'] at h2
      linarith
    exact lt_of_le_of_lt hle_div P.hR_close
  -- Seed definitions on `B_curr.innerBoundary`:
  let seedBox : Site d → Finset (Site d) := fun u =>
    (IntBox.cube (seedCenter B_curr P.m u) P.m).toFinset
  have hwide_curr : ∀ k, B_curr.lo k + (P.m : ℤ) ≤ B_curr.hi k - (P.m : ℤ) := by
    intro k
    rw [hBcurr_eq]
    dsimp only [IntBox.expand, KNScaleParams.Δ]
    have := B_prev.le k; omega
  have hseedBox_sub_shell : ∀ u ∈ B_curr.innerBoundary, seedBox u ⊆ shellVerts := by
    intro u hu
    rw [Finset.subset_sdiff]
    refine ⟨seedBox_subset_box hwide_curr u, ?_⟩
    dsimp only [seedBox]
    rw [hBcurr_eq] at hu ⊢
    exact seedBox_disjoint_inner hu
  have hseedCenter_mem_curr :
      ∀ u ∈ B_curr.innerBoundary, seedCenter B_curr P.m u ∈ B_curr.toFinset :=
    fun u _ => seedBox_subset_box hwide_curr u (by
      rw [IntBox.mem_cube_toFinset]; intro k; omega)
  have hseedCenter_mem_V : ∀ u ∈ B_curr.innerBoundary, seedCenter B_curr P.m u ∈ V :=
    fun u hu => hBcurr_sub_V (hseedCenter_mem_curr u hu)
  have hseedEdges_sub_shell : ∀ u ∈ B_curr.innerBoundary,
      latEdges (seedBox u) ⊆ F := fun u hu =>
    (latEdges_mono ((hseedBox_sub_shell u hu).trans (Finset.sdiff_subset.trans hBcurr_sub_H))).trans
      hHF
  let seedEdgeSet : Site d → Finset ↥F := fun u =>
    E_shell.filter fun e => e.1 ∈ latEdges (seedBox u)
  have hseedEdgeSet_card : ∀ u ∈ B_curr.innerBoundary,
      (seedEdgeSet u).card = (latEdges (boxFinset d P.m)).card := by
    intro u hu
    have himg : (seedEdgeSet u).image Subtype.val = latEdges (seedBox u) := by
      ext e
      simp only [Finset.mem_image, seedEdgeSet, E_shell, Finset.mem_filter, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨e', ⟨_, he'⟩, rfl⟩; exact he'
      · intro he
        have heF : e ∈ F := hseedEdges_sub_shell u hu he
        exact ⟨⟨e, heF⟩, ⟨latEdges_mono (hseedBox_sub_shell u hu) he, he⟩, rfl⟩
    rw [← Finset.card_image_of_injective (seedEdgeSet u) Subtype.val_injective, himg]
    dsimp only [seedBox]
    rw [IntBox.cube_toFinset_eq_image_boxFinset, card_latEdges_image_add]
  let OpenSeed : Site d → (↥F → Bool) → Prop := fun u ω =>
    ∀ e ∈ seedEdgeSet u, ω e = true
  have hOpenSeed_prob : ∀ u ∈ B_curr.innerBoundary, knProb p (OpenSeed u) = P.cm := by
    intro u hu
    dsimp only [OpenSeed, KNScaleParams.cm]
    rw [knProb_allOpen]
    calc ∏ e ∈ seedEdgeSet u, p e
        = ∏ _e ∈ seedEdgeSet u, (P.q : ℝ) :=
            Finset.prod_congr rfl fun e he => hp_shell e (Finset.mem_filter.mp he).1
      _ = (P.q : ℝ) ^ (seedEdgeSet u).card := Finset.prod_const _
      _ = (P.q : ℝ) ^ (latEdges (boxFinset d P.m)).card := by rw [hseedEdgeSet_card u hu]
  -- `GoodSeedSub u η_shell`: conditional probability given `η_shell` that `seedCenter u ↔ T`
  -- is at least `1 - τ`
  let GoodSeedSub : ∀ u ∈ B_curr.innerBoundary, (↥E_shell → Bool) → Prop := fun u hu η =>
    1 - P.τ ≤ knProb (knFix E_shell η p)
      (fun ω => knConnSet ends ω ⟨seedCenter B_curr P.m u, hseedCenter_mem_V u hu⟩ T)
  -- Per-seed Markov + FKG bound: `ℙ(OpenSeed u ∧ ¬ GoodSeed u) ≤ (γ / τ) * c_m`
  have hBadSeed_prob : ∀ u (hu : u ∈ B_curr.innerBoundary),
      knProb p (fun ω => OpenSeed u ω ∧ ¬ GoodSeedSub u hu (fun e => ω e.1)) ≤
        (P.γ / P.τ) * P.cm := by
    intro u hu
    let a := seedCenter B_curr P.m u
    have haW : a ∈ (B.expand P.W).toFinset := hBcurr_sub_W (hseedCenter_mem_curr u hu)
    have haV : a ∈ V := hseedCenter_mem_V u hu
    obtain ⟨ℓ, hℓ, i, s, σ, hHsub, hTsub⟩ := hreach a haW
    have hmℓ : P.m ≤ ℓ := by rcases hℓ with rfl | rfl <;> have := P.hmr <;> omega
    have hVsub : (boxFinset d ℓ).image (a + ·) ⊆ V := hHsub.trans hHV
    have hFsub : latEdges ((boxFinset d ℓ).image (a + ·)) ⊆ F :=
      (latEdges_mono hHsub).trans hHF
    have hpq_box : ∀ e : ↥F, e.1 ∈ latEdges ((boxFinset d ℓ).image (a + ·)) → p e = (P.q : ℝ) :=
      fun e he => hpH e (latEdges_mono hHsub he)
    let ReachBox : (↥F → Bool) → Prop := fun ω =>
      ∃ x ∈ boxFinset d P.m, ∃ hx : a + x ∈ V, knConnSet ends ω ⟨a + x, hx⟩ T
    have hReach_prob : 1 - P.γ ≤ knProb p ReachBox :=
      (P.horth ℓ hℓ i s σ).trans
        (knProb_translated_orthantReach_ge hmℓ i s σ V F hF p hp P.q P.hq a hVsub hFsub
          hpq_box T hTsub)
    -- Harris–FKG on increasing events `OpenSeed u` and `ReachBox`
    have hfkg : knProb p (OpenSeed u) * knProb p ReachBox ≤
        knProb p (fun ω => OpenSeed u ω ∧ ReachBox ω) := by
      rw [knProb_eq_knExp, knProb_eq_knExp, knProb_eq_knExp]
      have h := knHarris_fkg p hp
        (fun ω => if OpenSeed u ω then (1 : ℝ) else 0)
        (fun ω => if ReachBox ω then (1 : ℝ) else 0)
        (fun ω₁ ω₂ hω => by
          by_cases h1 : OpenSeed u ω₁
          · rw [ite_eq_left h1, ite_eq_left (fun e he => hω e (h1 e he))]
          · rw [ite_eq_right h1]; split_ifs <;> norm_num)
        (fun ω₁ ω₂ hω => by
          by_cases h1 : ReachBox ω₁
          · rcases h1 with ⟨x, hx, hax, hc⟩
            rw [ite_eq_left ⟨x, hx, hax, hc⟩, ite_eq_left ⟨x, hx, hax, knConnSet_mono hω hc⟩]
          · rw [ite_eq_right h1]; split_ifs <;> norm_num)
      refine h.trans (le_of_eq ?_)
      congr 1; funext ω
      by_cases h1 : OpenSeed u ω <;> by_cases h2 : ReachBox ω <;> simp [h1, h2]
    -- When `OpenSeed u` holds, `a` connects to every `a + x` (`x ∈ B(m)`), so `ReachBox → a ↔ T`
    have hOpen_and_Reach : knProb p (fun ω => OpenSeed u ω ∧ ReachBox ω) ≤
        knProb p (fun ω => OpenSeed u ω ∧ knConnSet ends ω ⟨a, haV⟩ T) := by
      refine knProb_mono hp fun ω ⟨hO, x, hx, hax, t, htT, hxt⟩ => ⟨hO, t, htT, ?_⟩
      have hbox_sub_V : (IntBox.cube a P.m).toFinset ⊆ V :=
        (hseedBox_sub_shell u hu).trans (Finset.sdiff_subset.trans hBcurr_sub_V)
      have hbox_allOpen : ∀ e : ↥F, e.1 ∈ latEdges (IntBox.cube a P.m).toFinset → ω e = true := by
        intro e he
        refine hO e (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, he⟩)
        exact latEdges_mono (hseedBox_sub_shell u hu) he
      have ha_in : a ∈ (IntBox.cube a P.m).toFinset := by
        rw [IntBox.mem_cube_toFinset]; intro k; omega
      have hax_in : a + x ∈ (IntBox.cube a P.m).toFinset := by
        rw [IntBox.cube_toFinset_eq_image_boxFinset]
        exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
      have hconn_a_ax := IntBox.knConn_of_allOpen (IntBox.cube a P.m) V F hF hbox_sub_V
        (hseedEdges_sub_shell u hu) ω hbox_allOpen ha_in hax_in
      exact knConn_trans hconn_a_ax hxt
    -- Deduce `ℙ(OpenSeed u ∧ a ↮ T) ≤ γ * c_m`
    have hOpen_fail : knProb p (fun ω => OpenSeed u ω ∧ ¬ knConnSet ends ω ⟨a, haV⟩ T) ≤
        P.γ * P.cm := by
      have hsplit : knProb p (fun ω => OpenSeed u ω ∧ ¬ knConnSet ends ω ⟨a, haV⟩ T) =
          knProb p (OpenSeed u) -
            knProb p (fun ω => OpenSeed u ω ∧ knConnSet ends ω ⟨a, haV⟩ T) := by
        rw [knProb_eq_knExp, knProb_eq_knExp, knProb_eq_knExp, ← knExp_sub]
        congr 1; funext ω
        by_cases h1 : OpenSeed u ω <;> by_cases h2 : knConnSet ends ω ⟨a, haV⟩ T <;> simp [h1, h2]
      rw [hsplit, hOpenSeed_prob u hu]
      have h1 : P.cm * (1 - P.γ) ≤
          knProb p (fun ω => OpenSeed u ω ∧ knConnSet ends ω ⟨a, haV⟩ T) := by
        have hmul := mul_le_mul_of_nonneg_left hReach_prob P.cm_pos.le
        rw [hOpenSeed_prob u hu] at hfkg
        exact hmul.trans (hfkg.trans hOpen_and_Reach)
      linarith
    -- Apply `knProb_sub_markov_fix` on `E_shell`
    let OpenSub : (↥E_shell → Bool) → Prop := fun η =>
      ∀ e : ↥E_shell, e.1 ∈ seedEdgeSet u → η e = true
    have hOpen_iff : ∀ ω, OpenSeed u ω ↔ OpenSub (fun e => ω e.1) := fun ω => by
      constructor
      · intro h e he; exact h e.1 he
      · intro h e he; exact h ⟨e, (Finset.mem_filter.mp he).1⟩ he
    have hNotGood_iff : ∀ η : ↥E_shell → Bool,
        ¬ GoodSeedSub u hu η ↔
          P.τ < knProb (knFix E_shell η p) (fun ω => ¬ knConnSet ends ω ⟨a, haV⟩ T) := by
      intro η
      dsimp only [GoodSeedSub]
      rw [knProb_compl, not_le]
      constructor <;> intro h <;> linarith
    have hmk := knProb_sub_markov_fix hp E_shell OpenSub
      (fun ω => ¬ knConnSet ends ω ⟨a, haV⟩ T) (τ := P.τ)
    have hEq1 : knProb p (fun ω => OpenSeed u ω ∧ ¬ GoodSeedSub u hu (fun e => ω e.1)) =
        knProb p (fun ω => OpenSub (fun e => ω e.1) ∧
          P.τ < knProb (knFix E_shell (fun e => ω e.1) p)
            (fun ω' => ¬ knConnSet ends ω' ⟨a, haV⟩ T)) := by
      congr 1; funext ω; exact propext (and_congr (hOpen_iff ω) (hNotGood_iff _))
    have hEq2 : knProb p (fun ω => OpenSub (fun e => ω e.1) ∧ ¬ knConnSet ends ω ⟨a, haV⟩ T) =
        knProb p (fun ω => OpenSeed u ω ∧ ¬ knConnSet ends ω ⟨a, haV⟩ T) := by
      congr 1; funext ω; exact propext (and_congr (hOpen_iff ω).symm Iff.rfl)
    rw [← hEq1, hEq2] at hmk
    rw [div_mul_eq_mul_div, le_div_iff₀ P.hτ_pos]
    linarith [hmk.trans hOpen_fail]
  -- Deterministic `K₁`-element `> s₀`-separated subset `I_of η_out ⊆ U_of η_out` when `|U| ≥ L`
  have hex_I : ∀ η : ↥E_out → Bool, P.L ≤ (U_of η).card →
      ∃ I : Finset (Site d), I ⊆ U_of η ∧ I.card = P.K₁ ∧
        Set.Pairwise (I : Set (Site d)) (siteSeparated P.s₀) := by
    intro η hL
    obtain ⟨I₀, hI₀sub, hI₀sep, hI₀card⟩ := exists_spaced_subset_ge_div P.s₀ (U_of η)
    have hpos_pow : 0 < (2 * P.s₀ + 1) ^ d := pow_pos (by omega) d
    have hK₁_le : P.K₁ ≤ I₀.card :=
      Nat.le_of_mul_le_mul_left (hL.trans hI₀card) hpos_pow
    obtain ⟨I, hII₀, hIcard⟩ := Finset.exists_subset_card_eq hK₁_le
    exact ⟨I, hII₀.trans hI₀sub, hIcard, hI₀sep.mono (Finset.coe_subset.mpr hII₀)⟩
  let I_of : (↥E_out → Bool) → Finset (Site d) := fun η =>
    if h : P.L ≤ (U_of η).card then (hex_I η h).choose else ∅
  have hI_spec : ∀ η, P.L ≤ (U_of η).card →
      I_of η ⊆ U_of η ∧ (I_of η).card = P.K₁ ∧
        Set.Pairwise (I_of η : Set (Site d)) (siteSeparated P.s₀) := by
    intro η hL
    dsimp only [I_of]
    rw [dite_eq_left hL]
    exact (hex_I η hL).choose_spec
  let μ₀ : ℝ := (P.K₁ : ℝ) * P.cm
  have hμ₀_pos : 0 < μ₀ := mul_pos (Nat.cast_pos.mpr P.hK₁_pos) P.cm_pos
  -- TERM 2 (Binomial Chebyshev): `ℙ(|U| ≥ L ∧ |{u ∈ I_of : OpenSeed u}| < μ₀ / 2) < β / 4`
  have hTerm2 :
      knProb p (fun ω => P.L ≤ (U_of_ω ω).card ∧
        (((I_of (fun e => ω e.1)).filter fun u => OpenSeed u ω).card : ℝ) < μ₀ / 2) <
      P.β / 4 := by
    have hcond : knProb p (fun ω => P.L ≤ (U_of_ω ω).card ∧
        (((I_of (fun e => ω e.1)).filter fun u => OpenSeed u ω).card : ℝ) < μ₀ / 2) ≤
        (4 / μ₀) * knProb p (fun ω => P.L ≤ (U_of_ω ω).card) := by
      have hEq := knProb_and_fix_eq_sum E_out p (fun η => P.L ≤ (U_of η).card)
        (fun ω => (((I_of (fun e => ω e.1)).filter fun u => OpenSeed u ω).card : ℝ) < μ₀ / 2)
      rw [knProb_of_sub_eq_sum E_out p (fun η => P.L ≤ (U_of η).card), Finset.mul_sum]
      change knProb p (fun ω => P.L ≤ (U_of (fun e => ω e.1)).card ∧
        (((I_of (fun e => ω e.1)).filter fun u => OpenSeed u ω).card : ℝ) < μ₀ / 2) ≤ _
      rw [hEq]
      refine Finset.sum_le_sum fun η _ => ?_
      by_cases hL : P.L ≤ (U_of η).card
      · rw [ite_eq_left hL, ite_eq_left hL, mul_comm (4 / μ₀)]
        refine mul_le_mul_of_nonneg_left ?_ (knSubWeight_nonneg hp E_out η)
        rw [knProb_fix_congr E_out η p
          (Q := fun ω => (((I_of η).filter fun u => OpenSeed u ω).card : ℝ) < μ₀ / 2)
          (fun ω hω => by
            have hfun : (fun e : ↥E_out => ω e.1) = η := funext hω
            rw [hfun])]
        obtain ⟨hIsub, hIcard, hIsep⟩ := hI_spec η hL
        have hdisjF : Set.Pairwise (I_of η : Set (Site d))
            (fun u₁ u₂ => Disjoint (seedEdgeSet u₁) (seedEdgeSet u₂)) := by
          intro u₁ hu₁ u₂ hu₂ hne
          have h1 := hU_sub_curr η (hIsub hu₁)
          have h2 := hU_sub_curr η (hIsub hu₂)
          have hd := seedBox_latEdges_disjoint_of_separated h1 h2 (hIsep hu₁ hu₂ hne)
          rw [Finset.disjoint_left] at hd ⊢
          intro e he1 he2
          exact hd (Finset.mem_filter.mp he1).2 (Finset.mem_filter.mp he2).2
        have hdepO : ∀ u ∈ I_of η, ∀ ω₁ ω₂,
            (∀ e ∈ seedEdgeSet u, ω₁ e = ω₂ e) → (OpenSeed u ω₁ ↔ OpenSeed u ω₂) := by
          intro u _ ω₁ ω₂ h; exact forall₂_congr fun e he => by rw [h e he]
        have hprobO : ∀ u ∈ I_of η, knProb (knFix E_out η p) (OpenSeed u) = P.cm := by
          intro u hu
          have hcomp := knProb_fix_of_dependsOn_compl E_out η p (OpenSeed u) fun ω₁ ω₂ h =>
            forall₂_congr fun e he => by
              have hnotO : e ∉ E_out :=
                Finset.disjoint_right.mp hE_disj (Finset.mem_filter.mp he).1
              rw [h e hnotO]
          rw [hcomp]
          exact hOpenSeed_prob u (hU_sub_bd η (hIsub hu))
        have hcheb := knProb_binomial_chebyshev (knFix_bounds hp E_out η)
          (I_of η) seedEdgeSet OpenSeed P.cm hdisjF hdepO hprobO P.cm_pos
          (by rw [hIcard]; exact P.hK₁_pos)
        simpa only [hIcard, μ₀] using hcheb
      · rw [ite_eq_right hL, ite_eq_right hL, mul_zero]
    have hle1 : knProb p (fun ω => P.L ≤ (U_of_ω ω).card) ≤ 1 := knProb_le_one hp _
    have hpos4 : 0 ≤ 4 / μ₀ := div_nonneg (by norm_num) hμ₀_pos.le
    have h4 : 4 / μ₀ < P.β / 4 := P.hK₁_cheb
    exact lt_of_le_of_lt (hcond.trans (by nlinarith)) h4
  -- TERM 3 (Markov on `N_bad`): `ℙ(|U| ≥ L ∧ |{u ∈ I_of : BadAt u}| ≥ μ₀ / 2) < β / 4`
  let BadAt : Site d → (↥F → Bool) → Prop := fun u ω =>
    ∃ hu : u ∈ B_curr.innerBoundary, OpenSeed u ω ∧ ¬ GoodSeedSub u hu (fun e => ω e.1)
  have hTerm3 :
      knProb p (fun ω => P.L ≤ (U_of_ω ω).card ∧
        μ₀ / 2 ≤ (((I_of (fun e => ω e.1)).filter fun u => BadAt u ω).card : ℝ)) <
      P.β / 4 := by
    have hcond :
        knProb p (fun ω => P.L ≤ (U_of_ω ω).card ∧
          μ₀ / 2 ≤ (((I_of (fun e => ω e.1)).filter fun u => BadAt u ω).card : ℝ)) ≤
        (2 * P.γ / P.τ) * knProb p (fun ω => P.L ≤ (U_of_ω ω).card) := by
      have hEq := knProb_and_fix_eq_sum E_out p (fun η => P.L ≤ (U_of η).card)
        (fun ω => μ₀ / 2 ≤ (((I_of (fun e => ω e.1)).filter fun u => BadAt u ω).card : ℝ))
      rw [knProb_of_sub_eq_sum E_out p (fun η => P.L ≤ (U_of η).card), Finset.mul_sum]
      change knProb p (fun ω => P.L ≤ (U_of (fun e => ω e.1)).card ∧
        μ₀ / 2 ≤ (((I_of (fun e => ω e.1)).filter fun u => BadAt u ω).card : ℝ)) ≤ _
      rw [hEq]
      refine Finset.sum_le_sum fun η _ => ?_
      by_cases hL : P.L ≤ (U_of η).card
      · rw [ite_eq_left hL, ite_eq_left hL, mul_comm (2 * P.γ / P.τ)]
        refine mul_le_mul_of_nonneg_left ?_ (knSubWeight_nonneg hp E_out η)
        rw [knProb_fix_congr E_out η p
          (Q := fun ω => μ₀ / 2 ≤ (((I_of η).filter fun u => BadAt u ω).card : ℝ))
          (fun ω hω => by
            have hfun : (fun e : ↥E_out => ω e.1) = η := funext hω
            rw [hfun])]
        obtain ⟨hIsub, hIcard, _⟩ := hI_spec η hL
        have hmk := knMarkov (knFix_bounds hp E_out η)
          (fun ω => (((I_of η).filter fun u => BadAt u ω).card : ℝ))
          (fun _ => Nat.cast_nonneg _) (μ₀ / 2)
        have hexp_eq :
            knExp (knFix E_out η p) (fun ω => (((I_of η).filter fun u => BadAt u ω).card : ℝ)) =
              ∑ u ∈ I_of η, knProb (knFix E_out η p) (BadAt u) := by
          simp_rw [knProb_eq_knExp]
          rw [← knExp_sum]
          congr 1; funext ω
          rw [Finset.card_filter, Nat.cast_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          split_ifs <;> simp
        have hBad_indep : ∀ u ∈ I_of η,
            knProb (knFix E_out η p) (BadAt u) ≤ (P.γ / P.τ) * P.cm := by
          intro u hu
          have hubd : u ∈ B_curr.innerBoundary := hU_sub_bd η (hIsub hu)
          have hdep_compl : ∀ ω₁ ω₂, (∀ e, e ∉ E_out → ω₁ e = ω₂ e) →
              (BadAt u ω₁ ↔ BadAt u ω₂) := by
            intro ω₁ ω₂ h
            have hsh : (fun e : ↥E_shell => ω₁ e.1) = (fun e : ↥E_shell => ω₂ e.1) :=
              funext fun e => h e.1 (Finset.disjoint_right.mp hE_disj e.2)
            dsimp only [BadAt]
            refine exists_congr fun hu' => and_congr ?_ ?_
            · exact forall₂_congr fun e he => by
                rw [h e (Finset.disjoint_right.mp hE_disj (Finset.mem_filter.mp he).1)]
            · rw [hsh]
          rw [knProb_fix_of_dependsOn_compl E_out η p (BadAt u) hdep_compl]
          have hEqB :
              BadAt u = (fun ω => OpenSeed u ω ∧ ¬ GoodSeedSub u hubd (fun e => ω e.1)) := by
            funext ω; exact propext ⟨fun ⟨_, h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨hubd, h1, h2⟩⟩
          rw [hEqB]
          exact hBadSeed_prob u hubd
        have hsum_le :
            knExp (knFix E_out η p) (fun ω => (((I_of η).filter fun u => BadAt u ω).card : ℝ)) ≤
              μ₀ * (P.γ / P.τ) := by
          rw [hexp_eq]
          calc ∑ u ∈ I_of η, knProb (knFix E_out η p) (BadAt u)
              ≤ ∑ _u ∈ I_of η, (P.γ / P.τ) * P.cm := Finset.sum_le_sum hBad_indep
            _ = (I_of η).card * ((P.γ / P.τ) * P.cm) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ = μ₀ * (P.γ / P.τ) := by rw [hIcard]; dsimp only [μ₀]; ring
        have hbound := hmk.trans hsum_le
        have hpos2 : 0 < μ₀ / 2 := half_pos hμ₀_pos
        have h1 : knProb (knFix E_out η p)
            (fun ω => μ₀ / 2 ≤ (((I_of η).filter fun u => BadAt u ω).card : ℝ)) ≤
            (μ₀ * (P.γ / P.τ)) / (μ₀ / 2) :=
          (le_div_iff₀' hpos2).mpr hbound
        have hsimp : (μ₀ * (P.γ / P.τ)) / (μ₀ / 2) = 2 * P.γ / P.τ := by
          field_simp [hμ₀_pos.ne', P.hτ_pos.ne']
        rwa [hsimp] at h1
      · rw [ite_eq_right hL, ite_eq_right hL, mul_zero]
    have hle1 : knProb p (fun ω => P.L ≤ (U_of_ω ω).card) ≤ 1 := knProb_le_one hp _
    have hpos3 : 0 ≤ 2 * P.γ / P.τ := div_nonneg (by linarith [P.hγ_pos]) P.hτ_pos.le
    exact lt_of_le_of_lt (hcond.trans (by nlinarith)) P.hγ_tau
  -- TERM 4 (Kozma–Nitzan failure comparison conditioned on `E_shell`)
  let Agood : (↥E_shell → Bool) → Finset ↥V := fun η =>
    Finset.univ.filter fun v : ↥V =>
      ∃ u ∈ B_curr.innerBoundary,
        seedCenter B_curr P.m u = v.1 ∧
        1 - P.τ ≤ knProb (knFix E_shell η p) (fun ω => knConnSet ends ω v T)
  have hTerm4 :
      knProb p (fun ω => knConnSet ends ω o (Agood (fun e => ω e.1)) ∧
        ¬ knConnSet ends ω o T) < P.β / 4 := by
    have hle :
        knProb p (fun ω => knConnSet ends ω o (Agood (fun e => ω e.1)) ∧
          ¬ knConnSet ends ω o T) ≤ P.τ := by
      rw [knProb_eq_sum_fix E_shell p]
      calc ∑ η : ↥E_shell → Bool, knSubWeight E_shell p η *
              knProb (knFix E_shell η p)
                (fun ω => knConnSet ends ω o (Agood (fun e => ω e.1)) ∧
                  ¬ knConnSet ends ω o T)
          ≤ ∑ η : ↥E_shell → Bool, knSubWeight E_shell p η * P.τ := by
            refine Finset.sum_le_sum fun η _ =>
              mul_le_mul_of_nonneg_left ?_ (knSubWeight_nonneg hp E_shell η)
            rw [knProb_fix_congr E_shell η p
              (Q := fun ω => knConnSet ends ω o (Agood η) ∧ ¬ knConnSet ends ω o T)
              (fun ω hω => by
                have hfun : (fun e : ↥E_shell => ω e.1) = η := funext hω
                rw [hfun])]
            by_cases hne : (Agood η).Nonempty
            · exact kozmaNitzan_failure_comparison_of_le ends (knFix_bounds hp E_shell η) o hne T
                fun v hv => by
                  rcases (Finset.mem_filter.mp hv).2 with ⟨_, _, _, hge⟩
                  exact hge
            · rw [Finset.not_nonempty_iff_eq_empty] at hne
              have hzero : knProb (knFix E_shell η p)
                  (fun ω => knConnSet ends ω o (Agood η) ∧ ¬ knConnSet ends ω o T) = 0 := by
                rw [hne, knProb_eq_knExp]
                have hf : (fun ω => if knConnSet ends ω o ∅ ∧ ¬ knConnSet ends ω o T
                    then (1 : ℝ) else 0) = fun _ => 0 := by
                  funext ω; simp [knConnSet]
                rw [hf, knExp_const]
              rw [hzero]; exact P.hτ_pos.le
        _ = P.τ := by rw [← Finset.sum_mul, knSubWeight_sum_eq_one, one_mul]
    exact lt_of_le_of_lt hle P.hτ_lt
  -- Combine all 4 terms via deterministic case exhaustion
  have hcover : ∀ ω, (knConnSet ends ω o Bsub ∧ ¬ knConnSet ends ω o T) →
      (knConnSet ends ω o Bsub ∧ (U_of_ω ω).card < P.L) ∨
      (P.L ≤ (U_of_ω ω).card ∧
        (((I_of (fun e => ω e.1)).filter fun u => OpenSeed u ω).card : ℝ) < μ₀ / 2) ∨
      (P.L ≤ (U_of_ω ω).card ∧
        μ₀ / 2 ≤ (((I_of (fun e => ω e.1)).filter fun u => BadAt u ω).card : ℝ)) ∨
      (knConnSet ends ω o (Agood (fun e => ω e.1)) ∧ ¬ knConnSet ends ω o T) := by
    intro ω ⟨hB, hnT⟩
    by_cases hU : (U_of_ω ω).card < P.L
    · exact Or.inl ⟨hB, hU⟩
    · have hL : P.L ≤ (U_of_ω ω).card := Nat.le_of_not_lt hU
      let η_out : ↥E_out → Bool := fun e => ω e.1
      by_cases hOpen_lt : (((I_of η_out).filter fun u => OpenSeed u ω).card : ℝ) < μ₀ / 2
      · exact Or.inr (Or.inl ⟨hL, hOpen_lt⟩)
      · by_cases hBad_ge : μ₀ / 2 ≤ (((I_of η_out).filter fun u => BadAt u ω).card : ℝ)
        · exact Or.inr (Or.inr (Or.inl ⟨hL, hBad_ge⟩))
        · refine Or.inr (Or.inr (Or.inr ⟨?_, hnT⟩))
          -- `N_bad < μ₀ / 2 ≤ N_open`, so some `u ∈ I_of η_out` has `OpenSeed u ω ∧ ¬ BadAt u ω`
          have hlt_card : ((I_of η_out).filter fun u => BadAt u ω).card <
              ((I_of η_out).filter fun u => OpenSeed u ω).card := by
            have hR : (((I_of η_out).filter fun u => BadAt u ω).card : ℝ) <
                (((I_of η_out).filter fun u => OpenSeed u ω).card : ℝ) := by linarith
            exact_mod_cast hR
          have hnot_sub : ¬ ((I_of η_out).filter fun u => OpenSeed u ω) ⊆
              ((I_of η_out).filter fun u => BadAt u ω) := fun hsub =>
            (not_le_of_gt hlt_card) (Finset.card_le_card hsub)
          rw [Finset.not_subset] at hnot_sub
          obtain ⟨u, huOpen, huNotBad⟩ := hnot_sub
          have huI : u ∈ I_of η_out := (Finset.mem_filter.mp huOpen).1
          have hOpen_u : OpenSeed u ω := (Finset.mem_filter.mp huOpen).2
          have huU : u ∈ U_of η_out := (hI_spec η_out hL).1 huI
          have hubd : u ∈ B_curr.innerBoundary := hU_sub_bd η_out huU
          have hGood_u : GoodSeedSub u hubd (fun e => ω e.1) := by
            by_contra hnG
            exact huNotBad (Finset.mem_filter.mpr ⟨huI, hubd, hOpen_u, hnG⟩)
          let a := seedCenter B_curr P.m u
          have haV : a ∈ V := hseedCenter_mem_V u hubd
          refine ⟨⟨a, haV⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, hubd, rfl, hGood_u⟩, ?_⟩
          -- `o ↔ u` (via `E_out`) and `u ↔ a` (via `OpenSeed u`)
          rcases (Finset.mem_filter.mp huU).2 with ⟨huV, hcou⟩
          have hou : knConn ends ω o ⟨u, huV⟩ := by
            refine knConn_mono (fun e he => ?_) hcou
            dsimp only [outConfig, η_out] at he
            split_ifs at he with heO
            exact he
          have hbox_sub_V : (IntBox.cube a P.m).toFinset ⊆ V :=
            (hseedBox_sub_shell u hubd).trans (Finset.sdiff_subset.trans hBcurr_sub_V)
          have hbox_allOpen :
              ∀ e : ↥F, e.1 ∈ latEdges (IntBox.cube a P.m).toFinset → ω e = true := by
            intro e he
            refine hOpen_u e
              (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, he⟩)
            exact latEdges_mono (hseedBox_sub_shell u hubd) he
          have hu_in_S : u ∈ (IntBox.cube a P.m).toFinset :=
            mem_seedBox_self B_curr P.m (hU_sub_curr η_out huU)
          have ha_in_S : a ∈ (IntBox.cube a P.m).toFinset := by
            rw [IntBox.mem_cube_toFinset]; intro k; omega
          have hua := IntBox.knConn_of_allOpen (IntBox.cube a P.m) V F hF hbox_sub_V
            (hseedEdges_sub_shell u hubd) ω hbox_allOpen hu_in_S ha_in_S
          exact knConn_trans hou hua
  have hunion :
      knProb p (fun ω => knConnSet ends ω o Bsub ∧ ¬ knConnSet ends ω o T) ≤
        knProb p (fun ω => knConnSet ends ω o Bsub ∧ (U_of_ω ω).card < P.L) +
        knProb p (fun ω => P.L ≤ (U_of_ω ω).card ∧
          (((I_of (fun e => ω e.1)).filter fun u => OpenSeed u ω).card : ℝ) < μ₀ / 2) +
        knProb p (fun ω => P.L ≤ (U_of_ω ω).card ∧
          μ₀ / 2 ≤ (((I_of (fun e => ω e.1)).filter fun u => BadAt u ω).card : ℝ)) +
        knProb p (fun ω => knConnSet ends ω o (Agood (fun e => ω e.1)) ∧
          ¬ knConnSet ends ω o T) := by
    let E1 : (↥F → Bool) → Prop := fun ω => knConnSet ends ω o Bsub ∧ (U_of_ω ω).card < P.L
    let E2 : (↥F → Bool) → Prop := fun ω => P.L ≤ (U_of_ω ω).card ∧
      (((I_of (fun e => ω e.1)).filter fun u => OpenSeed u ω).card : ℝ) < μ₀ / 2
    let E3 : (↥F → Bool) → Prop := fun ω => P.L ≤ (U_of_ω ω).card ∧
      μ₀ / 2 ≤ (((I_of (fun e => ω e.1)).filter fun u => BadAt u ω).card : ℝ)
    let E4 : (↥F → Bool) → Prop := fun ω =>
      knConnSet ends ω o (Agood (fun e => ω e.1)) ∧ ¬ knConnSet ends ω o T
    have h1 := knProb_mono hp hcover
    have h2 := knProb_or_le hp E1 (fun ω => E2 ω ∨ E3 ω ∨ E4 ω)
    have h3 := knProb_or_le hp E2 (fun ω => E3 ω ∨ E4 ω)
    have h4 := knProb_or_le hp E3 E4
    linarith
  linarith

end CoreExtension

/-! ## C. Coarse cubes and the `(d + 6)`-step Relay Lemma -/

section CoarseRelay

/-- Shift vector `(12 r + 1) • e_dir` between adjacent coarse cubes along coordinate `dir`. -/
def coarseStep {d : ℕ} (r : ℕ) (dir : Fin d) : Site d :=
  fun k => if k = dir then (12 * r + 1 : ℤ) else 0

/-- Coarse cube `Q(c) = c + [-6 r, 6 r]^d`. -/
def coarseCube {d : ℕ} (r : ℕ) (c : Site d) : IntBox d :=
  IntBox.cube c (6 * r)

/-- Inner target box `I(c) = c + [-2 r, 2 r]^d`. -/
def innerBox {d : ℕ} (r : ℕ) (c : Site d) : IntBox d :=
  IntBox.cube c (2 * r)

/-- Contiguous two-cube fresh region `Q(c) ∪ Q(c + coarseStep r dir)` as an `IntBox`. -/
def twoCubeBox {d : ℕ} (r : ℕ) (c : Site d) (dir : Fin d) : IntBox d where
  lo k := c k - (6 * r : ℤ)
  hi k := c k + (if k = dir then (18 * r + 1 : ℤ) else (6 * r : ℤ))
  le k := by split_ifs <;> omega

lemma twoCubeBox_eq_union {d : ℕ} (r : ℕ) (c : Site d) (dir : Fin d) :
    (twoCubeBox r c dir).toFinset =
      (coarseCube r c).toFinset ∪ (coarseCube r (c + coarseStep r dir)).toFinset := by
  ext x
  simp only [IntBox.mem_toFinset, Finset.mem_union, coarseCube, IntBox.cube, twoCubeBox,
    Pi.add_apply, coarseStep]
  constructor
  · intro hx
    by_cases hdir : x dir ≤ c dir + (6 * r : ℤ)
    · left
      intro k
      have hk := hx k
      by_cases h : k = dir
      · subst h; simp only [↓reduceIte] at hk; push_cast at hk ⊢; omega
      · simp only [h, ↓reduceIte] at hk; push_cast at hk ⊢; omega
    · right
      intro k
      have hk := hx k
      by_cases h : k = dir
      · subst h; simp only [↓reduceIte] at hk ⊢; push_cast at hk ⊢; omega
      · simp only [h, ↓reduceIte] at hk ⊢; push_cast at hk ⊢; omega
  · rintro (h | h) k <;> have hk := h k <;> by_cases hkd : k = dir
    · subst hkd; simp only [↓reduceIte]; push_cast at hk ⊢; omega
    · simp only [hkd, ↓reduceIte]; push_cast at hk ⊢; omega
    · subst hkd; simp only [↓reduceIte] at hk ⊢; push_cast at hk ⊢; omega
    · simp only [hkd, ↓reduceIte] at hk ⊢; push_cast at hk ⊢; omega

/-- Helper: contracting `d` coordinates from `D_0 = c' + [-(2r+M₀), 2r+M₀]^d` down to
`I(c') = c' + [-2r, 2r]^d` in `d` steps of scale `r`, entirely inside the single coarse cube
`coarseCube P.r c'`. -/
private lemma kn_contraction_relay {d : ℕ} (P : KNScaleParams d)
    (V : Finset (Site d)) (F : Finset (Sym2 (Site d))) (hF : F ⊆ latEdges V)
    (p : ↥F → ℝ) (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1)
    (c' : Site d)
    (hHV : (coarseCube P.r c').toFinset ⊆ V)
    (hHF : latEdges (coarseCube P.r c').toFinset ⊆ F)
    (hpH : ∀ e : ↥F, e.1 ∈ latEdges (coarseCube P.r c').toFinset → p e = (P.q : ℝ))
    (o : ↥V) (ho_out : o.1 ∉ (coarseCube P.r c').toFinset) :
    let M₀ := 6 * P.W + 1
    let D0sub : Finset ↥V :=
      Finset.univ.filter fun v : ↥V => v.1 ∈ (IntBox.cube c' (2 * P.r + M₀)).toFinset
    let IendSub : Finset ↥V :=
      Finset.univ.filter fun v : ↥V => v.1 ∈ (innerBox P.r c').toFinset
    knProb p (fun ω => knConnSet (latEnds V F hF) ω o D0sub ∧
      ¬ knConnSet (latEnds V F hF) ω o IendSub) ≤ (d : ℝ) * P.β := by
  classical
  intro M₀ D0sub IendSub
  let ends := latEnds V F hF
  let H := (coarseCube P.r c').toFinset
  let Ds : ℕ → IntBox d := fun s =>
    { lo := fun j => c' j - if j.1 < s then ((P.r + M₀ + s * P.W : ℕ) : ℤ)
                            else ((2 * P.r + M₀ + s * P.W : ℕ) : ℤ)
      hi := fun j => c' j + if j.1 < s then ((P.r + M₀ + s * P.W : ℕ) : ℤ)
                            else ((2 * P.r + M₀ + s * P.W : ℕ) : ℤ)
      le := fun j => by split_ifs <;> omega }
  let Dsub : ℕ → Finset ↥V := fun s =>
    Finset.univ.filter fun v : ↥V => v.1 ∈ (Ds s).toFinset
  have hD0 : Dsub 0 = D0sub := by
    ext v
    simp only [Dsub, D0sub, Finset.mem_filter, Finset.mem_univ, true_and, Ds,
      IntBox.mem_toFinset, IntBox.cube]
    refine forall_congr' fun j => ?_
    simp only [Nat.not_lt_zero, ↓reduceIte, zero_mul, add_zero]
  have hMd_nat : M₀ + d * P.W ≤ P.r := by
    have hW : (2 * d + 20) * P.W + 20 ≤ P.r := P.hr_W
    have hmul : (d + 6) * P.W ≤ (2 * d + 20) * P.W := Nat.mul_le_mul_right P.W (by omega)
    have hrew : 6 * P.W + d * P.W = (d + 6) * P.W := by ring
    dsimp only [M₀]; omega
  have hDd_sub : Dsub d ⊆ IendSub := by
    intro v hv
    simp only [Dsub, IendSub, Finset.mem_filter, Finset.mem_univ, true_and, Ds,
      innerBox, IntBox.mem_toFinset, IntBox.cube] at hv ⊢
    intro j
    have hj := hv j
    simp only [j.2, ↓reduceIte] at hj
    have hle : ((P.r + M₀ + d * P.W : ℕ) : ℤ) ≤ ((2 * P.r : ℕ) : ℤ) := by
      exact_mod_cast (show P.r + M₀ + d * P.W ≤ 2 * P.r by omega)
    omega
  have hstep : ∀ s : ℕ, s < d →
      knProb p (fun ω => knConnSet ends ω o (Dsub s) ∧ ¬ knConnSet ends ω o (Dsub (s + 1))) ≤
        P.β := by
    intro s hs
    have hRs_nat : M₀ + (s + 1) * P.W ≤ P.r := by
      have h1 : (s + 1) * P.W ≤ d * P.W := Nat.mul_le_mul_right P.W hs
      omega
    have hD1_step : ((P.r + M₀ + s * P.W : ℕ) : ℤ) + (P.W : ℤ) =
        ((P.r + M₀ + (s + 1) * P.W : ℕ) : ℤ) := by push_cast; ring
    have hD2_step : ((2 * P.r + M₀ + s * P.W : ℕ) : ℤ) + (P.W : ℤ) =
        ((2 * P.r + M₀ + (s + 1) * P.W : ℕ) : ℤ) := by push_cast; ring
    have hD1_eq : ((P.r + M₀ + (s + 1) * P.W : ℕ) : ℤ) =
        (P.r : ℤ) + ((M₀ + (s + 1) * P.W : ℕ) : ℤ) := by push_cast; ring
    have hD2_eq : ((2 * P.r + M₀ + (s + 1) * P.W : ℕ) : ℤ) =
        2 * (P.r : ℤ) + ((M₀ + (s + 1) * P.W : ℕ) : ℤ) := by push_cast; ring
    have hRs_z : ((M₀ + (s + 1) * P.W : ℕ) : ℤ) ≤ (P.r : ℤ) := by exact_mod_cast hRs_nat
    have hBW_H : ((Ds s).expand P.W).toFinset ⊆ H := by
      intro x hx
      rw [IntBox.mem_expand] at hx
      dsimp only [H, coarseCube]
      rw [IntBox.mem_cube_toFinset]
      intro j
      have hj := hx j
      dsimp only [Ds] at hj
      push_cast
      split_ifs at hj <;> omega
    have hreach_s : ∀ a ∈ ((Ds s).expand P.W).toFinset,
        ∃ (ℓ : ℕ), (ℓ = P.r ∨ ℓ = 2 * P.r) ∧
        ∃ (i : Fin d) (sb : Bool) (σ : Fin d → Bool),
          (boxFinset d ℓ).image (a + ·) ⊆ H ∧
          ∀ y ∈ orthantFace d ℓ i sb σ, ∃ hy : a + y ∈ V, (⟨a + y, hy⟩ : ↥V) ∈ Dsub (s + 1) := by
      intro a ha
      rw [IntBox.mem_expand] at ha
      let k₀ : Fin d := ⟨s, hs⟩
      let sb : Bool := decide (a k₀ ≤ c' k₀)
      let σ : Fin d → Bool := fun j => decide (a j ≤ c' j)
      have himg_H : (boxFinset d P.r).image (a + ·) ⊆ H := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
        rw [mem_boxFinset] at hy
        dsimp only [H, coarseCube]
        rw [IntBox.mem_cube_toFinset]
        intro j
        have haj := ha j
        have hyj : (y j).natAbs ≤ P.r := hy j
        dsimp only [Ds] at haj
        simp only [Pi.add_apply]
        push_cast
        split_ifs at haj <;> omega
      refine ⟨P.r, Or.inl rfl, k₀, sb, σ, himg_H, ?_⟩
      intro y hy
      have hyB : a + y ∈ (Ds (s + 1)).toFinset := by
        rw [mem_orthantFace_iff] at hy
        rw [IntBox.mem_toFinset]
        intro j
        have haj := ha j
        have hyj_abs : (y j).natAbs ≤ P.r := hy.1 j
        by_cases hjk : j = k₀
        · subst hjk
          have hyk := hy.2.1
          have hnotlt : ¬ k₀.1 < s := by simp [k₀]
          have hlt1 : k₀.1 < s + 1 := by simp [k₀]
          dsimp only [Ds] at haj ⊢
          simp only [hnotlt, hlt1, ↓reduceIte, Pi.add_apply] at haj ⊢
          by_cases hle : a k₀ ≤ c' k₀
          · have : sb = true := by simp [sb, hle]
            rw [this, stepSign] at hyk; simp only [↓reduceIte, one_mul] at hyk
            omega
          · have : sb = false := by simp [sb, hle]
            rw [this, stepSign] at hyk
            simp only [Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul] at hyk
            omega
        · have hyj_orth := hy.2.2 j hjk
          have hne_s : j.1 ≠ s := fun hEq => hjk (Fin.ext hEq)
          have hlt_iff : j.1 < s + 1 ↔ j.1 < s := by omega
          dsimp only [Ds] at haj ⊢
          simp only [hlt_iff, Pi.add_apply] at haj ⊢
          by_cases hle : a j ≤ c' j
          · have hσ : σ j = true := by simp [σ, hle]
            rw [hσ, stepSign] at hyj_orth; simp only [↓reduceIte, one_mul] at hyj_orth
            split_ifs at haj ⊢ <;> omega
          · have hσ : σ j = false := by simp [σ, hle]
            rw [hσ, stepSign] at hyj_orth
            simp only [Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul] at hyj_orth
            split_ifs at haj ⊢ <;> omega
      have hay_H : a + y ∈ H :=
        himg_H (Finset.mem_image.mpr ⟨y, mem_boxFinset.mpr (mem_orthantFace_iff.mp hy).1, rfl⟩)
      exact ⟨hHV hay_H, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyB⟩⟩
    exact kn_extension_lemma P V F hF p hp H hHV hHF hpH o (Ds s) hBW_H
      (fun h => ho_out (hBW_H h)) (Dsub (s + 1)) hreach_s
  -- Telescope over `s ∈ Finset.range d`
  have hcov : ∀ ω, (knConnSet ends ω o D0sub ∧ ¬ knConnSet ends ω o IendSub) →
      ∃ s ∈ Finset.range d, knConnSet ends ω o (Dsub s) ∧ ¬ knConnSet ends ω o (Dsub (s + 1)) := by
    intro ω ⟨h0, hnEnd⟩
    have h0' : knConnSet ends ω o (Dsub 0) := by rwa [hD0]
    have hnd : ¬ knConnSet ends ω o (Dsub d) := fun ⟨v, hv, hcv⟩ => hnEnd ⟨v, hDd_sub hv, hcv⟩
    by_contra hall
    push Not at hall
    have hind : ∀ s ≤ d, knConnSet ends ω o (Dsub s) := by
      intro s
      induction s with
      | zero => intro _; exact h0'
      | succ s ih =>
        intro hs
        exact hall s (Finset.mem_range.mpr hs) (ih (by omega))
    exact hnd (hind d le_rfl)
  calc knProb p (fun ω => knConnSet ends ω o D0sub ∧ ¬ knConnSet ends ω o IendSub)
      ≤ knProb p (fun ω => ∃ s ∈ Finset.range d,
          knConnSet ends ω o (Dsub s) ∧ ¬ knConnSet ends ω o (Dsub (s + 1))) :=
        knProb_mono hp hcov
    _ ≤ ∑ s ∈ Finset.range d,
          knProb p (fun ω => knConnSet ends ω o (Dsub s) ∧ ¬ knConnSet ends ω o (Dsub (s + 1))) :=
        knProb_bexists_le hp (Finset.range d) _
    _ ≤ ∑ _s ∈ Finset.range d, P.β :=
        Finset.sum_le_sum fun s hs => hstep s (Finset.mem_range.mp hs)
    _ = (d : ℝ) * P.β := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- **Coarse-Cube Relay Lemma (`d + 6` steps):**
for any center `c`, direction `dir`, and vertex `o ∉ Q(c) ∪ Q(c + coarseStep r dir)` where all
edges in `Q(c) ∪ Q(c + coarseStep r dir)` have fresh weight `q`,
`knProb p (o ↔ I(c) ∧ o ↮ I(c + coarseStep r dir)) ≤ (d + 6) * β`. -/
theorem kn_relay_lemma {d : ℕ} (P : KNScaleParams d)
    (V : Finset (Site d)) (F : Finset (Sym2 (Site d))) (hF : F ⊆ latEdges V)
    (p : ↥F → ℝ) (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1)
    (c : Site d) (dir : Fin d)
    (hHV : (twoCubeBox P.r c dir).toFinset ⊆ V)
    (hHF : latEdges (twoCubeBox P.r c dir).toFinset ⊆ F)
    (hpH : ∀ e : ↥F, e.1 ∈ latEdges (twoCubeBox P.r c dir).toFinset → p e = (P.q : ℝ))
    (o : ↥V) (ho_out : o.1 ∉ (twoCubeBox P.r c dir).toFinset) :
    let Istart : Finset ↥V := Finset.univ.filter fun v : ↥V => v.1 ∈ (innerBox P.r c).toFinset
    let Iend : Finset ↥V :=
      Finset.univ.filter fun v : ↥V => v.1 ∈ (innerBox P.r (c + coarseStep P.r dir)).toFinset
    knProb p (fun ω => knConnSet (latEnds V F hF) ω o Istart ∧
      ¬ knConnSet (latEnds V F hF) ω o Iend) ≤ ((d : ℝ) + 6) * P.β := by
  classical
  intro Istart Iend
  let ends := latEnds V F hF
  let H := (twoCubeBox P.r c dir).toFinset
  let c' := c + coarseStep P.r dir
  let M₀ := 6 * P.W + 1
  -- 6 translation boxes `Bt t` (`t = 0..6`)
  let Bt : ℕ → IntBox d := fun t =>
    { lo := fun j => c j + (if j = dir then ((2 * t * P.r : ℕ) : ℤ) else 0) -
        ((2 * P.r + t * P.W : ℕ) : ℤ)
      hi := fun j => c j + (if j = dir then ((2 * t * P.r : ℕ) : ℤ) else 0) +
        ((2 * P.r + t * P.W : ℕ) : ℤ)
      le := fun j => by split_ifs <;> omega }
  let Bsub : ℕ → Finset ↥V := fun t => Finset.univ.filter fun v : ↥V => v.1 ∈ (Bt t).toFinset
  let D0sub : Finset ↥V :=
    Finset.univ.filter fun v : ↥V => v.1 ∈ (IntBox.cube c' (2 * P.r + M₀)).toFinset
  have hB0 : Bsub 0 = Istart := by
    ext v
    simp only [Bsub, Istart, Finset.mem_filter, Finset.mem_univ, true_and, Bt, innerBox,
      IntBox.mem_toFinset, IntBox.cube]
    refine forall_congr' fun j => ?_
    split_ifs <;> simp
  have hB6_sub : Bsub 6 ⊆ D0sub := by
    intro v hv
    simp only [Bsub, D0sub, Finset.mem_filter, Finset.mem_univ, true_and, Bt,
      IntBox.mem_toFinset, IntBox.cube, c', Pi.add_apply, coarseStep, M₀] at hv ⊢
    intro j
    have hj := hv j
    by_cases hjd : j = dir
    · subst hjd; simp only [↓reduceIte] at hj ⊢; push_cast at hj ⊢; omega
    · simp only [hjd, ↓reduceIte, add_zero] at hj ⊢; push_cast at hj ⊢; omega
  have hW : (2 * d + 20) * P.W + 20 ≤ P.r := P.hr_W
  have htrans_step : ∀ t : ℕ, t < 6 →
      knProb p (fun ω => knConnSet ends ω o (Bsub t) ∧ ¬ knConnSet ends ω o (Bsub (t + 1))) ≤
        P.β := by
    intro t ht
    have hWt_nat : (t + 1) * P.W ≤ P.r := by
      have h1 : (t + 1) * P.W ≤ (2 * d + 20) * P.W := Nat.mul_le_mul_right P.W (by omega)
      omega
    have hBt_step : ((2 * P.r + t * P.W : ℕ) : ℤ) + (P.W : ℤ) =
        ((2 * P.r + (t + 1) * P.W : ℕ) : ℤ) := by push_cast; ring
    have hBt_ge : 2 * (P.r : ℤ) ≤ ((2 * P.r + (t + 1) * P.W : ℕ) : ℤ) := by
      exact_mod_cast (show 2 * P.r ≤ 2 * P.r + (t + 1) * P.W by omega)
    have hBt_le : ((2 * P.r + (t + 1) * P.W : ℕ) : ℤ) ≤ 3 * (P.r : ℤ) := by
      exact_mod_cast (show 2 * P.r + (t + 1) * P.W ≤ 3 * P.r by omega)
    have hsh_le : ((2 * t * P.r : ℕ) : ℤ) ≤ 10 * (P.r : ℤ) := by
      exact_mod_cast (show 2 * t * P.r ≤ 10 * P.r from Nat.mul_le_mul_right P.r (by omega))
    have hsh_step : ((2 * t * P.r : ℕ) : ℤ) + 2 * (P.r : ℤ) =
        ((2 * (t + 1) * P.r : ℕ) : ℤ) := by push_cast; ring
    have hBW_H : ((Bt t).expand P.W).toFinset ⊆ H := by
      intro x hx
      rw [IntBox.mem_expand] at hx
      dsimp only [H]
      rw [IntBox.mem_toFinset]
      intro j
      have hj := hx j
      dsimp only [Bt, twoCubeBox] at hj ⊢
      by_cases hjd : j = dir
      · subst hjd; simp only [↓reduceIte] at hj ⊢; omega
      · simp only [hjd, ↓reduceIte, add_zero] at hj ⊢; omega
    have hreach_t : ∀ a ∈ ((Bt t).expand P.W).toFinset,
        ∃ (ℓ : ℕ), (ℓ = P.r ∨ ℓ = 2 * P.r) ∧
        ∃ (i : Fin d) (sb : Bool) (σ : Fin d → Bool),
          (boxFinset d ℓ).image (a + ·) ⊆ H ∧
          ∀ y ∈ orthantFace d ℓ i sb σ, ∃ hy : a + y ∈ V, (⟨a + y, hy⟩ : ↥V) ∈ Bsub (t + 1) := by
      intro a ha
      rw [IntBox.mem_expand] at ha
      let σ : Fin d → Bool := fun j => decide (a j ≤ c j)
      have himg_H : (boxFinset d (2 * P.r)).image (a + ·) ⊆ H := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
        rw [mem_boxFinset] at hy
        dsimp only [H]
        rw [IntBox.mem_toFinset]
        intro j
        have haj := ha j
        have hyj : (y j).natAbs ≤ 2 * P.r := hy j
        dsimp only [Bt, twoCubeBox] at haj ⊢
        simp only [Pi.add_apply]
        by_cases hjd : j = dir
        · subst hjd; simp only [↓reduceIte] at haj ⊢; omega
        · simp only [hjd, ↓reduceIte, add_zero] at haj ⊢; omega
      refine ⟨2 * P.r, Or.inr rfl, dir, true, σ, himg_H, ?_⟩
      intro y hy
      have hay_B : a + y ∈ (Bt (t + 1)).toFinset := by
        rw [mem_orthantFace_iff] at hy
        rw [IntBox.mem_toFinset]
        intro j
        have haj := ha j
        have hyj_abs : (y j).natAbs ≤ 2 * P.r := hy.1 j
        by_cases hjd : j = dir
        · subst hjd
          have hyd := hy.2.1
          simp only [stepSign, ↓reduceIte, one_mul] at hyd
          dsimp only [Bt] at haj ⊢
          simp only [↓reduceIte, Pi.add_apply] at haj ⊢
          push_cast at hyd
          omega
        · have hyj_orth := hy.2.2 j hjd
          dsimp only [Bt] at haj ⊢
          simp only [hjd, ↓reduceIte, add_zero, Pi.add_apply] at haj ⊢
          by_cases hle : a j ≤ c j
          · have hσ : σ j = true := by simp [σ, hle]
            rw [hσ, stepSign] at hyj_orth; simp only [↓reduceIte, one_mul] at hyj_orth
            omega
          · have hσ : σ j = false := by simp [σ, hle]
            rw [hσ, stepSign] at hyj_orth
            simp only [Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul] at hyj_orth
            omega
      have hay_H : a + y ∈ H :=
        himg_H (Finset.mem_image.mpr ⟨y, mem_boxFinset.mpr (mem_orthantFace_iff.mp hy).1, rfl⟩)
      exact ⟨hHV hay_H, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hay_B⟩⟩
    exact kn_extension_lemma P V F hF p hp H hHV hHF hpH o (Bt t) hBW_H
      (fun h => ho_out (hBW_H h)) (Bsub (t + 1)) hreach_t
  -- Contraction part (`d` steps inside `coarseCube P.r c' ⊆ H`)
  have hQc'_sub : (coarseCube P.r c').toFinset ⊆ H := by
    rw [show H = (coarseCube P.r c).toFinset ∪ (coarseCube P.r c').toFinset from
      twoCubeBox_eq_union P.r c dir]
    exact Finset.subset_union_right
  have hcontr : knProb p (fun ω => knConnSet ends ω o D0sub ∧ ¬ knConnSet ends ω o Iend) ≤
      (d : ℝ) * P.β :=
    kn_contraction_relay P V F hF p hp c' (hQc'_sub.trans hHV)
      ((latEdges_mono hQc'_sub).trans hHF)
      (fun e he => hpH e (latEdges_mono hQc'_sub he))
      o (fun h => ho_out (hQc'_sub h))
  -- Telescope 6 translation steps + contraction
  have htrans_all : knProb p (fun ω => knConnSet ends ω o Istart ∧ ¬ knConnSet ends ω o D0sub) ≤
      6 * P.β := by
    have hcov : ∀ ω, (knConnSet ends ω o Istart ∧ ¬ knConnSet ends ω o D0sub) →
        ∃ t ∈ Finset.range 6,
          knConnSet ends ω o (Bsub t) ∧ ¬ knConnSet ends ω o (Bsub (t + 1)) := by
      intro ω ⟨h0, hn6⟩
      have h0' : knConnSet ends ω o (Bsub 0) := by rwa [hB0]
      have hn6' : ¬ knConnSet ends ω o (Bsub 6) := fun ⟨v, hv, hcv⟩ => hn6 ⟨v, hB6_sub hv, hcv⟩
      by_contra hall
      push Not at hall
      have hind : ∀ t ≤ 6, knConnSet ends ω o (Bsub t) := by
        intro t
        induction t with
        | zero => intro _; exact h0'
        | succ t ih =>
          intro ht
          exact hall t (Finset.mem_range.mpr ht) (ih (by omega))
      exact hn6' (hind 6 le_rfl)
    calc knProb p (fun ω => knConnSet ends ω o Istart ∧ ¬ knConnSet ends ω o D0sub)
        ≤ knProb p (fun ω => ∃ t ∈ Finset.range 6,
            knConnSet ends ω o (Bsub t) ∧ ¬ knConnSet ends ω o (Bsub (t + 1))) :=
          knProb_mono hp hcov
      _ ≤ ∑ t ∈ Finset.range 6,
            knProb p (fun ω => knConnSet ends ω o (Bsub t) ∧ ¬ knConnSet ends ω o (Bsub (t + 1))) :=
          knProb_bexists_le hp (Finset.range 6) _
      _ ≤ ∑ _t ∈ Finset.range 6, P.β :=
          Finset.sum_le_sum fun t ht => htrans_step t (Finset.mem_range.mp ht)
      _ = 6 * P.β := by simp
  have hsplit : knProb p (fun ω => knConnSet ends ω o Istart ∧ ¬ knConnSet ends ω o Iend) ≤
      knProb p (fun ω => knConnSet ends ω o Istart ∧ ¬ knConnSet ends ω o D0sub) +
      knProb p (fun ω => knConnSet ends ω o D0sub ∧ ¬ knConnSet ends ω o Iend) := by
    refine (knProb_mono hp fun ω ⟨h1, h2⟩ => ?_).trans (knProb_or_le hp _ _)
    by_cases hD : knConnSet ends ω o D0sub
    · exact Or.inr ⟨hD, h2⟩
    · exact Or.inl ⟨h1, hD⟩
  linarith

/-- **Root Relay Lemma (`d + 7` steps):** at the origin `c = 0`, if the seed box `B(m)` is forced
open on `E_seed = latEdges (boxFinset d m)` (while all other edges of `Q(0) ∪ Q(coarseStep r dir)`
have weight `q`), then `0` fails to reach `I(coarseStep r dir)` with probability at most
`(d + 7) * β`. -/
theorem kn_root_relay_lemma {d : ℕ} (P : KNScaleParams d)
    (V : Finset (Site d)) (F : Finset (Sym2 (Site d))) (hF : F ⊆ latEdges V)
    (p : ↥F → ℝ) (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1)
    (dir : Fin d)
    (hHV : (twoCubeBox P.r (origin d) dir).toFinset ⊆ V)
    (hHF : latEdges (twoCubeBox P.r (origin d) dir).toFinset ⊆ F)
    (hpH : ∀ e : ↥F, e.1 ∈ latEdges (twoCubeBox P.r (origin d) dir).toFinset →
      (e.1 ∈ latEdges (boxFinset d P.m) → p e = 1) ∧
      (e.1 ∉ latEdges (boxFinset d P.m) → p e = (P.q : ℝ))) :
    let h0V : origin d ∈ V := hHV (by
      rw [IntBox.mem_toFinset]; intro k; simp only [twoCubeBox, origin]
      split_ifs <;> omega)
    let Iend : Finset ↥V :=
      Finset.univ.filter fun v : ↥V =>
        v.1 ∈ (innerBox P.r (origin d + coarseStep P.r dir)).toFinset
    knProb p (fun ω => ¬ knConnSet (latEnds V F hF) ω ⟨origin d, h0V⟩ Iend) ≤
      ((d : ℝ) + 7) * P.β := by
  classical
  intro h0V Iend
  let ends := latEnds V F hF
  let o : ↥V := ⟨origin d, h0V⟩
  let H := (twoCubeBox P.r (origin d) dir).toFinset
  let c' := origin d + coarseStep P.r dir
  let M₀ := 6 * P.W + 1
  have hW : (2 * d + 20) * P.W + 20 ≤ P.r := P.hr_W
  have hW_ge_m : 2 * P.m + 3 ≤ P.W := by
    have hR1 : 1 ≤ P.R := P.hR_pos
    calc 2 * P.m + 3 = 1 * P.Δ := by simp [KNScaleParams.Δ]
      _ ≤ P.R * P.Δ := Nat.mul_le_mul_right P.Δ hR1
  have hm_lt_r : P.m + 1 + 10 * P.W ≤ P.r := by
    have h20 : 20 * P.W ≤ (2 * d + 20) * P.W := Nat.mul_le_mul_right P.W (by omega)
    omega
  -- Positive half of `H` strictly disjoint from `B(m)` and from `origin d`
  let Hpos : Finset (Site d) := H.filter fun x => (P.m : ℤ) + 1 ≤ x dir
  have hHpos_sub_H : Hpos ⊆ H := Finset.filter_subset _ _
  have hHpos_sub_V : Hpos ⊆ V := hHpos_sub_H.trans hHV
  have hHpos_sub_F : latEdges Hpos ⊆ F := (latEdges_mono hHpos_sub_H).trans hHF
  have hp_Hpos : ∀ e : ↥F, e.1 ∈ latEdges Hpos → p e = (P.q : ℝ) := by
    intro e he
    have heH : e.1 ∈ latEdges H := latEdges_mono hHpos_sub_H he
    refine (hpH e heH).2 ?_
    intro hem
    rcases mem_latEdges_iff.mp he with ⟨x, hx, _, _, _, heq⟩
    rcases mem_latEdges_iff.mp hem with ⟨a, ha, b, hb, _, heq2⟩
    have hxdir : (P.m : ℤ) + 1 ≤ x dir := (Finset.mem_filter.mp hx).2
    rw [heq2, Sym2.eq_iff] at heq
    have ha_le : (a dir).natAbs ≤ P.m := (mem_boxFinset.mp ha) dir
    have hb_le : (b dir).natAbs ≤ P.m := (mem_boxFinset.mp hb) dir
    rcases heq with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> omega
  have h0_not_Hpos : origin d ∉ Hpos := by
    intro h0
    have hdir := (Finset.mem_filter.mp h0).2
    simp only [origin] at hdir; omega
  -- 7 root boxes `Rt 0..6`: `dir` moves `2r → 3r → 4r → 6r → 8r → 10r → 12r`
  let rShift : ℕ → ℕ := fun t =>
    match t with
    | 0 => 2
    | 1 => 3
    | 2 => 4
    | 3 => 6
    | 4 => 8
    | 5 => 10
    | _ => 12
  let Rt : ℕ → IntBox d := fun t =>
    { lo := fun j => if j = dir then ((rShift t * P.r : ℕ) : ℤ) - ((t * P.W : ℕ) : ℤ)
                     else -((2 * P.r + t * P.W : ℕ) : ℤ)
      hi := fun j => if j = dir then ((rShift t * P.r : ℕ) : ℤ) + ((t * P.W : ℕ) : ℤ)
                     else ((2 * P.r + t * P.W : ℕ) : ℤ)
      le := fun j => by split_ifs <;> omega }
  let Rsub : ℕ → Finset ↥V := fun t => Finset.univ.filter fun v : ↥V => v.1 ∈ (Rt t).toFinset
  let D0sub : Finset ↥V :=
    Finset.univ.filter fun v : ↥V => v.1 ∈ (IntBox.cube c' (2 * P.r + M₀)).toFinset
  -- Step 0: Direct orthant-face reach from `0` to `Rsub 0` under `p` (`≤ γ ≤ β`)
  have hStep0 : knProb p (fun ω => ¬ knConnSet ends ω o (Rsub 0)) ≤ P.β := by
    let E_seed : Finset ↥F := Finset.univ.filter fun e : ↥F => e.1 ∈ latEdges (boxFinset d P.m)
    let pq : ↥F → ℝ := fun e => if e.1 ∈ latEdges H then (P.q : ℝ) else p e
    have hpq_b : ∀ e, 0 ≤ pq e ∧ pq e ≤ 1 := by
      intro e; dsimp only [pq]
      split_ifs
      · exact ⟨P.q.coe_nonneg, by exact_mod_cast P.hq⟩
      · exact hp e
    have hBm_sub_H : boxFinset d P.m ⊆ H := by
      intro x hx
      dsimp only [H]
      rw [IntBox.mem_toFinset]
      intro k
      have hxk : (x k).natAbs ≤ P.m := (mem_boxFinset.mp hx) k
      simp only [twoCubeBox, origin]; split_ifs <;> omega
    have hp_eq_fix : p = knFix E_seed (fun _ => true) pq := by
      funext e
      dsimp only [knFix, pq]
      by_cases he : e ∈ E_seed
      · rw [dite_eq_left he]
        simp only [↓reduceIte]
        have hem : e.1 ∈ latEdges (boxFinset d P.m) := (Finset.mem_filter.mp he).2
        exact (hpH e (latEdges_mono hBm_sub_H hem)).1 hem
      · rw [dite_eq_right he]
        by_cases heH : e.1 ∈ latEdges H
        · rw [ite_eq_left heH]
          have hnm : e.1 ∉ latEdges (boxFinset d P.m) := fun hm =>
            he (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
          exact (hpH e heH).2 hnm
        · rw [ite_eq_right heH]
    -- Under `pq`, `ℙ_{pq}(B(m) ↔ Rsub 0) ≥ 1 - γ`
    have hB2r_sub_H : (boxFinset d (2 * P.r)).image (origin d + ·) ⊆ H := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
      dsimp only [H]
      rw [IntBox.mem_toFinset]
      intro k
      have hyk : (y k).natAbs ≤ 2 * P.r := (mem_boxFinset.mp hy) k
      simp only [twoCubeBox, origin, Pi.add_apply]; split_ifs <;> omega
    let Reach0 : (↥F → Bool) → Prop := fun ω =>
      ∃ x ∈ boxFinset d P.m, ∃ hx : origin d + x ∈ V, knConnSet ends ω ⟨origin d + x, hx⟩ (Rsub 0)
    have hReach0 : 1 - P.γ ≤ knProb pq Reach0 := by
      refine (P.horth (2 * P.r) (Or.inr rfl) dir true (fun _ => true)).trans ?_
      refine knProb_translated_orthantReach_ge (by have := P.hmr; omega) dir true (fun _ => true)
        V F hF pq hpq_b P.q P.hq (origin d) (hB2r_sub_H.trans hHV)
        ((latEdges_mono hB2r_sub_H).trans hHF)
        (fun e he => by dsimp only [pq]; rw [ite_eq_left (latEdges_mono hB2r_sub_H he)])
        (Rsub 0) ?_
      intro y hy
      have hyB : origin d + y ∈ (Rt 0).toFinset := by
        rw [mem_orthantFace_iff] at hy
        rw [IntBox.mem_toFinset]
        intro k
        have hyk : (y k).natAbs ≤ 2 * P.r := hy.1 k
        dsimp only [Rt, rShift]
        simp only [origin, Pi.add_apply, zero_add]
        by_cases hkd : k = dir
        · subst hkd
          have hyd := hy.2.1
          simp only [stepSign, ↓reduceIte, one_mul] at hyd
          simp only [↓reduceIte, zero_mul, Nat.cast_zero, sub_zero, add_zero]
          push_cast at hyd ⊢; omega
        · simp only [hkd, ↓reduceIte, zero_mul, add_zero]
          push_cast; omega
      have hyV : origin d + y ∈ V := hHV (hB2r_sub_H (Finset.mem_image.mpr
        ⟨y, mem_boxFinset.mpr (mem_orthantFace_iff.mp hy).1, rfl⟩))
      exact ⟨hyV, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyB⟩⟩
    -- Harris–FKG under `pq` for `OpenSeed0` and `Reach0`
    let OpenSeed0 : (↥F → Bool) → Prop := fun ω => ∀ e ∈ E_seed, ω e = true
    have hE_seed_card : E_seed.card = (latEdges (boxFinset d P.m)).card := by
      have himg : E_seed.image Subtype.val = latEdges (boxFinset d P.m) := by
        ext e
        simp only [Finset.mem_image, E_seed, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨e', he', rfl⟩; exact he'
        · intro hem
          exact ⟨⟨e, hHF (latEdges_mono hBm_sub_H hem)⟩, hem, rfl⟩
      rw [← Finset.card_image_of_injective E_seed Subtype.val_injective, himg]
    have hOpen0_prob : knProb pq OpenSeed0 = P.cm := by
      dsimp only [OpenSeed0, KNScaleParams.cm]
      rw [knProb_allOpen]
      calc ∏ e ∈ E_seed, pq e
          = ∏ _e ∈ E_seed, (P.q : ℝ) := by
              refine Finset.prod_congr rfl fun e he => ?_
              have hem : e.1 ∈ latEdges (boxFinset d P.m) := (Finset.mem_filter.mp he).2
              dsimp only [pq]; rw [ite_eq_left (latEdges_mono hBm_sub_H hem)]
        _ = (P.q : ℝ) ^ E_seed.card := Finset.prod_const _
        _ = (P.q : ℝ) ^ (latEdges (boxFinset d P.m)).card := by rw [hE_seed_card]
    have hfkg : knProb pq OpenSeed0 * knProb pq Reach0 ≤
        knProb pq (fun ω => OpenSeed0 ω ∧ Reach0 ω) := by
      rw [knProb_eq_knExp, knProb_eq_knExp, knProb_eq_knExp]
      have h := knHarris_fkg pq hpq_b
        (fun ω => if OpenSeed0 ω then (1 : ℝ) else 0)
        (fun ω => if Reach0 ω then (1 : ℝ) else 0)
        (fun ω₁ ω₂ hω => by
          by_cases h1 : OpenSeed0 ω₁
          · rw [ite_eq_left h1, ite_eq_left (fun e he => hω e (h1 e he))]
          · rw [ite_eq_right h1]; split_ifs <;> norm_num)
        (fun ω₁ ω₂ hω => by
          by_cases h1 : Reach0 ω₁
          · rcases h1 with ⟨x, hx, hax, hc⟩
            rw [ite_eq_left ⟨x, hx, hax, hc⟩, ite_eq_left ⟨x, hx, hax, knConnSet_mono hω hc⟩]
          · rw [ite_eq_right h1]; split_ifs <;> norm_num)
      refine h.trans (le_of_eq ?_)
      congr 1; funext ω
      by_cases h1 : OpenSeed0 ω <;> by_cases h2 : Reach0 ω <;> simp [h1, h2]
    have hOpen_to_0 : knProb pq (fun ω => OpenSeed0 ω ∧ Reach0 ω) ≤
        knProb pq (fun ω => OpenSeed0 ω ∧ knConnSet ends ω o (Rsub 0)) := by
      refine knProb_mono hpq_b fun ω ⟨hO, x, hx, hax, t, htR, hxt⟩ => ⟨hO, t, htR, ?_⟩
      have hcube_eq : (IntBox.cube (origin d) P.m).toFinset = boxFinset d P.m := by
        rw [IntBox.cube_toFinset_eq_image_boxFinset]
        ext z; simp [origin]
      have hbox_sub_V : (IntBox.cube (origin d) P.m).toFinset ⊆ V :=
        hcube_eq ▸ hBm_sub_H.trans hHV
      have hbox_sub_F : latEdges (IntBox.cube (origin d) P.m).toFinset ⊆ F :=
        hcube_eq ▸ (latEdges_mono hBm_sub_H).trans hHF
      have hbox_allOpen :
          ∀ e : ↥F, e.1 ∈ latEdges (IntBox.cube (origin d) P.m).toFinset → ω e = true := by
        intro e he
        rw [hcube_eq] at he
        exact hO e (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)
      have h0_in : origin d ∈ (IntBox.cube (origin d) P.m).toFinset := by
        rw [IntBox.mem_cube_toFinset]; intro k; omega
      have hx_in : origin d + x ∈ (IntBox.cube (origin d) P.m).toFinset := by
        rw [IntBox.cube_toFinset_eq_image_boxFinset]
        exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
      have h0x := IntBox.knConn_of_allOpen (IntBox.cube (origin d) P.m) V F hF
        hbox_sub_V hbox_sub_F ω hbox_allOpen h0_in hx_in
      exact knConn_trans h0x hxt
    -- Evaluate `knProb pq (OpenSeed0 ∧ 0 ↔ Rsub 0) = P.cm * knProb p (0 ↔ Rsub 0)`
    have hcond_eq : knProb pq (fun ω => OpenSeed0 ω ∧ knConnSet ends ω o (Rsub 0)) =
        P.cm * knProb p (fun ω => knConnSet ends ω o (Rsub 0)) := by
      let AllT : (↥E_seed → Bool) → Prop := fun η => ∀ e : ↥E_seed, η e = true
      have hOpen_sub : ∀ ω, OpenSeed0 ω ↔ AllT (fun e => ω e.1) := fun ω => by
        constructor
        · intro h e; exact h e.1 e.2
        · intro h e he; exact h ⟨e, he⟩
      have hEqEv :
          knProb pq (fun ω => OpenSeed0 ω ∧ knConnSet ends ω o (Rsub 0)) =
          knProb pq (fun ω => AllT (fun e => ω e.1) ∧ knConnSet ends ω o (Rsub 0)) := by
        congr 1; funext ω; exact propext (and_congr (hOpen_sub ω) Iff.rfl)
      rw [hEqEv, knProb_and_fix_eq_sum E_seed pq AllT]
      rw [Finset.sum_eq_single (fun _ : ↥E_seed => true)]
      · have hAll : AllT (fun _ : ↥E_seed => true) := fun _ => rfl
        rw [ite_eq_left hAll, ← hp_eq_fix]
        congr 1
        unfold knSubWeight KNScaleParams.cm
        calc ∏ e : ↥E_seed, (if true then pq e.1 else 1 - pq e.1)
            = ∏ _e : ↥E_seed, (P.q : ℝ) := by
                refine Finset.prod_congr rfl fun e _ => ?_
                have hem : e.1.1 ∈ latEdges (boxFinset d P.m) := (Finset.mem_filter.mp e.2).2
                simp only [ite_true, pq, ite_eq_left (latEdges_mono hBm_sub_H hem)]
          _ = (P.q : ℝ) ^ E_seed.card := by simp
          _ = (P.q : ℝ) ^ (latEdges (boxFinset d P.m)).card := by rw [hE_seed_card]
      · intro η _ hne
        have hnAll : ¬ AllT η := fun hAll => hne (funext hAll)
        rw [ite_eq_right hnAll]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hmul : P.cm * (1 - P.γ) ≤ P.cm * knProb p (fun ω => knConnSet ends ω o (Rsub 0)) := by
      have h1 := mul_le_mul_of_nonneg_left hReach0 P.cm_pos.le
      rw [hOpen0_prob] at hfkg
      exact h1.trans (hfkg.trans (hOpen_to_0.trans hcond_eq.le))
    have hge : 1 - P.γ ≤ knProb p (fun ω => knConnSet ends ω o (Rsub 0)) :=
      le_of_mul_le_mul_left hmul P.cm_pos
    rw [knProb_compl]
    linarith [P.hγ_le_β]
  -- Steps 1..6: `Rsub t → Rsub (t + 1)` inside `Hpos` (scale `r` for `t < 2`, `2r` for `t ≥ 2`)
  have hstep_root : ∀ t : ℕ, t < 6 →
      knProb p (fun ω => knConnSet ends ω o (Rsub t) ∧ ¬ knConnSet ends ω o (Rsub (t + 1))) ≤
        P.β := by
    intro t ht
    have hshift_bounds : 2 ≤ rShift t ∧ rShift t ≤ 10 ∧
        (t < 2 → rShift (t + 1) = rShift t + 1) ∧
        (2 ≤ t → rShift (t + 1) = rShift t + 2) := by
      interval_cases t <;> simp [rShift]
    have hWt_6W : (t + 1) * P.W ≤ 6 * P.W := Nat.mul_le_mul_right P.W (by omega)
    have hWt_r : (t + 1) * P.W ≤ P.r := by omega
    have htW_step : ((t * P.W : ℕ) : ℤ) + (P.W : ℤ) = (((t + 1) * P.W : ℕ) : ℤ) := by
      push_cast; ring
    have htW_le_6W : (((t + 1) * P.W : ℕ) : ℤ) ≤ 6 * (P.W : ℤ) := by exact_mod_cast hWt_6W
    have htW_le_r : (((t + 1) * P.W : ℕ) : ℤ) ≤ (P.r : ℤ) := by exact_mod_cast hWt_r
    have hBt_step : ((2 * P.r + t * P.W : ℕ) : ℤ) + (P.W : ℤ) =
        ((2 * P.r + (t + 1) * P.W : ℕ) : ℤ) := by push_cast; ring
    have hBt_ge : 2 * (P.r : ℤ) ≤ ((2 * P.r + (t + 1) * P.W : ℕ) : ℤ) := by
      exact_mod_cast (show 2 * P.r ≤ 2 * P.r + (t + 1) * P.W by omega)
    have hBt_le : ((2 * P.r + (t + 1) * P.W : ℕ) : ℤ) ≤ 3 * (P.r : ℤ) := by
      exact_mod_cast (show 2 * P.r + (t + 1) * P.W ≤ 3 * P.r by omega)
    have hrsh_ge : 2 * (P.r : ℤ) ≤ ((rShift t * P.r : ℕ) : ℤ) := by
      exact_mod_cast Nat.mul_le_mul_right P.r hshift_bounds.1
    have hrsh_le : ((rShift t * P.r : ℕ) : ℤ) ≤ 10 * (P.r : ℤ) := by
      exact_mod_cast Nat.mul_le_mul_right P.r hshift_bounds.2.1
    have hBW_Hpos : ((Rt t).expand P.W).toFinset ⊆ Hpos := by
      intro x hx
      rw [IntBox.mem_expand] at hx
      dsimp only [Hpos, H]
      rw [Finset.mem_filter, IntBox.mem_toFinset]
      refine ⟨fun j => ?_, ?_⟩
      · have hj := hx j
        dsimp only [Rt] at hj
        simp only [twoCubeBox, origin]
        by_cases hjd : j = dir
        · subst hjd; simp only [↓reduceIte] at hj ⊢; omega
        · simp only [hjd, ↓reduceIte] at hj ⊢; omega
      · have hd := hx dir
        dsimp only [Rt] at hd
        simp only [↓reduceIte] at hd
        omega
    have hreach_t : ∀ a ∈ ((Rt t).expand P.W).toFinset,
        ∃ (ℓ : ℕ), (ℓ = P.r ∨ ℓ = 2 * P.r) ∧
        ∃ (i : Fin d) (sb : Bool) (σ : Fin d → Bool),
          (boxFinset d ℓ).image (a + ·) ⊆ Hpos ∧
          ∀ y ∈ orthantFace d ℓ i sb σ, ∃ hy : a + y ∈ V, (⟨a + y, hy⟩ : ↥V) ∈ Rsub (t + 1) := by
      intro a ha
      rw [IntBox.mem_expand] at ha
      let ℓ : ℕ := if t < 2 then P.r else 2 * P.r
      let σ : Fin d → Bool := fun j => decide (a j ≤ 0)
      have hℓ_or : ℓ = P.r ∨ ℓ = 2 * P.r := by dsimp only [ℓ]; split_ifs <;> simp
      have hℓ_le : ℓ ≤ 2 * P.r := by dsimp only [ℓ]; split_ifs <;> omega
      have hℓ_shift : ((rShift (t + 1) * P.r : ℕ) : ℤ) =
          ((rShift t * P.r : ℕ) : ℤ) + (ℓ : ℤ) := by
        dsimp only [ℓ]
        by_cases ht2 : t < 2
        · rw [ite_eq_left ht2, hshift_bounds.2.2.1 ht2]; push_cast; ring
        · rw [ite_eq_right ht2, hshift_bounds.2.2.2 (by omega)]; push_cast; ring
      have hℓ_low : (P.r : ℤ) ≤ ((rShift t * P.r : ℕ) : ℤ) - (ℓ : ℤ) := by
        dsimp only [ℓ]
        by_cases ht2 : t < 2
        · rw [ite_eq_left ht2]; omega
        · rw [ite_eq_right ht2]
          have hr4 : 4 ≤ rShift t := by interval_cases t <;> simp [rShift] at *
          have h4r : 4 * (P.r : ℤ) ≤ ((rShift t * P.r : ℕ) : ℤ) := by
            exact_mod_cast Nat.mul_le_mul_right P.r hr4
          push_cast; omega
      have himg_Hpos : (boxFinset d ℓ).image (a + ·) ⊆ Hpos := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
        rw [mem_boxFinset] at hy
        dsimp only [Hpos, H]
        rw [Finset.mem_filter, IntBox.mem_toFinset]
        refine ⟨fun j => ?_, ?_⟩
        · have haj := ha j
          have hyj : (y j).natAbs ≤ ℓ := hy j
          dsimp only [Rt] at haj
          simp only [twoCubeBox, origin, Pi.add_apply]
          by_cases hjd : j = dir
          · subst hjd; simp only [↓reduceIte] at haj ⊢; omega
          · simp only [hjd, ↓reduceIte] at haj ⊢; omega
        · have had := ha dir
          have hyd : (y dir).natAbs ≤ ℓ := hy dir
          dsimp only [Rt] at had
          simp only [↓reduceIte, Pi.add_apply] at had ⊢
          omega
      refine ⟨ℓ, hℓ_or, dir, true, σ, himg_Hpos, ?_⟩
      intro y hy
      have hay_R : a + y ∈ (Rt (t + 1)).toFinset := by
        rw [mem_orthantFace_iff] at hy
        rw [IntBox.mem_toFinset]
        intro j
        have haj := ha j
        have hyj_abs : (y j).natAbs ≤ ℓ := hy.1 j
        by_cases hjd : j = dir
        · subst hjd
          have hyd := hy.2.1
          simp only [stepSign, ↓reduceIte, one_mul] at hyd
          dsimp only [Rt] at haj ⊢
          simp only [↓reduceIte, Pi.add_apply] at haj ⊢
          omega
        · have hyj_orth := hy.2.2 j hjd
          dsimp only [Rt] at haj ⊢
          simp only [hjd, ↓reduceIte, Pi.add_apply] at haj ⊢
          by_cases hle : a j ≤ 0
          · have hσ : σ j = true := by simp [σ, hle]
            rw [hσ, stepSign] at hyj_orth; simp only [↓reduceIte, one_mul] at hyj_orth
            omega
          · have hσ : σ j = false := by simp [σ, hle]
            rw [hσ, stepSign] at hyj_orth
            simp only [Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul] at hyj_orth
            omega
      have hay_Hpos : a + y ∈ Hpos :=
        himg_Hpos (Finset.mem_image.mpr ⟨y, mem_boxFinset.mpr (mem_orthantFace_iff.mp hy).1, rfl⟩)
      exact ⟨hHpos_sub_V hay_Hpos, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hay_R⟩⟩
    exact kn_extension_lemma P V F hF p hp Hpos hHpos_sub_V hHpos_sub_F hp_Hpos o (Rt t)
      hBW_Hpos (fun h => h0_not_Hpos (hBW_Hpos h)) (Rsub (t + 1)) hreach_t
  have hR6_sub : Rsub 6 ⊆ D0sub := by
    intro v hv
    simp only [Rsub, D0sub, Finset.mem_filter, Finset.mem_univ, true_and, Rt, rShift,
      IntBox.mem_toFinset, IntBox.cube, c', origin, Pi.add_apply, zero_add, coarseStep, M₀] at hv ⊢
    intro j
    have hj := hv j
    by_cases hjd : j = dir
    · subst hjd; simp only [↓reduceIte] at hj ⊢; push_cast at hj ⊢; omega
    · simp only [hjd, ↓reduceIte] at hj ⊢; push_cast at hj ⊢; omega
  -- Contraction part (`d` steps inside `coarseCube P.r c' ⊆ Hpos`)
  have hQc'_sub_Hpos : (coarseCube P.r c').toFinset ⊆ Hpos := by
    intro x hx
    rw [Finset.mem_filter]
    refine ⟨?_, ?_⟩
    · rw [show H = (coarseCube P.r (origin d)).toFinset ∪ (coarseCube P.r c').toFinset from
        twoCubeBox_eq_union P.r (origin d) dir]
      exact Finset.mem_union_right _ hx
    · have hxd := (IntBox.mem_cube_toFinset.mp hx) dir
      simp only [c', origin, coarseStep, Pi.add_apply, zero_add, ↓reduceIte] at hxd
      push_cast at hxd
      omega
  have hcontr : knProb p (fun ω => knConnSet ends ω o D0sub ∧ ¬ knConnSet ends ω o Iend) ≤
      (d : ℝ) * P.β :=
    kn_contraction_relay P V F hF p hp c' (hQc'_sub_Hpos.trans hHpos_sub_V)
      ((latEdges_mono hQc'_sub_Hpos).trans hHpos_sub_F)
      (fun e he => hp_Hpos e (latEdges_mono hQc'_sub_Hpos he))
      o (fun h => h0_not_Hpos (hQc'_sub_Hpos h))
  -- Telescope Step 0 + 6 translation steps + `d` contraction steps
  have htrans_all : knProb p (fun ω => knConnSet ends ω o (Rsub 0) ∧ ¬ knConnSet ends ω o D0sub) ≤
      6 * P.β := by
    have hcov : ∀ ω, (knConnSet ends ω o (Rsub 0) ∧ ¬ knConnSet ends ω o D0sub) →
        ∃ t ∈ Finset.range 6,
          knConnSet ends ω o (Rsub t) ∧ ¬ knConnSet ends ω o (Rsub (t + 1)) := by
      intro ω ⟨h0, hn6⟩
      have hn6' : ¬ knConnSet ends ω o (Rsub 6) := fun ⟨v, hv, hcv⟩ => hn6 ⟨v, hR6_sub hv, hcv⟩
      by_contra hall
      push Not at hall
      have hind : ∀ t ≤ 6, knConnSet ends ω o (Rsub t) := by
        intro t
        induction t with
        | zero => intro _; exact h0
        | succ t ih =>
          intro ht
          exact hall t (Finset.mem_range.mpr ht) (ih (by omega))
      exact hn6' (hind 6 le_rfl)
    calc knProb p (fun ω => knConnSet ends ω o (Rsub 0) ∧ ¬ knConnSet ends ω o D0sub)
        ≤ knProb p (fun ω => ∃ t ∈ Finset.range 6,
            knConnSet ends ω o (Rsub t) ∧ ¬ knConnSet ends ω o (Rsub (t + 1))) :=
          knProb_mono hp hcov
      _ ≤ ∑ t ∈ Finset.range 6,
            knProb p (fun ω => knConnSet ends ω o (Rsub t) ∧ ¬ knConnSet ends ω o (Rsub (t + 1))) :=
          knProb_bexists_le hp (Finset.range 6) _
      _ ≤ ∑ _t ∈ Finset.range 6, P.β :=
          Finset.sum_le_sum fun t ht => hstep_root t (Finset.mem_range.mp ht)
      _ = 6 * P.β := by simp
  have hsplit1 : knProb p (fun ω => ¬ knConnSet ends ω o Iend) ≤
      knProb p (fun ω => ¬ knConnSet ends ω o (Rsub 0)) +
      knProb p (fun ω => knConnSet ends ω o (Rsub 0) ∧ ¬ knConnSet ends ω o D0sub) +
      knProb p (fun ω => knConnSet ends ω o D0sub ∧ ¬ knConnSet ends ω o Iend) := by
    have hcov : ∀ ω, ¬ knConnSet ends ω o Iend →
        (¬ knConnSet ends ω o (Rsub 0)) ∨
        (knConnSet ends ω o (Rsub 0) ∧ ¬ knConnSet ends ω o D0sub) ∨
        (knConnSet ends ω o D0sub ∧ ¬ knConnSet ends ω o Iend) := by
      intro ω hnI
      by_cases h0 : knConnSet ends ω o (Rsub 0)
      · by_cases hD : knConnSet ends ω o D0sub
        · exact Or.inr (Or.inr ⟨hD, hnI⟩)
        · exact Or.inr (Or.inl ⟨h0, hD⟩)
      · exact Or.inl h0
    let E1 : (↥F → Bool) → Prop := fun ω => ¬ knConnSet ends ω o (Rsub 0)
    let E2 : (↥F → Bool) → Prop := fun ω =>
      knConnSet ends ω o (Rsub 0) ∧ ¬ knConnSet ends ω o D0sub
    let E3 : (↥F → Bool) → Prop := fun ω =>
      knConnSet ends ω o D0sub ∧ ¬ knConnSet ends ω o Iend
    have h1 := knProb_mono hp hcov
    have h2 := knProb_or_le hp E1 (fun ω => E2 ω ∨ E3 ω)
    have h3 := knProb_or_le hp E2 E3
    linarith
  linarith

end CoarseRelay

end Percolation
end StatMech
