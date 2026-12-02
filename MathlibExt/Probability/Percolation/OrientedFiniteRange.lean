/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Percolation.BarskyGrimmettNewman
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Unconditional 2D finite-range (`R`-dependent) oriented site percolation via tilted contours

This module proves the Peierls survival theorem for finite-range dependent site percolation on the
two-dimensional oriented lattice (Durrett 1984; Grimmett *Percolation*, §7.2), which serves as the
renormalization engine for both Grimmett–Marstrand (1990) and Barsky–Grimmett–Newman (1991).

The contour extraction uses Durrett's zero-topology tilted-diamond construction:
every finite oriented cluster `C ∋ (0, 0)` on the tilted lattice (`(m, n) → (m + 1, n ± 1)`) has a
balanced boundary dart set (`outdeg = indeg` at every dual corner), yielding a closed edge-distinct
dual trail `w` of length `L ≥ 4` starting at `((-1, 0), 0)`. Because `∑ Δn = 0` around `w`,
exactly `L / 2` darts of `w` have `Δn = -1`, whose right faces are unreachable children of `C`
(hence closed sites), producing at least `L / 4` distinct closed sites. Combining this with
`realProb_iInter_finiteRange_le` shows that if block overlap is at most `Δ` and each block fails
with probability at most `(1 / 8) ^ (4 * Δ)`, then the oriented open cluster of `(0, 0)` is
infinite with probability at least `3 / 4 > 0`.

## Main results

* `StatMech.Percolation.exists_closed_oriented_contour`: zero-topology contour extraction giving a
  closed direction word of length `L ≥ 4` whose `Δn = -1` right faces form a set `S` of closed
  sites with `L ≤ 4 * S.card`.
* `StatMech.Percolation.orientedPercolation_prob_ge_three_fourths`: unconditional survival
  (`ℙ_p(orientedCluster is infinite) ≥ 3 / 4 > 0`) for any `Δ`-bounded-overlap family of
  finite-support block events with failure probability `≤ (1 / 8) ^ (4 * Δ)`.
* `StatMech.Percolation.thetaSlab_pos_of_oriented_block_embedding`: immediate slab percolation
  corollary `0 < θ_{S(d, K)}(p)` and `p_c(S(d, K)) ≤ p`.

## References

* R. Durrett, *Oriented percolation in two dimensions*, Ann. Probab. 12 (1984), 999–1040, §10.
* G. R. Grimmett and J. M. Marstrand, *The supercritical phase of percolation is well behaved*,
  Proc. Roy. Soc. London Ser. A 430 (1990), 439–457.
* D. J. Barsky, G. R. Grimmett, and C. M. Newman, *Percolation in half-spaces*, Probab. Theory
  Relat. Fields 90 (1991), 111–148.
-/

@[expose] public section

open MeasureTheory Set Finset Filter Topology
open scoped NNReal ENNReal BigOperators

namespace StatMech
namespace Percolation

open StatMech.Lattice

/-! ## A. Tilted oriented lattice and directed dual darts -/

/-- Reachability from `(0, 0)` in the tilted oriented lattice with children `(m + 1, n ± 1)`. -/
inductive OrientedReachable (OpenSite : ℤ × ℤ → Prop) : ℤ × ℤ → Prop
  | base : OpenSite (0, 0) → OrientedReachable OpenSite (0, 0)
  | stepUp {m n : ℤ} : OrientedReachable OpenSite (m, n) →
      OpenSite (m + 1, n + 1) → OrientedReachable OpenSite (m + 1, n + 1)
  | stepDown {m n : ℤ} : OrientedReachable OpenSite (m, n) →
      OpenSite (m + 1, n - 1) → OrientedReachable OpenSite (m + 1, n - 1)

/-- The oriented open cluster of `(0, 0)` on the tilted lattice. -/
def orientedCluster (OpenSite : ℤ × ℤ → Prop) : Set (ℤ × ℤ) :=
  {v | OrientedReachable OpenSite v}

lemma orientedReachable_fst_nonneg {OpenSite : ℤ × ℤ → Prop} {v : ℤ × ℤ}
    (h : OrientedReachable OpenSite v) : 0 ≤ v.1 := by
  induction h with
  | base _ => omega
  | stepUp _ _ ih => dsimp only at ih ⊢; omega
  | stepDown _ _ ih => dsimp only at ih ⊢; omega

/-- Step vector of the four CCW diamond-boundary dart directions (`0: (+1,+1)`, `1: (+1,-1)`,
`2: (-1,-1)`, `3: (-1,+1)`). -/
def dartStep (d : Fin 4) : ℤ × ℤ :=
  match d with
  | ⟨0, _⟩ => (1, 1)
  | ⟨1, _⟩ => (1, -1)
  | ⟨2, _⟩ => (-1, -1)
  | ⟨3, _⟩ => (-1, 1)

/-- Target dual corner of a dart `(u, d)`. -/
def dartHead (u : ℤ × ℤ) (d : Fin 4) : ℤ × ℤ :=
  (u.1 + (dartStep d).1, u.2 + (dartStep d).2)

/-- Tilted-lattice site lying on the left of the CCW dart `(u, d)`. -/
def dartLeftFace (u : ℤ × ℤ) (d : Fin 4) : ℤ × ℤ :=
  match d with
  | ⟨0, _⟩ => (u.1 + 1, u.2)
  | ⟨1, _⟩ => (u.1, u.2 - 1)
  | ⟨2, _⟩ => (u.1 - 1, u.2)
  | ⟨3, _⟩ => (u.1, u.2 + 1)

/-- Tilted-lattice site lying on the right of the CCW dart `(u, d)`. -/
def dartRightFace (u : ℤ × ℤ) (d : Fin 4) : ℤ × ℤ :=
  match d with
  | ⟨0, _⟩ => (u.1, u.2 + 1)
  | ⟨1, _⟩ => (u.1 + 1, u.2)
  | ⟨2, _⟩ => (u.1, u.2 - 1)
  | ⟨3, _⟩ => (u.1 - 1, u.2)

/-- Vertical displacement `Δn ∈ {1, -1}` of a dart direction. -/
def dartDeltaN (d : Fin 4) : ℤ := (dartStep d).2

lemma dartDeltaN_eq_neg_one_iff (d : Fin 4) :
    dartDeltaN d = -1 ↔ d = 1 ∨ d = 2 := by
  fin_cases d <;> decide

lemma dartDeltaN_eq_one_iff (d : Fin 4) :
    dartDeltaN d = 1 ↔ d = 0 ∨ d = 3 := by
  fin_cases d <;> decide

/-- The four CCW boundary darts of the unit diamond around site `s = (m, n)`. -/
def diamondDarts (s : ℤ × ℤ) : Finset ((ℤ × ℤ) × Fin 4) :=
  {((s.1 - 1, s.2), 0), ((s.1, s.2 + 1), 1), ((s.1 + 1, s.2), 2), ((s.1, s.2 - 1), 3)}

lemma mem_diamondDarts_iff {s : ℤ × ℤ} {e : (ℤ × ℤ) × Fin 4} :
    e ∈ diamondDarts s ↔ dartLeftFace e.1 e.2 = s := by
  rcases s with ⟨m, n⟩
  rcases e with ⟨⟨a, b⟩, d⟩
  fin_cases d <;>
    simp only [diamondDarts, dartLeftFace, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq, Fin.ext_iff] <;>
    omega

/-- Boundary darts of a finite site set `C`: darts with left face in `C` and right face outside `C`.
-/
def boundaryDarts (C : Finset (ℤ × ℤ)) : Finset ((ℤ × ℤ) × Fin 4) :=
  (C.biUnion diamondDarts).filter fun e => dartRightFace e.1 e.2 ∉ C

lemma mem_boundaryDarts_iff {C : Finset (ℤ × ℤ)} {e : (ℤ × ℤ) × Fin 4} :
    e ∈ boundaryDarts C ↔ dartLeftFace e.1 e.2 ∈ C ∧ dartRightFace e.1 e.2 ∉ C := by
  simp only [boundaryDarts, Finset.mem_filter, Finset.mem_biUnion, mem_diamondDarts_iff]
  constructor
  · rintro ⟨⟨s, hs, rfl⟩, hnot⟩; exact ⟨hs, hnot⟩
  · rintro ⟨hL, hR⟩; exact ⟨⟨dartLeftFace e.1 e.2, hL, rfl⟩, hR⟩

/-- Out-degree of a dual corner `u` in a finite dart set `R`. -/
def dartOutdeg (R : Finset ((ℤ × ℤ) × Fin 4)) (u : ℤ × ℤ) : ℕ :=
  (R.filter fun e => e.1 = u).card

/-- In-degree of a dual corner `u` in a finite dart set `R`. -/
def dartIndeg (R : Finset ((ℤ × ℤ) × Fin 4)) (u : ℤ × ℤ) : ℕ :=
  (R.filter fun e => dartHead e.1 e.2 = u).card

/-- Every dual corner has equal in-degree and out-degree in `boundaryDarts C` (16-case check on
the four lattice sites adjacent to `u`). -/
lemma outdeg_eq_indeg_boundaryDarts (C : Finset (ℤ × ℤ)) (u : ℤ × ℤ) :
    dartOutdeg (boundaryDarts C) u = dartIndeg (boundaryDarts C) u := by
  rcases u with ⟨ux, uy⟩
  let outCand : Finset ((ℤ × ℤ) × Fin 4) :=
    {((ux, uy), 0), ((ux, uy), 1), ((ux, uy), 2), ((ux, uy), 3)}
  let inCand : Finset ((ℤ × ℤ) × Fin 4) :=
    {((ux - 1, uy - 1), 0), ((ux - 1, uy + 1), 1),
     ((ux + 1, uy + 1), 2), ((ux + 1, uy - 1), 3)}
  have hout :
      (boundaryDarts C).filter (fun e => e.1 = (ux, uy)) =
        outCand.filter fun e => dartLeftFace e.1 e.2 ∈ C ∧ dartRightFace e.1 e.2 ∉ C := by
    ext ⟨v, d⟩
    simp only [Finset.mem_filter, mem_boundaryDarts_iff, outCand, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨hB, rfl⟩
      refine ⟨?_, hB⟩
      fin_cases d <;> simp
    · rintro ⟨hM, hB⟩
      rcases hM with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact ⟨hB, rfl⟩
  have hin :
      (boundaryDarts C).filter (fun e => dartHead e.1 e.2 = (ux, uy)) =
        inCand.filter fun e => dartLeftFace e.1 e.2 ∈ C ∧ dartRightFace e.1 e.2 ∉ C := by
    ext ⟨⟨a, b⟩, d⟩
    simp only [Finset.mem_filter, mem_boundaryDarts_iff, inCand, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨hB, hhead⟩
      refine ⟨?_, hB⟩
      fin_cases d <;>
        simp only [dartHead, dartStep, Prod.mk.injEq, Fin.ext_iff] at hhead ⊢ <;>
        omega
    · rintro ⟨hM, hB⟩
      refine ⟨hB, ?_⟩
      rcases hM with
        ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩ <;>
        simp [dartHead, dartStep]
  unfold dartOutdeg dartIndeg
  rw [hout, hin]
  have hcard : ∀ (p0 p1 p2 p3 : Prop) [Decidable p0] [Decidable p1] [Decidable p2] [Decidable p3]
      (e0 e1 e2 e3 : (ℤ × ℤ) × Fin 4)
      (h01 : e0 ≠ e1) (h02 : e0 ≠ e2) (h03 : e0 ≠ e3)
      (h12 : e1 ≠ e2) (h13 : e1 ≠ e3) (h23 : e2 ≠ e3)
      (P : (ℤ × ℤ) × Fin 4 → Prop) [DecidablePred P]
      (hp0 : P e0 ↔ p0) (hp1 : P e1 ↔ p1) (hp2 : P e2 ↔ p2) (hp3 : P e3 ↔ p3),
      (({e0, e1, e2, e3} : Finset _).filter P).card =
        (if p0 then 1 else 0) + (if p1 then 1 else 0) +
        (if p2 then 1 else 0) + (if p3 then 1 else 0) := by
    intro p0 p1 p2 p3 _ _ _ _ e0 e1 e2 e3 h01 h02 h03 h12 h13 h23 P _ hp0 hp1 hp2 hp3
    rw [Finset.filter_insert, Finset.filter_insert, Finset.filter_insert, Finset.filter_singleton]
    have hnot0 : e0 ∉ ({e1, e2, e3} : Finset _) := by simp [h01, h02, h03]
    have hnot1 : e1 ∉ ({e2, e3} : Finset _) := by simp [h12, h13]
    have hnot2 : e2 ∉ ({e3} : Finset _) := by simp [h23]
    by_cases c0 : p0 <;> by_cases c1 : p1 <;> by_cases c2 : p2 <;> by_cases c3 : p3 <;>
      simp [hp0, hp1, hp2, hp3, c0, c1, c2, c3, hnot0, hnot1, hnot2,
        Finset.mem_insert, Finset.mem_singleton, h01, h02, h03, h12, h13]
  have hO := hcard
    ((ux + 1, uy) ∈ C ∧ (ux, uy + 1) ∉ C)
    ((ux, uy - 1) ∈ C ∧ (ux + 1, uy) ∉ C)
    ((ux - 1, uy) ∈ C ∧ (ux, uy - 1) ∉ C)
    ((ux, uy + 1) ∈ C ∧ (ux - 1, uy) ∉ C)
    ((ux, uy), 0) ((ux, uy), 1) ((ux, uy), 2) ((ux, uy), 3)
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    (fun e => dartLeftFace e.1 e.2 ∈ C ∧ dartRightFace e.1 e.2 ∉ C)
    (by simp [dartLeftFace, dartRightFace])
    (by simp [dartLeftFace, dartRightFace])
    (by simp [dartLeftFace, dartRightFace])
    (by simp [dartLeftFace, dartRightFace])
  have hI := hcard
    ((ux, uy - 1) ∈ C ∧ (ux - 1, uy) ∉ C)
    ((ux - 1, uy) ∈ C ∧ (ux, uy + 1) ∉ C)
    ((ux, uy + 1) ∈ C ∧ (ux + 1, uy) ∉ C)
    ((ux + 1, uy) ∈ C ∧ (ux, uy - 1) ∉ C)
    ((ux - 1, uy - 1), 0) ((ux - 1, uy + 1), 1)
    ((ux + 1, uy + 1), 2) ((ux + 1, uy - 1), 3)
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    (fun e => dartLeftFace e.1 e.2 ∈ C ∧ dartRightFace e.1 e.2 ∉ C)
    (by simp [dartLeftFace, dartRightFace])
    (by simp [dartLeftFace, dartRightFace])
    (by simp [dartLeftFace, dartRightFace])
    (by simp [dartLeftFace, dartRightFace])
  rw [hO, hI]
  by_cases ha : (ux + 1, uy) ∈ C <;>
    by_cases hb : (ux, uy + 1) ∈ C <;>
    by_cases hc : (ux - 1, uy) ∈ C <;>
    by_cases hd : (ux, uy - 1) ∈ C <;>
    simp [ha, hb, hc, hd]

/-! ## B. Zero-topology Eulerian closed-trail extraction and closed-site lower bound -/

/-- A directed trail of darts from `start` to `stop` contained in `R`. -/
def IsDartTrail (R : Finset ((ℤ × ℤ) × Fin 4)) :
    ℤ × ℤ → ℤ × ℤ → List ((ℤ × ℤ) × Fin 4) → Prop
  | start, stop, [] => start = stop
  | start, stop, e :: t => e ∈ R ∧ e.1 = start ∧ IsDartTrail R (dartHead e.1 e.2) stop t

private lemma dartOutdeg_erase (R : Finset ((ℤ × ℤ) × Fin 4)) {e : (ℤ × ℤ) × Fin 4}
    (he : e ∈ R) (x : ℤ × ℤ) :
    dartOutdeg (R.erase e) x = dartOutdeg R x - if e.1 = x then 1 else 0 := by
  unfold dartOutdeg
  rw [Finset.filter_erase]
  by_cases hx : e.1 = x
  · rw [ite_eq_left hx, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨he, hx⟩)]
  · rw [ite_eq_right hx, Finset.erase_eq_of_notMem (by simp [hx]), Nat.sub_zero]

private lemma dartIndeg_erase (R : Finset ((ℤ × ℤ) × Fin 4)) {e : (ℤ × ℤ) × Fin 4}
    (he : e ∈ R) (x : ℤ × ℤ) :
    dartIndeg (R.erase e) x = dartIndeg R x - if dartHead e.1 e.2 = x then 1 else 0 := by
  unfold dartIndeg
  rw [Finset.filter_erase]
  by_cases hx : dartHead e.1 e.2 = x
  · rw [ite_eq_left hx, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨he, hx⟩)]
  · rw [ite_eq_right hx, Finset.erase_eq_of_notMem (by simp [hx]), Nat.sub_zero]

private lemma isDartTrail_mono {R₁ R₂ : Finset ((ℤ × ℤ) × Fin 4)} (hsub : R₁ ⊆ R₂) :
    ∀ {u v l}, IsDartTrail R₁ u v l → IsDartTrail R₂ u v l
  | _, _, [], h => h
  | _, _, _ :: _, ⟨he, hsrc, ht⟩ => ⟨hsub he, hsrc, isDartTrail_mono hsub ht⟩

private lemma mem_of_isDartTrail {R : Finset ((ℤ × ℤ) × Fin 4)} :
    ∀ {u v l}, IsDartTrail R u v l → ∀ e ∈ l, e ∈ R
  | _, _, [], _, _, he => by simp at he
  | _, _, a :: t, ⟨ha, _, ht⟩, e, he => by
    rcases List.mem_cons.mp he with rfl | het
    · exact ha
    · exact mem_of_isDartTrail ht e het

private lemma exists_nodup_trail_to_target (R : Finset ((ℤ × ℤ) × Fin 4)) (cur target : ℤ × ℤ)
    (hbal : ∀ x, dartOutdeg R x + (if x = target then 1 else 0) =
      dartIndeg R x + (if x = cur then 1 else 0)) :
    ∃ l : List ((ℤ × ℤ) × Fin 4), l.Nodup ∧ IsDartTrail R cur target l := by
  induction hn : R.card using Nat.strong_induction_on generalizing R cur with
  | _ n ih =>
    by_cases hct : cur = target
    · exact ⟨[], List.nodup_nil, hct⟩
    · have hcur : dartOutdeg R cur = dartIndeg R cur + 1 := by
        have h := hbal cur
        simp only [hct, ↓reduceIte, add_zero] at h
        exact h
      have hpos : 0 < dartOutdeg R cur := by omega
      obtain ⟨e, heF⟩ := Finset.card_pos.mp hpos
      have heR : e ∈ R := (Finset.mem_filter.mp heF).1
      have heSrc : e.1 = cur := (Finset.mem_filter.mp heF).2
      let R' := R.erase e
      have hcard : R'.card < n := by
        rw [← hn]
        exact Finset.card_erase_lt_of_mem heR
      have hbal' : ∀ x, dartOutdeg R' x + (if x = target then 1 else 0) =
          dartIndeg R' x + (if x = dartHead e.1 e.2 then 1 else 0) := by
        intro x
        have ho := dartOutdeg_erase R heR x
        have hi := dartIndeg_erase R heR x
        have hbx := hbal x
        have ho_ge : (if e.1 = x then 1 else 0) ≤ dartOutdeg R x := by
          by_cases hx : e.1 = x
          · rw [ite_eq_left hx]
            exact Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨heR, hx⟩⟩
          · rw [ite_eq_right hx]; exact Nat.zero_le _
        have hi_ge : (if dartHead e.1 e.2 = x then 1 else 0) ≤ dartIndeg R x := by
          by_cases hx : dartHead e.1 e.2 = x
          · rw [ite_eq_left hx]
            exact Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨heR, hx⟩⟩
          · rw [ite_eq_right hx]; exact Nat.zero_le _
        dsimp only [R']
        rw [ho, hi]
        rw [heSrc] at ho_ge hi_ge ⊢
        have ho_eq : (if cur = x then 1 else 0) = (if x = cur then 1 else 0) := by
          simp [eq_comm]
        have hi_eq : (if dartHead cur e.2 = x then 1 else 0) =
            (if x = dartHead cur e.2 then 1 else 0) := by
          simp [eq_comm]
        rw [ho_eq] at ho_ge ⊢
        rw [hi_eq] at hi_ge ⊢
        by_cases hx1 : x = target <;> by_cases hx2 : x = cur <;>
          by_cases hx3 : x = dartHead cur e.2 <;>
          simp [hx1, hx2, hx3] at hbx ho_ge hi_ge ⊢ <;> omega
      obtain ⟨t, htnodup, httrail⟩ := ih R'.card hcard R' (dartHead e.1 e.2) hbal' rfl
      have he_not_t : e ∉ t := fun hmem =>
        (Finset.notMem_erase e R) (mem_of_isDartTrail httrail e hmem)
      exact ⟨e :: t, List.nodup_cons.mpr ⟨he_not_t, htnodup⟩,
        ⟨heR, heSrc, isDartTrail_mono (Finset.erase_subset e R) httrail⟩⟩

/-- Balanced finite dart sets contain a closed edge-distinct trail starting with any chosen dart. -/
lemma exists_closed_nodup_trail_through (R : Finset ((ℤ × ℤ) × Fin 4))
    (hbal : ∀ x, dartOutdeg R x = dartIndeg R x)
    {e₀ : (ℤ × ℤ) × Fin 4} (he₀ : e₀ ∈ R) :
    ∃ t : List ((ℤ × ℤ) × Fin 4), (e₀ :: t).Nodup ∧ IsDartTrail R e₀.1 e₀.1 (e₀ :: t) := by
  let R' := R.erase e₀
  have hbal' : ∀ x, dartOutdeg R' x + (if x = e₀.1 then 1 else 0) =
      dartIndeg R' x + (if x = dartHead e₀.1 e₀.2 then 1 else 0) := by
    intro x
    have ho := dartOutdeg_erase R he₀ x
    have hi := dartIndeg_erase R he₀ x
    have hbx := hbal x
    have ho_ge : (if e₀.1 = x then 1 else 0) ≤ dartOutdeg R x := by
      by_cases hx : e₀.1 = x
      · rw [ite_eq_left hx]
        exact Finset.card_pos.mpr ⟨e₀, Finset.mem_filter.mpr ⟨he₀, hx⟩⟩
      · rw [ite_eq_right hx]; exact Nat.zero_le _
    have hi_ge : (if dartHead e₀.1 e₀.2 = x then 1 else 0) ≤ dartIndeg R x := by
      by_cases hx : dartHead e₀.1 e₀.2 = x
      · rw [ite_eq_left hx]
        exact Finset.card_pos.mpr ⟨e₀, Finset.mem_filter.mpr ⟨he₀, hx⟩⟩
      · rw [ite_eq_right hx]; exact Nat.zero_le _
    dsimp only [R']
    rw [ho, hi]
    have ho_eq : (if e₀.1 = x then 1 else 0) = (if x = e₀.1 then 1 else 0) := by simp [eq_comm]
    have hi_eq : (if dartHead e₀.1 e₀.2 = x then 1 else 0) =
        (if x = dartHead e₀.1 e₀.2 then 1 else 0) := by simp [eq_comm]
    rw [ho_eq] at ho_ge ⊢
    rw [hi_eq] at hi_ge ⊢
    by_cases hx1 : x = e₀.1 <;> by_cases hx2 : x = dartHead e₀.1 e₀.2 <;>
      simp [hx1, hx2] at hbx ho_ge hi_ge ⊢ <;> omega
  obtain ⟨t, htnodup, httrail⟩ := exists_nodup_trail_to_target R' (dartHead e₀.1 e₀.2) e₀.1 hbal'
  have he₀_not_t : e₀ ∉ t := fun hmem =>
    (Finset.notMem_erase e₀ R) (mem_of_isDartTrail httrail e₀ hmem)
  exact ⟨t, List.nodup_cons.mpr ⟨he₀_not_t, htnodup⟩,
    ⟨he₀, rfl, isDartTrail_mono (Finset.erase_subset e₀ R) httrail⟩⟩

/-- Follow a word of `L` dart directions starting from `(-1, 0)` and return its list of darts. -/
def wordToDarts : ℤ × ℤ → List (Fin 4) → List ((ℤ × ℤ) × Fin 4)
  | _, [] => []
  | u, d :: ds => (u, d) :: wordToDarts (dartHead u d) ds

/-- Closed-child right faces of the `Δn = -1` darts of a direction word starting at `(-1, 0)`. -/
def wordClosedSites (ds : List (Fin 4)) : Finset (ℤ × ℤ) :=
  ((wordToDarts (-1, 0) ds).filter fun e => decide (e.2 = 1 ∨ e.2 = 2)).toFinset.image
    fun e => dartRightFace e.1 e.2

lemma wordToDarts_length (u : ℤ × ℤ) (ds : List (Fin 4)) :
    (wordToDarts u ds).length = ds.length := by
  induction ds generalizing u with
  | nil => rfl
  | cons d t ih => simp [wordToDarts, ih]

private lemma trail_eq_wordToDarts {R : Finset ((ℤ × ℤ) × Fin 4)} :
    ∀ {u v l}, IsDartTrail R u v l → l = wordToDarts u (l.map Prod.snd)
  | _, _, [], _ => rfl
  | u, v, e :: t, ⟨_, hsrc, ht⟩ => by
    subst hsrc
    simp only [List.map_cons, wordToDarts, List.cons.injEq, true_and]
    exact trail_eq_wordToDarts ht

private lemma sum_dartDeltaN_trail {R : Finset ((ℤ × ℤ) × Fin 4)} :
    ∀ {u v l}, IsDartTrail R u v l → (l.map fun e => dartDeltaN e.2).sum = v.2 - u.2
  | u, v, [], h => by subst h; simp
  | u, v, e :: t, ⟨_, hsrc, ht⟩ => by
    subst hsrc
    have ih := sum_dartDeltaN_trail ht
    rw [List.map_cons, List.sum_cons, ih]
    simp only [dartHead, dartDeltaN]
    ring

private lemma two_mul_count_neg_of_sum_zero (l : List ((ℤ × ℤ) × Fin 4))
    (hsum : (l.map fun e => dartDeltaN e.2).sum = 0) :
    2 * (l.filter fun e => decide (e.2 = 1 ∨ e.2 = 2)).length = l.length := by
  have hgen : ∀ xs : List ((ℤ × ℤ) × Fin 4),
      (xs.map fun e => dartDeltaN e.2).sum =
        (xs.length : ℤ) -
          2 * ((xs.filter fun e => decide (e.2 = 1 ∨ e.2 = 2)).length : ℤ) := by
    intro xs
    induction xs with
    | nil => simp
    | cons e t ih =>
      rcases e with ⟨u, d⟩
      rw [List.map_cons, List.sum_cons, ih, List.length_cons, List.filter_cons]
      fin_cases d <;> simp [dartDeltaN, dartStep] <;> ring
  have h := hgen l
  rw [hsum] at h
  omega

private lemma card_filter_le_two_mul_image_rightFace (S : Finset ((ℤ × ℤ) × Fin 4))
    (hdir : ∀ e ∈ S, e.2 = 1 ∨ e.2 = 2) :
    S.card ≤ 2 * (S.image fun e => dartRightFace e.1 e.2).card := by
  let T := S.image fun e => dartRightFace e.1 e.2
  have hsub : S ⊆ T.biUnion fun s =>
      {((s.1 - 1, s.2), (1 : Fin 4)), ((s.1, s.2 + 1), (2 : Fin 4))} := by
    intro e he
    have hs : dartRightFace e.1 e.2 ∈ T := Finset.mem_image_of_mem _ he
    refine Finset.mem_biUnion.mpr ⟨dartRightFace e.1 e.2, hs, ?_⟩
    rcases hdir e he with h1 | h2
    · rcases e with ⟨⟨a, b⟩, d⟩
      dsimp only at h1
      subst h1
      simp [dartRightFace]
    · rcases e with ⟨⟨a, b⟩, d⟩
      dsimp only at h2
      subst h2
      simp [dartRightFace]
  calc S.card
      ≤ (T.biUnion fun s =>
          {((s.1 - 1, s.2), (1 : Fin 4)), ((s.1, s.2 + 1), (2 : Fin 4))}).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ s ∈ T, ({((s.1 - 1, s.2), (1 : Fin 4)), ((s.1, s.2 + 1), (2 : Fin 4))} :
          Finset ((ℤ × ℤ) × Fin 4)).card := Finset.card_biUnion_le
    _ ≤ ∑ _s ∈ T, 2 := Finset.sum_le_sum fun _ _ => Finset.card_le_two
    _ = 2 * T.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- A finite direction word `ds : List (Fin 4)` is a valid closed contour word of length `L ≥ 4`
if `ds.length = L`, `L ≥ 4`, and `L ≤ 4 * (wordClosedSites ds).card`. -/
def IsValidContourWord (L : ℕ) (ds : List (Fin 4)) : Prop :=
  ds.length = L ∧ 4 ≤ L ∧ L ≤ 4 * (wordClosedSites ds).card

/-- **Zero-topology oriented contour extraction with reachable parents:** if `(0, 0)` is open and
its oriented open cluster is finite, there exists a valid closed contour direction word `ds` of
some length `L ≥ 4` such that every `s ∈ wordClosedSites ds` is closed (`¬ OpenSite s`) and is an
oriented child `(u.1 + 1, u.2 ± 1)` of some reachable site `u ∈ orientedCluster OpenSite`. -/
theorem exists_closed_oriented_contour_with_parent {OpenSite : ℤ × ℤ → Prop}
    (h0 : OpenSite (0, 0)) (hfin : (orientedCluster OpenSite).Finite) :
    ∃ (L : ℕ) (ds : List (Fin 4)),
      IsValidContourWord L ds ∧
      ∀ s ∈ wordClosedSites ds,
        ¬ OpenSite s ∧
        ∃ u ∈ orientedCluster OpenSite, s = (u.1 + 1, u.2 + 1) ∨ s = (u.1 + 1, u.2 - 1) := by
  classical
  let C : Finset (ℤ × ℤ) := hfin.toFinset
  have hmemC : ∀ s, s ∈ C ↔ OrientedReachable OpenSite s :=
    fun s => Set.Finite.mem_toFinset hfin
  have h0C : (0, 0) ∈ C := (hmemC (0, 0)).mpr (OrientedReachable.base h0)
  have he₀ : ((-1, 0), (0 : Fin 4)) ∈ boundaryDarts C := by
    rw [mem_boundaryDarts_iff]
    refine ⟨?_, ?_⟩
    · simpa [dartLeftFace] using h0C
    · intro hneg
      have hge := orientedReachable_fst_nonneg ((hmemC _).mp hneg)
      simp [dartRightFace] at hge
  obtain ⟨t, hnodup, htrail⟩ := exists_closed_nodup_trail_through (boundaryDarts C)
    (outdeg_eq_indeg_boundaryDarts C) he₀
  let l := ((-1, 0), (0 : Fin 4)) :: t
  let ds := l.map Prod.snd
  have hl_eq : l = wordToDarts (-1, 0) ds := trail_eq_wordToDarts htrail
  have hsum0 : (l.map fun e => dartDeltaN e.2).sum = 0 := by
    have h := sum_dartDeltaN_trail htrail
    simpa [l] using h
  have hhalf := two_mul_count_neg_of_sum_zero l hsum0
  have hLge4 : 4 ≤ ds.length := by
    have hlen_eq : ds.length = l.length := List.length_map _
    have heven : 2 ∣ l.length := ⟨_, hhalf.symm⟩
    have hpos : 1 ≤ l.length := by simp [l]
    have hne2 : l.length ≠ 2 := by
      intro h2
      cases t with
      | nil => simp [l] at h2
      | cons e₁ t' =>
        cases t' with
        | cons _ _ => simp [l] at h2
        | nil =>
          rcases htrail with ⟨_, _, ⟨he₁B, he₁Src, hstop⟩⟩
          have hsrc1 : e₁.1 = (0, 1) := by simpa [dartHead, dartStep] using he₁Src
          have hhead1 : dartHead (0, 1) e₁.2 = (-1, 0) := by
            rw [← hsrc1]; exact hstop
          have hd1 : e₁.2 = 2 := by
            rcases e₁ with ⟨u₁, d₁⟩
            dsimp only at hhead1 ⊢
            fin_cases d₁ <;> simp [dartHead, dartStep] at hhead1
            rfl
          have hL1 : dartLeftFace e₁.1 e₁.2 ∈ C := (mem_boundaryDarts_iff.mp he₁B).1
          rw [hsrc1, hd1] at hL1
          have hge := orientedReachable_fst_nonneg ((hmemC _).mp hL1)
          simp [dartLeftFace] at hge
    omega
  have hcard_le : ds.length ≤ 4 * (wordClosedSites ds).card := by
    have hfilt_nodup : (l.filter fun e => decide (e.2 = 1 ∨ e.2 = 2)).Nodup :=
      hnodup.filter _
    let F := (l.filter fun e => decide (e.2 = 1 ∨ e.2 = 2)).toFinset
    have hFcard : F.card = (l.filter fun e => decide (e.2 = 1 ∨ e.2 = 2)).length :=
      List.toFinset_card_of_nodup hfilt_nodup
    have hFdir : ∀ e ∈ F, e.2 = 1 ∨ e.2 = 2 := by
      intro e he
      have := (List.mem_filter.mp (List.mem_toFinset.mp he)).2
      simpa using this
    have h2 := card_filter_le_two_mul_image_rightFace F hFdir
    have hT : wordClosedSites ds = F.image fun e => dartRightFace e.1 e.2 := by
      simp [wordClosedSites, F, hl_eq]
    rw [hT]
    have hds : ds.length = l.length := List.length_map _
    omega
  refine ⟨ds.length, ds, ⟨rfl, hLge4, hcard_le⟩, ?_⟩
  intro s hs
  rw [wordClosedSites, ← hl_eq] at hs
  rcases Finset.mem_image.mp hs with ⟨e, he, rfl⟩
  have he_mem : e ∈ l := (List.mem_filter.mp (List.mem_toFinset.mp he)).1
  have he_dir : e.2 = 1 ∨ e.2 = 2 := by
    simpa using (List.mem_filter.mp (List.mem_toFinset.mp he)).2
  have heB : e ∈ boundaryDarts C := mem_of_isDartTrail htrail e he_mem
  have hL : dartLeftFace e.1 e.2 ∈ C := (mem_boundaryDarts_iff.mp heB).1
  have hR : dartRightFace e.1 e.2 ∉ C := (mem_boundaryDarts_iff.mp heB).2
  have hLreach : OrientedReachable OpenSite (dartLeftFace e.1 e.2) := (hmemC _).mp hL
  refine ⟨?_, dartLeftFace e.1 e.2, hLreach, ?_⟩
  · intro hopen
    apply hR
    rw [hmemC]
    rcases he_dir with h1 | h2
    · rcases e with ⟨⟨a, b⟩, d⟩
      dsimp only at h1 hLreach hopen ⊢
      subst h1
      simp only [dartLeftFace, dartRightFace] at hLreach hopen ⊢
      have hstep := OrientedReachable.stepUp hLreach (by simpa using hopen)
      simpa using hstep
    · rcases e with ⟨⟨a, b⟩, d⟩
      dsimp only at h2 hLreach hopen ⊢
      subst h2
      simp only [dartLeftFace, dartRightFace] at hLreach hopen ⊢
      have hstep := OrientedReachable.stepDown hLreach (by simpa using hopen)
      simpa using hstep
  · rcases he_dir with h1 | h2
    · rcases e with ⟨⟨a, b⟩, d⟩
      dsimp only at h1 ⊢
      subst h1
      left
      simp [dartLeftFace, dartRightFace]
    · rcases e with ⟨⟨a, b⟩, d⟩
      dsimp only at h2 ⊢
      subst h2
      right
      simp [dartLeftFace, dartRightFace]

/-- **Zero-topology oriented contour extraction:** if `(0, 0)` is open and its oriented open
cluster is finite, there exists a valid closed contour direction word `ds` of some length `L ≥ 4`
whose `wordClosedSites ds` are ALL closed (`¬ OpenSite s`). -/
theorem exists_closed_oriented_contour {OpenSite : ℤ × ℤ → Prop}
    (h0 : OpenSite (0, 0)) (hfin : (orientedCluster OpenSite).Finite) :
    ∃ (L : ℕ) (ds : List (Fin 4)),
      IsValidContourWord L ds ∧ ∀ s ∈ wordClosedSites ds, ¬ OpenSite s := by
  obtain ⟨L, ds, hvalid, hclosed⟩ := exists_closed_oriented_contour_with_parent h0 hfin
  exact ⟨L, ds, hvalid, fun s hs => (hclosed s hs).1⟩

/-! ## C. Unconditional 2D finite-range (`R`-dependent) oriented percolation survival -/

lemma tsum_half_pow_ge_four :
    (∑' L : ℕ, if 4 ≤ L then ((1 : ℝ) / 2) ^ L else 0) = 1 / 8 := by
  have hgeom : HasSum (fun k : ℕ => ((1 : ℝ) / 2) ^ (k + 4)) (1 / 8) := by
    have h0 := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hmul := h0.mul_left (((1 : ℝ) / 2) ^ 4)
    have hval : ((1 : ℝ) / 2) ^ 4 * (1 - 1 / 2)⁻¹ = 1 / 8 := by norm_num
    rw [hval] at hmul
    convert hmul using 1
    funext k
    rw [pow_add, mul_comm]
  have hsum_all : Summable (fun L : ℕ => if 4 ≤ L then ((1 : ℝ) / 2) ^ L else 0) :=
    Summable.of_nonneg_of_le (fun L => by split_ifs <;> positivity)
      (fun L => by split_ifs <;> [exact le_rfl; positivity])
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  have hsplit := (hsum_all.sum_add_tsum_nat_add 4).symm
  have hfin : (∑ i ∈ Finset.range 4, if 4 ≤ i then ((1 : ℝ) / 2) ^ i else 0) = 0 := by
    simp [Finset.sum_range_succ]
  have htail : (∑' k : ℕ, if 4 ≤ k + 4 then ((1 : ℝ) / 2) ^ (k + 4) else 0) =
      ∑' k : ℕ, ((1 : ℝ) / 2) ^ (k + 4) := by
    refine tsum_congr fun k => ?_
    have hk : 4 ≤ k + 4 := by omega
    simp [hk]
  rw [hsplit, hfin, zero_add, htail, hgeom.tsum_eq]

private def orientedPathSite : ∀ {n : ℕ}, (Fin n → Bool) → Fin (n + 1) → ℤ × ℤ
  | 0, _, _ => (0, 0)
  | _ + 1, dirs, k =>
    Fin.lastCases
      (let prev := orientedPathSite (Fin.init dirs) (Fin.last _)
       (prev.1 + 1, if dirs (Fin.last _) then prev.2 + 1 else prev.2 - 1))
      (fun i => orientedPathSite (Fin.init dirs) i)
      k

private lemma orientedPathSite_snoc_castSucc {n : ℕ} (dirs : Fin n → Bool) (b : Bool)
    (i : Fin (n + 1)) :
    orientedPathSite (Fin.snoc dirs b) i.castSucc = orientedPathSite dirs i := by
  simp [orientedPathSite, Fin.init_snoc]

private lemma orientedPathSite_snoc_last {n : ℕ} (dirs : Fin n → Bool) (b : Bool) :
    orientedPathSite (Fin.snoc dirs b) (Fin.last (n + 1)) =
      ((orientedPathSite dirs (Fin.last n)).1 + 1,
        if b then (orientedPathSite dirs (Fin.last n)).2 + 1
        else (orientedPathSite dirs (Fin.last n)).2 - 1) := by
  simp [orientedPathSite, Fin.init_snoc, Fin.snoc_last]

/-- **Unconditional 2D finite-range (`R`-dependent) oriented percolation survival theorem
(Durrett 1984 / Grimmett §7.2):**
for any family of finite-edge block events `G : (ℤ × ℤ) → Set (ConfigSpace E)` with finite edge
supports `F` of maximum overlap degree at most `Δ ≥ 1`, if every block fails with probability at
most `(1 / 8) ^ (4 * Δ)`, then the oriented open cluster of `(0, 0)` is infinite with probability
at least `3 / 4 > 0`. -/
theorem orientedPercolation_prob_ge_three_fourths {E : Type*} [Countable E] [DecidableEq E]
    (p : ℝ≥0) (hp : p ≤ 1)
    (F : (ℤ × ℤ) → Finset E) (G : (ℤ × ℤ) → Set (ConfigSpace E))
    (Δ : ℕ) (hΔ : 1 ≤ Δ)
    (hdep : ∀ v, DependsOn ((G v).indicator (fun _ => (1 : ℝ))) (F v : Set E))
    (hdeg : ∀ (S : Finset (ℤ × ℤ)), ∀ v ∈ S,
      (S.filter fun w => ¬ Disjoint (F v) (F w) ∨ w = v).card ≤ Δ)
    (hfail : ∀ v, (bernoulliProductMeasure (E := E) p hp).real (G v)ᶜ ≤
      ((1 : ℝ) / 8) ^ (4 * Δ)) :
    (3 : ℝ) / 4 ≤
      (bernoulliProductMeasure (E := E) p hp).real
        {ω | (orientedCluster (fun v => ω ∈ G v)).Infinite} := by
  classical
  let μ := bernoulliProductMeasure (E := E) p hp
  have hdep_compl : ∀ v, DependsOn ((G v)ᶜ.indicator (fun _ => (1 : ℝ))) (F v : Set E) := by
    intro v ω ω' heq
    have h := hdep v heq
    by_cases hv : ω ∈ G v
    · rw [Set.indicator_of_mem hv] at h
      have hv' : ω' ∈ G v := by
        by_contra hn; rw [Set.indicator_of_notMem hn] at h; norm_num at h
      rw [Set.indicator_of_notMem (by simpa using hv), Set.indicator_of_notMem (by simpa using hv')]
    · rw [Set.indicator_of_notMem hv] at h
      have hv' : ω' ∉ G v := by
        by_contra hn; rw [Set.indicator_of_mem hn] at h; norm_num at h
      rw [Set.indicator_of_mem (by simpa using hv), Set.indicator_of_mem (by simpa using hv')]
  -- Event that all closed sites of contour word `ds` fail
  let contourEvent (ds : List (Fin 4)) : Set (ConfigSpace E) :=
    ⋂ s ∈ wordClosedSites ds, (G s)ᶜ
  let levelEvent (L : ℕ) : Set (ConfigSpace E) :=
    ⋃ (w : Fin L → Fin 4) (_ : IsValidContourWord L (List.ofFn w)),
      contourEvent (List.ofFn w)
  have hfin_sub :
      {ω | (orientedCluster (fun v => ω ∈ G v)).Finite} ⊆
        (G (0, 0))ᶜ ∪ ⋃ L : ℕ, levelEvent L := by
    intro ω hfin
    by_cases h0 : ω ∈ G (0, 0)
    · right
      obtain ⟨L, ds, hvalid, hclosed⟩ := exists_closed_oriented_contour h0 hfin
      refine Set.mem_iUnion.mpr ⟨L, ?_⟩
      let w : Fin L → Fin 4 := fun i => ds.get (i.cast hvalid.1.symm)
      have hw : List.ofFn w = ds := by
        apply List.ext_get (by simp [hvalid.1])
        intro i hi1 hi2
        simp [w]
      refine Set.mem_iUnion.mpr ⟨w, Set.mem_iUnion.mpr ⟨by rwa [hw], ?_⟩⟩
      rw [hw]
      simp only [contourEvent, Set.mem_iInter, Set.mem_compl_iff]
      exact hclosed
    · exact Or.inl h0
  -- Bound each contour word of length `L`
  have hword_le : ∀ (L : ℕ) (w : Fin L → Fin 4), IsValidContourWord L (List.ofFn w) →
      μ.real (contourEvent (List.ofFn w)) ≤ ((1 : ℝ) / 8) ^ L := by
    intro L w hvalid
    have hε0 : (0 : ℝ) ≤ ((1 : ℝ) / 8) ^ (4 * Δ) := by positivity
    obtain ⟨I, _, hIcard, hprob⟩ :=
      realProb_iInter_finiteRange_le p hp (wordClosedSites (List.ofFn w)) F
        (fun s => (G s)ᶜ) Δ (((1 : ℝ) / 8) ^ (4 * Δ)) hε0
        (fun v _ => hdep_compl v) (hdeg _) (fun v _ => hfail v)
    have hLle : L ≤ 4 * Δ * I.card := by
      have h1 := hvalid.2.2
      have h2 := Nat.mul_le_mul_left 4 hIcard
      calc L ≤ 4 * (wordClosedSites (List.ofFn w)).card := h1
        _ ≤ 4 * (Δ * I.card) := h2
        _ = 4 * Δ * I.card := by ring
    calc μ.real (contourEvent (List.ofFn w))
        ≤ (((1 : ℝ) / 8) ^ (4 * Δ)) ^ I.card := hprob
      _ = ((1 : ℝ) / 8) ^ (4 * Δ * I.card) := by rw [← pow_mul]
      _ ≤ ((1 : ℝ) / 8) ^ L :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hLle
  -- Bound each level `L`
  have hlevel_le : ∀ L : ℕ,
      μ (levelEvent L) ≤ ENNReal.ofReal (if 4 ≤ L then ((1 : ℝ) / 2) ^ L else 0) := by
    intro L
    by_cases hL4 : 4 ≤ L
    · simp only [hL4, ↓reduceIte]
      let Valid : Finset (Fin L → Fin 4) :=
        Finset.univ.filter fun w => IsValidContourWord L (List.ofFn w)
      have hsub : levelEvent L ⊆ ⋃ w ∈ Valid, contourEvent (List.ofFn w) := by
        intro ω hω
        rcases Set.mem_iUnion.mp hω with ⟨w, hw⟩
        rcases Set.mem_iUnion.mp hw with ⟨hv, hmem⟩
        exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩) hmem
      calc μ (levelEvent L)
          ≤ ∑ w ∈ Valid, μ (contourEvent (List.ofFn w)) :=
            (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
        _ ≤ ∑ _w ∈ Valid, ENNReal.ofReal (((1 : ℝ) / 8) ^ L) := by
            apply Finset.sum_le_sum
            intro w hw
            have hv := (Finset.mem_filter.mp hw).2
            rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
            exact ENNReal.ofReal_le_ofReal (hword_le L w hv)
        _ = (Valid.card : ℝ≥0∞) * ENNReal.ofReal (((1 : ℝ) / 8) ^ L) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((Finset.univ : Finset (Fin L → Fin 4)).card : ℝ≥0∞) *
              ENNReal.ofReal (((1 : ℝ) / 8) ^ L) := by
            gcongr
            exact Finset.subset_univ _
        _ = ENNReal.ofReal (((1 : ℝ) / 2) ^ L) := by
            rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
            have h4 : (((4 ^ L : ℕ) : ℝ≥0∞)) = ENNReal.ofReal ((4 : ℝ) ^ L) := by
              rw [ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_natCast]
              simp
            rw [h4, ← ENNReal.ofReal_mul (by positivity), ← mul_pow]
            norm_num
    · simp only [hL4, ↓reduceIte, ENNReal.ofReal_zero]
      have hempty : levelEvent L = ∅ := by
        ext ω
        simp only [levelEvent, Set.mem_iUnion, Set.mem_empty_iff_false, iff_false]
        rintro ⟨w, hv, _⟩
        exact hL4 hv.2.1
      rw [hempty, measure_empty]
  -- Total measure of the finite-cluster event is at most `1 / 4`
  have h0_le : μ (G (0, 0))ᶜ ≤ ENNReal.ofReal (1 / 8) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
    apply ENNReal.ofReal_le_ofReal
    calc μ.real (G (0, 0))ᶜ ≤ ((1 : ℝ) / 8) ^ (4 * Δ) := hfail (0, 0)
      _ ≤ ((1 : ℝ) / 8) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = 1 / 8 := pow_one _
  have hsum_levels :
      (∑' L : ℕ, ENNReal.ofReal (if 4 ≤ L then ((1 : ℝ) / 2) ^ L else 0)) =
        ENNReal.ofReal (1 / 8) := by
    have hsumm : Summable (fun L : ℕ => if 4 ≤ L then ((1 : ℝ) / 2) ^ L else 0) :=
      Summable.of_nonneg_of_le (fun L => by split_ifs <;> positivity)
        (fun L => by split_ifs <;> [exact le_rfl; positivity])
        (summable_geometric_of_lt_one (by norm_num) (by norm_num))
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun L => by split_ifs <;> positivity) hsumm,
      tsum_half_pow_ge_four]
  have hfin_le : μ {ω | (orientedCluster (fun v => ω ∈ G v)).Finite} ≤ ENNReal.ofReal (1 / 4) := by
    calc μ {ω | (orientedCluster (fun v => ω ∈ G v)).Finite}
        ≤ μ ((G (0, 0))ᶜ ∪ ⋃ L : ℕ, levelEvent L) := measure_mono hfin_sub
      _ ≤ μ (G (0, 0))ᶜ + μ (⋃ L : ℕ, levelEvent L) := measure_union_le _ _
      _ ≤ μ (G (0, 0))ᶜ + ∑' L : ℕ, μ (levelEvent L) :=
          add_le_add le_rfl (measure_iUnion_le _)
      _ ≤ ENNReal.ofReal (1 / 8) +
            ∑' L : ℕ, ENNReal.ofReal (if 4 ≤ L then ((1 : ℝ) / 2) ^ L else 0) :=
          add_le_add h0_le (tsum_le_tsum hlevel_le)
      _ = ENNReal.ofReal (1 / 8) + ENNReal.ofReal (1 / 8) := by rw [hsum_levels]
      _ = ENNReal.ofReal (1 / 4) := by
          rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
          norm_num
  -- Pass to the complementary infinite-cluster event
  have hmeas_inf : MeasurableSet {ω | (orientedCluster (fun v => ω ∈ G v)).Infinite} := by
    have hGmeas : ∀ v, MeasurableSet (G v) := by
      intro v
      rw [eq_cylinder_restrict_image (G v) (F v) (hdep v)]
      exact (measurable_pi_iff.mpr fun e => measurable_pi_apply e.1) MeasurableSet.of_discrete
    have hreach_meas : ∀ v, MeasurableSet {ω | OrientedReachable (fun u => ω ∈ G u) v} := by
      have hpath : ∀ v : ℤ × ℤ,
          {ω | OrientedReachable (fun u => ω ∈ G u) v} =
            ⋃ (n : ℕ) (dirs : Fin n → Bool),
              {ω | orientedPathSite dirs (Fin.last n) = v ∧
                ∀ k : Fin (n + 1), ω ∈ G (orientedPathSite dirs k)} := by
        intro v
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
        constructor
        · intro h
          induction h with
          | base h0 =>
            refine ⟨0, Fin.elim0, rfl, fun k => ?_⟩
            simpa [orientedPathSite] using h0
          | @stepUp m n hr hopen ih =>
            rcases ih with ⟨k, dirs, hlast, hall⟩
            refine ⟨k + 1, Fin.snoc dirs true, ?_, ?_⟩
            · rw [orientedPathSite_snoc_last, hlast]; simp
            · intro j
              refine Fin.lastCases ?_ (fun i => ?_) j
              · rw [orientedPathSite_snoc_last, hlast]; simpa using hopen
              · rw [orientedPathSite_snoc_castSucc]; exact hall i
          | @stepDown m n hr hopen ih =>
            rcases ih with ⟨k, dirs, hlast, hall⟩
            refine ⟨k + 1, Fin.snoc dirs false, ?_, ?_⟩
            · rw [orientedPathSite_snoc_last, hlast]; simp
            · intro j
              refine Fin.lastCases ?_ (fun i => ?_) j
              · rw [orientedPathSite_snoc_last, hlast]; simpa using hopen
              · rw [orientedPathSite_snoc_castSucc]; exact hall i
        · rintro ⟨n, dirs, hlast, hall⟩
          have hrec : ∀ (m : ℕ) (ds : Fin m → Bool),
              (∀ k : Fin (m + 1), ω ∈ G (orientedPathSite ds k)) →
              OrientedReachable (fun u => ω ∈ G u) (orientedPathSite ds (Fin.last m)) := by
            intro m
            induction m with
            | zero =>
              intro ds hds
              exact OrientedReachable.base (by simpa [orientedPathSite] using hds 0)
            | succ m ih =>
              intro ds hds
              have hprev : OrientedReachable (fun u => ω ∈ G u)
                  (orientedPathSite (Fin.init ds) (Fin.last m)) :=
                ih (Fin.init ds) (fun i => by
                  simpa [orientedPathSite] using hds i.castSucc)
              have hstep_open : ω ∈ G (orientedPathSite ds (Fin.last (m + 1))) :=
                hds (Fin.last (m + 1))
              have heq_last : orientedPathSite ds (Fin.last (m + 1)) =
                  ((orientedPathSite (Fin.init ds) (Fin.last m)).1 + 1,
                    if ds (Fin.last m) then (orientedPathSite (Fin.init ds) (Fin.last m)).2 + 1
                    else (orientedPathSite (Fin.init ds) (Fin.last m)).2 - 1) := by
                simp [orientedPathSite]
              rw [heq_last] at hstep_open ⊢
              by_cases hb : ds (Fin.last m) = true
              · simp only [hb, ↓reduceIte] at hstep_open ⊢
                exact OrientedReachable.stepUp hprev hstep_open
              · simp only [hb] at hstep_open ⊢
                exact OrientedReachable.stepDown hprev hstep_open
          rw [← hlast]
          exact hrec n dirs hall
      intro v
      rw [hpath v]
      refine MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun dirs => ?_
      have hset :
          {ω : ConfigSpace E | orientedPathSite dirs (Fin.last n) = v ∧
              ∀ k : Fin (n + 1), ω ∈ G (orientedPathSite dirs k)} =
            {ω | orientedPathSite dirs (Fin.last n) = v} ∩
            ⋂ k : Fin (n + 1), G (orientedPathSite dirs k) := by
        ext ω; simp
      rw [hset]
      exact (MeasurableSet.const _).inter (MeasurableSet.iInter fun k => hGmeas _)
    have hinf_eq :
        {ω | (orientedCluster (fun v => ω ∈ G v)).Infinite} =
          ⋂ N : ℕ, ⋃ v : ℤ × ℤ, ⋃ (_ : (N : ℤ) ≤ v.1),
            {ω | OrientedReachable (fun u => ω ∈ G u) v} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion]
      constructor
      · intro hinf N
        let B : Set (ℤ × ℤ) := {v | 0 ≤ v.1 ∧ v.1 < N ∧ -N ≤ v.2 ∧ v.2 ≤ N}
        have hBfin : B.Finite := by
          have hsub : B ⊆ (Set.Icc (0 : ℤ) N) ×ˢ (Set.Icc (-(N : ℤ)) N) := by
            intro v hv; exact ⟨⟨hv.1, hv.2.1.le⟩, ⟨hv.2.2.1, hv.2.2.2⟩⟩
          exact ((Set.finite_Icc _ _).prod (Set.finite_Icc _ _)).subset hsub
        obtain ⟨v, hvcl, hvnotB⟩ := (hinf.sdiff hBfin).nonempty
        have hbd : ∀ {u}, OrientedReachable (fun x => ω ∈ G x) u →
            0 ≤ u.1 ∧ -u.1 ≤ u.2 ∧ u.2 ≤ u.1 := by
          intro u hu
          induction hu with
          | base _ => omega
          | stepUp _ _ ih => dsimp only at ih ⊢; omega
          | stepDown _ _ ih => dsimp only at ih ⊢; omega
        have hvu := hbd hvcl
        have hgeN : (N : ℤ) ≤ v.1 := by
          by_contra hlt
          exact hvnotB ⟨hvu.1, not_le.mp hlt, by omega, by omega⟩
        exact ⟨v, hgeN, hvcl⟩
      · intro h hfin
        let Fset := hfin.toFinset
        let N : ℕ := Fset.sup (fun v => v.1.natAbs) + 1
        obtain ⟨v, hvN, hvr⟩ := h N
        have hvF : v ∈ Fset := (Set.Finite.mem_toFinset hfin).mpr hvr
        have hle : v.1.natAbs ≤ Fset.sup (fun u => u.1.natAbs) :=
          Finset.le_sup (f := fun u : ℤ × ℤ => u.1.natAbs) hvF
        have h0le := orientedReachable_fst_nonneg hvr
        omega
    rw [hinf_eq]
    exact MeasurableSet.iInter fun _ =>
      MeasurableSet.iUnion fun v => MeasurableSet.iUnion fun _ => hreach_meas v
  have hcompl :
      {ω | (orientedCluster (fun v => ω ∈ G v)).Finite} =
        ({ω | (orientedCluster (fun v => ω ∈ G v)).Infinite})ᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.Infinite, not_not]
  have hprob_sum :
      μ {ω | (orientedCluster (fun v => ω ∈ G v)).Infinite} +
        μ {ω | (orientedCluster (fun v => ω ∈ G v)).Finite} = 1 := by
    rw [hcompl, measure_add_measure_compl hmeas_inf, measure_univ]
  have hge : ENNReal.ofReal (3 / 4) ≤ μ {ω | (orientedCluster (fun v => ω ∈ G v)).Infinite} := by
    have h1 : ENNReal.ofReal (3 / 4) + ENNReal.ofReal (1 / 4) = 1 := by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    have h2 : ENNReal.ofReal (3 / 4) + μ {ω | (orientedCluster (fun v => ω ∈ G v)).Finite} ≤
        μ {ω | (orientedCluster (fun v => ω ∈ G v)).Infinite} +
          μ {ω | (orientedCluster (fun v => ω ∈ G v)).Finite} := by
      rw [hprob_sum, ← h1]
      exact add_le_add le_rfl hfin_le
    exact (ENNReal.add_le_add_iff_right (measure_ne_top μ _)).mp h2
  rw [Measure.real]
  have hto := ENNReal.toReal_mono (measure_ne_top μ _) hge
  simpa [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 3 / 4)] using hto

/-- **Slab percolation from an oriented block embedding:** if a `Δ`-bounded-overlap family of
finite-edge block events in `ℤ^d` has failure probability at most `(1 / 8) ^ (4 * Δ)` and any
infinite oriented open cluster of good blocks guarantees percolation in the slab `S(d, K)`, then
`θ_{S(d, K)}(p) ≥ 3 / 4 > 0` and `p_c(S(d, K)) ≤ p`. -/
theorem thetaSlab_pos_of_oriented_block_embedding {d K : ℕ}
    (p : ℝ≥0) (hp : p ≤ 1)
    (F : (ℤ × ℤ) → Finset (Sym2 (Site d)))
    (G : (ℤ × ℤ) → Set (ConfigSpace (Sym2 (Site d))))
    (Δ : ℕ) (hΔ : 1 ≤ Δ)
    (hdep : ∀ v, DependsOn ((G v).indicator (fun _ => (1 : ℝ))) (F v : Set (Sym2 (Site d))))
    (hdeg : ∀ (S : Finset (ℤ × ℤ)), ∀ v ∈ S,
      (S.filter fun w => ¬ Disjoint (F v) (F w) ∨ w = v).card ≤ Δ)
    (hfail : ∀ v, (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real (G v)ᶜ ≤
      ((1 : ℝ) / 8) ^ (4 * Δ))
    (hembed : ∀ ω, (orientedCluster (fun v => ω ∈ G v)).Infinite →
      ω ∈ slabPercolationEvent d K) :
    (3 : ℝ) / 4 ≤ thetaSlab d K p hp ∧ pcSlab d K ≤ p := by
  have h34 : (3 : ℝ) / 4 ≤ thetaSlab d K p hp :=
    (orientedPercolation_prob_ge_three_fourths p hp F G Δ hΔ hdep hdeg hfail).trans
      (measureReal_mono hembed)
  have hpos : 0 < thetaInSet d (slabVerts d K) p hp := by
    change (3 : ℝ) / 4 ≤ thetaInSet d (slabVerts d K) p hp at h34
    linarith
  exact ⟨h34, pcInSet_le_of_thetaInSet_pos hp hpos⟩

end Percolation
end StatMech
