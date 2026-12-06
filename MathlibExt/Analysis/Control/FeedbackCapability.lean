/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.List.Pairwise
import Mathlib.MeasureTheory.Function.AEMeasurableOrder
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# The critical uncertainty `3/2 + √2` for feedback stabilisation

Proves both directions of Xie and Guo's theorem (*How much uncertainty can be dealt with by
feedback?*, IEEE Trans. Automat. Control 45 (2000); Guo, Proc. ICM 2002, Vol. III, Theorem 4.1)
for the scalar discrete-time nonlinear uncertain system `y_{t+1} = f(y_t) + u_t + w_{t+1}`:

1. `exists_feedback_bddAbove_of_lt`: when `L < 3/2 + √2`, the midpoint-targeting nearest-neighbor
   feedback law `u_t = (min_{s ≤ t} y_s + max_{s ≤ t} y_s)/2 - (y_{s*+1} - u_{s*})` (which is Borel
   measurable and independent of `W`) stabilizes every system with generalized Lipschitz quasi-norm
   `‖f‖ ≤ L` and bounded noise `|w_t| ≤ W`. Boundedness is proved via a discrete base-5
   gap-level + bank-account integer Lyapunov potential that strictly decreases on every convex-hull
   expansion once the diameter exceeds a threshold.
2. `exists_unbounded_of_le`: when `L ≥ 3/2 + √2` and `W > 0`, for every feedback law `h_t` and
   initial state `y₀`, an adversary constructs an `L`-Lipschitz function `f` (extended globally via
   McShane–Whitney inf-convolution) and noise `|w_t| ≤ W` driving the convex-hull overhang
   exponentially to infinity at rate `r = 1 + √2 / 2 > 1`.
-/

@[expose] public section

namespace MathlibExt.Analysis.Control.FeedbackCapabilityWanted

open Set Filter MeasureTheory

/-! ### Part 1: Midpoint-targeting nearest-neighbor feedback law (Borel measurable) -/

section FeedbackLaw

/-- Minimum of a nonempty vector `Y : Fin (n + 1) → ℝ`. -/
private def vecMin : ∀ {n : ℕ}, (Fin (n + 1) → ℝ) → ℝ
  | 0, Y => Y 0
  | n + 1, Y => min (vecMin (fun i : Fin (n + 1) => Y i.castSucc)) (Y (Fin.last (n + 1)))

/-- Maximum of a nonempty vector `Y : Fin (n + 1) → ℝ`. -/
private def vecMax : ∀ {n : ℕ}, (Fin (n + 1) → ℝ) → ℝ
  | 0, Y => Y 0
  | n + 1, Y => max (vecMax (fun i : Fin (n + 1) => Y i.castSucc)) (Y (Fin.last (n + 1)))

private lemma measurable_vecMin : ∀ {n : ℕ}, Measurable (vecMin (n := n))
  | 0 => measurable_pi_apply 0
  | n + 1 => by
    have hproj : Measurable (fun Y : Fin (n + 2) → ℝ => fun i : Fin (n + 1) => Y i.castSucc) :=
      measurable_pi_iff.2 fun i => measurable_pi_apply i.castSucc
    exact (measurable_vecMin.comp hproj).min (measurable_pi_apply (Fin.last (n + 1)))

private lemma measurable_vecMax : ∀ {n : ℕ}, Measurable (vecMax (n := n))
  | 0 => measurable_pi_apply 0
  | n + 1 => by
    have hproj : Measurable (fun Y : Fin (n + 2) → ℝ => fun i : Fin (n + 1) => Y i.castSucc) :=
      measurable_pi_iff.2 fun i => measurable_pi_apply i.castSucc
    exact (measurable_vecMax.comp hproj).max (measurable_pi_apply (Fin.last (n + 1)))

private lemma vecMin_le : ∀ {n : ℕ} (Y : Fin (n + 1) → ℝ) (i : Fin (n + 1)), vecMin Y ≤ Y i
  | 0, Y, i => by rw [Fin.eq_zero i]; exact le_rfl
  | n + 1, Y, i => by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (vecMin_le (fun k : Fin (n + 1) => Y k.castSucc) j)

private lemma exists_vecMin_eq : ∀ {n : ℕ} (Y : Fin (n + 1) → ℝ), ∃ i : Fin (n + 1), vecMin Y = Y i
  | 0, Y => ⟨0, rfl⟩
  | n + 1, Y => by
    obtain ⟨j, hj⟩ := exists_vecMin_eq (fun k : Fin (n + 1) => Y k.castSucc)
    rcases le_total (vecMin (fun k : Fin (n + 1) => Y k.castSucc)) (Y (Fin.last (n + 1))) with
      hle | hle
    · exact ⟨j.castSucc, by dsimp only [vecMin]; rw [min_eq_left hle, hj]⟩
    · exact ⟨Fin.last (n + 1), by dsimp only [vecMin]; rw [min_eq_right hle]⟩

private lemma le_vecMax : ∀ {n : ℕ} (Y : Fin (n + 1) → ℝ) (i : Fin (n + 1)), Y i ≤ vecMax Y
  | 0, Y, i => by rw [Fin.eq_zero i]; exact le_rfl
  | n + 1, Y, i => by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact le_max_right _ _
    · exact (le_vecMax (fun k : Fin (n + 1) => Y k.castSucc) j).trans (le_max_left _ _)

private lemma exists_vecMax_eq : ∀ {n : ℕ} (Y : Fin (n + 1) → ℝ), ∃ i : Fin (n + 1), vecMax Y = Y i
  | 0, Y => ⟨0, rfl⟩
  | n + 1, Y => by
    obtain ⟨j, hj⟩ := exists_vecMax_eq (fun k : Fin (n + 1) => Y k.castSucc)
    rcases le_total (vecMax (fun k : Fin (n + 1) => Y k.castSucc)) (Y (Fin.last (n + 1))) with
      hle | hle
    · exact ⟨Fin.last (n + 1), by dsimp only [vecMax]; rw [max_eq_right hle]⟩
    · exact ⟨j.castSucc, by dsimp only [vecMax]; rw [max_eq_left hle, hj]⟩

/-- Given a query point `q`, previous points `p : Fin (k + 1) → ℝ`, and observed values
`z : Fin (k + 1) → ℝ`, returns `(min_dist, corresponding_z)` using strict `<` tie-breaking. -/
private noncomputable def nearestPair :
    ∀ {k : ℕ}, ℝ → (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) → ℝ × ℝ
  | 0, q, p, z => (|q - p 0|, z 0)
  | k + 1, q, p, z =>
    let prev := nearestPair q (fun i : Fin (k + 1) => p i.castSucc)
      (fun i : Fin (k + 1) => z i.castSucc)
    let d := |q - p (Fin.last (k + 1))|
    if d < prev.1 then (d, z (Fin.last (k + 1))) else prev

private lemma measurable_nearestPair {α : Type*} [MeasurableSpace α] :
    ∀ {k : ℕ} {q : α → ℝ} {p z : α → Fin (k + 1) → ℝ},
      Measurable q → (∀ i, Measurable (fun x => p x i)) → (∀ i, Measurable (fun x => z x i)) →
      Measurable (fun x => (nearestPair (q x) (p x) (z x)).1) ∧
      Measurable (fun x => (nearestPair (q x) (p x) (z x)).2)
  | 0, _, _, _, hq, hp, hz => ⟨continuous_abs.measurable.comp (hq.sub (hp 0)), hz 0⟩
  | k + 1, q, p, z, hq, hp, hz => by
    obtain ⟨h1, h2⟩ := measurable_nearestPair (k := k)
      (q := q) (p := fun x i => p x i.castSucc) (z := fun x i => z x i.castSucc)
      hq (fun i => hp i.castSucc) (fun i => hz i.castSucc)
    have hd : Measurable (fun x => |q x - p x (Fin.last (k + 1))|) :=
      continuous_abs.measurable.comp (hq.sub (hp (Fin.last (k + 1))))
    have hset : MeasurableSet {x | |q x - p x (Fin.last (k + 1))| <
        (nearestPair (q x) (fun i => p x i.castSucc) (fun i => z x i.castSucc)).1} :=
      measurableSet_lt hd h1
    constructor
    · have heq : (fun x => (nearestPair (q x) (p x) (z x)).1) = fun x =>
          if |q x - p x (Fin.last (k + 1))| <
              (nearestPair (q x) (fun i => p x i.castSucc) (fun i => z x i.castSucc)).1 then
            |q x - p x (Fin.last (k + 1))|
          else (nearestPair (q x) (fun i => p x i.castSucc) (fun i => z x i.castSucc)).1 := by
        funext x; dsimp only [nearestPair]; split_ifs <;> rfl
      rw [heq]; exact hd.ite hset h1
    · have heq : (fun x => (nearestPair (q x) (p x) (z x)).2) = fun x =>
          if |q x - p x (Fin.last (k + 1))| <
              (nearestPair (q x) (fun i => p x i.castSucc) (fun i => z x i.castSucc)).1 then
            z x (Fin.last (k + 1))
          else (nearestPair (q x) (fun i => p x i.castSucc) (fun i => z x i.castSucc)).2 := by
        funext x; dsimp only [nearestPair]; split_ifs <;> rfl
      rw [heq]; exact (hz (Fin.last (k + 1))).ite hset h2

private lemma nearestPair_spec : ∀ {k : ℕ} (q : ℝ) (p z : Fin (k + 1) → ℝ),
    (∀ i : Fin (k + 1), (nearestPair q p z).1 ≤ |q - p i|) ∧
    (∃ i : Fin (k + 1), (nearestPair q p z).1 = |q - p i| ∧ (nearestPair q p z).2 = z i)
  | 0, q, p, z => ⟨fun i => by rw [Fin.eq_zero i]; exact le_rfl, ⟨0, rfl, rfl⟩⟩
  | k + 1, q, p, z => by
    obtain ⟨hle, ⟨i₀, hi₀_d, hi₀_z⟩⟩ := nearestPair_spec q
      (fun i : Fin (k + 1) => p i.castSucc) (fun i : Fin (k + 1) => z i.castSucc)
    dsimp only [nearestPair]
    split_ifs with hlt
    · refine ⟨fun i => Fin.lastCases le_rfl (fun j => hlt.le.trans (hle j)) i,
        ⟨Fin.last (k + 1), rfl, rfl⟩⟩
    · push Not at hlt
      refine ⟨fun i => Fin.lastCases hlt hle i, ⟨i₀.castSucc, hi₀_d, hi₀_z⟩⟩

/-- Midpoint-targeting nearest-neighbor feedback law `h_t : (Fin (t + 1) → ℝ) → ℝ`. -/
private noncomputable def midpointNNLaw : (t : ℕ) → (Fin (t + 1) → ℝ) → ℝ
  | 0, _ => 0
  | t + 1, Y =>
    let m := (vecMin Y + vecMax Y) / 2
    let p : Fin (t + 1) → ℝ := fun s => Y s.castSucc
    let z : Fin (t + 1) → ℝ := fun s =>
      Y s.succ - midpointNNLaw s.1 (fun j : Fin (s.1 + 1) => Y ⟨j.1, by omega⟩)
    m - (nearestPair (Y (Fin.last (t + 1))) p z).2

private lemma measurable_midpointNNLaw : ∀ t : ℕ, Measurable (midpointNNLaw t)
  | 0 => by
    have h0 : midpointNNLaw 0 = fun _ => 0 := by funext Y; simp [midpointNNLaw]
    rw [h0]
    exact measurable_const
  | t + 1 => by
    have hm : Measurable (fun Y : Fin (t + 2) → ℝ => (vecMin Y + vecMax Y) / 2) :=
      (measurable_vecMin.add measurable_vecMax).div_const 2
    have hq : Measurable (fun Y : Fin (t + 2) → ℝ => Y (Fin.last (t + 1))) :=
      measurable_pi_apply _
    have hp : ∀ s : Fin (t + 1), Measurable (fun Y : Fin (t + 2) → ℝ => Y s.castSucc) :=
      fun s => measurable_pi_apply _
    have hz : ∀ s : Fin (t + 1), Measurable (fun Y : Fin (t + 2) → ℝ =>
        Y s.succ - midpointNNLaw s.1 (fun j : Fin (s.1 + 1) => Y ⟨j.1, by omega⟩)) := by
      intro s
      have hih : Measurable (midpointNNLaw s.1) := measurable_midpointNNLaw s.1
      have hproj : Measurable (fun Y : Fin (t + 2) → ℝ =>
          (fun j : Fin (s.1 + 1) => Y ⟨j.1, by omega⟩)) :=
        measurable_pi_iff.2 fun j => measurable_pi_apply (⟨j.1, by omega⟩ : Fin (t + 2))
      exact (measurable_pi_apply s.succ).sub (hih.comp hproj)
    have hnp := (measurable_nearestPair hq hp hz).2
    have heq : midpointNNLaw (t + 1) = fun Y : Fin (t + 2) → ℝ => (vecMin Y + vecMax Y) / 2 -
        (nearestPair (Y (Fin.last (t + 1))) (fun s => Y s.castSucc)
          (fun s => Y s.succ - midpointNNLaw s.1
            (fun j : Fin (s.1 + 1) => Y ⟨j.1, by omega⟩))).2 := by
      funext Y
      simp [midpointNNLaw]
    rw [heq]
    exact hm.sub hnp

end FeedbackLaw

/-! ### Part 2: Strictly sorted gap list and base-5 discrete Lyapunov potential -/

section GapPotential

/-- Insert `v` into a strictly increasing list of reals, deduplicating if already present. -/
private noncomputable def insertSorted (v : ℝ) : List ℝ → List ℝ
  | [] => [v]
  | x :: xs =>
    if v < x then v :: x :: xs
    else if v = x then x :: xs
    else x :: insertSorted v xs

private lemma insertSorted_ne_nil (v : ℝ) (xs : List ℝ) : insertSorted v xs ≠ [] := by
  cases xs with
  | nil => simp [insertSorted]
  | cons x xs => unfold insertSorted; split_ifs <;> simp

private lemma mem_insertSorted {v : ℝ} {xs : List ℝ} {z : ℝ} :
    z ∈ insertSorted v xs ↔ z = v ∨ z ∈ xs := by
  induction xs with
  | nil => simp [insertSorted]
  | cons x xs ih =>
    unfold insertSorted
    split_ifs with h1 h2
    · simp only [List.mem_cons]
    · subst h2; simp
    · simp only [List.mem_cons, ih]; tauto

private lemma pairwise_insertSorted {v : ℝ} {xs : List ℝ} (hxs : xs.Pairwise (· < ·)) :
    (insertSorted v xs).Pairwise (· < ·) := by
  induction xs with
  | nil => simp [insertSorted]
  | cons x xs ih =>
    rw [List.pairwise_cons] at hxs
    unfold insertSorted
    split_ifs with h1 h2
    · rw [List.pairwise_cons]
      refine ⟨fun z hz => ?_, List.pairwise_cons.2 hxs⟩
      rcases List.mem_cons.1 hz with rfl | hz'
      · exact h1
      · exact h1.trans (hxs.1 z hz')
    · exact List.pairwise_cons.2 hxs
    · rw [List.pairwise_cons]
      refine ⟨fun z hz => ?_, ih hxs.2⟩
      rcases mem_insertSorted.1 hz with rfl | hz'
      · exact lt_of_le_of_ne (not_lt.1 h1) (Ne.symm h2)
      · exact hxs.1 z hz'

private lemma head_insertSorted {v : ℝ} {xs : List ℝ} (hne : xs ≠ []) :
    (insertSorted v xs).head (insertSorted_ne_nil v xs) = min v (xs.head hne) := by
  cases xs with
  | nil => contradiction
  | cons x xs =>
    unfold insertSorted
    split_ifs with h1 h2
    · simp [min_eq_left h1.le]
    · subst h2; simp
    · simp [min_eq_right (le_of_not_gt h1)]

private lemma getLast_insertSorted {v : ℝ} {xs : List ℝ} (hne : xs ≠ [])
    (hxs : xs.Pairwise (· < ·)) :
    (insertSorted v xs).getLast (insertSorted_ne_nil v xs) = max v (xs.getLast hne) := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.pairwise_cons] at hxs
    cases xs with
    | nil =>
      unfold insertSorted
      split_ifs with h1 h2
      · simp [max_eq_right h1.le]
      · subst h2; simp
      · simp [insertSorted, max_eq_left (le_of_not_gt h1)]
    | cons y rest =>
      have hne' : y :: rest ≠ [] := List.cons_ne_nil _ _
      have hlast_gt : x < (y :: rest).getLast hne' :=
        hxs.1 _ (List.getLast_mem hne')
      unfold insertSorted
      split_ifs with h1 h2
      · simp [max_eq_right (h1.trans hlast_gt).le]
      · subst h2; simp [max_eq_right hlast_gt.le]
      · have hne_ins : insertSorted v (y :: rest) ≠ [] := insertSorted_ne_nil v _
        rw [List.getLast_cons hne_ins, ih hne' hxs.2, List.getLast_cons hne']

private lemma head_le_of_mem {xs : List ℝ} (hne : xs ≠ []) (hxs : xs.Pairwise (· < ·))
    {z : ℝ} (hz : z ∈ xs) : xs.head hne ≤ z := by
  cases xs with
  | nil => contradiction
  | cons x rest =>
    rw [List.pairwise_cons] at hxs
    rcases List.mem_cons.1 hz with rfl | hz'
    · exact le_rfl
    · exact (hxs.1 z hz').le

private lemma le_getLast_of_mem {xs : List ℝ} (hne : xs ≠ []) (hxs : xs.Pairwise (· < ·))
    {z : ℝ} (hz : z ∈ xs) : z ≤ xs.getLast hne := by
  induction xs with
  | nil => contradiction
  | cons x rest ih =>
    rw [List.pairwise_cons] at hxs
    cases rest with
    | nil =>
      simp only [List.mem_singleton] at hz
      subst hz; simp
    | cons y rest' =>
      have hne' : y :: rest' ≠ [] := List.cons_ne_nil _ _
      rw [List.getLast_cons hne']
      rcases List.mem_cons.1 hz with rfl | hz'
      · exact (hxs.1 _ (List.getLast_mem hne')).le
      · exact ih hne' hxs.2 hz'

/-- Consecutive gaps of a sorted list of reals. -/
private def gaps : List ℝ → List ℝ
  | [] => []
  | [_] => []
  | x :: y :: rest => (y - x) :: gaps (y :: rest)

/-- Weight of a single gap `g` relative to threshold `scale = δ * W`: `0` if `g < scale`,
otherwise `5 ^ ⌊g / scale⌋`. -/
private noncomputable def gapWeight (scale g : ℝ) : ℕ :=
  if Nat.floor (g / scale) = 0 then 0 else 5 ^ Nat.floor (g / scale)

/-- Sum of gap weights over a list of gaps. -/
private noncomputable def sumGapWeight (scale : ℝ) : List ℝ → ℕ
  | [] => 0
  | g :: gs => gapWeight scale g + sumGapWeight scale gs

/-- Bank account `c(m) = ∑_{j=1}^m 2 * 5^j` for outside/interior overhang level `m`. -/
private def bankCost : ℕ → ℕ
  | 0 => 0
  | m + 1 => bankCost m + 2 * 5 ^ (m + 1)

private lemma bankCost_mono {a b : ℕ} (hab : a ≤ b) : bankCost a ≤ bankCost b := by
  induction hab with
  | refl => exact le_rfl
  | @step m _ ih => exact ih.trans (Nat.le_add_right _ _)

private lemma four_mul_bankCost (m : ℕ) : 4 * bankCost m + 10 = 2 * 5 ^ (m + 1) := by
  induction m with
  | zero => simp [bankCost]
  | succ m ih =>
    simp only [bankCost, mul_add]
    have h5 : 5 ^ (m + 2) = 5 * 5 ^ (m + 1) := by ring
    omega

private lemma gapWeight_mono_scale {s₁ s₂ g : ℝ} (hs₁ : 0 < s₁) (hss : s₁ ≤ s₂) (hg : 0 ≤ g) :
    gapWeight s₂ g ≤ gapWeight s₁ g := by
  dsimp only [gapWeight]
  have hdiv : g / s₂ ≤ g / s₁ := div_le_div_of_nonneg_left hg hs₁ hss
  have hfl : Nat.floor (g / s₂) ≤ Nat.floor (g / s₁) := Nat.floor_mono hdiv
  split_ifs with h2 h1 h1
  · exact le_rfl
  · exact Nat.zero_le _
  · omega
  · exact Nat.pow_le_pow_right (by decide) hfl

private lemma sumGapWeight_mono_scale {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hss : s₁ ≤ s₂)
    {gs : List ℝ} (hgs : ∀ g ∈ gs, 0 ≤ g) :
    sumGapWeight s₂ gs ≤ sumGapWeight s₁ gs := by
  induction gs with
  | nil => exact le_rfl
  | cons g gs ih =>
    simp only [sumGapWeight]
    exact Nat.add_le_add
      (gapWeight_mono_scale hs₁ hss (hgs g (List.mem_cons_self ..)))
      (ih fun x hx => hgs x (List.mem_cons_of_mem _ hx))

private lemma gaps_nonneg {xs : List ℝ} (hxs : xs.Pairwise (· < ·)) :
    ∀ g ∈ gaps xs, 0 ≤ g := by
  induction xs with
  | nil => simp [gaps]
  | cons x rest ih =>
    cases rest with
    | nil => simp [gaps]
    | cons y rest' =>
      rw [List.pairwise_cons] at hxs
      intro g hg
      simp only [gaps, List.mem_cons] at hg
      rcases hg with rfl | hg'
      · linarith [hxs.1 y (List.mem_cons_self ..)]
      · exact ih hxs.2 g hg'

/-- Splitting a gap `g = g₁ + g₂` with `d = min g₁ g₂` decreases (or preserves) `gapWeight`
even after paying the new bank account `bankCost ⌊d / scale⌋`. -/
private lemma gapWeight_split_le {scale g₁ g₂ : ℝ} (hs : 0 < scale) (hg₁ : 0 ≤ g₁) (hg₂ : 0 ≤ g₂) :
    gapWeight scale g₁ + gapWeight scale g₂ + bankCost (Nat.floor (min g₁ g₂ / scale)) ≤
      gapWeight scale (g₁ + g₂) := by
  let k₁ := Nat.floor (g₁ / scale)
  let k₂ := Nat.floor (g₂ / scale)
  let k := Nat.floor ((g₁ + g₂) / scale)
  let m := Nat.floor (min g₁ g₂ / scale)
  have hsum_le : k₁ + k₂ ≤ k := by
    refine Nat.le_floor ?_
    have h1 : (k₁ : ℝ) ≤ g₁ / scale := Nat.floor_le (div_nonneg hg₁ hs.le)
    have h2 : (k₂ : ℝ) ≤ g₂ / scale := Nat.floor_le (div_nonneg hg₂ hs.le)
    rw [Nat.cast_add, add_div]
    linarith
  have hm_eq : m = min k₁ k₂ := by
    dsimp only [m, k₁, k₂]
    rcases le_total g₁ g₂ with hle | hle
    · rw [min_eq_left hle, min_eq_left (Nat.floor_mono (div_le_div_of_nonneg_right hle hs.le))]
    · rw [min_eq_right hle, min_eq_right (Nat.floor_mono (div_le_div_of_nonneg_right hle hs.le))]
  change (if k₁ = 0 then 0 else 5 ^ k₁) + (if k₂ = 0 then 0 else 5 ^ k₂) + bankCost m ≤
    (if k = 0 then 0 else 5 ^ k)
  rw [hm_eq]
  by_cases hm0 : min k₁ k₂ = 0
  · rw [hm0, bankCost, add_zero]
    rcases le_total k₁ k₂ with hle | hle
    · have hk1 : k₁ = 0 := by rwa [min_eq_left hle] at hm0
      simp only [hk1, ↓reduceIte, zero_add]
      split_ifs with h2 hk
      · exact le_rfl
      · exact Nat.zero_le _
      · omega
      · exact Nat.pow_le_pow_right (by decide) (by omega)
    · have hk2 : k₂ = 0 := by rwa [min_eq_right hle] at hm0
      simp only [hk2, ↓reduceIte, add_zero]
      split_ifs with h1 hk
      · exact le_rfl
      · exact Nat.zero_le _
      · omega
      · exact Nat.pow_le_pow_right (by decide) (by omega)
  · have hm_pos : 1 ≤ min k₁ k₂ := Nat.one_le_iff_ne_zero.2 hm0
    have hk1_pos : 1 ≤ k₁ := hm_pos.trans (min_le_left _ _)
    have hk2_pos : 1 ≤ k₂ := hm_pos.trans (min_le_right _ _)
    have hk_ge2 : 2 ≤ k := by omega
    have hk1_le : k₁ ≤ k - 1 := by omega
    have hk2_le : k₂ ≤ k - 1 := by omega
    have hk1_ne : k₁ ≠ 0 := by omega
    have hk2_ne : k₂ ≠ 0 := by omega
    have hk_ne : k ≠ 0 := by omega
    simp only [hk1_ne, hk2_ne, hk_ne, ↓reduceIte]
    have hp1 : 5 ^ k₁ ≤ 5 ^ (k - 1) := Nat.pow_le_pow_right (by decide) hk1_le
    have hp2 : 5 ^ k₂ ≤ 5 ^ (k - 1) := Nat.pow_le_pow_right (by decide) hk2_le
    have hbc := four_mul_bankCost (min k₁ k₂)
    have hpm : 5 ^ (min k₁ k₂ + 1) ≤ 5 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    have h5k : 5 ^ k = 5 * 5 ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
      ring
    omega

private lemma sumGapWeight_insertSorted_lt {scale v : ℝ} {xs : List ℝ} (hne : xs ≠ [])
    (hlt : v < xs.head hne) :
    sumGapWeight scale (gaps (insertSorted v xs)) =
      gapWeight scale (xs.head hne - v) + sumGapWeight scale (gaps xs) := by
  cases xs with
  | nil => contradiction
  | cons x rest =>
    simp only [List.head_cons] at hlt ⊢
    simp [insertSorted, hlt, gaps, sumGapWeight]

private lemma sumGapWeight_insertSorted_gt {scale v : ℝ} {xs : List ℝ} (hne : xs ≠ [])
    (hxs : xs.Pairwise (· < ·)) (hgt : xs.getLast hne < v) :
    sumGapWeight scale (gaps (insertSorted v xs)) =
      sumGapWeight scale (gaps xs) + gapWeight scale (v - xs.getLast hne) := by
  induction xs with
  | nil => contradiction
  | cons x rest ih =>
    rw [List.pairwise_cons] at hxs
    cases rest with
    | nil =>
      simp only [List.getLast_singleton] at hgt ⊢
      have h1 : ¬ v < x := not_lt.2 hgt.le
      have h2 : v ≠ x := hgt.ne'
      simp [insertSorted, h1, h2, gaps, sumGapWeight]
    | cons y rest' =>
      have hne' : y :: rest' ≠ [] := List.cons_ne_nil _ _
      rw [List.getLast_cons hne'] at hgt ⊢
      have hxy : x < y := hxs.1 y (List.mem_cons_self ..)
      have hyl : y ≤ (y :: rest').getLast hne' :=
        le_getLast_of_mem hne' hxs.2 (List.mem_cons_self ..)
      have hvx : x < v := lt_of_lt_of_le hxy (hyl.trans hgt.le)
      have hvy : y < v := lt_of_le_of_lt hyl hgt
      have h1 : ¬ v < x := not_lt.2 hvx.le
      have h2 : v ≠ x := hvx.ne'
      have h3 : ¬ v < y := not_lt.2 hvy.le
      have h4 : v ≠ y := hvy.ne'
      have hins_y : insertSorted v (y :: rest') = y :: insertSorted v rest' := by
        simp [insertSorted, h3, h4]
      have hins_x : insertSorted v (x :: y :: rest') = x :: y :: insertSorted v rest' := by
        simp [insertSorted, h1, h2, h3, h4]
      rw [hins_x, gaps, sumGapWeight, gaps, sumGapWeight]
      have hrec := ih hne' hxs.2 hgt
      rw [hins_y] at hrec
      rw [hrec]
      omega

private lemma sumGapWeight_insertSorted_between {scale v d : ℝ} (hs : 0 < scale)
    {xs : List ℝ} (hne : xs ≠ []) (hxs : xs.Pairwise (· < ·))
    (hlo : xs.head hne ≤ v) (hhi : v ≤ xs.getLast hne)
    (hd : ∀ z ∈ xs, d ≤ |v - z|) :
    sumGapWeight scale (gaps (insertSorted v xs)) + bankCost (Nat.floor (d / scale)) ≤
      sumGapWeight scale (gaps xs) := by
  by_cases hmem : v ∈ xs
  · have hd0 : d ≤ 0 := by simpa using hd v hmem
    have hfl0 : Nat.floor (d / scale) = 0 := Nat.floor_eq_zero.2 (by
      have : d / scale ≤ 0 := div_nonpos_of_nonpos_of_nonneg hd0 hs.le; linarith)
    have hsame : insertSorted v xs = xs := by
      clear hne hlo hhi hd hd0 hfl0
      induction xs with
      | nil => contradiction
      | cons x rest ih =>
        rw [List.pairwise_cons] at hxs
        rcases List.mem_cons.1 hmem with rfl | hmem'
        · simp [insertSorted]
        · have hxv : x < v := hxs.1 v hmem'
          simp [insertSorted, not_lt.2 hxv.le, hxv.ne', ih hxs.2 hmem']
    rw [hsame, hfl0, bankCost, add_zero]
  · induction xs with
    | nil => contradiction
    | cons x rest ih =>
      rw [List.pairwise_cons] at hxs
      cases rest with
      | nil =>
        simp only [List.head_cons, List.getLast_singleton] at hlo hhi
        exact absurd (List.mem_singleton.2 (le_antisymm hhi hlo)) hmem
      | cons y rest' =>
        have hne' : y :: rest' ≠ [] := List.cons_ne_nil _ _
        simp only [List.head_cons] at hlo
        rw [List.getLast_cons hne'] at hhi
        have hvx_ne : v ≠ x := fun h => hmem (h ▸ List.mem_cons_self ..)
        have hxv : x < v := lt_of_le_of_ne hlo hvx_ne.symm
        have hvy_ne : v ≠ y := fun h => hmem (List.mem_cons_of_mem x (h ▸ List.mem_cons_self ..))
        by_cases hvy : v < y
        · have hins : insertSorted v (x :: y :: rest') = x :: v :: y :: rest' := by
            simp [insertSorted, not_lt.2 hxv.le, hvx_ne, hvy]
          rw [hins, gaps, gaps, gaps, sumGapWeight, sumGapWeight, sumGapWeight]
          have hd1 : d ≤ v - x := by
            have := hd x (List.mem_cons_self ..)
            rwa [abs_of_pos (sub_pos.2 hxv)] at this
          have hd2 : d ≤ y - v := by
            have := hd y (List.mem_cons_of_mem x (List.mem_cons_self ..))
            rwa [abs_sub_comm, abs_of_pos (sub_pos.2 hvy)] at this
          have hd_min : d ≤ min (v - x) (y - v) := le_min hd1 hd2
          have hbc_mono : bankCost (Nat.floor (d / scale)) ≤
              bankCost (Nat.floor (min (v - x) (y - v) / scale)) :=
            bankCost_mono (Nat.floor_mono (div_le_div_of_nonneg_right hd_min hs.le))
          have hsp := gapWeight_split_le hs (sub_nonneg.2 hxv.le) (sub_nonneg.2 hvy.le)
          have hadd : (v - x) + (y - v) = y - x := by ring
          rw [hadd] at hsp
          omega
        · have hyv : y < v := lt_of_le_of_ne (not_lt.1 hvy) hvy_ne.symm
          have hins_y : insertSorted v (y :: rest') = y :: insertSorted v rest' := by
            simp [insertSorted, not_lt.2 hyv.le, hvy_ne]
          have hins_x : insertSorted v (x :: y :: rest') = x :: y :: insertSorted v rest' := by
            simp [insertSorted, not_lt.2 hxv.le, hvx_ne, not_lt.2 hyv.le, hvy_ne]
          rw [hins_x, gaps, sumGapWeight, gaps, sumGapWeight]
          have hrec := ih hne' hxs.2 hyv.le hhi
            (fun z hz => hd z (List.mem_cons_of_mem x hz))
            (fun hm => hmem (List.mem_cons_of_mem x hm))
          rw [hins_y] at hrec
          omega

/-- Pure algebraic ratio-contraction step for `1 ≤ L' < L'' < 3/2 + √2`. -/
private lemma ratio_contraction_of_lt_crit {L' L'' C D d e : ℝ}
    (hL'_ge1 : 1 ≤ L') (hL''_gt : L' < L'') (hdisc_neg : L'' ^ 2 - 3 * L'' + 1 / 4 < 0)
    (hC_pos : 0 < C) (hD_big : 2 * L'' * C / (L'' - L') + 1 ≤ D)
    (hd_nn : 0 ≤ d) (hd_le : d ≤ D) (he_pos : 0 < e) (he_bd : e ≤ L' * d - D / 2 + C) :
    e / (D + e) ≤ d / D - min (-(L'' ^ 2 - 3 * L'' + 1 / 4) / (4 * L'' * (L'' + 1 / 2)))
      (1 / (2 * L'')) := by
  have hL''_pos : 0 < L'' := by linarith
  have hD_pos : 0 < D := by
    have : 0 < 2 * L'' * C / (L'' - L') := div_pos (by positivity) (by linarith)
    linarith
  have hC_small : C ≤ (L'' - L') * (D / (2 * L'')) := by
    have h1 : 2 * L'' * C / (L'' - L') ≤ D := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (L'' - L') / (2 * L'') by positivity)
    have h3 : (L'' - L') / (2 * L'') * (2 * L'' * C / (L'' - L')) = C := by
      field_simp [hL''_pos.ne', (sub_pos.2 hL''_gt).ne']
    rw [h3] at h2
    calc C ≤ (L'' - L') / (2 * L'') * D := h2
      _ = (L'' - L') * (D / (2 * L'')) := by ring
  have hd_big : D / (2 * L'') ≤ d := by
    by_contra hlt
    push Not at hlt
    have h1 : L' * d < L' * (D / (2 * L'')) := mul_lt_mul_of_pos_left hlt (by linarith)
    have h2 : L' * (D / (2 * L'')) + (L'' - L') * (D / (2 * L'')) = D / 2 := by
      field_simp [hL''_pos.ne']; ring
    linarith
  have he_bd2 : e ≤ L'' * d - D / 2 := by
    have h1 : C ≤ (L'' - L') * d :=
      hC_small.trans (mul_le_mul_of_nonneg_left hd_big (sub_nonneg.2 hL''_gt.le))
    linarith
  let x : ℝ := d / D
  have hx_ge : 0 ≤ x := div_nonneg hd_nn hD_pos.le
  have hx_le : x ≤ 1 := (div_le_one hD_pos).2 hd_le
  have hdiv : e / D ≤ L'' * x - 1 / 2 := by
    rw [div_le_iff₀ hD_pos]
    have hx_mul : x * D = d := div_mul_cancel₀ d hD_pos.ne'
    have h1 : (L'' * x - 1 / 2) * D = L'' * d - D / 2 := by rw [← hx_mul]; ring
    linarith
  have hden_pos : 0 < L'' * x + 1 / 2 := by positivity
  have hstep1 : e / (D + e) ≤ (L'' * x - 1 / 2) / (L'' * x + 1 / 2) := by
    have h1 : e / (D + e) = (e / D) / (1 + e / D) := by
      field_simp [hD_pos.ne', (show D + e ≠ 0 by linarith)]
    rw [h1, div_le_div_iff₀ (by positivity) hden_pos]
    nlinarith
  have hQ_ge : -(L'' ^ 2 - 3 * L'' + 1 / 4) / (4 * L'') ≤
      L'' * x ^ 2 - (L'' - 1 / 2) * x + 1 / 2 := by
    have hsq : 0 ≤ L'' * (x - (L'' - 1 / 2) / (2 * L'')) ^ 2 := by positivity
    have hid : L'' * x ^ 2 - (L'' - 1 / 2) * x + 1 / 2 =
        L'' * (x - (L'' - 1 / 2) / (2 * L'')) ^ 2 +
        (-(L'' ^ 2 - 3 * L'' + 1 / 4) / (4 * L'')) := by
      field_simp [hL''_pos.ne']; ring
    linarith
  have hstep2 : -(L'' ^ 2 - 3 * L'' + 1 / 4) / (4 * L'' * (L'' + 1 / 2)) ≤
      x - (L'' * x - 1 / 2) / (L'' * x + 1 / 2) := by
    have hdiff : x - (L'' * x - 1 / 2) / (L'' * x + 1 / 2) =
        (L'' * x ^ 2 - (L'' - 1 / 2) * x + 1 / 2) / (L'' * x + 1 / 2) := by
      field_simp [hden_pos.ne']; ring
    rw [hdiff]
    have hden_le : L'' * x + 1 / 2 ≤ L'' + 1 / 2 := by nlinarith
    calc -(L'' ^ 2 - 3 * L'' + 1 / 4) / (4 * L'' * (L'' + 1 / 2))
        = (-(L'' ^ 2 - 3 * L'' + 1 / 4) / (4 * L'')) / (L'' + 1 / 2) := (div_div _ _ _).symm
      _ ≤ (-(L'' ^ 2 - 3 * L'' + 1 / 4) / (4 * L'')) / (L'' * x + 1 / 2) :=
          div_le_div_of_nonneg_left (div_nonneg (by linarith) (by positivity)) hden_pos hden_le
      _ ≤ (L'' * x ^ 2 - (L'' - 1 / 2) * x + 1 / 2) / (L'' * x + 1 / 2) :=
          div_le_div_of_nonneg_right hQ_ge hden_pos.le
  linarith [min_le_left (-(L'' ^ 2 - 3 * L'' + 1 / 4) / (4 * L'' * (L'' + 1 / 2))) (1 / (2 * L''))]

end GapPotential

/-! ### Part 3: Proof of Theorem 4.1(i) (`L < 3/2 + √2`) -/

/-- Boundedness of the convex-hull diameter `B t - A t` from the midpoint-nearest-neighbor step
inequality `|y (t + 2) - (A (t + 1) + B (t + 1)) / 2| ≤ L' * d (t + 1) + C` when `L' < 3/2 + √2`. -/
private lemma diameter_bddAbove_of_midpoint_step {L' C : ℝ} (hL'_ge1 : 1 ≤ L')
    (hL'_lt : L' < 3 / 2 + √2) (hC_pos : 0 < C) (y d : ℕ → ℝ)
    (xs : ℕ → List ℝ) (hxs0 : xs 0 = [y 0])
    (hxs_step : ∀ t, xs (t + 1) = insertSorted (y (t + 1)) (xs t))
    (hxs_ne : ∀ t, xs t ≠ []) (hxs_pw : ∀ t, (xs t).Pairwise (· < ·))
    (hd_le_all : ∀ t, ∀ z ∈ xs t, d (t + 1) ≤ |y (t + 1) - z|)
    (hd_exists : ∀ t, ∃ z ∈ xs t, d (t + 1) = |y (t + 1) - z|)
    (hstep_mid : ∀ t,
      |y (t + 2) - ((xs (t + 1)).head (hxs_ne (t + 1)) +
        (xs (t + 1)).getLast (hxs_ne (t + 1))) / 2| ≤ L' * d (t + 1) + C) :
    ∃ M : ℝ, ∀ t : ℕ, (xs t).getLast (hxs_ne t) - (xs t).head (hxs_ne t) ≤ M := by
  have hsq2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hrt2_gt1 : (1 : ℝ) < √2 := by nlinarith [Real.sqrt_nonneg 2]
  let L'' : ℝ := (L' + (3 / 2 + √2)) / 2
  have hL''_gt : L' < L'' := by dsimp only [L'']; linarith
  have hL''_lt : L'' < 3 / 2 + √2 := by dsimp only [L'']; linarith
  have hL''_pos : 0 < L'' := by linarith
  have hdisc_neg : L'' ^ 2 - 3 * L'' + 1 / 4 < 0 := by
    have h1 : -(√2) < L'' - 3 / 2 := by linarith
    have h2 : L'' - 3 / 2 < √2 := by linarith
    have h3 : (L'' - 3 / 2) ^ 2 < (√2) ^ 2 := sq_lt_sq.2 (by
      rw [abs_of_pos (by linarith : (0 : ℝ) < √2), abs_lt]; exact ⟨h1, h2⟩)
    linarith
  let A : ℕ → ℝ := fun t => (xs t).head (hxs_ne t)
  let B : ℕ → ℝ := fun t => (xs t).getLast (hxs_ne t)
  let D : ℕ → ℝ := fun t => B t - A t
  have hD_nn : ∀ t, 0 ≤ D t := fun t =>
    sub_nonneg.2 (head_le_of_mem (hxs_ne t) (hxs_pw t) (List.getLast_mem (hxs_ne t)))
  have hA_succ : ∀ t, A (t + 1) = min (y (t + 1)) (A t) := fun t => by
    dsimp only [A]; simp only [hxs_step]; exact head_insertSorted (hxs_ne t)
  have hB_succ : ∀ t, B (t + 1) = max (y (t + 1)) (B t) := fun t => by
    dsimp only [B]; simp only [hxs_step]; exact getLast_insertSorted (hxs_ne t) (hxs_pw t)
  have hD_mono : ∀ t, D t ≤ D (t + 1) := fun t => by
    dsimp only [D]; rw [hA_succ, hB_succ]
    linarith [min_le_right (y (t + 1)) (A t), le_max_right (y (t + 1)) (B t)]
  have hy_mem : ∀ t, y t ∈ xs t := by
    intro t
    cases t with
    | zero => rw [hxs0]; exact List.mem_singleton_self _
    | succ t => rw [hxs_step]; exact mem_insertSorted.2 (Or.inl rfl)
  have hd_nn_succ : ∀ t, 0 ≤ d (t + 1) := fun t => by
    obtain ⟨z, _, hz⟩ := hd_exists t; rw [hz]; exact abs_nonneg _
  have hd_le_D_succ : ∀ t, d (t + 1) ≤ D (t + 1) := fun t => by
    obtain ⟨z, hz_mem, hz_eq⟩ := hd_exists t
    have hz_in : z ∈ xs (t + 1) := by rw [hxs_step]; exact mem_insertSorted.2 (Or.inr hz_mem)
    have h1 := head_le_of_mem (hxs_ne (t + 1)) (hxs_pw (t + 1)) hz_in
    have h2 := le_getLast_of_mem (hxs_ne (t + 1)) (hxs_pw (t + 1)) hz_in
    have h3 := head_le_of_mem (hxs_ne (t + 1)) (hxs_pw (t + 1)) (hy_mem (t + 1))
    have h4 := le_getLast_of_mem (hxs_ne (t + 1)) (hxs_pw (t + 1)) (hy_mem (t + 1))
    rw [hz_eq, abs_le]; dsimp only [D, A, B]; constructor <;> linarith
  let δ₀ : ℝ := -(L'' ^ 2 - 3 * L'' + 1 / 4) / (4 * L'' * (L'' + 1 / 2))
  have hδ₀_pos : 0 < δ₀ := div_pos (by linarith) (by positivity)
  let δ : ℝ := min δ₀ (1 / (2 * L''))
  have hδ_pos : 0 < δ := lt_min hδ₀_pos (by positivity)
  let D_star : ℝ := 2 * L'' * C / (L'' - L') + 1
  have hD_star_pos : 0 < D_star := by dsimp only [D_star]; positivity
  by_cases hex : ∃ t₀ : ℕ, 1 ≤ t₀ ∧ D_star ≤ D t₀
  · obtain ⟨t₀, ht₀_ge1, hDt₀⟩ := hex
    let Φ : ℕ → ℕ := fun t =>
      sumGapWeight (δ * D t) (gaps (xs t)) + bankCost (Nat.floor (d t / (δ * D t)))
    have hD_ge : ∀ t, t₀ ≤ t → D_star ≤ D t := by
      intro t ht
      induction ht with
      | refl => exact hDt₀
      | @step k _ ih => exact ih.trans (hD_mono k)
    have hΦ_step : ∀ t, t₀ ≤ t →
        Φ (t + 1) ≤ Φ t ∧ (D t < D (t + 1) → Φ (t + 1) + 1 ≤ Φ t) := by
      intro t ht
      have ht_ge1 : 1 ≤ t := ht₀_ge1.trans ht
      obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
      have hDt_ge : D_star ≤ D (t' + 1) := hD_ge (t' + 1) ht
      have hDt_pos : 0 < D (t' + 1) := lt_of_lt_of_le hD_star_pos hDt_ge
      have hscale_pos : 0 < δ * D (t' + 1) := mul_pos hδ_pos hDt_pos
      have hstep := hstep_mid t'
      by_cases hout : y (t' + 2) < A (t' + 1) ∨ B (t' + 1) < y (t' + 2)
      · let e : ℝ := if y (t' + 2) < A (t' + 1) then A (t' + 1) - y (t' + 2)
          else y (t' + 2) - B (t' + 1)
        have hAB : A (t' + 1) ≤ B (t' + 1) := by
          have := hD_nn (t' + 1); dsimp only [D] at this; linarith
        have he_pos : 0 < e := by
          rcases hout with hlt | hgt
          · dsimp only [e]; simp only [hlt, ↓reduceIte]; linarith
          · have hnlt : ¬ y (t' + 2) < A (t' + 1) := by linarith
            dsimp only [e]; simp only [hnlt, ↓reduceIte]; linarith
        have hD_next : D (t' + 2) = D (t' + 1) + e := by
          dsimp only [D]; rw [hA_succ, hB_succ]
          rcases hout with hlt | hgt
          · dsimp only [e]; simp only [hlt, ↓reduceIte, min_eq_left hlt.le,
              max_eq_right (by linarith : y (t' + 2) ≤ B (t' + 1))]; ring
          · have hge_A : A (t' + 1) ≤ y (t' + 2) := by linarith
            dsimp only [e]; simp only [not_lt.2 hge_A, ↓reduceIte, min_eq_right hge_A,
              max_eq_left hgt.le]; ring
        have hd_next_eq : d (t' + 2) = e := by
          obtain ⟨z, hz_mem, hz_eq⟩ := hd_exists (t' + 1)
          have hle_e : d (t' + 2) ≤ e := by
            rcases hout with hlt | hgt
            · have h1 := hd_le_all (t' + 1) (A (t' + 1)) (List.head_mem (hxs_ne (t' + 1)))
              dsimp only [e]; simp only [hlt, ↓reduceIte]
              rwa [abs_sub_comm, abs_of_pos (by linarith)] at h1
            · have hge_A : A (t' + 1) ≤ y (t' + 2) := by linarith
              have h1 := hd_le_all (t' + 1) (B (t' + 1)) (List.getLast_mem (hxs_ne (t' + 1)))
              dsimp only [e]; simp only [not_lt.2 hge_A, ↓reduceIte]
              rwa [abs_of_pos (by linarith)] at h1
          have hge_e : e ≤ d (t' + 2) := by
            rw [hz_eq]
            have hz_lo : A (t' + 1) ≤ z :=
              head_le_of_mem (hxs_ne (t' + 1)) (hxs_pw (t' + 1)) hz_mem
            have hz_hi : z ≤ B (t' + 1) :=
              le_getLast_of_mem (hxs_ne (t' + 1)) (hxs_pw (t' + 1)) hz_mem
            rcases hout with hlt | hgt
            · dsimp only [e]; simp only [hlt, ↓reduceIte]
              rw [abs_sub_comm, abs_of_pos (by linarith)]; linarith
            · have hge_A : A (t' + 1) ≤ y (t' + 2) := by linarith
              dsimp only [e]; simp only [not_lt.2 hge_A, ↓reduceIte]
              rw [abs_of_pos (by linarith)]; linarith
          exact le_antisymm hle_e hge_e
        have he_bd1 : e ≤ L' * d (t' + 1) - D (t' + 1) / 2 + C := by
          rcases hout with hlt | hgt
          · dsimp only [e]; simp only [hlt, ↓reduceIte]
            have h1 : (A (t' + 1) + B (t' + 1)) / 2 - y (t' + 2) ≤ L' * d (t' + 1) + C := by
              linarith [(abs_le.1 hstep).1]
            dsimp only [D]; linarith
          · have hge_A : A (t' + 1) ≤ y (t' + 2) := by linarith
            dsimp only [e]; simp only [not_lt.2 hge_A, ↓reduceIte]
            have h1 : y (t' + 2) - (A (t' + 1) + B (t' + 1)) / 2 ≤ L' * d (t' + 1) + C := by
              linarith [(abs_le.1 hstep).2]
            dsimp only [D]; linarith
        have hratio_drop : e / D (t' + 2) ≤ d (t' + 1) / D (t' + 1) - δ := by
          rw [hD_next]
          exact ratio_contraction_of_lt_crit hL'_ge1 hL''_gt hdisc_neg hC_pos hDt_ge
            (hd_nn_succ t') (hd_le_D_succ t') he_pos he_bd1
        have hDt2_pos : 0 < D (t' + 2) := by linarith
        let m₁ := Nat.floor (d (t' + 1) / (δ * D (t' + 1)))
        let m₂ := Nat.floor (d (t' + 2) / (δ * D (t' + 2)))
        have hm_drop : m₂ + 1 ≤ m₁ := by
          have h1 : d (t' + 2) / (δ * D (t' + 2)) + 1 ≤ d (t' + 1) / (δ * D (t' + 1)) := by
            rw [hd_next_eq]
            have h2 : e / (δ * D (t' + 2)) = (e / D (t' + 2)) / δ := by
              rw [mul_comm δ, div_div]
            have h3 : d (t' + 1) / (δ * D (t' + 1)) = (d (t' + 1) / D (t' + 1)) / δ := by
              rw [mul_comm δ, div_div]
            rw [h2, h3]
            have h4 := div_le_div_of_nonneg_right hratio_drop hδ_pos.le
            rw [sub_div, div_self hδ_pos.ne'] at h4
            linarith
          have hfl1 : Nat.floor (d (t' + 2) / (δ * D (t' + 2)) + 1) = m₂ + 1 :=
            Nat.floor_add_one (div_nonneg (hd_nn_succ (t' + 1)) (mul_pos hδ_pos hDt2_pos).le)
          rw [← hfl1]
          exact Nat.floor_mono h1
        have hsg_ins : sumGapWeight (δ * D (t' + 2)) (gaps (xs (t' + 2))) =
            sumGapWeight (δ * D (t' + 2)) (gaps (xs (t' + 1))) +
              gapWeight (δ * D (t' + 2)) e := by
          rw [hxs_step (t' + 1)]
          rcases hout with hlt | hgt
          · dsimp only [e]; simp only [hlt, ↓reduceIte]
            rw [sumGapWeight_insertSorted_lt (hxs_ne (t' + 1)) hlt, add_comm]
          · have hge_A : A (t' + 1) ≤ y (t' + 2) := by linarith
            dsimp only [e]; simp only [not_lt.2 hge_A, ↓reduceIte]
            exact sumGapWeight_insertSorted_gt (hxs_ne (t' + 1)) (hxs_pw (t' + 1)) hgt
        have hsg_mono : sumGapWeight (δ * D (t' + 2)) (gaps (xs (t' + 1))) ≤
            sumGapWeight (δ * D (t' + 1)) (gaps (xs (t' + 1))) :=
          sumGapWeight_mono_scale hscale_pos
            (mul_le_mul_of_nonneg_left (by linarith) hδ_pos.le) (gaps_nonneg (hxs_pw (t' + 1)))
        have hgw_e : gapWeight (δ * D (t' + 2)) e ≤ 5 ^ (m₁ - 1) := by
          dsimp only [gapWeight]
          rw [← hd_next_eq]
          change (if m₂ = 0 then 0 else 5 ^ m₂) ≤ 5 ^ (m₁ - 1)
          split_ifs
          · exact Nat.zero_le _
          · exact Nat.pow_le_pow_right (by decide) (by omega)
        have hbc_drop : bankCost m₂ + 2 * 5 ^ m₁ ≤ bankCost m₁ := by
          have hbc_m : bankCost m₂ ≤ bankCost (m₁ - 1) := bankCost_mono (by omega)
          have hbc_s : bankCost m₁ = bankCost (m₁ - 1) + 2 * 5 ^ m₁ := by
            conv_lhs => rw [show m₁ = (m₁ - 1) + 1 by omega]
            simp only [bankCost, show m₁ - 1 + 1 = m₁ by omega]
          omega
        have h5_step : 5 ^ (m₁ - 1) + 1 ≤ 2 * 5 ^ m₁ := by
          have h1 : 5 ^ m₁ = 5 * 5 ^ (m₁ - 1) := by
            conv_lhs => rw [show m₁ = (m₁ - 1) + 1 by omega, pow_succ]
            ring
          have h2 : 1 ≤ 5 ^ (m₁ - 1) := Nat.one_le_pow _ _ (by decide)
          omega
        have hstrict : Φ (t' + 2) + 1 ≤ Φ (t' + 1) := by
          dsimp only [Φ]
          rw [hsg_ins]
          change sumGapWeight (δ * D (t' + 2)) (gaps (xs (t' + 1))) +
            gapWeight (δ * D (t' + 2)) e + bankCost m₂ + 1 ≤
            sumGapWeight (δ * D (t' + 1)) (gaps (xs (t' + 1))) + bankCost m₁
          omega
        exact ⟨Nat.le_of_succ_le hstrict, fun _ => hstrict⟩
      · push Not at hout
        have hD_eq : D (t' + 2) = D (t' + 1) := by
          dsimp only [D]; rw [hA_succ, hB_succ, min_eq_right hout.1, max_eq_right hout.2]
        have hbet := sumGapWeight_insertSorted_between (v := y (t' + 2)) (d := d (t' + 2))
          hscale_pos (hxs_ne (t' + 1)) (hxs_pw (t' + 1)) hout.1 hout.2 (hd_le_all (t' + 1))
        have hle : Φ (t' + 2) ≤ Φ (t' + 1) := by
          dsimp only [Φ]
          rw [hD_eq, hxs_step (t' + 1)]
          exact hbet.trans (Nat.le_add_right _ _)
        exact ⟨hle, fun hlt => absurd hD_eq hlt.ne'⟩
    have hconst_after : ∀ N : ℕ, ∀ t : ℕ, t₀ ≤ t → Φ t ≤ N → ∃ T : ℕ, ∀ s, T ≤ s → D s ≤ D T := by
      intro N
      induction N with
      | zero =>
        intro t ht hΦ0
        refine ⟨t, fun s hs => ?_⟩
        induction hs with
        | refl => exact le_rfl
        | @step k hk ih =>
          have h1 := hΦ_step k (ht.trans hk)
          have hΦk : Φ k = 0 := by
            have hmono : ∀ j, t ≤ j → Φ j ≤ Φ t := fun j hj => by
              induction hj with
              | refl => exact le_rfl
              | @step r hr ihr => exact (hΦ_step r (ht.trans hr)).1.trans ihr
            have := hmono k hk; omega
          have hle : D (k + 1) ≤ D k := by
            by_contra hgt; push Not at hgt
            have := h1.2 hgt; omega
          exact hle.trans ih
      | succ N ih =>
        intro t ht hΦN
        by_cases hgrow : ∃ s, t ≤ s ∧ D s < D (s + 1)
        · obtain ⟨s, hs, hlt⟩ := hgrow
          have hmono : ∀ j, t ≤ j → Φ j ≤ Φ t := fun j hj => by
            induction hj with
            | refl => exact le_rfl
            | @step r hr ihr => exact (hΦ_step r (ht.trans hr)).1.trans ihr
          have hdrop := (hΦ_step s (ht.trans hs)).2 hlt
          have hΦs1 : Φ (s + 1) ≤ N := by have := hmono s hs; omega
          exact ih (s + 1) (ht.trans (hs.trans (Nat.le_succ s))) hΦs1
        · push Not at hgrow
          refine ⟨t, fun s hs => ?_⟩
          induction hs with
          | refl => exact le_rfl
          | @step k hk ih_k => exact (hgrow k hk).trans ih_k
    have hD_le : ∀ a b, a ≤ b → D a ≤ D b := fun a b hab => by
      induction hab with
      | refl => exact le_rfl
      | @step k _ ih => exact ih.trans (hD_mono k)
    obtain ⟨T, hT⟩ := hconst_after (Φ t₀) t₀ le_rfl le_rfl
    refine ⟨D T, fun t => ?_⟩
    rcases le_total t T with hle | hge
    · exact hD_le t T hle
    · exact hT t hge
  · push Not at hex
    refine ⟨max (D 0) D_star, fun t => ?_⟩
    cases t with
    | zero => exact le_max_left _ _
    | succ t => exact (hex (t + 1) (Nat.succ_le_succ (Nat.zero_le _))).le.trans (le_max_right _ _)

/-- **Feedback can stabilise every system with uncertainty below `3/2 + √2`** (Xie and Guo,
IEEE Trans. Automat. Control 45 (2000); stated as Guo, Proc. ICM 2002, arXiv:math/0305011,
Theorem 4.1(i)). Let `L < 3/2 + √2`. There is a feedback law `u_t = h_t(y_0, …, y_t)`, with
each `h_t` Lebesgue measurable as in the source, such that for every noise bound `W > 0`, every
`f : ℝ → ℝ` with generalized Lipschitz quasi-norm `‖f‖ ≤ L`, every noise sequence with
`|w_t| ≤ W` and every initial value `y_0`, the closed loop `y_{t+1} = f(y_t) + u_t + w_{t+1}`
satisfies `sup_t (|y_t| + |u_t|) < ∞`. -/
public theorem exists_feedback_bddAbove_of_lt (L : ℝ) (hL : L < 3 / 2 + √2) :
    ∃ h : (t : ℕ) → (Fin (t + 1) → ℝ) → ℝ, (∀ t, NullMeasurable (h t) volume) ∧
      ∀ W : ℝ, 0 < W →
      ∀ f : ℝ → ℝ, (∀ L' > L, ∃ a : ℝ, ∀ x x', |f x - f x'| ≤ L' * (|x - x'| + a)) →
      ∀ w : ℕ → ℝ, (∀ t, |w t| ≤ W) →
      ∀ y u : ℕ → ℝ, (∀ t, u t = h t (fun i => y i)) →
        (∀ t, y (t + 1) = f (y t) + u t + w (t + 1)) →
        BddAbove (range fun t => |y t| + |u t|) := by
  refine ⟨midpointNNLaw, fun t => (measurable_midpointNNLaw t).nullMeasurable, ?_⟩
  intro W hW f hf w hw y u hu hy
  have hsq2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hrt2_gt1 : (1 : ℝ) < √2 := by nlinarith [Real.sqrt_nonneg 2]
  let L' : ℝ := max 1 ((L + (3 / 2 + √2)) / 2)
  have hL'_gt_L : L < L' := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hL'_ge1 : 1 ≤ L' := le_max_left _ _
  have hL'_lt : L' < 3 / 2 + √2 := max_lt (by linarith) (by linarith)
  obtain ⟨a, ha⟩ := hf L' hL'_gt_L
  let C : ℝ := L' * |a| + 2 * W + 1
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  let xs : ℕ → List ℝ := Nat.rec [y 0] (fun t prev => insertSorted (y (t + 1)) prev)
  have hxs_ne : ∀ t, xs t ≠ [] := fun t => by
    induction t with
    | zero => simp [xs]
    | succ t _ => exact insertSorted_ne_nil _ _
  have hxs_pw : ∀ t, (xs t).Pairwise (· < ·) := fun t => by
    induction t with
    | zero => simp [xs]
    | succ t ih => exact pairwise_insertSorted ih
  have hmem_xs : ∀ t z, z ∈ xs t ↔ ∃ i : Fin (t + 1), y i = z := fun t => by
    induction t with
    | zero =>
      intro z
      change z ∈ [y 0] ↔ _
      simp only [List.mem_singleton]
      exact ⟨fun h => ⟨0, h.symm⟩, fun ⟨i, hi⟩ => by rw [Fin.eq_zero i] at hi; exact hi.symm⟩
    | succ t ih =>
      intro z
      change z ∈ insertSorted (y (t + 1)) (xs t) ↔ _
      rw [mem_insertSorted, ih]
      constructor
      · rintro (rfl | ⟨i, rfl⟩)
        · exact ⟨Fin.last (t + 1), rfl⟩
        · exact ⟨i.castSucc, rfl⟩
      · rintro ⟨i, rfl⟩
        refine Fin.lastCases (Or.inl rfl) (fun j => Or.inr ⟨j, rfl⟩) i
  have hA_eq : ∀ t, (xs t).head (hxs_ne t) = vecMin (fun i : Fin (t + 1) => y i) := fun t => by
    apply le_antisymm
    · obtain ⟨i, hi⟩ := exists_vecMin_eq (fun i : Fin (t + 1) => y i)
      rw [hi]
      exact head_le_of_mem (hxs_ne t) (hxs_pw t) ((hmem_xs t _).2 ⟨i, rfl⟩)
    · obtain ⟨i, hi⟩ := (hmem_xs t _).1 (List.head_mem (hxs_ne t))
      rw [← hi]
      exact vecMin_le (fun i : Fin (t + 1) => y i) i
  have hB_eq : ∀ t, (xs t).getLast (hxs_ne t) = vecMax (fun i : Fin (t + 1) => y i) := fun t => by
    apply le_antisymm
    · obtain ⟨i, hi⟩ := (hmem_xs t _).1 (List.getLast_mem (hxs_ne t))
      rw [← hi]
      exact le_vecMax (fun i : Fin (t + 1) => y i) i
    · obtain ⟨i, hi⟩ := exists_vecMax_eq (fun i : Fin (t + 1) => y i)
      rw [hi]
      exact le_getLast_of_mem (hxs_ne t) (hxs_pw t) ((hmem_xs t _).2 ⟨i, rfl⟩)
  let z_obs : ℕ → ℝ := fun s => y (s + 1) - u s
  have hz_obs : ∀ s, z_obs s = f (y s) + w (s + 1) := fun s => by
    dsimp only [z_obs]; linarith [hy s]
  let d : ℕ → ℝ := fun t =>
    match t with
    | 0 => 0
    | t + 1 =>
      (nearestPair (y (t + 1)) (fun s : Fin (t + 1) => y s)
        (fun s : Fin (t + 1) => z_obs s)).1
  have hd_le_all : ∀ t, ∀ z ∈ xs t, d (t + 1) ≤ |y (t + 1) - z| := by
    intro t z hz
    obtain ⟨s, rfl⟩ := (hmem_xs t z).1 hz
    exact (nearestPair_spec (y (t + 1)) (fun i : Fin (t + 1) => y i)
      (fun i : Fin (t + 1) => z_obs i)).1 s
  have hd_exists : ∀ t, ∃ z ∈ xs t, d (t + 1) = |y (t + 1) - z| := by
    intro t
    obtain ⟨s, hs_d, _⟩ := (nearestPair_spec (y (t + 1)) (fun i : Fin (t + 1) => y i)
      (fun i : Fin (t + 1) => z_obs i)).2
    exact ⟨y s, (hmem_xs t _).2 ⟨s, rfl⟩, hs_d⟩
  have hu_succ_eq : ∀ t, u (t + 1) =
      ((xs (t + 1)).head (hxs_ne (t + 1)) + (xs (t + 1)).getLast (hxs_ne (t + 1))) / 2 -
      (nearestPair (y (t + 1)) (fun s : Fin (t + 1) => y s)
        (fun s : Fin (t + 1) => z_obs s)).2 := by
    intro t
    have h1 := hu (t + 1)
    rw [midpointNNLaw] at h1
    rw [hA_eq (t + 1), hB_eq (t + 1)]
    have hz_fun : (fun s : Fin (t + 1) =>
        y s.succ - midpointNNLaw s.1 (fun j : Fin (s.1 + 1) => y j.1)) =
        (fun s : Fin (t + 1) => z_obs s) := by
      funext s
      change y (s.1 + 1) - midpointNNLaw s.1 (fun j : Fin (s.1 + 1) => y j.1) = y (s.1 + 1) - u s.1
      rw [← hu s.1]
    simpa only [Fin.val_last, Fin.val_castSucc, hz_fun] using h1
  have hstep_mid : ∀ t : ℕ,
      |y (t + 2) - ((xs (t + 1)).head (hxs_ne (t + 1)) +
        (xs (t + 1)).getLast (hxs_ne (t + 1))) / 2| ≤ L' * d (t + 1) + C := by
    intro t
    obtain ⟨s, hs_d, hs_z⟩ := (nearestPair_spec (y (t + 1)) (fun i : Fin (t + 1) => y i)
      (fun i : Fin (t + 1) => z_obs i)).2
    have hdiff : y (t + 2) - ((xs (t + 1)).head (hxs_ne (t + 1)) +
        (xs (t + 1)).getLast (hxs_ne (t + 1))) / 2 =
        (f (y (t + 1)) - f (y s)) + (w (t + 2) - w (s + 1)) := by
      have h2 := hy (t + 1)
      have h3 := hz_obs s
      rw [hu_succ_eq t, hs_z, h3] at h2
      linarith
    rw [hdiff]
    have hf_bd : |f (y (t + 1)) - f (y s)| ≤ L' * (|y (t + 1) - y s| + |a|) := by
      have h1 := ha (y (t + 1)) (y s)
      have h2 : a ≤ |a| := le_abs_self a
      nlinarith
    have hw_bd : |w (t + 2) - w (s + 1)| ≤ 2 * W := by
      calc |w (t + 2) - w (s + 1)|
          ≤ |w (t + 2)| + |w (s + 1)| := abs_sub _ _
        _ ≤ W + W := add_le_add (hw _) (hw _)
        _ = 2 * W := by ring
    have hd_eq : d (t + 1) = |y (t + 1) - y s| := hs_d
    calc |(f (y (t + 1)) - f (y s)) + (w (t + 2) - w (s + 1))|
        ≤ |f (y (t + 1)) - f (y s)| + |w (t + 2) - w (s + 1)| := abs_add_le _ _
      _ ≤ L' * (d (t + 1) + |a|) + 2 * W := by rw [hd_eq]; linarith
      _ ≤ L' * d (t + 1) + C := by dsimp only [C]; linarith
  obtain ⟨M, hM⟩ := diameter_bddAbove_of_midpoint_step hL'_ge1 hL'_lt hC_pos y d xs rfl
    (fun _ => rfl) hxs_ne hxs_pw hd_le_all hd_exists hstep_mid
  have hy_bdd : ∀ t : ℕ, |y t| ≤ |y 0| + M := by
    intro t
    have h0_lo := head_le_of_mem (hxs_ne t) (hxs_pw t) ((hmem_xs t _).2 ⟨0, rfl⟩)
    have h0_hi := le_getLast_of_mem (hxs_ne t) (hxs_pw t) ((hmem_xs t _).2 ⟨0, rfl⟩)
    have ht_lo := head_le_of_mem (hxs_ne t) (hxs_pw t) ((hmem_xs t _).2 ⟨Fin.last t, rfl⟩)
    have ht_hi := le_getLast_of_mem (hxs_ne t) (hxs_pw t) ((hmem_xs t _).2 ⟨Fin.last t, rfl⟩)
    simp only [Fin.val_zero, Fin.val_last] at h0_lo h0_hi ht_lo ht_hi
    have hdiff : |y t - y 0| ≤ M := by
      have h1 : |y t - y 0| ≤ (xs t).getLast (hxs_ne t) - (xs t).head (hxs_ne t) := by
        rw [abs_le]; constructor <;> linarith
      exact h1.trans (hM t)
    calc |y t| = |(y t - y 0) + y 0| := by ring_nf
      _ ≤ |y t - y 0| + |y 0| := abs_add_le _ _
      _ ≤ |y 0| + M := by linarith
  let B_y : ℝ := |y 0| + M
  have hBy_nn : 0 ≤ B_y := le_trans (abs_nonneg (y 0)) (hy_bdd 0)
  let B_u : ℝ := B_y + |f 0| + L' * (B_y + |a|) + W
  have hu_bdd : ∀ t : ℕ, |u t| ≤ B_u := by
    intro t
    cases t with
    | zero =>
      have hu0 : u 0 = 0 := by simpa [midpointNNLaw] using hu 0
      rw [hu0, abs_zero]
      dsimp only [B_u]; positivity
    | succ t =>
      obtain ⟨s, _, hs_z⟩ := (nearestPair_spec (y (t + 1)) (fun i : Fin (t + 1) => y i)
        (fun i : Fin (t + 1) => z_obs i)).2
      rw [hu_succ_eq t, hs_z, hz_obs]
      have hA_bd : |(xs (t + 1)).head (hxs_ne (t + 1))| ≤ B_y := by
        obtain ⟨i, hi⟩ := (hmem_xs (t + 1) _).1 (List.head_mem (hxs_ne (t + 1)))
        rw [← hi]; exact hy_bdd i
      have hB_bd : |(xs (t + 1)).getLast (hxs_ne (t + 1))| ≤ B_y := by
        obtain ⟨i, hi⟩ := (hmem_xs (t + 1) _).1 (List.getLast_mem (hxs_ne (t + 1)))
        rw [← hi]; exact hy_bdd i
      have hmid_bd : |((xs (t + 1)).head (hxs_ne (t + 1)) +
          (xs (t + 1)).getLast (hxs_ne (t + 1))) / 2| ≤ B_y := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith [abs_add_le ((xs (t + 1)).head (hxs_ne (t + 1)))
          ((xs (t + 1)).getLast (hxs_ne (t + 1)))]
      have hf_bd : |f (y s)| ≤ |f 0| + L' * (B_y + |a|) := by
        have hfs0 := ha (y s) 0
        rw [sub_zero] at hfs0
        have hys_bd : |y s| ≤ B_y := hy_bdd s
        have ha_le : a ≤ |a| := le_abs_self a
        calc |f (y s)| = |(f (y s) - f 0) + f 0| := by ring_nf
          _ ≤ |f (y s) - f 0| + |f 0| := abs_add_le _ _
          _ ≤ L' * (B_y + |a|) + |f 0| := by nlinarith
          _ = |f 0| + L' * (B_y + |a|) := by ring
      have hw_bd : |w (s + 1)| ≤ W := hw (s + 1)
      have htri1 := abs_sub (((xs (t + 1)).head (hxs_ne (t + 1)) +
        (xs (t + 1)).getLast (hxs_ne (t + 1))) / 2) (f (y s) + w (s + 1))
      have htri2 := abs_add_le (f (y s)) (w (s + 1))
      dsimp only [B_u]; linarith
  refine ⟨B_y + B_u, ?_⟩
  rintro _ ⟨t, rfl⟩
  exact add_le_add (hy_bdd t) (hu_bdd t)

/-! ### Part 4: Proof of Theorem 4.1(ii) (`3/2 + √2 ≤ L`) -/

section Adversary

/-- Inductive adversary state at step `t` for the lower bound `L ≥ 3/2 + √2`. -/
private structure AdvState (L W y₀ : ℝ) (h : (t : ℕ) → (Fin (t + 1) → ℝ) → ℝ) (t : ℕ) where
  y : Fin (t + 1) → ℝ
  u : Fin t → ℝ
  fv : Fin t → ℝ
  w : Fin (t + 1) → ℝ
  hy0 : y 0 = y₀
  hu_eq : ∀ s : Fin t, u s = h s.1 (fun j : Fin (s.1 + 1) => y ⟨j.1, by omega⟩)
  hstep : ∀ s : Fin t, y ⟨s.1 + 1, by omega⟩ = fv s + u s + w ⟨s.1 + 1, by omega⟩
  hw_bd : ∀ s : Fin (t + 1), |w s| ≤ W
  hlip : ∀ i j : Fin t, |fv i - fv j| ≤ L * |y ⟨i.1, by omega⟩ - y ⟨j.1, by omega⟩|
  a_prev : ℝ
  b_prev : ℝ
  i_min : Fin (t + 1)
  i_max : Fin (t + 1)
  hmin_le : ∀ i : Fin (t + 1), i.1 < t → a_prev ≤ y i
  hmax_ge : ∀ i : Fin (t + 1), i.1 < t → y i ≤ b_prev
  hmin_lt : t ≠ 0 → i_min.1 < t ∧ y i_min = a_prev
  hmax_lt : t ≠ 0 → i_max.1 < t ∧ y i_max = b_prev
  d : ℝ
  hd_def : t ≠ 0 → (y (Fin.last t) = b_prev + d ∨ y (Fin.last t) = a_prev - d)
  hd_grow : t ≠ 0 → (1 + √2 / 2) ^ (t - 1) * W ≤ d
  hW_le : t ≠ 0 → (b_prev - a_prev) + d ≤ (1 + √2) * d

/-- Build the next adversary state `t → t + 1` given `L ≥ 3/2 + √2` and `W > 0`. -/
private noncomputable def advStep {L W y₀ : ℝ} {h : (t : ℕ) → (Fin (t + 1) → ℝ) → ℝ}
    (hL : 3 / 2 + √2 ≤ L) (hW : 0 < W) :
    ∀ {t : ℕ}, AdvState L W y₀ h t → AdvState L W y₀ h (t + 1)
  | 0, st =>
    let u0 : ℝ := h 0 st.y
    let w1 : ℝ := if y₀ ≤ u0 then W else -W
    let y1 : ℝ := u0 + w1
    let d1 : ℝ := |y1 - y₀|
    have hL_nn : 0 ≤ L := by linarith [Real.sqrt_nonneg 2]
    have hw1_bd : |w1| ≤ W := by
      dsimp only [w1]; split_ifs <;> simp [abs_of_pos hW]
    have hd1_ge : W ≤ d1 := by
      dsimp only [d1, y1, w1]
      split_ifs with hle
      · rw [abs_of_pos (by linarith)]; linarith
      · rw [abs_of_neg (by linarith)]; linarith
    have hy1_out : y1 = y₀ + d1 ∨ y1 = y₀ - d1 := by
      dsimp only [d1, y1, w1]
      split_ifs with hle
      · left; rw [abs_of_pos (by linarith)]; ring
      · right; rw [abs_of_neg (by linarith)]; ring
    { y := (Fin.snoc st.y y1 : Fin 2 → ℝ)
      u := fun _ => u0
      fv := fun _ => 0
      w := (Fin.snoc st.w w1 : Fin 2 → ℝ)
      hy0 := by simp [Fin.snoc, st.hy0]
      hu_eq := fun s => by
        rw [Fin.eq_zero s]
        dsimp only [u0, Fin.val_zero]
        congr 1; funext j; simp [Fin.snoc, Fin.eq_zero j]
      hstep := fun s => by
        rw [Fin.eq_zero s]
        simp [Fin.snoc, y1]
      hw_bd := fun s => Fin.lastCases (by simpa [Fin.snoc] using hw1_bd)
        (fun j => by simpa [Fin.snoc] using st.hw_bd j) s
      hlip := fun _ _ => by simp
      a_prev := y₀
      b_prev := y₀
      i_min := 0
      i_max := 0
      hmin_le := fun i hi => by
        have : i = 0 := Fin.ext (Nat.lt_one_iff.1 hi)
        rw [this]; simp [Fin.snoc, st.hy0]
      hmax_ge := fun i hi => by
        have : i = 0 := Fin.ext (Nat.lt_one_iff.1 hi)
        rw [this]; simp [Fin.snoc, st.hy0]
      hmin_lt := fun _ => ⟨by simp, by simp [Fin.snoc, st.hy0]⟩
      hmax_lt := fun _ => ⟨by simp, by simp [Fin.snoc, st.hy0]⟩
      d := d1
      hd_def := fun _ => by simpa [Fin.snoc] using hy1_out
      hd_grow := fun _ => by simpa using hd1_ge
      hW_le := fun _ => by
        have hd1_pos : 0 < d1 := lt_of_lt_of_le hW hd1_ge
        have hrt2 : (0 : ℝ) ≤ √2 := Real.sqrt_nonneg 2
        nlinarith }
  | t + 1, st =>
    let r : ℝ := 1 + √2 / 2
    have hsq2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hrt2_pos : (0 : ℝ) < √2 := Real.sqrt_pos.2 (by norm_num)
    have hr_pos : 0 < r := by dsimp only [r]; positivity
    have hne : t + 1 ≠ 0 := Nat.succ_ne_zero t
    have hmin_lt := st.hmin_lt hne
    have hmax_lt := st.hmax_lt hne
    have hd_def := st.hd_def hne
    have hd_grow := st.hd_grow hne
    have hW_le := st.hW_le hne
    have hd_pos : 0 < st.d := lt_of_lt_of_le (mul_pos (pow_pos hr_pos _) hW) hd_grow
    let is_right : Prop := st.y (Fin.last (t + 1)) = st.b_prev + st.d
    have hdec : Decidable is_right := Classical.dec _
    let a_new : ℝ := if is_right then st.a_prev else st.a_prev - st.d
    let b_new : ℝ := if is_right then st.b_prev + st.d else st.b_prev
    let i_min_new : Fin (t + 2) := if is_right then st.i_min else Fin.last (t + 1)
    let i_max_new : Fin (t + 2) := if is_right then Fin.last (t + 1) else st.i_max
    let s_near : Fin (t + 1) :=
      if is_right then ⟨st.i_max.1, hmax_lt.1⟩ else ⟨st.i_min.1, hmin_lt.1⟩
    let u_curr : ℝ := h (t + 1) st.y
    let c_mid : ℝ := st.fv s_near + u_curr
    let y_plus : ℝ := c_mid + L * st.d + W
    let y_minus : ℝ := c_mid - L * st.d - W
    let pick_plus : Prop := a_new - y_minus ≤ y_plus - b_new
    have hdec2 : Decidable pick_plus := Classical.dec _
    let f_curr : ℝ := if pick_plus then st.fv s_near + L * st.d else st.fv s_near - L * st.d
    let w_next : ℝ := if pick_plus then W else -W
    let y_next : ℝ := f_curr + u_curr + w_next
    let d_next : ℝ := if pick_plus then y_next - b_new else a_new - y_next
    let yVec : Fin (t + 3) → ℝ := Fin.snoc st.y y_next
    let uVec : Fin (t + 2) → ℝ := Fin.snoc st.u u_curr
    let fvVec : Fin (t + 2) → ℝ := Fin.snoc st.fv f_curr
    let wVec : Fin (t + 3) → ℝ := Fin.snoc st.w w_next
    have hyVec_lt : ∀ (k : ℕ) (hk : k < t + 2), yVec ⟨k, by omega⟩ = st.y ⟨k, hk⟩ := fun k hk => by
      change (Fin.snoc st.y y_next : Fin (t + 3) → ℝ) (Fin.castSucc ⟨k, hk⟩) = st.y ⟨k, hk⟩
      rw [Fin.snoc_castSucc]
    have hwVec_lt : ∀ (k : ℕ) (hk : k < t + 2), wVec ⟨k, by omega⟩ = st.w ⟨k, hk⟩ := fun k hk => by
      change (Fin.snoc st.w w_next : Fin (t + 3) → ℝ) (Fin.castSucc ⟨k, hk⟩) = st.w ⟨k, hk⟩
      rw [Fin.snoc_castSucc]
    have hwidth : b_new - a_new = (st.b_prev - st.a_prev) + st.d := by
      dsimp only [a_new, b_new]; split_ifs <;> ring
    have hsum_over :
        (y_plus - b_new) + (a_new - y_minus) = 2 * (L * st.d + W) - (b_new - a_new) := by
      dsimp only [y_plus, y_minus]; ring
    have hd_next_ge : r * st.d + W ≤ d_next := by
      have hy_next_eq : y_next = if pick_plus then y_plus else y_minus := by
        dsimp only [y_next, f_curr, w_next, y_plus, y_minus, c_mid]; split_ifs <;> ring
      have hge_avg : L * st.d + W - (b_new - a_new) / 2 ≤ d_next := by
        dsimp only [d_next]
        rw [hy_next_eq]
        split_ifs with hp
        · dsimp only [pick_plus] at hp; linarith
        · dsimp only [pick_plus] at hp; push Not at hp; linarith
      have hLK : r ≤ L - (1 + √2) / 2 := by dsimp only [r]; linarith
      have hW_half : (b_new - a_new) / 2 ≤ (1 + √2) / 2 * st.d := by rw [hwidth]; linarith
      nlinarith
    have hd_next_grow : r ^ (t + 1) * W ≤ d_next := by
      calc r ^ (t + 1) * W = r * (r ^ t * W) := by rw [pow_succ]; ring
        _ ≤ r * st.d := mul_le_mul_of_nonneg_left (by simpa using hd_grow) hr_pos.le
        _ ≤ d_next := by linarith
    have hW_next_le : (b_new - a_new) + d_next ≤ (1 + √2) * d_next := by
      have hKr : 1 + √2 = √2 * r := by dsimp only [r]; nlinarith [hsq2]
      have h1 : b_new - a_new ≤ √2 * (r * st.d) := by
        rw [hwidth, ← mul_assoc, ← hKr]; exact hW_le
      have h2 : √2 * (r * st.d) ≤ √2 * d_next :=
        mul_le_mul_of_nonneg_left (by linarith) hrt2_pos.le
      nlinarith
    have hnear_y : st.y ⟨s_near.1, by omega⟩ = if is_right then st.b_prev else st.a_prev := by
      dsimp only [s_near]; split_ifs
      · exact hmax_lt.2
      · exact hmin_lt.2
    have hlip_new : ∀ i : Fin (t + 1),
        |f_curr - st.fv i| ≤ L * |st.y (Fin.last (t + 1)) - st.y ⟨i.1, by omega⟩| := by
      intro i
      have h1 : |f_curr - st.fv s_near| = L * st.d := by
        dsimp only [f_curr]
        split_ifs
        · rw [add_sub_cancel_left, abs_of_pos (mul_pos (by linarith) hd_pos)]
        · rw [sub_sub_cancel_left, abs_neg, abs_of_pos (mul_pos (by linarith) hd_pos)]
      have h2 : |st.fv s_near - st.fv i| ≤
          L * |st.y ⟨s_near.1, by omega⟩ - st.y ⟨i.1, by omega⟩| :=
        st.hlip s_near i
      have h3 : st.d + |st.y ⟨s_near.1, by omega⟩ - st.y ⟨i.1, by omega⟩| =
          |st.y (Fin.last (t + 1)) - st.y ⟨i.1, by omega⟩| := by
        rw [hnear_y]
        split_ifs with hr
        · have hge : st.y ⟨i.1, by omega⟩ ≤ st.b_prev := st.hmax_ge ⟨i.1, by omega⟩ i.2
          rw [hr, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; ring
        · have hleft : st.y (Fin.last (t + 1)) = st.a_prev - st.d := Or.resolve_left hd_def hr
          have hle : st.a_prev ≤ st.y ⟨i.1, by omega⟩ := st.hmin_le ⟨i.1, by omega⟩ i.2
          rw [hleft, abs_sub_comm st.a_prev, abs_of_nonneg (by linarith),
            abs_sub_comm (st.a_prev - st.d), abs_of_nonneg (by linarith)]; ring
      calc |f_curr - st.fv i|
          = |(f_curr - st.fv s_near) + (st.fv s_near - st.fv i)| := by ring_nf
        _ ≤ |f_curr - st.fv s_near| + |st.fv s_near - st.fv i| := abs_add_le _ _
        _ ≤ L * st.d + L * |st.y ⟨s_near.1, by omega⟩ - st.y ⟨i.1, by omega⟩| := by linarith
        _ = L * (st.d + |st.y ⟨s_near.1, by omega⟩ - st.y ⟨i.1, by omega⟩|) := by ring
        _ = L * |st.y (Fin.last (t + 1)) - st.y ⟨i.1, by omega⟩| := by rw [h3]
    { y := yVec
      u := uVec
      fv := fvVec
      w := wVec
      hy0 := by
        have h0 := hyVec_lt 0 (by omega)
        simpa [st.hy0] using h0
      hu_eq := fun s => Fin.lastCases (by
        simp only [uVec, Fin.snoc_last, Fin.val_last, u_curr]
        congr 1; funext j; exact (hyVec_lt j.1 j.2).symm) (fun j => by
        simp only [uVec, Fin.snoc_castSucc, Fin.val_castSucc]
        rw [st.hu_eq j]
        congr 1; funext k
        have hj := j.2; have hk := k.2
        exact (hyVec_lt k.1 (by omega)).symm) s
      hstep := fun s => Fin.lastCases (by
        have hyl : yVec ⟨t + 1 + 1, by omega⟩ = y_next := by
          change (Fin.snoc st.y y_next : Fin (t + 3) → ℝ) (Fin.last (t + 2)) = y_next
          rw [Fin.snoc_last]
        have hwl : wVec ⟨t + 1 + 1, by omega⟩ = w_next := by
          change (Fin.snoc st.w w_next : Fin (t + 3) → ℝ) (Fin.last (t + 2)) = w_next
          rw [Fin.snoc_last]
        simp only [uVec, fvVec, Fin.val_last, Fin.snoc_last]
        rw [hyl, hwl]) (fun j => by
        simp only [uVec, fvVec, Fin.snoc_castSucc, Fin.val_castSucc]
        have hj := j.2
        rw [hyVec_lt (j.1 + 1) (by omega), hwVec_lt (j.1 + 1) (by omega)]
        exact st.hstep j) s
      hw_bd := fun s => Fin.lastCases (by
        simp only [wVec, Fin.snoc_last, w_next]
        split_ifs <;> simp [abs_of_pos hW]) (fun j => by
        simp only [wVec, Fin.snoc_castSucc]; exact st.hw_bd j) s
      hlip := fun i j => by
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · refine Fin.lastCases (by simp) (fun j' => ?_) j
          simp only [fvVec, Fin.snoc_last, Fin.snoc_castSucc, Fin.val_last, Fin.val_castSucc]
          have hj' := j'.2
          rw [hyVec_lt (t + 1) (by omega), hyVec_lt j'.1 (by omega)]
          exact hlip_new j'
        · refine Fin.lastCases ?_ (fun j' => ?_) j
          · simp only [fvVec, Fin.snoc_last, Fin.snoc_castSucc, Fin.val_last, Fin.val_castSucc]
            have hi' := i'.2
            rw [hyVec_lt i'.1 (by omega), hyVec_lt (t + 1) (by omega),
              abs_sub_comm (st.fv i'), abs_sub_comm (st.y ⟨i'.1, _⟩)]
            exact hlip_new i'
          · simp only [fvVec, Fin.snoc_castSucc, Fin.val_castSucc]
            have hi' := i'.2; have hj' := j'.2
            rw [hyVec_lt i'.1 (by omega), hyVec_lt j'.1 (by omega)]
            exact st.hlip i' j'
      a_prev := a_new
      b_prev := b_new
      i_min := i_min_new.castSucc
      i_max := i_max_new.castSucc
      hmin_le := fun i hi => by
        rw [show yVec i = yVec ⟨i.1, i.2⟩ from rfl, hyVec_lt i.1 hi]
        by_cases hlast : i.1 = t + 1
        · have heq : (⟨i.1, hi⟩ : Fin (t + 2)) = Fin.last (t + 1) := Fin.ext hlast
          rw [heq]; dsimp only [a_new]
          split_ifs with hr
          · rw [hr]
            have hle : st.a_prev ≤ st.b_prev :=
              (st.hmin_le st.i_max hmax_lt.1).trans hmax_lt.2.le
            linarith
          · rw [Or.resolve_left hd_def hr]
        · have h1 := st.hmin_le ⟨i.1, hi⟩ (by change i.1 < t + 1; omega)
          dsimp only [a_new]; split_ifs <;> linarith
      hmax_ge := fun i hi => by
        rw [show yVec i = yVec ⟨i.1, i.2⟩ from rfl, hyVec_lt i.1 hi]
        by_cases hlast : i.1 = t + 1
        · have heq : (⟨i.1, hi⟩ : Fin (t + 2)) = Fin.last (t + 1) := Fin.ext hlast
          rw [heq]; dsimp only [b_new]
          split_ifs with hr
          · rw [hr]
          · rw [Or.resolve_left hd_def hr]
            have hle : st.a_prev ≤ st.b_prev :=
              (st.hmin_le st.i_max hmax_lt.1).trans hmax_lt.2.le
            linarith
        · have h1 := st.hmax_ge ⟨i.1, hi⟩ (by change i.1 < t + 1; omega)
          dsimp only [b_new]; split_ifs <;> linarith
      hmin_lt := fun _ => by
        refine ⟨i_min_new.2, ?_⟩
        simp only [yVec, Fin.snoc_castSucc, i_min_new, a_new]
        split_ifs with hr
        · exact hmin_lt.2
        · exact Or.resolve_left hd_def hr
      hmax_lt := fun _ => by
        refine ⟨i_max_new.2, ?_⟩
        simp only [yVec, Fin.snoc_castSucc, i_max_new, b_new]
        split_ifs with hr
        · exact hr
        · exact hmax_lt.2
      d := d_next
      hd_def := fun _ => by
        simp only [yVec, Fin.snoc_last, d_next]
        split_ifs
        · left; ring
        · right; ring
      hd_grow := fun _ => by simpa [r] using hd_next_grow
      hW_le := fun _ => hW_next_le }

end Adversary

/-- **No feedback stabilises every system with uncertainty at least `3/2 + √2`** (Xie and Guo,
IEEE Trans. Automat. Control 45 (2000); stated as Guo, Proc. ICM 2002, arXiv:math/0305011,
Theorem 4.1(ii)). Let `L ≥ 3/2 + √2` and `W > 0`. For every feedback law
`u_t = h_t(y_0, …, y_t)` with each `h_t` Lebesgue measurable and every initial value `y_0`, there
are `f : ℝ → ℝ` with generalized Lipschitz quasi-norm `‖f‖ ≤ L` and a noise sequence with
`|w_t| ≤ W` such that the closed loop `y_{t+1} = f(y_t) + u_t + w_{t+1}` is unbounded. -/
public theorem exists_unbounded_of_le (L : ℝ) (hL : 3 / 2 + √2 ≤ L) (W : ℝ) (hW : 0 < W)
    (h : (t : ℕ) → (Fin (t + 1) → ℝ) → ℝ) (_hh : ∀ t, NullMeasurable (h t) volume) (y₀ : ℝ) :
    ∃ f : ℝ → ℝ, (∀ L' > L, ∃ a : ℝ, ∀ x x', |f x - f x'| ≤ L' * (|x - x'| + a)) ∧
      ∃ w : ℕ → ℝ, (∀ t, |w t| ≤ W) ∧
      ∃ y u : ℕ → ℝ, y 0 = y₀ ∧ (∀ t, u t = h t (fun i => y i)) ∧
        (∀ t, y (t + 1) = f (y t) + u t + w (t + 1)) ∧
        ¬ BddAbove (range fun t => |y t|) := by
  have hL_pos : 0 < L := by linarith [Real.sqrt_nonneg 2]
  let st0 : AdvState L W y₀ h 0 :=
    { y := fun _ => y₀
      u := Fin.elim0
      fv := Fin.elim0
      w := fun _ => 0
      hy0 := rfl
      hu_eq := fun s => Fin.elim0 s
      hstep := fun s => Fin.elim0 s
      hw_bd := fun _ => by simp [hW.le]
      hlip := fun i => Fin.elim0 i
      a_prev := y₀
      b_prev := y₀
      i_min := 0
      i_max := 0
      hmin_le := fun _ hi => absurd hi (Nat.not_lt_zero _)
      hmax_ge := fun _ hi => absurd hi (Nat.not_lt_zero _)
      hmin_lt := fun h0 => absurd rfl h0
      hmax_lt := fun h0 => absurd rfl h0
      d := 0
      hd_def := fun h0 => absurd rfl h0
      hd_grow := fun h0 => absurd rfl h0
      hW_le := fun h0 => absurd rfl h0 }
  let seq : (t : ℕ) → AdvState L W y₀ h t :=
    Nat.rec st0 (fun _ prev => advStep hL hW prev)
  have hseq_y_step : ∀ (t : ℕ) (k : ℕ) (hk : k < t + 1),
      (seq (t + 1)).y ⟨k, by omega⟩ = (seq t).y ⟨k, hk⟩ := by
    intro t k hk
    cases t with
    | zero =>
      change (Fin.snoc (seq 0).y _ : Fin 2 → ℝ) (Fin.castSucc ⟨k, hk⟩) = (seq 0).y ⟨k, hk⟩
      rw [Fin.snoc_castSucc]
    | succ t =>
      change (Fin.snoc (seq (t + 1)).y _ : Fin (t + 3) → ℝ) (Fin.castSucc ⟨k, hk⟩) =
        (seq (t + 1)).y ⟨k, hk⟩
      rw [Fin.snoc_castSucc]
  have hseq_y : ∀ (t₁ t₂ : ℕ) (h12 : t₁ ≤ t₂) (k : ℕ) (hk : k < t₁ + 1),
      (seq t₂).y ⟨k, Nat.lt_of_lt_of_le hk (Nat.add_le_add_right h12 1)⟩ = (seq t₁).y ⟨k, hk⟩ := by
    intro t₁ t₂ h12 k hk
    induction h12 with
    | refl => rfl
    | @step m hm ih =>
      rw [hseq_y_step m k (Nat.lt_of_lt_of_le hk (Nat.add_le_add_right hm 1)), ih]
  have hseq_fv_step : ∀ (t : ℕ) (k : ℕ) (hk : k < t),
      (seq (t + 1)).fv ⟨k, by omega⟩ = (seq t).fv ⟨k, hk⟩ := by
    intro t k hk
    cases t with
    | zero => omega
    | succ t =>
      change (Fin.snoc (seq (t + 1)).fv _ : Fin (t + 2) → ℝ) (Fin.castSucc ⟨k, hk⟩) =
        (seq (t + 1)).fv ⟨k, hk⟩
      rw [Fin.snoc_castSucc]
  have hseq_fv : ∀ (t₁ t₂ : ℕ) (h12 : t₁ ≤ t₂) (k : ℕ) (hk : k < t₁),
      (seq t₂).fv ⟨k, Nat.lt_of_lt_of_le hk h12⟩ = (seq t₁).fv ⟨k, hk⟩ := by
    intro t₁ t₂ h12 k hk
    induction h12 with
    | refl => rfl
    | @step m hm ih =>
      rw [hseq_fv_step m k (Nat.lt_of_lt_of_le hk hm), ih]
  let y : ℕ → ℝ := fun n => (seq n).y (Fin.last n)
  let u : ℕ → ℝ := fun n => (seq (n + 1)).u (Fin.last n)
  let fv : ℕ → ℝ := fun n => (seq (n + 1)).fv (Fin.last n)
  let w : ℕ → ℝ := fun n => (seq n).w (Fin.last n)
  have hy_eq : ∀ (t k : ℕ) (hk : k < t + 1), (seq t).y ⟨k, hk⟩ = y k := fun t k hk => by
    have h1 := hseq_y k t (by omega) k (Nat.lt_succ_self k)
    simpa [y, Fin.last] using h1
  have hfv_eq : ∀ (t k : ℕ) (hk : k < t), (seq t).fv ⟨k, hk⟩ = fv k := fun t k hk => by
    have h1 := hseq_fv (k + 1) t (by omega) k (Nat.lt_succ_self k)
    simpa [fv, Fin.last] using h1
  have hfv_lip : ∀ m n : ℕ, |fv m - fv n| ≤ L * |y m - y n| := by
    intro m n
    let T := max m n + 1
    have h1 := (seq T).hlip ⟨m, by omega⟩ ⟨n, by omega⟩
    rw [hfv_eq T m (by omega), hfv_eq T n (by omega),
      hy_eq T m (by omega), hy_eq T n (by omega)] at h1
    exact h1
  let f : ℝ → ℝ := fun x => ⨅ n : ℕ, (fv n + L * |x - y n|)
  have hf_bdd : ∀ x : ℝ, BddBelow (range fun n : ℕ => fv n + L * |x - y n|) := by
    intro x
    refine ⟨fv 0 - L * |x - y 0|, ?_⟩
    rintro _ ⟨n, rfl⟩
    have h1 : fv 0 - fv n ≤ L * |y 0 - y n| := (le_abs_self _).trans (hfv_lip 0 n)
    have h2 : |y 0 - y n| ≤ |x - y 0| + |x - y n| := by
      have : y 0 - y n = (x - y n) - (x - y 0) := by ring
      rw [this]; linarith [abs_sub (x - y n) (x - y 0)]
    nlinarith
  have hf_interp : ∀ m : ℕ, f (y m) = fv m := by
    intro m
    apply le_antisymm
    · have h1 := ciInf_le (hf_bdd (y m)) m
      simpa using h1
    · refine le_ciInf fun n => ?_
      have h1 : fv m - fv n ≤ L * |y m - y n| := (le_abs_self _).trans (hfv_lip m n)
      linarith
  have hf_lip : ∀ x x' : ℝ, |f x - f x'| ≤ L * |x - x'| := by
    have hle : ∀ a b : ℝ, f a - f b ≤ L * |a - b| := by
      intro a b
      suffices f a ≤ f b + L * |a - b| by linarith
      have hsub : f a - L * |a - b| ≤ f b := by
        refine le_ciInf fun n => ?_
        have h1 : f a ≤ fv n + L * |a - y n| := ciInf_le (hf_bdd a) n
        have h2 : |a - y n| ≤ |a - b| + |b - y n| := by
          have : a - y n = (a - b) + (b - y n) := by ring
          rw [this]; exact abs_add_le _ _
        nlinarith
      linarith
    intro x x'
    have h1 := hle x' x
    rw [abs_sub_comm] at h1
    rw [abs_le]
    exact ⟨by linarith, hle x x'⟩
  refine ⟨f, fun L' hL' => ⟨0, fun x x' => ?_⟩, w, fun t => (seq t).hw_bd (Fin.last t),
    y, u, (seq 0).hy0, ?_, ?_, ?_⟩
  · rw [add_zero]
    exact (hf_lip x x').trans (mul_le_mul_of_nonneg_right hL'.le (abs_nonneg _))
  · intro t
    have h1 := (seq (t + 1)).hu_eq (Fin.last t)
    dsimp only [u]
    rw [h1]
    congr 1
    funext i
    exact hy_eq (t + 1) i.1 (by omega)
  · intro t
    have h1 := (seq (t + 1)).hstep (Fin.last t)
    simp only [Fin.val_last] at h1
    change (seq (t + 1)).y (Fin.last (t + 1)) = f (y t) + u t + (seq (t + 1)).w (Fin.last (t + 1))
    rw [hf_interp t]
    exact h1
  · rintro ⟨B, hB⟩
    have hr_gt1 : (1 : ℝ) < 1 + √2 / 2 := by linarith [Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)]
    have htend : Tendsto (fun t : ℕ => (1 + √2 / 2) ^ t * W) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt hr_gt1).atTop_mul_const hW
    obtain ⟨N, hN⟩ := (htend.eventually_gt_atTop (2 * B + 1)).exists
    have hgrow := (seq (N + 1)).hd_grow (Nat.succ_ne_zero N)
    simp only [Nat.add_sub_cancel] at hgrow
    have hmin_lt := (seq (N + 1)).hmin_lt (Nat.succ_ne_zero N)
    have hmax_lt := (seq (N + 1)).hmax_lt (Nat.succ_ne_zero N)
    have hdef := (seq (N + 1)).hd_def (Nat.succ_ne_zero N)
    have hyn : |y (N + 1)| ≤ B := hB ⟨N + 1, rfl⟩
    have hymin : |(seq (N + 1)).a_prev| ≤ B := by
      rw [← hmin_lt.2, hy_eq (N + 1) (seq (N + 1)).i_min.1 (seq (N + 1)).i_min.2]
      exact hB ⟨(seq (N + 1)).i_min.1, rfl⟩
    have hymax : |(seq (N + 1)).b_prev| ≤ B := by
      rw [← hmax_lt.2, hy_eq (N + 1) (seq (N + 1)).i_max.1 (seq (N + 1)).i_max.2]
      exact hB ⟨(seq (N + 1)).i_max.1, rfl⟩
    rcases hdef with hright | hleft
    · have h1 : (seq (N + 1)).d = y (N + 1) - (seq (N + 1)).b_prev := by
        change (seq (N + 1)).d = (seq (N + 1)).y (Fin.last (N + 1)) - _; linarith
      have h2 : (seq (N + 1)).d ≤ |y (N + 1)| + |(seq (N + 1)).b_prev| := by
        rw [h1]; linarith [le_abs_self (y (N + 1)), neg_abs_le ((seq (N + 1)).b_prev)]
      linarith
    · have h1 : (seq (N + 1)).d = (seq (N + 1)).a_prev - y (N + 1) := by
        change (seq (N + 1)).d = _ - (seq (N + 1)).y (Fin.last (N + 1)); linarith
      have h2 : (seq (N + 1)).d ≤ |(seq (N + 1)).a_prev| + |y (N + 1)| := by
        rw [h1]; linarith [le_abs_self ((seq (N + 1)).a_prev), neg_abs_le (y (N + 1))]
      linarith

end MathlibExt.Analysis.Control.FeedbackCapabilityWanted
