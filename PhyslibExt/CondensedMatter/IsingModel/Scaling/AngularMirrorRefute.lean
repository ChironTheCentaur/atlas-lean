/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.AngularPinned

/-!
# The box-restricted `MirrorData` of #1202 @ 0caff0f46e was false

At #1202 @ 0caff0f46e, `AngularInduction.MirrorData M C k` asked, for every separated tuple `h` in
the box `N` and EVERY triple `c0, c4, c₋4` such that

  `M (h ∘ rot θ) = c0 + c4 e^{4iθ} + c₋4 e^{-4iθ}` for every `θ` with `h ∘ rot θ` still in the box,

for a `TwoMirrorWitness c4 c₋4`, which forces `c4 = c₋4 = 0`. The band identity was only required
at the ADMISSIBLE angles. For a test whose support reaches the corners of the `(i, j)` square, the
only admissible angles are the multiples of `π/2`, where `e^{±4iθ} = 1`, so the hypothesis only
fixed `c0 + c4 + c₋4` and `c4 = 1` was allowed. That form is recorded verbatim here as
`MirrorDataBoxed` and refuted; #1202 @ 810a8df4f9 restates `MirrorData` at every angle in the
doubled box, which this refutation does not touch.

* `not_mirrorDataBoxed`: `¬ MirrorDataBoxed M (coordRot hij) k` for EVERY `M` and every `k ≥ 1`
  (the test is the sup-norm tent of radius `1` at `0`, invariant under the quarter turn, the other
  `k - 1` tests are `0`).
* `norm_planeRot_eq`: quarter turns preserve the sup norm (also used by `AngularPeriod`).
-/

@[expose] public section

namespace StatMech.Ising.Scaling.AngularInduction

open Complex Set
open scoped Real
open StatMech.Ising.Scaling.Transfer StatMech.Ising.Scaling.LatticeReflection
open StatMech.Ising.Scaling.Law.SepBlock

variable {d : ℕ}

/-- A quarter-turn angle (`sin s cos s = 0`) preserves the sup norm. -/
theorem norm_planeRot_le {i j : Fin d} (hij : i ≠ j) {s : ℝ}
    (hs : Real.sin s * Real.cos s = 0) (z : Fin d → ℝ) : ‖planeRot i j s z‖ ≤ ‖z‖ := by
  have hsc := Real.sin_sq_add_cos_sq s
  have hzi : |z i| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm z i
  have hzj : |z j| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm z j
  refine pi_norm_le_iff_of_nonneg (norm_nonneg z) |>.2 fun l => ?_
  rw [Real.norm_eq_abs]
  rcases mul_eq_zero.1 hs with h0 | h0
  · have hc : |Real.cos s| = 1 := by
      have : Real.cos s ^ 2 = 1 := by rw [h0] at hsc; linarith
      rcases sq_eq_one_iff.1 this with h | h <;> simp [h]
    by_cases hli : l = i
    · rw [hli, planeRot_i, h0, zero_mul, sub_zero, abs_mul, hc, one_mul]; exact hzi
    by_cases hlj : l = j
    · rw [hlj, planeRot_j hij, h0, zero_mul, zero_add, abs_mul, hc, one_mul]; exact hzj
    rw [planeRot_other hli hlj]
    simpa [Real.norm_eq_abs] using norm_le_pi_norm z l
  · have hc : |Real.sin s| = 1 := by
      have : Real.sin s ^ 2 = 1 := by rw [h0] at hsc; linarith
      rcases sq_eq_one_iff.1 this with h | h <;> simp [h]
    by_cases hli : l = i
    · rw [hli, planeRot_i, h0, zero_mul, zero_sub, abs_neg, abs_mul, hc, one_mul]; exact hzj
    by_cases hlj : l = j
    · rw [hlj, planeRot_j hij, h0, zero_mul, add_zero, abs_mul, hc, one_mul]; exact hzi
    rw [planeRot_other hli hlj]
    simpa [Real.norm_eq_abs] using norm_le_pi_norm z l

theorem norm_planeRot_eq {i j : Fin d} (hij : i ≠ j) {s : ℝ}
    (hs : Real.sin s * Real.cos s = 0) (z : Fin d → ℝ) : ‖planeRot i j s z‖ = ‖z‖ := by
  refine le_antisymm (norm_planeRot_le hij hs z) ?_
  have hs' : Real.sin (-s) * Real.cos (-s) = 0 := by
    rw [Real.sin_neg, Real.cos_neg, neg_mul, hs, neg_zero]
  have e : z = planeRot i j (-s) (planeRot i j s z) := by
    rw [planeRot_add hij, neg_add_cancel, planeRot_zero]
  calc ‖z‖ = ‖planeRot i j (-s) (planeRot i j s z)‖ := by rw [← e]
    _ ≤ ‖planeRot i j s z‖ := norm_planeRot_le hij hs' _

/-- The sup-norm tent of radius `1` at the origin: supported in the closed unit cube, nonzero on
the open cube. -/
noncomputable def cornerTent : (Fin d → ℝ) → ℝ := tent 0 1

theorem cornerTent_supportedIn : SupportedIn (1 : ℝ) (cornerTent (d := d)) := by
  intro y hy l
  have h1 : dist y 0 < 1 := tent_ne_zero_iff.1 hy
  rw [dist_zero_right] at h1
  have := norm_le_pi_norm y l
  rw [Real.norm_eq_abs] at this
  linarith

/-- The tent is invariant under quarter turns. -/
theorem cornerTent_comp_planeRot {i j : Fin d} (hij : i ≠ j) {s : ℝ}
    (hs : Real.sin s * Real.cos s = 0) : (cornerTent ∘ planeRot i j s) = cornerTent := by
  funext z
  simp only [Function.comp, cornerTent, tent, dist_zero_right, norm_planeRot_eq hij hs]

/-- **The admissible angles of the corner tent are quarter turns.** If the tent rotated by `θ`
is still supported in the unit cube, then `sin θ cos θ = 0`. -/
theorem sin_mul_cos_eq_zero_of_supportedIn {i j : Fin d} (hij : i ≠ j) {θ : ℝ}
    (h : SupportedIn (1 : ℝ) (cornerTent ∘ (coordRot hij).rot θ)) :
    Real.sin θ * Real.cos θ = 0 := by
  -- the diagonal point `t (e_i + e_j)`, `0 < t < 1`, is in the open cube
  have key : ∀ t : ℝ, 0 < t → t < 1 →
      |t * (Real.cos θ - Real.sin θ)| ≤ 1 ∧ |t * (Real.sin θ + Real.cos θ)| ≤ 1 := by
    intro t ht0 ht1
    set p : Fin d → ℝ := t • (Pi.single i 1 + Pi.single j 1) with hp
    have hpn : ‖p‖ < 1 := by
      have : ‖p‖ ≤ t := by
        refine pi_norm_le_iff_of_nonneg ht0.le |>.2 fun l => ?_
        rw [Real.norm_eq_abs]
        by_cases hli : l = i
        · subst hli; simp [hp, hij, abs_of_pos ht0]
        by_cases hlj : l = j
        · subst hlj; simp [hp, hij.symm, abs_of_pos ht0]
        simp [hp, hli, hlj, ht0.le]
      linarith
    set y := planeRot i j θ p with hy
    have hrot : (coordRot hij).rot θ y = p := by
      change planeRot i j (-θ) (planeRot i j θ p) = p
      rw [planeRot_add hij, neg_add_cancel, planeRot_zero]
    have hne : (cornerTent ∘ (coordRot hij).rot θ) y ≠ 0 := by
      rw [Function.comp, hrot, cornerTent]
      exact tent_ne_zero_iff.2 (by rwa [dist_zero_right])
    have hi := h y hne i
    have hj := h y hne j
    have pi_ : p i = t := by simp [hp, hij]
    have pj_ : p j = t := by simp [hp, hij.symm]
    rw [hy, planeRot_i, pi_, pj_] at hi
    rw [hy, planeRot_j hij, pi_, pj_] at hj
    constructor
    · rw [show t * (Real.cos θ - Real.sin θ) = Real.cos θ * t - Real.sin θ * t by ring]; exact hi
    · rw [show t * (Real.sin θ + Real.cos θ) = Real.sin θ * t + Real.cos θ * t by ring]; exact hj
  -- let `t → 1`
  have lim : ∀ a : ℝ, (∀ t : ℝ, 0 < t → t < 1 → |t * a| ≤ 1) → |a| ≤ 1 := by
    intro a ha
    by_contra hlt
    push Not at hlt
    set t := (1 + 1 / |a|) / 2 with ht
    have hapos : 0 < |a| := by linarith
    have h1 : 1 / |a| < 1 := by rw [div_lt_one hapos]; exact hlt
    have h0 : 0 < 1 / |a| := by positivity
    have := ha t (by rw [ht]; linarith) (by rw [ht]; linarith)
    rw [abs_mul, abs_of_pos (by rw [ht]; linarith : (0 : ℝ) < t)] at this
    have : 1 < t * |a| := by
      rw [ht]
      have e : (1 + 1 / |a|) / 2 * |a| = (|a| + 1) / 2 := by field_simp
      rw [e]; linarith
    linarith
  have h1 := lim _ fun t h0 h1 => (key t h0 h1).1
  have h2 := lim _ fun t h0 h1 => (key t h0 h1).2
  have hsc := Real.sin_sq_add_cos_sq θ
  have a1 : (Real.cos θ - Real.sin θ) ^ 2 ≤ 1 := by
    have := abs_le.1 h1; nlinarith
  have a2 : (Real.sin θ + Real.cos θ) ^ 2 ≤ 1 := by
    have := abs_le.1 h2; nlinarith
  nlinarith

/-- At a quarter turn `e^{4iθ} = 1`. -/
theorem exp_four_mul_I_eq_one {θ : ℝ} (h : Real.sin θ * Real.cos θ = 0) :
    exp (4 * I * θ) = 1 ∧ exp (-4 * I * θ) = 1 := by
  have h2 : Real.sin (2 * θ) = 0 := by rw [Real.sin_two_mul]; linarith
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 h2
  constructor
  · rw [exp_eq_one_iff]
    refine ⟨n, ?_⟩
    have : (θ : ℂ) = (n : ℂ) * π / 2 := by
      have : θ = n * π / 2 := by linarith
      rw [this]; push_cast; ring
    rw [this]; ring
  · rw [exp_eq_one_iff]
    refine ⟨-n, ?_⟩
    have : (θ : ℂ) = (n : ℂ) * π / 2 := by
      have : θ = n * π / 2 := by linarith
      rw [this]; push_cast; ring
    rw [this]; push_cast; ring

variable {R : SiteReflection d} {ρ : RealReflection R} in
/-- **`MirrorData` as stated at #1202 @ 0caff0f46e** (verbatim, renamed): the band identity is
asked only at the angles where every rotated test stays in the box `N`. -/
def MirrorDataBoxed (M : (k : ℕ) → (Fin k → ℕ) → (Fin k → (Fin d → ℝ) → ℝ) → ℝ)
    (C : ChartRot ρ) (k : ℕ) : Prop :=
  ∀ (N : ℕ) (h : Fin k → (Fin d → ℝ) → ℝ), 1 ≤ N → (∀ i, Continuous (h i)) →
    (∀ i, SupportedIn (N : ℝ) (h i)) →
    Pairwise (fun i j => Disjoint (tsupport (h i)) (tsupport (h j))) →
    ∀ c0 c4 cm4 : ℂ, (∀ θ : ℝ, (∀ i, SupportedIn (N : ℝ) (h i ∘ C.rot θ)) →
      ((M k (fun _ => N) (fun i => h i ∘ C.rot θ) : ℝ) : ℂ) =
        c0 + c4 * exp (4 * I * θ) + cm4 * exp (-4 * I * θ)) →
    TwoMirrorWitness c4 cm4

/-- **The box-restricted `MirrorData` is false**, for every moment functional `M` and every order
`k ≥ 1`. -/
theorem not_mirrorDataBoxed {i j : Fin d} (hij : i ≠ j)
    (M : (k : ℕ) → (Fin k → ℕ) → (Fin k → (Fin d → ℝ) → ℝ) → ℝ) {k : ℕ} (hk : 0 < k) :
    ¬ MirrorDataBoxed M (coordRot hij) k := by
  intro hmd
  set i0 : Fin k := ⟨0, hk⟩
  set h : Fin k → (Fin d → ℝ) → ℝ := fun l => if l = i0 then cornerTent else 0 with hh
  have hc : ∀ l, Continuous (h l) := fun l => by
    simp only [hh]; split_ifs
    · exact continuous_tent _ _
    · exact continuous_const
  have hs : ∀ l, SupportedIn ((1 : ℕ) : ℝ) (h l) := fun l => by
    simp only [hh, Nat.cast_one]; split_ifs
    · exact cornerTent_supportedIn
    · intro y hy; exact absurd rfl hy
  have hdis : Pairwise (fun l l' => Disjoint (tsupport (h l)) (tsupport (h l'))) := by
    intro l l' hll'
    by_cases hl : l = i0
    · have hl' : l' ≠ i0 := fun e => hll' (hl.trans e.symm)
      simp only [hh, ite_eq_right hl', tsupport_zero, disjoint_empty]
    · simp only [hh, ite_eq_right hl, tsupport_zero, empty_disjoint]
  set V : ℂ := ((M k (fun _ => 1) h : ℝ) : ℂ)
  have hband : ∀ θ : ℝ, (∀ l, SupportedIn ((1 : ℕ) : ℝ) (h l ∘ (coordRot hij).rot θ)) →
      ((M k (fun _ => 1) (fun l => h l ∘ (coordRot hij).rot θ) : ℝ) : ℂ) =
        (V - 1) + 1 * exp (4 * I * θ) + 0 * exp (-4 * I * θ) := by
    intro θ hθ
    have h0 := hθ i0
    simp only [hh, ite_eq_left rfl, Nat.cast_one] at h0
    have hq := sin_mul_cos_eq_zero_of_supportedIn hij h0
    have hq' : Real.sin (-θ) * Real.cos (-θ) = 0 := by
      rw [Real.sin_neg, Real.cos_neg, neg_mul, hq, neg_zero]
    have he : (fun l => h l ∘ (coordRot hij).rot θ) = h := by
      funext l
      simp only [hh]
      split_ifs
      · exact cornerTent_comp_planeRot hij hq'
      · rfl
    rw [he, (exp_four_mul_I_eq_one hq).1]
    ring
  have hw := hmd 1 h le_rfl hc hs hdis (V - 1) 1 0 hband
  exact one_ne_zero hw.eq_zero.1

end StatMech.Ising.Scaling.AngularInduction
