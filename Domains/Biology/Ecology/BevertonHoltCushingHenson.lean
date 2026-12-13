/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Periodic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Beverton–Holt convergence and the Cushing–Henson theorems for periodic environments

The Beverton–Holt map with inherent growth `ν > 1` and carrying capacity `K > 0` is
`x ↦ ν K x / (K + (ν - 1) x)`. Using reciprocal linearization `u_t = 1 / x_t` and Stević's
(2006) exact identity, this module proves:

* `tendsto_orbit_const`: global convergence of positive orbits to a constant carrying capacity `K`.
* `exists_unique_periodic_attractor`: First Cushing–Henson theorem (existence, uniqueness, and
  global attraction of a positive `p`-periodic solution).
* `periodic_average_lt`: Second Cushing–Henson theorem (the average of the periodic solution is at
  most the average carrying capacity, and strictly smaller when `K` is nonconstant).

Sources: J. M. Cushing and S. M. Henson (2002); S. Elaydi and R. J. Sacker (2005);
S. Stević, Discrete Dyn. Nat. Soc. (2006) Art. 37264, Theorem 1.3.
-/

@[expose] public section

namespace WantedExt.Biology.Ecology.BevertonHoltCushingHensonWanted

open Finset Filter Topology

/-- The **Beverton–Holt map** `x ↦ ν K x / (K + (ν - 1) x)`. -/
noncomputable def bevertonHolt (ν K x : ℝ) : ℝ :=
  ν * K * x / (K + (ν - 1) * x)

/-- The solution of `x_{t+1} = ν K_t x_t / (K_t + (ν - 1) x_t)` with `x_0 = x₀`. -/
noncomputable def orbit (ν : ℝ) (K : ℕ → ℝ) (x₀ : ℝ) : ℕ → ℝ
  | 0 => x₀
  | t + 1 => bevertonHolt ν (K t) (orbit ν K x₀ t)

private lemma bevertonHolt_pos {ν K x : ℝ} (hν : 1 < ν) (hK : 0 < K) (hx : 0 < x) :
    0 < bevertonHolt ν K x := by
  unfold bevertonHolt
  have hden : 0 < K + (ν - 1) * x := by nlinarith
  exact div_pos (by positivity) hden

private lemma orbit_pos {ν : ℝ} {K : ℕ → ℝ} {x₀ : ℝ} (hν : 1 < ν) (hK : ∀ t, 0 < K t)
    (hx₀ : 0 < x₀) : ∀ t, 0 < orbit ν K x₀ t
  | 0 => hx₀
  | t + 1 => bevertonHolt_pos hν (hK t) (orbit_pos hν hK hx₀ t)

private lemma inv_bevertonHolt {ν K x : ℝ} (hν : 1 < ν) (hK : 0 < K) (hx : 0 < x) :
    (bevertonHolt ν K x)⁻¹ = ν⁻¹ * x⁻¹ + (1 - ν⁻¹) * K⁻¹ := by
  unfold bevertonHolt
  have hden : 0 < K + (ν - 1) * x := by nlinarith
  have hν0 : ν ≠ 0 := by linarith
  field_simp [hν0, hK.ne', hx.ne', hden.ne']

private lemma inv_orbit_succ {ν : ℝ} {K : ℕ → ℝ} {x₀ : ℝ} (hν : 1 < ν) (hK : ∀ t, 0 < K t)
    (hx₀ : 0 < x₀) (t : ℕ) :
    (orbit ν K x₀ (t + 1))⁻¹ = ν⁻¹ * (orbit ν K x₀ t)⁻¹ + (1 - ν⁻¹) * (K t)⁻¹ :=
  inv_bevertonHolt hν (hK t) (orbit_pos hν hK hx₀ t)

private lemma inv_orbit_sub_inv_orbit {ν : ℝ} {K : ℕ → ℝ} {x₀ y₀ : ℝ} (hν : 1 < ν)
    (hK : ∀ t, 0 < K t) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) (t : ℕ) :
    (orbit ν K y₀ t)⁻¹ - (orbit ν K x₀ t)⁻¹ = (ν⁻¹) ^ t * (y₀⁻¹ - x₀⁻¹) := by
  induction t with
  | zero => simp [orbit]
  | succ t ih =>
    rw [inv_orbit_succ hν hK hy₀ t, inv_orbit_succ hν hK hx₀ t, pow_succ']
    linear_combination ν⁻¹ * ih

private lemma orbit_const_fixed {ν K : ℝ} (hν : 1 < ν) (hK : 0 < K) :
    ∀ t, orbit ν (fun _ => K) K t = K
  | 0 => rfl
  | t + 1 => by
    rw [orbit, orbit_const_fixed hν hK t, bevertonHolt]
    have hden : 0 < K + (ν - 1) * K := by nlinarith
    have hne : K + (ν - 1) * K ≠ 0 := hden.ne'
    field_simp
    ring

private noncomputable def forcingSum (ν : ℝ) (K : ℕ → ℝ) (t : ℕ) : ℝ :=
  (1 - ν⁻¹) * ∑ j ∈ range t, (ν⁻¹) ^ (t - 1 - j) * (K j)⁻¹

private lemma inv_orbit_eq_forcingSum {ν : ℝ} {K : ℕ → ℝ} {x₀ : ℝ} (hν : 1 < ν)
    (hK : ∀ t, 0 < K t) (hx₀ : 0 < x₀) (t : ℕ) :
    (orbit ν K x₀ t)⁻¹ = (ν⁻¹) ^ t * x₀⁻¹ + forcingSum ν K t := by
  induction t with
  | zero => simp [orbit, forcingSum]
  | succ t ih =>
    rw [inv_orbit_succ hν hK hx₀ t, ih, forcingSum, forcingSum, Finset.sum_range_succ,
      Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul, mul_add]
    have hshift :
        ∑ j ∈ range t, (ν⁻¹) ^ (t - j) * (K j)⁻¹ =
          ν⁻¹ * ∑ j ∈ range t, (ν⁻¹) ^ (t - 1 - j) * (K j)⁻¹ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjt : j < t := mem_range.mp hj
      have hexp : t - j = (t - 1 - j) + 1 := by omega
      rw [hexp, pow_succ', mul_assoc]
    rw [hshift, pow_succ']
    ring

private lemma forcingSum_pos {ν : ℝ} {K : ℕ → ℝ} {p : ℕ} (hν : 1 < ν) (hp : 0 < p)
    (hK : ∀ t, 0 < K t) : 0 < forcingSum ν K p := by
  unfold forcingSum
  have h1 : 0 < 1 - ν⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hν)
  have hν0 : 0 < ν := by linarith
  have hsum : 0 < ∑ j ∈ range p, (ν⁻¹) ^ (p - 1 - j) * (K j)⁻¹ := by
    refine Finset.sum_pos (fun j _ => mul_pos (pow_pos (inv_pos.mpr hν0) _) (inv_pos.mpr (hK j))) ?_
    exact ⟨0, mem_range.mpr hp⟩
  exact mul_pos h1 hsum

private lemma orbit_periodic_of_eq {ν : ℝ} {K : ℕ → ℝ} {x₀ : ℝ} {p : ℕ}
    (hKp : Function.Periodic K p) (heq : orbit ν K x₀ p = x₀) :
    Function.Periodic (orbit ν K x₀) p := by
  intro t
  induction t with
  | zero => simpa only [zero_add, orbit] using heq
  | succ t ih =>
    have hadd : t + 1 + p = t + p + 1 := by omega
    rw [hadd, orbit, orbit, hKp t, ih]

/-- **Global convergence of the autonomous Beverton–Holt equation**: for `ν > 1`, `K > 0` and
`x₀ > 0`, the solution with constant carrying capacity `K` converges to `K`.

Source: Elaydi and Sacker (2005, J. Difference Equ. Appl.), §1. -/
public theorem tendsto_orbit_const {ν K x₀ : ℝ} (hν : 1 < ν) (hK : 0 < K)
    (hx₀ : 0 < x₀) :
    Tendsto (orbit ν (fun _ => K) x₀) atTop (𝓝 K) := by
  have hinv_eq : ∀ t, (orbit ν (fun _ => K) x₀ t)⁻¹ = K⁻¹ + (ν⁻¹) ^ t * (x₀⁻¹ - K⁻¹) := fun t => by
    have h := inv_orbit_sub_inv_orbit hν (fun _ => hK) hK hx₀ t
    rw [orbit_const_fixed hν hK t] at h
    linarith
  have hpow : Tendsto (fun t : ℕ => (ν⁻¹) ^ t) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (by linarith)) (inv_lt_one_of_one_lt₀ hν)
  have hlim_inv : Tendsto (fun t => (orbit ν (fun _ => K) x₀ t)⁻¹) atTop (𝓝 K⁻¹) := by
    have h := (tendsto_const_nhds (x := K⁻¹)).add (hpow.mul_const (x₀⁻¹ - K⁻¹))
    simp only [zero_mul, add_zero] at h
    exact h.congr fun t => (hinv_eq t).symm
  have hlim := hlim_inv.inv₀ (inv_ne_zero hK.ne')
  simpa only [inv_inv] using hlim

/-- **First Cushing–Henson theorem** (Elaydi and Sacker, J. Differential Equations). For
`ν > 1`, `p ≥ 1` and a `p`-periodic sequence of carrying capacities `K_t > 0`, there is a unique
`x₀ > 0` whose solution is `p`-periodic, and every positive solution approaches it.

Sources: Cushing and Henson (2002), Conjecture 1; Elaydi and Sacker (2005, J. Difference Equ.
Appl.), §4. -/
public theorem exists_unique_periodic_attractor {ν : ℝ} (hν : 1 < ν) {p : ℕ}
    (hp : 0 < p) {K : ℕ → ℝ} (hK : ∀ t, 0 < K t) (hKp : Function.Periodic K p) :
    ∃ x₀, 0 < x₀ ∧ Function.Periodic (orbit ν K x₀) p ∧
      (∀ y₀, 0 < y₀ → Function.Periodic (orbit ν K y₀) p → y₀ = x₀) ∧
      ∀ y₀, 0 < y₀ → Tendsto (fun t => orbit ν K y₀ t - orbit ν K x₀ t) atTop (𝓝 0) := by
  have hinv_lt : ν⁻¹ < 1 := inv_lt_one_of_one_lt₀ hν
  have hinv_nn : 0 ≤ ν⁻¹ := inv_nonneg.mpr (by linarith)
  have hpow_lt : (ν⁻¹) ^ p < 1 := pow_lt_one₀ hinv_nn hinv_lt hp.ne'
  have hden_pos : 0 < 1 - (ν⁻¹) ^ p := sub_pos.mpr hpow_lt
  let u₀ : ℝ := forcingSum ν K p / (1 - (ν⁻¹) ^ p)
  have hu₀ : 0 < u₀ := div_pos (forcingSum_pos hν hp hK) hden_pos
  let x₀ : ℝ := u₀⁻¹
  have hx₀ : 0 < x₀ := inv_pos.mpr hu₀
  have hx₀_per_eq : orbit ν K x₀ p = x₀ := by
    apply inv_injective
    rw [inv_orbit_eq_forcingSum hν hK hx₀ p]
    have hx₀_inv : x₀⁻¹ = u₀ := inv_inv u₀
    rw [hx₀_inv]
    dsimp only [u₀]
    apply (mul_right_inj' hden_pos.ne').mp
    rw [mul_add, mul_left_comm, mul_div_cancel₀ _ hden_pos.ne']
    ring
  have hper : Function.Periodic (orbit ν K x₀) p := orbit_periodic_of_eq hKp hx₀_per_eq
  refine ⟨x₀, hx₀, hper, ?_, ?_⟩
  · intro y₀ hy₀ hpery
    have hy_eq : orbit ν K y₀ p = y₀ := by simpa only [zero_add, orbit] using hpery 0
    have hsub := inv_orbit_sub_inv_orbit hν hK hx₀ hy₀ p
    rw [hy_eq, hx₀_per_eq] at hsub
    have hfac : (1 - (ν⁻¹) ^ p) * (y₀⁻¹ - x₀⁻¹) = 0 := by linarith
    have hinv_eq : y₀⁻¹ = x₀⁻¹ := sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hden_pos.ne')
    exact inv_injective hinv_eq
  · intro y₀ hy₀
    let u : ℕ → ℝ := fun t => (orbit ν K x₀ t)⁻¹
    let v : ℕ → ℝ := fun t => (orbit ν K y₀ t)⁻¹
    have hu_pos : ∀ t, 0 < u t := fun t => inv_pos.mpr (orbit_pos hν hK hx₀ t)
    have hv_pos : ∀ t, 0 < v t := fun t => inv_pos.mpr (orbit_pos hν hK hy₀ t)
    have hu_per : Function.Periodic u p := fun t => by simp only [u, hper t]
    obtain ⟨j₀, hj₀, hmin⟩ := Finset.exists_min_image (range p) u ⟨0, mem_range.mpr hp⟩
    let m : ℝ := u j₀
    have hm : 0 < m := hu_pos j₀
    have hu_ge : ∀ t, m ≤ u t := fun t => by
      have hmod := hu_per.map_mod_nat t
      rw [← hmod]
      exact hmin (t % p) (mem_range.mpr (Nat.mod_lt t hp))
    have hpow : Tendsto (fun t : ℕ => (ν⁻¹) ^ t) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hinv_nn hinv_lt
    have hdiff : Tendsto (fun t => v t - u t) atTop (𝓝 0) := by
      have h := hpow.mul_const (y₀⁻¹ - x₀⁻¹)
      simp only [zero_mul] at h
      exact h.congr fun t => (inv_orbit_sub_inv_orbit hν hK hx₀ hy₀ t).symm
    have hev : ∀ᶠ t in atTop, m / 2 < v t := by
      filter_upwards [hdiff.eventually (lt_mem_nhds (show -(m / 2) < 0 by linarith))] with t ht
      linarith [hu_ge t]
    let bound : ℕ → ℝ := fun t => (2 / m ^ 2) * ((ν⁻¹) ^ t * |y₀⁻¹ - x₀⁻¹|)
    have hbound_lim : Tendsto bound atTop (𝓝 0) := by
      simpa only [zero_mul, mul_zero] using (hpow.mul_const |y₀⁻¹ - x₀⁻¹|).const_mul (2 / m ^ 2)
    have hneg_bound_lim : Tendsto (fun t => -bound t) atTop (𝓝 0) := by
      simpa only [neg_zero] using hbound_lim.neg
    have hle_ev : ∀ᶠ t in atTop,
        -bound t ≤ orbit ν K y₀ t - orbit ν K x₀ t ∧
          orbit ν K y₀ t - orbit ν K x₀ t ≤ bound t := by
      filter_upwards [hev] with t hvt
      have huv_eq : orbit ν K y₀ t - orbit ν K x₀ t = (u t - v t) / (u t * v t) := by
        have h1 : orbit ν K y₀ t = (v t)⁻¹ := (inv_inv _).symm
        have h2 : orbit ν K x₀ t = (u t)⁻¹ := (inv_inv _).symm
        rw [h1, h2]
        field_simp [(hu_pos t).ne', (hv_pos t).ne']
      have hprod_ge : m ^ 2 / 2 ≤ u t * v t := by nlinarith [hu_ge t, hvt]
      have hprod_pos : 0 < u t * v t := mul_pos (hu_pos t) (hv_pos t)
      have habs_sub : |u t - v t| = (ν⁻¹) ^ t * |y₀⁻¹ - x₀⁻¹| := by
        have h := inv_orbit_sub_inv_orbit hν hK hx₀ hy₀ t
        have h1 : u t - v t = -((ν⁻¹) ^ t * (y₀⁻¹ - x₀⁻¹)) := by
          dsimp only [u, v]; linarith
        rw [h1, abs_neg, abs_mul, abs_of_nonneg (pow_nonneg hinv_nn t)]
      have habs_le : |orbit ν K y₀ t - orbit ν K x₀ t| ≤ bound t := by
        rw [huv_eq, abs_div, abs_of_pos hprod_pos, habs_sub]
        have hnum_nn : 0 ≤ (ν⁻¹) ^ t * |y₀⁻¹ - x₀⁻¹| :=
          mul_nonneg (pow_nonneg hinv_nn t) (abs_nonneg _)
        calc (ν⁻¹) ^ t * |y₀⁻¹ - x₀⁻¹| / (u t * v t)
            ≤ (ν⁻¹) ^ t * |y₀⁻¹ - x₀⁻¹| / (m ^ 2 / 2) :=
              div_le_div_of_nonneg_left hnum_nn (by positivity) hprod_ge
          _ = bound t := by dsimp only [bound]; field_simp [hm.ne']
      exact abs_le.mp habs_le
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hneg_bound_lim hbound_lim
      (hle_ev.mono fun _ h => h.1) (hle_ev.mono fun _ h => h.2)

/-- **Second Cushing–Henson theorem** (Elaydi and Sacker 2005; Kon 2004; Kocic 2005; Stević
2006, Theorem 1.3). For `ν > 1`, `p ≥ 1`, a `p`-periodic sequence of carrying capacities
`K_t > 0`, and `x₀ > 0` whose Beverton–Holt orbit is `p`-periodic, the average of that positive
`p`-periodic solution over a period is at most the average carrying capacity, and strictly
smaller whenever `K` is not constant.

Sources: Cushing and Henson (2002), Conjecture 2; Stević (2006), Theorem 1.3. -/
public theorem periodic_average_lt {ν : ℝ} (hν : 1 < ν) {p : ℕ} (hp : 0 < p)
    {K : ℕ → ℝ} (hK : ∀ t, 0 < K t) (hKp : Function.Periodic K p) {x₀ : ℝ} (hx₀ : 0 < x₀)
    (hper : Function.Periodic (orbit ν K x₀) p) :
    (∑ t ∈ range p, orbit ν K x₀ t) / p ≤ (∑ t ∈ range p, K t) / p ∧
      ((∃ s t, K s ≠ K t) → (∑ t ∈ range p, orbit ν K x₀ t) / p < (∑ t ∈ range p, K t) / p) := by
  have _ := hKp
  let x : ℕ → ℝ := orbit ν K x₀
  have hx : ∀ t, 0 < x t := orbit_pos hν hK hx₀
  have hν1 : 0 < ν - 1 := sub_pos.mpr hν
  have hK_eq : ∀ t, K t * (ν * x t - x (t + 1)) = (ν - 1) * x t * x (t + 1) := fun t => by
    have hstep : x (t + 1) = ν * K t * x t / (K t + (ν - 1) * x t) := rfl
    have hden : 0 < K t + (ν - 1) * x t := by nlinarith [hK t, hx t]
    have hmul : x (t + 1) * (K t + (ν - 1) * x t) = ν * K t * x t :=
      (eq_div_iff hden.ne').mp hstep
    linarith
  have hden_pos : ∀ t, 0 < ν * x t - x (t + 1) := fun t => by
    have hstep : x (t + 1) = ν * K t * x t / (K t + (ν - 1) * x t) := rfl
    have hden : 0 < K t + (ν - 1) * x t := by nlinarith [hK t, hx t]
    have hdiff : ν * x t - x (t + 1) = ν * (ν - 1) * (x t) ^ 2 / (K t + (ν - 1) * x t) := by
      rw [hstep, eq_div_iff hden.ne', sub_mul, div_mul_cancel₀ _ hden.ne']
      ring
    rw [hdiff]
    have hν0 : 0 < ν := by linarith
    exact div_pos (mul_pos (mul_pos hν0 hν1) (sq_pos_of_pos (hx t))) hden
  let g : ℕ → ℝ := fun t => ν * (x (t + 1) - x t) ^ 2 / ((ν - 1) * (ν * x t - x (t + 1)))
  have hpoint : ∀ t, K t - x (t + 1) - (x (t + 1) - x t) / (ν - 1) = g t := fun t => by
    dsimp only [g]
    have hmul_div :
        (x (t + 1) - x t) / (ν - 1) * ((ν - 1) * (ν * x t - x (t + 1))) =
          (x (t + 1) - x t) * (ν * x t - x (t + 1)) := by
      rw [← mul_assoc, div_mul_cancel₀ _ hν1.ne']
    rw [eq_div_iff (mul_pos hν1 (hden_pos t)).ne', sub_mul, sub_mul, hmul_div]
    linear_combination (ν - 1) * hK_eq t
  have hsum_shift : ∑ t ∈ range p, x (t + 1) = ∑ t ∈ range p, x t := by
    have h1 := Finset.sum_range_succ x p
    have h2 := Finset.sum_range_succ' x p
    have hxp : x p = x 0 := by simpa only [zero_add] using hper 0
    linarith
  have hsum_eq : (∑ t ∈ range p, K t) - (∑ t ∈ range p, x t) = ∑ t ∈ range p, g t := by
    have h := Finset.sum_congr (s₁ := range p) rfl fun t _ => hpoint t
    simp only [Finset.sum_sub_distrib, ← Finset.sum_div, hsum_shift, sub_self, zero_div,
      sub_zero] at h
    exact h
  have hg_nonneg : ∀ t, 0 ≤ g t := fun t => by
    dsimp only [g]
    have hν0 : 0 < ν := by linarith
    exact div_nonneg (mul_nonneg hν0.le (sq_nonneg _)) (mul_pos hν1 (hden_pos t)).le
  constructor
  · have hsum_nn : 0 ≤ ∑ t ∈ range p, g t := Finset.sum_nonneg fun t _ => hg_nonneg t
    have hle : ∑ t ∈ range p, x t ≤ ∑ t ∈ range p, K t := by linarith
    exact div_le_div_of_nonneg_right hle (Nat.cast_nonneg p)
  · rintro ⟨s, t, hne⟩
    have hex_ne : ∃ j ∈ range p, x (j + 1) ≠ x j := by
      by_contra hall
      push Not at hall
      have hconst_le : ∀ j, j ≤ p → x j = x 0 := by
        intro j
        induction j with
        | zero => intro _; rfl
        | succ j ih =>
          intro hjp
          have hstep := hall j (mem_range.mpr (by omega))
          rw [hstep, ih (by omega)]
      have hconst : ∀ n, x n = x 0 := fun n => by
        have hmod : x (n % p) = x n := hper.map_mod_nat n
        rw [← hmod]
        exact hconst_le (n % p) (Nat.mod_lt n hp).le
      have hK_const : ∀ n, K n = x 0 := fun n => by
        have h := hK_eq n
        rw [hconst n, hconst (n + 1)] at h
        have hfac : (K n - x 0) * ((ν - 1) * x 0) = 0 := by linarith
        have hpos : (ν - 1) * x 0 ≠ 0 := (mul_pos hν1 (hx 0)).ne'
        exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hpos)
      exact hne (by rw [hK_const s, hK_const t])
    obtain ⟨j, hj, hjne⟩ := hex_ne
    have hgj : 0 < g j := by
      dsimp only [g]
      have hν0 : 0 < ν := by linarith
      exact div_pos (mul_pos hν0 (sq_pos_of_ne_zero (sub_ne_zero.mpr hjne)))
        (mul_pos hν1 (hden_pos j))
    have hsum_pos : 0 < ∑ k ∈ range p, g k :=
      Finset.sum_pos' (fun k _ => hg_nonneg k) ⟨j, hj, hgj⟩
    have hlt : ∑ k ∈ range p, x k < ∑ k ∈ range p, K k := by linarith
    exact div_lt_div_of_pos_right hlt (Nat.cast_pos.mpr hp)

end WantedExt.Biology.Ecology.BevertonHoltCushingHensonWanted
