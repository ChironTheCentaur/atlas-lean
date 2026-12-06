/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DCertVerifier

/-!
# Certified Physical-Cone Positivity & `ℤ[√2]` Interval Engine (`P46-C2b-3`)

Kernel-verified polynomial positivity on the exact physical 3D CFT cone
`0 ≤ C ≤ 2 p²`, `p ≥ p₀` (and extended cones `2 w_lo p² ≤ C ≤ 2 w_hi p²`, `p ≥ p₀`
including isolated scalars with `C = Δ(Δ - 3) ≥ -9/4`) for arbitrary odd derivative order `L`.

## Motivation

For any unitary 3D conformal primary `(Δ, ℓ)` above the Ising scalar gap (`ℓ = 0, Δ ≥ 3` or
`ℓ ≥ 1, Δ ≥ ℓ + 1`) and every radial-expansion level `k ≥ 0` (`p = Δ + k` or `Δ + 2k`), the
Casimir invariant `C = Δ(Δ - 3) + ℓ(ℓ + 1)` satisfies `0 ≤ C ≤ 2 p²` (`w = C / (2 p²) ∈ [0, 1]`).
Weighted-degree-`L` polynomials `P(C, p) = ∑_{2i + j ≤ L} a_{i,j} C^i p^j` over `ℤ[√2]`
(such as `evenQuadL` matrix entries and `oddPsiL` in `Bootstrap3DMixedHighLambdaCore`) pull back
under `C = 2 w p²` with **no degree blowup** (`deg_w ≤ ⌊L/2⌋`, `deg_p ≤ L`).

Expanding in the Bernstein basis on each subinterval `w ∈ [w_lo, w_hi]` and shifted power basis
on `p = p₀ + q ≥ p₀` produces a single pure-integer `by decide` certificate that simultaneously
discharges:
1. All infinitely many high spins `ℓ ≥ p₀` (`K = 0` in `pair_nonneg_of_trunc`).
2. All infinitely large dimensions `Δ ≥ p₀` (`K = 0` in `pair_nonneg_of_trunc`).
3. All infinite radial-expansion tails `k ≥ K` (`htail` in `pair_nonneg_of_trunc`) for every
   finite `(Δ, ℓ)` with `Δ + 2 K ≥ p₀` (even) or `Δ + K ≥ p₀` (odd).
4. Automatic `2 × 2` PSD cone certification (`quadForm_nonneg_on_cone`) computing
   `det = m₁₁ m₂₂ - m₁₂²` inside `ℤ[√2]` with no manual determinant-identity proof.
-/

@[expose] public section

open Set Filter Topology BigOperators

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open StatMech.Ising.Criticality.Bootstrap

/-! ## A. `ZSqrt2` Ring Operations & Sound `ℤ[√2]` Interval Arithmetic -/

section ZSqrt2Algebra

namespace ZSqrt2

/-- Unit `1 + 0 √2 ∈ ℤ[√2]`. -/
def one : ZSqrt2 := ⟨1, 0⟩

/-- Integer embedding `c ↦ c + 0 √2`. -/
def ofInt (c : ℤ) : ZSqrt2 := ⟨c, 0⟩

/-- Negation in `ℤ[√2]`. -/
def neg (z : ZSqrt2) : ZSqrt2 := ⟨-z.a, -z.b⟩

/-- Subtraction in `ℤ[√2]`. -/
def sub (x y : ZSqrt2) : ZSqrt2 := ⟨x.a - y.a, x.b - y.b⟩

/-- Exact ring multiplication `(a₁ + b₁√2)(a₂ + b₂√2) = (a₁a₂ + 2 b₁b₂) + (a₁b₂ + b₁a₂)√2`. -/
def mul (x y : ZSqrt2) : ZSqrt2 :=
  ⟨x.a * y.a + 2 * x.b * y.b, x.a * y.b + x.b * y.a⟩

/-- Decidable order `x ≤ y` via `(y - x).isNonneg`. -/
def ble (x y : ZSqrt2) : Bool := (sub y x).isNonneg

/-- Exact minimum in `ℤ[√2]`. -/
def zmin (x y : ZSqrt2) : ZSqrt2 := if ble x y then x else y

/-- Exact maximum in `ℤ[√2]`. -/
def zmax (x y : ZSqrt2) : ZSqrt2 := if ble x y then y else x

@[simp] theorem toReal_one : one.toReal = 1 := by simp [toReal, one]

@[simp] theorem toReal_ofInt (c : ℤ) : (ofInt c).toReal = (c : ℝ) := by simp [toReal, ofInt]

@[simp] theorem toReal_neg (z : ZSqrt2) : (neg z).toReal = -z.toReal := by
  simp only [toReal, neg]; push_cast; ring

@[simp] theorem toReal_sub (x y : ZSqrt2) : (sub x y).toReal = x.toReal - y.toReal := by
  simp only [toReal, sub]; push_cast; ring

@[simp] theorem toReal_mul (x y : ZSqrt2) : (mul x y).toReal = x.toReal * y.toReal := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [toReal, mul]
  push_cast
  linear_combination -(x.b : ℝ) * (y.b : ℝ) * hsq

theorem toReal_le_of_ble {x y : ZSqrt2} (h : ble x y = true) : x.toReal ≤ y.toReal := by
  have hnn := toReal_nonneg_of_isNonneg h
  rw [toReal_sub] at hnn
  linarith

theorem toReal_lt_of_ble_false {x y : ZSqrt2} (h : ble x y = false) : y.toReal < x.toReal := by
  have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hne : (sub y x).isNonneg = false := h
  unfold isNonneg at hne
  suffices (sub y x).toReal < 0 by rw [toReal_sub] at this; linarith
  unfold toReal
  set z := sub y x
  by_cases ha : 0 ≤ z.a
  · simp only [ha, ↓reduceIte] at hne
    by_cases hb : 0 ≤ z.b
    · simp [hb] at hne
    · simp only [hb, ↓reduceIte, decide_eq_false_iff_not, not_le] at hne
      have ha' : (0 : ℝ) ≤ (z.a : ℝ) := by exact_mod_cast ha
      have hb' : (z.b : ℝ) < 0 := by exact_mod_cast lt_of_not_ge hb
      have hsq' : (z.a : ℝ) * (z.a : ℝ) < 2 * (z.b : ℝ) * (z.b : ℝ) := by exact_mod_cast hne
      have h1 : 0 < (z.a : ℝ) - (z.b : ℝ) * Real.sqrt 2 := by nlinarith
      by_contra hge
      push Not at hge
      have h2 := mul_nonneg h1.le hge
      nlinarith [hsq]
  · simp only [ha, ↓reduceIte] at hne
    by_cases hb : 0 ≤ z.b
    · simp only [hb, ↓reduceIte, decide_eq_false_iff_not, not_le] at hne
      have ha' : (z.a : ℝ) < 0 := by exact_mod_cast lt_of_not_ge ha
      have hb' : (0 : ℝ) ≤ (z.b : ℝ) := by exact_mod_cast hb
      have hsq' : 2 * (z.b : ℝ) * (z.b : ℝ) < (z.a : ℝ) * (z.a : ℝ) := by exact_mod_cast hne
      have h1 : 0 < (z.b : ℝ) * Real.sqrt 2 - (z.a : ℝ) := by nlinarith
      by_contra hge
      push Not at hge
      have h2 := mul_nonneg h1.le hge
      nlinarith [hsq]
    · have ha' : (z.a : ℝ) < 0 := by exact_mod_cast lt_of_not_ge ha
      have hb' : (z.b : ℝ) < 0 := by exact_mod_cast lt_of_not_ge hb
      nlinarith

theorem toReal_zmin_le_left (x y : ZSqrt2) : (zmin x y).toReal ≤ x.toReal := by
  unfold zmin
  cases h : ble x y
  · exact (toReal_lt_of_ble_false h).le
  · exact le_rfl

theorem toReal_zmin_le_right (x y : ZSqrt2) : (zmin x y).toReal ≤ y.toReal := by
  unfold zmin
  cases h : ble x y
  · exact le_rfl
  · exact toReal_le_of_ble h

theorem le_toReal_zmax_left (x y : ZSqrt2) : x.toReal ≤ (zmax x y).toReal := by
  unfold zmax
  cases h : ble x y
  · exact le_rfl
  · exact toReal_le_of_ble h

theorem le_toReal_zmax_right (x y : ZSqrt2) : y.toReal ≤ (zmax x y).toReal := by
  unfold zmax
  cases h : ble x y
  · exact (toReal_lt_of_ble_false h).le
  · exact le_rfl

end ZSqrt2

/-- Closed interval `[lo, hi]` with endpoints in `ℤ[√2]`, used for uniform rectangle envelopes. -/
structure ZSqrt2Interval where
  lo : ZSqrt2
  hi : ZSqrt2
  deriving DecidableEq, Repr

namespace ZSqrt2Interval

/-- Membership `lo.toReal ≤ x ≤ hi.toReal`. -/
def Mem (I : ZSqrt2Interval) (x : ℝ) : Prop :=
  I.lo.toReal ≤ x ∧ x ≤ I.hi.toReal

def ofZSqrt2 (z : ZSqrt2) : ZSqrt2Interval := ⟨z, z⟩
def ofInt (c : ℤ) : ZSqrt2Interval := ofZSqrt2 (ZSqrt2.ofInt c)
def neg (I : ZSqrt2Interval) : ZSqrt2Interval := ⟨I.hi.neg, I.lo.neg⟩
def add (I J : ZSqrt2Interval) : ZSqrt2Interval := ⟨I.lo.add J.lo, I.hi.add J.hi⟩
def sub (I J : ZSqrt2Interval) : ZSqrt2Interval := ⟨I.lo.sub J.hi, I.hi.sub J.lo⟩

def smulInt (c : ℤ) (I : ZSqrt2Interval) : ZSqrt2Interval :=
  if 0 ≤ c then ⟨I.lo.smulInt c, I.hi.smulInt c⟩
  else ⟨I.hi.smulInt c, I.lo.smulInt c⟩

def mul (I J : ZSqrt2Interval) : ZSqrt2Interval :=
  let p1 := I.lo.mul J.lo
  let p2 := I.lo.mul J.hi
  let p3 := I.hi.mul J.lo
  let p4 := I.hi.mul J.hi
  ⟨ZSqrt2.zmin (ZSqrt2.zmin p1 p2) (ZSqrt2.zmin p3 p4),
   ZSqrt2.zmax (ZSqrt2.zmax p1 p2) (ZSqrt2.zmax p3 p4)⟩

theorem mem_ofZSqrt2 (z : ZSqrt2) : (ofZSqrt2 z).Mem z.toReal := ⟨le_rfl, le_rfl⟩

theorem mem_ofInt (c : ℤ) : (ofInt c).Mem (c : ℝ) := by
  simp [Mem, ofInt, ofZSqrt2]

theorem mem_neg {I : ZSqrt2Interval} {x : ℝ} (hx : I.Mem x) : I.neg.Mem (-x) := by
  refine ⟨?_, ?_⟩ <;> simp only [neg, ZSqrt2.toReal_neg] <;> linarith [hx.1, hx.2]

theorem mem_add {I J : ZSqrt2Interval} {x y : ℝ} (hx : I.Mem x) (hy : J.Mem y) :
    (I.add J).Mem (x + y) := by
  refine ⟨?_, ?_⟩ <;> simp only [add, ZSqrt2.toReal_add] <;> linarith [hx.1, hx.2, hy.1, hy.2]

theorem mem_sub {I J : ZSqrt2Interval} {x y : ℝ} (hx : I.Mem x) (hy : J.Mem y) :
    (I.sub J).Mem (x - y) := by
  refine ⟨?_, ?_⟩ <;> simp only [sub, ZSqrt2.toReal_sub] <;> linarith [hx.1, hx.2, hy.1, hy.2]

theorem mem_smulInt (c : ℤ) {I : ZSqrt2Interval} {x : ℝ} (hx : I.Mem x) :
    (I.smulInt c).Mem ((c : ℝ) * x) := by
  unfold smulInt
  split_ifs with hc
  · have hc' : (0 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    exact ⟨by simp only [ZSqrt2.toReal_smulInt]; nlinarith [hx.1],
      by simp only [ZSqrt2.toReal_smulInt]; nlinarith [hx.2]⟩
  · have hc' : (c : ℝ) < 0 := by exact_mod_cast lt_of_not_ge hc
    exact ⟨by simp only [ZSqrt2.toReal_smulInt]; nlinarith [hx.2],
      by simp only [ZSqrt2.toReal_smulInt]; nlinarith [hx.1]⟩

theorem mem_mul {I J : ZSqrt2Interval} {x y : ℝ} (hx : I.Mem x) (hy : J.Mem y) :
    (I.mul J).Mem (x * y) := by
  set p1 := I.lo.mul J.lo
  set p2 := I.lo.mul J.hi
  set p3 := I.hi.mul J.lo
  set p4 := I.hi.mul J.hi
  have hmin1 : (I.mul J).lo.toReal ≤ I.lo.toReal * J.lo.toReal := by
    calc (I.mul J).lo.toReal
        ≤ (p1.zmin p2).toReal := ZSqrt2.toReal_zmin_le_left _ _
      _ ≤ p1.toReal := ZSqrt2.toReal_zmin_le_left _ _
      _ = I.lo.toReal * J.lo.toReal := ZSqrt2.toReal_mul _ _
  have hmin2 : (I.mul J).lo.toReal ≤ I.lo.toReal * J.hi.toReal := by
    calc (I.mul J).lo.toReal
        ≤ (p1.zmin p2).toReal := ZSqrt2.toReal_zmin_le_left _ _
      _ ≤ p2.toReal := ZSqrt2.toReal_zmin_le_right _ _
      _ = I.lo.toReal * J.hi.toReal := ZSqrt2.toReal_mul _ _
  have hmin3 : (I.mul J).lo.toReal ≤ I.hi.toReal * J.lo.toReal := by
    calc (I.mul J).lo.toReal
        ≤ (p3.zmin p4).toReal := ZSqrt2.toReal_zmin_le_right _ _
      _ ≤ p3.toReal := ZSqrt2.toReal_zmin_le_left _ _
      _ = I.hi.toReal * J.lo.toReal := ZSqrt2.toReal_mul _ _
  have hmin4 : (I.mul J).lo.toReal ≤ I.hi.toReal * J.hi.toReal := by
    calc (I.mul J).lo.toReal
        ≤ (p3.zmin p4).toReal := ZSqrt2.toReal_zmin_le_right _ _
      _ ≤ p4.toReal := ZSqrt2.toReal_zmin_le_right _ _
      _ = I.hi.toReal * J.hi.toReal := ZSqrt2.toReal_mul _ _
  have hmax1 : I.lo.toReal * J.lo.toReal ≤ (I.mul J).hi.toReal := by
    calc I.lo.toReal * J.lo.toReal
        = p1.toReal := (ZSqrt2.toReal_mul _ _).symm
      _ ≤ (p1.zmax p2).toReal := ZSqrt2.le_toReal_zmax_left _ _
      _ ≤ (I.mul J).hi.toReal := ZSqrt2.le_toReal_zmax_left _ _
  have hmax2 : I.lo.toReal * J.hi.toReal ≤ (I.mul J).hi.toReal := by
    calc I.lo.toReal * J.hi.toReal
        = p2.toReal := (ZSqrt2.toReal_mul _ _).symm
      _ ≤ (p1.zmax p2).toReal := ZSqrt2.le_toReal_zmax_right _ _
      _ ≤ (I.mul J).hi.toReal := ZSqrt2.le_toReal_zmax_left _ _
  have hmax3 : I.hi.toReal * J.lo.toReal ≤ (I.mul J).hi.toReal := by
    calc I.hi.toReal * J.lo.toReal
        = p3.toReal := (ZSqrt2.toReal_mul _ _).symm
      _ ≤ (p3.zmax p4).toReal := ZSqrt2.le_toReal_zmax_left _ _
      _ ≤ (I.mul J).hi.toReal := ZSqrt2.le_toReal_zmax_right _ _
  have hmax4 : I.hi.toReal * J.hi.toReal ≤ (I.mul J).hi.toReal := by
    calc I.hi.toReal * J.hi.toReal
        = p4.toReal := (ZSqrt2.toReal_mul _ _).symm
      _ ≤ (p3.zmax p4).toReal := ZSqrt2.le_toReal_zmax_right _ _
      _ ≤ (I.mul J).hi.toReal := ZSqrt2.le_toReal_zmax_right _ _
  have hlin : ∀ (c : ℝ),
      min (c * J.lo.toReal) (c * J.hi.toReal) ≤ c * y ∧
      c * y ≤ max (c * J.lo.toReal) (c * J.hi.toReal) := by
    intro c
    by_cases hc : 0 ≤ c
    · exact ⟨le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left hy.1 hc),
        le_trans (mul_le_mul_of_nonneg_left hy.2 hc) (le_max_right _ _)⟩
    · push Not at hc
      exact ⟨le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_left hy.2 hc.le),
        le_trans (mul_le_mul_of_nonpos_left hy.1 hc.le) (le_max_left _ _)⟩
  have hlo := hlin I.lo.toReal
  have hhi := hlin I.hi.toReal
  have h1 : (I.mul J).lo.toReal ≤ I.lo.toReal * y :=
    le_trans (le_min hmin1 hmin2) hlo.1
  have h2 : (I.mul J).lo.toReal ≤ I.hi.toReal * y :=
    le_trans (le_min hmin3 hmin4) hhi.1
  have h3 : I.lo.toReal * y ≤ (I.mul J).hi.toReal :=
    le_trans hlo.2 (max_le hmax1 hmax2)
  have h4 : I.hi.toReal * y ≤ (I.mul J).hi.toReal :=
    le_trans hhi.2 (max_le hmax3 hmax4)
  by_cases hy0 : 0 ≤ y
  · exact ⟨le_trans h1 (mul_le_mul_of_nonneg_right hx.1 hy0),
      le_trans (mul_le_mul_of_nonneg_right hx.2 hy0) h4⟩
  · push Not at hy0
    exact ⟨le_trans h2 (mul_le_mul_of_nonpos_right hx.2 hy0.le),
      le_trans (mul_le_mul_of_nonpos_right hx.1 hy0.le) h3⟩

end ZSqrt2Interval

end ZSqrt2Algebra

/-! ## B. Weighted-Degree Bivariate Polynomials in `ℤ[√2]` & Exact Algebra -/

section WeightedPolyZSqrt2

/-- Weighted-degree-`L` polynomial `∑_{2i + j ≤ L} a_{i,j} C^i p^j` over `ℤ[√2]`. -/
noncomputable def evalWeightedPolyZSqrt2 (L : ℕ) (a : ℕ → ℕ → ZSqrt2) (C p : ℝ) : ℝ :=
  ∑ i : Fin (L / 2 + 1), ∑ j : Fin (L + 1),
    if 2 * i.1 + j.1 ≤ L then (a i.1 j.1).toReal * (C ^ i.1 * p ^ j.1) else 0

/-- Exact subtraction of weighted-degree-`L` polynomials in `ℤ[√2]`. -/
def weightedPolySubZSqrt2 (a b : ℕ → ℕ → ZSqrt2) (i j : ℕ) : ZSqrt2 :=
  (a i j).sub (b i j)

/-- Exact Cauchy product of weighted-degree-`L₁` and `L₂` polynomials in `ℤ[√2]`. -/
def weightedPolyMulZSqrt2 (L₁ L₂ : ℕ) (a b : ℕ → ℕ → ZSqrt2) (i j : ℕ) : ZSqrt2 :=
  sumRangeZSqrt2 (i + 1) fun i₁ =>
    sumRangeZSqrt2 (j + 1) fun j₁ =>
      if 2 * i₁ + j₁ ≤ L₁ ∧ 2 * (i - i₁) + (j - j₁) ≤ L₂ then
        (a i₁ j₁).mul (b (i - i₁) (j - j₁))
      else ZSqrt2.zero

private theorem sum_range_shift_ite {M N a : ℕ} (f : ℕ → ℝ)
    (hbound : ∀ k, k < N → a + k < M)
    (hzero : ∀ i, i < M → a ≤ i → N ≤ i - a → f (i - a) = 0) :
    ∑ i ∈ Finset.range M, (if a ≤ i then f (i - a) else 0) = ∑ k ∈ Finset.range N, f k := by
  have hsub : Finset.Ico a (a + N) ⊆ Finset.range M := by
    intro i hi
    simp only [Finset.mem_Ico, Finset.mem_range] at hi ⊢
    have hlt := hbound (i - a) (by omega)
    omega
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp
  · intro i hi hni
    simp only [Finset.mem_range, Finset.mem_Ico, not_and_or, not_lt, not_le] at hi hni
    rcases hni with hlt | hge
    · simp [not_le.mpr hlt]
    · split_ifs with ha
      · exact hzero i hi ha (by omega)
      · rfl

theorem evalWeightedPolyZSqrt2_sub (L : ℕ) (a b : ℕ → ℕ → ZSqrt2) (C p : ℝ) :
    evalWeightedPolyZSqrt2 L (weightedPolySubZSqrt2 a b) C p =
      evalWeightedPolyZSqrt2 L a C p - evalWeightedPolyZSqrt2 L b C p := by
  unfold evalWeightedPolyZSqrt2 weightedPolySubZSqrt2
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · rw [ZSqrt2.toReal_sub]; ring
  · ring

theorem evalWeightedPolyZSqrt2_mul (L₁ L₂ : ℕ) (a b : ℕ → ℕ → ZSqrt2) (C p : ℝ) :
    evalWeightedPolyZSqrt2 (L₁ + L₂) (weightedPolyMulZSqrt2 L₁ L₂ a b) C p =
      evalWeightedPolyZSqrt2 L₁ a C p * evalWeightedPolyZSqrt2 L₂ b C p := by
  set M := (L₁ + L₂) / 2 + 1
  set N := L₁ + L₂ + 1
  have hLHS : evalWeightedPolyZSqrt2 (L₁ + L₂) (weightedPolyMulZSqrt2 L₁ L₂ a b) C p =
      ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range N,
        ∑ i₁ ∈ Finset.range (i + 1), ∑ j₁ ∈ Finset.range (j + 1),
          if 2 * i + j ≤ L₁ + L₂ ∧ 2 * i₁ + j₁ ≤ L₁ ∧ 2 * (i - i₁) + (j - j₁) ≤ L₂ then
            (a i₁ j₁).toReal * (b (i - i₁) (j - j₁)).toReal * (C ^ i * p ^ j)
          else 0 := by
    unfold evalWeightedPolyZSqrt2
    rw [Fin.sum_univ_eq_sum_range (fun i => ∑ j : Fin N,
      if 2 * i + j.1 ≤ L₁ + L₂ then
        (weightedPolyMulZSqrt2 L₁ L₂ a b i j.1).toReal * (C ^ i * p ^ j.1) else 0)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.sum_univ_eq_sum_range (fun j =>
      if 2 * i + j ≤ L₁ + L₂ then
        (weightedPolyMulZSqrt2 L₁ L₂ a b i j).toReal * (C ^ i * p ^ j) else 0)]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hL : 2 * i + j ≤ L₁ + L₂
    · simp only [hL, ↓reduceIte, true_and, weightedPolyMulZSqrt2, sumRangeZSqrt2_toReal,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun i₁ _ => ?_
      refine Finset.sum_congr rfl fun j₁ _ => ?_
      split_ifs <;> simp [ZSqrt2.toReal_mul]
    · simp [hL]
  rw [hLHS]
  have hRHS : evalWeightedPolyZSqrt2 L₁ a C p * evalWeightedPolyZSqrt2 L₂ b C p =
      ∑ i₁ ∈ Finset.range (L₁ / 2 + 1), ∑ j₁ ∈ Finset.range (L₁ + 1),
        ∑ i₂ ∈ Finset.range (L₂ / 2 + 1), ∑ j₂ ∈ Finset.range (L₂ + 1),
          if 2 * i₁ + j₁ ≤ L₁ ∧ 2 * i₂ + j₂ ≤ L₂ then
            (a i₁ j₁).toReal * (b i₂ j₂).toReal * (C ^ (i₁ + i₂) * p ^ (j₁ + j₂))
          else 0 := by
    unfold evalWeightedPolyZSqrt2
    rw [Fin.sum_univ_eq_sum_range (fun i₁ => ∑ j₁ : Fin (L₁ + 1),
      if 2 * i₁ + j₁.1 ≤ L₁ then (a i₁ j₁.1).toReal * (C ^ i₁ * p ^ j₁.1) else 0)]
    rw [Fin.sum_univ_eq_sum_range (fun i₂ => ∑ j₂ : Fin (L₂ + 1),
      if 2 * i₂ + j₂.1 ≤ L₂ then (b i₂ j₂.1).toReal * (C ^ i₂ * p ^ j₂.1) else 0)]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i₁ _ => ?_
    rw [Fin.sum_univ_eq_sum_range (fun j₁ =>
      if 2 * i₁ + j₁ ≤ L₁ then (a i₁ j₁).toReal * (C ^ i₁ * p ^ j₁) else 0), Finset.sum_mul]
    refine Finset.sum_congr rfl fun j₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i₂ _ => ?_
    rw [Fin.sum_univ_eq_sum_range (fun j₂ =>
      if 2 * i₂ + j₂ ≤ L₂ then (b i₂ j₂).toReal * (C ^ i₂ * p ^ j₂) else 0), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₂ _ => ?_
    by_cases h1 : 2 * i₁ + j₁ ≤ L₁
    · by_cases h2 : 2 * i₂ + j₂ ≤ L₂
      · simp only [h1, h2, and_self, ↓reduceIte, pow_add]; ring
      · simp [h1, h2]
    · simp [h1]
  rw [hRHS]
  have h1 : ∀ i ∈ Finset.range M, ∀ j ∈ Finset.range N,
      (∑ i₁ ∈ Finset.range (i + 1), ∑ j₁ ∈ Finset.range (j + 1),
        if 2 * i + j ≤ L₁ + L₂ ∧ 2 * i₁ + j₁ ≤ L₁ ∧ 2 * (i - i₁) + (j - j₁) ≤ L₂ then
          (a i₁ j₁).toReal * (b (i - i₁) (j - j₁)).toReal * (C ^ i * p ^ j)
        else 0) =
      ∑ i₁ ∈ Finset.range (L₁ / 2 + 1), ∑ j₁ ∈ Finset.range (L₁ + 1),
        if i₁ ≤ i ∧ j₁ ≤ j ∧ 2 * i₁ + j₁ ≤ L₁ ∧ 2 * (i - i₁) + (j - j₁) ≤ L₂ then
          (a i₁ j₁).toReal * (b (i - i₁) (j - j₁)).toReal * (C ^ i * p ^ j)
        else 0 := by
    intro i _ j _
    trans (∑ i₁ ∈ Finset.range (max (i + 1) (L₁ / 2 + 1)),
      ∑ j₁ ∈ Finset.range (max (j + 1) (L₁ + 1)),
        if i₁ ≤ i ∧ j₁ ≤ j ∧ 2 * i₁ + j₁ ≤ L₁ ∧ 2 * (i - i₁) + (j - j₁) ≤ L₂ then
          (a i₁ j₁).toReal * (b (i - i₁) (j - j₁)).toReal * (C ^ i * p ^ j)
        else 0)
    · rw [← Finset.sum_subset (Finset.range_mono (le_max_left (i + 1) (L₁ / 2 + 1)))]
      · refine Finset.sum_congr rfl fun i₁ hi₁ => ?_
        simp only [Finset.mem_range] at hi₁
        rw [← Finset.sum_subset (Finset.range_mono (le_max_left (j + 1) (L₁ + 1)))]
        · refine Finset.sum_congr rfl fun j₁ hj₁ => ?_
          simp only [Finset.mem_range] at hj₁
          have hcond : (2 * i + j ≤ L₁ + L₂ ∧ 2 * i₁ + j₁ ≤ L₁ ∧
              2 * (i - i₁) + (j - j₁) ≤ L₂) ↔
              (i₁ ≤ i ∧ j₁ ≤ j ∧ 2 * i₁ + j₁ ≤ L₁ ∧ 2 * (i - i₁) + (j - j₁) ≤ L₂) := by
            omega
          simp only [hcond]
        · intro j₁ _ hj₁; simp only [Finset.mem_range] at hj₁
          split_ifs <;> [omega; rfl]
      · intro i₁ _ hi₁; simp only [Finset.mem_range] at hi₁
        exact Finset.sum_eq_zero fun j₁ _ => by split_ifs <;> [omega; rfl]
    · rw [← Finset.sum_subset (Finset.range_mono (le_max_right (i + 1) (L₁ / 2 + 1)))]
      · refine Finset.sum_congr rfl fun i₁ _ => ?_
        symm
        refine Finset.sum_subset (Finset.range_mono (le_max_right (j + 1) (L₁ + 1))) ?_
        intro j₁ _ hj₁; simp only [Finset.mem_range] at hj₁
        split_ifs <;> [omega; rfl]
      · intro i₁ _ hi₁; simp only [Finset.mem_range] at hi₁
        exact Finset.sum_eq_zero fun j₁ _ => by split_ifs <;> [omega; rfl]
  trans (∑ i ∈ Finset.range M, ∑ j ∈ Finset.range N,
      ∑ i₁ ∈ Finset.range (L₁ / 2 + 1), ∑ j₁ ∈ Finset.range (L₁ + 1),
        if i₁ ≤ i ∧ j₁ ≤ j ∧ 2 * i₁ + j₁ ≤ L₁ ∧ 2 * (i - i₁) + (j - j₁) ≤ L₂ then
          (a i₁ j₁).toReal * (b (i - i₁) (j - j₁)).toReal * (C ^ i * p ^ j)
        else 0)
  · exact Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => h1 i hi j hj
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i₁ hi₁ => ?_
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j₁ hj₁ => ?_
  simp only [Finset.mem_range] at hi₁ hj₁
  by_cases h1ok : 2 * i₁ + j₁ ≤ L₁
  · have hswap : (∑ i ∈ Finset.range M, ∑ j ∈ Finset.range N,
        if i₁ ≤ i ∧ j₁ ≤ j ∧ 2 * i₁ + j₁ ≤ L₁ ∧ 2 * (i - i₁) + (j - j₁) ≤ L₂ then
          (a i₁ j₁).toReal * (b (i - i₁) (j - j₁)).toReal * (C ^ i * p ^ j) else 0) =
      ∑ i ∈ Finset.range M, if i₁ ≤ i then
        ∑ j ∈ Finset.range N, if j₁ ≤ j then
          (if 2 * (i - i₁) + (j - j₁) ≤ L₂ then
            (a i₁ j₁).toReal * (b (i - i₁) (j - j₁)).toReal * (C ^ i * p ^ j) else 0)
        else 0
      else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i₁ ≤ i
      · simp only [hi, ↓reduceIte, h1ok, true_and]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j₁ ≤ j <;> simp [hj]
      · simp [hi]
    rw [hswap]
    have houter : (∑ i ∈ Finset.range M, if i₁ ≤ i then
        ∑ j ∈ Finset.range N, if j₁ ≤ j then
          (if 2 * (i - i₁) + (j - j₁) ≤ L₂ then
            (a i₁ j₁).toReal * (b (i - i₁) (j - j₁)).toReal * (C ^ (i₁ + (i - i₁)) * p ^ j)
          else 0)
        else 0
      else 0) =
      ∑ i₂ ∈ Finset.range (L₂ / 2 + 1),
        ∑ j ∈ Finset.range N, if j₁ ≤ j then
          (if 2 * i₂ + (j - j₁) ≤ L₂ then
            (a i₁ j₁).toReal * (b i₂ (j - j₁)).toReal * (C ^ (i₁ + i₂) * p ^ j) else 0)
        else 0 := by
      refine sum_range_shift_ite (M := M) (N := L₂ / 2 + 1) (a := i₁)
        (f := fun i₂ => ∑ j ∈ Finset.range N, if j₁ ≤ j then
          (if 2 * i₂ + (j - j₁) ≤ L₂ then
            (a i₁ j₁).toReal * (b i₂ (j - j₁)).toReal * (C ^ (i₁ + i₂) * p ^ j) else 0)
        else 0) ?_ ?_
      · intro k hk; omega
      · intro i _ _ hge
        exact Finset.sum_eq_zero fun j _ => by split_ifs <;> [omega; rfl; rfl]
    have hrew : (∑ i ∈ Finset.range M, if i₁ ≤ i then
        ∑ j ∈ Finset.range N, if j₁ ≤ j then
          (if 2 * (i - i₁) + (j - j₁) ≤ L₂ then
            (a i₁ j₁).toReal * (b (i - i₁) (j - j₁)).toReal * (C ^ i * p ^ j) else 0)
        else 0
      else 0) =
      ∑ i ∈ Finset.range M, if i₁ ≤ i then
        ∑ j ∈ Finset.range N, if j₁ ≤ j then
          (if 2 * (i - i₁) + (j - j₁) ≤ L₂ then
            (a i₁ j₁).toReal * (b (i - i₁) (j - j₁)).toReal * (C ^ (i₁ + (i - i₁)) * p ^ j)
          else 0)
        else 0
      else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i₁ ≤ i
      · simp only [hi, ↓reduceIte, Nat.add_sub_of_le hi]
      · simp [hi]
    rw [hrew, houter]
    refine Finset.sum_congr rfl fun i₂ hi₂ => ?_
    simp only [Finset.mem_range] at hi₂
    have hinner : (∑ j ∈ Finset.range N, if j₁ ≤ j then
          (if 2 * i₂ + (j - j₁) ≤ L₂ then
            (a i₁ j₁).toReal * (b i₂ (j - j₁)).toReal * (C ^ (i₁ + i₂) * p ^ (j₁ + (j - j₁)))
          else 0)
        else 0) =
      ∑ j₂ ∈ Finset.range (L₂ + 1),
        if 2 * i₂ + j₂ ≤ L₂ then
          (a i₁ j₁).toReal * (b i₂ j₂).toReal * (C ^ (i₁ + i₂) * p ^ (j₁ + j₂)) else 0 := by
      refine sum_range_shift_ite (M := N) (N := L₂ + 1) (a := j₁)
        (f := fun j₂ => if 2 * i₂ + j₂ ≤ L₂ then
          (a i₁ j₁).toReal * (b i₂ j₂).toReal * (C ^ (i₁ + i₂) * p ^ (j₁ + j₂)) else 0) ?_ ?_
      · intro k hk; omega
      · intro j _ _ hge; split_ifs <;> [omega; rfl]
    have hrew2 : (∑ j ∈ Finset.range N, if j₁ ≤ j then
          (if 2 * i₂ + (j - j₁) ≤ L₂ then
            (a i₁ j₁).toReal * (b i₂ (j - j₁)).toReal * (C ^ (i₁ + i₂) * p ^ j) else 0)
        else 0) =
      ∑ j ∈ Finset.range N, if j₁ ≤ j then
          (if 2 * i₂ + (j - j₁) ≤ L₂ then
            (a i₁ j₁).toReal * (b i₂ (j - j₁)).toReal * (C ^ (i₁ + i₂) * p ^ (j₁ + (j - j₁)))
          else 0)
        else 0 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j₁ ≤ j
      · simp only [hj, ↓reduceIte, Nat.add_sub_of_le hj]
      · simp [hj]
    rw [hrew2, hinner]
    refine Finset.sum_congr rfl fun j₂ _ => by simp [h1ok]
  · simp [h1ok]

end WeightedPolyZSqrt2

/-! ## C. Physical-Cone Pullback (`C = 2 w p²`, Bernstein in `w` × Shifted in `p ≥ p₀`) -/

section PhysicalConeCert

/-- Scaled 1D `ℤ[√2]` power-to-Bernstein entry `C(d, r) · power1ToBern1 d c r`. -/
def power1ToBern1ZSqrt2 (d : ℕ) (c : ℕ → ZSqrt2) (r : ℕ) : ZSqrt2 :=
  sumRangeZSqrt2 (r + 1) fun k => ZSqrt2.smulInt ((d - k).choose (r - k) : ℤ) (c k)

theorem power1ToBern1ZSqrt2_toReal (d : ℕ) (c : ℕ → ZSqrt2) (r : Fin (d + 1)) :
    (power1ToBern1ZSqrt2 d c r.1).toReal =
      (d.choose r.1 : ℝ) * power1ToBern1 d (fun k => (c k.1).toReal) r := by
  unfold power1ToBern1ZSqrt2 power1ToBern1
  rw [sumRangeZSqrt2_toReal, Finset.mul_sum]
  dsimp only
  rw [Fin.sum_univ_eq_sum_range (fun k =>
    (d.choose r.1 : ℝ) *
      (if k ≤ r.1 then ((r.1.choose k : ℝ) / (d.choose k : ℝ)) * (c k).toReal else 0))]
  have hsub : Finset.range (r.1 + 1) ⊆ Finset.range (d + 1) :=
    Finset.range_mono (Nat.succ_le_succ (Nat.lt_succ_iff.mp r.2))
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Finset.mem_range] at hk
    have hkr : k ≤ r.1 := by omega
    have hkd : k ≤ d := le_trans hkr (Nat.lt_succ_iff.mp r.2)
    have hdk_pos : (0 : ℝ) < (d.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkd
    have hch : (d.choose r.1 : ℝ) * (r.1.choose k : ℝ) =
        (d.choose k : ℝ) * ((d - k).choose (r.1 - k) : ℝ) := by
      exact_mod_cast Nat.choose_mul (n := d) hkr
    simp only [hkr, ↓reduceIte, ZSqrt2.toReal_smulInt]
    push_cast
    field_simp [hdk_pos.ne']
    linear_combination -(c k).toReal * hch
  · intro k _ hk
    simp only [Finset.mem_range] at hk
    split_ifs <;> [omega; simp]

theorem sum_power1ZSqrt2_eq_bern1 (d : ℕ) (c : ℕ → ZSqrt2) (u : ℝ) :
    ∑ k : Fin (d + 1), (c k.1).toReal * u ^ k.1 =
      ∑ r : Fin (d + 1),
        (power1ToBern1ZSqrt2 d c r.1).toReal * (u ^ r.1 * (1 - u) ^ (d - r.1)) := by
  rw [sum_power1_eq_bern1 d (fun k => (c k.1).toReal) u]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [power1ToBern1ZSqrt2_toReal, bern1L]
  ring

/-- Power-basis coefficient of `u^k q^s` in
`Dw^{L/2} Dp^L · evalWeightedPolyZSqrt2 L a (2 w p²) p` with
`w = (wLoN + (wHiN - wLoN) u) / Dw` and `p = p0N / Dp + q`. -/
def conePowerZSqrt2 (L : ℕ) (a : ℕ → ℕ → ZSqrt2) (wLoN wHiN p0N : ℤ) (Dw Dp : ℕ)
    (k s : ℕ) : ZSqrt2 :=
  let dC := L / 2
  let dw := wHiN - wLoN
  sumRangeZSqrt2 (dC + 1) fun i =>
    if k ≤ i then
      let ci : ℤ := (2 : ℤ) ^ i * (Dw : ℤ) ^ (dC - i) *
        (i.choose k : ℤ) * wLoN ^ (i - k) * dw ^ k
      sumRangeZSqrt2 (L + 1) fun j =>
        let m := 2 * i + j
        if m ≤ L ∧ s ≤ m then
          let cj : ℤ := (Dp : ℤ) ^ (L - m + s) * (m.choose s : ℤ) * p0N ^ (m - s)
          ZSqrt2.smulInt (ci * cj) (a i j)
        else ZSqrt2.zero
    else ZSqrt2.zero

/-- Bernstein-in-`u` × shifted-in-`q` coefficient `(r, s)` on a cone slice in pure `ℤ[√2]`. -/
def coneBernShiftZSqrt2 (L : ℕ) (a : ℕ → ℕ → ZSqrt2) (wLoN wHiN p0N : ℤ) (Dw Dp : ℕ)
    (r s : ℕ) : ZSqrt2 :=
  power1ToBern1ZSqrt2 (L / 2) (fun k => conePowerZSqrt2 L a wLoN wHiN p0N Dw Dp k s) r

/-- Memoized 3-pass grid of `coneBernShiftZSqrt2` values (`agrid → qgrid → pgrid → bgrid`)
for kernel-fast `by decide`, evaluating each polynomial coefficient `a i j` once. -/
def coneBernShiftGridZSqrt2 (L : ℕ) (a : ℕ → ℕ → ZSqrt2) (wLoN wHiN p0N : ℤ) (Dw Dp : ℕ) :
    List (List ZSqrt2) :=
  let dC := L / 2
  let dw := wHiN - wLoN
  let agrid := (List.range (dC + 1)).map fun i =>
    (List.range (L + 1)).map fun j => a i j
  let qgrid := (List.range (dC + 1)).map fun i =>
    let arow := agrid.getD i []
    (List.range (L + 1)).map fun s =>
      sumRangeZSqrt2 (L + 1) fun j =>
        let m := 2 * i + j
        if m ≤ L ∧ s ≤ m then
          let cj : ℤ := (Dp : ℤ) ^ (L - m + s) * (m.choose s : ℤ) * p0N ^ (m - s)
          ZSqrt2.smulInt cj (arow.getD j ZSqrt2.zero)
        else ZSqrt2.zero
  let pgrid := (List.range (dC + 1)).map fun k =>
    (List.range (L + 1)).map fun s =>
      sumRangeZSqrt2 (dC + 1) fun i =>
        if k ≤ i then
          let ci : ℤ := (2 : ℤ) ^ i * (Dw : ℤ) ^ (dC - i) *
            (i.choose k : ℤ) * wLoN ^ (i - k) * dw ^ k
          ZSqrt2.smulInt ci ((qgrid.getD i []).getD s ZSqrt2.zero)
        else ZSqrt2.zero
  (List.range (dC + 1)).map fun r =>
    (List.range (L + 1)).map fun s =>
      sumRangeZSqrt2 (r + 1) fun k =>
        ZSqrt2.smulInt ((dC - k).choose (r - k) : ℤ) ((pgrid.getD k []).getD s ZSqrt2.zero)

/-- Kernel-decidable nonnegativity check on one cone slice
`w ∈ [wLoN/Dw, wHiN/Dw]`, `p ≥ p0N/Dp`. -/
def allNonnegConeSliceZSqrt2 (L : ℕ) (a : ℕ → ℕ → ZSqrt2) (wLoN wHiN p0N : ℤ)
    (Dw Dp : ℕ) : Bool :=
  (coneBernShiftGridZSqrt2 L a wLoN wHiN p0N Dw Dp).all fun row =>
    row.all fun z => z.isNonneg

private theorem getD_map_range_cone {α : Type*} (d : α) (n : ℕ) (f : ℕ → α) (k : ℕ) (hk : k < n) :
    ((List.range n).map f).getD k d = f k := by
  have hlen : k < ((List.range n).map f).length := by simp [hk]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen]

private theorem sumRangeZSqrt2_congr {n : ℕ} {f g : ℕ → ZSqrt2}
    (h : ∀ k < n, f k = g k) : sumRangeZSqrt2 n f = sumRangeZSqrt2 n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumRangeZSqrt2]
    rw [ih (fun j hj => h j (Nat.lt_succ_of_lt hj)), h k (Nat.lt_succ_self k)]

private theorem smulInt_zero_cone (c : ℤ) : ZSqrt2.smulInt c ZSqrt2.zero = ZSqrt2.zero := by
  simp [ZSqrt2.smulInt, ZSqrt2.zero]

private theorem smulInt_add_cone (c : ℤ) (x y : ZSqrt2) :
    ZSqrt2.smulInt c (ZSqrt2.add x y) = ZSqrt2.add (ZSqrt2.smulInt c x) (ZSqrt2.smulInt c y) := by
  simp [ZSqrt2.smulInt, ZSqrt2.add, mul_add]

private theorem smulInt_smulInt_cone (c₁ c₂ : ℤ) (z : ZSqrt2) :
    ZSqrt2.smulInt c₁ (ZSqrt2.smulInt c₂ z) = ZSqrt2.smulInt (c₁ * c₂) z := by
  simp [ZSqrt2.smulInt, mul_assoc]

private theorem smulInt_sumRangeZSqrt2 (c : ℤ) (n : ℕ) (f : ℕ → ZSqrt2) :
    ZSqrt2.smulInt c (sumRangeZSqrt2 n f) = sumRangeZSqrt2 n (fun k => ZSqrt2.smulInt c (f k)) := by
  induction n with
  | zero => exact smulInt_zero_cone c
  | succ k ih =>
    simp only [sumRangeZSqrt2]
    rw [smulInt_add_cone, ih]

theorem coneBernShiftGridZSqrt2_getD (L : ℕ) (a : ℕ → ℕ → ZSqrt2) (wLoN wHiN p0N : ℤ)
    (Dw Dp : ℕ) (r s : ℕ) (hr : r ≤ L / 2) (hs : s ≤ L) :
    ((coneBernShiftGridZSqrt2 L a wLoN wHiN p0N Dw Dp).getD r []).getD s ZSqrt2.zero =
      coneBernShiftZSqrt2 L a wLoN wHiN p0N Dw Dp r s := by
  unfold coneBernShiftGridZSqrt2
  dsimp only
  rw [getD_map_range_cone _ (L / 2 + 1) _ r (by omega),
    getD_map_range_cone _ (L + 1) _ s (by omega)]
  unfold coneBernShiftZSqrt2 power1ToBern1ZSqrt2
  refine sumRangeZSqrt2_congr fun k hk => ?_
  have hk' : k < L / 2 + 1 := by omega
  rw [getD_map_range_cone _ (L / 2 + 1) _ k hk',
    getD_map_range_cone _ (L + 1) _ s (by omega)]
  congr 1
  unfold conePowerZSqrt2
  dsimp only
  refine sumRangeZSqrt2_congr fun i hi => ?_
  split_ifs with hki
  · rw [getD_map_range_cone _ (L / 2 + 1) _ i hi,
      getD_map_range_cone _ (L + 1) _ s (by omega),
      smulInt_sumRangeZSqrt2]
    refine sumRangeZSqrt2_congr fun j hj => ?_
    split_ifs
    · rw [getD_map_range_cone _ (L / 2 + 1) _ i hi,
        getD_map_range_cone _ (L + 1) _ j hj,
        smulInt_smulInt_cone]
    · exact smulInt_zero_cone _
  · rfl

theorem allNonnegConeSliceZSqrt2_spec {L : ℕ} {a : ℕ → ℕ → ZSqrt2} {wLoN wHiN p0N : ℤ}
    {Dw Dp : ℕ} (h : allNonnegConeSliceZSqrt2 L a wLoN wHiN p0N Dw Dp = true)
    (r : Fin (L / 2 + 1)) (s : Fin (L + 1)) :
    (coneBernShiftZSqrt2 L a wLoN wHiN p0N Dw Dp r.1 s.1).isNonneg = true := by
  have hgrid := List.all_eq_true.mp h
  have hr : r.1 < (coneBernShiftGridZSqrt2 L a wLoN wHiN p0N Dw Dp).length := by
    simp [coneBernShiftGridZSqrt2, r.2]
  have hrow := List.all_eq_true.mp (hgrid _ (List.getElem_mem hr))
  have hs : s.1 < ((coneBernShiftGridZSqrt2 L a wLoN wHiN p0N Dw Dp)[r.1]'hr).length := by
    simp [coneBernShiftGridZSqrt2, s.2]
  have hval := hrow _ (List.getElem_mem hs)
  have heq : ((coneBernShiftGridZSqrt2 L a wLoN wHiN p0N Dw Dp)[r.1]'hr)[s.1]'hs =
      coneBernShiftZSqrt2 L a wLoN wHiN p0N Dw Dp r.1 s.1 := by
    rw [← coneBernShiftGridZSqrt2_getD L a wLoN wHiN p0N Dw Dp r.1 s.1
      (Nat.lt_succ_iff.mp r.2) (Nat.lt_succ_iff.mp s.2)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr, List.getElem?_eq_getElem hs]
  rwa [← heq]

private theorem conePowerZSqrt2_eval (L : ℕ) (a : ℕ → ℕ → ZSqrt2) (wLoN wHiN p0N : ℤ)
    (Dw Dp : ℕ) (hDw : (Dw : ℝ) ≠ 0) (hDp : (Dp : ℝ) ≠ 0) (u q : ℝ) :
    let dC := L / 2
    let w : ℝ := ((wLoN : ℝ) + ((wHiN - wLoN : ℤ) : ℝ) * u) / (Dw : ℝ)
    let p : ℝ := (p0N : ℝ) / (Dp : ℝ) + q
    (Dw : ℝ) ^ dC * (Dp : ℝ) ^ L * evalWeightedPolyZSqrt2 L a (2 * w * p ^ 2) p =
      ∑ k : Fin (dC + 1), ∑ s : Fin (L + 1),
        (conePowerZSqrt2 L a wLoN wHiN p0N Dw Dp k.1 s.1).toReal * (u ^ k.1 * q ^ s.1) := by
  intro dC w p
  have hterm : ∀ i : Fin (dC + 1), ∀ j : Fin (L + 1),
      (Dw : ℝ) ^ dC * (Dp : ℝ) ^ L *
        (if 2 * i.1 + j.1 ≤ L then (a i.1 j.1).toReal * ((2 * w * p ^ 2) ^ i.1 * p ^ j.1)
          else 0) =
      ∑ k : Fin (dC + 1), ∑ s : Fin (L + 1),
        (if k.1 ≤ i.1 then
          if 2 * i.1 + j.1 ≤ L ∧ s.1 ≤ 2 * i.1 + j.1 then
            (((2 : ℤ) ^ i.1 * (Dw : ℤ) ^ (dC - i.1) * (i.1.choose k.1 : ℤ) *
              wLoN ^ (i.1 - k.1) * (wHiN - wLoN) ^ k.1 *
              ((Dp : ℤ) ^ (L - (2 * i.1 + j.1) + s.1) * ((2 * i.1 + j.1).choose s.1 : ℤ) *
                p0N ^ (2 * i.1 + j.1 - s.1)) : ℤ) : ℝ) * (a i.1 j.1).toReal * (u ^ k.1 * q ^ s.1)
          else 0
        else 0) := by
    intro i j
    set m := 2 * i.1 + j.1
    by_cases hm : m ≤ L
    · simp only [hm, ↓reduceIte, true_and]
      have hi_le : i.1 ≤ dC := Nat.lt_succ_iff.mp i.2
      have hCpow : (Dw : ℝ) ^ dC * (2 * w * p ^ 2) ^ i.1 * p ^ j.1 =
          (2 : ℝ) ^ i.1 * (Dw : ℝ) ^ (dC - i.1) *
            (((wHiN - wLoN : ℤ) : ℝ) * u + (wLoN : ℝ)) ^ i.1 * p ^ m := by
        have hw : (2 * w * p ^ 2) ^ i.1 * p ^ j.1 =
            (2 : ℝ) ^ i.1 * w ^ i.1 * p ^ m := by
          rw [mul_pow, mul_pow, ← pow_mul, mul_assoc, mul_assoc, ← pow_add,
            show 2 * i.1 + j.1 = m from rfl]
          ring
        rw [mul_assoc, hw]
        have hDwsplit : (Dw : ℝ) ^ dC = (Dw : ℝ) ^ (dC - i.1) * (Dw : ℝ) ^ i.1 := by
          rw [← pow_add, Nat.sub_add_cancel hi_le]
        have hDwne : (Dw : ℝ) ^ i.1 ≠ 0 := pow_ne_zero _ hDw
        have hw' : w = (((wHiN - wLoN : ℤ) : ℝ) * u + (wLoN : ℝ)) / (Dw : ℝ) := by
          dsimp only [w]; ring
        rw [hDwsplit, hw', div_pow]
        field_simp [hDwne]
      have hPpow : (Dp : ℝ) ^ L * p ^ m =
          (Dp : ℝ) ^ (L - m) * ((Dp : ℝ) * q + (p0N : ℝ)) ^ m := by
        have hDpsplit : (Dp : ℝ) ^ L = (Dp : ℝ) ^ (L - m) * (Dp : ℝ) ^ m := by
          rw [← pow_add, Nat.sub_add_cancel hm]
        have hDpne : (Dp : ℝ) ^ m ≠ 0 := pow_ne_zero _ hDp
        have hp' : p = ((Dp : ℝ) * q + (p0N : ℝ)) / (Dp : ℝ) := by
          dsimp only [p]; field_simp [hDp]; ring
        rw [hDpsplit, hp', div_pow]
        field_simp [hDpne]
      have hLHS : (Dw : ℝ) ^ dC * (Dp : ℝ) ^ L *
            ((a i.1 j.1).toReal * ((2 * w * p ^ 2) ^ i.1 * p ^ j.1)) =
          ((2 : ℝ) ^ i.1 * (Dw : ℝ) ^ (dC - i.1) *
            (((wHiN - wLoN : ℤ) : ℝ) * u + (wLoN : ℝ)) ^ i.1) *
          ((Dp : ℝ) ^ (L - m) * ((Dp : ℝ) * q + (p0N : ℝ)) ^ m) * (a i.1 j.1).toReal := by
        have h1 := hCpow
        have h2 := hPpow
        linear_combination (Dp : ℝ) ^ L * (a i.1 j.1).toReal * h1 +
          (2 : ℝ) ^ i.1 * (Dw : ℝ) ^ (dC - i.1) *
            (((wHiN - wLoN : ℤ) : ℝ) * u + (wLoN : ℝ)) ^ i.1 * (a i.1 j.1).toReal * h2
      have hsumU : (((wHiN - wLoN : ℤ) : ℝ) * u + (wLoN : ℝ)) ^ i.1 =
          ∑ k : Fin (dC + 1), if k.1 ≤ i.1 then
            (i.1.choose k.1 : ℝ) * (wLoN : ℝ) ^ (i.1 - k.1) *
              ((wHiN - wLoN : ℤ) : ℝ) ^ k.1 * u ^ k.1 else 0 := by
        rw [add_pow, Fin.sum_univ_eq_sum_range (fun k => if k ≤ i.1 then
          (i.1.choose k : ℝ) * (wLoN : ℝ) ^ (i.1 - k) *
            ((wHiN - wLoN : ℤ) : ℝ) ^ k * u ^ k else 0)]
        have hsub : Finset.range (i.1 + 1) ⊆ Finset.range (dC + 1) :=
          Finset.range_mono (Nat.succ_le_succ hi_le)
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun k hk => ?_
          simp only [Finset.mem_range] at hk
          have hki : k ≤ i.1 := by omega
          simp only [hki, ↓reduceIte, mul_pow]; ring
        · intro k _ hk; simp only [Finset.mem_range] at hk
          split_ifs <;> [omega; rfl]
      have hsumQ : ((Dp : ℝ) * q + (p0N : ℝ)) ^ m =
          ∑ s : Fin (L + 1), if s.1 ≤ m then
            (Dp : ℝ) ^ s.1 * (m.choose s.1 : ℝ) * (p0N : ℝ) ^ (m - s.1) * q ^ s.1 else 0 := by
        rw [add_pow, Fin.sum_univ_eq_sum_range (fun s => if s ≤ m then
          (Dp : ℝ) ^ s * (m.choose s : ℝ) * (p0N : ℝ) ^ (m - s) * q ^ s else 0)]
        have hsub : Finset.range (m + 1) ⊆ Finset.range (L + 1) :=
          Finset.range_mono (Nat.succ_le_succ hm)
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun s hs => ?_
          simp only [Finset.mem_range] at hs
          have hsm : s ≤ m := by omega
          simp only [hsm, ↓reduceIte, mul_pow]; ring
        · intro s _ hs; simp only [Finset.mem_range] at hs
          split_ifs <;> [omega; rfl]
      rw [hLHS, hsumU, hsumQ]
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases hk : k.1 ≤ i.1
      · by_cases hs : s.1 ≤ m
        · simp only [hk, hs, ↓reduceIte]
          push_cast
          rw [pow_add]
          ring
        · simp [hk, hs]
      · simp [hk]
    · simp [hm]
  unfold evalWeightedPolyZSqrt2
  rw [Finset.mul_sum]
  conv_lhs => arg 2; ext i; rw [Finset.mul_sum]
  simp_rw [hterm]
  conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext k; arg 2; ext i; rw [Finset.sum_comm]
  conv_lhs => arg 2; ext k; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun s _ => ?_
  unfold conePowerZSqrt2
  dsimp only
  rw [sumRangeZSqrt2_toReal, Finset.sum_mul]
  rw [Fin.sum_univ_eq_sum_range (fun i => ∑ j : Fin (L + 1),
    if k.1 ≤ i then
      if 2 * i + j.1 ≤ L ∧ s.1 ≤ 2 * i + j.1 then
        (((2 : ℤ) ^ i * (Dw : ℤ) ^ (dC - i) * (i.choose k.1 : ℤ) *
          wLoN ^ (i - k.1) * (wHiN - wLoN) ^ k.1 *
          ((Dp : ℤ) ^ (L - (2 * i + j.1) + s.1) * ((2 * i + j.1).choose s.1 : ℤ) *
            p0N ^ (2 * i + j.1 - s.1)) : ℤ) : ℝ) * (a i j.1).toReal * (u ^ k.1 * q ^ s.1)
      else 0
    else 0)]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hki : k.1 ≤ i
  · simp only [hki, ↓reduceIte, sumRangeZSqrt2_toReal, Finset.sum_mul]
    rw [Fin.sum_univ_eq_sum_range (fun j =>
      if 2 * i + j ≤ L ∧ s.1 ≤ 2 * i + j then
        (((2 : ℤ) ^ i * (Dw : ℤ) ^ (dC - i) * (i.choose k.1 : ℤ) *
          wLoN ^ (i - k.1) * (wHiN - wLoN) ^ k.1 *
          ((Dp : ℤ) ^ (L - (2 * i + j) + s.1) * ((2 * i + j).choose s.1 : ℤ) *
            p0N ^ (2 * i + j - s.1)) : ℤ) : ℝ) * (a i j).toReal * (u ^ k.1 * q ^ s.1)
      else 0)]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp [ZSqrt2.toReal_smulInt, dC]
  · simp [hki]

/-- **Kernel-fast physical-cone slice positivity (`by decide`):**
certifies `0 ≤ evalWeightedPolyZSqrt2 L a C p` for all `p ≥ p0N/Dp` and
`2 (wLoN/Dw) p² ≤ C ≤ 2 (wHiN/Dw) p²`. -/
theorem evalWeightedPolyZSqrt2_nonneg_on_cone_slice {L : ℕ} (a : ℕ → ℕ → ZSqrt2)
    (wLoN wHiN p0N : ℤ) (Dw Dp : ℕ) (hDw : 0 < Dw) (hDp : 0 < Dp) (hw : wLoN < wHiN)
    (h : allNonnegConeSliceZSqrt2 L a wLoN wHiN p0N Dw Dp = true)
    {C p : ℝ} (hp : (p0N : ℝ) / (Dp : ℝ) ≤ p) (hp_pos : 0 < p)
    (hC0 : 2 * ((wLoN : ℝ) / (Dw : ℝ)) * p ^ 2 ≤ C)
    (hC1 : C ≤ 2 * ((wHiN : ℝ) / (Dw : ℝ)) * p ^ 2) :
    0 ≤ evalWeightedPolyZSqrt2 L a C p := by
  have hDw_pos : (0 : ℝ) < (Dw : ℝ) := by exact_mod_cast hDw
  have hDp_pos : (0 : ℝ) < (Dp : ℝ) := by exact_mod_cast hDp
  have hdw_pos : (0 : ℝ) < ((wHiN - wLoN : ℤ) : ℝ) := by
    have : (wLoN : ℝ) < (wHiN : ℝ) := by exact_mod_cast hw
    push_cast; linarith
  have hscale_pos : (0 : ℝ) < (Dw : ℝ) ^ (L / 2) * (Dp : ℝ) ^ L :=
    mul_pos (pow_pos hDw_pos _) (pow_pos hDp_pos _)
  set q : ℝ := p - (p0N : ℝ) / (Dp : ℝ)
  have hq : 0 ≤ q := by dsimp only [q]; linarith
  set u : ℝ := (C * (Dw : ℝ) / (2 * p ^ 2) - (wLoN : ℝ)) / ((wHiN - wLoN : ℤ) : ℝ)
  have h2p2 : 0 < 2 * p ^ 2 := by positivity
  have hu0 : 0 ≤ u := by
    refine div_nonneg ?_ hdw_pos.le
    have : (wLoN : ℝ) * (2 * p ^ 2) ≤ C * (Dw : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right hC0 hDw_pos.le
      have h2 : 2 * ((wLoN : ℝ) / (Dw : ℝ)) * p ^ 2 * (Dw : ℝ) = (wLoN : ℝ) * (2 * p ^ 2) := by
        field_simp [hDw_pos.ne']
      linarith
    have hdiv : (wLoN : ℝ) ≤ C * (Dw : ℝ) / (2 * p ^ 2) := (le_div_iff₀ h2p2).mpr this
    linarith
  have hu1 : u ≤ 1 := by
    refine (div_le_one hdw_pos).mpr ?_
    have : C * (Dw : ℝ) ≤ (wHiN : ℝ) * (2 * p ^ 2) := by
      have h1 := mul_le_mul_of_nonneg_right hC1 hDw_pos.le
      have h2 : 2 * ((wHiN : ℝ) / (Dw : ℝ)) * p ^ 2 * (Dw : ℝ) = (wHiN : ℝ) * (2 * p ^ 2) := by
        field_simp [hDw_pos.ne']
      linarith
    have hdiv : C * (Dw : ℝ) / (2 * p ^ 2) ≤ (wHiN : ℝ) := (div_le_iff₀ h2p2).mpr this
    push_cast; linarith
  have hp_eq : (p0N : ℝ) / (Dp : ℝ) + q = p := by dsimp only [q]; ring
  have hC_eq : 2 * (((wLoN : ℝ) + ((wHiN - wLoN : ℤ) : ℝ) * u) / (Dw : ℝ)) * p ^ 2 = C := by
    dsimp only [u]
    field_simp [hdw_pos.ne', hDw_pos.ne', h2p2.ne']
    ring
  have hscaled := conePowerZSqrt2_eval L a wLoN wHiN p0N Dw Dp hDw_pos.ne' hDp_pos.ne' u q
  dsimp only at hscaled
  rw [hp_eq, hC_eq] at hscaled
  have hnn : 0 ≤ (Dw : ℝ) ^ (L / 2) * (Dp : ℝ) ^ L * evalWeightedPolyZSqrt2 L a C p := by
    rw [hscaled, Finset.sum_comm]
    refine Finset.sum_nonneg fun s _ => ?_
    have hpull : (∑ k : Fin (L / 2 + 1),
        (conePowerZSqrt2 L a wLoN wHiN p0N Dw Dp k.1 s.1).toReal * (u ^ k.1 * q ^ s.1)) =
      (∑ k : Fin (L / 2 + 1),
        (conePowerZSqrt2 L a wLoN wHiN p0N Dw Dp k.1 s.1).toReal * u ^ k.1) * q ^ s.1 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hpull, sum_power1ZSqrt2_eq_bern1 (L / 2)
      (fun k => conePowerZSqrt2 L a wLoN wHiN p0N Dw Dp k s.1) u]
    refine mul_nonneg (Finset.sum_nonneg fun r _ => ?_) (pow_nonneg hq s.1)
    have hok := allNonnegConeSliceZSqrt2_spec h r s
    exact mul_nonneg (ZSqrt2.toReal_nonneg_of_isNonneg hok)
      (mul_nonneg (pow_nonneg hu0 r.1) (pow_nonneg (by linarith) _))
  exact nonneg_of_mul_nonneg_right hnn hscale_pos

/-- Kernel-decidable partitioned cone check across an ascending grid `w₀ < w₁ < … < wₘ`
(requires at least two grid points). -/
def allNonnegConePartitionZSqrt2 (L : ℕ) (a : ℕ → ℕ → ZSqrt2) (p0N : ℤ) (Dw Dp : ℕ) :
    List ℤ → Bool
  | [] => false
  | [_] => false
  | [w0, w1] => decide (w0 < w1) && allNonnegConeSliceZSqrt2 L a w0 w1 p0N Dw Dp
  | w0 :: w1 :: w2 :: rest =>
      decide (w0 < w1) &&
      allNonnegConeSliceZSqrt2 L a w0 w1 p0N Dw Dp &&
      allNonnegConePartitionZSqrt2 L a p0N Dw Dp (w1 :: w2 :: rest)

private theorem evalWeightedPolyZSqrt2_nonneg_on_cone_partition_aux {L : ℕ}
    (a : ℕ → ℕ → ZSqrt2) (p0N : ℤ) (Dw Dp : ℕ) (hDw : 0 < Dw) (hDp : 0 < Dp)
    {C p : ℝ} (hp : (p0N : ℝ) / (Dp : ℝ) ≤ p) (hp_pos : 0 < p) :
    ∀ (rest : List ℤ) (w0 w1 : ℤ),
      allNonnegConePartitionZSqrt2 L a p0N Dw Dp (w0 :: w1 :: rest) = true →
      2 * ((w0 : ℝ) / (Dw : ℝ)) * p ^ 2 ≤ C →
      C ≤ 2 * (((w0 :: w1 :: rest).getLast (List.cons_ne_nil _ _) : ℝ) / (Dw : ℝ)) * p ^ 2 →
      0 ≤ evalWeightedPolyZSqrt2 L a C p := by
  intro rest
  induction rest with
  | nil =>
    intro w0 w1 h h0 h1
    simp only [allNonnegConePartitionZSqrt2, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [List.getLast_cons_cons, List.getLast_singleton] at h1
    exact evalWeightedPolyZSqrt2_nonneg_on_cone_slice a w0 w1 p0N Dw Dp hDw hDp h.1 h.2
      hp hp_pos h0 h1
  | cons w2 tail ih =>
    intro w0 w1 h h0 h1
    simp only [allNonnegConePartitionZSqrt2, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases hmid : C ≤ 2 * ((w1 : ℝ) / (Dw : ℝ)) * p ^ 2
    · exact evalWeightedPolyZSqrt2_nonneg_on_cone_slice a w0 w1 p0N Dw Dp hDw hDp h.1.1 h.1.2
        hp hp_pos h0 hmid
    · push Not at hmid
      have hlast : (w0 :: w1 :: w2 :: tail).getLast (List.cons_ne_nil _ _) =
          (w1 :: w2 :: tail).getLast (List.cons_ne_nil _ _) := by
        simp
      rw [hlast] at h1
      exact ih w1 w2 h.2 hmid.le h1

/-- **Kernel-fast partitioned physical-cone positivity (`by decide`):**
given any ascending grid `ws = [wStart, …, wEnd]` (`wStart / Dw` to `wEnd / Dw`), checking
`allNonnegConePartitionZSqrt2` proves `0 ≤ evalWeightedPolyZSqrt2 L a C p` on the entire cone
`p ≥ p0N/Dp`, `2 (wStart/Dw) p² ≤ C ≤ 2 (wEnd/Dw) p²`. -/
theorem evalWeightedPolyZSqrt2_nonneg_on_cone {L : ℕ} (a : ℕ → ℕ → ZSqrt2)
    (wStart wEnd p0N : ℤ) (Dw Dp : ℕ) (ws : List ℤ)
    (hDw : 0 < Dw) (hDp : 0 < Dp)
    (hhead : ws.head? = some wStart) (hlast : ws.getLast? = some wEnd)
    (h : allNonnegConePartitionZSqrt2 L a p0N Dw Dp ws = true)
    {C p : ℝ} (hp : (p0N : ℝ) / (Dp : ℝ) ≤ p) (hp_pos : 0 < p)
    (hC0 : 2 * ((wStart : ℝ) / (Dw : ℝ)) * p ^ 2 ≤ C)
    (hC1 : C ≤ 2 * ((wEnd : ℝ) / (Dw : ℝ)) * p ^ 2) :
    0 ≤ evalWeightedPolyZSqrt2 L a C p := by
  match ws with
  | [] => simp [allNonnegConePartitionZSqrt2] at h
  | [_] => simp [allNonnegConePartitionZSqrt2] at h
  | w0 :: w1 :: rest =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)] at hlast
    simp only [Option.some.injEq] at hlast
    rw [← hlast] at hC1
    exact evalWeightedPolyZSqrt2_nonneg_on_cone_partition_aux a p0N Dw Dp hDw hDp hp hp_pos
      rest w0 w1 h hC0 hC1

/-- Exact `2 × 2` determinant `m₁₁ m₂₂ - m₁₂²` as a weighted-degree-`2 L` polynomial in `ℤ[√2]`. -/
def weightedDetZSqrt2 (L : ℕ) (m11 m12 m22 : ℕ → ℕ → ZSqrt2) : ℕ → ℕ → ZSqrt2 :=
  weightedPolySubZSqrt2 (weightedPolyMulZSqrt2 L L m11 m22) (weightedPolyMulZSqrt2 L L m12 m12)

/-- Combined kernel-decidable `2 × 2` PSD check on a partitioned cone (`m₁₁ ≥ 0`, `m₂₂ ≥ 0`,
and `det = m₁₁ m₂₂ - m₁₂² ≥ 0`). -/
def allPsdConePartitionZSqrt2 (L : ℕ) (m11 m12 m22 : ℕ → ℕ → ZSqrt2) (p0N : ℤ)
    (Dw Dp : ℕ) (ws : List ℤ) : Bool :=
  allNonnegConePartitionZSqrt2 L m11 p0N Dw Dp ws &&
  allNonnegConePartitionZSqrt2 L m22 p0N Dw Dp ws &&
  allNonnegConePartitionZSqrt2 (L + L) (weightedDetZSqrt2 L m11 m12 m22) p0N Dw Dp ws

/-- **Automatic kernel-fast `2 × 2` PSD physical-cone criterion (`by decide`, zero manual
determinant identity):** proves `x² m₁₁(C,p) + 2xy m₁₂(C,p) + y² m₂₂(C,p) ≥ 0` on the entire
cone `p ≥ p0N/Dp`, `2 (wStart/Dw) p² ≤ C ≤ 2 (wEnd/Dw) p²`. -/
theorem quadForm_nonneg_on_cone {L : ℕ} (m11 m12 m22 : ℕ → ℕ → ZSqrt2)
    (wStart wEnd p0N : ℤ) (Dw Dp : ℕ) (ws : List ℤ)
    (hDw : 0 < Dw) (hDp : 0 < Dp)
    (hhead : ws.head? = some wStart) (hlast : ws.getLast? = some wEnd)
    (h : allPsdConePartitionZSqrt2 L m11 m12 m22 p0N Dw Dp ws = true)
    {C p : ℝ} (hp : (p0N : ℝ) / (Dp : ℝ) ≤ p) (hp_pos : 0 < p)
    (hC0 : 2 * ((wStart : ℝ) / (Dw : ℝ)) * p ^ 2 ≤ C)
    (hC1 : C ≤ 2 * ((wEnd : ℝ) / (Dw : ℝ)) * p ^ 2) (x y : ℝ) :
    0 ≤ x ^ 2 * evalWeightedPolyZSqrt2 L m11 C p + 2 * x * y * evalWeightedPolyZSqrt2 L m12 C p +
      y ^ 2 * evalWeightedPolyZSqrt2 L m22 C p := by
  simp only [allPsdConePartitionZSqrt2, Bool.and_eq_true] at h
  have hm11 := evalWeightedPolyZSqrt2_nonneg_on_cone m11 wStart wEnd p0N Dw Dp ws hDw hDp
    hhead hlast h.1.1 hp hp_pos hC0 hC1
  have hm22 := evalWeightedPolyZSqrt2_nonneg_on_cone m22 wStart wEnd p0N Dw Dp ws hDw hDp
    hhead hlast h.1.2 hp hp_pos hC0 hC1
  have hdet := evalWeightedPolyZSqrt2_nonneg_on_cone (weightedDetZSqrt2 L m11 m12 m22)
    wStart wEnd p0N Dw Dp ws hDw hDp hhead hlast h.2 hp hp_pos hC0 hC1
  unfold weightedDetZSqrt2 at hdet
  rw [evalWeightedPolyZSqrt2_sub, evalWeightedPolyZSqrt2_mul, evalWeightedPolyZSqrt2_mul] at hdet
  have hdt : (evalWeightedPolyZSqrt2 L m12 C p) ^ 2 ≤
      evalWeightedPolyZSqrt2 L m11 C p * evalWeightedPolyZSqrt2 L m22 C p := by nlinarith
  have hq := quadForm_nonneg_of_psd hm11 hm22 hdt x y
  linarith

end PhysicalConeCert

/-! ## D. 3D CFT Unitarity Cone Bounds & `MixedEvenBlockDataL` / `MixedOddBlockDataL` Links -/

section UnitarityConeLinks

/-- **Exact 3D CFT physical-cone containment:** for every unitary continuum operator `(Δ, ℓ)`
above the Ising scalar gap (`ℓ = 0, Δ ≥ 3` or `ℓ ≥ 1, Δ ≥ ℓ + 1`) and every shift `p ≥ Δ`,
the Casimir invariant lies inside `0 ≤ casimir3d Δ ℓ ≤ 2 p²`. -/
theorem casimir3d_in_physical_cone {Δ p : ℝ} {ℓ : ℕ}
    (hspec : (ℓ = 0 ∧ 3 ≤ Δ) ∨ (1 ≤ ℓ ∧ (ℓ : ℝ) + 1 ≤ Δ)) (hp : Δ ≤ p) :
    0 ≤ casimir3d Δ ℓ ∧ casimir3d Δ ℓ ≤ 2 * p ^ 2 := by
  unfold casimir3d
  rcases hspec with ⟨rfl, hΔ⟩ | ⟨hℓ, hΔ⟩
  · constructor
    · simp; nlinarith
    · simp; nlinarith
  · have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    constructor
    · nlinarith
    · nlinarith

/-- **Extended-cone containment for any nonnegative scalar `ℓ = 0`** (including the isolated `σ, ε`
scalars with `Δ ∈ (1/2, 3)` where `C = Δ(Δ - 3) ∈ [-9/4, 0]`): for every `0 ≤ Δ ≤ p` with
`5 ≤ p`, `2 * (-1 / 16) * p² ≤ casimir3d Δ 0 ≤ 2 * p²`. -/
theorem casimir3d_scalar_in_extended_cone {Δ p : ℝ} (hΔ0 : 0 ≤ Δ) (hΔp : Δ ≤ p) (hp5 : 5 ≤ p) :
    2 * ((-1 : ℝ) / 16) * p ^ 2 ≤ casimir3d Δ 0 ∧ casimir3d Δ 0 ≤ 2 * p ^ 2 := by
  unfold casimir3d
  simp only [Nat.cast_zero, zero_add, zero_mul, add_zero]
  constructor
  · nlinarith [sq_nonneg (Δ - 3 / 2)]
  · nlinarith

/-- **Infinite high-spin and high-dimension positivity (`K = 0`) for `ℤ₂`-even continuum blocks:**
if `evenQuadL` is nonnegative on the physical cone `p ≥ p₀, 0 ≤ C ≤ 2 p²`, then EVERY `ℤ₂`-even
continuum block with `Δ ≥ p₀` (automatically covering all spins `ℓ ≥ p₀` and all large dimensions
`Δ ≥ p₀` simultaneously) satisfies `0 ≤ mixedPairL α (B.vec x y)`. -/
theorem MixedEvenBlockDataL.pair_nonneg_of_cone_K0 {L : ℕ} {hL : Odd L} {ds de Δ p₀ : ℝ} {ℓ : ℕ}
    (B : MixedEvenBlockDataL L hL ds de Δ ℓ) (α : MixedVecL L)
    (hgap : ℓ = 0 → 3 ≤ Δ) (hΔ : p₀ ≤ Δ) (x y : ℝ)
    (hcone : ∀ C p : ℝ, p₀ ≤ p → 0 ≤ C → C ≤ 2 * p ^ 2 →
      0 ≤ evenQuadL hL α ds de C p x y) :
    0 ≤ mixedPairL α (B.vec x y) := by
  have hspec : (ℓ = 0 ∧ 3 ≤ Δ) ∨ (1 ≤ ℓ ∧ (ℓ : ℝ) + 1 ≤ Δ) := by
    rcases B.hunit with ⟨rfl, _⟩ | ⟨hℓ, _, hΔ'⟩
    · exact Or.inl ⟨rfl, hgap rfl⟩
    · exact Or.inr ⟨by omega, hΔ'⟩
  refine B.pair_nonneg_of_trunc α 0 (fun _ hk => by omega) x y (by simp) fun k _ => ?_
  have hk0 : (0 : ℝ) ≤ 2 * (k : ℝ) := by positivity
  have hc := casimir3d_in_physical_cone hspec (by linarith : Δ ≤ Δ + 2 * (k : ℝ))
  exact hcone _ _ (by linarith) hc.1 hc.2

/-- **Infinite high-spin and high-dimension positivity (`K = 0`) for `ℤ₂`-odd continuum blocks:**
if `oddPsiL` is nonnegative for both parities `s = ±1` on `p ≥ p₀, 0 ≤ C ≤ 2 p²`, then EVERY
`ℤ₂`-odd continuum block with `Δ ≥ p₀` satisfies `0 ≤ mixedPairL α B.vec`. -/
theorem MixedOddBlockDataL.pair_nonneg_of_cone_K0 {L : ℕ} {hL : Odd L} {ds de Δ p₀ : ℝ} {ℓ : ℕ}
    (B : MixedOddBlockDataL L hL ds de Δ ℓ) (α : MixedVecL L)
    (hgap : ℓ = 0 → 3 ≤ Δ) (hΔ : p₀ ≤ Δ)
    (hconePos : ∀ C p : ℝ, p₀ ≤ p → 0 ≤ C → C ≤ 2 * p ^ 2 →
      0 ≤ oddPsiL hL α ds de C 1 p)
    (hconeNeg : ∀ C p : ℝ, p₀ ≤ p → 0 ≤ C → C ≤ 2 * p ^ 2 →
      0 ≤ oddPsiL hL α ds de C (-1) p) :
    0 ≤ mixedPairL α B.vec := by
  have hspec : (ℓ = 0 ∧ 3 ≤ Δ) ∨ (1 ≤ ℓ ∧ (ℓ : ℝ) + 1 ≤ Δ) := by
    rcases B.hunit with ⟨rfl, _⟩ | ⟨hℓ, hΔ'⟩
    · exact Or.inl ⟨rfl, hgap rfl⟩
    · exact Or.inr ⟨hℓ, hΔ'.le⟩
  refine B.pair_nonneg_of_trunc α 0 (fun _ hk => by omega) (by simp) fun k _ => ?_
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := by positivity
  have hc := casimir3d_in_physical_cone hspec (by linarith : Δ ≤ Δ + (k : ℝ))
  rcases neg_one_pow_eq_or ℝ (ℓ + k) with hs | hs <;> rw [hs]
  · exact hconePos _ _ (by linarith) hc.1 hc.2
  · exact hconeNeg _ _ (by linarith) hc.1 hc.2

/-- **Automatic radial-tail discharge for finite `(Δ, ℓ)` `ℤ₂`-even continuum blocks:**
combines a finite `K`-term head check with physical-cone positivity at `p₀ ≤ Δ + 2 K`. -/
theorem MixedEvenBlockDataL.pair_nonneg_of_trunc_and_cone {L : ℕ} {hL : Odd L}
    {ds de Δ p₀ : ℝ} {ℓ : ℕ} (B : MixedEvenBlockDataL L hL ds de Δ ℓ) (α : MixedVecL L) (K : ℕ)
    (hgap : ℓ = 0 → 3 ≤ Δ) (hp : EqPivotsSymNe Δ ℓ (2 * K)) (hK : p₀ ≤ Δ + 2 * (K : ℝ)) (x y : ℝ)
    (hhead : 0 ≤ ∑ k ∈ Finset.range K,
      (eqLevelSum Δ ℓ (2 * k) / eqLevelSum Δ ℓ 0) * rhoCoord (1 / 2) ^ (2 * k) *
        evenQuadL hL α ds de (casimir3d Δ ℓ) (Δ + 2 * k) x y)
    (hcone : ∀ C p : ℝ, p₀ ≤ p → 0 ≤ C → C ≤ 2 * p ^ 2 →
      0 ≤ evenQuadL hL α ds de C p x y) :
    0 ≤ mixedPairL α (B.vec x y) := by
  have hspec : (ℓ = 0 ∧ 3 ≤ Δ) ∨ (1 ≤ ℓ ∧ (ℓ : ℝ) + 1 ≤ Δ) := by
    rcases B.hunit with ⟨rfl, _⟩ | ⟨hℓ, _, hΔ'⟩
    · exact Or.inl ⟨rfl, hgap rfl⟩
    · exact Or.inr ⟨by omega, hΔ'⟩
  refine B.pair_nonneg_of_trunc α K hp x y hhead fun k hk => ?_
  have hk' : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ 2 * (k : ℝ) := by positivity
  have hc := casimir3d_in_physical_cone hspec (by linarith : Δ ≤ Δ + 2 * (k : ℝ))
  exact hcone _ _ (by linarith) hc.1 hc.2

/-- **Automatic radial-tail discharge for finite `(Δ, ℓ)` `ℤ₂`-odd continuum blocks:**
combines a finite `K`-term head check with physical-cone positivity at `p₀ ≤ Δ + K`. -/
theorem MixedOddBlockDataL.pair_nonneg_of_trunc_and_cone {L : ℕ} {hL : Odd L}
    {ds de Δ p₀ : ℝ} {ℓ : ℕ} (B : MixedOddBlockDataL L hL ds de Δ ℓ) (α : MixedVecL L) (K : ℕ)
    (hgap : ℓ = 0 → 3 ≤ Δ) (hp : MixPivotsSymNe Δ ℓ K) (hK : p₀ ≤ Δ + (K : ℝ))
    (hhead : 0 ≤ ∑ k ∈ Finset.range K,
      (mixRpCoeff Δ ℓ (de - ds) k / mixRpCoeff Δ ℓ (de - ds) 0) * rhoCoord (1 / 2) ^ k *
        oddPsiL hL α ds de (casimir3d Δ ℓ) ((-1) ^ (ℓ + k)) (Δ + k))
    (hconePos : ∀ C p : ℝ, p₀ ≤ p → 0 ≤ C → C ≤ 2 * p ^ 2 →
      0 ≤ oddPsiL hL α ds de C 1 p)
    (hconeNeg : ∀ C p : ℝ, p₀ ≤ p → 0 ≤ C → C ≤ 2 * p ^ 2 →
      0 ≤ oddPsiL hL α ds de C (-1) p) :
    0 ≤ mixedPairL α B.vec := by
  have hspec : (ℓ = 0 ∧ 3 ≤ Δ) ∨ (1 ≤ ℓ ∧ (ℓ : ℝ) + 1 ≤ Δ) := by
    rcases B.hunit with ⟨rfl, _⟩ | ⟨hℓ, hΔ'⟩
    · exact Or.inl ⟨rfl, hgap rfl⟩
    · exact Or.inr ⟨hℓ, hΔ'.le⟩
  refine B.pair_nonneg_of_trunc α K hp hhead fun k hk => ?_
  have hk' : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := by positivity
  have hc := casimir3d_in_physical_cone hspec (by linarith : Δ ≤ Δ + (k : ℝ))
  rcases neg_one_pow_eq_or ℝ (ℓ + k) with hs | hs <;> rw [hs]
  · exact hconePos _ _ (by linarith) hc.1 hc.2
  · exact hconeNeg _ _ (by linarith) hc.1 hc.2

end UnitarityConeLinks

end Bootstrap3D
end Criticality
end Ising
end StatMech

