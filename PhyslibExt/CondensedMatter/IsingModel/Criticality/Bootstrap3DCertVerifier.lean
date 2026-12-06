/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DMixedHighLambdaCore

/-!
# Certified High-`Λ` Certificate Verifier & Bernstein Engine (`P46-C2b-2`)

Kernel-verified computable arithmetic and polynomial positivity machinery designed to verify
high-order (`Λ = 15`, 180-component, 220-bit rational) 3D Ising mixed-correlator dual functionals
on 2D rectangles `IslandRect` without exponential `ring`/`norm_num` expansion.

## Main components
1. **`QSqrt2`:** Exact computable ordered ring `ℚ[√2]` with sound decidable positivity
   (`QSqrt2.toReal_nonneg_of_isNonneg`, `QSqrt2.toReal_pos_of_isPos`).
2. **`QInterval`:** Sound outward-rounded rational interval arithmetic, including a tight verified
   rational enclosure of `√2`.
3. **Degree-generic power-to-Bernstein conversion (`power1ToBern1`, `power2ToBern2`):**
   Proves `sum_power1_eq_bern1` and `sum_power2_eq_bern2` for arbitrary degrees `m, n : ℕ`,
   enabling direct `ℚ` Bernstein certification on any `IslandRect`.
4. **Shifted-Taylor tail positivity (`shiftPolyQSqrt2`, `shiftPoly2QSqrt2`):**
   Certifies infinite radial tails (`∀ p ≥ p₀`) and infinite large-spin tails
   (`∀ C ≥ C₀, ∀ p ≥ p₀`) for scalar (`oddPsiL`) and `2 × 2` PSD (`evenQuadL`) polynomials.
5. **Exact arbitrary-`Λ` identity polynomial reflection (`identityPower2Q`,
   `mixedPairL_identity_pos_of_bern2Q`):**
   Proves once and for all that for any odd `L`, any rational functional `α`, and any rational
   rectangle `R`, checking positivity of the exact rational 2D Bernstein matrix certifies
   `0 < mixedPairL α (mixedIdentityVecL L hL ds de)` on all of `R`.
-/

@[expose] public section

open Set Filter Topology BigOperators

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open StatMech.Ising.Criticality.Bootstrap

/-! ## A. Exact Computable Ordered Ring `ℚ[√2]` -/

section QSqrt2Ring

/-- Exact element `a + b √2` of `ℚ[√2]`. -/
structure QSqrt2 where
  a : ℚ
  b : ℚ
  deriving DecidableEq, Repr

namespace QSqrt2

/-- Embedding `ℚ[√2] → ℝ`. -/
noncomputable def toReal (z : QSqrt2) : ℝ := (z.a : ℝ) + (z.b : ℝ) * Real.sqrt 2

def zero : QSqrt2 := ⟨0, 0⟩
def one : QSqrt2 := ⟨1, 0⟩
def ofRat (q : ℚ) : QSqrt2 := ⟨q, 0⟩
def sqrt2 : QSqrt2 := ⟨0, 1⟩
def neg (z : QSqrt2) : QSqrt2 := ⟨-z.a, -z.b⟩
def add (x y : QSqrt2) : QSqrt2 := ⟨x.a + y.a, x.b + y.b⟩
def sub (x y : QSqrt2) : QSqrt2 := ⟨x.a - y.a, x.b - y.b⟩
def mul (x y : QSqrt2) : QSqrt2 := ⟨x.a * y.a + 2 * x.b * y.b, x.a * y.b + x.b * y.a⟩
def smulRat (q : ℚ) (z : QSqrt2) : QSqrt2 := ⟨q * z.a, q * z.b⟩

def pow (z : QSqrt2) : ℕ → QSqrt2
  | 0 => one
  | k + 1 => mul (pow z k) z

instance : Zero QSqrt2 := ⟨zero⟩
instance : One QSqrt2 := ⟨one⟩
instance : Neg QSqrt2 := ⟨neg⟩
instance : Add QSqrt2 := ⟨add⟩
instance : Sub QSqrt2 := ⟨sub⟩
instance : Mul QSqrt2 := ⟨mul⟩

instance : AddCommMonoid QSqrt2 where
  add := add
  zero := zero
  add_assoc := fun ⟨a1, b1⟩ ⟨a2, b2⟩ ⟨a3, b3⟩ => by
    change QSqrt2.mk ((a1 + a2) + a3) ((b1 + b2) + b3) =
      QSqrt2.mk (a1 + (a2 + a3)) (b1 + (b2 + b3))
    congr 1 <;> ring
  zero_add := fun ⟨a, b⟩ => by
    change QSqrt2.mk (0 + a) (0 + b) = QSqrt2.mk a b
    congr 1 <;> ring
  add_zero := fun ⟨a, b⟩ => by
    change QSqrt2.mk (a + 0) (b + 0) = QSqrt2.mk a b
    congr 1 <;> ring
  add_comm := fun ⟨a1, b1⟩ ⟨a2, b2⟩ => by
    change QSqrt2.mk (a1 + a2) (b1 + b2) = QSqrt2.mk (a2 + a1) (b2 + b1)
    congr 1 <;> ring
  nsmul := nsmulRec

@[simp] theorem toReal_zero : (0 : QSqrt2).toReal = 0 := by
  change ((0 : ℚ) : ℝ) + ((0 : ℚ) : ℝ) * Real.sqrt 2 = 0; simp

@[simp] theorem toReal_one : (1 : QSqrt2).toReal = 1 := by
  change ((1 : ℚ) : ℝ) + ((0 : ℚ) : ℝ) * Real.sqrt 2 = 1; simp

@[simp] theorem toReal_ofRat (q : ℚ) : (ofRat q).toReal = (q : ℝ) := by
  simp [toReal, ofRat]

@[simp] theorem toReal_sqrt2 : sqrt2.toReal = Real.sqrt 2 := by
  simp [toReal, sqrt2]

@[simp] theorem toReal_neg (z : QSqrt2) : (-z).toReal = -z.toReal := by
  change ((-z.a : ℚ) : ℝ) + ((-z.b : ℚ) : ℝ) * Real.sqrt 2 = -((z.a : ℝ) + (z.b : ℝ) * Real.sqrt 2)
  push_cast; ring

@[simp] theorem toReal_add (x y : QSqrt2) : (x + y).toReal = x.toReal + y.toReal := by
  change ((x.a + y.a : ℚ) : ℝ) + ((x.b + y.b : ℚ) : ℝ) * Real.sqrt 2 =
    ((x.a : ℝ) + (x.b : ℝ) * Real.sqrt 2) + ((y.a : ℝ) + (y.b : ℝ) * Real.sqrt 2)
  push_cast; ring

@[simp] theorem toReal_sub (x y : QSqrt2) : (x - y).toReal = x.toReal - y.toReal := by
  change ((x.a - y.a : ℚ) : ℝ) + ((x.b - y.b : ℚ) : ℝ) * Real.sqrt 2 =
    ((x.a : ℝ) + (x.b : ℝ) * Real.sqrt 2) - ((y.a : ℝ) + (y.b : ℝ) * Real.sqrt 2)
  push_cast; ring

@[simp] theorem toReal_mul (x y : QSqrt2) : (x * y).toReal = x.toReal * y.toReal := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  change ((x.a * y.a + 2 * x.b * y.b : ℚ) : ℝ) + ((x.a * y.b + x.b * y.a : ℚ) : ℝ) * Real.sqrt 2 =
    ((x.a : ℝ) + (x.b : ℝ) * Real.sqrt 2) * ((y.a : ℝ) + (y.b : ℝ) * Real.sqrt 2)
  push_cast
  linear_combination -(x.b : ℝ) * (y.b : ℝ) * hs2

@[simp] theorem toReal_smulRat (q : ℚ) (z : QSqrt2) :
    (smulRat q z).toReal = (q : ℝ) * z.toReal := by
  simp only [toReal, smulRat]; push_cast; ring

@[simp] theorem toReal_pow (z : QSqrt2) (k : ℕ) : (pow z k).toReal = z.toReal ^ k := by
  induction k with
  | zero => exact toReal_one
  | succ k ih =>
    change (pow z k * z).toReal = z.toReal ^ (k + 1)
    rw [toReal_mul, ih, pow_succ]

/-- Exact decidable nonnegativity test for `a + b √2 ≥ 0`. -/
def isNonneg (z : QSqrt2) : Bool :=
  (decide (0 ≤ z.a) && decide (0 ≤ z.b)) ||
  (decide (0 ≤ z.a) && decide (z.b < 0) && decide (2 * z.b ^ 2 ≤ z.a ^ 2)) ||
  (decide (z.a < 0) && decide (0 ≤ z.b) && decide (z.a ^ 2 ≤ 2 * z.b ^ 2))

/-- Exact decidable strict positivity test for `a + b √2 > 0`. -/
def isPos (z : QSqrt2) : Bool :=
  (decide (0 < z.a) && decide (0 ≤ z.b)) ||
  (decide (0 ≤ z.a) && decide (0 < z.b)) ||
  (decide (0 < z.a) && decide (z.b < 0) && decide (2 * z.b ^ 2 < z.a ^ 2)) ||
  (decide (z.a < 0) && decide (0 < z.b) && decide (z.a ^ 2 < 2 * z.b ^ 2))

theorem toReal_nonneg_of_isNonneg {z : QSqrt2} (h : z.isNonneg = true) : 0 ≤ z.toReal := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_nn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  unfold isNonneg at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  unfold toReal
  rcases h with (⟨ha, hb⟩ | ⟨⟨ha, hb⟩, hsq⟩) | ⟨⟨ha, hb⟩, hsq⟩
  · have ha' : (0 : ℝ) ≤ z.a := by exact_mod_cast ha
    have hb' : (0 : ℝ) ≤ z.b := by exact_mod_cast hb
    nlinarith
  · have ha' : (0 : ℝ) ≤ z.a := by exact_mod_cast ha
    have hb' : (z.b : ℝ) < 0 := by exact_mod_cast hb
    have hsq' : 2 * (z.b : ℝ) ^ 2 ≤ (z.a : ℝ) ^ 2 := by exact_mod_cast hsq
    have hmul : 0 ≤ ((z.a : ℝ) - (z.b : ℝ) * Real.sqrt 2) *
        ((z.a : ℝ) + (z.b : ℝ) * Real.sqrt 2) := by
      have : ((z.a : ℝ) - (z.b : ℝ) * Real.sqrt 2) * ((z.a : ℝ) + (z.b : ℝ) * Real.sqrt 2) =
          (z.a : ℝ) ^ 2 - (z.b : ℝ) ^ 2 * Real.sqrt 2 ^ 2 := by ring
      rw [this, hs2]; linarith
    have hpos : 0 < (z.a : ℝ) - (z.b : ℝ) * Real.sqrt 2 := by
      have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      nlinarith
    exact nonneg_of_mul_nonneg_right hmul hpos
  · have ha' : (z.a : ℝ) < 0 := by exact_mod_cast ha
    have hb' : (0 : ℝ) ≤ z.b := by exact_mod_cast hb
    have hsq' : (z.a : ℝ) ^ 2 ≤ 2 * (z.b : ℝ) ^ 2 := by exact_mod_cast hsq
    have hmul : 0 ≤ ((z.b : ℝ) * Real.sqrt 2 - (z.a : ℝ)) *
        ((z.a : ℝ) + (z.b : ℝ) * Real.sqrt 2) := by
      have : ((z.b : ℝ) * Real.sqrt 2 - (z.a : ℝ)) * ((z.a : ℝ) + (z.b : ℝ) * Real.sqrt 2) =
          (z.b : ℝ) ^ 2 * Real.sqrt 2 ^ 2 - (z.a : ℝ) ^ 2 := by ring
      rw [this, hs2]; linarith
    have hpos : 0 < (z.b : ℝ) * Real.sqrt 2 - (z.a : ℝ) := by nlinarith
    exact nonneg_of_mul_nonneg_right hmul hpos

theorem toReal_pos_of_isPos {z : QSqrt2} (h : z.isPos = true) : 0 < z.toReal := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  unfold isPos at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  unfold toReal
  rcases h with ((⟨ha, hb⟩ | ⟨ha, hb⟩) | ⟨⟨ha, hb⟩, hsq⟩) | ⟨⟨ha, hb⟩, hsq⟩
  · have ha' : (0 : ℝ) < z.a := by exact_mod_cast ha
    have hb' : (0 : ℝ) ≤ z.b := by exact_mod_cast hb
    nlinarith
  · have ha' : (0 : ℝ) ≤ z.a := by exact_mod_cast ha
    have hb' : (0 : ℝ) < z.b := by exact_mod_cast hb
    nlinarith
  · have ha' : (0 : ℝ) < z.a := by exact_mod_cast ha
    have hb' : (z.b : ℝ) < 0 := by exact_mod_cast hb
    have hsq' : 2 * (z.b : ℝ) ^ 2 < (z.a : ℝ) ^ 2 := by exact_mod_cast hsq
    have hmul : 0 < ((z.a : ℝ) - (z.b : ℝ) * Real.sqrt 2) *
        ((z.a : ℝ) + (z.b : ℝ) * Real.sqrt 2) := by
      have : ((z.a : ℝ) - (z.b : ℝ) * Real.sqrt 2) * ((z.a : ℝ) + (z.b : ℝ) * Real.sqrt 2) =
          (z.a : ℝ) ^ 2 - (z.b : ℝ) ^ 2 * Real.sqrt 2 ^ 2 := by ring
      rw [this, hs2]; linarith
    have hpos : 0 < (z.a : ℝ) - (z.b : ℝ) * Real.sqrt 2 := by nlinarith
    exact pos_of_mul_pos_right hmul hpos.le
  · have ha' : (z.a : ℝ) < 0 := by exact_mod_cast ha
    have hb' : (0 : ℝ) < z.b := by exact_mod_cast hb
    have hsq' : (z.a : ℝ) ^ 2 < 2 * (z.b : ℝ) ^ 2 := by exact_mod_cast hsq
    have hmul : 0 < ((z.b : ℝ) * Real.sqrt 2 - (z.a : ℝ)) *
        ((z.a : ℝ) + (z.b : ℝ) * Real.sqrt 2) := by
      have : ((z.b : ℝ) * Real.sqrt 2 - (z.a : ℝ)) * ((z.a : ℝ) + (z.b : ℝ) * Real.sqrt 2) =
          (z.b : ℝ) ^ 2 * Real.sqrt 2 ^ 2 - (z.a : ℝ) ^ 2 := by ring
      rw [this, hs2]; linarith
    have hpos : 0 < (z.b : ℝ) * Real.sqrt 2 - (z.a : ℝ) := by nlinarith
    exact pos_of_mul_pos_right hmul hpos.le

end QSqrt2

end QSqrt2Ring

/-! ## B. Sound Rational Interval Arithmetic (`QInterval`) -/

section QIntervalSec

/-- A closed rational interval `[lo, hi]` representing an enclosure in `ℝ`. -/
structure QInterval where
  lo : ℚ
  hi : ℚ
  deriving DecidableEq, Repr

namespace QInterval

def Mem (I : QInterval) (x : ℝ) : Prop := (I.lo : ℝ) ≤ x ∧ x ≤ (I.hi : ℝ)

def ofRat (q : ℚ) : QInterval := ⟨q, q⟩
def neg (I : QInterval) : QInterval := ⟨-I.hi, -I.lo⟩
def add (I J : QInterval) : QInterval := ⟨I.lo + J.lo, I.hi + J.hi⟩
def sub (I J : QInterval) : QInterval := ⟨I.lo - J.hi, I.hi - J.lo⟩

def mul (I J : QInterval) : QInterval :=
  let p1 := I.lo * J.lo
  let p2 := I.lo * J.hi
  let p3 := I.hi * J.lo
  let p4 := I.hi * J.hi
  ⟨min (min p1 p2) (min p3 p4), max (max p1 p2) (max p3 p4)⟩

def pow (I : QInterval) : ℕ → QInterval
  | 0 => ofRat 1
  | k + 1 => mul (pow I k) I

/-- Tight verified rational enclosure of `√2` (15 decimal digits). -/
def sqrt2Ival : QInterval :=
  ⟨1414213562373095 / 1000000000000000, 1414213562373096 / 1000000000000000⟩

/-- Rational interval enclosure of an exact element of `ℚ[√2]`. -/
def ofQSqrt2 (z : QSqrt2) : QInterval :=
  add (ofRat z.a) (mul (ofRat z.b) sqrt2Ival)

theorem mem_ofRat (q : ℚ) : (ofRat q).Mem (q : ℝ) := ⟨le_rfl, le_rfl⟩

theorem mem_neg {I : QInterval} {x : ℝ} (h : I.Mem x) : (neg I).Mem (-x) := by
  refine ⟨?_, ?_⟩ <;> simp only [neg, Rat.cast_neg] <;> linarith [h.1, h.2]

theorem mem_add {I J : QInterval} {x y : ℝ} (hx : I.Mem x) (hy : J.Mem y) :
    (add I J).Mem (x + y) := by
  refine ⟨?_, ?_⟩ <;> simp only [add, Rat.cast_add] <;> linarith [hx.1, hx.2, hy.1, hy.2]

theorem mem_sub {I J : QInterval} {x y : ℝ} (hx : I.Mem x) (hy : J.Mem y) :
    (sub I J).Mem (x - y) := by
  refine ⟨?_, ?_⟩ <;> simp only [sub, Rat.cast_sub] <;> linarith [hx.1, hx.2, hy.1, hy.2]

theorem mem_mul {I J : QInterval} {x y : ℝ} (hx : I.Mem x) (hy : J.Mem y) :
    (mul I J).Mem (x * y) := by
  have hx1 := hx.1; have hx2 := hx.2; have hy1 := hy.1; have hy2 := hy.2
  have hcast : ∀ a b : ℚ, ((min a b : ℚ) : ℝ) = min (a : ℝ) (b : ℝ) := fun a b => by
    simp [Rat.cast_min]
  have hcastM : ∀ a b : ℚ, ((max a b : ℚ) : ℝ) = max (a : ℝ) (b : ℝ) := fun a b => by
    simp [Rat.cast_max]
  refine ⟨?_, ?_⟩
  · simp only [mul, hcast, Rat.cast_mul]
    have hlo_y : min ((I.lo : ℝ) * y) ((I.hi : ℝ) * y) ≤ x * y := by
      by_cases hy0 : 0 ≤ y
      · exact le_trans (min_le_left _ _) (by nlinarith)
      · exact le_trans (min_le_right _ _) (by nlinarith)
    have ha_lo : min ((I.lo : ℝ) * (J.lo : ℝ)) ((I.lo : ℝ) * (J.hi : ℝ)) ≤ (I.lo : ℝ) * y := by
      by_cases ha : 0 ≤ (I.lo : ℝ)
      · exact le_trans (min_le_left _ _) (by nlinarith)
      · exact le_trans (min_le_right _ _) (by nlinarith)
    have hb_lo : min ((I.hi : ℝ) * (J.lo : ℝ)) ((I.hi : ℝ) * (J.hi : ℝ)) ≤ (I.hi : ℝ) * y := by
      by_cases hb : 0 ≤ (I.hi : ℝ)
      · exact le_trans (min_le_left _ _) (by nlinarith)
      · exact le_trans (min_le_right _ _) (by nlinarith)
    exact le_trans (min_le_min ha_lo hb_lo) hlo_y
  · simp only [mul, hcastM, Rat.cast_mul]
    have hhi_y : x * y ≤ max ((I.lo : ℝ) * y) ((I.hi : ℝ) * y) := by
      by_cases hy0 : 0 ≤ y
      · exact le_trans (by nlinarith) (le_max_right _ _)
      · exact le_trans (by nlinarith) (le_max_left _ _)
    have ha_hi : (I.lo : ℝ) * y ≤ max ((I.lo : ℝ) * (J.lo : ℝ)) ((I.lo : ℝ) * (J.hi : ℝ)) := by
      by_cases ha : 0 ≤ (I.lo : ℝ)
      · exact le_trans (by nlinarith) (le_max_right _ _)
      · exact le_trans (by nlinarith) (le_max_left _ _)
    have hb_hi : (I.hi : ℝ) * y ≤ max ((I.hi : ℝ) * (J.lo : ℝ)) ((I.hi : ℝ) * (J.hi : ℝ)) := by
      by_cases hb : 0 ≤ (I.hi : ℝ)
      · exact le_trans (by nlinarith) (le_max_right _ _)
      · exact le_trans (by nlinarith) (le_max_left _ _)
    exact le_trans hhi_y (max_le_max ha_hi hb_hi)

theorem mem_pow {I : QInterval} {x : ℝ} (h : I.Mem x) (k : ℕ) : (pow I k).Mem (x ^ k) := by
  induction k with
  | zero => simpa [pow] using mem_ofRat 1
  | succ k ih =>
    rw [pow, pow_succ]
    exact mem_mul ih h

theorem mem_sqrt2Ival : sqrt2Ival.Mem (Real.sqrt 2) := by
  refine ⟨?_, ?_⟩
  · simp only [sqrt2Ival]; push_cast
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  · simp only [sqrt2Ival]; push_cast
    rw [Real.sqrt_le_iff]
    constructor <;> norm_num

theorem mem_ofQSqrt2 (z : QSqrt2) : (ofQSqrt2 z).Mem z.toReal :=
  mem_add (mem_ofRat z.a) (mem_mul (mem_ofRat z.b) mem_sqrt2Ival)

theorem pos_of_lo_pos {I : QInterval} {x : ℝ} (hx : I.Mem x) (h : 0 < I.lo) : 0 < x := by
  have : (0 : ℝ) < (I.lo : ℝ) := by exact_mod_cast h
  linarith [hx.1]

theorem nonneg_of_lo_nonneg {I : QInterval} {x : ℝ} (hx : I.Mem x) (h : 0 ≤ I.lo) : 0 ≤ x := by
  have : (0 : ℝ) ≤ (I.lo : ℝ) := by exact_mod_cast h
  linarith [hx.1]

end QInterval

end QIntervalSec

/-! ## C. Degree-Generic 1D & 2D Power-to-Bernstein Conversion -/

section BernsteinConversion

/-- 1D Bernstein basis polynomial `C(n, i) t^i (1 - t)^(n - i)`. -/
noncomputable def bern1L (n i : ℕ) (t : ℝ) : ℝ :=
  (n.choose i : ℝ) * t ^ i * (1 - t) ^ (n - i)

theorem bern1L_nonneg {n i : ℕ} {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : 0 ≤ bern1L n i t := by
  have : 0 ≤ 1 - t := by linarith
  unfold bern1L; positivity

theorem sum_bern1L (n : ℕ) (t : ℝ) : ∑ i : Fin (n + 1), bern1L n i t = 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => bern1L n i t)]
  have h := (add_pow t (1 - t) n).symm
  rw [show t + (1 - t) = 1 by ring, one_pow] at h
  rw [← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold bern1L; ring

/-- Tensor 2D Bernstein form of bidegree `(m, n)` on `[0, 1]²`. -/
noncomputable def bern2L (m n : ℕ) (c : Fin (m + 1) → Fin (n + 1) → ℝ) (u v : ℝ) : ℝ :=
  ∑ i : Fin (m + 1), ∑ j : Fin (n + 1), c i j * (bern1L m i u * bern1L n j v)

theorem bern2L_ge {m n : ℕ} {c : Fin (m + 1) → Fin (n + 1) → ℝ} {δ u v : ℝ}
    (hc : ∀ i j, δ ≤ c i j) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    δ ≤ bern2L m n c u v := by
  have hsum : ∑ i : Fin (m + 1), ∑ j : Fin (n + 1), bern1L m i u * bern1L n j v = 1 := by
    rw [← Finset.sum_mul_sum, sum_bern1L, sum_bern1L, one_mul]
  calc δ = δ * ∑ i : Fin (m + 1), ∑ j : Fin (n + 1), bern1L m i u * bern1L n j v := by
        rw [hsum, mul_one]
    _ = ∑ i : Fin (m + 1), ∑ j : Fin (n + 1), δ * (bern1L m i u * bern1L n j v) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
    _ ≤ bern2L m n c u v := by
        unfold bern2L
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        exact mul_le_mul_of_nonneg_right (hc i j)
          (mul_nonneg (bern1L_nonneg hu0 hu1) (bern1L_nonneg hv0 hv1))

/-- Exact 1D power-basis to degree-`d` Bernstein-basis conversion. -/
noncomputable def power1ToBern1 (d : ℕ) (c : Fin (d + 1) → ℝ) (p : Fin (d + 1)) : ℝ :=
  ∑ k : Fin (d + 1),
    if k.1 ≤ p.1 then ((p.1.choose k.1 : ℝ) / (d.choose k.1 : ℝ)) * c k else 0

/-- Exact 2D power-basis to bidegree-`(m, n)` Bernstein-basis conversion. -/
noncomputable def power2ToBern2 (m n : ℕ) (c : Fin (m + 1) → Fin (n + 1) → ℝ)
    (p : Fin (m + 1)) (q : Fin (n + 1)) : ℝ :=
  power1ToBern1 n (fun j => power1ToBern1 m (fun i => c i j) p) q

/-- Computable rational 1D power-to-Bernstein conversion. -/
def power1ToBern1Q (d : ℕ) (c : Fin (d + 1) → ℚ) (p : Fin (d + 1)) : ℚ :=
  ∑ k : Fin (d + 1),
    if k.1 ≤ p.1 then ((p.1.choose k.1 : ℚ) / (d.choose k.1 : ℚ)) * c k else 0

/-- Computable rational 2D power-to-Bernstein conversion. -/
def power2ToBern2Q (m n : ℕ) (c : Fin (m + 1) → Fin (n + 1) → ℚ)
    (p : Fin (m + 1)) (q : Fin (n + 1)) : ℚ :=
  power1ToBern1Q n (fun j => power1ToBern1Q m (fun i => c i j) p) q

theorem power1ToBern1Q_cast (d : ℕ) (c : Fin (d + 1) → ℚ) (p : Fin (d + 1)) :
    (power1ToBern1Q d c p : ℝ) = power1ToBern1 d (fun k => (c k : ℝ)) p := by
  simp only [power1ToBern1Q, power1ToBern1, Rat.cast_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp

theorem power2ToBern2Q_cast (m n : ℕ) (c : Fin (m + 1) → Fin (n + 1) → ℚ)
    (p : Fin (m + 1)) (q : Fin (n + 1)) :
    (power2ToBern2Q m n c p q : ℝ) = power2ToBern2 m n (fun i j => (c i j : ℝ)) p q := by
  simp only [power2ToBern2Q, power2ToBern2, power1ToBern1Q_cast]

/-- Monomial expansion in the degree-`d` Bernstein basis:
`u^k = ∑_{p=k}^d (C(p, k) / C(d, k)) bern1L d p u`. -/
theorem pow_eq_sum_bern (d : ℕ) (k : Fin (d + 1)) (u : ℝ) :
    u ^ k.1 = ∑ p : Fin (d + 1),
      (if k.1 ≤ p.1 then ((p.1.choose k.1 : ℝ) / (d.choose k.1 : ℝ)) else 0) * bern1L d p.1 u := by
  have hk_le : k.1 ≤ d := Nat.lt_succ_iff.mp k.2
  have h1 : u ^ k.1 = u ^ k.1 * (u + (1 - u)) ^ (d - k.1) := by
    rw [show u + (1 - u) = 1 by ring, one_pow, mul_one]
  rw [h1, add_pow, Finset.mul_sum]
  have hRHS : ∑ p : Fin (d + 1),
      (if k.1 ≤ p.1 then ((p.1.choose k.1 : ℝ) / (d.choose k.1 : ℝ)) else 0) * bern1L d p.1 u =
      ∑ r ∈ Finset.range (d - k.1 + 1),
        (((k.1 + r).choose k.1 : ℝ) / (d.choose k.1 : ℝ)) * bern1L d (k.1 + r) u := by
    rw [Fin.sum_univ_eq_sum_range (fun p =>
      (if k.1 ≤ p then ((p.choose k.1 : ℝ) / (d.choose k.1 : ℝ)) else 0) * bern1L d p u)]
    have hrange : Finset.range (d + 1) = Finset.range (k.1 + (d - k.1 + 1)) :=
      congrArg Finset.range (by omega)
    rw [hrange, Finset.sum_range_add]
    have hz : ∑ x ∈ Finset.range k.1,
        (if k.1 ≤ x then ((x.choose k.1 : ℝ) / (d.choose k.1 : ℝ)) else 0) * bern1L d x u = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      simp only [Finset.mem_range] at hx
      split_ifs <;> [omega; simp]
    rw [hz, zero_add]
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs <;> [rfl; omega]
  rw [hRHS]
  refine Finset.sum_congr rfl fun r hr => ?_
  simp only [Finset.mem_range] at hr
  have hch : (d.choose (k.1 + r) : ℝ) * ((k.1 + r).choose k.1 : ℝ) =
      (d.choose k.1 : ℝ) * ((d - k.1).choose r : ℝ) := by
    have hn : d.choose (k.1 + r) * (k.1 + r).choose k.1 = d.choose k.1 * (d - k.1).choose r := by
      have := Nat.choose_mul (n := d) (Nat.le_add_right k.1 r)
      simpa [Nat.add_sub_cancel_left] using this
    exact_mod_cast hn
  have hdk_pos : (0 : ℝ) < (d.choose k.1 : ℝ) := by
    exact_mod_cast Nat.choose_pos hk_le
  have hcoeff : (((k.1 + r).choose k.1 : ℝ) / (d.choose k.1 : ℝ)) * (d.choose (k.1 + r) : ℝ) =
      ((d - k.1).choose r : ℝ) := by
    field_simp [hdk_pos.ne']
    linarith
  have hsub : d - (k.1 + r) = d - k.1 - r := by omega
  unfold bern1L
  rw [hsub]
  calc u ^ k.1 * (u ^ r * (1 - u) ^ (d - k.1 - r) * ((d - k.1).choose r : ℝ))
      = ((d - k.1).choose r : ℝ) * (u ^ (k.1 + r) * (1 - u) ^ (d - k.1 - r)) := by
          rw [pow_add]; ring
    _ = ((((k.1 + r).choose k.1 : ℝ) / (d.choose k.1 : ℝ)) * (d.choose (k.1 + r) : ℝ)) *
          (u ^ (k.1 + r) * (1 - u) ^ (d - k.1 - r)) := by rw [hcoeff]
    _ = (((k.1 + r).choose k.1 : ℝ) / (d.choose k.1 : ℝ)) *
          ((d.choose (k.1 + r) : ℝ) * u ^ (k.1 + r) * (1 - u) ^ (d - k.1 - r)) := by ring

/-- **Degree-generic 1D power-to-Bernstein identity:** valid for any degree `d : ℕ`. -/
theorem sum_power1_eq_bern1 (d : ℕ) (c : Fin (d + 1) → ℝ) (u : ℝ) :
    ∑ k : Fin (d + 1), c k * u ^ k.1 =
      ∑ p : Fin (d + 1), power1ToBern1 d c p * bern1L d p.1 u := by
  conv_lhs =>
    arg 2; ext k
    rw [pow_eq_sum_bern d k u, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold power1ToBern1
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> ring

/-- **Degree-generic 2D power-to-Bernstein identity:** valid for any bidegree `(m, n)`. -/
theorem sum_power2_eq_bern2 (m n : ℕ) (c : Fin (m + 1) → Fin (n + 1) → ℝ) (u v : ℝ) :
    ∑ i : Fin (m + 1), ∑ j : Fin (n + 1), c i j * (u ^ i.1 * v ^ j.1) =
      bern2L m n (power2ToBern2 m n c) u v := by
  have h1 : ∑ i : Fin (m + 1), ∑ j : Fin (n + 1), c i j * (u ^ i.1 * v ^ j.1) =
      ∑ j : Fin (n + 1), (∑ i : Fin (m + 1), c i j * u ^ i.1) * v ^ j.1 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [h1]
  conv_lhs =>
    arg 2; ext j
    rw [sum_power1_eq_bern1 m (fun i => c i j) u, Finset.sum_mul]
  rw [Finset.sum_comm]
  unfold bern2L power2ToBern2
  refine Finset.sum_congr rfl fun p _ => ?_
  have h2 : ∑ j : Fin (n + 1), power1ToBern1 m (fun i => c i j) p * bern1L m p.1 u * v ^ j.1 =
      (∑ j : Fin (n + 1), power1ToBern1 m (fun i => c i j) p * v ^ j.1) * bern1L m p.1 u := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [h2, sum_power1_eq_bern1 n (fun j => power1ToBern1 m (fun i => c i j) p) v, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ => by ring

/-- **Rational 2D Bernstein positivity criterion on any rectangle `[sLo, sHi] × [eLo, eHi]`.** -/
theorem rect_ge_of_power2Q_bern {sLo sHi eLo eHi : ℝ} (hs : sLo < sHi) (he : eLo < eHi)
    {m n : ℕ} {f : ℝ → ℝ → ℝ} (c : Fin (m + 1) → Fin (n + 1) → ℚ) (δ : ℚ)
    (hpoly : ∀ u v : ℝ,
      f (sLo + (sHi - sLo) * u) (eLo + (eHi - eLo) * v) =
        ∑ i : Fin (m + 1), ∑ j : Fin (n + 1), (c i j : ℝ) * (u ^ i.1 * v ^ j.1))
    (hbern : ∀ p q, δ ≤ power2ToBern2Q m n c p q)
    {ds de : ℝ} (hs0 : sLo ≤ ds) (hs1 : ds ≤ sHi) (he0 : eLo ≤ de) (he1 : de ≤ eHi) :
    (δ : ℝ) ≤ f ds de := by
  set u := (ds - sLo) / (sHi - sLo)
  set v := (de - eLo) / (eHi - eLo)
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (by linarith)
  have hu1 : u ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hv0 : 0 ≤ v := div_nonneg (by linarith) (by linarith)
  have hv1 : v ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hds : sLo + (sHi - sLo) * u = ds := by
    have hne : sHi - sLo ≠ 0 := by linarith
    simp only [u]; field_simp [hne]; ring
  have hde : eLo + (eHi - eLo) * v = de := by
    have hne : eHi - eLo ≠ 0 := by linarith
    simp only [v]; field_simp [hne]; ring
  rw [← hds, ← hde, hpoly u v, sum_power2_eq_bern2]
  have heq : bern2L m n (power2ToBern2 m n (fun i j => (c i j : ℝ))) u v =
      bern2L m n (fun p q => (power2ToBern2Q m n c p q : ℝ)) u v := by
    unfold bern2L
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    dsimp only
    rw [power2ToBern2Q_cast]
  rw [heq]
  exact bern2L_ge (fun p q => by exact_mod_cast hbern p q) hu0 hu1 hv0 hv1

/-- Strict positivity corollary on `[sLo, sHi] × [eLo, eHi]` from strict rational Bernstein
positivity. -/
theorem rect_pos_of_power2Q_bern {sLo sHi eLo eHi : ℝ} (hs : sLo < sHi) (he : eLo < eHi)
    {m n : ℕ} {f : ℝ → ℝ → ℝ} (c : Fin (m + 1) → Fin (n + 1) → ℚ)
    (hpoly : ∀ u v : ℝ,
      f (sLo + (sHi - sLo) * u) (eLo + (eHi - eLo) * v) =
        ∑ i : Fin (m + 1), ∑ j : Fin (n + 1), (c i j : ℝ) * (u ^ i.1 * v ^ j.1))
    (hbern : ∀ p q, 0 < power2ToBern2Q m n c p q)
    {ds de : ℝ} (hs0 : sLo ≤ ds) (hs1 : ds ≤ sHi) (he0 : eLo ≤ de) (he1 : de ≤ eHi) :
    0 < f ds de := by
  have hne : (Finset.univ : Finset (Fin (m + 1) × Fin (n + 1))).Nonempty :=
    ⟨(⟨0, Nat.zero_lt_succ m⟩, ⟨0, Nat.zero_lt_succ n⟩), Finset.mem_univ _⟩
  obtain ⟨⟨p0, q0⟩, _, hmin⟩ := Finset.exists_min_image Finset.univ
    (fun pq : Fin (m + 1) × Fin (n + 1) => power2ToBern2Q m n c pq.1 pq.2) hne
  have hδ_pos : (0 : ℝ) < (power2ToBern2Q m n c p0 q0 : ℝ) := by
    exact_mod_cast hbern p0 q0
  have hge := rect_ge_of_power2Q_bern hs he c (power2ToBern2Q m n c p0 q0) hpoly
    (fun p q => hmin (p, q) (Finset.mem_univ _)) hs0 hs1 he0 he1
  linarith

end BernsteinConversion

/-! ## D. Shifted-Taylor Tail Positivity for Arbitrary-Degree `ℚ[√2]` Polynomials -/

section ShiftedTailPositivity

/-- Evaluation of a univariate polynomial over `ℚ[√2]` at `t : ℝ`. -/
noncomputable def evalPolyQSqrt2 {d : ℕ} (a : Fin (d + 1) → QSqrt2) (t : ℝ) : ℝ :=
  ∑ k : Fin (d + 1), (a k).toReal * t ^ k.1

/-- Exact Taylor shift of `∑_{k=0}^d a_k t^k` to `∑_{r=0}^d b_r (t - t₀)^r` in `ℚ[√2]`. -/
def shiftPolyQSqrt2 {d : ℕ} (a : Fin (d + 1) → QSqrt2) (t0 : ℚ) (r : Fin (d + 1)) : QSqrt2 :=
  ∑ k : Fin (d + 1),
    if r.1 ≤ k.1 then
      QSqrt2.smulRat ((k.1.choose r.1 : ℚ) * t0 ^ (k.1 - r.1)) (a k)
    else 0

theorem evalPolyQSqrt2_shift {d : ℕ} (a : Fin (d + 1) → QSqrt2) (t0 : ℚ) (t : ℝ) :
    evalPolyQSqrt2 a t = evalPolyQSqrt2 (shiftPolyQSqrt2 a t0) (t - (t0 : ℝ)) := by
  unfold evalPolyQSqrt2 shiftPolyQSqrt2
  have hL : ∀ k : Fin (d + 1), (a k).toReal * t ^ k.1 =
      ∑ r : Fin (d + 1), (if r.1 ≤ k.1 then
        ((k.1.choose r.1 : ℚ) * t0 ^ (k.1 - r.1) : ℚ) * (a k).toReal else 0) *
        (t - (t0 : ℝ)) ^ r.1 := by
    intro k
    have ht : t ^ k.1 = ((t - (t0 : ℝ)) + (t0 : ℝ)) ^ k.1 := by ring_nf
    rw [ht, add_pow, Finset.mul_sum]
    have hsplit : ∑ r : Fin (d + 1), (if r.1 ≤ k.1 then
          ((k.1.choose r.1 : ℚ) * t0 ^ (k.1 - r.1) : ℚ) * (a k).toReal else 0) *
          (t - (t0 : ℝ)) ^ r.1 =
        ∑ r ∈ Finset.range (k.1 + 1),
          ((k.1.choose r : ℚ) * t0 ^ (k.1 - r) : ℚ) * (a k).toReal *
            (t - (t0 : ℝ)) ^ r := by
      rw [Fin.sum_univ_eq_sum_range (fun r =>
        (if r ≤ k.1 then (((k.1.choose r : ℚ) * t0 ^ (k.1 - r) : ℚ) : ℝ) * (a k).toReal else 0) *
          (t - (t0 : ℝ)) ^ r)]
      have hsub : Finset.range (k.1 + 1) ⊆ Finset.range (d + 1) :=
        Finset.range_mono (Nat.succ_le_succ (Nat.lt_succ_iff.mp k.2))
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun r hr => ?_
        simp only [Finset.mem_range] at hr
        split_ifs <;> [rfl; omega]
      · intro r _ hr
        simp only [Finset.mem_range] at hr
        split_ifs <;> [omega; simp]
    rw [hsplit]
    refine Finset.sum_congr rfl fun r _ => ?_
    push_cast; ring
  simp_rw [hL]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hsum_cast : (∑ k : Fin (d + 1), if r.1 ≤ k.1 then
      QSqrt2.smulRat ((k.1.choose r.1 : ℚ) * t0 ^ (k.1 - r.1)) (a k) else 0).toReal =
      ∑ k : Fin (d + 1), if r.1 ≤ k.1 then
        (((k.1.choose r.1 : ℚ) * t0 ^ (k.1 - r.1) : ℚ) : ℝ) * (a k).toReal else 0 := by
    have hadd : ∀ (s : Finset (Fin (d + 1))) (g : Fin (d + 1) → QSqrt2),
        (∑ k ∈ s, g k).toReal = ∑ k ∈ s, (g k).toReal := by
      intro s g
      classical
      induction s using Finset.induction with
      | empty => simp
      | insert x s hxs ih =>
          rw [Finset.sum_insert hxs, Finset.sum_insert hxs, QSqrt2.toReal_add, ih]
    rw [hadd]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> simp [QSqrt2.toReal_smulRat]
  rw [hsum_cast, Finset.sum_mul]

/-- **Infinite univariate tail positivity:** if every shifted `ℚ[√2]` coefficient at `t₀` is
nonnegative, then the polynomial is nonnegative for all `t ≥ t₀`. -/
theorem evalPolyQSqrt2_nonneg_of_shifted {d : ℕ} (a : Fin (d + 1) → QSqrt2) (t0 : ℚ)
    (h : ∀ r : Fin (d + 1), (shiftPolyQSqrt2 a t0 r).isNonneg = true)
    {t : ℝ} (ht : (t0 : ℝ) ≤ t) : 0 ≤ evalPolyQSqrt2 a t := by
  rw [evalPolyQSqrt2_shift a t0 t]
  unfold evalPolyQSqrt2
  refine Finset.sum_nonneg fun r _ => ?_
  exact mul_nonneg (QSqrt2.toReal_nonneg_of_isNonneg (h r)) (pow_nonneg (by linarith) r.1)

/-- Evaluation of a bivariate polynomial over `ℚ[√2]` at `(C, p) : ℝ × ℝ`. -/
noncomputable def evalPoly2QSqrt2 {dC dp : ℕ}
    (a : Fin (dC + 1) → Fin (dp + 1) → QSqrt2) (C p : ℝ) : ℝ :=
  ∑ i : Fin (dC + 1), ∑ j : Fin (dp + 1), (a i j).toReal * (C ^ i.1 * p ^ j.1)

/-- Exact 2D Taylor shift of `∑_{i,j} a_{i,j} C^i p^j` to `(C - C₀, p - p₀)` in `ℚ[√2]`. -/
def shiftPoly2QSqrt2 {dC dp : ℕ} (a : Fin (dC + 1) → Fin (dp + 1) → QSqrt2) (C0 p0 : ℚ)
    (r : Fin (dC + 1)) (s : Fin (dp + 1)) : QSqrt2 :=
  shiftPolyQSqrt2 (fun j => shiftPolyQSqrt2 (fun i => a i j) C0 r) p0 s

theorem evalPoly2QSqrt2_shift {dC dp : ℕ} (a : Fin (dC + 1) → Fin (dp + 1) → QSqrt2)
    (C0 p0 : ℚ) (C p : ℝ) :
    evalPoly2QSqrt2 a C p =
      evalPoly2QSqrt2 (shiftPoly2QSqrt2 a C0 p0) (C - (C0 : ℝ)) (p - (p0 : ℝ)) := by
  have h1 : evalPoly2QSqrt2 a C p =
      ∑ j : Fin (dp + 1), evalPolyQSqrt2 (fun i => a i j) C * p ^ j.1 := by
    unfold evalPoly2QSqrt2 evalPolyQSqrt2
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [h1]
  conv_lhs =>
    arg 2; ext j
    rw [evalPolyQSqrt2_shift (fun i => a i j) C0 C]
    unfold evalPolyQSqrt2
    rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  unfold evalPoly2QSqrt2 shiftPoly2QSqrt2
  refine Finset.sum_congr rfl fun r _ => ?_
  have h2 : ∑ j : Fin (dp + 1),
      (shiftPolyQSqrt2 (fun i => a i j) C0 r).toReal * (C - (C0 : ℝ)) ^ r.1 * p ^ j.1 =
      evalPolyQSqrt2 (fun j => shiftPolyQSqrt2 (fun i => a i j) C0 r) p *
        (C - (C0 : ℝ)) ^ r.1 := by
    unfold evalPolyQSqrt2
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [h2, evalPolyQSqrt2_shift _ p0 p]
  unfold evalPolyQSqrt2
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => by ring

/-- **Infinite bivariate tail positivity (for large `(C, p)` / large spins `ℓ ≥ ℓ₀`):**
if every shifted `ℚ[√2]` coefficient at `(C₀, p₀)` is nonnegative, then the bivariate polynomial
is nonnegative for all `C ≥ C₀` and `p ≥ p₀`. -/
theorem evalPoly2QSqrt2_nonneg_of_shifted {dC dp : ℕ}
    (a : Fin (dC + 1) → Fin (dp + 1) → QSqrt2) (C0 p0 : ℚ)
    (h : ∀ r s, (shiftPoly2QSqrt2 a C0 p0 r s).isNonneg = true)
    {C p : ℝ} (hC : (C0 : ℝ) ≤ C) (hp : (p0 : ℝ) ≤ p) : 0 ≤ evalPoly2QSqrt2 a C p := by
  rw [evalPoly2QSqrt2_shift a C0 p0 C p]
  unfold evalPoly2QSqrt2
  refine Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun s _ => ?_
  exact mul_nonneg (QSqrt2.toReal_nonneg_of_isNonneg (h r s))
    (mul_nonneg (pow_nonneg (by linarith) r.1) (pow_nonneg (by linarith) s.1))

/-- **Asymptotic `2 × 2` PSD tail criterion for `ℤ₂`-even blocks:** if `M₁₁`, `M₂₂`, and
`M₁₁ M₂₂ - M₁₂²` are represented by bivariate `ℚ[√2]` polynomials whose shifts at `(C₀, p₀)` are
nonnegative, then the quadratic form is nonnegative for all `C ≥ C₀`, `p ≥ p₀`, and `x, y : ℝ`. -/
theorem quadForm_nonneg_of_shifted_poly2 {dC dp dC2 dp2 : ℕ}
    (m11 m12 m22 : Fin (dC + 1) → Fin (dp + 1) → QSqrt2)
    (detP : Fin (dC2 + 1) → Fin (dp2 + 1) → QSqrt2) (C0 p0 : ℚ)
    (hdet_eq : ∀ C p : ℝ,
      evalPoly2QSqrt2 m11 C p * evalPoly2QSqrt2 m22 C p - (evalPoly2QSqrt2 m12 C p) ^ 2 =
        evalPoly2QSqrt2 detP C p)
    (h11 : ∀ r s, (shiftPoly2QSqrt2 m11 C0 p0 r s).isNonneg = true)
    (h22 : ∀ r s, (shiftPoly2QSqrt2 m22 C0 p0 r s).isNonneg = true)
    (hdet : ∀ r s, (shiftPoly2QSqrt2 detP C0 p0 r s).isNonneg = true)
    {C p : ℝ} (hC : (C0 : ℝ) ≤ C) (hp : (p0 : ℝ) ≤ p) (x y : ℝ) :
    0 ≤ x ^ 2 * evalPoly2QSqrt2 m11 C p + 2 * x * y * evalPoly2QSqrt2 m12 C p +
      y ^ 2 * evalPoly2QSqrt2 m22 C p := by
  have hm11 := evalPoly2QSqrt2_nonneg_of_shifted m11 C0 p0 h11 hC hp
  have hm22 := evalPoly2QSqrt2_nonneg_of_shifted m22 C0 p0 h22 hC hp
  have hdt : (evalPoly2QSqrt2 m12 C p) ^ 2 ≤ evalPoly2QSqrt2 m11 C p * evalPoly2QSqrt2 m22 C p := by
    have := evalPoly2QSqrt2_nonneg_of_shifted detP C0 p0 hdet hC hp
    rw [← hdet_eq C p] at this; linarith
  have h := quadForm_nonneg_of_psd hm11 hm22 hdt x y
  linarith

end ShiftedTailPositivity

/-! ## E. Exact Arbitrary-`Λ` Identity Polynomial Reflection in `ℚ` -/

section ExactIdentityReflection

/-- Dense rational univariate polynomial as a list of coefficients `[c_0, c_1, ...]`. -/
abbrev PolyQ := List ℚ

/-- Horner evaluation of a dense rational polynomial at `t : ℝ`. -/
def polyQHorner : PolyQ → ℝ → ℝ
  | [], _ => 0
  | c :: cs, t => (c : ℝ) + t * polyQHorner cs t

def polyQAdd : PolyQ → PolyQ → PolyQ
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => (a + b) :: polyQAdd as bs

def polyQScale (s : ℚ) (p : PolyQ) : PolyQ := p.map (s * ·)

def polyQMul : PolyQ → PolyQ → PolyQ
  | [], _ => []
  | a :: as, q => polyQAdd (polyQScale a q) (0 :: polyQMul as q)

theorem polyQHorner_add (p q : PolyQ) (t : ℝ) :
    polyQHorner (polyQAdd p q) t = polyQHorner p t + polyQHorner q t := by
  induction p generalizing q with
  | nil => simp [polyQAdd, polyQHorner]
  | cons a as ih =>
    cases q with
    | nil => simp [polyQAdd, polyQHorner]
    | cons b bs =>
      simp only [polyQAdd, polyQHorner, ih bs, Rat.cast_add]; ring

theorem polyQHorner_scale (s : ℚ) (p : PolyQ) (t : ℝ) :
    polyQHorner (polyQScale s p) t = (s : ℝ) * polyQHorner p t := by
  induction p with
  | nil => simp [polyQScale, polyQHorner]
  | cons a as ih =>
    change ((s * a : ℚ) : ℝ) + t * polyQHorner (polyQScale s as) t =
      (s : ℝ) * ((a : ℝ) + t * polyQHorner as t)
    rw [ih, Rat.cast_mul]; ring

theorem polyQHorner_mul (p q : PolyQ) (t : ℝ) :
    polyQHorner (polyQMul p q) t = polyQHorner p t * polyQHorner q t := by
  induction p with
  | nil => simp [polyQMul, polyQHorner]
  | cons a as ih =>
    simp only [polyQMul, polyQHorner_add, polyQHorner_scale, polyQHorner, ih]
    simp only [Rat.cast_zero, zero_add]; ring

/-- Exact polynomial `∏_{r=0}^{k-1} (scale * t + shift - r)` in `ℚ[t]`. -/
def descPochPolyQ (scale shift : ℚ) : ℕ → PolyQ
  | 0 => [1]
  | k + 1 => polyQMul (descPochPolyQ scale shift k) [shift - (k : ℚ), scale]

theorem polyQHorner_descPochPolyQ (scale shift : ℚ) (k : ℕ) (t : ℝ) :
    polyQHorner (descPochPolyQ scale shift k) t =
      descPochReal ((scale : ℝ) * t + (shift : ℝ)) k := by
  induction k with
  | zero => simp [descPochPolyQ, polyQHorner, descPochReal]
  | succ k ih =>
    simp only [descPochPolyQ, polyQHorner_mul, ih, descPochReal, polyQHorner]
    push_cast; ring

/-- Exact univariate polynomial `crossingDeriv a unitTaylor n m` in `ℚ[a]`. -/
def unitCrossingPolyQ (n m : ℕ) : PolyQ :=
  let pref : ℚ :=
    (-4 : ℚ) ^ n * (-2 : ℚ) ^ m * (((2 * n).factorial : ℚ) / (n.factorial : ℚ))
  polyQScale pref (polyQMul (descPochPolyQ 1 0 n) (descPochPolyQ 2 (-(2 * (n : ℚ))) m))

theorem polyQHorner_unitCrossingPolyQ (n m : ℕ) (a : ℝ) :
    polyQHorner (unitCrossingPolyQ n m) a = crossingDeriv a unitTaylor n m := by
  have hm_ne : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  have hn_ne : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hmul : mul2DTaylor (vPowTaylor a) unitTaylor n m = vPowTaylor a n m := by
    unfold mul2DTaylor unitTaylor
    rw [Finset.sum_eq_single n]
    · rw [Finset.sum_eq_single m]
      · simp
      · intro m1 hm1_mem hm1
        simp only [Finset.mem_range] at hm1_mem
        have : m - m1 ≠ 0 := by
          intro h0; exact hm1 (by omega)
        simp [this]
      · intro hm; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) hm
    · intro n1 hn1_mem hn1
      simp only [Finset.mem_range] at hn1_mem
      refine Finset.sum_eq_zero fun m1 _ => ?_
      have : n - n1 ≠ 0 := by
        intro h0; exact hn1 (by omega)
      simp [this]
    · intro hn; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hn
  rw [crossingDeriv, hmul, vPowTaylor]
  unfold unitCrossingPolyQ
  rw [polyQHorner_scale, polyQHorner_mul, polyQHorner_descPochPolyQ, polyQHorner_descPochPolyQ]
  push_cast
  have h1 : (1 : ℝ) * a + 0 = a := by ring
  have h2 : (2 : ℝ) * a + -(2 * (n : ℝ)) = 2 * a - 2 * (n : ℝ) := by ring
  rw [h1, h2]
  field_simp [hm_ne, hn_ne]

/-- Exact rational coefficient `p[k]` (or `0` out of bounds). -/
def polyQCoeff (p : PolyQ) (k : ℕ) : ℚ := p.getD k 0

theorem polyQHorner_eq_sum (p : PolyQ) (d : ℕ) (hd : p.length ≤ d + 1) (t : ℝ) :
    polyQHorner p t = ∑ k : Fin (d + 1), (polyQCoeff p k.1 : ℝ) * t ^ k.1 := by
  induction p generalizing d with
  | nil =>
    simp [polyQHorner, polyQCoeff]
  | cons a as ih =>
    cases d with
    | zero =>
      cases as with
      | nil => simp [polyQHorner, polyQCoeff]
      | cons _ _ => simp at hd
    | succ d' =>
      have has : as.length ≤ d' + 1 := by simp at hd; omega
      rw [polyQHorner, ih d' has]
      conv_rhs => rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, polyQCoeff, List.getD_cons_zero,
        List.getD_cons_succ, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [pow_succ]; ring

/-- Degree bound for `polyQAdd`, `polyQScale`, `polyQMul`, `descPochPolyQ`, `unitCrossingPolyQ`. -/
theorem polyQAdd_length_le (p q : PolyQ) : (polyQAdd p q).length ≤ max p.length q.length := by
  induction p generalizing q with
  | nil => simp [polyQAdd]
  | cons a as ih =>
    cases q with
    | nil => simp [polyQAdd]
    | cons b bs =>
      simp only [polyQAdd, List.length_cons]
      have := ih bs
      omega

theorem polyQScale_length (s : ℚ) (p : PolyQ) : (polyQScale s p).length = p.length := by
  simp [polyQScale]

theorem polyQMul_length_le (p q : PolyQ) : (polyQMul p q).length ≤ p.length + q.length := by
  induction p with
  | nil => simp [polyQMul]
  | cons a as ih =>
    rw [polyQMul]
    have h1 := polyQAdd_length_le (polyQScale a q) (0 :: polyQMul as q)
    rw [polyQScale_length, List.length_cons] at h1
    simp only [List.length_cons]
    omega

theorem descPochPolyQ_length_le (scale shift : ℚ) (k : ℕ) :
    (descPochPolyQ scale shift k).length ≤ k + 1 := by
  have hmul2 : ∀ (p : PolyQ) (c0 c1 : ℚ), (polyQMul p [c0, c1]).length ≤ p.length + 1 := by
    intro p c0 c1
    induction p with
    | nil => simp [polyQMul]
    | cons a as iha =>
      rw [polyQMul]
      have h := polyQAdd_length_le (polyQScale a [c0, c1]) (0 :: polyQMul as [c0, c1])
      rw [polyQScale_length, List.length_cons] at h
      simp only [List.length_cons, List.length_nil] at h ⊢
      omega
  induction k with
  | zero => simp [descPochPolyQ]
  | succ k ih =>
    rw [descPochPolyQ]
    have := hmul2 (descPochPolyQ scale shift k) (shift - (k : ℚ)) scale
    omega

/-- Exact univariate identity polynomial of a single crossing channel. -/
def identityPolyChQ (keys : List (ℕ × ℕ)) (αch : Fin keys.length → ℚ) : PolyQ :=
  (List.finRange keys.length).foldr
    (fun j acc =>
      let nm := keys.get j
      polyQAdd (polyQScale (αch j) (unitCrossingPolyQ nm.1 nm.2)) acc)
    []

theorem polyQHorner_identityPolyChQ (keys : List (ℕ × ℕ))
    (αch : Fin keys.length → ℚ) (a : ℝ) :
    polyQHorner (identityPolyChQ keys αch) a =
      ∑ j : Fin keys.length,
        (αch j : ℝ) * crossingDeriv a unitTaylor (keys.get j).1 (keys.get j).2 := by
  unfold identityPolyChQ
  have hfold : ∀ (ls : List (Fin keys.length)),
      polyQHorner (ls.foldr (fun j acc =>
        let nm := keys.get j
        polyQAdd (polyQScale (αch j) (unitCrossingPolyQ nm.1 nm.2)) acc) []) a =
      (ls.map fun j =>
        (αch j : ℝ) * crossingDeriv a unitTaylor (keys.get j).1 (keys.get j).2).sum := by
    intro ls
    induction ls with
    | nil => simp [polyQHorner]
    | cons j js ih =>
      simp only [List.foldr_cons, List.map_cons, List.sum_cons, polyQHorner_add,
        polyQHorner_scale, polyQHorner_unitCrossingPolyQ, ih]
  rw [hfold]
  rw [← Fin.sum_univ_def]

/-- Pull-back of a univariate rational polynomial `p(t)` to `(u, v) ↦ p(c0 + c1 u + c2 v)` in
exact bidegree `(L, L)` rational power-basis coefficients. -/
def pullbackLinear2Q (L : ℕ) (p : PolyQ) (c0 c1 c2 : ℚ)
    (i j : Fin (L + 1)) : ℚ :=
  ∑ deg : Fin (L + 1),
    if i.1 + j.1 ≤ deg.1 then
      polyQCoeff p deg.1 *
        ((deg.1.choose i.1 : ℚ) * ((deg.1 - i.1).choose j.1 : ℚ)) *
        c0 ^ (deg.1 - i.1 - j.1) * c1 ^ i.1 * c2 ^ j.1
    else 0

theorem sum_pullbackLinear2Q (L : ℕ) (p : PolyQ) (hp : p.length ≤ L + 1) (c0 c1 c2 : ℚ) (u v : ℝ) :
    ∑ i : Fin (L + 1), ∑ j : Fin (L + 1),
        (pullbackLinear2Q L p c0 c1 c2 i j : ℝ) * (u ^ i.1 * v ^ j.1) =
      polyQHorner p ((c0 : ℝ) + (c1 : ℝ) * u + (c2 : ℝ) * v) := by
  rw [polyQHorner_eq_sum p L hp]
  have hterm : ∀ deg : Fin (L + 1),
      (polyQCoeff p deg.1 : ℝ) * ((c0 : ℝ) + (c1 : ℝ) * u + (c2 : ℝ) * v) ^ deg.1 =
      ∑ i : Fin (L + 1), ∑ j : Fin (L + 1),
        (if i.1 + j.1 ≤ deg.1 then
          ((polyQCoeff p deg.1 *
            ((deg.1.choose i.1 : ℚ) * ((deg.1 - i.1).choose j.1 : ℚ)) *
            c0 ^ (deg.1 - i.1 - j.1) * c1 ^ i.1 * c2 ^ j.1 : ℚ) : ℝ)
        else 0) * (u ^ i.1 * v ^ j.1) := by
    intro deg
    have hdeg_le : deg.1 ≤ L := Nat.lt_succ_iff.mp deg.2
    have h1 : ((c0 : ℝ) + (c1 : ℝ) * u + (c2 : ℝ) * v) ^ deg.1 =
        ((c1 : ℝ) * u + ((c2 : ℝ) * v + (c0 : ℝ))) ^ deg.1 := by ring_nf
    rw [h1, add_pow, Finset.mul_sum]
    have hRHS : ∑ i : Fin (L + 1), ∑ j : Fin (L + 1),
        (if i.1 + j.1 ≤ deg.1 then
          ((polyQCoeff p deg.1 *
            ((deg.1.choose i.1 : ℚ) * ((deg.1 - i.1).choose j.1 : ℚ)) *
            c0 ^ (deg.1 - i.1 - j.1) * c1 ^ i.1 * c2 ^ j.1 : ℚ) : ℝ)
        else 0) * (u ^ i.1 * v ^ j.1) =
        ∑ i ∈ Finset.range (deg.1 + 1), ∑ j ∈ Finset.range (deg.1 - i + 1),
          ((polyQCoeff p deg.1 *
            ((deg.1.choose i : ℚ) * ((deg.1 - i).choose j : ℚ)) *
            c0 ^ (deg.1 - i - j) * c1 ^ i * c2 ^ j : ℚ) : ℝ) * (u ^ i * v ^ j) := by
      rw [Fin.sum_univ_eq_sum_range (fun i => ∑ j : Fin (L + 1),
        (if i + j.1 ≤ deg.1 then
          ((polyQCoeff p deg.1 *
            ((deg.1.choose i : ℚ) * ((deg.1 - i).choose j.1 : ℚ)) *
            c0 ^ (deg.1 - i - j.1) * c1 ^ i * c2 ^ j.1 : ℚ) : ℝ)
        else 0) * (u ^ i * v ^ j.1))]
      have hsub1 : Finset.range (deg.1 + 1) ⊆ Finset.range (L + 1) :=
        Finset.range_mono (by omega)
      rw [← Finset.sum_subset hsub1]
      · refine Finset.sum_congr rfl fun i hi => ?_
        simp only [Finset.mem_range] at hi
        rw [Fin.sum_univ_eq_sum_range (fun j =>
          (if i + j ≤ deg.1 then
            ((polyQCoeff p deg.1 *
              ((deg.1.choose i : ℚ) * ((deg.1 - i).choose j : ℚ)) *
              c0 ^ (deg.1 - i - j) * c1 ^ i * c2 ^ j : ℚ) : ℝ)
          else 0) * (u ^ i * v ^ j))]
        have hsub2 : Finset.range (deg.1 - i + 1) ⊆ Finset.range (L + 1) :=
          Finset.range_mono (by omega)
        rw [← Finset.sum_subset hsub2]
        · refine Finset.sum_congr rfl fun j hj => ?_
          simp only [Finset.mem_range] at hj
          split_ifs <;> [rfl; omega]
        · intro j _ hj
          simp only [Finset.mem_range] at hj
          split_ifs <;> [omega; simp]
      · intro i _ hi
        simp only [Finset.mem_range] at hi
        refine Finset.sum_eq_zero fun j _ => ?_
        split_ifs <;> [omega; simp]
    rw [hRHS]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [add_pow, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast; ring
  simp_rw [hterm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold pullbackLinear2Q
  rw [Rat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun deg _ => ?_
  split_ifs <;> simp

/-- Exact rational bidegree-`(L, L)` power-basis matrix of `α · V_id` pulled back to a rational
rectangle `[sLo, sHi] × [eLo, eHi]`. -/
def identityPower2Q (L : ℕ) (hL : Odd L) (α : Fin 5 → Fin (nCompL L) → ℚ)
    (sLo sHi eLo eHi : ℚ) (i j : Fin (L + 1)) : ℚ :=
  let p0 := identityPolyChQ (derivKeysOdd L) (α 0)
  let p1 := identityPolyChQ (derivKeysOdd L) (α 1)
  let p3 := identityPolyChQ (derivKeysOdd L) (α 3)
  let p4 := identityPolyChQ (derivKeysEven L)
    (fun k => α 4 (k.cast (derivKeysEven_length_eq_odd hL)))
  let p34 := polyQAdd p3 p4
  pullbackLinear2Q L p0 sLo (sHi - sLo) 0 i j +
  pullbackLinear2Q L p1 eLo 0 (eHi - eLo) i j +
  pullbackLinear2Q L p34 ((sLo + eLo) / 2) ((sHi - sLo) / 2) ((eHi - eLo) / 2) i j

private theorem unitCrossingPolyQ_length_le (n m L : ℕ) (h : m + 2 * n ≤ L) :
    (unitCrossingPolyQ n m).length ≤ L + 1 := by
  unfold unitCrossingPolyQ
  rw [polyQScale_length]
  have h1 := descPochPolyQ_length_le 1 0 n
  have h2 := descPochPolyQ_length_le 2 (-(2 * (n : ℚ))) m
  have hmul : ∀ p q : PolyQ, p ≠ [] → q ≠ [] → (polyQMul p q).length ≤ p.length + q.length - 1 := by
    intro p q hp hq
    induction p with
    | nil => exact absurd rfl hp
    | cons a as ih =>
      cases as with
      | nil =>
        rw [polyQMul]
        have hadd := polyQAdd_length_le (polyQScale a q) [0]
        rw [polyQScale_length] at hadd
        have hqpos : 1 ≤ q.length := List.length_pos_of_ne_nil hq
        simp only [polyQMul, List.length_cons, List.length_nil] at hadd ⊢
        omega
      | cons a2 as2 =>
        have ih' := ih (by simp)
        rw [polyQMul]
        have hadd := polyQAdd_length_le (polyQScale a q) (0 :: polyQMul (a2 :: as2) q)
        rw [polyQScale_length, List.length_cons] at hadd
        have hqpos : 1 ≤ q.length := List.length_pos_of_ne_nil hq
        simp only [List.length_cons] at ih' ⊢
        omega
  have hne : ∀ s t k, descPochPolyQ s t k ≠ [] := by
    intro s t k
    induction k with
    | zero => simp [descPochPolyQ]
    | succ k ihk =>
      unfold descPochPolyQ
      cases h : descPochPolyQ s t k with
      | nil => exact absurd h ihk
      | cons a as => simp [polyQMul, polyQScale, polyQAdd]
  have hm := hmul (descPochPolyQ 1 0 n) (descPochPolyQ 2 (-(2 * (n : ℚ))) m)
    (hne 1 0 n) (hne 2 (-(2 * (n : ℚ))) m)
  omega

private theorem mem_derivKeysOdd_bound {L : ℕ} {nm : ℕ × ℕ} (h : nm ∈ derivKeysOdd L) :
    nm.2 + 2 * nm.1 ≤ L := by
  unfold derivKeysOdd at h
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter, beq_iff_eq] at h
  obtain ⟨n, hn, m, ⟨hm, _⟩, rfl⟩ := h
  omega

private theorem mem_derivKeysEven_bound {L : ℕ} {nm : ℕ × ℕ} (h : nm ∈ derivKeysEven L) :
    nm.2 + 2 * nm.1 ≤ L := by
  unfold derivKeysEven at h
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter, beq_iff_eq] at h
  obtain ⟨n, hn, m, ⟨hm, _⟩, rfl⟩ := h
  omega

private theorem identityPolyChQ_length_le (L : ℕ) (keys : List (ℕ × ℕ))
    (hkeys : ∀ nm ∈ keys, nm.2 + 2 * nm.1 ≤ L) (αch : Fin keys.length → ℚ) :
    (identityPolyChQ keys αch).length ≤ L + 1 := by
  unfold identityPolyChQ
  have hfold : ∀ (ls : List (Fin keys.length)),
      (ls.foldr (fun j acc =>
        polyQAdd (polyQScale (αch j) (unitCrossingPolyQ (keys.get j).1 (keys.get j).2)) acc)
        []).length ≤ L + 1 := by
    intro ls
    induction ls with
    | nil => simp
    | cons j js ih =>
      rw [List.foldr_cons]
      have h1 := polyQAdd_length_le
        (polyQScale (αch j) (unitCrossingPolyQ (keys.get j).1 (keys.get j).2))
        (js.foldr (fun j acc =>
          polyQAdd (polyQScale (αch j) (unitCrossingPolyQ (keys.get j).1 (keys.get j).2)) acc) [])
      rw [polyQScale_length] at h1
      have h2 := unitCrossingPolyQ_length_le (keys.get j).1 (keys.get j).2 L
        (hkeys (keys.get j) (List.get_mem keys j))
      omega
  exact hfold (List.finRange keys.length)

/-- **Exact arbitrary-`Λ` identity polynomial reflection:** for any odd `L`, any rational
functional `α`, and any rational rectangle `[sLo, sHi] × [eLo, eHi]`, `α · V_id` pulled back to
`[0, 1]²` equals the exact bivariate polynomial `identityPower2Q L hL α sLo sHi eLo eHi`. -/
theorem mixedPairL_identity_eq_evalPower2Q (L : ℕ) (hL : Odd L)
    (α : Fin 5 → Fin (nCompL L) → ℚ) (sLo sHi eLo eHi : ℚ) (u v : ℝ) :
    mixedPairL (fun e j => (α e j : ℝ))
      (mixedIdentityVecL L hL
        ((sLo : ℝ) + ((sHi : ℝ) - (sLo : ℝ)) * u)
        ((eLo : ℝ) + ((eHi : ℝ) - (eLo : ℝ)) * v)) =
    ∑ i : Fin (L + 1), ∑ j : Fin (L + 1),
      (identityPower2Q L hL α sLo sHi eLo eHi i j : ℝ) * (u ^ i.1 * v ^ j.1) := by
  set ds : ℝ := (sLo : ℝ) + ((sHi : ℝ) - (sLo : ℝ)) * u
  set de : ℝ := (eLo : ℝ) + ((eHi : ℝ) - (eLo : ℝ)) * v
  set p0 := identityPolyChQ (derivKeysOdd L) (α 0)
  set p1 := identityPolyChQ (derivKeysOdd L) (α 1)
  set p3 := identityPolyChQ (derivKeysOdd L) (α 3)
  set p4 := identityPolyChQ (derivKeysEven L)
    (fun k => α 4 (k.cast (derivKeysEven_length_eq_odd hL)))
  set p34 := polyQAdd p3 p4
  have hp0 : p0.length ≤ L + 1 := identityPolyChQ_length_le L _ (fun _ => mem_derivKeysOdd_bound) _
  have hp1 : p1.length ≤ L + 1 := identityPolyChQ_length_le L _ (fun _ => mem_derivKeysOdd_bound) _
  have hp3 : p3.length ≤ L + 1 := identityPolyChQ_length_le L _ (fun _ => mem_derivKeysOdd_bound) _
  have hp4 : p4.length ≤ L + 1 := identityPolyChQ_length_le L _ (fun _ => mem_derivKeysEven_bound) _
  have hp34 : p34.length ≤ L + 1 := (polyQAdd_length_le p3 p4).trans (max_le hp3 hp4)
  have hRHS : ∑ i : Fin (L + 1), ∑ j : Fin (L + 1),
        (identityPower2Q L hL α sLo sHi eLo eHi i j : ℝ) * (u ^ i.1 * v ^ j.1) =
      polyQHorner p0 ((sLo : ℝ) + ((sHi - sLo : ℚ) : ℝ) * u + ((0 : ℚ) : ℝ) * v) +
      polyQHorner p1 ((eLo : ℝ) + ((0 : ℚ) : ℝ) * u + ((eHi - eLo : ℚ) : ℝ) * v) +
      polyQHorner p34 ((((sLo + eLo) / 2 : ℚ) : ℝ) + (((sHi - sLo) / 2 : ℚ) : ℝ) * u +
        (((eHi - eLo) / 2 : ℚ) : ℝ) * v) := by
    unfold identityPower2Q
    simp only [Rat.cast_add, add_mul, Finset.sum_add_distrib]
    rw [sum_pullbackLinear2Q L p0 hp0, sum_pullbackLinear2Q L p1 hp1,
      sum_pullbackLinear2Q L p34 hp34]
  rw [hRHS]
  have hds : (sLo : ℝ) + ((sHi - sLo : ℚ) : ℝ) * u + ((0 : ℚ) : ℝ) * v = ds := by
    push_cast; simp only [ds]; ring
  have hde : (eLo : ℝ) + ((0 : ℚ) : ℝ) * u + ((eHi - eLo : ℚ) : ℝ) * v = de := by
    push_cast; simp only [de]; ring
  have hsig : (((sLo + eLo) / 2 : ℚ) : ℝ) + (((sHi - sLo) / 2 : ℚ) : ℝ) * u +
      (((eHi - eLo) / 2 : ℚ) : ℝ) * v = (ds + de) / 2 := by
    push_cast; simp only [ds, de]; ring
  rw [hds, hde, hsig, polyQHorner_add,
    polyQHorner_identityPolyChQ, polyQHorner_identityPolyChQ,
    polyQHorner_identityPolyChQ, polyQHorner_identityPolyChQ]
  unfold mixedPairL
  rw [Fin.sum_univ_five]
  simp only [mixedIdentityVecL, oddCrossingVecL, evenCrossingVecL, mul_zero, Finset.sum_const_zero,
    add_zero]
  have h4 : ∑ j : Fin (nCompL L),
      (α 4 j : ℝ) * crossingDeriv ((ds + de) / 2) unitTaylor
        ((derivKeysEven L).get (j.cast (derivKeysEven_length_eq_odd hL).symm)).1
        ((derivKeysEven L).get (j.cast (derivKeysEven_length_eq_odd hL).symm)).2 =
      ∑ k : Fin (derivKeysEven L).length,
        (α 4 (k.cast (derivKeysEven_length_eq_odd hL)) : ℝ) *
          crossingDeriv ((ds + de) / 2) unitTaylor
            ((derivKeysEven L).get k).1 ((derivKeysEven L).get k).2 := by
    refine Fintype.sum_equiv (finCongr (derivKeysEven_length_eq_odd hL).symm) _ _ fun j => ?_
    simp [finCongr]
  rw [h4]; ring

/-- **Arbitrary-`Λ` rational identity positivity certificate on any rational rectangle:**
verifying `∀ p q, 0 < power2ToBern2Q L L (identityPower2Q L hL α sLo sHi eLo eHi) p q` in `ℚ`
certifies `0 < α · V_id(ds, de)` on the entire rectangle `[sLo, sHi] × [eLo, eHi]`. -/
theorem mixedPairL_identity_pos_of_bern2Q (L : ℕ) (hL : Odd L)
    (α : Fin 5 → Fin (nCompL L) → ℚ) (sLo sHi eLo eHi : ℚ)
    (hs : sLo < sHi) (he : eLo < eHi)
    (hbern : ∀ p q : Fin (L + 1),
      0 < power2ToBern2Q L L (identityPower2Q L hL α sLo sHi eLo eHi) p q)
    {ds de : ℝ} (hs0 : (sLo : ℝ) ≤ ds) (hs1 : ds ≤ (sHi : ℝ))
    (he0 : (eLo : ℝ) ≤ de) (he1 : de ≤ (eHi : ℝ)) :
    0 < mixedPairL (fun e j => (α e j : ℝ)) (mixedIdentityVecL L hL ds de) := by
  have hs' : (sLo : ℝ) < (sHi : ℝ) := by exact_mod_cast hs
  have he' : (eLo : ℝ) < (eHi : ℝ) := by exact_mod_cast he
  exact rect_pos_of_power2Q_bern
    (f := fun ds de => mixedPairL (fun e j => (α e j : ℝ)) (mixedIdentityVecL L hL ds de))
    hs' he' (identityPower2Q L hL α sLo sHi eLo eHi)
    (fun u v => mixedPairL_identity_eq_evalPower2Q L hL α sLo sHi eLo eHi u v)
    hbern hs0 hs1 he0 he1

end ExactIdentityReflection

/-! ## F. Pure-`ℤ` Kernel-Fast Arbitrary-`Λ` Certificates (`by decide` at `Λ = 15`) -/

section KernelFastIntCert

/-- Structural integer sum `∑_{k < n} f k` for fast kernel `decide` reduction. -/
def sumRangeZ : ℕ → (ℕ → ℤ) → ℤ
  | 0, _ => 0
  | k + 1, f => sumRangeZ k f + f k

theorem sumRangeZ_eq_sum (n : ℕ) (f : ℕ → ℤ) :
    sumRangeZ n f = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp [sumRangeZ]
  | succ k ih => rw [sumRangeZ, Finset.sum_range_succ, ih]

theorem sumRangeZ_congr {n : ℕ} {f g : ℕ → ℤ} (h : ∀ k < n, f k = g k) :
    sumRangeZ n f = sumRangeZ n g := by
  rw [sumRangeZ_eq_sum, sumRangeZ_eq_sum]
  refine Finset.sum_congr rfl fun k hk => h k (Finset.mem_range.mp hk)

/-- Scaled 1D integer power-to-Bernstein entry `C(d, p) · power1ToBern1 d c p`. -/
def power1ToBern1Z (d : ℕ) (c : ℕ → ℤ) (p : ℕ) : ℤ :=
  sumRangeZ (p + 1) fun k => c k * ((d - k).choose (p - k) : ℤ)

/-- Scaled 2D integer power-to-Bernstein entry `C(m, p) C(n, q) · power2ToBern2 m n c p q`. -/
def power2ToBern2Z (m n : ℕ) (c : ℕ → ℕ → ℤ) (p q : ℕ) : ℤ :=
  power1ToBern1Z n (fun j => power1ToBern1Z m (fun i => c i j) p) q

/-- Memoized `O(m n (m + n))` two-pass integer 2D power-to-Bernstein grid. -/
def power2ToBern2GridZ (m n : ℕ) (f : ℕ → ℕ → ℤ) : List (List ℤ) :=
  let g := (List.range (m + 1)).map fun i => (List.range (n + 1)).map fun j => f i j
  let pass1 := (List.range (m + 1)).map fun p =>
    (List.range (n + 1)).map fun j =>
      sumRangeZ (p + 1) fun i => ((g.getD i []).getD j 0) * ((m - i).choose (p - i) : ℤ)
  (List.range (m + 1)).map fun p =>
    let row := pass1.getD p []
    (List.range (n + 1)).map fun q =>
      sumRangeZ (q + 1) fun j => (row.getD j 0) * ((n - j).choose (q - j) : ℤ)

/-- Kernel-decidable positivity check over all `(p, q) ∈ [0..m] × [0..n]`. -/
def allPosBern2GridZ (m n : ℕ) (f : ℕ → ℕ → ℤ) : Bool :=
  (power2ToBern2GridZ m n f).all fun row => row.all fun v => decide (0 < v)

private theorem getD_map_range {α : Type*} (d : α) (n : ℕ) (f : ℕ → α) (k : ℕ) (hk : k < n) :
    ((List.range n).map f).getD k d = f k := by
  have hlen : k < ((List.range n).map f).length := by simp [hk]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen]

theorem power2ToBern2GridZ_getD (m n : ℕ) (f : ℕ → ℕ → ℤ) (p q : ℕ) (hp : p ≤ m) (hq : q ≤ n) :
    ((power2ToBern2GridZ m n f).getD p []).getD q 0 = power2ToBern2Z m n f p q := by
  unfold power2ToBern2GridZ
  dsimp only
  rw [getD_map_range _ (m + 1) _ p (by omega), getD_map_range _ (n + 1) _ q (by omega)]
  unfold power2ToBern2Z power1ToBern1Z
  refine sumRangeZ_congr fun j hj => ?_
  have hj' : j < n + 1 := by omega
  rw [getD_map_range _ (m + 1) _ p (by omega), getD_map_range _ (n + 1) _ j hj']
  congr 1
  refine sumRangeZ_congr fun i hi => ?_
  have hi' : i < m + 1 := by omega
  rw [getD_map_range _ (m + 1) _ i hi', getD_map_range _ (n + 1) _ j hj']

theorem allPosBern2GridZ_spec {m n : ℕ} {f : ℕ → ℕ → ℤ} (h : allPosBern2GridZ m n f = true)
    (p : Fin (m + 1)) (q : Fin (n + 1)) : 0 < power2ToBern2Z m n f p.1 q.1 := by
  have hgrid := List.all_eq_true.mp h
  have hp : p.1 < (power2ToBern2GridZ m n f).length := by
    simp [power2ToBern2GridZ, p.2]
  have hrow := List.all_eq_true.mp (hgrid _ (List.getElem_mem hp))
  have hq : q.1 < ((power2ToBern2GridZ m n f)[p.1]'hp).length := by
    simp [power2ToBern2GridZ, q.2]
  have hval := of_decide_eq_true (hrow _ (List.getElem_mem hq))
  have heq : ((power2ToBern2GridZ m n f)[p.1]'hp)[q.1]'hq = power2ToBern2Z m n f p.1 q.1 := by
    rw [← power2ToBern2GridZ_getD m n f p.1 q.1 (Nat.lt_succ_iff.mp p.2) (Nat.lt_succ_iff.mp q.2)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp, List.getElem?_eq_getElem hq]
  rwa [← heq]

theorem power1ToBern1Z_cast (d : ℕ) (c : ℕ → ℤ) (p : Fin (d + 1)) :
    (power1ToBern1Z d c p.1 : ℝ) =
      (d.choose p.1 : ℝ) * power1ToBern1 d (fun k => (c k.1 : ℝ)) p := by
  unfold power1ToBern1Z power1ToBern1
  rw [sumRangeZ_eq_sum, Int.cast_sum, Finset.mul_sum]
  dsimp only
  rw [Fin.sum_univ_eq_sum_range (fun k =>
    (d.choose p.1 : ℝ) * (if k ≤ p.1 then ((p.1.choose k : ℝ) / (d.choose k : ℝ)) * (c k : ℝ)
      else 0))]
  have hsub : Finset.range (p.1 + 1) ⊆ Finset.range (d + 1) :=
    Finset.range_mono (Nat.succ_le_succ (Nat.lt_succ_iff.mp p.2))
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Finset.mem_range] at hk
    have hkp : k ≤ p.1 := by omega
    have hkd : k ≤ d := le_trans hkp (Nat.lt_succ_iff.mp p.2)
    have hdk_pos : (0 : ℝ) < (d.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkd
    have hch : (d.choose p.1 : ℝ) * (p.1.choose k : ℝ) =
        (d.choose k : ℝ) * ((d - k).choose (p.1 - k) : ℝ) := by
      exact_mod_cast Nat.choose_mul (n := d) hkp
    simp only [hkp, ↓reduceIte]
    push_cast
    field_simp [hdk_pos.ne']
    linear_combination -(c k : ℝ) * hch
  · intro k _ hk
    simp only [Finset.mem_range] at hk
    split_ifs <;> [omega; simp]

theorem power2ToBern2Z_cast (m n : ℕ) (c : ℕ → ℕ → ℤ) (p : Fin (m + 1)) (q : Fin (n + 1)) :
    (power2ToBern2Z m n c p.1 q.1 : ℝ) =
      (m.choose p.1 : ℝ) * (n.choose q.1 : ℝ) *
        power2ToBern2 m n (fun i j => (c i.1 j.1 : ℝ)) p q := by
  unfold power2ToBern2Z power2ToBern2
  rw [power1ToBern1Z_cast n (fun j => power1ToBern1Z m (fun i => c i j) p.1) q]
  have hrow : power1ToBern1 n (fun j => (power1ToBern1Z m (fun i => c i j.1) p.1 : ℝ)) q =
      (m.choose p.1 : ℝ) *
        power1ToBern1 n (fun j => power1ToBern1 m (fun i => (c i.1 j.1 : ℝ)) p) q := by
    rw [power1ToBern1, power1ToBern1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [power1ToBern1Z_cast m (fun i => c i j.1) p]
    split_ifs <;> ring
  rw [hrow]; ring

/-- Pure-integer 2D Bernstein strict positivity criterion on `[sLo, sHi] × [eLo, eHi]`. -/
theorem rect_pos_of_power2Z_bern {sLo sHi eLo eHi : ℝ} (hs : sLo < sHi) (he : eLo < eHi)
    {m n : ℕ} {f : ℝ → ℝ → ℝ} (c : ℕ → ℕ → ℤ)
    (hpoly : ∀ u v : ℝ,
      f (sLo + (sHi - sLo) * u) (eLo + (eHi - eLo) * v) =
        ∑ i : Fin (m + 1), ∑ j : Fin (n + 1), (c i.1 j.1 : ℝ) * (u ^ i.1 * v ^ j.1))
    (hbern : allPosBern2GridZ m n c = true)
    {ds de : ℝ} (hs0 : sLo ≤ ds) (hs1 : ds ≤ sHi) (he0 : eLo ≤ de) (he1 : de ≤ eHi) :
    0 < f ds de := by
  have hq : ∀ p : Fin (m + 1), ∀ q : Fin (n + 1),
      0 < power2ToBern2Q m n (fun i j => (c i.1 j.1 : ℚ)) p q := by
    intro p q
    have hposZ : (0 : ℝ) < (power2ToBern2Z m n c p.1 q.1 : ℝ) := by
      exact_mod_cast allPosBern2GridZ_spec hbern p q
    rw [power2ToBern2Z_cast m n c p q] at hposZ
    have hm_pos : (0 : ℝ) < (m.choose p.1 : ℝ) := by
      exact_mod_cast Nat.choose_pos (Nat.lt_succ_iff.mp p.2)
    have hn_pos : (0 : ℝ) < (n.choose q.1 : ℝ) := by
      exact_mod_cast Nat.choose_pos (Nat.lt_succ_iff.mp q.2)
    have hposR : 0 < power2ToBern2 m n (fun i j => (c i.1 j.1 : ℝ)) p q := by
      by_contra hle
      push Not at hle
      have : (m.choose p.1 : ℝ) * (n.choose q.1 : ℝ) *
          power2ToBern2 m n (fun i j => (c i.1 j.1 : ℝ)) p q ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hm_pos.le hn_pos.le) hle
      linarith
    have hcast : (power2ToBern2Q m n (fun i j => (c i.1 j.1 : ℚ)) p q : ℝ) =
        power2ToBern2 m n (fun i j => (c i.1 j.1 : ℝ)) p q := by
      simpa using power2ToBern2Q_cast m n (fun i j => (c i.1 j.1 : ℚ)) p q
    rw [← hcast] at hposR
    exact_mod_cast hposR
  exact rect_pos_of_power2Q_bern (f := f) hs he (fun i j => (c i.1 j.1 : ℚ))
    (fun u v => by simpa using hpoly u v) hq hs0 hs1 he0 he1

/-- Dense integer univariate polynomial as a list `[c_0, c_1, ...]`. -/
abbrev PolyZ := List ℤ

def polyZHorner : PolyZ → ℝ → ℝ
  | [], _ => 0
  | c :: cs, t => (c : ℝ) + t * polyZHorner cs t

def polyZAdd : PolyZ → PolyZ → PolyZ
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => (a + b) :: polyZAdd as bs

def polyZScale (s : ℤ) (p : PolyZ) : PolyZ := p.map (s * ·)

def polyZMul : PolyZ → PolyZ → PolyZ
  | [], _ => []
  | a :: as, q => polyZAdd (polyZScale a q) (0 :: polyZMul as q)

theorem polyZHorner_add (p q : PolyZ) (t : ℝ) :
    polyZHorner (polyZAdd p q) t = polyZHorner p t + polyZHorner q t := by
  induction p generalizing q with
  | nil => simp [polyZAdd, polyZHorner]
  | cons a as ih =>
    cases q with
    | nil => simp [polyZAdd, polyZHorner]
    | cons b bs => simp only [polyZAdd, polyZHorner, ih bs, Int.cast_add]; ring

theorem polyZHorner_scale (s : ℤ) (p : PolyZ) (t : ℝ) :
    polyZHorner (polyZScale s p) t = (s : ℝ) * polyZHorner p t := by
  induction p with
  | nil => simp [polyZScale, polyZHorner]
  | cons a as ih =>
    change ((s * a : ℤ) : ℝ) + t * polyZHorner (polyZScale s as) t =
      (s : ℝ) * ((a : ℝ) + t * polyZHorner as t)
    rw [ih, Int.cast_mul]; ring

theorem polyZHorner_mul (p q : PolyZ) (t : ℝ) :
    polyZHorner (polyZMul p q) t = polyZHorner p t * polyZHorner q t := by
  induction p with
  | nil => simp [polyZMul, polyZHorner]
  | cons a as ih =>
    simp only [polyZMul, polyZHorner_add, polyZHorner_scale, polyZHorner, ih]
    simp only [Int.cast_zero, zero_add]; ring

theorem polyZAdd_length_le (p q : PolyZ) : (polyZAdd p q).length ≤ max p.length q.length := by
  induction p generalizing q with
  | nil => simp [polyZAdd]
  | cons a as ih =>
    cases q with
    | nil => simp [polyZAdd]
    | cons b bs => simp only [polyZAdd, List.length_cons]; have := ih bs; omega

theorem polyZScale_length (s : ℤ) (p : PolyZ) : (polyZScale s p).length = p.length := by
  simp [polyZScale]

theorem polyZHorner_eq_sum (p : PolyZ) (d : ℕ) (hd : p.length ≤ d + 1) (t : ℝ) :
    polyZHorner p t = ∑ k : Fin (d + 1), (p.getD k.1 0 : ℝ) * t ^ k.1 := by
  induction p generalizing d with
  | nil => simp [polyZHorner]
  | cons a as ih =>
    cases d with
    | zero =>
      cases as with
      | nil => simp [polyZHorner]
      | cons _ _ => simp at hd
    | succ d' =>
      have has : as.length ≤ d' + 1 := by simp at hd; omega
      rw [polyZHorner, ih d' has]
      conv_rhs => rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, List.getD_cons_zero,
        List.getD_cons_succ, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [pow_succ]; ring

/-- Rising factorial `(n + 1)(n + 2)⋯(n + k)` so `risingFactNat n n = (2n)! / n!`. -/
def risingFactNat (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => risingFactNat n k * (n + k + 1)

theorem risingFactNat_mul_factorial (n k : ℕ) :
    risingFactNat n k * n.factorial = (n + k).factorial := by
  induction k with
  | zero => simp [risingFactNat]
  | succ k ih =>
    rw [risingFactNat, mul_right_comm, ih, show n + (k + 1) = (n + k) + 1 by omega,
      Nat.factorial_succ]
    ring

/-- Integer falling-factorial polynomial `∏_{r=0}^{k-1} (scale * t + shift - r)`. -/
def descPochPolyZ (scale shift : ℤ) : ℕ → PolyZ
  | 0 => [1]
  | k + 1 => polyZMul (descPochPolyZ scale shift k) [shift - (k : ℤ), scale]

theorem polyZHorner_descPochPolyZ (scale shift : ℤ) (k : ℕ) (t : ℝ) :
    polyZHorner (descPochPolyZ scale shift k) t =
      descPochReal ((scale : ℝ) * t + (shift : ℝ)) k := by
  induction k with
  | zero => simp [descPochPolyZ, polyZHorner, descPochReal]
  | succ k ih =>
    simp only [descPochPolyZ, polyZHorner_mul, ih, descPochReal, polyZHorner]
    push_cast; ring

theorem descPochPolyZ_length_le (scale shift : ℤ) (k : ℕ) :
    (descPochPolyZ scale shift k).length ≤ k + 1 := by
  have hmul2 : ∀ (p : PolyZ) (c0 c1 : ℤ), (polyZMul p [c0, c1]).length ≤ p.length + 1 := by
    intro p c0 c1
    induction p with
    | nil => simp [polyZMul]
    | cons a as iha =>
      rw [polyZMul]
      have h := polyZAdd_length_le (polyZScale a [c0, c1]) (0 :: polyZMul as [c0, c1])
      rw [polyZScale_length, List.length_cons] at h
      simp only [List.length_cons, List.length_nil] at h ⊢
      omega
  induction k with
  | zero => simp [descPochPolyZ]
  | succ k ih =>
    rw [descPochPolyZ]
    have := hmul2 (descPochPolyZ scale shift k) (shift - (k : ℤ)) scale
    omega

/-- Exact integer polynomial `crossingDeriv a unitTaylor n m ∈ ℤ[a]`. -/
def unitCrossingPolyZ (n m : ℕ) : PolyZ :=
  let pref : ℤ := (-4 : ℤ) ^ n * (-2 : ℤ) ^ m * (risingFactNat n n : ℤ)
  polyZScale pref (polyZMul (descPochPolyZ 1 0 n) (descPochPolyZ 2 (-(2 * (n : ℤ))) m))

theorem polyZHorner_unitCrossingPolyZ (n m : ℕ) (a : ℝ) :
    polyZHorner (unitCrossingPolyZ n m) a = crossingDeriv a unitTaylor n m := by
  rw [← polyQHorner_unitCrossingPolyQ n m a]
  unfold unitCrossingPolyZ unitCrossingPolyQ
  rw [polyZHorner_scale, polyZHorner_mul, polyZHorner_descPochPolyZ, polyZHorner_descPochPolyZ,
    polyQHorner_scale, polyQHorner_mul, polyQHorner_descPochPolyQ, polyQHorner_descPochPolyQ]
  have hn_ne : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hrf : (risingFactNat n n : ℝ) * (n.factorial : ℝ) = ((2 * n).factorial : ℝ) := by
    have := risingFactNat_mul_factorial n n
    rw [← two_mul] at this
    exact_mod_cast this
  push_cast
  have h1 : (1 : ℝ) * a + 0 = a := by ring
  have h2 : (2 : ℝ) * a + -(2 * (n : ℝ)) = 2 * a - 2 * (n : ℝ) := by ring
  rw [h1, h2]
  field_simp [hn_ne]
  rw [← hrf]; ring

private theorem unitCrossingPolyZ_length_le (n m L : ℕ) (h : m + 2 * n ≤ L) :
    (unitCrossingPolyZ n m).length ≤ L + 1 := by
  unfold unitCrossingPolyZ
  rw [polyZScale_length]
  have h1 := descPochPolyZ_length_le 1 0 n
  have h2 := descPochPolyZ_length_le 2 (-(2 * (n : ℤ))) m
  have hmul : ∀ p q : PolyZ, p ≠ [] → q ≠ [] → (polyZMul p q).length ≤ p.length + q.length - 1 := by
    intro p q hp hq
    induction p with
    | nil => exact absurd rfl hp
    | cons a as ih =>
      cases as with
      | nil =>
        rw [polyZMul]
        have hadd := polyZAdd_length_le (polyZScale a q) [0]
        rw [polyZScale_length] at hadd
        have hqpos : 1 ≤ q.length := List.length_pos_of_ne_nil hq
        simp only [polyZMul, List.length_cons, List.length_nil] at hadd ⊢
        omega
      | cons a2 as2 =>
        have ih' := ih (by simp)
        rw [polyZMul]
        have hadd := polyZAdd_length_le (polyZScale a q) (0 :: polyZMul (a2 :: as2) q)
        rw [polyZScale_length, List.length_cons] at hadd
        have hqpos : 1 ≤ q.length := List.length_pos_of_ne_nil hq
        simp only [List.length_cons] at ih' ⊢
        omega
  have hne : ∀ s t k, descPochPolyZ s t k ≠ [] := by
    intro s t k
    induction k with
    | zero => simp [descPochPolyZ]
    | succ k ihk =>
      unfold descPochPolyZ
      cases h : descPochPolyZ s t k with
      | nil => exact absurd h ihk
      | cons a as => simp [polyZMul, polyZScale, polyZAdd]
  have hm := hmul (descPochPolyZ 1 0 n) (descPochPolyZ 2 (-(2 * (n : ℤ))) m)
    (hne 1 0 n) (hne 2 (-(2 * (n : ℤ))) m)
  omega

/-- Exact integer identity polynomial of a single crossing channel from an integer row list. -/
def identityPolyChZ (keys : List (ℕ × ℕ)) (αRow : List ℤ) : PolyZ :=
  (keys.zipIdx).foldr (fun ⟨nm, j⟩ acc =>
    let c := αRow.getD j 0
    if c == 0 then acc else polyZAdd (polyZScale c (unitCrossingPolyZ nm.1 nm.2)) acc) []

private theorem polyZHorner_foldr_zipIdx (keys : List (ℕ × ℕ)) (αRow : List ℤ) (k : ℕ) (a : ℝ) :
    polyZHorner ((keys.zipIdx k).foldr (fun ⟨nm, j⟩ acc =>
      let c := αRow.getD j 0
      if c == 0 then acc else polyZAdd (polyZScale c (unitCrossingPolyZ nm.1 nm.2)) acc) []) a =
    ∑ j : Fin keys.length,
      (αRow.getD (k + j.1) 0 : ℝ) * crossingDeriv a unitTaylor (keys.get j).1 (keys.get j).2 := by
  induction keys generalizing k with
  | nil => simp [polyZHorner]
  | cons nm rest ih =>
    rw [List.zipIdx_cons, List.foldr_cons]
    conv_rhs => dsimp only [List.length_cons]; rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, add_zero, Fin.val_succ, List.get_eq_getElem, List.getElem_cons_zero,
      List.getElem_cons_succ]
    have hrest := ih (k + 1)
    have hsum : ∑ x : Fin rest.length,
          (αRow.getD (k + (x.1 + 1)) 0 : ℝ) *
            crossingDeriv a unitTaylor rest[x.1].1 rest[x.1].2 =
        ∑ x : Fin rest.length,
          (αRow.getD (k + 1 + x.1) 0 : ℝ) *
            crossingDeriv a unitTaylor (rest.get x).1 (rest.get x).2 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [show k + (x.1 + 1) = k + 1 + x.1 by omega, List.get_eq_getElem]
    rw [hsum, ← hrest]
    by_cases hc : αRow.getD k 0 = 0
    · simp only [beq_iff_eq, hc, ↓reduceIte, Int.cast_zero, zero_mul, zero_add]
    · simp only [beq_iff_eq, hc, ↓reduceIte, polyZHorner_add, polyZHorner_scale,
        polyZHorner_unitCrossingPolyZ]

theorem polyZHorner_identityPolyChZ (keys : List (ℕ × ℕ)) (αRow : List ℤ) (a : ℝ) :
    polyZHorner (identityPolyChZ keys αRow) a =
      ∑ j : Fin keys.length,
        (αRow.getD j.1 0 : ℝ) * crossingDeriv a unitTaylor (keys.get j).1 (keys.get j).2 := by
  simpa [identityPolyChZ] using polyZHorner_foldr_zipIdx keys αRow 0 a

private theorem identityPolyChZ_length_le (L : ℕ) (keys : List (ℕ × ℕ))
    (hkeys : ∀ nm ∈ keys, nm.2 + 2 * nm.1 ≤ L) (αRow : List ℤ) :
    (identityPolyChZ keys αRow).length ≤ L + 1 := by
  unfold identityPolyChZ
  have hgen : ∀ (ks : List (ℕ × ℕ)) (k : ℕ),
      (∀ nm ∈ ks, nm.2 + 2 * nm.1 ≤ L) →
      ((ks.zipIdx k).foldr (fun ⟨nm, j⟩ acc =>
        let c := αRow.getD j 0
        if c == 0 then acc else polyZAdd (polyZScale c (unitCrossingPolyZ nm.1 nm.2)) acc)
        []).length ≤ L + 1 := by
    intro ks
    induction ks with
    | nil => intro k _; simp
    | cons nm rest ih =>
      intro k hks
      rw [List.zipIdx_cons, List.foldr_cons]
      have hih := ih (k + 1) (fun x hx => hks x (List.mem_cons_of_mem _ hx))
      dsimp only at hih ⊢
      split_ifs
      · exact hih
      · have h1 := polyZAdd_length_le (polyZScale (αRow.getD k 0) (unitCrossingPolyZ nm.1 nm.2))
          ((rest.zipIdx (k + 1)).foldr (fun x acc =>
            if (αRow.getD x.2 0 == 0) = true then acc
            else polyZAdd (polyZScale (αRow.getD x.2 0) (unitCrossingPolyZ x.1.1 x.1.2)) acc) [])
        rw [polyZScale_length] at h1
        have h2 := unitCrossingPolyZ_length_le nm.1 nm.2 L (hks nm List.mem_cons_self)
        exact h1.trans (max_le h2 hih)
  exact hgen keys 0 hkeys

/-- Scaled integer pull-back `(dDen)^L · p((c0 + c1 u + c2 v) / dDen)` in power basis. -/
def pullbackLinear2Z (L : ℕ) (p : PolyZ) (c0 c1 c2 dDen : ℤ) (i j : ℕ) : ℤ :=
  sumRangeZ (L + 1) fun deg =>
    if i + j ≤ deg then
      p.getD deg 0 * (dDen ^ (L - deg)) *
        ((deg.choose i : ℤ) * ((deg - i).choose j : ℤ)) *
        c0 ^ (deg - i - j) * c1 ^ i * c2 ^ j
    else 0

theorem sum_pullbackLinear2Z (L : ℕ) (p : PolyZ) (hp : p.length ≤ L + 1)
    (c0 c1 c2 dDen : ℤ) (hd : (dDen : ℝ) ≠ 0) (u v : ℝ) :
    ∑ i : Fin (L + 1), ∑ j : Fin (L + 1),
        (pullbackLinear2Z L p c0 c1 c2 dDen i.1 j.1 : ℝ) * (u ^ i.1 * v ^ j.1) =
      (dDen : ℝ) ^ L *
        polyZHorner p (((c0 : ℝ) + (c1 : ℝ) * u + (c2 : ℝ) * v) / (dDen : ℝ)) := by
  rw [polyZHorner_eq_sum p L hp, Finset.mul_sum]
  have hterm : ∀ deg : Fin (L + 1),
      (dDen : ℝ) ^ L * ((p.getD deg.1 0 : ℝ) *
        (((c0 : ℝ) + (c1 : ℝ) * u + (c2 : ℝ) * v) / (dDen : ℝ)) ^ deg.1) =
      ∑ i : Fin (L + 1), ∑ j : Fin (L + 1),
        (if i.1 + j.1 ≤ deg.1 then
          ((p.getD deg.1 0 * (dDen ^ (L - deg.1)) *
            ((deg.1.choose i.1 : ℤ) * ((deg.1 - i.1).choose j.1 : ℤ)) *
            c0 ^ (deg.1 - i.1 - j.1) * c1 ^ i.1 * c2 ^ j.1 : ℤ) : ℝ)
        else 0) * (u ^ i.1 * v ^ j.1) := by
    intro deg
    have hdeg_le : deg.1 ≤ L := Nat.lt_succ_iff.mp deg.2
    have hpow : (dDen : ℝ) ^ L *
        (((c0 : ℝ) + (c1 : ℝ) * u + (c2 : ℝ) * v) / (dDen : ℝ)) ^ deg.1 =
        (dDen : ℝ) ^ (L - deg.1) * ((c1 : ℝ) * u + ((c2 : ℝ) * v + (c0 : ℝ))) ^ deg.1 := by
      rw [div_pow]
      have hsplit : (dDen : ℝ) ^ L = (dDen : ℝ) ^ (L - deg.1) * (dDen : ℝ) ^ deg.1 := by
        rw [← pow_add, Nat.sub_add_cancel hdeg_le]
      rw [hsplit]
      have hne : (dDen : ℝ) ^ deg.1 ≠ 0 := pow_ne_zero deg.1 hd
      field_simp [hne]; ring
    have hL : (dDen : ℝ) ^ L * ((p.getD deg.1 0 : ℝ) *
        (((c0 : ℝ) + (c1 : ℝ) * u + (c2 : ℝ) * v) / (dDen : ℝ)) ^ deg.1) =
        (p.getD deg.1 0 : ℝ) * (dDen : ℝ) ^ (L - deg.1) *
          ((c1 : ℝ) * u + ((c2 : ℝ) * v + (c0 : ℝ))) ^ deg.1 := by
      rw [← mul_left_comm, hpow]; ring
    rw [hL, add_pow, Finset.mul_sum]
    have hRHS : ∑ i : Fin (L + 1), ∑ j : Fin (L + 1),
        (if i.1 + j.1 ≤ deg.1 then
          ((p.getD deg.1 0 * (dDen ^ (L - deg.1)) *
            ((deg.1.choose i.1 : ℤ) * ((deg.1 - i.1).choose j.1 : ℤ)) *
            c0 ^ (deg.1 - i.1 - j.1) * c1 ^ i.1 * c2 ^ j.1 : ℤ) : ℝ)
        else 0) * (u ^ i.1 * v ^ j.1) =
        ∑ i ∈ Finset.range (deg.1 + 1), ∑ j ∈ Finset.range (deg.1 - i + 1),
          ((p.getD deg.1 0 * (dDen ^ (L - deg.1)) *
            ((deg.1.choose i : ℤ) * ((deg.1 - i).choose j : ℤ)) *
            c0 ^ (deg.1 - i - j) * c1 ^ i * c2 ^ j : ℤ) : ℝ) * (u ^ i * v ^ j) := by
      rw [Fin.sum_univ_eq_sum_range (fun i => ∑ j : Fin (L + 1),
        (if i + j.1 ≤ deg.1 then
          ((p.getD deg.1 0 * (dDen ^ (L - deg.1)) *
            ((deg.1.choose i : ℤ) * ((deg.1 - i).choose j.1 : ℤ)) *
            c0 ^ (deg.1 - i - j.1) * c1 ^ i * c2 ^ j.1 : ℤ) : ℝ)
        else 0) * (u ^ i * v ^ j.1))]
      have hsub1 : Finset.range (deg.1 + 1) ⊆ Finset.range (L + 1) :=
        Finset.range_mono (by omega)
      rw [← Finset.sum_subset hsub1]
      · refine Finset.sum_congr rfl fun i hi => ?_
        simp only [Finset.mem_range] at hi
        rw [Fin.sum_univ_eq_sum_range (fun j =>
          (if i + j ≤ deg.1 then
            ((p.getD deg.1 0 * (dDen ^ (L - deg.1)) *
              ((deg.1.choose i : ℤ) * ((deg.1 - i).choose j : ℤ)) *
              c0 ^ (deg.1 - i - j) * c1 ^ i * c2 ^ j : ℤ) : ℝ)
          else 0) * (u ^ i * v ^ j))]
        have hsub2 : Finset.range (deg.1 - i + 1) ⊆ Finset.range (L + 1) :=
          Finset.range_mono (by omega)
        rw [← Finset.sum_subset hsub2]
        · refine Finset.sum_congr rfl fun j hj => ?_
          simp only [Finset.mem_range] at hj
          split_ifs <;> [rfl; omega]
        · intro j _ hj
          simp only [Finset.mem_range] at hj
          split_ifs <;> [omega; simp]
      · intro i _ hi
        simp only [Finset.mem_range] at hi
        refine Finset.sum_eq_zero fun j _ => ?_
        split_ifs <;> [omega; simp]
    rw [hRHS]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [add_pow, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast; ring
  simp_rw [hterm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold pullbackLinear2Z
  rw [sumRangeZ_eq_sum, Int.cast_sum, Finset.sum_mul]
  rw [Fin.sum_univ_eq_sum_range (fun deg =>
    (if i.1 + j.1 ≤ deg then
      ((p.getD deg 0 * (dDen ^ (L - deg)) *
        ((deg.choose i.1 : ℤ) * ((deg - i.1).choose j.1 : ℤ)) *
        c0 ^ (deg - i.1 - j.1) * c1 ^ i.1 * c2 ^ j.1 : ℤ) : ℝ)
    else 0) * (u ^ i.1 * v ^ j.1))]
  refine Finset.sum_congr rfl fun deg _ => ?_
  split_ifs <;> simp

/-- Scaled integer bidegree-`(L, L)` power-basis matrix of `(2 Dr)^L · Dα · (α · V_id)` pulled back
to `[sLoN/Dr, sHiN/Dr] × [eLoN/Dr, eHiN/Dr]`. -/
def identityPower2Z (L : ℕ) (α0 α1 α3 α4 : List ℤ) (sLoN sHiN eLoN eHiN : ℤ) (Dr : ℕ) :
    ℕ → ℕ → ℤ :=
  let p0 := identityPolyChZ (derivKeysOdd L) α0
  let p1 := identityPolyChZ (derivKeysOdd L) α1
  let p3 := identityPolyChZ (derivKeysOdd L) α3
  let p4 := identityPolyChZ (derivKeysEven L) α4
  let p34 := polyZAdd p3 p4
  let dDen : ℤ := 2 * (Dr : ℤ)
  let dsN := sHiN - sLoN
  let deN := eHiN - eLoN
  fun i j =>
    pullbackLinear2Z L p0 (2 * sLoN) (2 * dsN) 0 dDen i j +
    pullbackLinear2Z L p1 (2 * eLoN) 0 (2 * deN) dDen i j +
    pullbackLinear2Z L p34 (sLoN + eLoN) dsN deN dDen i j

/-- Fast 1D integer pull-back `(dDen)^L · p((c0 + c1 t) / dDen)` used for `σ` and `ε` channels. -/
def pullback1Z (L : ℕ) (p : PolyZ) (c0 c1 dDen : ℤ) (i : ℕ) : ℤ :=
  sumRangeZ (L + 1) fun deg =>
    if i ≤ deg then
      p.getD deg 0 * (dDen ^ (L - deg)) * (deg.choose i : ℤ) * c0 ^ (deg - i) * c1 ^ i
    else 0

/-- Fast total-degree-pruned 2D integer pull-back (`0` immediately when `L < i + j`). -/
def pullback2ZFast (L : ℕ) (p : PolyZ) (c0 c1 c2 dDen : ℤ) (i j : ℕ) : ℤ :=
  if i + j ≤ L then pullbackLinear2Z L p c0 c1 c2 dDen i j else 0

/-- Pre-evaluated identity power-basis matrix taking precomputed univariate polynomials
`p0, p1, p34` so WHNF evaluates `identityPolyChZ` once instead of `(L + 1)²` times. -/
def identityPower2ZFromPolys (L : ℕ) (p0 p1 p34 : PolyZ) (sLoN sHiN eLoN eHiN : ℤ) (Dr : ℕ) :
    ℕ → ℕ → ℤ :=
  let dDen : ℤ := 2 * (Dr : ℤ)
  let dsN := sHiN - sLoN
  let deN := eHiN - eLoN
  fun i j =>
    (if j == 0 then pullback1Z L p0 (2 * sLoN) (2 * dsN) dDen i else 0) +
    (if i == 0 then pullback1Z L p1 (2 * eLoN) (2 * deN) dDen j else 0) +
    pullback2ZFast L p34 (sLoN + eLoN) dsN deN dDen i j

/-- Fast single-pass kernel-decidable 2D Bernstein positivity check for `α · V_id`. -/
def allPosIdentityBern2Z (L : ℕ) (α0 α1 α3 α4 : List ℤ) (sLoN sHiN eLoN eHiN : ℤ) (Dr : ℕ) :
    Bool :=
  let p0 := identityPolyChZ (derivKeysOdd L) α0
  let p1 := identityPolyChZ (derivKeysOdd L) α1
  let p34 := polyZAdd (identityPolyChZ (derivKeysOdd L) α3) (identityPolyChZ (derivKeysEven L) α4)
  allPosBern2GridZ L L (identityPower2ZFromPolys L p0 p1 p34 sLoN sHiN eLoN eHiN Dr)

private theorem pullback1Z_eq_right (L : ℕ) (p : PolyZ) (c0 c1 dDen : ℤ) (i j : ℕ) :
    (if j == 0 then pullback1Z L p c0 c1 dDen i else 0) =
      pullbackLinear2Z L p c0 c1 0 dDen i j := by
  cases j with
  | zero =>
    simp only [beq_self_eq_true, ↓reduceIte, pullback1Z, pullbackLinear2Z]
    refine sumRangeZ_congr fun deg _ => ?_
    simp [Nat.choose_zero_right]
  | succ j' =>
    simp only [beq_iff_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      pullbackLinear2Z]
    rw [sumRangeZ_eq_sum]
    symm
    refine Finset.sum_eq_zero fun deg _ => ?_
    split_ifs <;> simp

private theorem pullback1Z_eq_left (L : ℕ) (p : PolyZ) (c0 c2 dDen : ℤ) (i j : ℕ) :
    (if i == 0 then pullback1Z L p c0 c2 dDen j else 0) =
      pullbackLinear2Z L p c0 0 c2 dDen i j := by
  cases i with
  | zero =>
    simp only [beq_self_eq_true, ↓reduceIte, pullback1Z, pullbackLinear2Z]
    refine sumRangeZ_congr fun deg _ => ?_
    simp
  | succ i' =>
    simp only [beq_iff_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      pullbackLinear2Z]
    rw [sumRangeZ_eq_sum]
    symm
    refine Finset.sum_eq_zero fun deg _ => ?_
    split_ifs <;> simp

private theorem pullback2ZFast_eq (L : ℕ) (p : PolyZ) (c0 c1 c2 dDen : ℤ) (i j : ℕ) :
    pullback2ZFast L p c0 c1 c2 dDen i j = pullbackLinear2Z L p c0 c1 c2 dDen i j := by
  unfold pullback2ZFast
  split_ifs with h
  · rfl
  · unfold pullbackLinear2Z
    rw [sumRangeZ_eq_sum]
    symm
    refine Finset.sum_eq_zero fun deg hdeg => ?_
    simp only [Finset.mem_range] at hdeg
    split_ifs <;> [omega; rfl]

private theorem identityPower2ZFromPolys_eq (L : ℕ) (α0 α1 α3 α4 : List ℤ)
    (sLoN sHiN eLoN eHiN : ℤ) (Dr : ℕ) :
    identityPower2ZFromPolys L (identityPolyChZ (derivKeysOdd L) α0)
      (identityPolyChZ (derivKeysOdd L) α1)
      (polyZAdd (identityPolyChZ (derivKeysOdd L) α3) (identityPolyChZ (derivKeysEven L) α4))
      sLoN sHiN eLoN eHiN Dr =
    identityPower2Z L α0 α1 α3 α4 sLoN sHiN eLoN eHiN Dr := by
  funext i j
  unfold identityPower2ZFromPolys identityPower2Z
  rw [pullback1Z_eq_right, pullback1Z_eq_left, pullback2ZFast_eq]

/-- Real mixed-correlator functional defined by 5 integer lists with shared denominator `Dα`. -/
noncomputable def mixedVecOfIntList (L : ℕ) (Dα : ℕ) (αList : Fin 5 → List ℤ) : MixedVecL L :=
  fun e j => ((αList e).getD j.1 0 : ℝ) / (Dα : ℝ)

/-- **Kernel-fast pure-`ℤ` arbitrary-`Λ` identity positivity theorem (`by decide` at `Λ = 15`):**
verifying `allPosIdentityBern2Z L (αList 0) (αList 1) (αList 3) (αList 4) ... = true` purely in `ℤ`
certifies `0 < α · V_id(ds, de)` on the entire rectangle `[sLoN/Dr, sHiN/Dr] × [eLoN/Dr, eHiN/Dr]`.
-/
theorem mixedPairL_identity_pos_of_bern2Z (L : ℕ) (hL : Odd L)
    (Dα Dr : ℕ) (hDα : 0 < Dα) (hDr : 0 < Dr)
    (αList : Fin 5 → List ℤ) (sLoN sHiN eLoN eHiN : ℤ)
    (hs : sLoN < sHiN) (he : eLoN < eHiN)
    (hbern : allPosIdentityBern2Z L (αList 0) (αList 1) (αList 3) (αList 4)
      sLoN sHiN eLoN eHiN Dr = true)
    {ds de : ℝ}
    (hs0 : (sLoN : ℝ) / (Dr : ℝ) ≤ ds) (hs1 : ds ≤ (sHiN : ℝ) / (Dr : ℝ))
    (he0 : (eLoN : ℝ) / (Dr : ℝ) ≤ de) (he1 : de ≤ (eHiN : ℝ) / (Dr : ℝ)) :
    0 < mixedPairL (mixedVecOfIntList L Dα αList) (mixedIdentityVecL L hL ds de) := by
  have hbern' : allPosBern2GridZ L L
      (identityPower2Z L (αList 0) (αList 1) (αList 3) (αList 4)
        sLoN sHiN eLoN eHiN Dr) = true := by
    dsimp only [allPosIdentityBern2Z] at hbern
    rwa [identityPower2ZFromPolys_eq] at hbern
  have hDr_pos : (0 : ℝ) < (Dr : ℝ) := by exact_mod_cast hDr
  have hDα_pos : (0 : ℝ) < (Dα : ℝ) := by exact_mod_cast hDα
  have hs' : (sLoN : ℝ) / (Dr : ℝ) < (sHiN : ℝ) / (Dr : ℝ) :=
    div_lt_div_of_pos_right (by exact_mod_cast hs) hDr_pos
  have he' : (eLoN : ℝ) / (Dr : ℝ) < (eHiN : ℝ) / (Dr : ℝ) :=
    div_lt_div_of_pos_right (by exact_mod_cast he) hDr_pos
  have hdDen_pos : (0 : ℝ) < ((2 * (Dr : ℤ) : ℤ) : ℝ) := by push_cast; linarith
  have hscale_pos : (0 : ℝ) < ((2 * (Dr : ℤ) : ℤ) : ℝ) ^ L * (Dα : ℝ) :=
    mul_pos (pow_pos hdDen_pos L) hDα_pos
  have hpoly : ∀ u v : ℝ,
      ((2 * (Dr : ℤ) : ℤ) : ℝ) ^ L * (Dα : ℝ) *
        mixedPairL (mixedVecOfIntList L Dα αList)
          (mixedIdentityVecL L hL
            ((sLoN : ℝ) / (Dr : ℝ) + ((sHiN : ℝ) / (Dr : ℝ) - (sLoN : ℝ) / (Dr : ℝ)) * u)
            ((eLoN : ℝ) / (Dr : ℝ) + ((eHiN : ℝ) / (Dr : ℝ) - (eLoN : ℝ) / (Dr : ℝ)) * v)) =
      ∑ i : Fin (L + 1), ∑ j : Fin (L + 1),
        (identityPower2Z L (αList 0) (αList 1) (αList 3) (αList 4)
          sLoN sHiN eLoN eHiN Dr i.1 j.1 : ℝ) * (u ^ i.1 * v ^ j.1) := by
    intro u v
    set s0 : ℝ := (sLoN : ℝ) / (Dr : ℝ) + ((sHiN : ℝ) / (Dr : ℝ) - (sLoN : ℝ) / (Dr : ℝ)) * u
    set e0 : ℝ := (eLoN : ℝ) / (Dr : ℝ) + ((eHiN : ℝ) / (Dr : ℝ) - (eLoN : ℝ) / (Dr : ℝ)) * v
    set p0 := identityPolyChZ (derivKeysOdd L) (αList 0)
    set p1 := identityPolyChZ (derivKeysOdd L) (αList 1)
    set p3 := identityPolyChZ (derivKeysOdd L) (αList 3)
    set p4 := identityPolyChZ (derivKeysEven L) (αList 4)
    set p34 := polyZAdd p3 p4
    have hp0 : p0.length ≤ L + 1 :=
      identityPolyChZ_length_le L _ (fun _ => mem_derivKeysOdd_bound) _
    have hp1 : p1.length ≤ L + 1 :=
      identityPolyChZ_length_le L _ (fun _ => mem_derivKeysOdd_bound) _
    have hp3 : p3.length ≤ L + 1 :=
      identityPolyChZ_length_le L _ (fun _ => mem_derivKeysOdd_bound) _
    have hp4 : p4.length ≤ L + 1 :=
      identityPolyChZ_length_le L _ (fun _ => mem_derivKeysEven_bound) _
    have hp34 : p34.length ≤ L + 1 := (polyZAdd_length_le p3 p4).trans (max_le hp3 hp4)
    have hRHS : ∑ i : Fin (L + 1), ∑ j : Fin (L + 1),
          (identityPower2Z L (αList 0) (αList 1) (αList 3) (αList 4)
            sLoN sHiN eLoN eHiN Dr i.1 j.1 : ℝ) * (u ^ i.1 * v ^ j.1) =
        ((2 * (Dr : ℤ) : ℤ) : ℝ) ^ L *
          (polyZHorner p0 ((((2 * sLoN : ℤ) : ℝ) + ((2 * (sHiN - sLoN) : ℤ) : ℝ) * u +
              ((0 : ℤ) : ℝ) * v) / ((2 * (Dr : ℤ) : ℤ) : ℝ)) +
           polyZHorner p1 ((((2 * eLoN : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * u +
              ((2 * (eHiN - eLoN) : ℤ) : ℝ) * v) / ((2 * (Dr : ℤ) : ℤ) : ℝ)) +
           polyZHorner p34 ((((sLoN + eLoN : ℤ) : ℝ) + ((sHiN - sLoN : ℤ) : ℝ) * u +
              ((eHiN - eLoN : ℤ) : ℝ) * v) / ((2 * (Dr : ℤ) : ℤ) : ℝ))) := by
      unfold identityPower2Z
      conv_lhs => simp only [Int.cast_add, add_mul, Finset.sum_add_distrib]
      rw [sum_pullbackLinear2Z L p0 hp0 _ _ _ _ hdDen_pos.ne',
        sum_pullbackLinear2Z L p1 hp1 _ _ _ _ hdDen_pos.ne',
        sum_pullbackLinear2Z L p34 hp34 _ _ _ _ hdDen_pos.ne']
      ring
    rw [hRHS]
    have hs_eq : ((((2 * sLoN : ℤ) : ℝ) + ((2 * (sHiN - sLoN) : ℤ) : ℝ) * u +
        ((0 : ℤ) : ℝ) * v) / ((2 * (Dr : ℤ) : ℤ) : ℝ)) = s0 := by
      simp only [s0]; push_cast; field_simp [hDr_pos.ne']; ring
    have he_eq : ((((2 * eLoN : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * u +
        ((2 * (eHiN - eLoN) : ℤ) : ℝ) * v) / ((2 * (Dr : ℤ) : ℤ) : ℝ)) = e0 := by
      simp only [e0]; push_cast; field_simp [hDr_pos.ne']; ring
    have hsig_eq : ((((sLoN + eLoN : ℤ) : ℝ) + ((sHiN - sLoN : ℤ) : ℝ) * u +
        ((eHiN - eLoN : ℤ) : ℝ) * v) / ((2 * (Dr : ℤ) : ℤ) : ℝ)) = (s0 + e0) / 2 := by
      simp only [s0, e0]; push_cast; field_simp [hDr_pos.ne']; ring
    rw [hs_eq, he_eq, hsig_eq, polyZHorner_add,
      polyZHorner_identityPolyChZ, polyZHorner_identityPolyChZ,
      polyZHorner_identityPolyChZ, polyZHorner_identityPolyChZ]
    have hpair : (Dα : ℝ) * mixedPairL (mixedVecOfIntList L Dα αList)
          (mixedIdentityVecL L hL s0 e0) =
        ∑ j : Fin (derivKeysOdd L).length,
          ((αList 0).getD j.1 0 : ℝ) *
            crossingDeriv s0 unitTaylor ((derivKeysOdd L).get j).1 ((derivKeysOdd L).get j).2 +
        ∑ j : Fin (derivKeysOdd L).length,
          ((αList 1).getD j.1 0 : ℝ) *
            crossingDeriv e0 unitTaylor ((derivKeysOdd L).get j).1 ((derivKeysOdd L).get j).2 +
        (∑ j : Fin (derivKeysOdd L).length,
          ((αList 3).getD j.1 0 : ℝ) * crossingDeriv ((s0 + e0) / 2) unitTaylor
            ((derivKeysOdd L).get j).1 ((derivKeysOdd L).get j).2 +
        ∑ j : Fin (derivKeysEven L).length,
          ((αList 4).getD j.1 0 : ℝ) * crossingDeriv ((s0 + e0) / 2) unitTaylor
            ((derivKeysEven L).get j).1 ((derivKeysEven L).get j).2) := by
      unfold mixedPairL mixedVecOfIntList
      rw [Fin.sum_univ_five]
      simp only [mixedIdentityVecL, oddCrossingVecL, evenCrossingVecL, mul_zero,
        Finset.sum_const_zero, add_zero, mul_add, Finset.mul_sum]
      have hdiv : ∀ (c x : ℝ), (Dα : ℝ) * (c / (Dα : ℝ) * x) = c * x := fun c x => by
        field_simp [hDα_pos.ne']
      simp_rw [hdiv]
      have h4 : ∑ j : Fin (nCompL L),
          ((αList 4).getD j.1 0 : ℝ) * crossingDeriv ((s0 + e0) / 2) unitTaylor
            ((derivKeysEven L).get (j.cast (derivKeysEven_length_eq_odd hL).symm)).1
            ((derivKeysEven L).get (j.cast (derivKeysEven_length_eq_odd hL).symm)).2 =
          ∑ k : Fin (derivKeysEven L).length,
            ((αList 4).getD k.1 0 : ℝ) * crossingDeriv ((s0 + e0) / 2) unitTaylor
              ((derivKeysEven L).get k).1 ((derivKeysEven L).get k).2 := by
        refine Fintype.sum_equiv (finCongr (derivKeysEven_length_eq_odd hL).symm) _ _ fun j => ?_
        simp [finCongr]
      rw [h4]; ring
    rw [mul_assoc, hpair]
  have hscaled := rect_pos_of_power2Z_bern
    (f := fun ds de => ((2 * (Dr : ℤ) : ℤ) : ℝ) ^ L * (Dα : ℝ) *
      mixedPairL (mixedVecOfIntList L Dα αList) (mixedIdentityVecL L hL ds de))
    hs' he' _ hpoly hbern' hs0 hs1 he0 he1
  exact pos_of_mul_pos_right hscaled hscale_pos.le

/-- Pure-integer element `a + b √2 ∈ ℤ[√2]` for kernel-fast `by decide` tail positivity. -/
structure ZSqrt2 where
  a : ℤ
  b : ℤ
  deriving DecidableEq, Repr

namespace ZSqrt2

noncomputable def toReal (z : ZSqrt2) : ℝ := (z.a : ℝ) + (z.b : ℝ) * Real.sqrt 2

def zero : ZSqrt2 := ⟨0, 0⟩
def add (x y : ZSqrt2) : ZSqrt2 := ⟨x.a + y.a, x.b + y.b⟩
def smulInt (c : ℤ) (z : ZSqrt2) : ZSqrt2 := ⟨c * z.a, c * z.b⟩

/-- Exact kernel-decidable nonnegativity test `a + b √2 ≥ 0` in pure `ℤ`. -/
def isNonneg (z : ZSqrt2) : Bool :=
  if 0 ≤ z.a then
    if 0 ≤ z.b then true else decide (2 * z.b * z.b ≤ z.a * z.a)
  else
    if 0 ≤ z.b then decide (z.a * z.a ≤ 2 * z.b * z.b) else false

theorem toReal_nonneg_of_isNonneg {z : ZSqrt2} (h : z.isNonneg = true) : 0 ≤ z.toReal := by
  have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  unfold isNonneg at h
  unfold toReal
  by_cases ha : 0 ≤ z.a
  · simp only [ha, ↓reduceIte] at h
    by_cases hb : 0 ≤ z.b
    · have ha' : (0 : ℝ) ≤ (z.a : ℝ) := by exact_mod_cast ha
      have hb' : (0 : ℝ) ≤ (z.b : ℝ) := by exact_mod_cast hb
      nlinarith
    · simp only [hb, ↓reduceIte, decide_eq_true_eq] at h
      have ha' : (0 : ℝ) ≤ (z.a : ℝ) := by exact_mod_cast ha
      have hb' : (z.b : ℝ) < 0 := by exact_mod_cast lt_of_not_ge hb
      have hsq' : 2 * (z.b : ℝ) * (z.b : ℝ) ≤ (z.a : ℝ) * (z.a : ℝ) := by exact_mod_cast h
      by_contra hlt
      push Not at hlt
      have h1 : 0 < (z.a : ℝ) - (z.b : ℝ) * Real.sqrt 2 := by nlinarith
      have h2 := mul_neg_of_pos_of_neg h1 hlt
      nlinarith [hsq]
  · simp only [ha, ↓reduceIte] at h
    by_cases hb : 0 ≤ z.b
    · simp only [hb, ↓reduceIte, decide_eq_true_eq] at h
      have ha' : (z.a : ℝ) < 0 := by exact_mod_cast lt_of_not_ge ha
      have hb' : (0 : ℝ) ≤ (z.b : ℝ) := by exact_mod_cast hb
      have hsq' : (z.a : ℝ) * (z.a : ℝ) ≤ 2 * (z.b : ℝ) * (z.b : ℝ) := by exact_mod_cast h
      by_contra hlt
      push Not at hlt
      have h1 : 0 < (z.b : ℝ) * Real.sqrt 2 - (z.a : ℝ) := by nlinarith
      have h2 := mul_neg_of_pos_of_neg h1 hlt
      nlinarith [hsq]
    · simp [hb] at h

@[simp] theorem toReal_zero : zero.toReal = 0 := by simp [toReal, zero]

@[simp] theorem toReal_add (x y : ZSqrt2) : (add x y).toReal = x.toReal + y.toReal := by
  simp only [toReal, add]; push_cast; ring

@[simp] theorem toReal_smulInt (c : ℤ) (z : ZSqrt2) :
    (smulInt c z).toReal = (c : ℝ) * z.toReal := by
  simp only [toReal, smulInt]; push_cast; ring

end ZSqrt2

/-- Structural sum in `ZSqrt2`. -/
def sumRangeZSqrt2 : ℕ → (ℕ → ZSqrt2) → ZSqrt2
  | 0, _ => ZSqrt2.zero
  | k + 1, f => ZSqrt2.add (sumRangeZSqrt2 k f) (f k)

theorem sumRangeZSqrt2_toReal (n : ℕ) (f : ℕ → ZSqrt2) :
    (sumRangeZSqrt2 n f).toReal = ∑ k ∈ Finset.range n, (f k).toReal := by
  induction n with
  | zero => simp [sumRangeZSqrt2]
  | succ k ih => rw [sumRangeZSqrt2, ZSqrt2.toReal_add, Finset.sum_range_succ, ih]

/-- Evaluation of a bivariate polynomial over `ℤ[√2]` at `(C, p) : ℝ × ℝ`. -/
noncomputable def evalPoly2ZSqrt2 (dC dp : ℕ) (a : ℕ → ℕ → ZSqrt2) (C p : ℝ) : ℝ :=
  ∑ i : Fin (dC + 1), ∑ j : Fin (dp + 1), (a i.1 j.1).toReal * (C ^ i.1 * p ^ j.1)

/-- Scaled 1D shift `Dt^d · shift(a, t0N/Dt)_r` in `ℤ[√2]`. -/
def shiftPoly1ZSqrt2 (d : ℕ) (a : ℕ → ZSqrt2) (t0N : ℤ) (Dt : ℕ) (r : ℕ) : ZSqrt2 :=
  sumRangeZSqrt2 (d + 1) fun k =>
    if r ≤ k then
      ZSqrt2.smulInt ((k.choose r : ℤ) * t0N ^ (k - r) * (Dt : ℤ) ^ (d - (k - r))) (a k)
    else ZSqrt2.zero

/-- Scaled 2D shift `DC^dC · Dp^dp · shift2(a, C0N/DC, p0N/Dp)_{r, s}` in `ℤ[√2]`. -/
def shiftPoly2ZSqrt2 (dC dp : ℕ) (a : ℕ → ℕ → ZSqrt2) (C0N p0N : ℤ) (DC Dp : ℕ) (r s : ℕ) :
    ZSqrt2 :=
  shiftPoly1ZSqrt2 dp (fun j => shiftPoly1ZSqrt2 dC (fun i => a i j) C0N DC r) p0N Dp s

/-- Kernel-decidable 2D shifted nonnegativity check in pure `ℤ[√2]`. -/
def allNonnegShift2ZSqrt2 (dC dp : ℕ) (a : ℕ → ℕ → ZSqrt2) (C0N p0N : ℤ) (DC Dp : ℕ) : Bool :=
  (List.range (dC + 1)).all fun r =>
    (List.range (dp + 1)).all fun s =>
      (shiftPoly2ZSqrt2 dC dp a C0N p0N DC Dp r s).isNonneg

private theorem evalPoly1ZSqrt2_shift (d : ℕ) (a : ℕ → ZSqrt2) (t0N : ℤ) (Dt : ℕ)
    (hDt : (Dt : ℝ) ≠ 0) (t : ℝ) :
    (Dt : ℝ) ^ d * ∑ k : Fin (d + 1), (a k.1).toReal * t ^ k.1 =
      ∑ r : Fin (d + 1),
        (shiftPoly1ZSqrt2 d a t0N Dt r.1).toReal * (t - (t0N : ℝ) / (Dt : ℝ)) ^ r.1 := by
  rw [Finset.mul_sum]
  have hL : ∀ k : Fin (d + 1),
      (Dt : ℝ) ^ d * ((a k.1).toReal * t ^ k.1) =
      ∑ r : Fin (d + 1),
        (if r.1 ≤ k.1 then
          (((k.1.choose r.1 : ℤ) * t0N ^ (k.1 - r.1) * (Dt : ℤ) ^ (d - (k.1 - r.1)) : ℤ) : ℝ) *
            (a k.1).toReal
        else 0) * (t - (t0N : ℝ) / (Dt : ℝ)) ^ r.1 := by
    intro k
    have ht : t ^ k.1 = ((t - (t0N : ℝ) / (Dt : ℝ)) + (t0N : ℝ) / (Dt : ℝ)) ^ k.1 := by ring_nf
    rw [ht, add_pow, Finset.mul_sum, Finset.mul_sum]
    rw [Fin.sum_univ_eq_sum_range (fun r =>
      (if r ≤ k.1 then
        (((k.1.choose r : ℤ) * t0N ^ (k.1 - r) * (Dt : ℤ) ^ (d - (k.1 - r)) : ℤ) : ℝ) *
          (a k.1).toReal
      else 0) * (t - (t0N : ℝ) / (Dt : ℝ)) ^ r)]
    have hsub : Finset.range (k.1 + 1) ⊆ Finset.range (d + 1) :=
      Finset.range_mono (Nat.succ_le_succ (Nat.lt_succ_iff.mp k.2))
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun r hr => ?_
      simp only [Finset.mem_range] at hr
      have hkr_le : k.1 - r ≤ d := by have := Nat.lt_succ_iff.mp k.2; omega
      split_ifs <;> [skip; omega]
      rw [div_pow]
      have hsplit : (Dt : ℝ) ^ d = (Dt : ℝ) ^ (d - (k.1 - r)) * (Dt : ℝ) ^ (k.1 - r) := by
        rw [← pow_add, Nat.sub_add_cancel hkr_le]
      rw [hsplit]
      have hne : (Dt : ℝ) ^ (k.1 - r) ≠ 0 := pow_ne_zero _ hDt
      push_cast; field_simp [hne]
    · intro r _ hr
      simp only [Finset.mem_range] at hr
      split_ifs <;> [omega; simp]
  simp_rw [hL]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  unfold shiftPoly1ZSqrt2
  rw [sumRangeZSqrt2_toReal, Finset.sum_mul]
  rw [Fin.sum_univ_eq_sum_range (fun k =>
    (if r.1 ≤ k then
      (((k.choose r.1 : ℤ) * t0N ^ (k - r.1) * (Dt : ℤ) ^ (d - (k - r.1)) : ℤ) : ℝ) *
        (a k).toReal
    else 0) * (t - (t0N : ℝ) / (Dt : ℝ)) ^ r.1)]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp

/-- **Kernel-fast bivariate infinite-tail positivity in pure `ℤ[√2]` (`by decide`):**
certifies `0 ≤ evalPoly2ZSqrt2 dC dp a C p` for all `C ≥ C0N/DC` and `p ≥ p0N/Dp`. -/
theorem evalPoly2ZSqrt2_nonneg_of_shifted {dC dp : ℕ} (a : ℕ → ℕ → ZSqrt2)
    (C0N p0N : ℤ) (DC Dp : ℕ) (hDC : 0 < DC) (hDp : 0 < Dp)
    (h : allNonnegShift2ZSqrt2 dC dp a C0N p0N DC Dp = true)
    {C p : ℝ} (hC : (C0N : ℝ) / (DC : ℝ) ≤ C) (hp : (p0N : ℝ) / (Dp : ℝ) ≤ p) :
    0 ≤ evalPoly2ZSqrt2 dC dp a C p := by
  have hDC_pos : (0 : ℝ) < (DC : ℝ) := by exact_mod_cast hDC
  have hDp_pos : (0 : ℝ) < (Dp : ℝ) := by exact_mod_cast hDp
  have hscale_pos : (0 : ℝ) < (Dp : ℝ) ^ dp * (DC : ℝ) ^ dC :=
    mul_pos (pow_pos hDp_pos dp) (pow_pos hDC_pos dC)
  have hshift : (Dp : ℝ) ^ dp * (DC : ℝ) ^ dC * evalPoly2ZSqrt2 dC dp a C p =
      ∑ r : Fin (dC + 1), ∑ s : Fin (dp + 1),
        (shiftPoly2ZSqrt2 dC dp a C0N p0N DC Dp r.1 s.1).toReal *
          ((C - (C0N : ℝ) / (DC : ℝ)) ^ r.1 * (p - (p0N : ℝ) / (Dp : ℝ)) ^ s.1) := by
    have h1 : (DC : ℝ) ^ dC * evalPoly2ZSqrt2 dC dp a C p =
        ∑ j : Fin (dp + 1),
          ((DC : ℝ) ^ dC * ∑ i : Fin (dC + 1), (a i.1 j.1).toReal * C ^ i.1) * p ^ j.1 := by
      unfold evalPoly2ZSqrt2
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [mul_assoc, h1]
    conv_lhs =>
      arg 2; arg 2; ext j
      rw [evalPoly1ZSqrt2_shift dC (fun i => a i j.1) C0N DC hDC_pos.ne' C, Finset.sum_mul]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have h2 : (Dp : ℝ) ^ dp * ∑ j : Fin (dp + 1),
          (shiftPoly1ZSqrt2 dC (fun i => a i j.1) C0N DC r.1).toReal *
            (C - (C0N : ℝ) / (DC : ℝ)) ^ r.1 * p ^ j.1 =
        ((Dp : ℝ) ^ dp * ∑ j : Fin (dp + 1),
          (shiftPoly1ZSqrt2 dC (fun i => a i j.1) C0N DC r.1).toReal * p ^ j.1) *
            (C - (C0N : ℝ) / (DC : ℝ)) ^ r.1 := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [h2, evalPoly1ZSqrt2_shift dp (fun j => shiftPoly1ZSqrt2 dC (fun i => a i j) C0N DC r.1)
      p0N Dp hDp_pos.ne' p, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    unfold shiftPoly2ZSqrt2; ring
  have hnn : 0 ≤ (Dp : ℝ) ^ dp * (DC : ℝ) ^ dC * evalPoly2ZSqrt2 dC dp a C p := by
    rw [hshift]
    have hall := List.all_eq_true.mp h
    refine Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun s _ => ?_
    have hr_mem : r.1 ∈ List.range (dC + 1) := List.mem_range.mpr r.2
    have hs_mem : s.1 ∈ List.range (dp + 1) := List.mem_range.mpr s.2
    have hok := List.all_eq_true.mp (hall r.1 hr_mem) s.1 hs_mem
    exact mul_nonneg (ZSqrt2.toReal_nonneg_of_isNonneg hok)
      (mul_nonneg (pow_nonneg (by linarith) r.1) (pow_nonneg (by linarith) s.1))
  exact nonneg_of_mul_nonneg_right hnn hscale_pos

/-- **Kernel-fast `2 × 2` PSD asymptotic tail criterion in pure `ℤ[√2]` (`by decide`):**
for `ℤ₂`-even blocks on `C ≥ C0N/DC, p ≥ p0N/Dp`. -/
theorem quadForm_nonneg_of_shifted_poly2Z {dC dp dC2 dp2 : ℕ}
    (m11 m12 m22 detP : ℕ → ℕ → ZSqrt2)
    (C0N p0N : ℤ) (DC Dp : ℕ) (hDC : 0 < DC) (hDp : 0 < Dp)
    (hdet_eq : ∀ C p : ℝ,
      evalPoly2ZSqrt2 dC dp m11 C p * evalPoly2ZSqrt2 dC dp m22 C p -
        (evalPoly2ZSqrt2 dC dp m12 C p) ^ 2 = evalPoly2ZSqrt2 dC2 dp2 detP C p)
    (h11 : allNonnegShift2ZSqrt2 dC dp m11 C0N p0N DC Dp = true)
    (h22 : allNonnegShift2ZSqrt2 dC dp m22 C0N p0N DC Dp = true)
    (hdet : allNonnegShift2ZSqrt2 dC2 dp2 detP C0N p0N DC Dp = true)
    {C p : ℝ} (hC : (C0N : ℝ) / (DC : ℝ) ≤ C) (hp : (p0N : ℝ) / (Dp : ℝ) ≤ p) (x y : ℝ) :
    0 ≤ x ^ 2 * evalPoly2ZSqrt2 dC dp m11 C p + 2 * x * y * evalPoly2ZSqrt2 dC dp m12 C p +
      y ^ 2 * evalPoly2ZSqrt2 dC dp m22 C p := by
  have hm11 := evalPoly2ZSqrt2_nonneg_of_shifted m11 C0N p0N DC Dp hDC hDp h11 hC hp
  have hm22 := evalPoly2ZSqrt2_nonneg_of_shifted m22 C0N p0N DC Dp hDC hDp h22 hC hp
  have hdt : (evalPoly2ZSqrt2 dC dp m12 C p) ^ 2 ≤
      evalPoly2ZSqrt2 dC dp m11 C p * evalPoly2ZSqrt2 dC dp m22 C p := by
    have := evalPoly2ZSqrt2_nonneg_of_shifted detP C0N p0N DC Dp hDC hDp hdet hC hp
    rw [← hdet_eq C p] at this; linarith
  have h := quadForm_nonneg_of_psd hm11 hm22 hdt x y
  linarith

end KernelFastIntCert

end Bootstrap3D
end Criticality
end Ising
end StatMech
