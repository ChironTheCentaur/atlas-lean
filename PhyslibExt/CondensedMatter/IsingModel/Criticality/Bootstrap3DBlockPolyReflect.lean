/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPhysicalConeCert

/-!
# Certified Arbitrary-`Λ` Conformal-Block Polynomial Reflection (`P46-C2b-4`)

Fixed-scale outward-rounded integer interval arithmetic (`SInterval`) and memoized weighted-degree
interval polynomial arithmetic (`WPolyI`) that automatically reflect every conformal-block crossing
expression of `Bootstrap3DMixedHighLambdaCore` (`radialPowTaylorRec`, `eqBlockTaylor`,
`pmBlockTaylor`, `rpBlockTaylor`, `crossingDeriv`, `evenQuadL`, `oddPsiL`) uniformly over any 2D
rectangle `[sLo, sHi] × [eLo, eHi]` into a kernel-decidable physical-cone positivity certificate.

## Main components
1. **`SInterval`:** Fixed-scale outward-rounded integer intervals `[lo/S, hi/S]` with exact `add`,
   `sub`, `neg`, `smulInt` (zero rounding loss) and Euclidean-floor/ceil `ofRat`, `divNat`, `mul`,
   `invPos`, `sqrt2` (zero `gcd` / denominator blowup in `by decide`).
2. **`WPolyI` & `WPolyEncloses`:** Memoized weighted-degree-`L` polynomials
   `∑_{2i+j ≤ L} a_{i,j} C^i p^j` with `SInterval` coefficients, exact degree-preserving
   operations (`add`, `sub`, `smulI`, `shiftP`, `shiftC`, `mul`), and 3-pass physical-cone
   positivity (`allNonnegConePartitionI`, `allPsdConePartitionI`).
3. **Full arbitrary-`Λ` block reflection:**
   - `radialLogDerivRecI` / `radialPowTaylorRecI` enclosing `radialPowTaylorRec k p`.
   - `vPowTaylorI` enclosing `vPowTaylor a n m` uniformly on any interval `a ∈ aI`.
   - `casimirTransverseTableI` enclosing `casimirTransverseTaylor C2 S P diag n m` for all
     `2 n + m ≤ L` (covering `eqBlockTaylor`, `pmBlockTaylor`, and `rpBlockTaylor` uniformly).
   - `evenMatI` & `oddPsiI` enclosing `evenQuadL` and `oddPsiL` uniformly over any rational
     rectangle `[sLo, sHi] × [eLo, eHi]`.
4. **Master uniform rectangle-cone theorems:**
   - `evenQuadL_nonneg_on_rect_cone` & `oddPsiL_nonneg_on_rect_cone` — a single `by decide`
     certifies `evenQuadL ≥ 0` and `oddPsiL(±1) ≥ 0` uniformly across an entire 2D rectangle and
     the entire physical CFT cone `0 ≤ C ≤ 2 p², p ≥ p₀`, plugging directly into
     `MixedEvenBlockDataL.pair_nonneg_of_cone_K0` and `MixedOddBlockDataL.pair_nonneg_of_cone_K0`.
-/

@[expose] public section

open Set Filter Topology BigOperators

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open StatMech.Ising.Criticality.Bootstrap

/-! ## A. Fixed-Scale Outward-Rounded Integer Interval Arithmetic (`SInterval`) -/

section SIntervalSec

private theorem ediv_le_div_real (a : ℤ) {b : ℕ} (hb : 0 < b) :
    ((a.ediv (b : ℤ) : ℤ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hbZ : (0 : ℤ) < (b : ℤ) := by exact_mod_cast hb
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hmod : 0 ≤ a.emod (b : ℤ) := Int.emod_nonneg a hbZ.ne'
  have hmul : (b : ℤ) * (a.ediv (b : ℤ)) ≤ a := by
    have h : (b : ℤ) * (a.ediv (b : ℤ)) + a.emod (b : ℤ) = a := Int.mul_ediv_add_emod a (b : ℤ)
    omega
  have hmulR : (b : ℝ) * ((a.ediv (b : ℤ) : ℤ) : ℝ) ≤ (a : ℝ) := by exact_mod_cast hmul
  rw [le_div_iff₀ hbR]
  linarith

private theorem div_le_ediv_ceil_real (a : ℤ) {b : ℕ} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (((a + (b : ℤ) - 1).ediv (b : ℤ) : ℤ) : ℝ) := by
  have hbZ : (0 : ℤ) < (b : ℤ) := by exact_mod_cast hb
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  set c := a + (b : ℤ) - 1
  have hmod : c.emod (b : ℤ) < (b : ℤ) := Int.emod_lt_of_pos c hbZ
  have hmul : a ≤ (b : ℤ) * (c.ediv (b : ℤ)) := by
    have h : (b : ℤ) * (c.ediv (b : ℤ)) + c.emod (b : ℤ) = c := Int.mul_ediv_add_emod c (b : ℤ)
    omega
  have hmulR : (a : ℝ) ≤ (b : ℝ) * ((c.ediv (b : ℤ) : ℤ) : ℝ) := by exact_mod_cast hmul
  rw [div_le_iff₀ hbR]
  linarith

/-- Fixed-scale closed integer interval representing `[lo / S, hi / S] ⊆ ℝ`. -/
structure SInterval where
  lo : ℤ
  hi : ℤ
  deriving DecidableEq, Repr

namespace SInterval

/-- Membership `(lo : ℝ) / S ≤ x ≤ (hi : ℝ) / S`. -/
def Mem (S : ℕ) (I : SInterval) (x : ℝ) : Prop :=
  (I.lo : ℝ) / (S : ℝ) ≤ x ∧ x ≤ (I.hi : ℝ) / (S : ℝ)

def zero : SInterval := ⟨0, 0⟩
def ofInt (S : ℕ) (c : ℤ) : SInterval := ⟨c * (S : ℤ), c * (S : ℤ)⟩

def ofRat (S : ℕ) (num : ℤ) (den : ℕ) : SInterval :=
  let v := num * (S : ℤ)
  ⟨v.ediv (den : ℤ), (v + (den : ℤ) - 1).ediv (den : ℤ)⟩

def neg (I : SInterval) : SInterval := ⟨-I.hi, -I.lo⟩
def add (I J : SInterval) : SInterval := ⟨I.lo + J.lo, I.hi + J.hi⟩
def sub (I J : SInterval) : SInterval := ⟨I.lo - J.hi, I.hi - J.lo⟩

def smulInt (c : ℤ) (I : SInterval) : SInterval :=
  if 0 ≤ c then ⟨c * I.lo, c * I.hi⟩ else ⟨c * I.hi, c * I.lo⟩

def divNat (I : SInterval) (d : ℕ) : SInterval :=
  ⟨I.lo.ediv (d : ℤ), (I.hi + (d : ℤ) - 1).ediv (d : ℤ)⟩

def mul (S : ℕ) (I J : SInterval) : SInterval :=
  let p1 := I.lo * J.lo
  let p2 := I.lo * J.hi
  let p3 := I.hi * J.lo
  let p4 := I.hi * J.hi
  let mn := min (min p1 p2) (min p3 p4)
  let mx := max (max p1 p2) (max p3 p4)
  ⟨mn.ediv (S : ℤ), (mx + (S : ℤ) - 1).ediv (S : ℤ)⟩

def isNonneg (I : SInterval) : Bool := decide (0 ≤ I.lo)

theorem mem_zero (S : ℕ) : zero.Mem S 0 := by simp [Mem, zero]

theorem mem_ofInt {S : ℕ} (hS : 0 < S) (c : ℤ) : (ofInt S c).Mem S (c : ℝ) := by
  have hSR : (S : ℝ) ≠ 0 := by exact_mod_cast hS.ne'
  simp only [Mem, ofInt, Int.cast_mul, Int.cast_natCast, mul_div_cancel_right₀ _ hSR]
  exact ⟨le_rfl, le_rfl⟩

theorem mem_ofRat {S : ℕ} (hS : 0 < S) (num : ℤ) {den : ℕ} (hd : 0 < den) :
    (ofRat S num den).Mem S ((num : ℝ) / (den : ℝ)) := by
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hdR : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hd
  unfold Mem ofRat
  dsimp only
  constructor
  · have h1 := ediv_le_div_real (num * (S : ℤ)) hd
    rw [div_le_iff₀ hSR]
    have h2 : (num : ℝ) / (den : ℝ) * (S : ℝ) = ((num * (S : ℤ) : ℤ) : ℝ) / (den : ℝ) := by
      push_cast; field_simp [hdR.ne']
    linarith
  · have h1 := div_le_ediv_ceil_real (num * (S : ℤ)) hd
    rw [le_div_iff₀ hSR]
    have h2 : (num : ℝ) / (den : ℝ) * (S : ℝ) = ((num * (S : ℤ) : ℤ) : ℝ) / (den : ℝ) := by
      push_cast; field_simp [hdR.ne']
    linarith

theorem mem_ofRat_bounds {S : ℕ} (hS : 0 < S) (loN hiN : ℤ) {den : ℕ} (hd : 0 < den)
    {x : ℝ} (h0 : (loN : ℝ) / (den : ℝ) ≤ x) (h1 : x ≤ (hiN : ℝ) / (den : ℝ)) :
    (⟨(loN * (S : ℤ)).ediv (den : ℤ),
      (hiN * (S : ℤ) + (den : ℤ) - 1).ediv (den : ℤ)⟩ : SInterval).Mem S x := by
  have hlo := (mem_ofRat hS loN hd).1
  have hhi := (mem_ofRat hS hiN hd).2
  exact ⟨le_trans hlo h0, le_trans h1 hhi⟩

theorem mem_neg {S : ℕ} {I : SInterval} {x : ℝ} (hx : I.Mem S x) : I.neg.Mem S (-x) := by
  refine ⟨?_, ?_⟩ <;> simp only [neg, Int.cast_neg, neg_div] <;> linarith [hx.1, hx.2]

theorem mem_add {S : ℕ} {I J : SInterval} {x y : ℝ} (hx : I.Mem S x) (hy : J.Mem S y) :
    (I.add J).Mem S (x + y) := by
  refine ⟨?_, ?_⟩ <;> simp only [add, Int.cast_add, add_div] <;> linarith [hx.1, hx.2, hy.1, hy.2]

theorem mem_sub {S : ℕ} {I J : SInterval} {x y : ℝ} (hx : I.Mem S x) (hy : J.Mem S y) :
    (I.sub J).Mem S (x - y) := by
  refine ⟨?_, ?_⟩ <;> simp only [sub, Int.cast_sub, sub_div] <;> linarith [hx.1, hx.2, hy.1, hy.2]

theorem mem_smulInt {S : ℕ} (c : ℤ) {I : SInterval} {x : ℝ} (hx : I.Mem S x) :
    (I.smulInt c).Mem S ((c : ℝ) * x) := by
  unfold smulInt
  split_ifs with hc
  · have hc' : (0 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    exact ⟨by simp only [Int.cast_mul, mul_div_assoc]; nlinarith [hx.1],
      by simp only [Int.cast_mul, mul_div_assoc]; nlinarith [hx.2]⟩
  · have hc' : (c : ℝ) < 0 := by exact_mod_cast lt_of_not_ge hc
    exact ⟨by simp only [Int.cast_mul, mul_div_assoc]; nlinarith [hx.2],
      by simp only [Int.cast_mul, mul_div_assoc]; nlinarith [hx.1]⟩

theorem mem_divNat {S : ℕ} (hS : 0 < S) {I : SInterval} {x : ℝ} (hx : I.Mem S x)
    {d : ℕ} (hd : 0 < d) : (I.divNat d).Mem S (x / (d : ℝ)) := by
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  unfold Mem divNat
  dsimp only
  constructor
  · have h1 := ediv_le_div_real I.lo hd
    have h2 : (I.lo : ℝ) / (d : ℝ) / (S : ℝ) ≤ x / (d : ℝ) := by
      rw [div_right_comm]
      exact div_le_div_of_nonneg_right hx.1 hdR.le
    exact le_trans (div_le_div_of_nonneg_right h1 hSR.le) h2
  · have h1 := div_le_ediv_ceil_real I.hi hd
    have h2 : x / (d : ℝ) ≤ (I.hi : ℝ) / (d : ℝ) / (S : ℝ) := by
      rw [div_right_comm]
      exact div_le_div_of_nonneg_right hx.2 hdR.le
    exact le_trans h2 (div_le_div_of_nonneg_right h1 hSR.le)

theorem mem_mul {S : ℕ} (hS : 0 < S) {I J : SInterval} {x y : ℝ}
    (hx : I.Mem S x) (hy : J.Mem S y) : (I.mul S J).Mem S (x * y) := by
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  set X : ℝ := (S : ℝ) * x
  set Y : ℝ := (S : ℝ) * y
  have hX : (I.lo : ℝ) ≤ X ∧ X ≤ (I.hi : ℝ) :=
    ⟨(div_le_iff₀ hSR).mp hx.1 |>.trans_eq (mul_comm _ _),
     (mul_comm _ _).trans_le ((le_div_iff₀ hSR).mp hx.2)⟩
  have hY : (J.lo : ℝ) ≤ Y ∧ Y ≤ (J.hi : ℝ) :=
    ⟨(div_le_iff₀ hSR).mp hy.1 |>.trans_eq (mul_comm _ _),
     (mul_comm _ _).trans_le ((le_div_iff₀ hSR).mp hy.2)⟩
  set p1 := I.lo * J.lo
  set p2 := I.lo * J.hi
  set p3 := I.hi * J.lo
  set p4 := I.hi * J.hi
  set mn := min (min p1 p2) (min p3 p4)
  set mx := max (max p1 p2) (max p3 p4)
  have hmn1 : (mn : ℝ) ≤ (I.lo : ℝ) * (J.lo : ℝ) := by
    have : mn ≤ p1 := le_trans (min_le_left _ _) (min_le_left _ _)
    exact_mod_cast this
  have hmn2 : (mn : ℝ) ≤ (I.lo : ℝ) * (J.hi : ℝ) := by
    have : mn ≤ p2 := le_trans (min_le_left _ _) (min_le_right _ _)
    exact_mod_cast this
  have hmn3 : (mn : ℝ) ≤ (I.hi : ℝ) * (J.lo : ℝ) := by
    have : mn ≤ p3 := le_trans (min_le_right _ _) (min_le_left _ _)
    exact_mod_cast this
  have hmn4 : (mn : ℝ) ≤ (I.hi : ℝ) * (J.hi : ℝ) := by
    have : mn ≤ p4 := le_trans (min_le_right _ _) (min_le_right _ _)
    exact_mod_cast this
  have hmx1 : (I.lo : ℝ) * (J.lo : ℝ) ≤ (mx : ℝ) := by
    have : p1 ≤ mx := le_trans (le_max_left _ _) (le_max_left _ _)
    exact_mod_cast this
  have hmx2 : (I.lo : ℝ) * (J.hi : ℝ) ≤ (mx : ℝ) := by
    have : p2 ≤ mx := le_trans (le_max_right _ _) (le_max_left _ _)
    exact_mod_cast this
  have hmx3 : (I.hi : ℝ) * (J.lo : ℝ) ≤ (mx : ℝ) := by
    have : p3 ≤ mx := le_trans (le_max_left _ _) (le_max_right _ _)
    exact_mod_cast this
  have hmx4 : (I.hi : ℝ) * (J.hi : ℝ) ≤ (mx : ℝ) := by
    have : p4 ≤ mx := le_trans (le_max_right _ _) (le_max_right _ _)
    exact_mod_cast this
  have hlin : ∀ c : ℝ,
      min (c * (J.lo : ℝ)) (c * (J.hi : ℝ)) ≤ c * Y ∧
      c * Y ≤ max (c * (J.lo : ℝ)) (c * (J.hi : ℝ)) := by
    intro c
    by_cases hc : 0 ≤ c
    · exact ⟨le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left hY.1 hc),
        le_trans (mul_le_mul_of_nonneg_left hY.2 hc) (le_max_right _ _)⟩
    · push Not at hc
      exact ⟨le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_left hY.2 hc.le),
        le_trans (mul_le_mul_of_nonpos_left hY.1 hc.le) (le_max_left _ _)⟩
  have hXY : (mn : ℝ) ≤ X * Y ∧ X * Y ≤ (mx : ℝ) := by
    have hlo := hlin (I.lo : ℝ)
    have hhi := hlin (I.hi : ℝ)
    have h1 : (mn : ℝ) ≤ (I.lo : ℝ) * Y := le_trans (le_min hmn1 hmn2) hlo.1
    have h2 : (mn : ℝ) ≤ (I.hi : ℝ) * Y := le_trans (le_min hmn3 hmn4) hhi.1
    have h3 : (I.lo : ℝ) * Y ≤ (mx : ℝ) := le_trans hlo.2 (max_le hmx1 hmx2)
    have h4 : (I.hi : ℝ) * Y ≤ (mx : ℝ) := le_trans hhi.2 (max_le hmx3 hmx4)
    by_cases hY0 : 0 ≤ Y
    · exact ⟨le_trans h1 (mul_le_mul_of_nonneg_right hX.1 hY0),
        le_trans (mul_le_mul_of_nonneg_right hX.2 hY0) h4⟩
    · push Not at hY0
      exact ⟨le_trans h2 (mul_le_mul_of_nonpos_right hX.2 hY0.le),
        le_trans (mul_le_mul_of_nonpos_right hX.1 hY0.le) h3⟩
  have hS2 : (S : ℝ) * (S : ℝ) * (x * y) = X * Y := by dsimp only [X, Y]; ring
  unfold Mem mul
  dsimp only
  constructor
  · have h1 := ediv_le_div_real mn hS
    have h2 : (mn : ℝ) / (S : ℝ) / (S : ℝ) ≤ x * y := by
      rw [div_div, div_le_iff₀ (mul_pos hSR hSR)]
      linarith [hXY.1, hS2]
    exact le_trans (div_le_div_of_nonneg_right h1 hSR.le) h2
  · have h1 := div_le_ediv_ceil_real mx hS
    have h2 : x * y ≤ (mx : ℝ) / (S : ℝ) / (S : ℝ) := by
      rw [div_div, le_div_iff₀ (mul_pos hSR hSR)]
      linarith [hXY.2, hS2]
    exact le_trans h2 (div_le_div_of_nonneg_right h1 hSR.le)

theorem nonneg_of_isNonneg {S : ℕ} (hS : 0 < S) {I : SInterval} {x : ℝ}
    (hx : I.Mem S x) (h : I.isNonneg = true) : 0 ≤ x := by
  have hlo : (0 : ℝ) ≤ (I.lo : ℝ) := by exact_mod_cast of_decide_eq_true h
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  exact le_trans (div_nonneg hlo hSR.le) hx.1

/-- Soundness test for any integer enclosure `⟨lo, hi⟩` of `√2` at scale `S`. -/
theorem mem_sqrt2 {S : ℕ} (hS : 0 < S) {lo hi : ℤ}
    (hlo0 : 0 ≤ lo) (hhi0 : 0 ≤ hi)
    (hlo2 : lo * lo ≤ 2 * (S : ℤ) * (S : ℤ)) (hhi2 : 2 * (S : ℤ) * (S : ℤ) ≤ hi * hi) :
    (⟨lo, hi⟩ : SInterval).Mem S (Real.sqrt 2) := by
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hlo0R : (0 : ℝ) ≤ (lo : ℝ) := by exact_mod_cast hlo0
  have hhi0R : (0 : ℝ) ≤ (hi : ℝ) := by exact_mod_cast hhi0
  have hlo2R : (lo : ℝ) * (lo : ℝ) ≤ 2 * (S : ℝ) * (S : ℝ) := by exact_mod_cast hlo2
  have hhi2R : 2 * (S : ℝ) * (S : ℝ) ≤ (hi : ℝ) * (hi : ℝ) := by exact_mod_cast hhi2
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hpos : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hsqS : (Real.sqrt 2 * (S : ℝ)) * (Real.sqrt 2 * (S : ℝ)) = 2 * (S : ℝ) * (S : ℝ) := by
    linear_combination (S : ℝ) * (S : ℝ) * hsq
  have hsqrtS : 0 ≤ Real.sqrt 2 * (S : ℝ) := mul_nonneg hpos (le_of_lt hSR)
  unfold Mem
  dsimp only
  constructor
  · rw [div_le_iff₀ hSR]
    by_contra hlt; push Not at hlt; nlinarith
  · rw [le_div_iff₀ hSR]
    by_contra hlt; push Not at hlt; nlinarith

theorem divNat_zero {d : ℕ} (hd : 0 < d) : zero.divNat d = zero := by
  unfold divNat zero
  have h0 : (0 : ℤ).ediv (d : ℤ) = 0 := Int.zero_ediv _
  have h1 : ((0 : ℤ) + (d : ℤ) - 1).ediv (d : ℤ) = 0 :=
    Int.ediv_eq_zero_of_lt (by omega) (by omega)
  dsimp only; rw [h0, h1]

theorem mul_zero_right {S : ℕ} (hS : 0 < S) (c : SInterval) : c.mul S zero = zero := by
  unfold mul zero
  dsimp only
  simp only [mul_zero, min_self, max_self]
  have h0 : (0 : ℤ).ediv (S : ℤ) = 0 := Int.zero_ediv _
  have h1 : ((0 : ℤ) + (S : ℤ) - 1).ediv (S : ℤ) = 0 :=
    Int.ediv_eq_zero_of_lt (by omega) (by omega)
  rw [h0, h1]

/-- Structural sum in `SInterval` (exact, zero rounding loss). -/
def sumRange : ℕ → (ℕ → SInterval) → SInterval
  | 0, _ => zero
  | k + 1, f => add (sumRange k f) (f k)

theorem sumRange_mem {S : ℕ} (n : ℕ) (fI : ℕ → SInterval) (fR : ℕ → ℝ)
    (h : ∀ k < n, (fI k).Mem S (fR k)) :
    (sumRange n fI).Mem S (∑ k ∈ Finset.range n, fR k) := by
  induction n with
  | zero => simpa [sumRange] using mem_zero S
  | succ k ih =>
    rw [sumRange, Finset.sum_range_succ]
    exact mem_add (ih fun j hj => h j (Nat.lt_succ_of_lt hj)) (h k (Nat.lt_succ_self k))

theorem sumRange_congr {n : ℕ} {f g : ℕ → SInterval}
    (h : ∀ k < n, f k = g k) : sumRange n f = sumRange n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange]
    rw [ih fun j hj => h j (Nat.lt_succ_of_lt hj), h k (Nat.lt_succ_self k)]

end SInterval

end SIntervalSec

/-! ## B. Memoized Weighted-Degree Interval Polynomials (`WPolyI`) & Physical-Cone Check -/

section WPolyISec

/-- Memoized weighted-degree-`L` polynomial `∑_{2i + j ≤ L} a_{i,j} C^i p^j` with `SInterval`
coefficients stored as a `(L / 2 + 1) × (L + 1)` grid. -/
abbrev WPolyI := List (List SInterval)

namespace WPolyI

/-- Coefficient lookup defaulting to `SInterval.zero`. -/
def coeff (P : WPolyI) (i j : ℕ) : SInterval :=
  (P.getD i []).getD j SInterval.zero

/-- Build a memoized weighted-degree-`L` `WPolyI` from a coefficient function, forcing all
entries outside `2 * i + j ≤ L` to `SInterval.zero`. -/
def ofFn (L : ℕ) (f : ℕ → ℕ → SInterval) : WPolyI :=
  (List.range (L / 2 + 1)).map fun i =>
    (List.range (L + 1)).map fun j =>
      if 2 * i + j ≤ L then f i j else SInterval.zero

private theorem getD_map_range_w {α : Type*} (d : α) (n : ℕ) (f : ℕ → α) (k : ℕ) (hk : k < n) :
    ((List.range n).map f).getD k d = f k := by
  have hlen : k < ((List.range n).map f).length := by simp [hk]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen]

private theorem getD_map_range_oob {α : Type*} (d : α) (n : ℕ) (f : ℕ → α) (k : ℕ) (hk : n ≤ k) :
    ((List.range n).map f).getD k d = d := by
  have hlen : ((List.range n).map f).length ≤ k := by simp [hk]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hlen]

theorem ofFn_coeff_of_le (L : ℕ) (f : ℕ → ℕ → SInterval) {i j : ℕ} (h : 2 * i + j ≤ L) :
    (ofFn L f).coeff i j = f i j := by
  unfold coeff ofFn
  rw [getD_map_range_w _ (L / 2 + 1) _ i (by omega), getD_map_range_w _ (L + 1) _ j (by omega)]
  simp [h]

theorem ofFn_coeff_of_gt (L : ℕ) (f : ℕ → ℕ → SInterval) {i j : ℕ} (h : ¬ 2 * i + j ≤ L) :
    (ofFn L f).coeff i j = SInterval.zero := by
  unfold coeff ofFn
  by_cases hi : i < L / 2 + 1
  · rw [getD_map_range_w _ (L / 2 + 1) _ i hi]
    by_cases hj : j < L + 1
    · rw [getD_map_range_w _ (L + 1) _ j hj]; simp [h]
    · rw [getD_map_range_oob _ (L + 1) _ j (by omega)]
  · rw [getD_map_range_oob _ (L / 2 + 1) _ i (by omega)]; rfl

def zero : WPolyI := []

def const (L : ℕ) (c : SInterval) : WPolyI :=
  ofFn L fun i j => if i = 0 ∧ j = 0 then c else SInterval.zero

def add (L : ℕ) (P Q : WPolyI) : WPolyI :=
  ofFn L fun i j => (P.coeff i j).add (Q.coeff i j)

def sub (L : ℕ) (P Q : WPolyI) : WPolyI :=
  ofFn L fun i j => (P.coeff i j).sub (Q.coeff i j)

def neg (L : ℕ) (P : WPolyI) : WPolyI :=
  ofFn L fun i j => (P.coeff i j).neg

def smulInt (L : ℕ) (c : ℤ) (P : WPolyI) : WPolyI :=
  ofFn L fun i j => (P.coeff i j).smulInt c

def divNat (L : ℕ) (P : WPolyI) (d : ℕ) : WPolyI :=
  ofFn L fun i j => (P.coeff i j).divNat d

def smulI (S L : ℕ) (c : SInterval) (P : WPolyI) : WPolyI :=
  ofFn L fun i j => c.mul S (P.coeff i j)

def shiftP (L : ℕ) (P : WPolyI) : WPolyI :=
  ofFn L fun i j => if 0 < j then P.coeff i (j - 1) else SInterval.zero

def shiftC (L : ℕ) (P : WPolyI) : WPolyI :=
  ofFn L fun i j => if 0 < i then P.coeff (i - 1) j else SInterval.zero

def mul (S L₁ L₂ : ℕ) (P Q : WPolyI) : WPolyI :=
  ofFn (L₁ + L₂) fun i j =>
    SInterval.sumRange (i + 1) fun i₁ =>
      SInterval.sumRange (j + 1) fun j₁ =>
        if 2 * i₁ + j₁ ≤ L₁ ∧ 2 * (i - i₁) + (j - j₁) ≤ L₂ then
          (P.coeff i₁ j₁).mul S (Q.coeff (i - i₁) (j - j₁))
        else SInterval.zero

end WPolyI

/-- Real weighted-degree-`L` polynomial evaluation `∑_{2i + j ≤ L} a_{i,j} C^i p^j`. -/
noncomputable def evalWeightedPolyR (L : ℕ) (a : ℕ → ℕ → ℝ) (C p : ℝ) : ℝ :=
  ∑ i : Fin (L / 2 + 1), ∑ j : Fin (L + 1),
    if 2 * i.1 + j.1 ≤ L then a i.1 j.1 * (C ^ i.1 * p ^ j.1) else 0

/-- Soundness predicate: `P : WPolyI` encloses a weighted-degree-`L` real polynomial `f(C, p)`
at scale `S`, with all out-of-degree entries of `P` equal to `SInterval.zero`. -/
def WPolyEncloses (S L : ℕ) (P : WPolyI) (f : ℝ → ℝ → ℝ) : Prop :=
  (∀ i j, ¬ 2 * i + j ≤ L → P.coeff i j = SInterval.zero) ∧
  ∃ a : ℕ → ℕ → ℝ,
    (∀ i j, 2 * i + j ≤ L → (P.coeff i j).Mem S (a i j)) ∧
    ∀ C p : ℝ, f C p = evalWeightedPolyR L a C p

namespace WPolyEncloses

theorem mono {S L₁ L₂ : ℕ} {P : WPolyI} {f : ℝ → ℝ → ℝ} (hL : L₁ ≤ L₂)
    (hP : WPolyEncloses S L₁ P f) : WPolyEncloses S L₂ P f := by
  rcases hP with ⟨hz, a, ha, hf⟩
  refine ⟨fun i j hij => hz i j (by omega), fun i j => if 2 * i + j ≤ L₁ then a i j else 0, ?_, ?_⟩
  · intro i j _
    by_cases h1 : 2 * i + j ≤ L₁
    · simp only [h1, ↓reduceIte]; exact ha i j h1
    · simp only [h1, ↓reduceIte, hz i j h1]; exact SInterval.mem_zero S
  · intro C p
    rw [hf C p]
    unfold evalWeightedPolyR
    rw [Fin.sum_univ_eq_sum_range (fun i => ∑ j : Fin (L₁ + 1),
      if 2 * i + j.1 ≤ L₁ then a i j.1 * (C ^ i * p ^ j.1) else 0)]
    rw [Fin.sum_univ_eq_sum_range (fun i => ∑ j : Fin (L₂ + 1),
      if 2 * i + j.1 ≤ L₂ then (if 2 * i + j.1 ≤ L₁ then a i j.1 else 0) * (C ^ i * p ^ j.1)
      else 0)]
    have hsub1 : Finset.range (L₁ / 2 + 1) ⊆ Finset.range (L₂ / 2 + 1) :=
      Finset.range_mono (by omega)
    rw [← Finset.sum_subset hsub1]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fin.sum_univ_eq_sum_range (fun j =>
        if 2 * i + j ≤ L₁ then a i j * (C ^ i * p ^ j) else 0)]
      rw [Fin.sum_univ_eq_sum_range (fun j =>
        if 2 * i + j ≤ L₂ then (if 2 * i + j ≤ L₁ then a i j else 0) * (C ^ i * p ^ j) else 0)]
      have hsub2 : Finset.range (L₁ + 1) ⊆ Finset.range (L₂ + 1) := Finset.range_mono (by omega)
      rw [← Finset.sum_subset hsub2]
      · refine Finset.sum_congr rfl fun j _ => ?_
        by_cases h1 : 2 * i + j ≤ L₁
        · have h2 : 2 * i + j ≤ L₂ := by omega
          simp [h1, h2]
        · simp [h1]
      · intro j _ hj; simp only [Finset.mem_range] at hj
        by_cases h2 : 2 * i + j ≤ L₂
        · have h1 : ¬ 2 * i + j ≤ L₁ := by omega
          simp [h1, h2]
        · simp [h2]
    · intro i _ hi; simp only [Finset.mem_range] at hi
      exact Finset.sum_eq_zero fun j _ => by
        by_cases h2 : 2 * i + j.1 ≤ L₂
        · have h1 : ¬ 2 * i + j.1 ≤ L₁ := by omega
          simp [h1, h2]
        · simp [h2]

theorem zero (S L : ℕ) : WPolyEncloses S L WPolyI.zero (fun _ _ => 0) := by
  refine ⟨fun _ _ _ => rfl, fun _ _ => 0, fun _ _ _ => SInterval.mem_zero S, fun C p => ?_⟩
  simp [evalWeightedPolyR]

theorem const {S : ℕ} (L : ℕ) {cI : SInterval} {c : ℝ} (hc : cI.Mem S c) :
    WPolyEncloses S L (WPolyI.const L cI) (fun _ _ => c) := by
  refine ⟨fun i j hij => WPolyI.ofFn_coeff_of_gt L _ hij,
    fun i j => if i = 0 ∧ j = 0 then c else 0, ?_, ?_⟩
  · intro i j hij
    unfold WPolyI.const; rw [WPolyI.ofFn_coeff_of_le L _ hij]
    dsimp only; split_ifs
    · exact hc
    · exact SInterval.mem_zero S
  · intro C p
    unfold evalWeightedPolyR
    rw [Fin.sum_univ_eq_sum_range (fun i => ∑ j : Fin (L + 1),
      if 2 * i + j.1 ≤ L then (if i = 0 ∧ j.1 = 0 then c else 0) * (C ^ i * p ^ j.1) else 0)]
    rw [Finset.sum_eq_single 0]
    · rw [Fin.sum_univ_eq_sum_range (fun j =>
        if 2 * 0 + j ≤ L then (if 0 = 0 ∧ j = 0 then c else 0) * (C ^ 0 * p ^ j) else 0)]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro j _ hj; simp [hj]
      · intro h0; simp at h0
    · intro i _ hi
      exact Finset.sum_eq_zero fun j _ => by simp [hi]
    · intro h0; simp at h0

theorem add {S L : ℕ} {P Q : WPolyI} {f g : ℝ → ℝ → ℝ}
    (hP : WPolyEncloses S L P f) (hQ : WPolyEncloses S L Q g) :
    WPolyEncloses S L (WPolyI.add L P Q) (fun C p => f C p + g C p) := by
  rcases hP with ⟨_, a, ha, hf⟩
  rcases hQ with ⟨_, b, hb, hg⟩
  refine ⟨fun i j hij => WPolyI.ofFn_coeff_of_gt L _ hij, fun i j => a i j + b i j, ?_, ?_⟩
  · intro i j hij
    unfold WPolyI.add; rw [WPolyI.ofFn_coeff_of_le L _ hij]
    exact SInterval.mem_add (ha i j hij) (hb i j hij)
  · intro C p
    dsimp only; rw [hf, hg]
    unfold evalWeightedPolyR
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring

theorem sub {S L : ℕ} {P Q : WPolyI} {f g : ℝ → ℝ → ℝ}
    (hP : WPolyEncloses S L P f) (hQ : WPolyEncloses S L Q g) :
    WPolyEncloses S L (WPolyI.sub L P Q) (fun C p => f C p - g C p) := by
  rcases hP with ⟨_, a, ha, hf⟩
  rcases hQ with ⟨_, b, hb, hg⟩
  refine ⟨fun i j hij => WPolyI.ofFn_coeff_of_gt L _ hij, fun i j => a i j - b i j, ?_, ?_⟩
  · intro i j hij
    unfold WPolyI.sub; rw [WPolyI.ofFn_coeff_of_le L _ hij]
    exact SInterval.mem_sub (ha i j hij) (hb i j hij)
  · intro C p
    dsimp only; rw [hf, hg]
    unfold evalWeightedPolyR
    simp only [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring

theorem neg {S L : ℕ} {P : WPolyI} {f : ℝ → ℝ → ℝ} (hP : WPolyEncloses S L P f) :
    WPolyEncloses S L (WPolyI.neg L P) (fun C p => -f C p) := by
  rcases hP with ⟨_, a, ha, hf⟩
  refine ⟨fun i j hij => WPolyI.ofFn_coeff_of_gt L _ hij, fun i j => -a i j, ?_, ?_⟩
  · intro i j hij
    unfold WPolyI.neg; rw [WPolyI.ofFn_coeff_of_le L _ hij]
    exact SInterval.mem_neg (ha i j hij)
  · intro C p
    dsimp only; rw [hf]
    unfold evalWeightedPolyR
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring

theorem smulInt {S L : ℕ} (c : ℤ) {P : WPolyI} {f : ℝ → ℝ → ℝ}
    (hP : WPolyEncloses S L P f) :
    WPolyEncloses S L (WPolyI.smulInt L c P) (fun C p => (c : ℝ) * f C p) := by
  rcases hP with ⟨_, a, ha, hf⟩
  refine ⟨fun i j hij => WPolyI.ofFn_coeff_of_gt L _ hij, fun i j => (c : ℝ) * a i j, ?_, ?_⟩
  · intro i j hij
    unfold WPolyI.smulInt; rw [WPolyI.ofFn_coeff_of_le L _ hij]
    exact SInterval.mem_smulInt c (ha i j hij)
  · intro C p
    dsimp only; rw [hf]
    unfold evalWeightedPolyR
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring

theorem divNat {S L : ℕ} (hS : 0 < S) {P : WPolyI} {f : ℝ → ℝ → ℝ}
    (hP : WPolyEncloses S L P f) {d : ℕ} (hd : 0 < d) :
    WPolyEncloses S L (WPolyI.divNat L P d) (fun C p => f C p / (d : ℝ)) := by
  rcases hP with ⟨_, a, ha, hf⟩
  refine ⟨fun i j hij => WPolyI.ofFn_coeff_of_gt L _ hij, fun i j => a i j / (d : ℝ), ?_, ?_⟩
  · intro i j hij
    unfold WPolyI.divNat; rw [WPolyI.ofFn_coeff_of_le L _ hij]
    exact SInterval.mem_divNat hS (ha i j hij) hd
  · intro C p
    dsimp only; rw [hf]
    unfold evalWeightedPolyR
    simp only [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring

theorem smulI {S L : ℕ} (hS : 0 < S) {cI : SInterval} {c : ℝ} (hc : cI.Mem S c)
    {P : WPolyI} {f : ℝ → ℝ → ℝ} (hP : WPolyEncloses S L P f) :
    WPolyEncloses S L (WPolyI.smulI S L cI P) (fun C p => c * f C p) := by
  rcases hP with ⟨_, a, ha, hf⟩
  refine ⟨fun i j hij => WPolyI.ofFn_coeff_of_gt L _ hij, fun i j => c * a i j, ?_, ?_⟩
  · intro i j hij
    unfold WPolyI.smulI; rw [WPolyI.ofFn_coeff_of_le L _ hij]
    exact SInterval.mem_mul hS hc (ha i j hij)
  · intro C p
    dsimp only; rw [hf]
    unfold evalWeightedPolyR
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring

theorem shiftP {S L : ℕ} {P : WPolyI} {f : ℝ → ℝ → ℝ} (hP : WPolyEncloses S L P f) :
    WPolyEncloses S (L + 1) (WPolyI.shiftP (L + 1) P) (fun C p => p * f C p) := by
  rcases hP with ⟨_, a, ha, hf⟩
  refine ⟨fun i j hij => WPolyI.ofFn_coeff_of_gt (L + 1) _ hij,
    fun i j => if 0 < j then a i (j - 1) else 0, ?_, ?_⟩
  · intro i j hij
    unfold WPolyI.shiftP; rw [WPolyI.ofFn_coeff_of_le (L + 1) _ hij]
    dsimp only; split_ifs with hj
    · exact ha i (j - 1) (by omega)
    · exact SInterval.mem_zero S
  · intro C p
    dsimp only; rw [hf]
    unfold evalWeightedPolyR
    rw [Finset.mul_sum]
    rw [Fin.sum_univ_eq_sum_range (fun i => p * ∑ j : Fin (L + 1),
      if 2 * i + j.1 ≤ L then a i j.1 * (C ^ i * p ^ j.1) else 0)]
    rw [Fin.sum_univ_eq_sum_range (fun i => ∑ j : Fin (L + 2),
      if 2 * i + j.1 ≤ L + 1 then (if 0 < j.1 then a i (j.1 - 1) else 0) * (C ^ i * p ^ j.1)
      else 0)]
    have hsub1 : Finset.range (L / 2 + 1) ⊆ Finset.range ((L + 1) / 2 + 1) :=
      Finset.range_mono (by omega)
    rw [← Finset.sum_subset hsub1]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      rw [Fin.sum_univ_eq_sum_range (fun j =>
        p * if 2 * i + j ≤ L then a i j * (C ^ i * p ^ j) else 0)]
      rw [Fin.sum_univ_eq_sum_range (fun j =>
        if 2 * i + j ≤ L + 1 then (if 0 < j then a i (j - 1) else 0) * (C ^ i * p ^ j) else 0)]
      symm
      rw [Finset.sum_range_succ']
      have hz0 : (if 2 * i + 0 ≤ L + 1 then (if 0 < 0 then a i (0 - 1) else 0) *
          (C ^ i * p ^ 0) else 0) = 0 := by simp
      rw [hz0, add_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hcond : (2 * i + (j + 1) ≤ L + 1) ↔ (2 * i + j ≤ L) := by omega
      simp only [Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel, hcond]
      split_ifs <;> [rw [pow_succ]; skip] <;> ring
    · intro i _ hi; simp only [Finset.mem_range] at hi
      exact Finset.sum_eq_zero fun j _ => by
        by_cases h2 : 2 * i + j.1 ≤ L + 1
        · by_cases hj : 0 < j.1
          · omega
          · simp [hj]
        · simp [h2]

theorem shiftC {S L : ℕ} {P : WPolyI} {f : ℝ → ℝ → ℝ} (hP : WPolyEncloses S L P f) :
    WPolyEncloses S (L + 2) (WPolyI.shiftC (L + 2) P) (fun C p => C * f C p) := by
  rcases hP with ⟨_, a, ha, hf⟩
  refine ⟨fun i j hij => WPolyI.ofFn_coeff_of_gt (L + 2) _ hij,
    fun i j => if 0 < i then a (i - 1) j else 0, ?_, ?_⟩
  · intro i j hij
    unfold WPolyI.shiftC; rw [WPolyI.ofFn_coeff_of_le (L + 2) _ hij]
    dsimp only; split_ifs with hi
    · exact ha (i - 1) j (by omega)
    · exact SInterval.mem_zero S
  · intro C p
    dsimp only; rw [hf]
    unfold evalWeightedPolyR
    rw [Finset.mul_sum]
    have hdiv : (L + 2) / 2 + 1 = (L / 2 + 1) + 1 := by omega
    rw [Fin.sum_univ_eq_sum_range (fun i => C * ∑ j : Fin (L + 1),
      if 2 * i + j.1 ≤ L then a i j.1 * (C ^ i * p ^ j.1) else 0)]
    rw [Fin.sum_univ_eq_sum_range (fun i => ∑ j : Fin (L + 3),
      if 2 * i + j.1 ≤ L + 2 then (if 0 < i then a (i - 1) j.1 else 0) * (C ^ i * p ^ j.1)
      else 0)]
    rw [hdiv]
    symm
    rw [Finset.sum_range_succ']
    have hz0 : (∑ j : Fin (L + 3),
        if 2 * 0 + j.1 ≤ L + 2 then (if 0 < 0 then a (0 - 1) j.1 else 0) * (C ^ 0 * p ^ j.1)
        else 0) = 0 := Finset.sum_eq_zero fun j _ => by simp
    rw [hz0, add_zero]
    symm
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    rw [Fin.sum_univ_eq_sum_range (fun j =>
      C * if 2 * i + j ≤ L then a i j * (C ^ i * p ^ j) else 0)]
    rw [Fin.sum_univ_eq_sum_range (fun j =>
      if 2 * (i + 1) + j ≤ L + 2 then (if 0 < i + 1 then a (i + 1 - 1) j else 0) *
        (C ^ (i + 1) * p ^ j) else 0)]
    have hsub2 : Finset.range (L + 1) ⊆ Finset.range (L + 3) := Finset.range_mono (by omega)
    rw [← Finset.sum_subset hsub2]
    · refine Finset.sum_congr rfl fun j _ => ?_
      have hcond : (2 * (i + 1) + j ≤ L + 2) ↔ (2 * i + j ≤ L) := by omega
      simp only [Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel, hcond]
      split_ifs <;> [rw [pow_succ]; skip] <;> ring
    · intro j _ hj; simp only [Finset.mem_range] at hj
      have hgt : ¬ 2 * (i + 1) + j ≤ L + 2 := by omega
      simp [hgt]

private theorem sum_range_shift_ite_r {M N a : ℕ} (f : ℕ → ℝ)
    (hbound : ∀ k, k < N → a + k < M)
    (hzero : ∀ i, i < M → a ≤ i → N ≤ i - a → f (i - a) = 0) :
    ∑ i ∈ Finset.range M, (if a ≤ i then f (i - a) else 0) = ∑ k ∈ Finset.range N, f k := by
  have hsub : Finset.Ico a (a + N) ⊆ Finset.range M := by
    intro i hi; simp only [Finset.mem_Ico, Finset.mem_range] at hi ⊢
    have hlt := hbound (i - a) (by omega); omega
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    exact Finset.sum_congr rfl fun k _ => by simp
  · intro i hi hni
    simp only [Finset.mem_range, Finset.mem_Ico, not_and_or, not_lt, not_le] at hi hni
    rcases hni with hlt | hge
    · simp [not_le.mpr hlt]
    · split_ifs with ha
      · exact hzero i hi ha (by omega)
      · rfl

theorem mul {S L₁ L₂ : ℕ} (hS : 0 < S) {P Q : WPolyI} {f g : ℝ → ℝ → ℝ}
    (hP : WPolyEncloses S L₁ P f) (hQ : WPolyEncloses S L₂ Q g) :
    WPolyEncloses S (L₁ + L₂) (WPolyI.mul S L₁ L₂ P Q) (fun C p => f C p * g C p) := by
  rcases hP with ⟨_, a, ha, hf⟩
  rcases hQ with ⟨_, b, hb, hg⟩
  set c : ℕ → ℕ → ℝ := fun i j =>
    ∑ i₁ ∈ Finset.range (i + 1), ∑ j₁ ∈ Finset.range (j + 1),
      if 2 * i₁ + j₁ ≤ L₁ ∧ 2 * (i - i₁) + (j - j₁) ≤ L₂ then
        a i₁ j₁ * b (i - i₁) (j - j₁) else 0
  refine ⟨fun i j hij => WPolyI.ofFn_coeff_of_gt (L₁ + L₂) _ hij, c, ?_, ?_⟩
  · intro i j hij
    unfold WPolyI.mul; rw [WPolyI.ofFn_coeff_of_le (L₁ + L₂) _ hij]
    refine SInterval.sumRange_mem (i + 1) _ _ fun i₁ _ => ?_
    refine SInterval.sumRange_mem (j + 1) _ _ fun j₁ _ => ?_
    split_ifs with h12
    · exact SInterval.mem_mul hS (ha i₁ j₁ h12.1) (hb (i - i₁) (j - j₁) h12.2)
    · exact SInterval.mem_zero S
  · intro C p
    dsimp only; rw [hf, hg]
    set M := (L₁ + L₂) / 2 + 1
    set N := L₁ + L₂ + 1
    have hRHS : evalWeightedPolyR (L₁ + L₂) c C p =
        ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range N,
          ∑ i₁ ∈ Finset.range (i + 1), ∑ j₁ ∈ Finset.range (j + 1),
            if 2 * i + j ≤ L₁ + L₂ ∧ 2 * i₁ + j₁ ≤ L₁ ∧ 2 * (i - i₁) + (j - j₁) ≤ L₂ then
              a i₁ j₁ * b (i - i₁) (j - j₁) * (C ^ i * p ^ j) else 0 := by
      unfold evalWeightedPolyR
      rw [Fin.sum_univ_eq_sum_range (fun i => ∑ j : Fin N,
        if 2 * i + j.1 ≤ L₁ + L₂ then c i j.1 * (C ^ i * p ^ j.1) else 0)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fin.sum_univ_eq_sum_range (fun j =>
        if 2 * i + j ≤ L₁ + L₂ then c i j * (C ^ i * p ^ j) else 0)]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hL : 2 * i + j ≤ L₁ + L₂
      · simp only [hL, ↓reduceIte, true_and, c, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun j₁ _ => ?_
        split_ifs <;> simp
      · simp [hL]
    have hLHS : evalWeightedPolyR L₁ a C p * evalWeightedPolyR L₂ b C p =
        ∑ i₁ ∈ Finset.range (L₁ / 2 + 1), ∑ j₁ ∈ Finset.range (L₁ + 1),
          ∑ i₂ ∈ Finset.range (L₂ / 2 + 1), ∑ j₂ ∈ Finset.range (L₂ + 1),
            if 2 * i₁ + j₁ ≤ L₁ ∧ 2 * i₂ + j₂ ≤ L₂ then
              a i₁ j₁ * b i₂ j₂ * (C ^ (i₁ + i₂) * p ^ (j₁ + j₂)) else 0 := by
      unfold evalWeightedPolyR
      rw [Fin.sum_univ_eq_sum_range (fun i₁ => ∑ j₁ : Fin (L₁ + 1),
        if 2 * i₁ + j₁.1 ≤ L₁ then a i₁ j₁.1 * (C ^ i₁ * p ^ j₁.1) else 0)]
      rw [Fin.sum_univ_eq_sum_range (fun i₂ => ∑ j₂ : Fin (L₂ + 1),
        if 2 * i₂ + j₂.1 ≤ L₂ then b i₂ j₂.1 * (C ^ i₂ * p ^ j₂.1) else 0)]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i₁ _ => ?_
      rw [Fin.sum_univ_eq_sum_range (fun j₁ =>
        if 2 * i₁ + j₁ ≤ L₁ then a i₁ j₁ * (C ^ i₁ * p ^ j₁) else 0), Finset.sum_mul]
      refine Finset.sum_congr rfl fun j₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i₂ _ => ?_
      rw [Fin.sum_univ_eq_sum_range (fun j₂ =>
        if 2 * i₂ + j₂ ≤ L₂ then b i₂ j₂ * (C ^ i₂ * p ^ j₂) else 0), Finset.mul_sum]
      refine Finset.sum_congr rfl fun j₂ _ => ?_
      by_cases h1 : 2 * i₁ + j₁ ≤ L₁
      · by_cases h2 : 2 * i₂ + j₂ ≤ L₂
        · simp only [h1, h2, and_self, ↓reduceIte, pow_add]; ring
        · simp [h1, h2]
      · simp [h1]
    rw [hLHS, hRHS]
    symm
    have h1 : ∀ i ∈ Finset.range M, ∀ j ∈ Finset.range N,
        (∑ i₁ ∈ Finset.range (i + 1), ∑ j₁ ∈ Finset.range (j + 1),
          if 2 * i + j ≤ L₁ + L₂ ∧ 2 * i₁ + j₁ ≤ L₁ ∧ 2 * (i - i₁) + (j - j₁) ≤ L₂ then
            a i₁ j₁ * b (i - i₁) (j - j₁) * (C ^ i * p ^ j) else 0) =
        ∑ i₁ ∈ Finset.range (L₁ / 2 + 1), ∑ j₁ ∈ Finset.range (L₁ + 1),
          if i₁ ≤ i ∧ j₁ ≤ j ∧ 2 * i₁ + j₁ ≤ L₁ ∧ 2 * (i - i₁) + (j - j₁) ≤ L₂ then
            a i₁ j₁ * b (i - i₁) (j - j₁) * (C ^ i * p ^ j) else 0 := by
      intro i _ j _
      trans (∑ i₁ ∈ Finset.range (max (i + 1) (L₁ / 2 + 1)),
        ∑ j₁ ∈ Finset.range (max (j + 1) (L₁ + 1)),
          if i₁ ≤ i ∧ j₁ ≤ j ∧ 2 * i₁ + j₁ ≤ L₁ ∧ 2 * (i - i₁) + (j - j₁) ≤ L₂ then
            a i₁ j₁ * b (i - i₁) (j - j₁) * (C ^ i * p ^ j) else 0)
      · rw [← Finset.sum_subset (Finset.range_mono (le_max_left (i + 1) (L₁ / 2 + 1)))]
        · refine Finset.sum_congr rfl fun i₁ hi₁ => ?_
          simp only [Finset.mem_range] at hi₁
          rw [← Finset.sum_subset (Finset.range_mono (le_max_left (j + 1) (L₁ + 1)))]
          · refine Finset.sum_congr rfl fun j₁ hj₁ => ?_
            simp only [Finset.mem_range] at hj₁
            have hcond : (2 * i + j ≤ L₁ + L₂ ∧ 2 * i₁ + j₁ ≤ L₁ ∧
                2 * (i - i₁) + (j - j₁) ≤ L₂) ↔
                (i₁ ≤ i ∧ j₁ ≤ j ∧ 2 * i₁ + j₁ ≤ L₁ ∧ 2 * (i - i₁) + (j - j₁) ≤ L₂) := by omega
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
            a i₁ j₁ * b (i - i₁) (j - j₁) * (C ^ i * p ^ j) else 0)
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
            a i₁ j₁ * b (i - i₁) (j - j₁) * (C ^ i * p ^ j) else 0) =
        ∑ i ∈ Finset.range M, if i₁ ≤ i then
          ∑ j ∈ Finset.range N, if j₁ ≤ j then
            (if 2 * (i - i₁) + (j - j₁) ≤ L₂ then
              a i₁ j₁ * b (i - i₁) (j - j₁) * (C ^ (i₁ + (i - i₁)) * p ^ j) else 0)
          else 0
        else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : i₁ ≤ i
        · simp only [hi, ↓reduceIte, h1ok, true_and, Nat.add_sub_of_le hi]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hj : j₁ ≤ j <;> simp [hj]
        · simp [hi]
      rw [hswap]
      rw [sum_range_shift_ite_r (M := M) (N := L₂ / 2 + 1) (a := i₁)
        (f := fun i₂ => ∑ j ∈ Finset.range N, if j₁ ≤ j then
          (if 2 * i₂ + (j - j₁) ≤ L₂ then
            a i₁ j₁ * b i₂ (j - j₁) * (C ^ (i₁ + i₂) * p ^ j) else 0)
        else 0)
        (fun k hk => by omega)
        (fun i _ _ hge => Finset.sum_eq_zero fun j _ => by split_ifs <;> [omega; rfl; rfl])]
      refine Finset.sum_congr rfl fun i₂ hi₂ => ?_
      simp only [Finset.mem_range] at hi₂
      have hrew2 : (∑ j ∈ Finset.range N, if j₁ ≤ j then
            (if 2 * i₂ + (j - j₁) ≤ L₂ then
              a i₁ j₁ * b i₂ (j - j₁) * (C ^ (i₁ + i₂) * p ^ j) else 0)
          else 0) =
        ∑ j ∈ Finset.range N, if j₁ ≤ j then
            (if 2 * i₂ + (j - j₁) ≤ L₂ then
              a i₁ j₁ * b i₂ (j - j₁) * (C ^ (i₁ + i₂) * p ^ (j₁ + (j - j₁))) else 0)
          else 0 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j₁ ≤ j
        · simp only [hj, ↓reduceIte, Nat.add_sub_of_le hj]
        · simp [hj]
      rw [hrew2]
      rw [sum_range_shift_ite_r (M := N) (N := L₂ + 1) (a := j₁)
        (f := fun j₂ => if 2 * i₂ + j₂ ≤ L₂ then
          a i₁ j₁ * b i₂ j₂ * (C ^ (i₁ + i₂) * p ^ (j₁ + j₂)) else 0)
        (fun k hk => by omega)
        (fun j _ _ hge => by split_ifs <;> [omega; rfl])]
      exact Finset.sum_congr rfl fun j₂ _ => by simp [h1ok]
    · simp [h1ok]

end WPolyEncloses

/-! ### B.2. Zero-Rounding 3-Pass Physical-Cone Positivity for `WPolyI` -/

/-- Exact 3-pass cone pullback (`qgrid → pgrid → bgrid`) in `SInterval` (uses only `smulInt` and
`add`, so zero rounding loss occurs during the cone transformation). -/
def coneBernShiftGridI (L : ℕ) (P : WPolyI) (wLoN wHiN p0N : ℤ) (Dw Dp : ℕ) :
    List (List SInterval) :=
  let dC := L / 2
  let dw := wHiN - wLoN
  let qgrid := (List.range (dC + 1)).map fun i =>
    (List.range (L + 1)).map fun s =>
      SInterval.sumRange (L + 1) fun j =>
        let m := 2 * i + j
        if m ≤ L ∧ s ≤ m then
          let cj : ℤ := (Dp : ℤ) ^ (L - m + s) * (m.choose s : ℤ) * p0N ^ (m - s)
          (P.coeff i j).smulInt cj
        else SInterval.zero
  let pgrid := (List.range (dC + 1)).map fun k =>
    (List.range (L + 1)).map fun s =>
      SInterval.sumRange (dC + 1) fun i =>
        if k ≤ i then
          let ci : ℤ := (2 : ℤ) ^ i * (Dw : ℤ) ^ (dC - i) *
            (i.choose k : ℤ) * wLoN ^ (i - k) * dw ^ k
          ((qgrid.getD i []).getD s SInterval.zero).smulInt ci
        else SInterval.zero
  (List.range (dC + 1)).map fun r =>
    (List.range (L + 1)).map fun s =>
      SInterval.sumRange (r + 1) fun k =>
        ((pgrid.getD k []).getD s SInterval.zero).smulInt ((dC - k).choose (r - k) : ℤ)

/-- Kernel-decidable cone slice check on `w ∈ [wLoN/Dw, wHiN/Dw]`, `p ≥ p0N/Dp`. -/
def allNonnegConeSliceI (L : ℕ) (P : WPolyI) (wLoN wHiN p0N : ℤ) (Dw Dp : ℕ) : Bool :=
  (coneBernShiftGridI L P wLoN wHiN p0N Dw Dp).all fun row =>
    row.all fun I => I.isNonneg

/-- Kernel-decidable partitioned cone check across an ascending grid `ws : List ℤ`. -/
def allNonnegConePartitionI (L : ℕ) (P : WPolyI) (p0N : ℤ) (Dw Dp : ℕ) : List ℤ → Bool
  | [] => false
  | [_] => false
  | [w0, w1] => decide (w0 < w1) && allNonnegConeSliceI L P w0 w1 p0N Dw Dp
  | w0 :: w1 :: w2 :: rest =>
      decide (w0 < w1) &&
      allNonnegConeSliceI L P w0 w1 p0N Dw Dp &&
      allNonnegConePartitionI L P p0N Dw Dp (w1 :: w2 :: rest)

/-- Exact `2 × 2` determinant `m₁₁ m₂₂ - m₁₂²` in `WPolyI`. -/
def wpolyDetI (S L : ℕ) (m11 m12 m22 : WPolyI) : WPolyI :=
  WPolyI.sub (L + L) (WPolyI.mul S L L m11 m22) (WPolyI.mul S L L m12 m12)

/-- Combined `2 × 2` PSD cone check for `WPolyI`. -/
def allPsdConePartitionI (S L : ℕ) (m11 m12 m22 : WPolyI) (p0N : ℤ)
    (Dw Dp : ℕ) (ws : List ℤ) : Bool :=
  allNonnegConePartitionI L m11 p0N Dw Dp ws &&
  allNonnegConePartitionI L m22 p0N Dw Dp ws &&
  allNonnegConePartitionI (L + L) (wpolyDetI S L m11 m12 m22) p0N Dw Dp ws

private noncomputable def conePowerR (L : ℕ) (a : ℕ → ℕ → ℝ) (wLoN wHiN p0N : ℤ) (Dw Dp : ℕ)
    (k s : ℕ) : ℝ :=
  let dC := L / 2
  let dw : ℝ := ((wHiN - wLoN : ℤ) : ℝ)
  ∑ i ∈ Finset.range (dC + 1),
    if k ≤ i then
      let ci : ℝ := (2 : ℝ) ^ i * (Dw : ℝ) ^ (dC - i) *
        (i.choose k : ℝ) * (wLoN : ℝ) ^ (i - k) * dw ^ k
      ci * ∑ j ∈ Finset.range (L + 1),
        let m := 2 * i + j
        if m ≤ L ∧ s ≤ m then
          (Dp : ℝ) ^ (L - m + s) * (m.choose s : ℝ) * (p0N : ℝ) ^ (m - s) * a i j
        else 0
    else 0

private theorem conePowerR_eval (L : ℕ) (a : ℕ → ℕ → ℝ) (wLoN wHiN p0N : ℤ)
    (Dw Dp : ℕ) (hDw : (Dw : ℝ) ≠ 0) (hDp : (Dp : ℝ) ≠ 0) (u q : ℝ) :
    let dC := L / 2
    let w : ℝ := ((wLoN : ℝ) + ((wHiN - wLoN : ℤ) : ℝ) * u) / (Dw : ℝ)
    let p : ℝ := (p0N : ℝ) / (Dp : ℝ) + q
    (Dw : ℝ) ^ dC * (Dp : ℝ) ^ L * evalWeightedPolyR L a (2 * w * p ^ 2) p =
      ∑ k : Fin (dC + 1), ∑ s : Fin (L + 1),
        conePowerR L a wLoN wHiN p0N Dw Dp k.1 s.1 * (u ^ k.1 * q ^ s.1) := by
  intro dC w p
  have hterm : ∀ i : Fin (dC + 1), ∀ j : Fin (L + 1),
      (Dw : ℝ) ^ dC * (Dp : ℝ) ^ L *
        (if 2 * i.1 + j.1 ≤ L then a i.1 j.1 * ((2 * w * p ^ 2) ^ i.1 * p ^ j.1) else 0) =
      ∑ k : Fin (dC + 1), ∑ s : Fin (L + 1),
        if k.1 ≤ i.1 then
          if 2 * i.1 + j.1 ≤ L ∧ s.1 ≤ 2 * i.1 + j.1 then
            ((2 : ℝ) ^ i.1 * (Dw : ℝ) ^ (dC - i.1) * (i.1.choose k.1 : ℝ) *
              (wLoN : ℝ) ^ (i.1 - k.1) * ((wHiN - wLoN : ℤ) : ℝ) ^ k.1) *
            ((Dp : ℝ) ^ (L - (2 * i.1 + j.1) + s.1) * ((2 * i.1 + j.1).choose s.1 : ℝ) *
              (p0N : ℝ) ^ (2 * i.1 + j.1 - s.1) * a i.1 j.1) * (u ^ k.1 * q ^ s.1)
          else 0
        else 0 := by
    intro i j
    set m := 2 * i.1 + j.1
    by_cases hm : m ≤ L
    · simp only [hm, ↓reduceIte, true_and]
      have hi_le : i.1 ≤ dC := Nat.lt_succ_iff.mp i.2
      have hCpow : (Dw : ℝ) ^ dC * (2 * w * p ^ 2) ^ i.1 * p ^ j.1 =
          (2 : ℝ) ^ i.1 * (Dw : ℝ) ^ (dC - i.1) *
            (((wHiN - wLoN : ℤ) : ℝ) * u + (wLoN : ℝ)) ^ i.1 * p ^ m := by
        have hw : (2 * w * p ^ 2) ^ i.1 * p ^ j.1 = (2 : ℝ) ^ i.1 * w ^ i.1 * p ^ m := by
          rw [mul_pow, mul_pow, ← pow_mul, mul_assoc, mul_assoc, ← pow_add,
            show 2 * i.1 + j.1 = m from rfl]; ring
        rw [mul_assoc, hw]
        have hDwsplit : (Dw : ℝ) ^ dC = (Dw : ℝ) ^ (dC - i.1) * (Dw : ℝ) ^ i.1 := by
          rw [← pow_add, Nat.sub_add_cancel hi_le]
        have hDwne : (Dw : ℝ) ^ i.1 ≠ 0 := pow_ne_zero _ hDw
        have hw' : w = (((wHiN - wLoN : ℤ) : ℝ) * u + (wLoN : ℝ)) / (Dw : ℝ) := by
          dsimp only [w]; ring
        rw [hDwsplit, hw', div_pow]; field_simp [hDwne]
      have hPpow : (Dp : ℝ) ^ L * p ^ m =
          (Dp : ℝ) ^ (L - m) * ((Dp : ℝ) * q + (p0N : ℝ)) ^ m := by
        have hDpsplit : (Dp : ℝ) ^ L = (Dp : ℝ) ^ (L - m) * (Dp : ℝ) ^ m := by
          rw [← pow_add, Nat.sub_add_cancel hm]
        have hDpne : (Dp : ℝ) ^ m ≠ 0 := pow_ne_zero _ hDp
        have hp' : p = ((Dp : ℝ) * q + (p0N : ℝ)) / (Dp : ℝ) := by
          dsimp only [p]; field_simp [hDp]; ring
        rw [hDpsplit, hp', div_pow]; field_simp [hDpne]
      have hLHS : (Dw : ℝ) ^ dC * (Dp : ℝ) ^ L *
            (a i.1 j.1 * ((2 * w * p ^ 2) ^ i.1 * p ^ j.1)) =
          ((2 : ℝ) ^ i.1 * (Dw : ℝ) ^ (dC - i.1) *
            (((wHiN - wLoN : ℤ) : ℝ) * u + (wLoN : ℝ)) ^ i.1) *
          ((Dp : ℝ) ^ (L - m) * ((Dp : ℝ) * q + (p0N : ℝ)) ^ m) * a i.1 j.1 := by
        linear_combination (Dp : ℝ) ^ L * a i.1 j.1 * hCpow +
          (2 : ℝ) ^ i.1 * (Dw : ℝ) ^ (dC - i.1) *
            (((wHiN - wLoN : ℤ) : ℝ) * u + (wLoN : ℝ)) ^ i.1 * a i.1 j.1 * hPpow
      have hsumU : (((wHiN - wLoN : ℤ) : ℝ) * u + (wLoN : ℝ)) ^ i.1 =
          ∑ k : Fin (dC + 1), if k.1 ≤ i.1 then
            (i.1.choose k.1 : ℝ) * (wLoN : ℝ) ^ (i.1 - k.1) *
              ((wHiN - wLoN : ℤ) : ℝ) ^ k.1 * u ^ k.1 else 0 := by
        rw [add_pow, Fin.sum_univ_eq_sum_range (fun k => if k ≤ i.1 then
          (i.1.choose k : ℝ) * (wLoN : ℝ) ^ (i.1 - k) *
            ((wHiN - wLoN : ℤ) : ℝ) ^ k * u ^ k else 0)]
        rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hi_le))]
        · refine Finset.sum_congr rfl fun k hk => ?_
          simp only [Finset.mem_range] at hk
          have hki : k ≤ i.1 := by omega
          simp only [hki, ↓reduceIte, mul_pow]; ring
        · intro k _ hk; simp only [Finset.mem_range] at hk; split_ifs <;> [omega; rfl]
      have hsumQ : ((Dp : ℝ) * q + (p0N : ℝ)) ^ m =
          ∑ s : Fin (L + 1), if s.1 ≤ m then
            (Dp : ℝ) ^ s.1 * (m.choose s.1 : ℝ) * (p0N : ℝ) ^ (m - s.1) * q ^ s.1 else 0 := by
        rw [add_pow, Fin.sum_univ_eq_sum_range (fun s => if s ≤ m then
          (Dp : ℝ) ^ s * (m.choose s : ℝ) * (p0N : ℝ) ^ (m - s) * q ^ s else 0)]
        rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hm))]
        · refine Finset.sum_congr rfl fun s hs => ?_
          simp only [Finset.mem_range] at hs
          have hsm : s ≤ m := by omega
          simp only [hsm, ↓reduceIte, mul_pow]; ring
        · intro s _ hs; simp only [Finset.mem_range] at hs; split_ifs <;> [omega; rfl]
      rw [hLHS, hsumU, hsumQ]
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases hk : k.1 ≤ i.1
      · by_cases hs : s.1 ≤ m
        · simp only [hk, hs, ↓reduceIte, pow_add]; ring
        · simp [hk, hs]
      · simp [hk]
    · simp [hm]
  unfold evalWeightedPolyR
  rw [Finset.mul_sum]
  conv_lhs => arg 2; ext i; rw [Finset.mul_sum]
  simp_rw [hterm]
  conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext k; arg 2; ext i; rw [Finset.sum_comm]
  conv_lhs => arg 2; ext k; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun s _ => ?_
  unfold conePowerR
  dsimp only
  rw [Finset.sum_mul]
  rw [Fin.sum_univ_eq_sum_range (fun i => ∑ j : Fin (L + 1),
    if k.1 ≤ i then
      if 2 * i + j.1 ≤ L ∧ s.1 ≤ 2 * i + j.1 then
        ((2 : ℝ) ^ i * (Dw : ℝ) ^ (dC - i) * (i.choose k.1 : ℝ) *
          (wLoN : ℝ) ^ (i - k.1) * ((wHiN - wLoN : ℤ) : ℝ) ^ k.1) *
        ((Dp : ℝ) ^ (L - (2 * i + j.1) + s.1) * ((2 * i + j.1).choose s.1 : ℝ) *
          (p0N : ℝ) ^ (2 * i + j.1 - s.1) * a i j.1) * (u ^ k.1 * q ^ s.1)
      else 0
    else 0)]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hki : k.1 ≤ i
  · simp only [hki, ↓reduceIte, Finset.mul_sum, Finset.sum_mul]
    rw [Fin.sum_univ_eq_sum_range (fun j =>
      if 2 * i + j ≤ L ∧ s.1 ≤ 2 * i + j then
        ((2 : ℝ) ^ i * (Dw : ℝ) ^ (dC - i) * (i.choose k.1 : ℝ) *
          (wLoN : ℝ) ^ (i - k.1) * ((wHiN - wLoN : ℤ) : ℝ) ^ k.1) *
        ((Dp : ℝ) ^ (L - (2 * i + j) + s.1) * ((2 * i + j).choose s.1 : ℝ) *
          (p0N : ℝ) ^ (2 * i + j - s.1) * a i j) * (u ^ k.1 * q ^ s.1)
      else 0)]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp [dC]
  · simp [hki]

private theorem coneBernShiftGridI_mem {S L : ℕ} {P : WPolyI} {a : ℕ → ℕ → ℝ}
    (ha : ∀ i j, 2 * i + j ≤ L → (P.coeff i j).Mem S (a i j))
    (wLoN wHiN p0N : ℤ) (Dw Dp : ℕ) (r : Fin (L / 2 + 1)) (s : Fin (L + 1)) :
    (((coneBernShiftGridI L P wLoN wHiN p0N Dw Dp).getD r.1 []).getD s.1 SInterval.zero).Mem S
      (((L / 2).choose r.1 : ℝ) *
        power1ToBern1 (L / 2) (fun k => conePowerR L a wLoN wHiN p0N Dw Dp k.1 s.1) r) := by
  have hberneq : (((L / 2).choose r.1 : ℝ) *
        power1ToBern1 (L / 2) (fun k => conePowerR L a wLoN wHiN p0N Dw Dp k.1 s.1) r) =
      ∑ k ∈ Finset.range (r.1 + 1),
        (((L / 2 - k).choose (r.1 - k) : ℤ) : ℝ) * conePowerR L a wLoN wHiN p0N Dw Dp k s.1 := by
    unfold power1ToBern1
    rw [Finset.mul_sum]
    dsimp only
    rw [Fin.sum_univ_eq_sum_range (fun k =>
      ((L / 2).choose r.1 : ℝ) *
        (if k ≤ r.1 then ((r.1.choose k : ℝ) / ((L / 2).choose k : ℝ)) *
          conePowerR L a wLoN wHiN p0N Dw Dp k s.1 else 0))]
    rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (Nat.lt_succ_iff.mp r.2)))]
    · refine Finset.sum_congr rfl fun k hk => ?_
      simp only [Finset.mem_range] at hk
      have hkr : k ≤ r.1 := by omega
      have hkd : k ≤ L / 2 := le_trans hkr (Nat.lt_succ_iff.mp r.2)
      have hdk_pos : (0 : ℝ) < ((L / 2).choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkd
      have hch : ((L / 2).choose r.1 : ℝ) * (r.1.choose k : ℝ) =
          ((L / 2).choose k : ℝ) * (((L / 2) - k).choose (r.1 - k) : ℝ) := by
        exact_mod_cast Nat.choose_mul (n := L / 2) hkr
      simp only [hkr, ↓reduceIte]
      push_cast
      field_simp [hdk_pos.ne']
      linear_combination conePowerR L a wLoN wHiN p0N Dw Dp k s.1 * hch
    · intro k _ hk; simp only [Finset.mem_range] at hk; split_ifs <;> [omega; simp]
  rw [hberneq]
  unfold coneBernShiftGridI
  dsimp only
  rw [WPolyI.getD_map_range_w _ (L / 2 + 1) _ r.1 r.2,
    WPolyI.getD_map_range_w _ (L + 1) _ s.1 s.2]
  refine SInterval.sumRange_mem (r.1 + 1) _ _ fun k hk => ?_
  have hk' : k < L / 2 + 1 := by omega
  rw [WPolyI.getD_map_range_w _ (L / 2 + 1) _ k hk',
    WPolyI.getD_map_range_w _ (L + 1) _ s.1 s.2]
  refine SInterval.mem_smulInt _ ?_
  unfold conePowerR
  dsimp only
  refine SInterval.sumRange_mem (L / 2 + 1) _ _ fun i hi => ?_
  by_cases hki : k ≤ i
  · simp only [hki, ↓reduceIte]
    rw [WPolyI.getD_map_range_w _ (L / 2 + 1) _ i hi,
      WPolyI.getD_map_range_w _ (L + 1) _ s.1 s.2]
    have hci : (((2 : ℤ) ^ i * (Dw : ℤ) ^ (L / 2 - i) *
        (i.choose k : ℤ) * wLoN ^ (i - k) * (wHiN - wLoN) ^ k : ℤ) : ℝ) =
        (2 : ℝ) ^ i * (Dw : ℝ) ^ (L / 2 - i) *
        (i.choose k : ℝ) * (wLoN : ℝ) ^ (i - k) * ((wHiN - wLoN : ℤ) : ℝ) ^ k := by
      push_cast; ring
    rw [← hci]
    refine SInterval.mem_smulInt _ ?_
    refine SInterval.sumRange_mem (L + 1) _ _ fun j _ => ?_
    split_ifs with hm
    · have hcj : (((Dp : ℤ) ^ (L - (2 * i + j) + s.1) * ((2 * i + j).choose s.1 : ℤ) *
          p0N ^ (2 * i + j - s.1) : ℤ) : ℝ) =
          (Dp : ℝ) ^ (L - (2 * i + j) + s.1) * ((2 * i + j).choose s.1 : ℝ) *
          (p0N : ℝ) ^ (2 * i + j - s.1) := by push_cast; ring
      rw [← hcj]
      exact SInterval.mem_smulInt _ (ha i j hm.1)
    · exact SInterval.mem_zero S
  · simp only [hki, ↓reduceIte]; exact SInterval.mem_zero S

theorem WPolyEncloses.nonneg_on_cone_slice {S L : ℕ} (hS : 0 < S) {P : WPolyI} {f : ℝ → ℝ → ℝ}
    (hP : WPolyEncloses S L P f) (wLoN wHiN p0N : ℤ) (Dw Dp : ℕ)
    (hDw : 0 < Dw) (hDp : 0 < Dp) (hw : wLoN < wHiN)
    (h : allNonnegConeSliceI L P wLoN wHiN p0N Dw Dp = true)
    {C p : ℝ} (hp : (p0N : ℝ) / (Dp : ℝ) ≤ p) (hp_pos : 0 < p)
    (hC0 : 2 * ((wLoN : ℝ) / (Dw : ℝ)) * p ^ 2 ≤ C)
    (hC1 : C ≤ 2 * ((wHiN : ℝ) / (Dw : ℝ)) * p ^ 2) :
    0 ≤ f C p := by
  rcases hP with ⟨_, a, ha, hf⟩
  rw [hf C p]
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
    dsimp only [u]; field_simp [hdw_pos.ne', hDw_pos.ne', h2p2.ne']; ring
  have hscaled := conePowerR_eval L a wLoN wHiN p0N Dw Dp hDw_pos.ne' hDp_pos.ne' u q
  dsimp only at hscaled
  rw [hp_eq, hC_eq] at hscaled
  have hnn : 0 ≤ (Dw : ℝ) ^ (L / 2) * (Dp : ℝ) ^ L * evalWeightedPolyR L a C p := by
    rw [hscaled, Finset.sum_comm]
    refine Finset.sum_nonneg fun s _ => ?_
    have hpull : (∑ k : Fin (L / 2 + 1),
        conePowerR L a wLoN wHiN p0N Dw Dp k.1 s.1 * (u ^ k.1 * q ^ s.1)) =
      (∑ k : Fin (L / 2 + 1),
        conePowerR L a wLoN wHiN p0N Dw Dp k.1 s.1 * u ^ k.1) * q ^ s.1 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hpull, sum_power1_eq_bern1 (L / 2) (fun k => conePowerR L a wLoN wHiN p0N Dw Dp k.1 s.1) u]
    refine mul_nonneg (Finset.sum_nonneg fun r _ => ?_) (pow_nonneg hq s.1)
    have hmem := coneBernShiftGridI_mem ha wLoN wHiN p0N Dw Dp r s
    have hgrid := List.all_eq_true.mp h
    have hr : r.1 < (coneBernShiftGridI L P wLoN wHiN p0N Dw Dp).length := by
      simp [coneBernShiftGridI, r.2]
    have hrow := List.all_eq_true.mp (hgrid _ (List.getElem_mem hr))
    have hs : s.1 < ((coneBernShiftGridI L P wLoN wHiN p0N Dw Dp)[r.1]'hr).length := by
      simp [coneBernShiftGridI, s.2]
    have hok : (((coneBernShiftGridI L P wLoN wHiN p0N Dw Dp).getD r.1 []).getD s.1
        SInterval.zero).isNonneg = true := by
      have hv := hrow _ (List.getElem_mem hs)
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr,
        List.getElem?_eq_getElem hs] using hv
    have hcoeff_nn := SInterval.nonneg_of_isNonneg hS hmem hok
    have hbern_eq : power1ToBern1 (L / 2) (fun k => conePowerR L a wLoN wHiN p0N Dw Dp k.1 s.1) r *
        bern1L (L / 2) r.1 u =
        (((L / 2).choose r.1 : ℝ) *
          power1ToBern1 (L / 2) (fun k => conePowerR L a wLoN wHiN p0N Dw Dp k.1 s.1) r) *
        (u ^ r.1 * (1 - u) ^ (L / 2 - r.1)) := by
      unfold bern1L; ring
    rw [hbern_eq]
    exact mul_nonneg hcoeff_nn (mul_nonneg (pow_nonneg hu0 r.1) (pow_nonneg (by linarith) _))
  exact nonneg_of_mul_nonneg_right hnn hscale_pos

private theorem WPolyEncloses.nonneg_on_cone_aux {S L : ℕ} (hS : 0 < S) {P : WPolyI}
    {f : ℝ → ℝ → ℝ} (hP : WPolyEncloses S L P f) (p0N : ℤ) (Dw Dp : ℕ)
    (hDw : 0 < Dw) (hDp : 0 < Dp) {C p : ℝ} (hp : (p0N : ℝ) / (Dp : ℝ) ≤ p) (hp_pos : 0 < p) :
    ∀ (rest : List ℤ) (w0 w1 : ℤ),
      allNonnegConePartitionI L P p0N Dw Dp (w0 :: w1 :: rest) = true →
      2 * ((w0 : ℝ) / (Dw : ℝ)) * p ^ 2 ≤ C →
      C ≤ 2 * (((w0 :: w1 :: rest).getLast (List.cons_ne_nil _ _) : ℝ) / (Dw : ℝ)) * p ^ 2 →
      0 ≤ f C p := by
  intro rest
  induction rest with
  | nil =>
    intro w0 w1 h h0 h1
    simp only [allNonnegConePartitionI, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [List.getLast_cons_cons, List.getLast_singleton] at h1
    exact hP.nonneg_on_cone_slice hS w0 w1 p0N Dw Dp hDw hDp h.1 h.2 hp hp_pos h0 h1
  | cons w2 tail ih =>
    intro w0 w1 h h0 h1
    simp only [allNonnegConePartitionI, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases hmid : C ≤ 2 * ((w1 : ℝ) / (Dw : ℝ)) * p ^ 2
    · exact hP.nonneg_on_cone_slice hS w0 w1 p0N Dw Dp hDw hDp h.1.1 h.1.2 hp hp_pos h0 hmid
    · push Not at hmid
      have hlast : (w0 :: w1 :: w2 :: tail).getLast (List.cons_ne_nil _ _) =
          (w1 :: w2 :: tail).getLast (List.cons_ne_nil _ _) := by simp
      rw [hlast] at h1
      exact ih w1 w2 h.2 hmid.le h1

/-- **Kernel-fast partitioned cone positivity for any `WPolyI` enclosure (`by decide`).** -/
theorem WPolyEncloses.nonneg_on_cone {S L : ℕ} (hS : 0 < S) {P : WPolyI} {f : ℝ → ℝ → ℝ}
    (hP : WPolyEncloses S L P f) (wStart wEnd p0N : ℤ) (Dw Dp : ℕ) (ws : List ℤ)
    (hDw : 0 < Dw) (hDp : 0 < Dp)
    (hhead : ws.head? = some wStart) (hlast : ws.getLast? = some wEnd)
    (h : allNonnegConePartitionI L P p0N Dw Dp ws = true)
    {C p : ℝ} (hp : (p0N : ℝ) / (Dp : ℝ) ≤ p) (hp_pos : 0 < p)
    (hC0 : 2 * ((wStart : ℝ) / (Dw : ℝ)) * p ^ 2 ≤ C)
    (hC1 : C ≤ 2 * ((wEnd : ℝ) / (Dw : ℝ)) * p ^ 2) :
    0 ≤ f C p := by
  match ws with
  | [] => simp [allNonnegConePartitionI] at h
  | [_] => simp [allNonnegConePartitionI] at h
  | w0 :: w1 :: rest =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)] at hlast
    simp only [Option.some.injEq] at hlast
    rw [← hlast] at hC1
    exact hP.nonneg_on_cone_aux hS p0N Dw Dp hDw hDp hp hp_pos rest w0 w1 h hC0 hC1

/-- **Kernel-fast `2 × 2` PSD cone certification for any `WPolyI` matrix enclosure
(`by decide`).** -/
theorem WPolyEncloses.quadForm_nonneg_on_cone {S L : ℕ} (hS : 0 < S)
    {m11 m12 m22 : WPolyI} {f11 f12 f22 : ℝ → ℝ → ℝ}
    (h11 : WPolyEncloses S L m11 f11) (h12 : WPolyEncloses S L m12 f12)
    (h22 : WPolyEncloses S L m22 f22)
    (wStart wEnd p0N : ℤ) (Dw Dp : ℕ) (ws : List ℤ)
    (hDw : 0 < Dw) (hDp : 0 < Dp)
    (hhead : ws.head? = some wStart) (hlast : ws.getLast? = some wEnd)
    (h : allPsdConePartitionI S L m11 m12 m22 p0N Dw Dp ws = true)
    {C p : ℝ} (hp : (p0N : ℝ) / (Dp : ℝ) ≤ p) (hp_pos : 0 < p)
    (hC0 : 2 * ((wStart : ℝ) / (Dw : ℝ)) * p ^ 2 ≤ C)
    (hC1 : C ≤ 2 * ((wEnd : ℝ) / (Dw : ℝ)) * p ^ 2) (x y : ℝ) :
    0 ≤ x ^ 2 * f11 C p + 2 * x * y * f12 C p + y ^ 2 * f22 C p := by
  simp only [allPsdConePartitionI, Bool.and_eq_true] at h
  have hf11 := h11.nonneg_on_cone hS wStart wEnd p0N Dw Dp ws hDw hDp hhead hlast h.1.1
    hp hp_pos hC0 hC1
  have hf22 := h22.nonneg_on_cone hS wStart wEnd p0N Dw Dp ws hDw hDp hhead hlast h.1.2
    hp hp_pos hC0 hC1
  have hdetEnc : WPolyEncloses S (L + L) (wpolyDetI S L m11 m12 m22)
      (fun C p => f11 C p * f22 C p - f12 C p * f12 C p) :=
    WPolyEncloses.sub (WPolyEncloses.mul hS h11 h22) (WPolyEncloses.mul hS h12 h12)
  have hdet := hdetEnc.nonneg_on_cone hS wStart wEnd p0N Dw Dp ws hDw hDp hhead hlast h.2
    hp hp_pos hC0 hC1
  have hdt : (f12 C p) ^ 2 ≤ f11 C p * f22 C p := by nlinarith
  have hq := quadForm_nonneg_of_psd hf11 hf22 hdt x y
  linarith

end WPolyISec

/-! ## C. Exact Interval Reflection of Radial Jets, `vPowTaylor`, and 2D Casimir PDE -/

section BlockReflection

/-- Memoized list `[L^(0)(0), …, L^(M)(0)]` of `radialLogDerivRec` enclosed in `SInterval`. -/
def radialLogDerivListI (sqrt2I : SInterval) : ℕ → List SInterval
  | 0 => [sqrt2I.smulInt 2]
  | 1 => [sqrt2I.smulInt 2, sqrt2I.smulInt (-2)]
  | n + 2 =>
      let prev := radialLogDerivListI sqrt2I (n + 1)
      let prev1 := prev.getD (n + 1) SInterval.zero
      let prev0 := prev.getD n SInterval.zero
      let c : ℤ := 4 * ((n + 1 : ℕ) : ℤ) ^ 2 + 2 * ((n + 1 : ℕ) : ℤ)
      prev ++ [prev1.neg.add (prev0.smulInt c)]

private theorem radialLogDerivListI_length (sqrt2I : SInterval) (M : ℕ) :
    (radialLogDerivListI sqrt2I M).length = M + 1 := by
  induction M with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero => rfl
    | succ m => simp [radialLogDerivListI, ih]

theorem radialLogDerivListI_mem {S : ℕ} {sqrt2I : SInterval} (h2 : sqrt2I.Mem S (Real.sqrt 2))
    (M : ℕ) : ∀ k ≤ M, ((radialLogDerivListI sqrt2I M).getD k SInterval.zero).Mem S
      (radialLogDerivRec k) := by
  induction M with
  | zero =>
    intro k hk
    have : k = 0 := by omega
    subst this
    simpa [radialLogDerivListI, radialLogDerivRec] using SInterval.mem_smulInt 2 h2
  | succ m ih =>
    cases m with
    | zero =>
      intro k hk
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
      · simpa [radialLogDerivListI, radialLogDerivRec] using SInterval.mem_smulInt 2 h2
      · have h := SInterval.mem_smulInt (-2) h2
        simpa [radialLogDerivListI, radialLogDerivRec] using h
    | succ n =>
      intro k hk
      have hlen : (radialLogDerivListI sqrt2I (n + 1)).length = n + 2 :=
        radialLogDerivListI_length sqrt2I (n + 1)
      by_cases hlt : k ≤ n + 1
      · have hidx : k < (radialLogDerivListI sqrt2I (n + 1)).length := by omega
        have heq : (radialLogDerivListI sqrt2I (n + 2)).getD k SInterval.zero =
            (radialLogDerivListI sqrt2I (n + 1)).getD k SInterval.zero := by
          simp only [radialLogDerivListI, List.getD_eq_getElem?_getD,
            List.getElem?_append_left hidx]
        rw [heq]
        exact ih k hlt
      · have hk_eq : k = n + 2 := by omega
        subst hk_eq
        have heq : (radialLogDerivListI sqrt2I (n + 2)).getD (n + 2) SInterval.zero =
            ((radialLogDerivListI sqrt2I (n + 1)).getD (n + 1) SInterval.zero).neg.add
              (((radialLogDerivListI sqrt2I (n + 1)).getD n SInterval.zero).smulInt
                (4 * ((n + 1 : ℕ) : ℤ) ^ 2 + 2 * ((n + 1 : ℕ) : ℤ))) := by
          simp only [radialLogDerivListI, List.getD_eq_getElem?_getD]
          rw [List.getElem?_append_right (by omega : (radialLogDerivListI sqrt2I (n + 1)).length ≤
            n + 2), hlen, Nat.sub_self]
          rfl
        rw [heq, radialLogDerivRec]
        have h1 := SInterval.mem_neg (ih (n + 1) le_rfl)
        have h0 := SInterval.mem_smulInt (4 * ((n + 1 : ℕ) : ℤ) ^ 2 + 2 * ((n + 1 : ℕ) : ℤ))
          (ih n (by omega))
        have hsum := SInterval.mem_add h1 h0
        have heqR : -radialLogDerivRec (n + 1) +
            ((4 * ((n + 1 : ℕ) : ℤ) ^ 2 + 2 * ((n + 1 : ℕ) : ℤ) : ℤ) : ℝ) *
              radialLogDerivRec n =
            -radialLogDerivRec (n + 1) +
            (4 * ((n + 1 : ℕ) : ℝ) ^ 2 + 2 * ((n + 1 : ℕ) : ℝ)) * radialLogDerivRec n := by
          push_cast; ring
        rwa [heqR] at hsum

/-- Memoized list of `WPolyI` enclosures for `radialPowDerivRec 0..M` (each at weighted degree
`L` with `M ≤ L`). -/
def radialPowDerivListI (S L : ℕ) (sqrt2I : SInterval) : ℕ → List WPolyI
  | 0 => [WPolyI.const L (SInterval.ofInt S 1)]
  | n + 1 =>
      let prev := radialPowDerivListI S L sqrt2I n
      let logList := radialLogDerivListI sqrt2I n
      let inner := (List.range (n + 1)).foldl (fun acc j =>
        let term := WPolyI.smulI S L
          ((logList.getD j SInterval.zero).smulInt (n.choose j : ℤ))
          (prev.getD (n - j) WPolyI.zero)
        WPolyI.add L acc term) WPolyI.zero
      prev ++ [WPolyI.shiftP L inner]

private theorem foldl_wpolyAdd_encloses {S L : ℕ} (M : ℕ) (fI : ℕ → WPolyI)
    (fR : ℕ → ℝ → ℝ → ℝ) (h : ∀ j < M, WPolyEncloses S L (fI j) (fR j)) :
    WPolyEncloses S L
      ((List.range M).foldl (fun acc j => WPolyI.add L acc (fI j)) WPolyI.zero)
      (fun C p => ∑ j ∈ Finset.range M, fR j C p) := by
  induction M with
  | zero => simpa using WPolyEncloses.zero S L
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hprev := ih fun j hj => h j (Nat.lt_succ_of_lt hj)
    have hlast := h k (Nat.lt_succ_self k)
    have hadd := WPolyEncloses.add hprev hlast
    have hfun : (fun C p => (∑ j ∈ Finset.range k, fR j C p) + fR k C p) =
        fun C p => ∑ j ∈ Finset.range (k + 1), fR j C p := by
      ext C p; rw [Finset.sum_range_succ]
    rwa [hfun] at hadd

private theorem radialPowDerivListI_length (S L : ℕ) (sqrt2I : SInterval) (M : ℕ) :
    (radialPowDerivListI S L sqrt2I M).length = M + 1 := by
  induction M with
  | zero => rfl
  | succ k ih => simp [radialPowDerivListI, ih]

/-- Every entry `k ≤ M` of `radialPowDerivListI S L sqrt2I M` encloses `radialPowDerivRec k p`
as a weighted-degree-`k` polynomial (when `M ≤ L`). -/
theorem radialPowDerivListI_encloses {S L : ℕ} (hS : 0 < S) {sqrt2I : SInterval}
    (h2 : sqrt2I.Mem S (Real.sqrt 2)) (M : ℕ) (hML : M ≤ L) :
    ∀ k ≤ M, WPolyEncloses S k
      ((radialPowDerivListI S L sqrt2I M).getD k WPolyI.zero)
      (fun _ p => radialPowDerivRec k p) := by
  induction M with
  | zero =>
    intro k hk
    have : k = 0 := by omega
    subst this
    have h1 : WPolyEncloses S 0 (WPolyI.const L (SInterval.ofInt S 1)) (fun _ _ => (1 : ℝ)) := by
      refine ⟨fun i j hij => ?_, fun i j => if i = 0 ∧ j = 0 then 1 else 0, ?_, ?_⟩
      · unfold WPolyI.const
        by_cases hL' : 2 * i + j ≤ L
        · rw [WPolyI.ofFn_coeff_of_le L _ hL']
          have hne : ¬ (i = 0 ∧ j = 0) := by omega
          simp [hne]
        · exact WPolyI.ofFn_coeff_of_gt L _ hL'
      · intro i j hij
        have hi0 : i = 0 ∧ j = 0 := by omega
        rcases hi0 with ⟨rfl, rfl⟩
        unfold WPolyI.const
        rw [WPolyI.ofFn_coeff_of_le L _ (by omega)]
        simpa using SInterval.mem_ofInt hS 1
      · intro C p; simp [evalWeightedPolyR]
    simpa [radialPowDerivListI, radialPowDerivRec] using h1
  | succ n ih =>
    intro k hk
    have hlen : (radialPowDerivListI S L sqrt2I n).length = n + 1 :=
      radialPowDerivListI_length S L sqrt2I n
    by_cases hlt : k ≤ n
    · have hidx : k < (radialPowDerivListI S L sqrt2I n).length := by omega
      have heq : (radialPowDerivListI S L sqrt2I (n + 1)).getD k WPolyI.zero =
          (radialPowDerivListI S L sqrt2I n).getD k WPolyI.zero := by
        simp only [radialPowDerivListI, List.getD_eq_getElem?_getD,
          List.getElem?_append_left hidx]
      rw [heq]
      exact ih (by omega) k hlt
    · have hk_eq : k = n + 1 := by omega
      subst hk_eq
      have heq : (radialPowDerivListI S L sqrt2I (n + 1)).getD (n + 1) WPolyI.zero =
          WPolyI.shiftP L ((List.range (n + 1)).foldl (fun acc j =>
            WPolyI.add L acc (WPolyI.smulI S L
              (((radialLogDerivListI sqrt2I n).getD j SInterval.zero).smulInt (n.choose j : ℤ))
              ((radialPowDerivListI S L sqrt2I n).getD (n - j) WPolyI.zero))) WPolyI.zero) := by
        simp only [radialPowDerivListI, List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_right (by omega :
          (radialPowDerivListI S L sqrt2I n).length ≤ n + 1), hlen, Nat.sub_self]
        rfl
      rw [heq]
      -- Each summand has weighted degree ≤ n - j ≤ n, and `WPolyI.add L` / `WPolyI.smulI S L`
      -- preserve zero entries outside degree `n` when inputs vanish outside degree `n`.
      have hterm : ∀ j < n + 1, WPolyEncloses S n
          (WPolyI.smulI S L
            (((radialLogDerivListI sqrt2I n).getD j SInterval.zero).smulInt (n.choose j : ℤ))
            ((radialPowDerivListI S L sqrt2I n).getD (n - j) WPolyI.zero))
          (fun _ p => ((n.choose j : ℝ) * radialLogDerivRec j) * radialPowDerivRec (n - j) p) := by
        intro j hj
        have hprev := (ih (by omega) (n - j) (by omega)).mono (by omega : n - j ≤ n)
        have hlog := SInterval.mem_smulInt (n.choose j : ℤ)
          (radialLogDerivListI_mem h2 n j (by omega))
        have hlog' : (((radialLogDerivListI sqrt2I n).getD j SInterval.zero).smulInt
            (n.choose j : ℤ)).Mem S ((n.choose j : ℝ) * radialLogDerivRec j) := by
          simpa using hlog
        rcases hprev with ⟨hprev_z, a, ha, hf⟩
        refine ⟨fun i m him => ?_, fun i m =>
          ((n.choose j : ℝ) * radialLogDerivRec j) * a i m, ?_, ?_⟩
        · unfold WPolyI.smulI
          by_cases hmL : 2 * i + m ≤ L
          · rw [WPolyI.ofFn_coeff_of_le L _ hmL, hprev_z i m him]
            exact SInterval.mul_zero_right hS _
          · exact WPolyI.ofFn_coeff_of_gt L _ hmL
        · intro i m him
          unfold WPolyI.smulI
          rw [WPolyI.ofFn_coeff_of_le L _ (by omega)]
          exact SInterval.mem_mul hS hlog' (ha i m him)
        · intro C p
          dsimp only at hf ⊢; rw [hf C p]
          unfold evalWeightedPolyR
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          split_ifs <;> ring
      have hfold : ∀ K ≤ n + 1, WPolyEncloses S n
          ((List.range K).foldl (fun acc j =>
            WPolyI.add L acc (WPolyI.smulI S L
              (((radialLogDerivListI sqrt2I n).getD j SInterval.zero).smulInt (n.choose j : ℤ))
              ((radialPowDerivListI S L sqrt2I n).getD (n - j) WPolyI.zero))) WPolyI.zero)
          (fun _ p => ∑ j ∈ Finset.range K,
            (n.choose j : ℝ) * radialLogDerivRec j * radialPowDerivRec (n - j) p) := by
        intro K hK
        induction K with
        | zero => simpa using WPolyEncloses.zero S n
        | succ m ihm =>
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          set P1 := (List.range m).foldl (fun acc j =>
            WPolyI.add L acc (WPolyI.smulI S L
              (((radialLogDerivListI sqrt2I n).getD j SInterval.zero).smulInt (n.choose j : ℤ))
              ((radialPowDerivListI S L sqrt2I n).getD (n - j) WPolyI.zero))) WPolyI.zero
          set P2 := WPolyI.smulI S L
            (((radialLogDerivListI sqrt2I n).getD m SInterval.zero).smulInt (n.choose m : ℤ))
            ((radialPowDerivListI S L sqrt2I n).getD (n - m) WPolyI.zero)
          have h1 := ihm (by omega)
          have h2' := hterm m (by omega)
          rcases h1 with ⟨hz1, a1, ha1, hf1⟩
          rcases h2' with ⟨hz2, a2, ha2, hf2⟩
          refine ⟨fun i r hir => ?_, fun i r => a1 i r + a2 i r, ?_, ?_⟩
          · unfold WPolyI.add
            by_cases hrL : 2 * i + r ≤ L
            · rw [WPolyI.ofFn_coeff_of_le L _ hrL, hz1 i r hir, hz2 i r hir]; rfl
            · exact WPolyI.ofFn_coeff_of_gt L _ hrL
          · intro i r hir
            unfold WPolyI.add
            rw [WPolyI.ofFn_coeff_of_le L _ (by omega)]
            exact SInterval.mem_add (ha1 i r hir) (ha2 i r hir)
          · intro C p
            dsimp only at hf1 hf2 ⊢; rw [Finset.sum_range_succ, hf1 C p, hf2 C p]
            unfold evalWeightedPolyR
            simp only [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => ?_
            split_ifs <;> ring
      set innerP := (List.range (n + 1)).foldl (fun acc j =>
        WPolyI.add L acc (WPolyI.smulI S L
          (((radialLogDerivListI sqrt2I n).getD j SInterval.zero).smulInt (n.choose j : ℤ))
          ((radialPowDerivListI S L sqrt2I n).getD (n - j) WPolyI.zero))) WPolyI.zero
      have hinner := hfold (n + 1) le_rfl
      rcases hinner with ⟨hiz, ai, hai, hfi⟩
      have hsh : WPolyEncloses S (n + 1) (WPolyI.shiftP L innerP)
          (fun _ p => p * ∑ j ∈ Finset.range (n + 1),
            (n.choose j : ℝ) * radialLogDerivRec j * radialPowDerivRec (n - j) p) := by
        have hstep := WPolyEncloses.shiftP ⟨hiz, ai, hai, hfi⟩
        rcases hstep with ⟨hsz, as, has, hfs⟩
        have hcoeff_eq : ∀ i r,
            (WPolyI.shiftP L innerP).coeff i r = (WPolyI.shiftP (n + 1) innerP).coeff i r := by
          intro i r
          unfold WPolyI.shiftP
          by_cases hr1 : 2 * i + r ≤ n + 1
          · rw [WPolyI.ofFn_coeff_of_le L _ (by omega), WPolyI.ofFn_coeff_of_le (n + 1) _ hr1]
          · rw [WPolyI.ofFn_coeff_of_gt (n + 1) _ hr1]
            by_cases hrL : 2 * i + r ≤ L
            · rw [WPolyI.ofFn_coeff_of_le L _ hrL]
              split_ifs with hr0
              · exact hiz i (r - 1) (by omega)
              · rfl
            · exact WPolyI.ofFn_coeff_of_gt L _ hrL
        refine ⟨fun i r hir => by rw [hcoeff_eq]; exact hsz i r hir, as,
          fun i r hir => by rw [hcoeff_eq]; exact has i r hir, hfs⟩
      simpa [radialPowDerivRec] using hsh

/-- Memoized list of `WPolyI` enclosures for `radialPowTaylorRec 0..L` (each at weighted degree
`L`). -/
def radialPowTaylorListI (S L : ℕ) (sqrt2I : SInterval) : List WPolyI :=
  let dlist := radialPowDerivListI S L sqrt2I L
  (List.range (L + 1)).map fun k => WPolyI.divNat L (dlist.getD k WPolyI.zero) k.factorial

theorem radialPowTaylorListI_encloses {S L : ℕ} (hS : 0 < S) {sqrt2I : SInterval}
    (h2 : sqrt2I.Mem S (Real.sqrt 2)) {k : ℕ} (hk : k ≤ L) :
    WPolyEncloses S k
      ((radialPowTaylorListI S L sqrt2I).getD k WPolyI.zero)
      (fun _ p => radialPowTaylorRec k p) := by
  unfold radialPowTaylorListI
  dsimp only
  rw [WPolyI.getD_map_range_w _ (L + 1) _ k (by omega)]
  have hbase := radialPowDerivListI_encloses hS h2 L le_rfl k hk
  rcases hbase with ⟨hbz, a, ha, hf⟩
  refine ⟨fun i j hij => ?_, fun i j => a i j / (k.factorial : ℝ), ?_, ?_⟩
  · unfold WPolyI.divNat
    by_cases hL' : 2 * i + j ≤ L
    · rw [WPolyI.ofFn_coeff_of_le L _ hL', hbz i j hij]
      exact SInterval.divNat_zero (Nat.factorial_pos k)
    · exact WPolyI.ofFn_coeff_of_gt L _ hL'
  · intro i j hij
    unfold WPolyI.divNat
    rw [WPolyI.ofFn_coeff_of_le L _ (by omega)]
    exact SInterval.mem_divNat hS (ha i j hij) (Nat.factorial_pos k)
  · intro C p
    dsimp only at hf ⊢; unfold radialPowTaylorRec
    rw [hf C p]
    unfold evalWeightedPolyR
    simp only [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring

/-- Exact `SInterval` enclosure of `descPochReal a k` uniformly for `a ∈ aI`. -/
def descPochI (S : ℕ) (aI : SInterval) : ℕ → SInterval
  | 0 => SInterval.ofInt S 1
  | k + 1 => (descPochI S aI k).mul S (aI.sub (SInterval.ofInt S (k : ℤ)))

theorem descPochI_mem {S : ℕ} (hS : 0 < S) {aI : SInterval} {a : ℝ} (ha : aI.Mem S a) (k : ℕ) :
    (descPochI S aI k).Mem S (descPochReal a k) := by
  induction k with
  | zero => simpa [descPochI, descPochReal] using SInterval.mem_ofInt hS 1
  | succ m ih =>
    simpa [descPochI, descPochReal] using
      SInterval.mem_mul hS ih (SInterval.mem_sub ha (SInterval.mem_ofInt hS (m : ℤ)))

/-- Exact `SInterval` enclosure of `vPowTaylor a n m` uniformly for `a ∈ aI`. -/
def vPowTaylorI (S : ℕ) (aI : SInterval) (n m : ℕ) : SInterval :=
  let t1 := ((descPochI S aI n).divNat n.factorial).smulInt ((-4 : ℤ) ^ n)
  let a2 := (aI.smulInt 2).sub (SInterval.ofInt S (2 * n : ℤ))
  let t2 := ((descPochI S a2 m).divNat m.factorial).smulInt ((-2 : ℤ) ^ m)
  t1.mul S t2

theorem vPowTaylorI_mem {S : ℕ} (hS : 0 < S) {aI : SInterval} {a : ℝ} (ha : aI.Mem S a)
    (n m : ℕ) : (vPowTaylorI S aI n m).Mem S (vPowTaylor a n m) := by
  unfold vPowTaylorI vPowTaylor
  have h1 := SInterval.mem_smulInt ((-4 : ℤ) ^ n)
    (SInterval.mem_divNat hS (descPochI_mem hS ha n) (Nat.factorial_pos n))
  have ha2 : ((aI.smulInt 2).sub (SInterval.ofInt S (2 * n : ℤ))).Mem S (2 * a - 2 * (n : ℝ)) := by
    have h := SInterval.mem_sub (SInterval.mem_smulInt 2 ha) (SInterval.mem_ofInt hS (2 * n : ℤ))
    simpa [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] using h
  have h2 := SInterval.mem_smulInt ((-2 : ℤ) ^ m)
    (SInterval.mem_divNat hS (descPochI_mem hS ha2 m) (Nat.factorial_pos m))
  have hm := SInterval.mem_mul hS h1 h2
  simpa [Int.cast_pow, Int.cast_neg, Int.cast_ofNat] using hm

/-! ### C.2. Arbitrary-Order 2D Casimir PDE Transverse Table in `WPolyI` -/

/-- Safe shifted lookup in a memoized `List WPolyI` row. -/
def shiftLookupI (row : List WPolyI) (m d k : ℕ) : WPolyI :=
  if d ≤ m then row.getD (m - d + k) WPolyI.zero else WPolyI.zero

def shiftLookupD1I (L : ℕ) (row : List WPolyI) (m d : ℕ) : WPolyI :=
  if d ≤ m then WPolyI.smulInt L ((m - d + 1 : ℕ) : ℤ) (row.getD (m - d + 1) WPolyI.zero)
  else WPolyI.zero

def shiftLookupD2I (L : ℕ) (row : List WPolyI) (m d : ℕ) : WPolyI :=
  if d ≤ m then
    WPolyI.smulInt L (((m - d + 2 : ℕ) * (m - d + 1 : ℕ) : ℕ) : ℤ)
      (row.getD (m - d + 2) WPolyI.zero)
  else WPolyI.zero

/-- Exact `WPolyI` mirror of `casimirRowRHS` at weighted degree cap `L` (linear in `row1, row2`
and linear in `C2`, represented via `WPolyI.shiftC L`). -/
def casimirRowRHSI (S L : ℕ) (sI pI : SInterval) (q1 : ℕ) (row1 row2 : List WPolyI)
    (m : ℕ) : WPolyI :=
  let sp1I := sI.add (SInterval.ofInt S 1)
  let yy1 : ℤ := ((2 * q1 * (2 * q1 - 1) : ℕ) : ℤ)
  let twoq1 : ℤ := ((2 * q1 : ℕ) : ℤ)
  let twoq2 : ℤ := ((2 * (q1 - 1) : ℕ) : ℤ)
  let t1 := WPolyI.add L
    (WPolyI.divNat L (shiftLookupD2I L row1 m 0) 4)
    (WPolyI.sub L
      (WPolyI.sub L (WPolyI.divNat L (shiftLookupD2I L row1 m 1) 2)
        (shiftLookupD2I L row1 m 2))
      (WPolyI.smulInt L 2 (shiftLookupD2I L row1 m 3)))
  let t2 := WPolyI.sub L (WPolyI.neg L (shiftLookupD2I L row2 m 0))
    (WPolyI.smulInt L 6 (shiftLookupD2I L row2 m 1))
  let t3 := WPolyI.smulInt L yy1
    (WPolyI.sub L (WPolyI.neg L (shiftLookupI row1 m 0 0))
      (WPolyI.smulInt L 6 (shiftLookupI row1 m 1 0)))
  let t4 := WPolyI.smulInt L twoq1
    (WPolyI.sub L (WPolyI.sub L (shiftLookupD1I L row1 m 0)
      (WPolyI.smulInt L 4 (shiftLookupD1I L row1 m 1)))
      (WPolyI.smulInt L 12 (shiftLookupD1I L row1 m 2)))
  let t5 := WPolyI.smulI S L (sp1I.smulInt (-8 * twoq1))
    (WPolyI.add L (WPolyI.divNat L (shiftLookupI row1 m 0 0) 2)
      (shiftLookupI row1 m 1 0))
  let t6 := WPolyI.smulInt L (-2 * twoq1)
    (WPolyI.sub L (WPolyI.divNat L (shiftLookupI row1 m 0 0) 2)
      (shiftLookupI row1 m 1 0))
  let t7 := WPolyI.smulInt L (-4 * twoq2 * ((m + 1 : ℕ) : ℤ)) (row2.getD (m + 1) WPolyI.zero)
  let u2Coeff := (sp1I.smulInt (-4)).sub (SInterval.ofInt S 2)
  let t8 := WPolyI.smulI S L u2Coeff
    (WPolyI.add L (WPolyI.add L (WPolyI.divNat L (shiftLookupD1I L row1 m 0) 4)
      (shiftLookupD1I L row1 m 1)) (shiftLookupD1I L row1 m 2))
  let r2Coeff := ((sp1I.smulInt (-4)).add (SInterval.ofInt S 2)).smulInt ((m + 1 : ℕ) : ℤ)
  let t9 := WPolyI.smulI S L r2Coeff (row2.getD (m + 1) WPolyI.zero)
  let r10 := shiftLookupI row1 m 0 0
  let t10 := WPolyI.smulInt L (-2)
    (WPolyI.add L
      (WPolyI.add L (WPolyI.smulI S L (pI.smulInt 2) r10) (WPolyI.shiftC L r10))
      (WPolyI.smulI S L (pI.smulInt 4) (shiftLookupI row1 m 1 0)))
  WPolyI.add L
    (WPolyI.add L (WPolyI.add L (WPolyI.add L t1 t2) (WPolyI.add L t3 t4))
      (WPolyI.add L (WPolyI.add L t5 t6) t7))
    (WPolyI.add L (WPolyI.add L t8 t9) t10)

/-- Memoized solver for `(1 + 2x - 4x² - 8x³) c(x) = f(x)` returning `[c 0, …, c M]`. -/
def casimirSolveRowListI (L : ℕ) (fRow : List WPolyI) : ℕ → List WPolyI
  | 0 => [fRow.getD 0 WPolyI.zero]
  | 1 =>
      let c0 := fRow.getD 0 WPolyI.zero
      let c1 := WPolyI.sub L (fRow.getD 1 WPolyI.zero) (WPolyI.smulInt L 2 c0)
      [c0, c1]
  | 2 =>
      let prev := casimirSolveRowListI L fRow 1
      let c0 := prev.getD 0 WPolyI.zero
      let c1 := prev.getD 1 WPolyI.zero
      let c2 := WPolyI.add L (WPolyI.sub L (fRow.getD 2 WPolyI.zero) (WPolyI.smulInt L 2 c1))
        (WPolyI.smulInt L 4 c0)
      prev ++ [c2]
  | k + 3 =>
      let prev := casimirSolveRowListI L fRow (k + 2)
      let ck2 := prev.getD (k + 2) WPolyI.zero
      let ck1 := prev.getD (k + 1) WPolyI.zero
      let ck0 := prev.getD k WPolyI.zero
      let ck3 := WPolyI.add L
        (WPolyI.add L (WPolyI.sub L (fRow.getD (k + 3) WPolyI.zero) (WPolyI.smulInt L 2 ck2))
          (WPolyI.smulInt L 4 ck1))
        (WPolyI.smulInt L 8 ck0)
      prev ++ [ck3]

/-- Memoized consecutive row pair `(row n, row (n - 1))` of the 2D Casimir PDE table in `WPolyI`,
computing entries `m = 0 .. L - 2 * n`. -/
def casimirTransversePairI (S L : ℕ) (sI pI : SInterval) (diagRow : List WPolyI) :
    ℕ → List WPolyI × List WPolyI
  | 0 => (diagRow, [])
  | q1 + 1 =>
      let prev := casimirTransversePairI S L sI pI diagRow q1
      let piv : ℕ := (q1 + 1) ^ 2
      let mMax := L - 2 * (q1 + 1)
      let fRow := (List.range (mMax + 1)).map fun m =>
        WPolyI.divNat L (WPolyI.neg L (casimirRowRHSI S L sI pI q1 prev.1 prev.2 m)) piv
      (casimirSolveRowListI L fRow mMax, prev.1)

/-- Full memoized 2D Casimir PDE table `[row 0, …, row (L / 2)]` in `WPolyI`. -/
def casimirTransverseTableI (S L : ℕ) (sI pI : SInterval) (diagRow : List WPolyI) :
    List (List WPolyI) :=
  (List.range (L / 2 + 1)).map fun n => (casimirTransversePairI S L sI pI diagRow n).1

private theorem wpolyEncloses_shiftC_capped {S L d : ℕ} {P : WPolyI} {f : ℝ → ℝ → ℝ}
    (hP : WPolyEncloses S d P f) (hd : d + 2 ≤ L) :
    WPolyEncloses S (d + 2) (WPolyI.shiftC L P) (fun C p => C * f C p) := by
  have h1 := WPolyEncloses.shiftC hP
  rcases hP with ⟨hpz, _, _, _⟩
  rcases h1 with ⟨hsz, a, ha, hf⟩
  have hceq : ∀ i j, (WPolyI.shiftC L P).coeff i j = (WPolyI.shiftC (d + 2) P).coeff i j := by
    intro i j
    unfold WPolyI.shiftC
    by_cases h2 : 2 * i + j ≤ d + 2
    · rw [WPolyI.ofFn_coeff_of_le L _ (by omega), WPolyI.ofFn_coeff_of_le (d + 2) _ h2]
    · rw [WPolyI.ofFn_coeff_of_gt (d + 2) _ h2]
      by_cases hL : 2 * i + j ≤ L
      · rw [WPolyI.ofFn_coeff_of_le L _ hL]
        split_ifs with hi0
        · exact hpz (i - 1) j (by omega)
        · rfl
      · exact WPolyI.ofFn_coeff_of_gt L _ hL
  exact ⟨fun i j hij => by rw [hceq]; exact hsz i j hij, a,
    fun i j hij => by rw [hceq]; exact ha i j hij, hf⟩

private theorem wpolyEncloses_add_capped {S L d : ℕ} {P Q : WPolyI} {f g : ℝ → ℝ → ℝ}
    (hP : WPolyEncloses S d P f) (hQ : WPolyEncloses S d Q g) (hd : d ≤ L) :
    WPolyEncloses S d (WPolyI.add L P Q) (fun C p => f C p + g C p) := by
  rcases hP with ⟨hz1, a1, ha1, hf1⟩
  rcases hQ with ⟨hz2, a2, ha2, hf2⟩
  refine ⟨fun i j hij => ?_, fun i j => a1 i j + a2 i j, ?_, ?_⟩
  · unfold WPolyI.add
    by_cases hL : 2 * i + j ≤ L
    · rw [WPolyI.ofFn_coeff_of_le L _ hL, hz1 i j hij, hz2 i j hij]; rfl
    · exact WPolyI.ofFn_coeff_of_gt L _ hL
  · intro i j hij
    unfold WPolyI.add; rw [WPolyI.ofFn_coeff_of_le L _ (by omega)]
    exact SInterval.mem_add (ha1 i j hij) (ha2 i j hij)
  · intro C p; dsimp only; rw [hf1, hf2]; unfold evalWeightedPolyR
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by split_ifs <;> ring

private theorem wpolyEncloses_sub_capped {S L d : ℕ} {P Q : WPolyI} {f g : ℝ → ℝ → ℝ}
    (hP : WPolyEncloses S d P f) (hQ : WPolyEncloses S d Q g) (hd : d ≤ L) :
    WPolyEncloses S d (WPolyI.sub L P Q) (fun C p => f C p - g C p) := by
  rcases hP with ⟨hz1, a1, ha1, hf1⟩
  rcases hQ with ⟨hz2, a2, ha2, hf2⟩
  refine ⟨fun i j hij => ?_, fun i j => a1 i j - a2 i j, ?_, ?_⟩
  · unfold WPolyI.sub
    by_cases hL : 2 * i + j ≤ L
    · rw [WPolyI.ofFn_coeff_of_le L _ hL, hz1 i j hij, hz2 i j hij]; rfl
    · exact WPolyI.ofFn_coeff_of_gt L _ hL
  · intro i j hij
    unfold WPolyI.sub; rw [WPolyI.ofFn_coeff_of_le L _ (by omega)]
    exact SInterval.mem_sub (ha1 i j hij) (ha2 i j hij)
  · intro C p; dsimp only; rw [hf1, hf2]; unfold evalWeightedPolyR
    simp only [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by split_ifs <;> ring

private theorem wpolyEncloses_neg_capped {S L d : ℕ} {P : WPolyI} {f : ℝ → ℝ → ℝ}
    (hP : WPolyEncloses S d P f) (hd : d ≤ L) :
    WPolyEncloses S d (WPolyI.neg L P) (fun C p => -f C p) := by
  rcases hP with ⟨hz, a, ha, hf⟩
  refine ⟨fun i j hij => ?_, fun i j => -a i j, ?_, ?_⟩
  · unfold WPolyI.neg
    by_cases hL : 2 * i + j ≤ L
    · rw [WPolyI.ofFn_coeff_of_le L _ hL, hz i j hij]; rfl
    · exact WPolyI.ofFn_coeff_of_gt L _ hL
  · intro i j hij
    unfold WPolyI.neg; rw [WPolyI.ofFn_coeff_of_le L _ (by omega)]
    exact SInterval.mem_neg (ha i j hij)
  · intro C p; dsimp only; rw [hf]; unfold evalWeightedPolyR
    simp only [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by split_ifs <;> ring

private theorem wpolyEncloses_smulInt_capped {S L d : ℕ} (c : ℤ) {P : WPolyI} {f : ℝ → ℝ → ℝ}
    (hP : WPolyEncloses S d P f) (hd : d ≤ L) :
    WPolyEncloses S d (WPolyI.smulInt L c P) (fun C p => (c : ℝ) * f C p) := by
  rcases hP with ⟨hz, a, ha, hf⟩
  refine ⟨fun i j hij => ?_, fun i j => (c : ℝ) * a i j, ?_, ?_⟩
  · unfold WPolyI.smulInt
    by_cases hL : 2 * i + j ≤ L
    · rw [WPolyI.ofFn_coeff_of_le L _ hL, hz i j hij]; simp [SInterval.smulInt, SInterval.zero]
    · exact WPolyI.ofFn_coeff_of_gt L _ hL
  · intro i j hij
    unfold WPolyI.smulInt; rw [WPolyI.ofFn_coeff_of_le L _ (by omega)]
    exact SInterval.mem_smulInt c (ha i j hij)
  · intro C p; dsimp only; rw [hf]; unfold evalWeightedPolyR
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring

private theorem wpolyEncloses_divNat_capped {S L d : ℕ} (hS : 0 < S) {P : WPolyI}
    {f : ℝ → ℝ → ℝ} (hP : WPolyEncloses S d P f) {k : ℕ} (hk : 0 < k) (hd : d ≤ L) :
    WPolyEncloses S d (WPolyI.divNat L P k) (fun C p => f C p / (k : ℝ)) := by
  rcases hP with ⟨hz, a, ha, hf⟩
  refine ⟨fun i j hij => ?_, fun i j => a i j / (k : ℝ), ?_, ?_⟩
  · unfold WPolyI.divNat
    by_cases hL : 2 * i + j ≤ L
    · rw [WPolyI.ofFn_coeff_of_le L _ hL, hz i j hij]
      exact SInterval.divNat_zero hk
    · exact WPolyI.ofFn_coeff_of_gt L _ hL
  · intro i j hij
    unfold WPolyI.divNat; rw [WPolyI.ofFn_coeff_of_le L _ (by omega)]
    exact SInterval.mem_divNat hS (ha i j hij) hk
  · intro C p; dsimp only; rw [hf]; unfold evalWeightedPolyR
    simp only [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring

private theorem wpolyEncloses_smulI_capped {S L d : ℕ} (hS : 0 < S) {cI : SInterval} {c : ℝ}
    (hc : cI.Mem S c) {P : WPolyI} {f : ℝ → ℝ → ℝ} (hP : WPolyEncloses S d P f) (hd : d ≤ L) :
    WPolyEncloses S d (WPolyI.smulI S L cI P) (fun C p => c * f C p) := by
  rcases hP with ⟨hz, a, ha, hf⟩
  refine ⟨fun i j hij => ?_, fun i j => c * a i j, ?_, ?_⟩
  · unfold WPolyI.smulI
    by_cases hL : 2 * i + j ≤ L
    · rw [WPolyI.ofFn_coeff_of_le L _ hL, hz i j hij]
      exact SInterval.mul_zero_right hS _
    · exact WPolyI.ofFn_coeff_of_gt L _ hL
  · intro i j hij
    unfold WPolyI.smulI; rw [WPolyI.ofFn_coeff_of_le L _ (by omega)]
    exact SInterval.mem_mul hS hc (ha i j hij)
  · intro C p; dsimp only; rw [hf]; unfold evalWeightedPolyR
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring

private theorem casimirSolveRowListI_length (L : ℕ) (fRow : List WPolyI) (M : ℕ) :
    (casimirSolveRowListI L fRow M).length = M + 1 := by
  induction M with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero => rfl
    | succ m =>
      cases m with
      | zero => simp [casimirSolveRowListI]
      | succ r => simp [casimirSolveRowListI, ih]

private theorem casimirSolveRowListI_encloses {S L nTarget M : ℕ} (hML : 2 * nTarget + M ≤ L)
    {fRow : List WPolyI} {fR : ℝ → ℝ → ℕ → ℝ}
    (hf : ∀ m ≤ M, WPolyEncloses S (2 * nTarget + m) (fRow.getD m WPolyI.zero)
      (fun C p => fR C p m)) :
    ∀ m ≤ M, WPolyEncloses S (2 * nTarget + m)
      ((casimirSolveRowListI L fRow M).getD m WPolyI.zero)
      (fun C p => casimirSolveRow (fR C p) m) := by
  induction M with
  | zero =>
    intro m hm
    obtain rfl : m = 0 := by omega
    simpa [casimirSolveRowListI, casimirSolveRow] using hf 0 le_rfl
  | succ k ih =>
    cases k with
    | zero =>
      intro m hm
      rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl
      · simpa [casimirSolveRowListI, casimirSolveRow] using hf 0 (by omega)
      · have h0 := (hf 0 (by omega)).mono (by omega : 2 * nTarget + 0 ≤ 2 * nTarget + 1)
        have h1 := hf 1 le_rfl
        have hsub := wpolyEncloses_sub_capped h1
          (wpolyEncloses_smulInt_capped 2 h0 (by omega)) (by omega)
        simpa [casimirSolveRowListI, casimirSolveRow] using hsub
    | succ r =>
      cases r with
      | zero =>
        intro m hm
        have hprev := ih (by omega) (fun j hj => hf j (by omega))
        by_cases hlt : m ≤ 1
        · have hidx : m < (casimirSolveRowListI L fRow 1).length := by
            rw [casimirSolveRowListI_length]; omega
          have heq : (casimirSolveRowListI L fRow 2).getD m WPolyI.zero =
              (casimirSolveRowListI L fRow 1).getD m WPolyI.zero := by
            rw [show casimirSolveRowListI L fRow 2 = casimirSolveRowListI L fRow 1 ++
              [WPolyI.add L (WPolyI.sub L (fRow.getD 2 WPolyI.zero)
                (WPolyI.smulInt L 2 ((casimirSolveRowListI L fRow 1).getD 1 WPolyI.zero)))
                (WPolyI.smulInt L 4 ((casimirSolveRowListI L fRow 1).getD 0 WPolyI.zero))]
              from rfl]
            simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hidx]
          rw [heq]; exact hprev m hlt
        · obtain rfl : m = 2 := by omega
          have hlen := casimirSolveRowListI_length L fRow 1
          have heq : (casimirSolveRowListI L fRow 2).getD 2 WPolyI.zero =
              WPolyI.add L
                (WPolyI.sub L (fRow.getD 2 WPolyI.zero)
                  (WPolyI.smulInt L 2 ((casimirSolveRowListI L fRow 1).getD 1 WPolyI.zero)))
                (WPolyI.smulInt L 4 ((casimirSolveRowListI L fRow 1).getD 0 WPolyI.zero)) := by
            rw [show casimirSolveRowListI L fRow 2 = casimirSolveRowListI L fRow 1 ++
              [WPolyI.add L (WPolyI.sub L (fRow.getD 2 WPolyI.zero)
                (WPolyI.smulInt L 2 ((casimirSolveRowListI L fRow 1).getD 1 WPolyI.zero)))
                (WPolyI.smulInt L 4 ((casimirSolveRowListI L fRow 1).getD 0 WPolyI.zero))]
              from rfl]
            simp only [List.getD_eq_getElem?_getD]
            rw [List.getElem?_append_right (by omega :
              (casimirSolveRowListI L fRow 1).length ≤ 2), hlen, Nat.sub_self]; rfl
          rw [heq]
          have hc0 := (hprev 0 (by omega)).mono (by omega : 2 * nTarget + 0 ≤ 2 * nTarget + 2)
          have hc1 := (hprev 1 le_rfl).mono (by omega : 2 * nTarget + 1 ≤ 2 * nTarget + 2)
          have hf2 := hf 2 le_rfl
          have hsub := wpolyEncloses_sub_capped hf2
            (wpolyEncloses_smulInt_capped 2 hc1 (by omega)) (by omega)
          have hres := wpolyEncloses_add_capped hsub
            (wpolyEncloses_smulInt_capped 4 hc0 (by omega)) (by omega)
          simpa [casimirSolveRow] using hres
      | succ t =>
        intro m hm
        have hprev := ih (by omega) (fun j hj => hf j (by omega))
        by_cases hlt : m ≤ t + 2
        · have hidx : m < (casimirSolveRowListI L fRow (t + 2)).length := by
            rw [casimirSolveRowListI_length]; omega
          have heq : (casimirSolveRowListI L fRow (t + 3)).getD m WPolyI.zero =
              (casimirSolveRowListI L fRow (t + 2)).getD m WPolyI.zero := by
            rw [show casimirSolveRowListI L fRow (t + 3) = casimirSolveRowListI L fRow (t + 2) ++
              [WPolyI.add L
                (WPolyI.add L
                  (WPolyI.sub L (fRow.getD (t + 3) WPolyI.zero)
                    (WPolyI.smulInt L 2 ((casimirSolveRowListI L fRow (t + 2)).getD (t + 2)
                      WPolyI.zero)))
                  (WPolyI.smulInt L 4 ((casimirSolveRowListI L fRow (t + 2)).getD (t + 1)
                    WPolyI.zero)))
                (WPolyI.smulInt L 8 ((casimirSolveRowListI L fRow (t + 2)).getD t WPolyI.zero))]
              from rfl]
            simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hidx]
          rw [heq]; exact hprev m hlt
        · obtain rfl : m = t + 3 := by omega
          have hlen := casimirSolveRowListI_length L fRow (t + 2)
          set ck3 := WPolyI.add L
            (WPolyI.add L
              (WPolyI.sub L (fRow.getD (t + 3) WPolyI.zero)
                (WPolyI.smulInt L 2 ((casimirSolveRowListI L fRow (t + 2)).getD (t + 2)
                  WPolyI.zero)))
              (WPolyI.smulInt L 4 ((casimirSolveRowListI L fRow (t + 2)).getD (t + 1)
                WPolyI.zero)))
            (WPolyI.smulInt L 8 ((casimirSolveRowListI L fRow (t + 2)).getD t WPolyI.zero))
          have heq : (casimirSolveRowListI L fRow (t + 3)).getD (t + 3) WPolyI.zero = ck3 := by
            rw [show casimirSolveRowListI L fRow (t + 3) =
              casimirSolveRowListI L fRow (t + 2) ++ [ck3] from rfl]
            simp only [List.getD_eq_getElem?_getD]
            rw [List.getElem?_append_right (by omega :
              (casimirSolveRowListI L fRow (t + 2)).length ≤ t + 3), hlen, Nat.sub_self]; rfl
          rw [heq]
          have hc0 := (hprev t (by omega)).mono (by omega : 2 * nTarget + t ≤ 2 * nTarget + (t + 3))
          have hc1 := (hprev (t + 1) (by omega)).mono
            (by omega : 2 * nTarget + (t + 1) ≤ 2 * nTarget + (t + 3))
          have hc2 := (hprev (t + 2) le_rfl).mono
            (by omega : 2 * nTarget + (t + 2) ≤ 2 * nTarget + (t + 3))
          have hf3 := hf (t + 3) le_rfl
          have hres := wpolyEncloses_add_capped
            (wpolyEncloses_add_capped
              (wpolyEncloses_sub_capped hf3 (wpolyEncloses_smulInt_capped 2 hc2 (by omega))
                (by omega))
              (wpolyEncloses_smulInt_capped 4 hc1 (by omega)) (by omega))
            (wpolyEncloses_smulInt_capped 8 hc0 (by omega)) (by omega)
          convert hres using 1
          ext C p
          change fR C p (t + 3) - 2 * casimirSolveRow (fR C p) (t + 2) +
            4 * casimirSolveRow (fR C p) (t + 1) + 8 * casimirSolveRow (fR C p) t = _
          push_cast; ring

private theorem casimirRowRHSI_encloses {S L q1 m : ℕ} (hS : 0 < S) (hm : 2 * (q1 + 1) + m ≤ L)
    {sI pI : SInterval} {sVal pVal : ℝ} (hsI : sI.Mem S sVal) (hpI : pI.Mem S pVal)
    {row1I row2I : List WPolyI} {row1R row2R : ℝ → ℝ → ℕ → ℝ}
    (h1 : ∀ j, 2 * q1 + j ≤ L → WPolyEncloses S (2 * q1 + j) (row1I.getD j WPolyI.zero)
      (fun C p => row1R C p j))
    (h2 : ∀ j, 2 * (q1 - 1) + j ≤ L →
      WPolyEncloses S (2 * (q1 - 1) + j) (row2I.getD j WPolyI.zero) (fun C p => row2R C p j)) :
    WPolyEncloses S (2 * (q1 + 1) + m) (casimirRowRHSI S L sI pI q1 row1I row2I m)
      (fun C p => casimirRowRHS C sVal pVal q1 (row1R C p) (row2R C p) m) := by
  set D := 2 * (q1 + 1) + m
  have hD : D ≤ L := hm
  have hsh1 : ∀ d, WPolyEncloses S D (shiftLookupI row1I m d 0)
      (fun C p => shiftLookup (row1R C p) m d 0) := by
    intro d; unfold shiftLookupI shiftLookup
    split_ifs with hd
    · exact (h1 (m - d + 0) (by omega)).mono (by omega)
    · exact WPolyEncloses.zero S D
  have hsh1D1 : ∀ d, WPolyEncloses S D (shiftLookupD1I L row1I m d)
      (fun C p => shiftLookupD1 (row1R C p) m d) := by
    intro d; unfold shiftLookupD1I shiftLookupD1
    split_ifs with hd
    · exact wpolyEncloses_smulInt_capped _ ((h1 (m - d + 1) (by omega)).mono (by omega)) hD
    · exact WPolyEncloses.zero S D
  have hsh1D2 : ∀ d, WPolyEncloses S D (shiftLookupD2I L row1I m d)
      (fun C p => shiftLookupD2 (row1R C p) m d) := by
    intro d; unfold shiftLookupD2I shiftLookupD2
    split_ifs with hd
    · exact wpolyEncloses_smulInt_capped _ ((h1 (m - d + 2) (by omega)).mono (by omega)) hD
    · exact WPolyEncloses.zero S D
  have hsh2D2 : ∀ d, WPolyEncloses S D (shiftLookupD2I L row2I m d)
      (fun C p => shiftLookupD2 (row2R C p) m d) := by
    intro d; unfold shiftLookupD2I shiftLookupD2
    split_ifs with hd
    · exact wpolyEncloses_smulInt_capped _ ((h2 (m - d + 2) (by omega)).mono (by omega)) hD
    · exact WPolyEncloses.zero S D
  have hr2m1 : WPolyEncloses S D (row2I.getD (m + 1) WPolyI.zero)
      (fun C p => row2R C p (m + 1)) := (h2 (m + 1) (by omega)).mono (by omega)
  have hsp1 : (sI.add (SInterval.ofInt S 1)).Mem S (sVal + 1) :=
    SInterval.mem_add hsI (by simpa using SInterval.mem_ofInt hS 1)
  have ht1 := wpolyEncloses_add_capped
    (wpolyEncloses_divNat_capped hS (hsh1D2 0) (by decide : 0 < 4) hD)
    (wpolyEncloses_sub_capped
      (wpolyEncloses_sub_capped (wpolyEncloses_divNat_capped hS (hsh1D2 1) (by decide : 0 < 2) hD)
        (hsh1D2 2) hD)
      (wpolyEncloses_smulInt_capped 2 (hsh1D2 3) hD) hD) hD
  have ht2 := wpolyEncloses_sub_capped
    (wpolyEncloses_neg_capped (hsh2D2 0) hD)
    (wpolyEncloses_smulInt_capped 6 (hsh2D2 1) hD) hD
  have ht3 := wpolyEncloses_smulInt_capped ((2 * q1 * (2 * q1 - 1) : ℕ) : ℤ)
    (wpolyEncloses_sub_capped (wpolyEncloses_neg_capped (hsh1 0) hD)
      (wpolyEncloses_smulInt_capped 6 (hsh1 1) hD) hD) hD
  have ht4 := wpolyEncloses_smulInt_capped ((2 * q1 : ℕ) : ℤ)
    (wpolyEncloses_sub_capped
      (wpolyEncloses_sub_capped (hsh1D1 0) (wpolyEncloses_smulInt_capped 4 (hsh1D1 1) hD) hD)
      (wpolyEncloses_smulInt_capped 12 (hsh1D1 2) hD) hD) hD
  have ht5 := wpolyEncloses_smulI_capped hS
    (SInterval.mem_smulInt (-8 * ((2 * q1 : ℕ) : ℤ)) hsp1)
    (wpolyEncloses_add_capped
      (wpolyEncloses_divNat_capped hS (hsh1 0) (by decide : 0 < 2) hD) (hsh1 1) hD) hD
  have ht6 := wpolyEncloses_smulInt_capped (-2 * ((2 * q1 : ℕ) : ℤ))
    (wpolyEncloses_sub_capped
      (wpolyEncloses_divNat_capped hS (hsh1 0) (by decide : 0 < 2) hD) (hsh1 1) hD) hD
  have ht7 := wpolyEncloses_smulInt_capped
    (-4 * ((2 * (q1 - 1) : ℕ) : ℤ) * ((m + 1 : ℕ) : ℤ)) hr2m1 hD
  have hu2c := SInterval.mem_sub (SInterval.mem_smulInt (-4) hsp1) (SInterval.mem_ofInt hS 2)
  have ht8 := wpolyEncloses_smulI_capped hS hu2c
    (wpolyEncloses_add_capped
      (wpolyEncloses_add_capped (wpolyEncloses_divNat_capped hS (hsh1D1 0) (by decide : 0 < 4) hD)
        (hsh1D1 1) hD)
      (hsh1D1 2) hD) hD
  have hr2c := SInterval.mem_smulInt ((m + 1 : ℕ) : ℤ)
    (SInterval.mem_add (SInterval.mem_smulInt (-4) hsp1) (SInterval.mem_ofInt hS 2))
  have ht9 := wpolyEncloses_smulI_capped hS hr2c hr2m1 hD
  have hr10_low : WPolyEncloses S (2 * q1 + m) (shiftLookupI row1I m 0 0)
      (fun C p => shiftLookup (row1R C p) m 0 0) := by
    simpa [shiftLookupI, shiftLookup] using h1 m (by omega)
  have hCshift : WPolyEncloses S D (WPolyI.shiftC L (shiftLookupI row1I m 0 0))
      (fun C p => C * shiftLookup (row1R C p) m 0 0) :=
    (wpolyEncloses_shiftC_capped (L := L) hr10_low (by omega)).mono (by omega)
  have ht10 := wpolyEncloses_smulInt_capped (-2)
    (wpolyEncloses_add_capped
      (wpolyEncloses_add_capped
        (wpolyEncloses_smulI_capped hS (SInterval.mem_smulInt 2 hpI) (hsh1 0) hD)
        hCshift hD)
      (wpolyEncloses_smulI_capped hS (SInterval.mem_smulInt 4 hpI) (hsh1 1) hD) hD) hD
  have hall := wpolyEncloses_add_capped
    (wpolyEncloses_add_capped
      (wpolyEncloses_add_capped (wpolyEncloses_add_capped ht1 ht2 hD)
        (wpolyEncloses_add_capped ht3 ht4 hD) hD)
      (wpolyEncloses_add_capped (wpolyEncloses_add_capped ht5 ht6 hD) ht7 hD) hD)
    (wpolyEncloses_add_capped (wpolyEncloses_add_capped ht8 ht9 hD) ht10 hD) hD
  unfold casimirRowRHSI
  dsimp only
  convert hall using 1
  ext C p; unfold casimirRowRHS; push_cast; ring

/-- **Arbitrary-order 2D Casimir PDE table reflection:** every `(n, m)` entry with `2 n + m ≤ L`
of `casimirTransverseTableI` encloses `casimirTransverseTaylor C sVal pVal (diagR C p) n m`. -/
theorem casimirTransverseTableI_encloses {S L : ℕ} (hS : 0 < S)
    {sI pI : SInterval} {sVal pVal : ℝ} (hsI : sI.Mem S sVal) (hpI : pI.Mem S pVal)
    {diagRow : List WPolyI} {diagR : ℝ → ℝ → ℕ → ℝ}
    (hdiag : ∀ m ≤ L, WPolyEncloses S m (diagRow.getD m WPolyI.zero) (fun C p => diagR C p m)) :
    ∀ n m, 2 * n + m ≤ L →
      WPolyEncloses S (2 * n + m)
        (((casimirTransverseTableI S L sI pI diagRow).getD n []).getD m WPolyI.zero)
        (fun C p => casimirTransverseTaylor C sVal pVal (diagR C p) n m) := by
  have hpair : ∀ n, 2 * n ≤ L →
      (∀ m, 2 * n + m ≤ L →
        WPolyEncloses S (2 * n + m)
          ((casimirTransversePairI S L sI pI diagRow n).1.getD m WPolyI.zero)
          (fun C p => (casimirTransversePair C sVal pVal (diagR C p) n).1 m)) ∧
      (∀ m, 2 * (n - 1) + m ≤ L →
        WPolyEncloses S (2 * (n - 1) + m)
          ((casimirTransversePairI S L sI pI diagRow n).2.getD m WPolyI.zero)
          (fun C p => (casimirTransversePair C sVal pVal (diagR C p) n).2 m)) := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨fun m hm => ?_, fun m _ => ?_⟩
      · simpa [casimirTransversePairI, casimirTransversePair] using hdiag m (by omega)
      · simpa [casimirTransversePairI, casimirTransversePair] using WPolyEncloses.zero S m
    | succ q1 ih =>
      intro h2n
      obtain ⟨hprev1, hprev2⟩ := ih (by omega)
      refine ⟨fun m hm => ?_, ?_⟩
      · simp only [casimirTransversePairI, casimirTransversePair]
        set mMax := L - 2 * (q1 + 1)
        have hstep := casimirSolveRowListI_encloses (S := S) (L := L) (nTarget := q1 + 1)
          (M := mMax) (by omega)
          (fRow := (List.range (mMax + 1)).map fun j =>
            WPolyI.divNat L (WPolyI.neg L
              (casimirRowRHSI S L sI pI q1
                (casimirTransversePairI S L sI pI diagRow q1).1
                (casimirTransversePairI S L sI pI diagRow q1).2 j)) ((q1 + 1) ^ 2))
          (fR := fun C p j =>
            -casimirRowRHS C sVal pVal q1
              (casimirTransversePair C sVal pVal (diagR C p) q1).1
              (casimirTransversePair C sVal pVal (diagR C p) q1).2 j /
                (((q1 + 1 : ℕ) : ℝ) ^ 2)) ?_ m (by omega)
        · exact hstep
        · intro j hj
          rw [WPolyI.getD_map_range_w _ (mMax + 1) _ j (by omega)]
          have hjL : 2 * (q1 + 1) + j ≤ L := by omega
          have hrhs := casimirRowRHSI_encloses (L := L) hS hjL hsI hpI hprev1 hprev2
          have hneg := wpolyEncloses_neg_capped (L := L) hrhs hjL
          have hdiv := wpolyEncloses_divNat_capped (L := L) hS hneg
            (by positivity : 0 < (q1 + 1) ^ 2) hjL
          simpa [Nat.cast_pow] using hdiv
      · intro j hj
        simpa [casimirTransversePairI, casimirTransversePair] using hprev1 j (by omega)
  intro n m hnm
  unfold casimirTransverseTableI
  rw [WPolyI.getD_map_range_w _ (L / 2 + 1) _ n (by omega)]
  exact (hpair n (by omega)).1 m hnm

end BlockReflection

/-! ## D. Uniform 2D-Rectangle Reflection of `evenQuadL` & `oddPsiL` -/

section UniformRectBlockCert

/-- 1D Cauchy product of an `SInterval` sequence with a `List WPolyI` row
(used for `rpBlockTaylor`). -/
def mul1DWPolyListI (S L : ℕ) (fRow : List SInterval) (gRow : List WPolyI) : List WPolyI :=
  (List.range (L + 1)).map fun m =>
    (List.range (m + 1)).foldl (fun acc j =>
      WPolyI.add L acc (WPolyI.smulI S L (fRow.getD j SInterval.zero)
        (gRow.getD (m - j) WPolyI.zero))) WPolyI.zero

theorem mul1DWPolyListI_encloses {S L : ℕ} (hS : 0 < S)
    {fRow : List SInterval} {fR : ℕ → ℝ} (hf : ∀ j ≤ L, (fRow.getD j SInterval.zero).Mem S (fR j))
    {gRow : List WPolyI} {gR : ℝ → ℝ → ℕ → ℝ}
    (hg : ∀ j ≤ L, WPolyEncloses S j (gRow.getD j WPolyI.zero) (fun C p => gR C p j)) :
    ∀ m ≤ L, WPolyEncloses S m ((mul1DWPolyListI S L fRow gRow).getD m WPolyI.zero)
      (fun C p => mul1DTaylor fR (gR C p) m) := by
  intro m hm
  unfold mul1DWPolyListI
  rw [WPolyI.getD_map_range_w _ (L + 1) _ m (by omega)]
  have hfold : ∀ K ≤ m + 1, WPolyEncloses S m
      ((List.range K).foldl (fun acc j =>
        WPolyI.add L acc (WPolyI.smulI S L (fRow.getD j SInterval.zero)
          (gRow.getD (m - j) WPolyI.zero))) WPolyI.zero)
      (fun C p => ∑ j ∈ Finset.range K, fR j * gR C p (m - j)) := by
    intro K hK
    induction K with
    | zero => simpa using WPolyEncloses.zero S m
    | succ r ihr =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have h1 := ihr (by omega)
      have h2 := wpolyEncloses_smulI_capped hS (hf r (by omega))
        ((hg (m - r) (by omega)).mono (by omega : m - r ≤ m)) hm
      have hadd := wpolyEncloses_add_capped h1 h2 hm
      have hfun : (fun C p => (∑ j ∈ Finset.range r, fR j * gR C p (m - j)) +
          fR r * gR C p (m - r)) =
          fun C p => ∑ j ∈ Finset.range (r + 1), fR j * gR C p (m - j) := by
        ext C p; rw [Finset.sum_range_succ]
      rwa [hfun] at hadd
  simpa [mul1DTaylor] using hfold (m + 1) le_rfl

/-- 2D Cauchy product `mul2DTaylor (vPowTaylor a) G n m` reflected in `WPolyI`. -/
def mul2DVTableI (S L : ℕ) (aI : SInterval) (G : List (List WPolyI)) (n m : ℕ) : WPolyI :=
  (List.range (n + 1)).foldl (fun acc1 n1 =>
    (List.range (m + 1)).foldl (fun acc2 m1 =>
      WPolyI.add L acc2 (WPolyI.smulI S L (vPowTaylorI S aI n1 m1)
        ((G.getD (n - n1) []).getD (m - m1) WPolyI.zero))) acc1) WPolyI.zero

theorem mul2DVTableI_encloses {S L : ℕ} (hS : 0 < S) {aI : SInterval} {a : ℝ} (ha : aI.Mem S a)
    {G : List (List WPolyI)} {GR : ℝ → ℝ → ℕ → ℕ → ℝ}
    (hG : ∀ n m, 2 * n + m ≤ L →
      WPolyEncloses S (2 * n + m) ((G.getD n []).getD m WPolyI.zero) (fun C p => GR C p n m))
    {n m : ℕ} (hnm : 2 * n + m ≤ L) :
    WPolyEncloses S (2 * n + m) (mul2DVTableI S L aI G n m)
      (fun C p => mul2DTaylor (vPowTaylor a) (GR C p) n m) := by
  set D := 2 * n + m
  have houter : ∀ K ≤ n + 1, WPolyEncloses S D
      ((List.range K).foldl (fun acc1 n1 =>
        (List.range (m + 1)).foldl (fun acc2 m1 =>
          WPolyI.add L acc2 (WPolyI.smulI S L (vPowTaylorI S aI n1 m1)
            ((G.getD (n - n1) []).getD (m - m1) WPolyI.zero))) acc1) WPolyI.zero)
      (fun C p => ∑ n1 ∈ Finset.range K, ∑ m1 ∈ Finset.range (m + 1),
        vPowTaylor a n1 m1 * GR C p (n - n1) (m - m1)) := by
    intro K hK
    induction K with
    | zero => simpa using WPolyEncloses.zero S D
    | succ r ihr =>
      rw [show List.range (r + 1) = List.range r ++ [r] from List.range_succ,
        List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hacc0 := ihr (by omega)
      have hinner : ∀ J ≤ m + 1, WPolyEncloses S D
          ((List.range J).foldl (fun acc2 m1 =>
            WPolyI.add L acc2 (WPolyI.smulI S L (vPowTaylorI S aI r m1)
              ((G.getD (n - r) []).getD (m - m1) WPolyI.zero)))
            ((List.range r).foldl (fun acc1 n1 =>
              (List.range (m + 1)).foldl (fun acc2 m1 =>
                WPolyI.add L acc2 (WPolyI.smulI S L (vPowTaylorI S aI n1 m1)
                  ((G.getD (n - n1) []).getD (m - m1) WPolyI.zero))) acc1) WPolyI.zero))
          (fun C p => (∑ n1 ∈ Finset.range r, ∑ m1 ∈ Finset.range (m + 1),
              vPowTaylor a n1 m1 * GR C p (n - n1) (m - m1)) +
            ∑ m1 ∈ Finset.range J, vPowTaylor a r m1 * GR C p (n - r) (m - m1)) := by
        intro J hJ
        induction J with
        | zero => simpa using hacc0
        | succ t iht =>
          rw [show List.range (t + 1) = List.range t ++ [t] from List.range_succ,
            List.foldl_append, List.foldl_cons, List.foldl_nil]
          have h1 := iht (by omega)
          have h2 := wpolyEncloses_smulI_capped hS (vPowTaylorI_mem hS ha r t)
            ((hG (n - r) (m - t) (by omega)).mono (by omega)) hnm
          have hadd := wpolyEncloses_add_capped h1 h2 hnm
          have hfun : (fun C p => ((∑ n1 ∈ Finset.range r, ∑ m1 ∈ Finset.range (m + 1),
              vPowTaylor a n1 m1 * GR C p (n - n1) (m - m1)) +
              ∑ m1 ∈ Finset.range t, vPowTaylor a r m1 * GR C p (n - r) (m - m1)) +
              vPowTaylor a r t * GR C p (n - r) (m - t)) =
            fun C p => (∑ n1 ∈ Finset.range r, ∑ m1 ∈ Finset.range (m + 1),
              vPowTaylor a n1 m1 * GR C p (n - n1) (m - m1)) +
              ∑ m1 ∈ Finset.range (t + 1), vPowTaylor a r m1 * GR C p (n - r) (m - m1) := by
            ext C p; rw [Finset.sum_range_succ]; ring
          rwa [hfun] at hadd
      have hfin := hinner (m + 1) le_rfl
      have hfun : (fun C p => (∑ n1 ∈ Finset.range r, ∑ m1 ∈ Finset.range (m + 1),
            vPowTaylor a n1 m1 * GR C p (n - n1) (m - m1)) +
            ∑ m1 ∈ Finset.range (m + 1), vPowTaylor a r m1 * GR C p (n - r) (m - m1)) =
          fun C p => ∑ n1 ∈ Finset.range (r + 1), ∑ m1 ∈ Finset.range (m + 1),
            vPowTaylor a n1 m1 * GR C p (n - n1) (m - m1) := by
        ext C p; symm; exact Finset.sum_range_succ _ r
      rwa [hfun] at hfin
  simpa [mul2DVTableI, mul2DTaylor] using houter (n + 1) le_rfl

/-- Reflected `crossingDeriv a G n m` in `WPolyI`. -/
def crossingDerivI (S L : ℕ) (aI : SInterval) (G : List (List WPolyI)) (n m : ℕ) : WPolyI :=
  WPolyI.smulInt L ((m.factorial * (2 * n).factorial : ℕ) : ℤ) (mul2DVTableI S L aI G n m)

theorem crossingDerivI_encloses {S L : ℕ} (hS : 0 < S) {aI : SInterval} {a : ℝ} (ha : aI.Mem S a)
    {G : List (List WPolyI)} {GR : ℝ → ℝ → ℕ → ℕ → ℝ}
    (hG : ∀ n m, 2 * n + m ≤ L →
      WPolyEncloses S (2 * n + m) ((G.getD n []).getD m WPolyI.zero) (fun C p => GR C p n m))
    {n m : ℕ} (hnm : 2 * n + m ≤ L) :
    WPolyEncloses S (2 * n + m) (crossingDerivI S L aI G n m)
      (fun C p => crossingDeriv a (GR C p) n m) := by
  have h1 := wpolyEncloses_smulInt_capped ((m.factorial * (2 * n).factorial : ℕ) : ℤ)
    (mul2DVTableI_encloses hS ha hG hnm) hnm
  have hfun : (fun C p => (((m.factorial * (2 * n).factorial : ℕ) : ℤ) : ℝ) *
      mul2DTaylor (vPowTaylor a) (GR C p) n m) =
      fun C p => crossingDeriv a (GR C p) n m := by
    ext C p; unfold crossingDeriv; push_cast; ring
  rwa [hfun] at h1

/-- Reflected channel pairing `∑_j α_j · crossingDeriv a G (keys[j])` at order `L`. -/
def channelPairI (S L : ℕ) (keys : List (ℕ × ℕ)) (αRow : List ℤ) (aI : SInterval)
    (G : List (List WPolyI)) : WPolyI :=
  (List.range keys.length).foldl (fun acc j =>
    let nm := keys.getD j (0, 0)
    let c := αRow.getD j 0
    if c = 0 then acc
    else WPolyI.add L acc (WPolyI.smulInt L c (crossingDerivI S L aI G nm.1 nm.2))) WPolyI.zero

private theorem derivKeysOdd_le (L : ℕ) :
    ∀ nm ∈ derivKeysOdd L, 2 * nm.1 + nm.2 ≤ L := by
  intro nm hnm
  unfold derivKeysOdd at hnm
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter] at hnm
  rcases hnm with ⟨n, hn, m, ⟨hm, _⟩, rfl⟩
  omega

private theorem derivKeysEven_le (L : ℕ) :
    ∀ nm ∈ derivKeysEven L, 2 * nm.1 + nm.2 ≤ L := by
  intro nm hnm
  unfold derivKeysEven at hnm
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter] at hnm
  rcases hnm with ⟨n, hn, m, ⟨hm, _⟩, rfl⟩
  omega

theorem channelPairI_encloses {S L : ℕ} (hS : 0 < S) (keys : List (ℕ × ℕ))
    (hkeys : ∀ nm ∈ keys, 2 * nm.1 + nm.2 ≤ L) (αRow : List ℤ)
    {aI : SInterval} {a : ℝ} (ha : aI.Mem S a)
    {G : List (List WPolyI)} {GR : ℝ → ℝ → ℕ → ℕ → ℝ}
    (hG : ∀ n m, 2 * n + m ≤ L →
      WPolyEncloses S (2 * n + m) ((G.getD n []).getD m WPolyI.zero) (fun C p => GR C p n m)) :
    WPolyEncloses S L (channelPairI S L keys αRow aI G)
      (fun C p => ∑ j : Fin keys.length,
        ((αRow.getD j.1 0 : ℤ) : ℝ) * crossingDeriv a (GR C p) (keys.get j).1 (keys.get j).2) := by
  have hfold : ∀ K ≤ keys.length, WPolyEncloses S L
      ((List.range K).foldl (fun acc j =>
        let nm := keys.getD j (0, 0)
        let c := αRow.getD j 0
        if c = 0 then acc
        else WPolyI.add L acc (WPolyI.smulInt L c (crossingDerivI S L aI G nm.1 nm.2)))
        WPolyI.zero)
      (fun C p => ∑ j ∈ Finset.range K,
        if hj : j < keys.length then
          ((αRow.getD j 0 : ℤ) : ℝ) * crossingDeriv a (GR C p) (keys[j]'hj).1 (keys[j]'hj).2
        else 0) := by
    intro K hK
    induction K with
    | zero => simpa using WPolyEncloses.zero S L
    | succ r ihr =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have h1 := ihr (by omega)
      have hr : r < keys.length := by omega
      have hget : keys.getD r (0, 0) = keys[r]'hr := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr]
      have hle : 2 * (keys[r]'hr).1 + (keys[r]'hr).2 ≤ L := hkeys _ (List.getElem_mem hr)
      dsimp only
      by_cases hc0 : αRow.getD r 0 = 0
      · simp only [hc0, ↓reduceIte]
        have hfun : (fun C p => ∑ j ∈ Finset.range (r + 1),
            if hj : j < keys.length then
              ((αRow.getD j 0 : ℤ) : ℝ) * crossingDeriv a (GR C p) (keys[j]'hj).1 (keys[j]'hj).2
            else 0) =
          fun C p => ∑ j ∈ Finset.range r,
            if hj : j < keys.length then
              ((αRow.getD j 0 : ℤ) : ℝ) * crossingDeriv a (GR C p) (keys[j]'hj).1 (keys[j]'hj).2
            else 0 := by
          ext C p
          rw [Finset.sum_range_succ]
          simp only [hr, ↓reduceDIte, hc0, Int.cast_zero, zero_mul, add_zero]
        rwa [hfun]
      · simp only [hc0, ↓reduceIte, hget]
        have hcd := (crossingDerivI_encloses hS ha hG hle).mono hle
        have h2 := wpolyEncloses_smulInt_capped (αRow.getD r 0) hcd le_rfl
        have hadd := wpolyEncloses_add_capped h1 h2 le_rfl
        have hfun : (fun C p => (∑ j ∈ Finset.range r,
            if hj : j < keys.length then
              ((αRow.getD j 0 : ℤ) : ℝ) * crossingDeriv a (GR C p) (keys[j]'hj).1 (keys[j]'hj).2
            else 0) +
            ((αRow.getD r 0 : ℤ) : ℝ) * crossingDeriv a (GR C p) (keys[r]'hr).1 (keys[r]'hr).2) =
          fun C p => ∑ j ∈ Finset.range (r + 1),
            if hj : j < keys.length then
              ((αRow.getD j 0 : ℤ) : ℝ) * crossingDeriv a (GR C p) (keys[j]'hj).1 (keys[j]'hj).2
            else 0 := by
          ext C p; rw [Finset.sum_range_succ]; simp [hr]
        rwa [hfun] at hadd
  have hfin := hfold keys.length le_rfl
  have hfun : (fun C p => ∑ j ∈ Finset.range keys.length,
      if hj : j < keys.length then
        ((αRow.getD j 0 : ℤ) : ℝ) * crossingDeriv a (GR C p) (keys[j]'hj).1 (keys[j]'hj).2
      else 0) =
    fun C p => ∑ j : Fin keys.length,
      ((αRow.getD j.1 0 : ℤ) : ℝ) * crossingDeriv a (GR C p) (keys.get j).1 (keys.get j).2 := by
    ext C p
    symm
    have hfinEq : (∑ j : Fin keys.length,
        ((αRow.getD j.1 0 : ℤ) : ℝ) * crossingDeriv a (GR C p) (keys.get j).1 (keys.get j).2) =
      ∑ j : Fin keys.length,
        if hj : j.1 < keys.length then
          ((αRow.getD j.1 0 : ℤ) : ℝ) * crossingDeriv a (GR C p) (keys[j.1]'hj).1 (keys[j.1]'hj).2
        else 0 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [j.2, List.get_eq_getElem]
    rw [hfinEq, Fin.sum_univ_eq_sum_range (fun j =>
      if hj : j < keys.length then
        ((αRow.getD j 0 : ℤ) : ℝ) * crossingDeriv a (GR C p) (keys[j]'hj).1 (keys[j]'hj).2
      else 0)]
  rwa [hfun] at hfin

/-- Reflected equal-external 2D Casimir table `eqBlockTaylor C (radialPowTaylorRec · p)`. -/
def eqBlockTableI (S L : ℕ) (sqrt2I : SInterval) : List (List WPolyI) :=
  casimirTransverseTableI S L SInterval.zero SInterval.zero (radialPowTaylorListI S L sqrt2I)

/-- Reflected `pmBlockTaylor C δ (radialPowTaylorRec · p)` table uniformly for `δ ∈ δI`. -/
def pmBlockTableI (S L : ℕ) (sqrt2I δI : SInterval) : List (List WPolyI) :=
  let pI := ((δI.mul S δI).neg).divNat 4
  casimirTransverseTableI S L SInterval.zero pI (radialPowTaylorListI S L sqrt2I)

/-- Reflected `rpBlockTaylor C δ (radialPowTaylorRec · p)` table uniformly for `δ ∈ δI`. -/
def rpBlockTableI (S L : ℕ) (sqrt2I δI : SInterval) : List (List WPolyI) :=
  let halfδI := δI.divNat 2
  let negHalfδI := halfδI.neg
  let pI := (δI.mul S δI).divNat 4
  let vNegRow := (List.range (L + 1)).map fun m => vPowTaylorI S negHalfδI 0 m
  let stripped := mul1DWPolyListI S L vNegRow (radialPowTaylorListI S L sqrt2I)
  let ddTable := casimirTransverseTableI S L δI pI stripped
  (List.range (L / 2 + 1)).map fun n =>
    (List.range (L - 2 * n + 1)).map fun m =>
      mul2DVTableI S L halfδI ddTable n m

theorem eqBlockTableI_encloses {S L : ℕ} (hS : 0 < S) {sqrt2I : SInterval}
    (h2 : sqrt2I.Mem S (Real.sqrt 2)) :
    ∀ n m, 2 * n + m ≤ L →
      WPolyEncloses S (2 * n + m)
        (((eqBlockTableI S L sqrt2I).getD n []).getD m WPolyI.zero)
        (fun C p => eqBlockTaylor C (fun k => radialPowTaylorRec k p) n m) :=
  casimirTransverseTableI_encloses hS (SInterval.mem_zero S) (SInterval.mem_zero S)
    fun _ hm => radialPowTaylorListI_encloses hS h2 hm

theorem pmBlockTableI_encloses {S L : ℕ} (hS : 0 < S) {sqrt2I δI : SInterval}
    (h2 : sqrt2I.Mem S (Real.sqrt 2)) {δ : ℝ} (hδ : δI.Mem S δ) :
    ∀ n m, 2 * n + m ≤ L →
      WPolyEncloses S (2 * n + m)
        (((pmBlockTableI S L sqrt2I δI).getD n []).getD m WPolyI.zero)
        (fun C p => pmBlockTaylor C δ (fun k => radialPowTaylorRec k p) n m) := by
  have hpI : (((δI.mul S δI).neg).divNat 4).Mem S (-(δ ^ 2) / 4) := by
    have h := SInterval.mem_divNat hS (SInterval.mem_neg (SInterval.mem_mul hS hδ hδ))
      (by decide : 0 < 4)
    simpa [sq] using h
  exact casimirTransverseTableI_encloses hS (SInterval.mem_zero S) hpI
    fun _ hm => radialPowTaylorListI_encloses hS h2 hm

theorem rpBlockTableI_encloses {S L : ℕ} (hS : 0 < S) {sqrt2I δI : SInterval}
    (h2 : sqrt2I.Mem S (Real.sqrt 2)) {δ : ℝ} (hδ : δI.Mem S δ) :
    ∀ n m, 2 * n + m ≤ L →
      WPolyEncloses S (2 * n + m)
        (((rpBlockTableI S L sqrt2I δI).getD n []).getD m WPolyI.zero)
        (fun C p => rpBlockTaylor C δ (fun k => radialPowTaylorRec k p) n m) := by
  have hhalf : (δI.divNat 2).Mem S (δ / 2) := by
    simpa using SInterval.mem_divNat hS hδ (by decide : 0 < 2)
  have hneghalf : (δI.divNat 2).neg.Mem S (-(δ / 2)) := SInterval.mem_neg hhalf
  have hpI : ((δI.mul S δI).divNat 4).Mem S (δ ^ 2 / 4) := by
    have h := SInterval.mem_divNat hS (SInterval.mem_mul hS hδ hδ) (by decide : 0 < 4)
    simpa [sq] using h
  have hvNeg : ∀ m ≤ L,
      (((List.range (L + 1)).map fun j => vPowTaylorI S (δI.divNat 2).neg 0 j).getD m
        SInterval.zero).Mem S (vPowTaylor (-(δ / 2)) 0 m) := by
    intro m hm
    rw [WPolyI.getD_map_range_w _ (L + 1) _ m (by omega)]
    exact vPowTaylorI_mem hS hneghalf 0 m
  have hstrip := mul1DWPolyListI_encloses hS hvNeg
    (fun _ hm => radialPowTaylorListI_encloses hS h2 hm)
  have hdd := casimirTransverseTableI_encloses hS hδ hpI hstrip
  intro n m hnm
  unfold rpBlockTableI
  dsimp only
  rw [WPolyI.getD_map_range_w _ (L / 2 + 1) _ n (by omega),
    WPolyI.getD_map_range_w _ (L - 2 * n + 1) _ m (by omega)]
  exact mul2DVTableI_encloses hS hhalf hdd hnm

/-- Reflected `2 × 2` matrix `(m11, m12, m22)` of `Dα · evenQuadL hL α ds de C p x y` uniformly
over `ds ∈ dsI, de ∈ deI`. -/
def evenMatI (S L : ℕ) (sqrt2I dsI deI : SInterval) (αList : Fin 5 → List ℤ) :
    WPolyI × WPolyI × WPolyI :=
  let eqT := eqBlockTableI S L sqrt2I
  let sigI := (dsI.add deI).divNat 2
  let keysO := derivKeysOdd L
  let keysE := derivKeysEven L
  let m11 := channelPairI S L keysO (αList 0) dsI eqT
  let m22 := channelPairI S L keysO (αList 1) deI eqT
  let e3 := channelPairI S L keysO (αList 3) sigI eqT
  let e4 := channelPairI S L keysE (αList 4) sigI eqT
  let m12 := WPolyI.divNat L (WPolyI.add L e3 e4) 2
  (m11, m12, m22)

/-- Reflected scalar polynomial of `Dα · oddPsiL hL α ds de C s p` (`s ∈ {1, -1}`) uniformly
over `ds ∈ dsI, de ∈ deI`. -/
def oddPsiI (S L : ℕ) (sqrt2I dsI deI : SInterval) (αList : Fin 5 → List ℤ) (s : ℤ) : WPolyI :=
  let sigI := (dsI.add deI).divNat 2
  let δI := deI.sub dsI
  let pmT := pmBlockTableI S L sqrt2I δI
  let rpT := rpBlockTableI S L sqrt2I δI
  let keysO := derivKeysOdd L
  let keysE := derivKeysEven L
  let o2 := WPolyI.smulInt L s (channelPairI S L keysO (αList 2) sigI pmT)
  let o3 := channelPairI S L keysO (αList 3) sigI rpT
  let o4 := channelPairI S L keysE (αList 4) sigI rpT
  WPolyI.sub L (WPolyI.add L o2 o3) o4

/-- Rational interval `[loN / Dr, hiN / Dr]` encoded as an `SInterval` at scale `S`. -/
def rectSideI (S : ℕ) (loN hiN : ℤ) (Dr : ℕ) : SInterval :=
  ⟨(loN * (S : ℤ)).ediv (Dr : ℤ), (hiN * (S : ℤ) + (Dr : ℤ) - 1).ediv (Dr : ℤ)⟩

/-- Kernel-decidable uniform rectangle-cone `2 × 2` PSD check for `evenQuadL`. -/
def allPsdEvenRectConeI (S L : ℕ) (sqrt2I : SInterval) (αList : Fin 5 → List ℤ)
    (sLoN sHiN eLoN eHiN : ℤ) (Dr : ℕ) (p0N : ℤ) (Dw Dp : ℕ) (ws : List ℤ) : Bool :=
  let dsI := rectSideI S sLoN sHiN Dr
  let deI := rectSideI S eLoN eHiN Dr
  let (m11, m12, m22) := evenMatI S L sqrt2I dsI deI αList
  allPsdConePartitionI S L m11 m12 m22 p0N Dw Dp ws

/-- Kernel-decidable uniform rectangle-cone positivity check for `oddPsiL` (both `s = ±1`). -/
def allNonnegOddRectConeI (S L : ℕ) (sqrt2I : SInterval) (αList : Fin 5 → List ℤ)
    (sLoN sHiN eLoN eHiN : ℤ) (Dr : ℕ) (p0N : ℤ) (Dw Dp : ℕ) (ws : List ℤ) : Bool :=
  let dsI := rectSideI S sLoN sHiN Dr
  let deI := rectSideI S eLoN eHiN Dr
  let pPos := oddPsiI S L sqrt2I dsI deI αList 1
  let pNeg := oddPsiI S L sqrt2I dsI deI αList (-1)
  allNonnegConePartitionI L pPos p0N Dw Dp ws &&
  allNonnegConePartitionI L pNeg p0N Dw Dp ws

private theorem evenQuadL_scaled_decomp {L : ℕ} (hL : Odd L) (Dα : ℕ) (hDα : 0 < Dα)
    (αList : Fin 5 → List ℤ) (ds de C p x y : ℝ) :
    (Dα : ℝ) * evenQuadL hL (mixedVecOfIntList L Dα αList) ds de C p x y =
      x ^ 2 * (∑ j : Fin (derivKeysOdd L).length,
        ((αList 0).getD j.1 0 : ℝ) *
          crossingDeriv ds (eqBlockTaylor C (fun k => radialPowTaylorRec k p))
            ((derivKeysOdd L).get j).1 ((derivKeysOdd L).get j).2) +
      2 * x * y * ((∑ j : Fin (derivKeysOdd L).length,
          ((αList 3).getD j.1 0 : ℝ) *
            crossingDeriv ((ds + de) / 2) (eqBlockTaylor C (fun k => radialPowTaylorRec k p))
              ((derivKeysOdd L).get j).1 ((derivKeysOdd L).get j).2 +
        ∑ j : Fin (derivKeysEven L).length,
          ((αList 4).getD j.1 0 : ℝ) *
            crossingDeriv ((ds + de) / 2) (eqBlockTaylor C (fun k => radialPowTaylorRec k p))
              ((derivKeysEven L).get j).1 ((derivKeysEven L).get j).2) / 2) +
      y ^ 2 * (∑ j : Fin (derivKeysOdd L).length,
        ((αList 1).getD j.1 0 : ℝ) *
          crossingDeriv de (eqBlockTaylor C (fun k => radialPowTaylorRec k p))
            ((derivKeysOdd L).get j).1 ((derivKeysOdd L).get j).2) := by
  have hDαne : (Dα : ℝ) ≠ 0 := by exact_mod_cast hDα.ne'
  unfold evenQuadL mixedPairL
  rw [Fin.sum_univ_five]
  simp only [evenTermVecL, mixedVecOfIntList, oddCrossingVecL, evenCrossingVecL,
    mul_zero, Finset.sum_const_zero, add_zero]
  have hcast : ∀ (e : Fin 5) (f : Fin (nCompL L) → ℝ) (c : ℝ),
      (Dα : ℝ) * ∑ j : Fin (nCompL L), (((αList e).getD j.1 0 : ℝ) / (Dα : ℝ)) * (c * f j) =
        c * ∑ j : Fin (nCompL L), ((αList e).getD j.1 0 : ℝ) * f j := by
    intro e f c
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp [hDαne]
  have h4eq : (∑ j : Fin (nCompL L), ((αList 4).getD j.1 0 : ℝ) *
      crossingDeriv ((ds + de) / 2) (eqBlockTaylor C (fun k => radialPowTaylorRec k p))
        ((derivKeysEven L).get (j.cast (derivKeysEven_length_eq_odd hL).symm)).1
        ((derivKeysEven L).get (j.cast (derivKeysEven_length_eq_odd hL).symm)).2) =
      ∑ j : Fin (derivKeysEven L).length, ((αList 4).getD j.1 0 : ℝ) *
        crossingDeriv ((ds + de) / 2) (eqBlockTaylor C (fun k => radialPowTaylorRec k p))
          ((derivKeysEven L).get j).1 ((derivKeysEven L).get j).2 := by
    refine Fintype.sum_equiv (finCongr (derivKeysEven_length_eq_odd hL).symm) _ _ fun j => ?_
    rfl
  rw [mul_add, mul_add, mul_add, hcast 0 _ (x ^ 2), hcast 1 _ (y ^ 2), hcast 3 _ (x * y),
    hcast 4 _ (x * y), h4eq]
  ring

private theorem oddPsiL_scaled_decomp {L : ℕ} (hL : Odd L) (Dα : ℕ) (hDα : 0 < Dα)
    (αList : Fin 5 → List ℤ) (ds de C : ℝ) (s : ℤ) (p : ℝ) :
    (Dα : ℝ) * oddPsiL hL (mixedVecOfIntList L Dα αList) ds de C (s : ℝ) p =
      ((s : ℝ) * ∑ j : Fin (derivKeysOdd L).length,
          ((αList 2).getD j.1 0 : ℝ) *
            crossingDeriv ((ds + de) / 2)
              (pmBlockTaylor C (de - ds) (fun k => radialPowTaylorRec k p))
              ((derivKeysOdd L).get j).1 ((derivKeysOdd L).get j).2 +
        ∑ j : Fin (derivKeysOdd L).length,
          ((αList 3).getD j.1 0 : ℝ) *
            crossingDeriv ((ds + de) / 2)
              (rpBlockTaylor C (de - ds) (fun k => radialPowTaylorRec k p))
              ((derivKeysOdd L).get j).1 ((derivKeysOdd L).get j).2) -
      ∑ j : Fin (derivKeysEven L).length,
        ((αList 4).getD j.1 0 : ℝ) *
          crossingDeriv ((ds + de) / 2)
            (rpBlockTaylor C (de - ds) (fun k => radialPowTaylorRec k p))
            ((derivKeysEven L).get j).1 ((derivKeysEven L).get j).2 := by
  have hDαne : (Dα : ℝ) ≠ 0 := by exact_mod_cast hDα.ne'
  unfold oddPsiL mixedPairL
  rw [Fin.sum_univ_five]
  simp only [oddTermVecL, mixedVecOfIntList, oddCrossingVecL, evenCrossingVecL,
    mul_zero, Finset.sum_const_zero, zero_add]
  have h2 : (Dα : ℝ) * ∑ j : Fin (nCompL L),
      (((αList 2).getD j.1 0 : ℝ) / (Dα : ℝ)) *
        ((s : ℝ) * crossingDeriv ((ds + de) / 2)
          (pmBlockTaylor C (de - ds) (fun k => radialPowTaylorRec k p))
          ((derivKeysOdd L).get j).1 ((derivKeysOdd L).get j).2) =
      (s : ℝ) * ∑ j : Fin (derivKeysOdd L).length,
        ((αList 2).getD j.1 0 : ℝ) *
          crossingDeriv ((ds + de) / 2)
            (pmBlockTaylor C (de - ds) (fun k => radialPowTaylorRec k p))
            ((derivKeysOdd L).get j).1 ((derivKeysOdd L).get j).2 := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_; field_simp [hDαne]
  have h3 : (Dα : ℝ) * ∑ j : Fin (nCompL L),
      (((αList 3).getD j.1 0 : ℝ) / (Dα : ℝ)) *
        crossingDeriv ((ds + de) / 2)
          (rpBlockTaylor C (de - ds) (fun k => radialPowTaylorRec k p))
          ((derivKeysOdd L).get j).1 ((derivKeysOdd L).get j).2 =
      ∑ j : Fin (derivKeysOdd L).length,
        ((αList 3).getD j.1 0 : ℝ) *
          crossingDeriv ((ds + de) / 2)
            (rpBlockTaylor C (de - ds) (fun k => radialPowTaylorRec k p))
            ((derivKeysOdd L).get j).1 ((derivKeysOdd L).get j).2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_; field_simp [hDαne]
  have h4 : (Dα : ℝ) * ∑ j : Fin (nCompL L),
      (((αList 4).getD j.1 0 : ℝ) / (Dα : ℝ)) *
        (-crossingDeriv ((ds + de) / 2)
          (rpBlockTaylor C (de - ds) (fun k => radialPowTaylorRec k p))
          ((derivKeysEven L).get (j.cast (derivKeysEven_length_eq_odd hL).symm)).1
          ((derivKeysEven L).get (j.cast (derivKeysEven_length_eq_odd hL).symm)).2) =
      -(∑ j : Fin (derivKeysEven L).length,
        ((αList 4).getD j.1 0 : ℝ) *
          crossingDeriv ((ds + de) / 2)
            (rpBlockTaylor C (de - ds) (fun k => radialPowTaylorRec k p))
            ((derivKeysEven L).get j).1 ((derivKeysEven L).get j).2) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv (finCongr (derivKeysEven_length_eq_odd hL).symm) _ _ fun j => ?_
    simp only [finCongr_apply, Fin.val_cast]
    field_simp [hDαne]
  rw [mul_add, mul_add, h2, h3, h4]
  ring

/-- **Master uniform 2D-rectangle physical-cone theorem for `ℤ₂`-even blocks (`by decide`):**
a single kernel-decidable check certifies `0 ≤ evenQuadL hL α ds de C p x y` uniformly for ALL
`(ds, de) ∈ [sLoN/Dr, sHiN/Dr] × [eLoN/Dr, eHiN/Dr]`, ALL `(C, p)` in the cone
`p ≥ p0N/Dp, 2 (wStart/Dw) p² ≤ C ≤ 2 (wEnd/Dw) p²`, and ALL `x, y ∈ ℝ`. -/
theorem evenQuadL_nonneg_on_rect_cone (S L : ℕ) (hL : Odd L) (hS : 0 < S)
    (sqrt2I : SInterval) (h2 : sqrt2I.Mem S (Real.sqrt 2))
    (Dα : ℕ) (hDα : 0 < Dα) (αList : Fin 5 → List ℤ)
    (sLoN sHiN eLoN eHiN : ℤ) (Dr : ℕ) (hDr : 0 < Dr)
    (wStart wEnd p0N : ℤ) (Dw Dp : ℕ) (ws : List ℤ)
    (hDw : 0 < Dw) (hDp : 0 < Dp)
    (hhead : ws.head? = some wStart) (hlast : ws.getLast? = some wEnd)
    (hcert : allPsdEvenRectConeI S L sqrt2I αList sLoN sHiN eLoN eHiN Dr p0N Dw Dp ws = true)
    {ds de C p : ℝ}
    (hs0 : (sLoN : ℝ) / (Dr : ℝ) ≤ ds) (hs1 : ds ≤ (sHiN : ℝ) / (Dr : ℝ))
    (he0 : (eLoN : ℝ) / (Dr : ℝ) ≤ de) (he1 : de ≤ (eHiN : ℝ) / (Dr : ℝ))
    (hp : (p0N : ℝ) / (Dp : ℝ) ≤ p) (hp_pos : 0 < p)
    (hC0 : 2 * ((wStart : ℝ) / (Dw : ℝ)) * p ^ 2 ≤ C)
    (hC1 : C ≤ 2 * ((wEnd : ℝ) / (Dw : ℝ)) * p ^ 2) (x y : ℝ) :
    0 ≤ evenQuadL hL (mixedVecOfIntList L Dα αList) ds de C p x y := by
  have hdsI : (rectSideI S sLoN sHiN Dr).Mem S ds :=
    SInterval.mem_ofRat_bounds hS sLoN sHiN hDr hs0 hs1
  have hdeI : (rectSideI S eLoN eHiN Dr).Mem S de :=
    SInterval.mem_ofRat_bounds hS eLoN eHiN hDr he0 he1
  have hsigI : (((rectSideI S sLoN sHiN Dr).add (rectSideI S eLoN eHiN Dr)).divNat 2).Mem S
      ((ds + de) / 2) := by
    simpa using SInterval.mem_divNat hS (SInterval.mem_add hdsI hdeI) (by decide : 0 < 2)
  have heqT := eqBlockTableI_encloses (L := L) hS h2
  have hm11 := channelPairI_encloses hS (derivKeysOdd L) (derivKeysOdd_le L) (αList 0) hdsI heqT
  have hm22 := channelPairI_encloses hS (derivKeysOdd L) (derivKeysOdd_le L) (αList 1) hdeI heqT
  have he3 := channelPairI_encloses hS (derivKeysOdd L) (derivKeysOdd_le L) (αList 3) hsigI heqT
  have he4 := channelPairI_encloses hS (derivKeysEven L) (derivKeysEven_le L) (αList 4) hsigI heqT
  have hm12 := WPolyEncloses.divNat hS (WPolyEncloses.add he3 he4) (by decide : 0 < 2)
  unfold allPsdEvenRectConeI evenMatI at hcert
  dsimp only at hcert
  have hq := WPolyEncloses.quadForm_nonneg_on_cone hS hm11 hm12 hm22 wStart wEnd p0N Dw Dp ws
    hDw hDp hhead hlast hcert hp hp_pos hC0 hC1 x y
  have hdecomp := evenQuadL_scaled_decomp hL Dα hDα αList ds de C p x y
  have hDα_pos : (0 : ℝ) < (Dα : ℝ) := by exact_mod_cast hDα
  have hmul : 0 ≤ (Dα : ℝ) * evenQuadL hL (mixedVecOfIntList L Dα αList) ds de C p x y := by
    rw [hdecomp]; simpa using hq
  exact nonneg_of_mul_nonneg_right hmul hDα_pos

/-- **Master uniform 2D-rectangle physical-cone theorem for `ℤ₂`-odd blocks (`by decide`):**
a single kernel-decidable check certifies BOTH `0 ≤ oddPsiL hL α ds de C 1 p` AND
`0 ≤ oddPsiL hL α ds de C (-1) p` uniformly across the rectangle and the cone. -/
theorem oddPsiL_nonneg_on_rect_cone (S L : ℕ) (hL : Odd L) (hS : 0 < S)
    (sqrt2I : SInterval) (h2 : sqrt2I.Mem S (Real.sqrt 2))
    (Dα : ℕ) (hDα : 0 < Dα) (αList : Fin 5 → List ℤ)
    (sLoN sHiN eLoN eHiN : ℤ) (Dr : ℕ) (hDr : 0 < Dr)
    (wStart wEnd p0N : ℤ) (Dw Dp : ℕ) (ws : List ℤ)
    (hDw : 0 < Dw) (hDp : 0 < Dp)
    (hhead : ws.head? = some wStart) (hlast : ws.getLast? = some wEnd)
    (hcert : allNonnegOddRectConeI S L sqrt2I αList sLoN sHiN eLoN eHiN Dr p0N Dw Dp ws = true)
    {ds de C p : ℝ}
    (hs0 : (sLoN : ℝ) / (Dr : ℝ) ≤ ds) (hs1 : ds ≤ (sHiN : ℝ) / (Dr : ℝ))
    (he0 : (eLoN : ℝ) / (Dr : ℝ) ≤ de) (he1 : de ≤ (eHiN : ℝ) / (Dr : ℝ))
    (hp : (p0N : ℝ) / (Dp : ℝ) ≤ p) (hp_pos : 0 < p)
    (hC0 : 2 * ((wStart : ℝ) / (Dw : ℝ)) * p ^ 2 ≤ C)
    (hC1 : C ≤ 2 * ((wEnd : ℝ) / (Dw : ℝ)) * p ^ 2) :
    0 ≤ oddPsiL hL (mixedVecOfIntList L Dα αList) ds de C 1 p ∧
    0 ≤ oddPsiL hL (mixedVecOfIntList L Dα αList) ds de C (-1) p := by
  have hdsI : (rectSideI S sLoN sHiN Dr).Mem S ds :=
    SInterval.mem_ofRat_bounds hS sLoN sHiN hDr hs0 hs1
  have hdeI : (rectSideI S eLoN eHiN Dr).Mem S de :=
    SInterval.mem_ofRat_bounds hS eLoN eHiN hDr he0 he1
  have hsigI : (((rectSideI S sLoN sHiN Dr).add (rectSideI S eLoN eHiN Dr)).divNat 2).Mem S
      ((ds + de) / 2) := by
    simpa using SInterval.mem_divNat hS (SInterval.mem_add hdsI hdeI) (by decide : 0 < 2)
  have hδI : ((rectSideI S eLoN eHiN Dr).sub (rectSideI S sLoN sHiN Dr)).Mem S (de - ds) :=
    SInterval.mem_sub hdeI hdsI
  have hpmT := pmBlockTableI_encloses (L := L) hS h2 hδI
  have hrpT := rpBlockTableI_encloses (L := L) hS h2 hδI
  have ho2 := channelPairI_encloses hS (derivKeysOdd L) (derivKeysOdd_le L) (αList 2) hsigI hpmT
  have ho3 := channelPairI_encloses hS (derivKeysOdd L) (derivKeysOdd_le L) (αList 3) hsigI hrpT
  have ho4 := channelPairI_encloses hS (derivKeysEven L) (derivKeysEven_le L) (αList 4) hsigI hrpT
  unfold allNonnegOddRectConeI oddPsiI at hcert
  simp only [Bool.and_eq_true] at hcert
  have hDα_pos : (0 : ℝ) < (Dα : ℝ) := by exact_mod_cast hDα
  constructor
  · have hpos := WPolyEncloses.sub
      (WPolyEncloses.add (WPolyEncloses.smulInt 1 ho2) ho3) ho4
    have hval := hpos.nonneg_on_cone hS wStart wEnd p0N Dw Dp ws hDw hDp hhead hlast hcert.1
      hp hp_pos hC0 hC1
    have hdecomp := oddPsiL_scaled_decomp hL Dα hDα αList ds de C 1 p
    have hmul : 0 ≤ (Dα : ℝ) * oddPsiL hL (mixedVecOfIntList L Dα αList) ds de C 1 p := by
      have : ((1 : ℤ) : ℝ) = 1 := by norm_num
      rw [← this, hdecomp]; simpa using hval
    exact nonneg_of_mul_nonneg_right hmul hDα_pos
  · have hneg := WPolyEncloses.sub
      (WPolyEncloses.add (WPolyEncloses.smulInt (-1) ho2) ho3) ho4
    have hval := hneg.nonneg_on_cone hS wStart wEnd p0N Dw Dp ws hDw hDp hhead hlast hcert.2
      hp hp_pos hC0 hC1
    have hdecomp := oddPsiL_scaled_decomp hL Dα hDα αList ds de C (-1) p
    have hmul : 0 ≤ (Dα : ℝ) * oddPsiL hL (mixedVecOfIntList L Dα αList) ds de C (-1) p := by
      have : ((-1 : ℤ) : ℝ) = -1 := by norm_num
      rw [← this, hdecomp]; simpa using hval
    exact nonneg_of_mul_nonneg_right hmul hDα_pos

end UniformRectBlockCert

/-! ## E. `O(L²)` Depth-1 Witness-Checked Verifier for High `Λ` (`Λ = 15, 19, …`) -/

section WitnessRectBlockCert

/-- Interval containment check `A ⊆ B` (`B.lo ≤ A.lo ∧ A.hi ≤ B.hi`). -/
def SInterval.subset (A B : SInterval) : Bool :=
  decide (B.lo ≤ A.lo) && decide (A.hi ≤ B.hi)

theorem SInterval.mem_of_subset {S : ℕ} (hS : 0 < S) {A B : SInterval} {x : ℝ}
    (hsub : A.subset B = true) (hA : A.Mem S x) : B.Mem S x := by
  unfold SInterval.subset at hsub
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hsub
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hlo : (B.lo : ℝ) ≤ (A.lo : ℝ) := by exact_mod_cast hsub.1
  have hhi : (A.hi : ℝ) ≤ (B.hi : ℝ) := by exact_mod_cast hsub.2
  exact ⟨le_trans (div_le_div_of_nonneg_right hlo hSR.le) hA.1,
    le_trans hA.2 (div_le_div_of_nonneg_right hhi hSR.le)⟩

/-- Shape check ensuring a witness `WPolyI` vanishes outside weighted degree `2 * i + j ≤ d`. -/
def WPolyI.hasDegBound (d : ℕ) (Q : WPolyI) : Bool :=
  decide (Q.length ≤ d / 2 + 1) &&
  (List.range Q.length).all fun i =>
    decide ((Q.getD i []).length ≤ d + 1 - 2 * i)

/-- Pointwise interval containment `P ⊆ Q` on all monomials `2 * i + j ≤ d`. -/
def WPolyI.subset (d : ℕ) (P Q : WPolyI) : Bool :=
  (List.range (d / 2 + 1)).all fun i =>
    (List.range (d + 1 - 2 * i)).all fun j =>
      (P.coeff i j).subset (Q.coeff i j)

/-- Combined degree-shape and containment check `P ⊆ Q` at weighted degree `d`. -/
def WPolyI.checkEncloses (d : ℕ) (P Q : WPolyI) : Bool :=
  WPolyI.hasDegBound d Q && WPolyI.subset d P Q

theorem WPolyI.coeff_eq_zero_of_hasDegBound {d : ℕ} {Q : WPolyI}
    (hQ : WPolyI.hasDegBound d Q = true) {i j : ℕ} (hij : ¬ 2 * i + j ≤ d) :
    Q.coeff i j = SInterval.zero := by
  unfold WPolyI.hasDegBound at hQ
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hQ
  unfold WPolyI.coeff
  by_cases hi : i < Q.length
  · have hrow : (Q.getD i []).length ≤ d + 1 - 2 * i := hQ.2 i hi
    have hj : (Q.getD i []).length ≤ j := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hj]; rfl
  · have hnone : Q[i]? = none := List.getElem?_eq_none (by omega)
    simp [List.getD_eq_getElem?_getD, hnone]

theorem WPolyEncloses.of_checkEncloses {S d : ℕ} (hS : 0 < S) {P Q : WPolyI} {f : ℝ → ℝ → ℝ}
    (hP : WPolyEncloses S d P f) (hchk : WPolyI.checkEncloses d P Q = true) :
    WPolyEncloses S d Q f := by
  unfold WPolyI.checkEncloses at hchk
  simp only [Bool.and_eq_true] at hchk
  rcases hP with ⟨_, a, ha, hf⟩
  refine ⟨fun _ _ hij => WPolyI.coeff_eq_zero_of_hasDegBound hchk.1 hij, a, ?_, hf⟩
  have hsub := hchk.2
  unfold WPolyI.subset at hsub
  simp only [List.all_eq_true, List.mem_range] at hsub
  intro i j hij
  exact SInterval.mem_of_subset hS (hsub i (by omega) j (by omega)) (ha i j hij)

/-- Flat single-`ofFn` `SInterval`-weighted linear combination of `WPolyI`s (avoids nested `ofFn`
stacks in Lean's kernel reducer at high `Λ`). -/
def WPolyI.linearComb (S L : ℕ) (terms : List (SInterval × WPolyI)) : WPolyI :=
  WPolyI.ofFn L fun i j =>
    terms.foldl (fun acc t => acc.add (t.1.mul S (t.2.coeff i j))) SInterval.zero

/-- Flat single-`ofFn` `ℤ`-weighted linear combination of `WPolyI`s (avoids nested `ofFn` stacks
in Lean's kernel reducer at high `Λ`). -/
def WPolyI.intLinearComb (L : ℕ) (terms : List (ℤ × WPolyI)) : WPolyI :=
  WPolyI.ofFn L fun i j =>
    terms.foldl (fun acc t => acc.add ((t.2.coeff i j).smulInt t.1)) SInterval.zero

private theorem foldl_add_mul_zero {S : ℕ} (hS : 0 < S) (i j : ℕ)
    (terms : List (SInterval × WPolyI)) (acc : SInterval) (hacc : acc = SInterval.zero)
    (hz : ∀ t ∈ terms, t.2.coeff i j = SInterval.zero) :
    terms.foldl (fun a t => a.add (t.1.mul S (t.2.coeff i j))) acc = SInterval.zero := by
  induction terms generalizing acc with
  | nil => exact hacc
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    refine ih _ ?_ (fun t ht => hz t (List.mem_cons_of_mem hd ht))
    rw [hacc, hz hd List.mem_cons_self, SInterval.mul_zero_right hS]
    rfl

private theorem foldl_add_smul_zero (i j : ℕ)
    (terms : List (ℤ × WPolyI)) (acc : SInterval) (hacc : acc = SInterval.zero)
    (hz : ∀ t ∈ terms, t.2.coeff i j = SInterval.zero) :
    terms.foldl (fun a t => a.add ((t.2.coeff i j).smulInt t.1)) acc = SInterval.zero := by
  induction terms generalizing acc with
  | nil => exact hacc
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    refine ih _ ?_ (fun t ht => hz t (List.mem_cons_of_mem hd ht))
    rw [hacc, hz hd List.mem_cons_self]
    simp [SInterval.smulInt, SInterval.zero, SInterval.add]

private theorem foldl_add_mul_mem {S : ℕ} (hS : 0 < S) (i j : ℕ)
    (n : ℕ) (cI : ℕ → SInterval) (cR : ℕ → ℝ) (P : ℕ → WPolyI) (aR : ℕ → ℝ)
    (hc : ∀ k < n, (cI k).Mem S (cR k)) (ha : ∀ k < n, ((P k).coeff i j).Mem S (aR k)) :
    (((List.range n).map fun k => (cI k, P k)).foldl
      (fun acc t => acc.add (t.1.mul S (t.2.coeff i j))) SInterval.zero).Mem S
      (∑ k ∈ Finset.range n, cR k * aR k) := by
  induction n with
  | zero => simpa using SInterval.mem_zero S
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.map_cons, List.map_nil,
      List.foldl_append, List.foldl_cons, List.foldl_nil, Finset.sum_range_succ]
    exact SInterval.mem_add
      (ih (fun k hk => hc k (by omega)) (fun k hk => ha k (by omega)))
      (SInterval.mem_mul hS (hc m (by omega)) (ha m (by omega)))

private theorem foldl_add_smul_mem {S : ℕ} (i j : ℕ)
    (n : ℕ) (cZ : ℕ → ℤ) (P : ℕ → WPolyI) (aR : ℕ → ℝ)
    (ha : ∀ k < n, ((P k).coeff i j).Mem S (aR k)) :
    (((List.range n).map fun k => (cZ k, P k)).foldl
      (fun acc t => acc.add ((t.2.coeff i j).smulInt t.1)) SInterval.zero).Mem S
      (∑ k ∈ Finset.range n, (cZ k : ℝ) * aR k) := by
  induction n with
  | zero => simpa using SInterval.mem_zero S
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.map_cons, List.map_nil,
      List.foldl_append, List.foldl_cons, List.foldl_nil, Finset.sum_range_succ]
    exact SInterval.mem_add
      (ih (fun k hk => ha k (by omega)))
      (SInterval.mem_smulInt (cZ m) (ha m (by omega)))

theorem WPolyEncloses.linearComb {S L d : ℕ} (hS : 0 < S) (hd : d ≤ L) (n : ℕ)
    (cI : ℕ → SInterval) (cR : ℕ → ℝ) (P : ℕ → WPolyI) (f : ℕ → ℝ → ℝ → ℝ)
    (hc : ∀ k < n, (cI k).Mem S (cR k))
    (hP : ∀ k < n, WPolyEncloses S d (P k) (f k)) :
    WPolyEncloses S d (WPolyI.linearComb S L ((List.range n).map fun k => (cI k, P k)))
      (fun C p => ∑ k ∈ Finset.range n, cR k * f k C p) := by
  classical
  let a : ℕ → ℕ → ℕ → ℝ := fun k =>
    if hk : k < n then Classical.choose (hP k hk).2 else fun _ _ => 0
  have ha : ∀ k (hk : k < n), (∀ i j, 2 * i + j ≤ d → ((P k).coeff i j).Mem S (a k i j)) ∧
      (∀ C p, f k C p = evalWeightedPolyR d (a k) C p) := by
    intro k hk
    simp only [a, hk, ↓reduceDIte]
    exact Classical.choose_spec (hP k hk).2
  refine ⟨fun i j hij => ?_, fun i j => ∑ k ∈ Finset.range n, cR k * a k i j, ?_, ?_⟩
  · unfold WPolyI.linearComb
    by_cases hL : 2 * i + j ≤ L
    · rw [WPolyI.ofFn_coeff_of_le L _ hL]
      refine foldl_add_mul_zero hS i j _ _ rfl fun t ht => ?_
      simp only [List.mem_map, List.mem_range] at ht
      rcases ht with ⟨k, hk, rfl⟩
      exact (hP k hk).1 i j hij
    · exact WPolyI.ofFn_coeff_of_gt L _ hL
  · intro i j hij
    unfold WPolyI.linearComb
    rw [WPolyI.ofFn_coeff_of_le L _ (by omega)]
    exact foldl_add_mul_mem hS i j n cI cR P (fun k => a k i j) hc
      fun k hk => (ha k hk).1 i j hij
  · intro C p
    have hrew : ∑ k ∈ Finset.range n, cR k * f k C p =
        ∑ k ∈ Finset.range n, cR k * evalWeightedPolyR d (a k) C p := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [(ha k (Finset.mem_range.mp hk)).2 C p]
    dsimp only; rw [hrew]
    unfold evalWeightedPolyR
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by ring
    · simp

theorem WPolyEncloses.intLinearComb {S L d : ℕ} (hd : d ≤ L) (n : ℕ)
    (cZ : ℕ → ℤ) (P : ℕ → WPolyI) (f : ℕ → ℝ → ℝ → ℝ)
    (hP : ∀ k < n, WPolyEncloses S d (P k) (f k)) :
    WPolyEncloses S d (WPolyI.intLinearComb L ((List.range n).map fun k => (cZ k, P k)))
      (fun C p => ∑ k ∈ Finset.range n, (cZ k : ℝ) * f k C p) := by
  classical
  let a : ℕ → ℕ → ℕ → ℝ := fun k =>
    if hk : k < n then Classical.choose (hP k hk).2 else fun _ _ => 0
  have ha : ∀ k (hk : k < n), (∀ i j, 2 * i + j ≤ d → ((P k).coeff i j).Mem S (a k i j)) ∧
      (∀ C p, f k C p = evalWeightedPolyR d (a k) C p) := by
    intro k hk
    simp only [a, hk, ↓reduceDIte]
    exact Classical.choose_spec (hP k hk).2
  refine ⟨fun i j hij => ?_, fun i j => ∑ k ∈ Finset.range n, (cZ k : ℝ) * a k i j, ?_, ?_⟩
  · unfold WPolyI.intLinearComb
    by_cases hL : 2 * i + j ≤ L
    · rw [WPolyI.ofFn_coeff_of_le L _ hL]
      refine foldl_add_smul_zero i j _ _ rfl fun t ht => ?_
      simp only [List.mem_map, List.mem_range] at ht
      rcases ht with ⟨k, hk, rfl⟩
      exact (hP k hk).1 i j hij
    · exact WPolyI.ofFn_coeff_of_gt L _ hL
  · intro i j hij
    unfold WPolyI.intLinearComb
    rw [WPolyI.ofFn_coeff_of_le L _ (by omega)]
    exact foldl_add_smul_mem i j n cZ P (fun k => a k i j) fun k hk => (ha k hk).1 i j hij
  · intro C p
    have hrew : ∑ k ∈ Finset.range n, (cZ k : ℝ) * f k C p =
        ∑ k ∈ Finset.range n, (cZ k : ℝ) * evalWeightedPolyR d (a k) C p := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [(ha k (Finset.mem_range.mp hk)).2 C p]
    dsimp only; rw [hrew]
    unfold evalWeightedPolyR
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by ring
    · simp

/-- Depth-1 witness checker for `radialLogDerivRec 0..L`. -/
def checkRadLogW (sqrt2I : SInterval) (L : ℕ) (radLogW : List SInterval) : Bool :=
  (List.range (L + 1)).all fun k =>
    match k with
    | 0 => (sqrt2I.smulInt 2).subset (radLogW.getD 0 SInterval.zero)
    | 1 => (sqrt2I.smulInt (-2)).subset (radLogW.getD 1 SInterval.zero)
    | n + 2 =>
        let expected := (radLogW.getD (n + 1) SInterval.zero).neg.add
          ((radLogW.getD n SInterval.zero).smulInt ((4 * (n + 1) ^ 2 + 2 * (n + 1) : ℕ) : ℤ))
        expected.subset (radLogW.getD (n + 2) SInterval.zero)

theorem checkRadLogW_mem {S L : ℕ} (hS : 0 < S) {sqrt2I : SInterval}
    (h2 : sqrt2I.Mem S (Real.sqrt 2)) {radLogW : List SInterval}
    (hchk : checkRadLogW sqrt2I L radLogW = true) :
    ∀ k ≤ L, (radLogW.getD k SInterval.zero).Mem S (radialLogDerivRec k) := by
  unfold checkRadLogW at hchk
  simp only [List.all_eq_true, List.mem_range] at hchk
  intro k hk
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 =>
      have h0 := hchk 0 (by omega)
      have hm : (sqrt2I.smulInt 2).Mem S (radialLogDerivRec 0) := by
        simpa [radialLogDerivRec] using SInterval.mem_smulInt 2 h2
      exact SInterval.mem_of_subset hS h0 hm
    | 1 =>
      have h1 := hchk 1 (by omega)
      have hm : (sqrt2I.smulInt (-2)).Mem S (radialLogDerivRec 1) := by
        have h := SInterval.mem_smulInt (-2) h2
        simpa [radialLogDerivRec, neg_mul] using h
      exact SInterval.mem_of_subset hS h1 hm
    | n + 2 =>
      have hstep := hchk (n + 2) (by omega)
      have hn1 := ih (n + 1) (by omega) (by omega)
      have hn0 := ih n (by omega) (by omega)
      have hm := SInterval.mem_add (SInterval.mem_neg hn1)
        (SInterval.mem_smulInt ((4 * (n + 1) ^ 2 + 2 * (n + 1) : ℕ) : ℤ) hn0)
      have heq : -radialLogDerivRec (n + 1) +
          (((4 * (n + 1) ^ 2 + 2 * (n + 1) : ℕ) : ℤ) : ℝ) * radialLogDerivRec n =
          radialLogDerivRec (n + 2) := by
        change _ = -radialLogDerivRec (n + 1) +
          (4 * ((n + 1 : ℕ) : ℝ) ^ 2 + 2 * ((n + 1 : ℕ) : ℝ)) * radialLogDerivRec n
        push_cast; ring
      rw [heq] at hm
      exact SInterval.mem_of_subset hS hstep hm

/-- Depth-1 witness checker for `radialPowDerivRec 0..L` using flat `WPolyI.linearComb`. -/
def checkRadDerivW (S L : ℕ) (radLogW : List SInterval) (radDerivW : List WPolyI) : Bool :=
  WPolyI.checkEncloses 0 (WPolyI.const L (SInterval.ofInt S 1)) (radDerivW.getD 0 WPolyI.zero) &&
  (List.range L).all fun n =>
    let terms := (List.range (n + 1)).map fun j =>
      ((radLogW.getD j SInterval.zero).smulInt (n.choose j : ℤ),
        radDerivW.getD (n - j) WPolyI.zero)
    let step := WPolyI.shiftP L (WPolyI.linearComb S L terms)
    WPolyI.checkEncloses (n + 1) step (radDerivW.getD (n + 1) WPolyI.zero)

theorem checkRadDerivW_encloses {S L : ℕ} (hS : 0 < S) {radLogW : List SInterval}
    (hlog : ∀ k ≤ L, (radLogW.getD k SInterval.zero).Mem S (radialLogDerivRec k))
    {radDerivW : List WPolyI} (hchk : checkRadDerivW S L radLogW radDerivW = true) :
    ∀ k ≤ L, WPolyEncloses S k (radDerivW.getD k WPolyI.zero)
      (fun _ p => radialPowDerivRec k p) := by
  unfold checkRadDerivW at hchk
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hchk
  intro k hk
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 =>
      have hc : WPolyEncloses S 0 (WPolyI.const L (SInterval.ofInt S 1))
          (fun _ _ => (1 : ℝ)) := by
        refine ⟨fun i j hij => ?_, fun i j => if i = 0 ∧ j = 0 then (1 : ℝ) else 0, ?_, ?_⟩
        · unfold WPolyI.const
          by_cases hL' : 2 * i + j ≤ L
          · rw [WPolyI.ofFn_coeff_of_le L _ hL']
            have hne : ¬ (i = 0 ∧ j = 0) := by omega
            simp [hne]
          · exact WPolyI.ofFn_coeff_of_gt L _ hL'
        · intro i j hij
          obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by omega
          unfold WPolyI.const; rw [WPolyI.ofFn_coeff_of_le L _ (by omega)]
          simpa using SInterval.mem_ofInt hS 1
        · intro C p; simp [evalWeightedPolyR]
      simpa [radialPowDerivRec] using hc.of_checkEncloses hS hchk.1
    | n + 1 =>
      have hcomb := WPolyEncloses.linearComb (L := L) (d := n) hS (by omega) (n + 1)
        (fun j => (radLogW.getD j SInterval.zero).smulInt (n.choose j : ℤ))
        (fun j => (n.choose j : ℝ) * radialLogDerivRec j)
        (fun j => radDerivW.getD (n - j) WPolyI.zero)
        (fun j _ p => radialPowDerivRec (n - j) p)
        (fun j hj => by
          simpa [Int.cast_natCast] using SInterval.mem_smulInt (n.choose j : ℤ) (hlog j (by omega)))
        (fun j hj => (ih (n - j) (by omega) (by omega)).mono (by omega))
      have hsh : WPolyEncloses S (n + 1)
          (WPolyI.shiftP L (WPolyI.linearComb S L ((List.range (n + 1)).map fun j =>
            ((radLogW.getD j SInterval.zero).smulInt (n.choose j : ℤ),
              radDerivW.getD (n - j) WPolyI.zero))))
          (fun _ p => radialPowDerivRec (n + 1) p) := by
        rcases hcomb with ⟨hz, a, ha, hf⟩
        have hstep := WPolyEncloses.shiftP ⟨hz, a, ha, hf⟩
        rcases hstep with ⟨hsz, as, has, hfs⟩
        set P0 := WPolyI.linearComb S L ((List.range (n + 1)).map fun j =>
          ((radLogW.getD j SInterval.zero).smulInt (n.choose j : ℤ),
            radDerivW.getD (n - j) WPolyI.zero))
        have hcoeff : ∀ i r, (WPolyI.shiftP L P0).coeff i r =
            (WPolyI.shiftP (n + 1) P0).coeff i r := by
          intro i r; unfold WPolyI.shiftP
          by_cases hr1 : 2 * i + r ≤ n + 1
          · rw [WPolyI.ofFn_coeff_of_le L _ (by omega), WPolyI.ofFn_coeff_of_le (n + 1) _ hr1]
          · rw [WPolyI.ofFn_coeff_of_gt (n + 1) _ hr1]
            by_cases hrL : 2 * i + r ≤ L
            · rw [WPolyI.ofFn_coeff_of_le L _ hrL]
              split_ifs with hr0
              · exact hz i (r - 1) (by omega)
              · rfl
            · exact WPolyI.ofFn_coeff_of_gt L _ hrL
        refine ⟨fun i r hir => by rw [hcoeff]; exact hsz i r hir, as,
          fun i r hir => by rw [hcoeff]; exact has i r hir, fun C p => ?_⟩
        simpa [radialPowDerivRec] using hfs C p
      exact hsh.of_checkEncloses hS (hchk.2 n (by omega))

/-- Depth-1 witness checker for `radialPowTaylorRec 0..L`. -/
def checkRadTaylorW (L : ℕ) (radDerivW radTaylorW : List WPolyI) : Bool :=
  (List.range (L + 1)).all fun k =>
    WPolyI.checkEncloses k (WPolyI.divNat L (radDerivW.getD k WPolyI.zero) k.factorial)
      (radTaylorW.getD k WPolyI.zero)

theorem checkRadTaylorW_encloses {S L : ℕ} (hS : 0 < S) {radDerivW radTaylorW : List WPolyI}
    (hderiv : ∀ k ≤ L, WPolyEncloses S k (radDerivW.getD k WPolyI.zero)
      (fun _ p => radialPowDerivRec k p))
    (hchk : checkRadTaylorW L radDerivW radTaylorW = true) :
    ∀ k ≤ L, WPolyEncloses S k (radTaylorW.getD k WPolyI.zero)
      (fun _ p => radialPowTaylorRec k p) := by
  unfold checkRadTaylorW at hchk
  simp only [List.all_eq_true, List.mem_range] at hchk
  intro k hk
  have hd := wpolyEncloses_divNat_capped (L := L) hS (hderiv k hk) (Nat.factorial_pos k) hk
  exact hd.of_checkEncloses hS (hchk k (by omega))

/-- Depth-1 expected entry for `(q1 + 1, m)` of a Casimir PDE transverse table, reading flat
witnesses `row1` (row `q1`), `row2` (row `q1 - 1`), and `rowOut` (entries `0..m - 1` of row
`q1 + 1`). Zero recursion across rows or columns. -/
def casimirRowExpectedI (S L : ℕ) (sI pI : SInterval) (q1 : ℕ)
    (row1 row2 rowOut : List WPolyI) (m : ℕ) : WPolyI :=
  let piv : ℕ := (q1 + 1) ^ 2
  let fm := WPolyI.divNat L (WPolyI.neg L (casimirRowRHSI S L sI pI q1 row1 row2 m)) piv
  match m with
  | 0 => fm
  | 1 => WPolyI.sub L fm (WPolyI.smulInt L 2 (rowOut.getD 0 WPolyI.zero))
  | 2 => WPolyI.add L
      (WPolyI.sub L fm (WPolyI.smulInt L 2 (rowOut.getD 1 WPolyI.zero)))
      (WPolyI.smulInt L 4 (rowOut.getD 0 WPolyI.zero))
  | t + 3 =>
      WPolyI.add L
        (WPolyI.add L
          (WPolyI.sub L fm (WPolyI.smulInt L 2 (rowOut.getD (t + 2) WPolyI.zero)))
          (WPolyI.smulInt L 4 (rowOut.getD (t + 1) WPolyI.zero)))
        (WPolyI.smulInt L 8 (rowOut.getD t WPolyI.zero))

/-- **`O(L²)` depth-1 witness checker for an arbitrary-order 2D Casimir transverse table.**
Checks row `0` against `diagW`, then every entry `(q1 + 1, m)` against `casimirRowExpectedI`
reading flat literal witness rows. -/
def checkCasimirTableW (S L : ℕ) (sI pI : SInterval) (diagW : List WPolyI)
    (tableW : List (List WPolyI)) : Bool :=
  ((List.range (L + 1)).all fun m =>
    WPolyI.checkEncloses m (diagW.getD m WPolyI.zero) ((tableW.getD 0 []).getD m WPolyI.zero)) &&
  ((List.range (L / 2)).all fun q1 =>
    let row1 := tableW.getD q1 []
    let row2 := if q1 = 0 then [] else tableW.getD (q1 - 1) []
    let rowOut := tableW.getD (q1 + 1) []
    (List.range (L - 2 * (q1 + 1) + 1)).all fun m =>
      WPolyI.checkEncloses (2 * (q1 + 1) + m)
        (casimirRowExpectedI S L sI pI q1 row1 row2 rowOut m)
        (rowOut.getD m WPolyI.zero))

/-- **Soundness of `checkCasimirTableW` (`O(L²)` depth-1 kernel check for arbitrary `Λ`).** -/
theorem checkCasimirTableW_encloses {S L : ℕ} (hS : 0 < S)
    {sI pI : SInterval} {sVal pVal : ℝ} (hsI : sI.Mem S sVal) (hpI : pI.Mem S pVal)
    {diagW : List WPolyI} {diagR : ℝ → ℝ → ℕ → ℝ}
    (hdiag : ∀ m ≤ L, WPolyEncloses S m (diagW.getD m WPolyI.zero) (fun C p => diagR C p m))
    {tableW : List (List WPolyI)}
    (hchk : checkCasimirTableW S L sI pI diagW tableW = true) :
    ∀ n m, 2 * n + m ≤ L →
      WPolyEncloses S (2 * n + m) ((tableW.getD n []).getD m WPolyI.zero)
        (fun C p => casimirTransverseTaylor C sVal pVal (diagR C p) n m) := by
  unfold checkCasimirTableW at hchk
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hchk
  have hrow : ∀ n, 2 * n ≤ L → ∀ m, 2 * n + m ≤ L →
      WPolyEncloses S (2 * n + m) ((tableW.getD n []).getD m WPolyI.zero)
        (fun C p => (casimirTransversePair C sVal pVal (diagR C p) n).1 m) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn
      match n with
      | 0 =>
        intro m hm
        simpa [casimirTransversePair] using
          (hdiag m (by omega)).of_checkEncloses hS (hchk.1 m (by omega))
      | q1 + 1 =>
        have h1 : ∀ j, 2 * q1 + j ≤ L →
            WPolyEncloses S (2 * q1 + j) ((tableW.getD q1 []).getD j WPolyI.zero)
              (fun C p => (casimirTransversePair C sVal pVal (diagR C p) q1).1 j) :=
          ih q1 (by omega) (by omega)
        have h2 : ∀ j, 2 * (q1 - 1) + j ≤ L →
            WPolyEncloses S (2 * (q1 - 1) + j)
              (((if q1 = 0 then [] else tableW.getD (q1 - 1) [])).getD j WPolyI.zero)
              (fun C p => (casimirTransversePair C sVal pVal (diagR C p) q1).2 j) := by
          intro j hj
          cases q1 with
          | zero => simpa [casimirTransversePair] using WPolyEncloses.zero S (2 * (0 - 1) + j)
          | succ r =>
            have hprev := ih r (by omega) (by omega) j (by omega)
            simpa [casimirTransversePair] using hprev
        intro m
        induction m using Nat.strong_induction_on with
        | ind m ihm =>
          intro hm
          have hstep := hchk.2 q1 (by omega) m (by omega)
          have hD : 2 * (q1 + 1) + m ≤ L := hm
          have hrhs := casimirRowRHSI_encloses hS hD hsI hpI h1 h2
          have hpiv_pos : 0 < (q1 + 1) ^ 2 := by positivity
          have hfm_raw := wpolyEncloses_divNat_capped (L := L) hS
            (wpolyEncloses_neg_capped hrhs hD) hpiv_pos hD
          have hfm : WPolyEncloses S (2 * (q1 + 1) + m)
              (WPolyI.divNat L (WPolyI.neg L (casimirRowRHSI S L sI pI q1
                (tableW.getD q1 []) (if q1 = 0 then [] else tableW.getD (q1 - 1) []) m))
                ((q1 + 1) ^ 2))
              (fun C p => -casimirRowRHS C sVal pVal q1
                (casimirTransversePair C sVal pVal (diagR C p) q1).1
                (casimirTransversePair C sVal pVal (diagR C p) q1).2 m /
                (((q1 + 1 : ℕ) : ℝ) ^ 2)) := by
            convert hfm_raw using 1; ext C p; push_cast; ring
          match m with
          | 0 =>
            have hgoal : WPolyEncloses S (2 * (q1 + 1) + 0)
                (casimirRowExpectedI S L sI pI q1 (tableW.getD q1 [])
                  (if q1 = 0 then [] else tableW.getD (q1 - 1) []) (tableW.getD (q1 + 1) []) 0)
                (fun C p => (casimirTransversePair C sVal pVal (diagR C p) (q1 + 1)).1 0) := by
              simpa [casimirRowExpectedI, casimirTransversePair, casimirSolveRow] using hfm
            exact hgoal.of_checkEncloses hS hstep
          | 1 =>
            have hc0 := (ihm 0 (by omega) (by omega)).mono
              (by omega : 2 * (q1 + 1) + 0 ≤ 2 * (q1 + 1) + 1)
            have hres := wpolyEncloses_sub_capped hfm
              (wpolyEncloses_smulInt_capped 2 hc0 hD) hD
            have hgoal : WPolyEncloses S (2 * (q1 + 1) + 1)
                (casimirRowExpectedI S L sI pI q1 (tableW.getD q1 [])
                  (if q1 = 0 then [] else tableW.getD (q1 - 1) []) (tableW.getD (q1 + 1) []) 1)
                (fun C p => (casimirTransversePair C sVal pVal (diagR C p) (q1 + 1)).1 1) := by
              unfold casimirRowExpectedI; dsimp only
              convert hres using 1
              ext C p; simp only [casimirTransversePair, casimirSolveRow]; push_cast; ring
            exact hgoal.of_checkEncloses hS hstep
          | 2 =>
            have hc0 := (ihm 0 (by omega) (by omega)).mono
              (by omega : 2 * (q1 + 1) + 0 ≤ 2 * (q1 + 1) + 2)
            have hc1 := (ihm 1 (by omega) (by omega)).mono
              (by omega : 2 * (q1 + 1) + 1 ≤ 2 * (q1 + 1) + 2)
            have hres := wpolyEncloses_add_capped
              (wpolyEncloses_sub_capped hfm (wpolyEncloses_smulInt_capped 2 hc1 hD) hD)
              (wpolyEncloses_smulInt_capped 4 hc0 hD) hD
            have hgoal : WPolyEncloses S (2 * (q1 + 1) + 2)
                (casimirRowExpectedI S L sI pI q1 (tableW.getD q1 [])
                  (if q1 = 0 then [] else tableW.getD (q1 - 1) []) (tableW.getD (q1 + 1) []) 2)
                (fun C p => (casimirTransversePair C sVal pVal (diagR C p) (q1 + 1)).1 2) := by
              unfold casimirRowExpectedI; dsimp only
              convert hres using 1
              ext C p; simp only [casimirTransversePair, casimirSolveRow]; push_cast; ring
            exact hgoal.of_checkEncloses hS hstep
          | t + 3 =>
            have hc0 := (ihm t (by omega) (by omega)).mono
              (by omega : 2 * (q1 + 1) + t ≤ 2 * (q1 + 1) + (t + 3))
            have hc1 := (ihm (t + 1) (by omega) (by omega)).mono
              (by omega : 2 * (q1 + 1) + (t + 1) ≤ 2 * (q1 + 1) + (t + 3))
            have hc2 := (ihm (t + 2) (by omega) (by omega)).mono
              (by omega : 2 * (q1 + 1) + (t + 2) ≤ 2 * (q1 + 1) + (t + 3))
            have hres := wpolyEncloses_add_capped
              (wpolyEncloses_add_capped
                (wpolyEncloses_sub_capped hfm (wpolyEncloses_smulInt_capped 2 hc2 hD) hD)
                (wpolyEncloses_smulInt_capped 4 hc1 hD) hD)
              (wpolyEncloses_smulInt_capped 8 hc0 hD) hD
            have hgoal : WPolyEncloses S (2 * (q1 + 1) + (t + 3))
                (casimirRowExpectedI S L sI pI q1 (tableW.getD q1 [])
                  (if q1 = 0 then [] else tableW.getD (q1 - 1) []) (tableW.getD (q1 + 1) [])
                  (t + 3))
                (fun C p =>
                  (casimirTransversePair C sVal pVal (diagR C p) (q1 + 1)).1 (t + 3)) := by
              unfold casimirRowExpectedI; dsimp only
              convert hres using 1
              ext C p
              simp only [casimirTransversePair]
              change _ - 2 * casimirSolveRow _ (t + 2) + 4 * casimirSolveRow _ (t + 1) +
                8 * casimirSolveRow _ t = _
              push_cast; ring
            exact hgoal.of_checkEncloses hS hstep
  intro n m hnm
  exact hrow n (by omega) m hnm

/-- Flat single-`ofFn` 2D Cauchy product `mul2DTaylor (vPowTaylor a) G n m` using
`WPolyI.linearComb`. -/
def mul2DVFlatI (S L : ℕ) (aI : SInterval) (G : List (List WPolyI)) (n m : ℕ) : WPolyI :=
  let n1Count := n + 1
  let m1Count := m + 1
  let terms := (List.range (n1Count * m1Count)).map fun idx =>
    let n1 := idx / m1Count
    let m1 := idx % m1Count
    (vPowTaylorI S aI n1 m1, (G.getD (n - n1) []).getD (m - m1) WPolyI.zero)
  WPolyI.linearComb S L terms

theorem mul2DVFlatI_encloses {S L : ℕ} (hS : 0 < S) {aI : SInterval} {a : ℝ} (ha : aI.Mem S a)
    {G : List (List WPolyI)} {GR : ℝ → ℝ → ℕ → ℕ → ℝ}
    (hG : ∀ n m, 2 * n + m ≤ L →
      WPolyEncloses S (2 * n + m) ((G.getD n []).getD m WPolyI.zero) (fun C p => GR C p n m))
    {n m : ℕ} (hnm : 2 * n + m ≤ L) :
    WPolyEncloses S (2 * n + m) (mul2DVFlatI S L aI G n m)
      (fun C p => mul2DTaylor (vPowTaylor a) (GR C p) n m) := by
  have hm1_pos : 0 < m + 1 := Nat.succ_pos m
  have hcomb := WPolyEncloses.linearComb (L := L) (d := 2 * n + m) hS hnm ((n + 1) * (m + 1))
    (fun idx => vPowTaylorI S aI (idx / (m + 1)) (idx % (m + 1)))
    (fun idx => vPowTaylor a (idx / (m + 1)) (idx % (m + 1)))
    (fun idx => (G.getD (n - idx / (m + 1)) []).getD (m - idx % (m + 1)) WPolyI.zero)
    (fun idx C p => GR C p (n - idx / (m + 1)) (m - idx % (m + 1)))
    (fun idx _ => vPowTaylorI_mem hS ha _ _)
    (fun idx _ => by
      have h1 := Nat.sub_le n (idx / (m + 1))
      have h2 := Nat.sub_le m (idx % (m + 1))
      exact (hG _ _ (by omega)).mono (by omega))
  unfold mul2DVFlatI; dsimp only
  convert hcomb using 1
  ext C p
  unfold mul2DTaylor
  have hprod : ∑ idx ∈ Finset.range ((n + 1) * (m + 1)),
      vPowTaylor a (idx / (m + 1)) (idx % (m + 1)) *
        GR C p (n - idx / (m + 1)) (m - idx % (m + 1)) =
      ∑ n1 ∈ Finset.range (n + 1), ∑ m1 ∈ Finset.range (m + 1),
        vPowTaylor a n1 m1 * GR C p (n - n1) (m - m1) := by
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun idx _ => (idx / (m + 1), idx % (m + 1))) ?_ ?_ ?_ ?_
    · intro idx hidx
      rw [Finset.mem_range] at hidx
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
      exact ⟨Nat.div_lt_of_lt_mul (by linarith), Nat.mod_lt idx hm1_pos⟩
    · intro i1 _ i2 _ heq
      have hq : i1 / (m + 1) = i2 / (m + 1) := congrArg Prod.fst heq
      have hr : i1 % (m + 1) = i2 % (m + 1) := congrArg Prod.snd heq
      rw [← Nat.div_add_mod i1 (m + 1), ← Nat.div_add_mod i2 (m + 1), hq, hr]
    · intro nm hnm'
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hnm'
      refine ⟨nm.1 * (m + 1) + nm.2, Finset.mem_range.mpr ?_, ?_⟩
      · nlinarith
      · ext
        · rw [mul_comm, Nat.mul_add_div hm1_pos, Nat.div_eq_of_lt hnm'.2, add_zero]
        · rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hnm'.2]
    · intro _ _; rfl
  exact hprod.symm

/-- Depth-1 witness checker for the stripped diagonal row `mul1DTaylor (vPowTaylor (-δ/2) 0) diag`.
-/
def checkStripW (S L : ℕ) (negHalfδI : SInterval) (radTaylorW stripW : List WPolyI) : Bool :=
  (List.range (L + 1)).all fun m =>
    let terms := (List.range (m + 1)).map fun j =>
      (vPowTaylorI S negHalfδI 0 j, radTaylorW.getD (m - j) WPolyI.zero)
    WPolyI.checkEncloses m (WPolyI.linearComb S L terms) (stripW.getD m WPolyI.zero)

theorem checkStripW_encloses {S L : ℕ} (hS : 0 < S) {negHalfδI : SInterval} {a : ℝ}
    (ha : negHalfδI.Mem S a) {radTaylorW stripW : List WPolyI} {diagR : ℝ → ℝ → ℕ → ℝ}
    (hrad : ∀ m ≤ L, WPolyEncloses S m (radTaylorW.getD m WPolyI.zero) (fun C p => diagR C p m))
    (hchk : checkStripW S L negHalfδI radTaylorW stripW = true) :
    ∀ m ≤ L, WPolyEncloses S m (stripW.getD m WPolyI.zero)
      (fun C p => mul1DTaylor (vPowTaylor a 0) (diagR C p) m) := by
  unfold checkStripW at hchk
  simp only [List.all_eq_true, List.mem_range] at hchk
  intro m hm
  have hcomb := WPolyEncloses.linearComb (L := L) (d := m) hS hm (m + 1)
    (fun j => vPowTaylorI S negHalfδI 0 j)
    (fun j => vPowTaylor a 0 j)
    (fun j => radTaylorW.getD (m - j) WPolyI.zero)
    (fun j C p => diagR C p (m - j))
    (fun j _ => vPowTaylorI_mem hS ha 0 j)
    (fun j _ => (hrad (m - j) (by omega)).mono (by omega))
  exact hcomb.of_checkEncloses hS (hchk m (by omega))

/-- Depth-1 witness checker for `rpBlockTaylor` given a verified `ddTableW`. -/
def checkRpTableW (S L : ℕ) (halfδI : SInterval) (ddTableW rpTableW : List (List WPolyI)) : Bool :=
  (List.range (L / 2 + 1)).all fun n =>
    (List.range (L - 2 * n + 1)).all fun m =>
      WPolyI.checkEncloses (2 * n + m)
        (mul2DVFlatI S L halfδI ddTableW n m)
        ((rpTableW.getD n []).getD m WPolyI.zero)

theorem checkRpTableW_encloses {S L : ℕ} (hS : 0 < S) {halfδI : SInterval} {a : ℝ}
    (ha : halfδI.Mem S a) {ddTableW rpTableW : List (List WPolyI)} {ddR : ℝ → ℝ → ℕ → ℕ → ℝ}
    (hdd : ∀ n m, 2 * n + m ≤ L →
      WPolyEncloses S (2 * n + m) ((ddTableW.getD n []).getD m WPolyI.zero)
        (fun C p => ddR C p n m))
    (hchk : checkRpTableW S L halfδI ddTableW rpTableW = true) :
    ∀ n m, 2 * n + m ≤ L →
      WPolyEncloses S (2 * n + m) ((rpTableW.getD n []).getD m WPolyI.zero)
        (fun C p => mul2DTaylor (vPowTaylor a) (ddR C p) n m) := by
  unfold checkRpTableW at hchk
  simp only [List.all_eq_true, List.mem_range] at hchk
  intro n m hnm
  exact (mul2DVFlatI_encloses hS ha hdd hnm).of_checkEncloses hS
    (hchk n (by omega) m (by omega))

/-- Flat single-`ofFn` channel pairing using `WPolyI.intLinearComb` + `mul2DVFlatI`. -/
def channelPairFlatI (S L : ℕ) (keys : List (ℕ × ℕ)) (αRow : List ℤ) (aI : SInterval)
    (G : List (List WPolyI)) : WPolyI :=
  let terms := (List.range keys.length).map fun j =>
    let nm := keys.getD j (0, 0)
    let c := αRow.getD j 0
    if c = 0 then (0, WPolyI.zero)
    else (c * ((nm.2.factorial * (2 * nm.1).factorial : ℕ) : ℤ),
      mul2DVFlatI S L aI G nm.1 nm.2)
  WPolyI.intLinearComb L terms

theorem channelPairFlatI_encloses {S L : ℕ} (hS : 0 < S) (keys : List (ℕ × ℕ))
    (hkeys : ∀ nm ∈ keys, 2 * nm.1 + nm.2 ≤ L) (αRow : List ℤ)
    {aI : SInterval} {a : ℝ} (ha : aI.Mem S a)
    {G : List (List WPolyI)} {GR : ℝ → ℝ → ℕ → ℕ → ℝ}
    (hG : ∀ n m, 2 * n + m ≤ L →
      WPolyEncloses S (2 * n + m) ((G.getD n []).getD m WPolyI.zero) (fun C p => GR C p n m)) :
    WPolyEncloses S L (channelPairFlatI S L keys αRow aI G)
      (fun C p => ∑ j : Fin keys.length,
        ((αRow.getD j.1 0 : ℤ) : ℝ) * crossingDeriv a (GR C p) (keys.get j).1 (keys.get j).2) := by
  let cZ : ℕ → ℤ := fun j =>
    let nm := keys.getD j (0, 0)
    let c := αRow.getD j 0
    if c = 0 then 0 else c * ((nm.2.factorial * (2 * nm.1).factorial : ℕ) : ℤ)
  let P : ℕ → WPolyI := fun j =>
    let nm := keys.getD j (0, 0)
    let c := αRow.getD j 0
    if c = 0 then WPolyI.zero else mul2DVFlatI S L aI G nm.1 nm.2
  let f : ℕ → ℝ → ℝ → ℝ := fun j C p =>
    if hj : j < keys.length then
      if αRow.getD j 0 = 0 then 0
      else mul2DTaylor (vPowTaylor a) (GR C p) (keys[j]'hj).1 (keys[j]'hj).2
    else 0
  have hP : ∀ j < keys.length, WPolyEncloses S L (P j) (f j) := by
    intro j hj
    have hget : keys.getD j (0, 0) = keys[j]'hj := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    have hle : 2 * (keys[j]'hj).1 + (keys[j]'hj).2 ≤ L := hkeys _ (List.getElem_mem hj)
    dsimp only [P, f]
    simp only [hj, ↓reduceDIte, hget]
    by_cases hc : αRow.getD j 0 = 0
    · simp only [hc, ↓reduceIte]; exact WPolyEncloses.zero S L
    · simp only [hc, ↓reduceIte]
      exact (mul2DVFlatI_encloses hS ha hG hle).mono hle
  have hcomb := WPolyEncloses.intLinearComb (S := S) (L := L) (d := L) le_rfl keys.length cZ P f hP
  have hmap : ((List.range keys.length).map fun j => (cZ j, P j)) =
      (List.range keys.length).map fun j =>
        let nm := keys.getD j (0, 0)
        let c := αRow.getD j 0
        if c = 0 then (0, WPolyI.zero)
        else (c * ((nm.2.factorial * (2 * nm.1).factorial : ℕ) : ℤ),
          mul2DVFlatI S L aI G nm.1 nm.2) := by
    refine List.map_congr_left fun j _ => ?_
    dsimp only [cZ, P]; split_ifs <;> rfl
  unfold channelPairFlatI
  rw [← hmap]
  convert hcomb using 1
  ext C p
  have hrhs : (∑ j : Fin keys.length, ((αRow.getD j.1 0 : ℤ) : ℝ) *
      crossingDeriv a (GR C p) (keys.get j).1 (keys.get j).2) =
      ∑ j ∈ Finset.range keys.length, ((αRow.getD j 0 : ℤ) : ℝ) *
        crossingDeriv a (GR C p) (keys.getD j (0, 0)).1 (keys.getD j (0, 0)).2 := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hget : keys.getD j.1 (0, 0) = keys.get j := by
      simp [List.getD_eq_getElem?_getD]
    rw [hget]
  rw [hrhs]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j < keys.length := Finset.mem_range.mp hj
  have hget : keys.getD j (0, 0) = keys[j]'hj' := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']
  dsimp only [cZ, f]
  simp only [hj', ↓reduceDIte, hget]
  by_cases hc : αRow.getD j 0 = 0
  · simp only [hc, ↓reduceIte, Int.cast_zero, zero_mul]
  · simp only [hc, ↓reduceIte]
    unfold crossingDeriv; push_cast; ring

/-- Depth-1 witness checker for the even `2 × 2` matrix `(m11W, m12W, m22W)` from a verified
equal-external table `eqTableW` (verified once globally and shared across all rectangles). -/
def checkEvenMatW (S L : ℕ) (sLoN sHiN eLoN eHiN : ℤ) (Dr : ℕ)
    (αList : Fin 5 → List ℤ) (eqTableW : List (List WPolyI))
    (m11W m12W m22W : WPolyI) : Bool :=
  let dsI := rectSideI S sLoN sHiN Dr
  let deI := rectSideI S eLoN eHiN Dr
  let sigI := (dsI.add deI).divNat 2
  let keysO := derivKeysOdd L
  let keysE := derivKeysEven L
  let e3 := channelPairFlatI S L keysO (αList 3) sigI eqTableW
  let e4 := channelPairFlatI S L keysE (αList 4) sigI eqTableW
  WPolyI.checkEncloses L (channelPairFlatI S L keysO (αList 0) dsI eqTableW) m11W &&
  WPolyI.checkEncloses L (WPolyI.divNat L (WPolyI.add L e3 e4) 2) m12W &&
  WPolyI.checkEncloses L (channelPairFlatI S L keysO (αList 1) deI eqTableW) m22W

/-- **Witness-checked `O(L²)` master theorem for `ℤ₂`-even blocks at arbitrary `Λ`**
(e.g. `Λ = 15, 19, …`): given any verified `eqTableW` (proved once globally) and flat witnesses
`(m11W, m12W, m22W)`, certifies `0 ≤ evenQuadL` uniformly on the entire 2D rectangle and infinite
physical cone via constant-depth kernel `by decide`. -/
theorem evenQuadL_nonneg_on_rect_cone_witness (S L : ℕ) (hL : Odd L) (hS : 0 < S)
    (Dα : ℕ) (hDα : 0 < Dα) (αList : Fin 5 → List ℤ)
    (eqTableW : List (List WPolyI))
    (heqT : ∀ n m, 2 * n + m ≤ L →
      WPolyEncloses S (2 * n + m) ((eqTableW.getD n []).getD m WPolyI.zero)
        (fun C p => eqBlockTaylor C (fun k => radialPowTaylorRec k p) n m))
    (m11W m12W m22W : WPolyI)
    (sLoN sHiN eLoN eHiN : ℤ) (Dr : ℕ) (hDr : 0 < Dr)
    (wStart wEnd p0N : ℤ) (Dw Dp : ℕ) (ws : List ℤ)
    (hDw : 0 < Dw) (hDp : 0 < Dp)
    (hhead : ws.head? = some wStart) (hlast : ws.getLast? = some wEnd)
    (hmat : checkEvenMatW S L sLoN sHiN eLoN eHiN Dr αList eqTableW m11W m12W m22W = true)
    (hcone : allPsdConePartitionI S L m11W m12W m22W p0N Dw Dp ws = true)
    {ds de C p : ℝ}
    (hs0 : (sLoN : ℝ) / (Dr : ℝ) ≤ ds) (hs1 : ds ≤ (sHiN : ℝ) / (Dr : ℝ))
    (he0 : (eLoN : ℝ) / (Dr : ℝ) ≤ de) (he1 : de ≤ (eHiN : ℝ) / (Dr : ℝ))
    (hp : (p0N : ℝ) / (Dp : ℝ) ≤ p) (hp_pos : 0 < p)
    (hC0 : 2 * ((wStart : ℝ) / (Dw : ℝ)) * p ^ 2 ≤ C)
    (hC1 : C ≤ 2 * ((wEnd : ℝ) / (Dw : ℝ)) * p ^ 2) (x y : ℝ) :
    0 ≤ evenQuadL hL (mixedVecOfIntList L Dα αList) ds de C p x y := by
  have hdsI : (rectSideI S sLoN sHiN Dr).Mem S ds :=
    SInterval.mem_ofRat_bounds hS sLoN sHiN hDr hs0 hs1
  have hdeI : (rectSideI S eLoN eHiN Dr).Mem S de :=
    SInterval.mem_ofRat_bounds hS eLoN eHiN hDr he0 he1
  have hsigI : (((rectSideI S sLoN sHiN Dr).add (rectSideI S eLoN eHiN Dr)).divNat 2).Mem S
      ((ds + de) / 2) := by
    simpa using SInterval.mem_divNat hS (SInterval.mem_add hdsI hdeI) (by decide : 0 < 2)
  unfold checkEvenMatW at hmat
  simp only [Bool.and_eq_true] at hmat
  have hm11 := (channelPairFlatI_encloses hS (derivKeysOdd L) (derivKeysOdd_le L) (αList 0)
    hdsI heqT).of_checkEncloses hS hmat.1.1
  have hm22 := (channelPairFlatI_encloses hS (derivKeysOdd L) (derivKeysOdd_le L) (αList 1)
    hdeI heqT).of_checkEncloses hS hmat.2
  have he3 := channelPairFlatI_encloses hS (derivKeysOdd L) (derivKeysOdd_le L) (αList 3)
    hsigI heqT
  have he4 := channelPairFlatI_encloses hS (derivKeysEven L) (derivKeysEven_le L) (αList 4)
    hsigI heqT
  have hm12 := (WPolyEncloses.divNat hS (WPolyEncloses.add he3 he4)
    (by decide : 0 < 2)).of_checkEncloses hS hmat.1.2
  have hq := WPolyEncloses.quadForm_nonneg_on_cone hS hm11 hm12 hm22 wStart wEnd p0N Dw Dp ws
    hDw hDp hhead hlast hcone hp hp_pos hC0 hC1 x y
  have hdecomp := evenQuadL_scaled_decomp hL Dα hDα αList ds de C p x y
  have hDα_pos : (0 : ℝ) < (Dα : ℝ) := by exact_mod_cast hDα
  have hmul : 0 ≤ (Dα : ℝ) * evenQuadL hL (mixedVecOfIntList L Dα αList) ds de C p x y := by
    rw [hdecomp]; simpa using hq
  exact nonneg_of_mul_nonneg_right hmul hDα_pos

/-- Depth-1 witness checker for the odd scalar polynomials `(pPosW, pNegW)` (`s = +1` and `s = -1`)
from verified `pmTableW` and `rpTableW`. -/
def checkOddPsiW (S L : ℕ) (sLoN sHiN eLoN eHiN : ℤ) (Dr : ℕ)
    (αList : Fin 5 → List ℤ) (pmTableW rpTableW : List (List WPolyI))
    (pPosW pNegW : WPolyI) : Bool :=
  let dsI := rectSideI S sLoN sHiN Dr
  let deI := rectSideI S eLoN eHiN Dr
  let sigI := (dsI.add deI).divNat 2
  let keysO := derivKeysOdd L
  let keysE := derivKeysEven L
  let o2 := channelPairFlatI S L keysO (αList 2) sigI pmTableW
  let o3 := channelPairFlatI S L keysO (αList 3) sigI rpTableW
  let o4 := channelPairFlatI S L keysE (αList 4) sigI rpTableW
  let rpDiff := WPolyI.sub L o3 o4
  WPolyI.checkEncloses L (WPolyI.add L o2 rpDiff) pPosW &&
  WPolyI.checkEncloses L (WPolyI.sub L rpDiff o2) pNegW

/-- **Witness-checked `O(L²)` master theorem for `ℤ₂`-odd blocks at arbitrary `Λ`**
(e.g. `Λ = 15, 19, …`): certifies BOTH `0 ≤ oddPsiL ... 1 p` AND `0 ≤ oddPsiL ... (-1) p`
uniformly on the entire 2D rectangle and infinite physical cone via constant-depth kernel
`by decide`. -/
theorem oddPsiL_nonneg_on_rect_cone_witness (S L : ℕ) (hL : Odd L) (hS : 0 < S)
    (Dα : ℕ) (hDα : 0 < Dα) (αList : Fin 5 → List ℤ)
    (pmTableW rpTableW : List (List WPolyI))
    (sLoN sHiN eLoN eHiN : ℤ) (Dr : ℕ) (hDr : 0 < Dr)
    (wStart wEnd p0N : ℤ) (Dw Dp : ℕ) (ws : List ℤ)
    (hDw : 0 < Dw) (hDp : 0 < Dp)
    (hhead : ws.head? = some wStart) (hlast : ws.getLast? = some wEnd)
    (pPosW pNegW : WPolyI)
    (hpsi : checkOddPsiW S L sLoN sHiN eLoN eHiN Dr αList pmTableW rpTableW pPosW pNegW = true)
    (hconePos : allNonnegConePartitionI L pPosW p0N Dw Dp ws = true)
    (hconeNeg : allNonnegConePartitionI L pNegW p0N Dw Dp ws = true)
    {ds de C p : ℝ}
    (hs0 : (sLoN : ℝ) / (Dr : ℝ) ≤ ds) (hs1 : ds ≤ (sHiN : ℝ) / (Dr : ℝ))
    (he0 : (eLoN : ℝ) / (Dr : ℝ) ≤ de) (he1 : de ≤ (eHiN : ℝ) / (Dr : ℝ))
    (hpmT : ∀ n m, 2 * n + m ≤ L →
      WPolyEncloses S (2 * n + m) ((pmTableW.getD n []).getD m WPolyI.zero)
        (fun C p => pmBlockTaylor C (de - ds) (fun k => radialPowTaylorRec k p) n m))
    (hrpT : ∀ n m, 2 * n + m ≤ L →
      WPolyEncloses S (2 * n + m) ((rpTableW.getD n []).getD m WPolyI.zero)
        (fun C p => rpBlockTaylor C (de - ds) (fun k => radialPowTaylorRec k p) n m))
    (hp : (p0N : ℝ) / (Dp : ℝ) ≤ p) (hp_pos : 0 < p)
    (hC0 : 2 * ((wStart : ℝ) / (Dw : ℝ)) * p ^ 2 ≤ C)
    (hC1 : C ≤ 2 * ((wEnd : ℝ) / (Dw : ℝ)) * p ^ 2) :
    0 ≤ oddPsiL hL (mixedVecOfIntList L Dα αList) ds de C 1 p ∧
    0 ≤ oddPsiL hL (mixedVecOfIntList L Dα αList) ds de C (-1) p := by
  have hdsI : (rectSideI S sLoN sHiN Dr).Mem S ds :=
    SInterval.mem_ofRat_bounds hS sLoN sHiN hDr hs0 hs1
  have hdeI : (rectSideI S eLoN eHiN Dr).Mem S de :=
    SInterval.mem_ofRat_bounds hS eLoN eHiN hDr he0 he1
  have hsigI : (((rectSideI S sLoN sHiN Dr).add (rectSideI S eLoN eHiN Dr)).divNat 2).Mem S
      ((ds + de) / 2) := by
    simpa using SInterval.mem_divNat hS (SInterval.mem_add hdsI hdeI) (by decide : 0 < 2)
  have ho2 := channelPairFlatI_encloses hS (derivKeysOdd L) (derivKeysOdd_le L) (αList 2)
    hsigI hpmT
  have ho3 := channelPairFlatI_encloses hS (derivKeysOdd L) (derivKeysOdd_le L) (αList 3)
    hsigI hrpT
  have ho4 := channelPairFlatI_encloses hS (derivKeysEven L) (derivKeysEven_le L) (αList 4)
    hsigI hrpT
  have hrpDiff := WPolyEncloses.sub ho3 ho4
  unfold checkOddPsiW at hpsi
  simp only [Bool.and_eq_true] at hpsi
  have hDα_pos : (0 : ℝ) < (Dα : ℝ) := by exact_mod_cast hDα
  constructor
  · have hpos := (WPolyEncloses.add ho2 hrpDiff).of_checkEncloses hS hpsi.1
    have hval := hpos.nonneg_on_cone hS wStart wEnd p0N Dw Dp ws hDw hDp hhead hlast hconePos
      hp hp_pos hC0 hC1
    have hdecomp := oddPsiL_scaled_decomp hL Dα hDα αList ds de C 1 p
    have hmul : 0 ≤ (Dα : ℝ) * oddPsiL hL (mixedVecOfIntList L Dα αList) ds de C 1 p := by
      have : ((1 : ℤ) : ℝ) = 1 := by norm_num
      rw [← this, hdecomp]
      convert hval using 1; ring
    exact nonneg_of_mul_nonneg_right hmul hDα_pos
  · have hneg := (WPolyEncloses.sub hrpDiff ho2).of_checkEncloses hS hpsi.2
    have hval := hneg.nonneg_on_cone hS wStart wEnd p0N Dw Dp ws hDw hDp hhead hlast hconeNeg
      hp hp_pos hC0 hC1
    have hdecomp := oddPsiL_scaled_decomp hL Dα hDα αList ds de C (-1) p
    have hmul : 0 ≤ (Dα : ℝ) * oddPsiL hL (mixedVecOfIntList L Dα αList) ds de C (-1) p := by
      have : ((-1 : ℤ) : ℝ) = -1 := by norm_num
      rw [← this, hdecomp]
      convert hval using 1; ring
    exact nonneg_of_mul_nonneg_right hmul hDα_pos

end WitnessRectBlockCert

end Bootstrap3D
end Criticality
end Ising
end StatMech
