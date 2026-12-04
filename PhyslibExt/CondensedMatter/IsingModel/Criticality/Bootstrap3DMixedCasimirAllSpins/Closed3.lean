/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DMixedCasimirAllSpins.Coeffs

/-!
# Closed forms of the level-1 to level-3 coefficients

`mcBc{n}_…` are the closed forms (exact rational functions of `Δ`, `ℓ`, `δ`, numerators split into
chunks) of the recursive coefficients `mcB{n}_…` for `n ≤ 3`. `mcBracketc*` check the closed forms
against the Casimir brackets with every denominator cleared, `mcB*_eq_closed` identify them with the
recursive definitions, and `mcR1_eq_closed` … `mcR3_eq_closed` give the level ratios `1`–`3` in
closed form. (Levels `4` and `5` are the named identities `MixedLevelRatioExact` of the main file.)
-/

@[expose] public section

open BigOperators

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

noncomputable section

set_option linter.style.longLine false

/-- `two_mul_add_odd_ne` at `d = 0`, in the cast form used by the closed brackets. -/
theorem two_mul_add_odd_ne0 (ℓ : ℕ) (c : ℤ) (hc : c % 2 = 1) : 2 * (ℓ : ℝ) + (c : ℝ) ≠ 0 := by
  have h := two_mul_add_odd_ne ℓ 0 c hc
  rwa [Int.cast_zero, add_zero] at h

/-- Chunk 0 of the numerator of `mcBc1_m1`. -/
def mcBcN1_m1_0 (Δ L δ : ℝ) : ℝ :=
  -4*Δ*δ*L - 2*δ^(2:ℕ)*L + 4*δ*L^(2:ℕ) + 4*δ*L

/-- Numerator of `mcBc1_m1`. -/
def mcBcN1_m1 (Δ L δ : ℝ) : ℝ :=
  mcBcN1_m1_0 Δ L δ

/-- Denominator of `mcBc1_m1`. -/
def mcBcD1_m1 (Δ L : ℝ) : ℝ :=
  (-Δ + L + 1) * (2*L + 1)

/-- Coefficient of the normalized spin-`(ℓ + -1)` Legendre member at level `1`. -/
def mcBc1_m1 (Δ L δ : ℝ) : ℝ := mcBcN1_m1 Δ L δ / mcBcD1_m1 Δ L

/-- Chunk 0 of the numerator of `mcBc1_p1`. -/
def mcBcN1_p1_0 (Δ L δ : ℝ) : ℝ :=
  4*Δ*δ*L + 4*Δ*δ + 2*δ^(2:ℕ)*L + 2*δ^(2:ℕ) + 4*δ*L^(2:ℕ) + 4*δ*L

/-- Numerator of `mcBc1_p1`. -/
def mcBcN1_p1 (Δ L δ : ℝ) : ℝ :=
  mcBcN1_p1_0 Δ L δ

/-- Denominator of `mcBc1_p1`. -/
def mcBcD1_p1 (Δ L : ℝ) : ℝ :=
  (Δ + L) * (2*L + 1)

/-- Coefficient of the normalized spin-`(ℓ + 1)` Legendre member at level `1`. -/
def mcBc1_p1 (Δ L δ : ℝ) : ℝ := mcBcN1_p1 Δ L δ / mcBcD1_p1 Δ L

/-- Chunk 0 of the numerator of `mcBc2_m2`. -/
def mcBcN2_m2_0 (Δ L δ : ℝ) : ℝ :=
  8*Δ^(2:ℕ)*δ^(2:ℕ)*L^(2:ℕ) - 8*Δ^(2:ℕ)*δ^(2:ℕ)*L + 2*Δ^(2:ℕ)*L^(2:ℕ) - 2*Δ^(2:ℕ)*L + 8*Δ*δ^(3:ℕ)*L^(2:ℕ) - 8*Δ*δ^(3:ℕ)*L - 16*Δ*δ^(2:ℕ)*L^(3:ℕ) + 12*Δ*δ^(2:ℕ)*L^(2:ℕ) + 4*Δ*δ^(2:ℕ)*L - 4*Δ*L^(3:ℕ) + 4*Δ*L + 2*δ^(4:ℕ)*L^(2:ℕ) - 2*δ^(4:ℕ)*L - 8*δ^(3:ℕ)*L^(3:ℕ) + 8*δ^(3:ℕ)*L^(2:ℕ) + 8*δ^(2:ℕ)*L^(4:ℕ) - 4*δ^(2:ℕ)*L^(3:ℕ) - 8*δ^(2:ℕ)*L^(2:ℕ) + 4*δ^(2:ℕ)*L + 2*L^(4:ℕ) + 2*L^(3:ℕ) - 2*L^(2:ℕ) - 2*L

/-- Numerator of `mcBc2_m2`. -/
def mcBcN2_m2 (Δ L δ : ℝ) : ℝ :=
  mcBcN2_m2_0 Δ L δ

/-- Denominator of `mcBc2_m2`. -/
def mcBcD2_m2 (Δ L : ℝ) : ℝ :=
  (-Δ + L) * (-Δ + L + 1) * (2*L - 1) * (2*L + 1)

/-- Coefficient of the normalized spin-`(ℓ + -2)` Legendre member at level `2`. -/
def mcBc2_m2 (Δ L δ : ℝ) : ℝ := mcBcN2_m2 Δ L δ / mcBcD2_m2 Δ L

/-- Chunk 0 of the numerator of `mcBc2_p0`. -/
def mcBcN2_p0_0 (Δ L δ : ℝ) : ℝ :=
  -32*Δ^(3:ℕ)*δ^(2:ℕ)*L^(2:ℕ) - 32*Δ^(3:ℕ)*δ^(2:ℕ)*L + 16*Δ^(3:ℕ)*δ^(2:ℕ) - 4*Δ^(3:ℕ)*L^(2:ℕ) - 4*Δ^(3:ℕ)*L + Δ^(3:ℕ) - 32*Δ^(2:ℕ)*δ^(3:ℕ)*L^(2:ℕ) - 32*Δ^(2:ℕ)*δ^(3:ℕ)*L + 16*Δ^(2:ℕ)*δ^(3:ℕ) + 48*Δ^(2:ℕ)*δ^(2:ℕ)*L^(2:ℕ) + 48*Δ^(2:ℕ)*δ^(2:ℕ)*L - 28*Δ^(2:ℕ)*δ^(2:ℕ) + 8*Δ^(2:ℕ)*L^(2:ℕ) + 8*Δ^(2:ℕ)*L - Δ^(2:ℕ) - 8*Δ*δ^(4:ℕ)*L^(2:ℕ) - 8*Δ*δ^(4:ℕ)*L + 4*Δ*δ^(4:ℕ) + 32*Δ*δ^(3:ℕ)*L^(2:ℕ) + 32*Δ*δ^(3:ℕ)*L - 24*Δ*δ^(3:ℕ) + 32*Δ*δ^(2:ℕ)*L^(4:ℕ) + 64*Δ*δ^(2:ℕ)*L^(3:ℕ) - 32*Δ*δ^(2:ℕ)*L + 12*Δ*δ^(2:ℕ) + 4*Δ*L^(4:ℕ) + 8*Δ*L^(3:ℕ) - Δ*L^(2:ℕ) - 5*Δ*L + 4*δ^(4:ℕ)*L^(2:ℕ) + 4*δ^(4:ℕ)*L - 8*δ^(3:ℕ)*L^(2:ℕ) - 8*δ^(3:ℕ)*L - 16*δ^(2:ℕ)*L^(4:ℕ) - 32*δ^(2:ℕ)*L^(3:ℕ) - 4*δ^(2:ℕ)*L^(2:ℕ) + 12*δ^(2:ℕ)*L - 4*L^(4:ℕ) - 8*L^(3:ℕ) - 4*L^(2:ℕ)

/-- Chunk 1 of the numerator of `mcBc2_p0`. -/
def mcBcN2_p0_1 (Δ L δ : ℝ) : ℝ :=
  -4*δ^(4:ℕ) + 8*δ^(3:ℕ)

/-- Numerator of `mcBc2_p0`. -/
def mcBcN2_p0 (Δ L δ : ℝ) : ℝ :=
  mcBcN2_p0_0 Δ L δ + mcBcN2_p0_1 Δ L δ

/-- Denominator of `mcBc2_p0`. -/
def mcBcD2_p0 (Δ L : ℝ) : ℝ :=
  (2*Δ - 1) * (-Δ + L + 1) * (Δ + L) * (2*L - 1) * (2*L + 3)

/-- Coefficient of the normalized spin-`(ℓ + 0)` Legendre member at level `2`. -/
def mcBc2_p0 (Δ L δ : ℝ) : ℝ := mcBcN2_p0 Δ L δ / mcBcD2_p0 Δ L

/-- Chunk 0 of the numerator of `mcBc2_p2`. -/
def mcBcN2_p2_0 (Δ L δ : ℝ) : ℝ :=
  8*Δ^(2:ℕ)*δ^(2:ℕ)*L^(2:ℕ) + 24*Δ^(2:ℕ)*δ^(2:ℕ)*L + 16*Δ^(2:ℕ)*δ^(2:ℕ) + 2*Δ^(2:ℕ)*L^(2:ℕ) + 6*Δ^(2:ℕ)*L + 4*Δ^(2:ℕ) + 8*Δ*δ^(3:ℕ)*L^(2:ℕ) + 24*Δ*δ^(3:ℕ)*L + 16*Δ*δ^(3:ℕ) + 16*Δ*δ^(2:ℕ)*L^(3:ℕ) + 60*Δ*δ^(2:ℕ)*L^(2:ℕ) + 68*Δ*δ^(2:ℕ)*L + 24*Δ*δ^(2:ℕ) + 4*Δ*L^(3:ℕ) + 12*Δ*L^(2:ℕ) + 8*Δ*L + 2*δ^(4:ℕ)*L^(2:ℕ) + 6*δ^(4:ℕ)*L + 4*δ^(4:ℕ) + 8*δ^(3:ℕ)*L^(3:ℕ) + 32*δ^(3:ℕ)*L^(2:ℕ) + 40*δ^(3:ℕ)*L + 16*δ^(3:ℕ) + 8*δ^(2:ℕ)*L^(4:ℕ) + 36*δ^(2:ℕ)*L^(3:ℕ) + 52*δ^(2:ℕ)*L^(2:ℕ) + 24*δ^(2:ℕ)*L + 2*L^(4:ℕ) + 6*L^(3:ℕ) + 4*L^(2:ℕ)

/-- Numerator of `mcBc2_p2`. -/
def mcBcN2_p2 (Δ L δ : ℝ) : ℝ :=
  mcBcN2_p2_0 Δ L δ

/-- Denominator of `mcBc2_p2`. -/
def mcBcD2_p2 (Δ L : ℝ) : ℝ :=
  (Δ + L) * (Δ + L + 1) * (2*L + 1) * (2*L + 3)

/-- Coefficient of the normalized spin-`(ℓ + 2)` Legendre member at level `2`. -/
def mcBc2_p2 (Δ L δ : ℝ) : ℝ := mcBcN2_p2 Δ L δ / mcBcD2_p2 Δ L

/-- Chunk 0 of the numerator of `mcBc3_m3`. -/
def mcBcN3_m3_0 (Δ L δ : ℝ) : ℝ :=
  -32*Δ^(3:ℕ)*δ^(3:ℕ)*L^(3:ℕ)/3 + 32*Δ^(3:ℕ)*δ^(3:ℕ)*L^(2:ℕ) - 40*Δ^(3:ℕ)*δ*L^(3:ℕ)/3 + 40*Δ^(3:ℕ)*δ*L^(2:ℕ) - 16*Δ^(2:ℕ)*δ^(4:ℕ)*L^(3:ℕ) + 48*Δ^(2:ℕ)*δ^(4:ℕ)*L^(2:ℕ) + 32*Δ^(2:ℕ)*δ^(3:ℕ)*L^(4:ℕ) - 112*Δ^(2:ℕ)*δ^(3:ℕ)*L^(3:ℕ) + 112*Δ^(2:ℕ)*δ^(3:ℕ)*L^(2:ℕ) - 12*Δ^(2:ℕ)*δ^(2:ℕ)*L^(3:ℕ) + 40*Δ^(2:ℕ)*δ*L^(4:ℕ) - 112*Δ^(2:ℕ)*δ*L^(3:ℕ) - 8*Δ*δ^(5:ℕ)*L^(3:ℕ) + 32*Δ*δ^(4:ℕ)*L^(4:ℕ) - 120*Δ*δ^(4:ℕ)*L^(3:ℕ) - 32*Δ*δ^(3:ℕ)*L^(5:ℕ) + 128*Δ*δ^(3:ℕ)*L^(4:ℕ) - 448*Δ*δ^(3:ℕ)*L^(3:ℕ)/3 + 24*Δ*δ^(2:ℕ)*L^(4:ℕ) - 64*Δ*δ^(2:ℕ)*L^(3:ℕ) - 40*Δ*δ*L^(5:ℕ) + 104*Δ*δ*L^(4:ℕ) - 56*Δ*δ*L^(3:ℕ)/3 - 4*δ^(6:ℕ)*L^(3:ℕ)/3 + 8*δ^(5:ℕ)*L^(4:ℕ) - 32*δ^(5:ℕ)*L^(3:ℕ) - 16*δ^(4:ℕ)*L^(5:ℕ) + 72*δ^(4:ℕ)*L^(4:ℕ) - 304*δ^(4:ℕ)*L^(3:ℕ)/3 + 32*δ^(3:ℕ)*L^(6:ℕ)/3 - 48*δ^(3:ℕ)*L^(5:ℕ) + 176*δ^(3:ℕ)*L^(4:ℕ)/3 + 16*δ^(3:ℕ)*L^(3:ℕ) - 12*δ^(2:ℕ)*L^(5:ℕ) + 28*δ^(2:ℕ)*L^(4:ℕ) - 4*δ^(2:ℕ)*L^(3:ℕ)/3 + 40*δ*L^(6:ℕ)/3 - 32*δ*L^(5:ℕ) - 32*δ*L^(4:ℕ)/3 + 48*δ*L^(3:ℕ)

/-- Chunk 1 of the numerator of `mcBc3_m3`. -/
def mcBcN3_m3_1 (Δ L δ : ℝ) : ℝ :=
  -64*Δ^(3:ℕ)*δ^(3:ℕ)*L/3 - 80*Δ^(3:ℕ)*δ*L/3 - 32*Δ^(2:ℕ)*δ^(4:ℕ)*L - 32*Δ^(2:ℕ)*δ^(3:ℕ)*L + 36*Δ^(2:ℕ)*δ^(2:ℕ)*L^(2:ℕ) - 24*Δ^(2:ℕ)*δ^(2:ℕ)*L + 56*Δ^(2:ℕ)*δ*L^(2:ℕ) + 16*Δ^(2:ℕ)*δ*L + 24*Δ*δ^(5:ℕ)*L^(2:ℕ) - 16*Δ*δ^(5:ℕ)*L + 136*Δ*δ^(4:ℕ)*L^(2:ℕ) - 48*Δ*δ^(4:ℕ)*L + 32*Δ*δ^(3:ℕ)*L^(2:ℕ) + 64*Δ*δ^(3:ℕ)*L/3 + 24*Δ*δ^(2:ℕ)*L^(2:ℕ) + 16*Δ*δ^(2:ℕ)*L - 72*Δ*δ*L^(2:ℕ) + 80*Δ*δ*L/3 + 4*δ^(6:ℕ)*L^(2:ℕ) - 8*δ^(6:ℕ)*L/3 + 40*δ^(5:ℕ)*L^(2:ℕ) - 16*δ^(5:ℕ)*L + 40*δ^(4:ℕ)*L^(2:ℕ) + 16*δ^(4:ℕ)*L/3 - 208*δ^(3:ℕ)*L^(2:ℕ)/3 + 32*δ^(3:ℕ)*L - 12*δ^(2:ℕ)*L^(2:ℕ) - 8*δ^(2:ℕ)*L/3 - 8*δ*L^(2:ℕ)/3 - 16*δ*L

/-- Numerator of `mcBc3_m3`. -/
def mcBcN3_m3 (Δ L δ : ℝ) : ℝ :=
  mcBcN3_m3_0 Δ L δ + mcBcN3_m3_1 Δ L δ

/-- Denominator of `mcBc3_m3`. -/
def mcBcD3_m3 (Δ L : ℝ) : ℝ :=
  (-Δ + L - 1) * (-Δ + L) * (-Δ + L + 1) * (2*L - 3) * (2*L - 1) * (2*L + 1)

/-- Coefficient of the normalized spin-`(ℓ + -3)` Legendre member at level `3`. -/
def mcBc3_m3 (Δ L δ : ℝ) : ℝ := mcBcN3_m3 Δ L δ / mcBcD3_m3 Δ L

/-- Chunk 0 of the numerator of `mcBc3_m1`. -/
def mcBcN3_m1_0 (Δ L δ : ℝ) : ℝ :=
  64*Δ^(4:ℕ)*δ^(3:ℕ)*L^(3:ℕ) + 32*Δ^(4:ℕ)*δ*L^(3:ℕ) + 96*Δ^(3:ℕ)*δ^(4:ℕ)*L^(3:ℕ) - 64*Δ^(3:ℕ)*δ^(3:ℕ)*L^(4:ℕ) - 64*Δ^(3:ℕ)*δ^(3:ℕ)*L^(3:ℕ) + 16*Δ^(3:ℕ)*δ^(2:ℕ)*L^(3:ℕ) - 32*Δ^(3:ℕ)*δ*L^(4:ℕ) - 72*Δ^(3:ℕ)*δ*L^(3:ℕ) + 48*Δ^(2:ℕ)*δ^(5:ℕ)*L^(3:ℕ) - 64*Δ^(2:ℕ)*δ^(4:ℕ)*L^(4:ℕ) - 64*Δ^(2:ℕ)*δ^(4:ℕ)*L^(3:ℕ) - 64*Δ^(2:ℕ)*δ^(3:ℕ)*L^(5:ℕ) + 32*Δ^(2:ℕ)*δ^(3:ℕ)*L^(4:ℕ) + 112*Δ^(2:ℕ)*δ^(3:ℕ)*L^(3:ℕ) - 16*Δ^(2:ℕ)*δ^(2:ℕ)*L^(4:ℕ) - 28*Δ^(2:ℕ)*δ^(2:ℕ)*L^(3:ℕ) - 32*Δ^(2:ℕ)*δ*L^(5:ℕ) + 24*Δ^(2:ℕ)*δ*L^(4:ℕ) + 100*Δ^(2:ℕ)*δ*L^(3:ℕ) + 8*Δ*δ^(6:ℕ)*L^(3:ℕ) - 16*Δ*δ^(5:ℕ)*L^(4:ℕ) - 32*Δ*δ^(4:ℕ)*L^(5:ℕ) + 48*Δ*δ^(4:ℕ)*L^(4:ℕ) + 64*Δ*δ^(3:ℕ)*L^(6:ℕ) + 64*Δ*δ^(3:ℕ)*L^(5:ℕ) - 160*Δ*δ^(3:ℕ)*L^(4:ℕ) + 24*Δ*δ^(2:ℕ)*L^(4:ℕ) + 32*Δ*δ*L^(6:ℕ) + 72*Δ*δ*L^(5:ℕ) - 36*Δ*δ*L^(4:ℕ) + 8*δ^(5:ℕ)*L^(4:ℕ) + 16*δ^(4:ℕ)*L^(5:ℕ) - 8*δ^(4:ℕ)*L^(4:ℕ) - 32*δ^(3:ℕ)*L^(6:ℕ) - 16*δ^(3:ℕ)*L^(5:ℕ) + 96*δ^(3:ℕ)*L^(4:ℕ) + 4*δ^(2:ℕ)*L^(5:ℕ) - 24*δ*L^(6:ℕ) - 32*δ*L^(5:ℕ) + 28*δ*L^(4:ℕ)

/-- Chunk 1 of the numerator of `mcBc3_m1`. -/
def mcBcN3_m1_1 (Δ L δ : ℝ) : ℝ :=
  -128*Δ^(4:ℕ)*δ^(3:ℕ)*L - 52*Δ^(4:ℕ)*δ*L - 192*Δ^(3:ℕ)*δ^(4:ℕ)*L + 128*Δ^(3:ℕ)*δ^(3:ℕ)*L^(2:ℕ) + 144*Δ^(3:ℕ)*δ^(3:ℕ)*L - 18*Δ^(3:ℕ)*δ^(2:ℕ)*L + 52*Δ^(3:ℕ)*δ*L^(2:ℕ) + 120*Δ^(3:ℕ)*δ*L - 96*Δ^(2:ℕ)*δ^(5:ℕ)*L + 128*Δ^(2:ℕ)*δ^(4:ℕ)*L^(2:ℕ) + 168*Δ^(2:ℕ)*δ^(4:ℕ)*L - 80*Δ^(2:ℕ)*δ^(3:ℕ)*L^(2:ℕ) + 32*Δ^(2:ℕ)*δ^(3:ℕ)*L + 24*Δ^(2:ℕ)*δ^(2:ℕ)*L^(2:ℕ) + 42*Δ^(2:ℕ)*δ^(2:ℕ)*L - 36*Δ^(2:ℕ)*δ*L^(2:ℕ) - 92*Δ^(2:ℕ)*δ*L - 16*Δ*δ^(6:ℕ)*L - 24*Δ*δ^(5:ℕ)*L^(3:ℕ) + 32*Δ*δ^(5:ℕ)*L^(2:ℕ) + 72*Δ*δ^(5:ℕ)*L + 56*Δ*δ^(4:ℕ)*L^(3:ℕ) - 128*Δ*δ^(4:ℕ)*L^(2:ℕ) + 8*Δ*δ^(4:ℕ)*L - 128*Δ*δ^(3:ℕ)*L^(3:ℕ) + 64*Δ*δ^(3:ℕ)*L^(2:ℕ) + 2*Δ*δ^(2:ℕ)*L^(3:ℕ) - 56*Δ*δ^(2:ℕ)*L^(2:ℕ) - 128*Δ*δ*L^(3:ℕ) - 32*Δ*δ*L^(2:ℕ) - 4*δ^(6:ℕ)*L^(3:ℕ) - 24*δ^(5:ℕ)*L^(2:ℕ) - 32*δ^(4:ℕ)*L^(3:ℕ) + 24*δ^(4:ℕ)*L^(2:ℕ) + 32*δ^(3:ℕ)*L^(3:ℕ) - 48*δ^(3:ℕ)*L^(2:ℕ) + 10*δ^(2:ℕ)*L^(3:ℕ) + 24*δ^(2:ℕ)*L^(2:ℕ) + 60*δ*L^(3:ℕ) + 24*δ*L^(2:ℕ)

/-- Chunk 2 of the numerator of `mcBc3_m1`. -/
def mcBcN3_m1_2 (Δ L δ : ℝ) : ℝ :=
  -48*Δ*δ^(3:ℕ)*L - 40*Δ*δ^(2:ℕ)*L + 24*Δ*δ*L + 12*δ^(6:ℕ)*L - 24*δ^(4:ℕ)*L + 12*δ^(2:ℕ)*L

/-- Numerator of `mcBc3_m1`. -/
def mcBcN3_m1 (Δ L δ : ℝ) : ℝ :=
  mcBcN3_m1_0 Δ L δ + mcBcN3_m1_1 Δ L δ + mcBcN3_m1_2 Δ L δ

/-- Denominator of `mcBc3_m1`. -/
def mcBcD3_m1 (Δ L : ℝ) : ℝ :=
  (2*Δ - 1) * (-Δ + L) * (-Δ + L + 1) * (Δ + L) * (2*L - 3) * (2*L + 1) * (2*L + 3)

/-- Coefficient of the normalized spin-`(ℓ + -1)` Legendre member at level `3`. -/
def mcBc3_m1 (Δ L δ : ℝ) : ℝ := mcBcN3_m1 Δ L δ / mcBcD3_m1 Δ L

/-- Chunk 0 of the numerator of `mcBc3_p1`. -/
def mcBcN3_p1_0 (Δ L δ : ℝ) : ℝ :=
  -64*Δ^(4:ℕ)*δ^(3:ℕ)*L^(3:ℕ) - 32*Δ^(4:ℕ)*δ*L^(3:ℕ) - 96*Δ^(3:ℕ)*δ^(4:ℕ)*L^(3:ℕ) - 64*Δ^(3:ℕ)*δ^(3:ℕ)*L^(4:ℕ) - 192*Δ^(3:ℕ)*δ^(3:ℕ)*L^(3:ℕ) - 16*Δ^(3:ℕ)*δ^(2:ℕ)*L^(3:ℕ) - 32*Δ^(3:ℕ)*δ*L^(4:ℕ) - 56*Δ^(3:ℕ)*δ*L^(3:ℕ) - 48*Δ^(2:ℕ)*δ^(5:ℕ)*L^(3:ℕ) - 64*Δ^(2:ℕ)*δ^(4:ℕ)*L^(4:ℕ) - 192*Δ^(2:ℕ)*δ^(4:ℕ)*L^(3:ℕ) + 64*Δ^(2:ℕ)*δ^(3:ℕ)*L^(5:ℕ) + 352*Δ^(2:ℕ)*δ^(3:ℕ)*L^(4:ℕ) + 656*Δ^(2:ℕ)*δ^(3:ℕ)*L^(3:ℕ) - 16*Δ^(2:ℕ)*δ^(2:ℕ)*L^(4:ℕ) - 36*Δ^(2:ℕ)*δ^(2:ℕ)*L^(3:ℕ) + 32*Δ^(2:ℕ)*δ*L^(5:ℕ) + 184*Δ^(2:ℕ)*δ*L^(4:ℕ) + 316*Δ^(2:ℕ)*δ*L^(3:ℕ) - 16*Δ*δ^(5:ℕ)*L^(4:ℕ) + 32*Δ*δ^(4:ℕ)*L^(5:ℕ) + 208*Δ*δ^(4:ℕ)*L^(4:ℕ) + 64*Δ*δ^(3:ℕ)*L^(6:ℕ) + 320*Δ*δ^(3:ℕ)*L^(5:ℕ) + 480*Δ*δ^(3:ℕ)*L^(4:ℕ) + 24*Δ*δ^(2:ℕ)*L^(4:ℕ) + 32*Δ*δ*L^(6:ℕ) + 120*Δ*δ*L^(5:ℕ) + 84*Δ*δ*L^(4:ℕ) + 8*δ^(5:ℕ)*L^(4:ℕ) - 16*δ^(4:ℕ)*L^(5:ℕ) - 88*δ^(4:ℕ)*L^(4:ℕ) - 32*δ^(3:ℕ)*L^(6:ℕ) - 176*δ^(3:ℕ)*L^(5:ℕ) - 304*δ^(3:ℕ)*L^(4:ℕ) - 4*δ^(2:ℕ)*L^(5:ℕ) - 20*δ^(2:ℕ)*L^(4:ℕ) - 24*δ*L^(6:ℕ) - 112*δ*L^(5:ℕ) - 172*δ*L^(4:ℕ)

/-- Chunk 1 of the numerator of `mcBc3_p1`. -/
def mcBcN3_p1_1 (Δ L δ : ℝ) : ℝ :=
  -192*Δ^(4:ℕ)*δ^(3:ℕ)*L^(2:ℕ) - 64*Δ^(4:ℕ)*δ^(3:ℕ)*L - 96*Δ^(4:ℕ)*δ*L^(2:ℕ) - 44*Δ^(4:ℕ)*δ*L - 288*Δ^(3:ℕ)*δ^(4:ℕ)*L^(2:ℕ) - 96*Δ^(3:ℕ)*δ^(4:ℕ)*L - 64*Δ^(3:ℕ)*δ^(3:ℕ)*L^(2:ℕ) + 48*Δ^(3:ℕ)*δ^(3:ℕ)*L - 48*Δ^(3:ℕ)*δ^(2:ℕ)*L^(2:ℕ) - 30*Δ^(3:ℕ)*δ^(2:ℕ)*L + 76*Δ^(3:ℕ)*δ*L^(2:ℕ) - 144*Δ^(2:ℕ)*δ^(5:ℕ)*L^(2:ℕ) - 64*Δ^(2:ℕ)*δ^(4:ℕ)*L^(2:ℕ) + 416*Δ^(2:ℕ)*δ^(3:ℕ)*L^(2:ℕ) + 12*Δ^(2:ℕ)*δ^(2:ℕ)*L^(2:ℕ) + 128*Δ^(2:ℕ)*δ*L^(2:ℕ) - 8*Δ*δ^(6:ℕ)*L^(3:ℕ) - 24*Δ*δ^(6:ℕ)*L^(2:ℕ) - 40*Δ*δ^(5:ℕ)*L^(3:ℕ) + 8*Δ*δ^(5:ℕ)*L^(2:ℕ) + 456*Δ*δ^(4:ℕ)*L^(3:ℕ) + 312*Δ*δ^(4:ℕ)*L^(2:ℕ) + 128*Δ*δ^(3:ℕ)*L^(3:ℕ) - 192*Δ*δ^(3:ℕ)*L^(2:ℕ) + 94*Δ*δ^(2:ℕ)*L^(3:ℕ) + 82*Δ*δ^(2:ℕ)*L^(2:ℕ) - 96*Δ*δ*L^(3:ℕ) - 104*Δ*δ*L^(2:ℕ) + 4*δ^(6:ℕ)*L^(3:ℕ) + 12*δ^(6:ℕ)*L^(2:ℕ) + 32*δ^(5:ℕ)*L^(3:ℕ) + 24*δ^(5:ℕ)*L^(2:ℕ) - 160*δ^(4:ℕ)*L^(3:ℕ) - 88*δ^(4:ℕ)*L^(2:ℕ) - 128*δ^(3:ℕ)*L^(3:ℕ) + 112*δ^(3:ℕ)*L^(2:ℕ) - 50*δ^(2:ℕ)*L^(3:ℕ) - 46*δ^(2:ℕ)*L^(2:ℕ) - 108*δ*L^(3:ℕ) - 28*δ*L^(2:ℕ)

/-- Chunk 2 of the numerator of `mcBc3_p1`. -/
def mcBcN3_p1_2 (Δ L δ : ℝ) : ℝ :=
  64*Δ^(4:ℕ)*δ^(3:ℕ) + 20*Δ^(4:ℕ)*δ + 96*Δ^(3:ℕ)*δ^(4:ℕ) - 16*Δ^(3:ℕ)*δ^(3:ℕ) + 2*Δ^(3:ℕ)*δ^(2:ℕ) + 72*Δ^(3:ℕ)*δ*L - 28*Δ^(3:ℕ)*δ - 48*Δ^(2:ℕ)*δ^(5:ℕ)*L + 48*Δ^(2:ℕ)*δ^(5:ℕ) + 24*Δ^(2:ℕ)*δ^(4:ℕ)*L - 40*Δ^(2:ℕ)*δ^(4:ℕ) - 80*Δ^(2:ℕ)*δ^(3:ℕ)*L - 128*Δ^(2:ℕ)*δ^(3:ℕ) + 26*Δ^(2:ℕ)*δ^(2:ℕ)*L - 6*Δ^(2:ℕ)*δ^(2:ℕ) - 24*Δ^(2:ℕ)*δ*L + 12*Δ^(2:ℕ)*δ - 8*Δ*δ^(6:ℕ)*L + 8*Δ*δ^(6:ℕ) - 32*Δ*δ^(5:ℕ) - 80*Δ*δ^(4:ℕ)*L - 112*Δ*δ^(4:ℕ) - 16*Δ*δ^(3:ℕ)*L + 80*Δ*δ^(3:ℕ) + 18*Δ*δ^(2:ℕ)*L + 6*Δ*δ^(2:ℕ) - 16*Δ*δ*L - 4*Δ*δ - 8*δ^(6:ℕ) - 16*δ^(5:ℕ)*L - 16*δ^(5:ℕ) + 56*δ^(4:ℕ)*L + 56*δ^(4:ℕ) + 80*δ^(3:ℕ)*L - 14*δ^(2:ℕ)*L - 2*δ^(2:ℕ) - 4*δ*L

/-- Numerator of `mcBc3_p1`. -/
def mcBcN3_p1 (Δ L δ : ℝ) : ℝ :=
  mcBcN3_p1_0 Δ L δ + mcBcN3_p1_1 Δ L δ + mcBcN3_p1_2 Δ L δ

/-- Denominator of `mcBc3_p1`. -/
def mcBcD3_p1 (Δ L : ℝ) : ℝ :=
  (2*Δ - 1) * (-Δ + L + 1) * (Δ + L) * (Δ + L + 1) * (2*L - 1) * (2*L + 1) * (2*L + 5)

/-- Coefficient of the normalized spin-`(ℓ + 1)` Legendre member at level `3`. -/
def mcBc3_p1 (Δ L δ : ℝ) : ℝ := mcBcN3_p1 Δ L δ / mcBcD3_p1 Δ L

/-- Chunk 0 of the numerator of `mcBc3_p3`. -/
def mcBcN3_p3_0 (Δ L δ : ℝ) : ℝ :=
  32*Δ^(3:ℕ)*δ^(3:ℕ)*L^(3:ℕ)/3 + 64*Δ^(3:ℕ)*δ^(3:ℕ)*L^(2:ℕ) + 40*Δ^(3:ℕ)*δ*L^(3:ℕ)/3 + 80*Δ^(3:ℕ)*δ*L^(2:ℕ) + 16*Δ^(2:ℕ)*δ^(4:ℕ)*L^(3:ℕ) + 96*Δ^(2:ℕ)*δ^(4:ℕ)*L^(2:ℕ) + 32*Δ^(2:ℕ)*δ^(3:ℕ)*L^(4:ℕ) + 240*Δ^(2:ℕ)*δ^(3:ℕ)*L^(3:ℕ) + 640*Δ^(2:ℕ)*δ^(3:ℕ)*L^(2:ℕ) + 12*Δ^(2:ℕ)*δ^(2:ℕ)*L^(3:ℕ) + 40*Δ^(2:ℕ)*δ*L^(4:ℕ) + 272*Δ^(2:ℕ)*δ*L^(3:ℕ) + 8*Δ*δ^(5:ℕ)*L^(3:ℕ) + 32*Δ*δ^(4:ℕ)*L^(4:ℕ) + 248*Δ*δ^(4:ℕ)*L^(3:ℕ) + 32*Δ*δ^(3:ℕ)*L^(5:ℕ) + 288*Δ*δ^(3:ℕ)*L^(4:ℕ) + 2944*Δ*δ^(3:ℕ)*L^(3:ℕ)/3 + 24*Δ*δ^(2:ℕ)*L^(4:ℕ) + 160*Δ*δ^(2:ℕ)*L^(3:ℕ) + 40*Δ*δ*L^(5:ℕ) + 304*Δ*δ*L^(4:ℕ) + 2504*Δ*δ*L^(3:ℕ)/3 + 4*δ^(6:ℕ)*L^(3:ℕ)/3 + 8*δ^(5:ℕ)*L^(4:ℕ) + 64*δ^(5:ℕ)*L^(3:ℕ) + 16*δ^(4:ℕ)*L^(5:ℕ) + 152*δ^(4:ℕ)*L^(4:ℕ) + 1648*δ^(4:ℕ)*L^(3:ℕ)/3 + 32*δ^(3:ℕ)*L^(6:ℕ)/3 + 112*δ^(3:ℕ)*L^(5:ℕ) + 1376*δ^(3:ℕ)*L^(4:ℕ)/3 + 912*δ^(3:ℕ)*L^(3:ℕ) + 12*δ^(2:ℕ)*L^(5:ℕ) + 88*δ^(2:ℕ)*L^(4:ℕ) + 700*δ^(2:ℕ)*L^(3:ℕ)/3 + 40*δ*L^(6:ℕ)/3 + 112*δ*L^(5:ℕ) + 1048*δ*L^(4:ℕ)/3 + 496*δ*L^(3:ℕ)

/-- Chunk 1 of the numerator of `mcBc3_p3`. -/
def mcBcN3_p3_1 (Δ L δ : ℝ) : ℝ :=
  352*Δ^(3:ℕ)*δ^(3:ℕ)*L/3 + 64*Δ^(3:ℕ)*δ^(3:ℕ) + 440*Δ^(3:ℕ)*δ*L/3 + 80*Δ^(3:ℕ)*δ + 176*Δ^(2:ℕ)*δ^(4:ℕ)*L + 96*Δ^(2:ℕ)*δ^(4:ℕ) + 720*Δ^(2:ℕ)*δ^(3:ℕ)*L + 288*Δ^(2:ℕ)*δ^(3:ℕ) + 72*Δ^(2:ℕ)*δ^(2:ℕ)*L^(2:ℕ) + 132*Δ^(2:ℕ)*δ^(2:ℕ)*L + 72*Δ^(2:ℕ)*δ^(2:ℕ) + 632*Δ^(2:ℕ)*δ*L^(2:ℕ) + 592*Δ^(2:ℕ)*δ*L + 192*Δ^(2:ℕ)*δ + 48*Δ*δ^(5:ℕ)*L^(2:ℕ) + 88*Δ*δ^(5:ℕ)*L + 48*Δ*δ^(5:ℕ) + 688*Δ*δ^(4:ℕ)*L^(2:ℕ) + 808*Δ*δ^(4:ℕ)*L + 336*Δ*δ^(4:ℕ) + 1568*Δ*δ^(3:ℕ)*L^(2:ℕ) + 3488*Δ*δ^(3:ℕ)*L/3 + 320*Δ*δ^(3:ℕ) + 360*Δ*δ^(2:ℕ)*L^(2:ℕ) + 320*Δ*δ^(2:ℕ)*L + 96*Δ*δ^(2:ℕ) + 1008*Δ*δ*L^(2:ℕ) + 1504*Δ*δ*L/3 + 8*δ^(6:ℕ)*L^(2:ℕ) + 44*δ^(6:ℕ)*L/3 + 184*δ^(5:ℕ)*L^(2:ℕ) + 224*δ^(5:ℕ)*L + 936*δ^(4:ℕ)*L^(2:ℕ) + 2240*δ^(4:ℕ)*L/3 + 2624*δ^(3:ℕ)*L^(2:ℕ)/3 + 320*δ^(3:ℕ)*L + 280*δ^(2:ℕ)*L^(2:ℕ) + 464*δ^(2:ℕ)*L/3 + 928*δ*L^(2:ℕ)/3 + 64*δ*L

/-- Chunk 2 of the numerator of `mcBc3_p3`. -/
def mcBcN3_p3_2 (Δ L δ : ℝ) : ℝ :=
  64*Δ*δ + 8*δ^(6:ℕ) + 96*δ^(5:ℕ) + 224*δ^(4:ℕ) + 32*δ^(2:ℕ)

/-- Numerator of `mcBc3_p3`. -/
def mcBcN3_p3 (Δ L δ : ℝ) : ℝ :=
  mcBcN3_p3_0 Δ L δ + mcBcN3_p3_1 Δ L δ + mcBcN3_p3_2 Δ L δ

/-- Denominator of `mcBc3_p3`. -/
def mcBcD3_p3 (Δ L : ℝ) : ℝ :=
  (Δ + L) * (Δ + L + 1) * (Δ + L + 2) * (2*L + 1) * (2*L + 3) * (2*L + 5)

/-- Coefficient of the normalized spin-`(ℓ + 3)` Legendre member at level `3`. -/
def mcBc3_p3 (Δ L δ : ℝ) : ℝ := mcBcN3_p3 Δ L δ / mcBcD3_p3 Δ L

theorem mcBc1_m1_mul (Δ L δ : ℝ) (hL : 4 ≤ L) (hΔ : L + 1 < Δ) :
    mcBc1_m1 Δ L δ * mcBcD1_m1 Δ L = mcBcN1_m1 Δ L δ := by
  have h : mcBcD1_m1 Δ L ≠ 0 := by
    unfold mcBcD1_m1
    exact (mul_ne_zero (ne_of_lt (by linarith)) (ne_of_gt (by linarith)))
  rw [mcBc1_m1, div_mul_cancel₀ _ h]

theorem mcBc1_p1_mul (Δ L δ : ℝ) (hL : 4 ≤ L) (hΔ : L + 1 < Δ) :
    mcBc1_p1 Δ L δ * mcBcD1_p1 Δ L = mcBcN1_p1 Δ L δ := by
  have h : mcBcD1_p1 Δ L ≠ 0 := by
    unfold mcBcD1_p1
    exact (mul_ne_zero (ne_of_gt (by linarith)) (ne_of_gt (by linarith)))
  rw [mcBc1_p1, div_mul_cancel₀ _ h]

theorem mcBc2_m2_mul (Δ L δ : ℝ) (hL : 4 ≤ L) (hΔ : L + 1 < Δ) :
    mcBc2_m2 Δ L δ * mcBcD2_m2 Δ L = mcBcN2_m2 Δ L δ := by
  have h : mcBcD2_m2 Δ L ≠ 0 := by
    unfold mcBcD2_m2
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (ne_of_lt (by linarith)) (ne_of_lt (by linarith))) (ne_of_gt (by linarith))) (ne_of_gt (by linarith)))
  rw [mcBc2_m2, div_mul_cancel₀ _ h]

theorem mcBc2_p0_mul (Δ L δ : ℝ) (hL : 4 ≤ L) (hΔ : L + 1 < Δ) :
    mcBc2_p0 Δ L δ * mcBcD2_p0 Δ L = mcBcN2_p0 Δ L δ := by
  have h : mcBcD2_p0 Δ L ≠ 0 := by
    unfold mcBcD2_p0
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (ne_of_gt (by linarith)) (ne_of_lt (by linarith))) (ne_of_gt (by linarith))) (ne_of_gt (by linarith))) (ne_of_gt (by linarith)))
  rw [mcBc2_p0, div_mul_cancel₀ _ h]

theorem mcBc2_p2_mul (Δ L δ : ℝ) (hL : 4 ≤ L) (hΔ : L + 1 < Δ) :
    mcBc2_p2 Δ L δ * mcBcD2_p2 Δ L = mcBcN2_p2 Δ L δ := by
  have h : mcBcD2_p2 Δ L ≠ 0 := by
    unfold mcBcD2_p2
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (ne_of_gt (by linarith)) (ne_of_gt (by linarith))) (ne_of_gt (by linarith))) (ne_of_gt (by linarith)))
  rw [mcBc2_p2, div_mul_cancel₀ _ h]

theorem mcBc3_m3_mul (Δ L δ : ℝ) (hL : 4 ≤ L) (hΔ : L + 1 < Δ) :
    mcBc3_m3 Δ L δ * mcBcD3_m3 Δ L = mcBcN3_m3 Δ L δ := by
  have h : mcBcD3_m3 Δ L ≠ 0 := by
    unfold mcBcD3_m3
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (ne_of_lt (by linarith)) (ne_of_lt (by linarith))) (ne_of_lt (by linarith))) (ne_of_gt (by linarith))) (ne_of_gt (by linarith))) (ne_of_gt (by linarith)))
  rw [mcBc3_m3, div_mul_cancel₀ _ h]

theorem mcBc3_m1_mul (Δ L δ : ℝ) (hL : 4 ≤ L) (hΔ : L + 1 < Δ) :
    mcBc3_m1 Δ L δ * mcBcD3_m1 Δ L = mcBcN3_m1 Δ L δ := by
  have h : mcBcD3_m1 Δ L ≠ 0 := by
    unfold mcBcD3_m1
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (ne_of_gt (by linarith)) (ne_of_lt (by linarith))) (ne_of_lt (by linarith))) (ne_of_gt (by linarith))) (ne_of_gt (by linarith))) (ne_of_gt (by linarith))) (ne_of_gt (by linarith)))
  rw [mcBc3_m1, div_mul_cancel₀ _ h]

theorem mcBc3_p1_mul (Δ L δ : ℝ) (hL : 4 ≤ L) (hΔ : L + 1 < Δ) :
    mcBc3_p1 Δ L δ * mcBcD3_p1 Δ L = mcBcN3_p1 Δ L δ := by
  have h : mcBcD3_p1 Δ L ≠ 0 := by
    unfold mcBcD3_p1
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (ne_of_gt (by linarith)) (ne_of_lt (by linarith))) (ne_of_gt (by linarith))) (ne_of_gt (by linarith))) (ne_of_gt (by linarith))) (ne_of_gt (by linarith))) (ne_of_gt (by linarith)))
  rw [mcBc3_p1, div_mul_cancel₀ _ h]

theorem mcBc3_p3_mul (Δ L δ : ℝ) (hL : 4 ≤ L) (hΔ : L + 1 < Δ) :
    mcBc3_p3 Δ L δ * mcBcD3_p3 Δ L = mcBcN3_p3 Δ L δ := by
  have h : mcBcD3_p3 Δ L ≠ 0 := by
    unfold mcBcD3_p3
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (ne_of_gt (by linarith)) (ne_of_gt (by linarith))) (ne_of_gt (by linarith))) (ne_of_gt (by linarith))) (ne_of_gt (by linarith))) (ne_of_gt (by linarith)))
  rw [mcBc3_p3, div_mul_cancel₀ _ h]


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem mcBracketc2_p1 (Δ L δ : ℝ) (hL : 4 ≤ L) (hΔ : L + 1 < Δ) :
    mcBc1_p1 Δ L δ * ((4*Δ + 4*L) * (2*L + 1)) +
      1 * ((-16*Δ*δ*L - 16*Δ*δ - 8*δ^(2:ℕ)*L - 8*δ^(2:ℕ) - 16*δ*L^(2:ℕ) - 16*δ*L)) = 0 := by
  have hQ : ((2*L + 1) * (Δ + L)) ≠ 0 := (mul_ne_zero (ne_of_gt (by linarith)) (ne_of_gt (by linarith)))
  have h0 := mcBc1_p1_mul Δ L δ hL hΔ
  simp only [mcBcD1_p1, mcBcN1_p1, mcBcN1_p1_0] at *
  refine (mul_eq_zero.mp ?_).resolve_right hQ
  linear_combination (4*(Δ + L)*(2*L + 1)) * h0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem mcB1_p1_eq_closed {Δ : ℝ} {ℓ : ℕ} (hℓ : 4 ≤ ℓ) (hΔ : (ℓ : ℝ) + 1 < Δ) (δ : ℝ) :
    mcB1_p1 Δ ℓ δ = mcBc1_p1 Δ ℓ δ := by
  have hL : (4 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hW : (2 * (ℓ : ℝ) + ((1 : ℤ) : ℝ)) ≠ 0 := (two_mul_add_odd_ne0 ℓ (1) (by decide))
  have hbr := mcBracketc2_p1 Δ ℓ δ hL hΔ
  have hd0 : (2*(ℓ : ℝ) + 1) ≠ 0 := by
    rw [show (2*(ℓ : ℝ) + 1) = (2 * ((ℓ : ℝ) + ((0 : ℤ) : ℝ)) + ((1 : ℤ) : ℝ)) by push_cast; ring]
    exact (two_mul_add_odd_ne ℓ (0) (1) (by decide))
  have e0 : mkap2_p1 (casimir3d Δ ℓ) Δ (ℓ : ℝ) δ * ((2 * (ℓ : ℝ) + ((1 : ℤ) : ℝ))) = (-16*Δ*δ*(ℓ : ℝ) - 16*Δ*δ - 8*δ^(2:ℕ)*(ℓ : ℝ) - 8*δ^(2:ℕ) - 16*δ*(ℓ : ℝ)^(2:ℕ) - 16*δ*(ℓ : ℝ)) := by
    unfold mkap2_p1 casimir3d
    rw [div_mul_eq_mul_div, div_eq_iff hd0]
    ring
  rw [mcB1_p1]
  rw [div_eq_iff (mkap1_p0_pos_1_p1 hℓ hΔ δ).ne']
  apply mul_right_cancel₀ hW
  unfold mkap1_p0
  unfold casimir3d at *
  linear_combination (-(1)) * e0 + (-1 : ℝ) * hbr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem mcBracketc2_m1 (Δ L δ : ℝ) (hL : 4 ≤ L) (hΔ : L + 1 < Δ) :
    mcBc1_m1 Δ L δ * ((4*Δ - 4*L - 4) * (2*L + 1)) +
      1 * ((-16*Δ*δ*L - 8*δ^(2:ℕ)*L + 16*δ*L^(2:ℕ) + 16*δ*L)) = 0 := by
  have hQ : ((2*L + 1) * (-Δ + L + 1)) ≠ 0 := (mul_ne_zero (ne_of_gt (by linarith)) (ne_of_lt (by linarith)))
  have h0 := mcBc1_m1_mul Δ L δ hL hΔ
  simp only [mcBcD1_m1, mcBcN1_m1, mcBcN1_m1_0] at *
  refine (mul_eq_zero.mp ?_).resolve_right hQ
  linear_combination (-4*(2*L + 1)*(-Δ + L + 1)) * h0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem mcB1_m1_eq_closed {Δ : ℝ} {ℓ : ℕ} (hℓ : 4 ≤ ℓ) (hΔ : (ℓ : ℝ) + 1 < Δ) (δ : ℝ) :
    mcB1_m1 Δ ℓ δ = mcBc1_m1 Δ ℓ δ := by
  have hL : (4 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hW : (2 * (ℓ : ℝ) + ((1 : ℤ) : ℝ)) ≠ 0 := (two_mul_add_odd_ne0 ℓ (1) (by decide))
  have hbr := mcBracketc2_m1 Δ ℓ δ hL hΔ
  have hd0 : (2*(ℓ : ℝ) + 1) ≠ 0 := by
    rw [show (2*(ℓ : ℝ) + 1) = (2 * ((ℓ : ℝ) + ((0 : ℤ) : ℝ)) + ((1 : ℤ) : ℝ)) by push_cast; ring]
    exact (two_mul_add_odd_ne ℓ (0) (1) (by decide))
  have e0 : mkap2_m1 (casimir3d Δ ℓ) Δ (ℓ : ℝ) δ * ((2 * (ℓ : ℝ) + ((1 : ℤ) : ℝ))) = (-16*Δ*δ*(ℓ : ℝ) - 8*δ^(2:ℕ)*(ℓ : ℝ) + 16*δ*(ℓ : ℝ)^(2:ℕ) + 16*δ*(ℓ : ℝ)) := by
    unfold mkap2_m1 casimir3d
    rw [div_mul_eq_mul_div, div_eq_iff hd0]
    ring
  rw [mcB1_m1]
  rw [div_eq_iff (mkap1_p0_pos_1_m1 hℓ hΔ δ).ne']
  apply mul_right_cancel₀ hW
  unfold mkap1_p0
  unfold casimir3d at *
  linear_combination (-(1)) * e0 + (-1 : ℝ) * hbr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem mcBracketc3_p2 (Δ L δ : ℝ) (hL : 4 ≤ L) (hΔ : L + 1 < Δ) :
    mcBc2_p2 Δ L δ * ((8*Δ + 8*L + 8) * ((2*L - 1)*(2*L + 1)*(2*L + 3))) +
      mcBc1_p1 Δ L δ * ((-16*Δ*δ*L - 32*Δ*δ + 8*Δ*L + 16*Δ - 8*δ^(2:ℕ)*L - 16*δ^(2:ℕ) - 16*δ*L^(2:ℕ) - 64*δ*L - 64*δ + 8*L^(2:ℕ) + 16*L) * ((2*L - 1)*(2*L + 1))) +
      1 * ((-64*Δ*δ*L^(3:ℕ) - 160*Δ*δ*L^(2:ℕ) - 32*Δ*δ*L + 64*Δ*δ - 32*Δ*L^(3:ℕ) - 80*Δ*L^(2:ℕ) - 16*Δ*L + 32*Δ + 32*δ^(2:ℕ)*L^(3:ℕ) + 80*δ^(2:ℕ)*L^(2:ℕ) + 16*δ^(2:ℕ)*L - 32*δ^(2:ℕ) - 64*δ*L^(4:ℕ) - 160*δ*L^(3:ℕ) - 32*δ*L^(2:ℕ) + 64*δ*L - 32*L^(4:ℕ) - 80*L^(3:ℕ) - 16*L^(2:ℕ) + 32*L)) = 0 := by
  have hQ : ((2*L + 1) * (2*L + 3) * (Δ + L) * (Δ + L + 1)) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (ne_of_gt (by linarith)) (ne_of_gt (by linarith))) (ne_of_gt (by linarith))) (ne_of_gt (by linarith)))
  have h0 := mcBc2_p2_mul Δ L δ hL hΔ
  have h1 := mcBc1_p1_mul Δ L δ hL hΔ
  simp only [mcBcD2_p2, mcBcN2_p2, mcBcN2_p2_0, mcBcD1_p1, mcBcN1_p1, mcBcN1_p1_0] at *
  refine (mul_eq_zero.mp ?_).resolve_right hQ
  linear_combination (8*(2*L - 1)*(2*L + 1)*(2*L + 3)*(Δ + L + 1)) * h0 + (-8*(L + 2)*(2*L - 1)*(2*L + 1)*(2*L + 3)*(Δ + L + 1)*(2*Δ*δ - Δ + δ^(2:ℕ) + 2*δ*L + 4*δ - L)) * h1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem mcB2_p2_eq_closed {Δ : ℝ} {ℓ : ℕ} (hℓ : 4 ≤ ℓ) (hΔ : (ℓ : ℝ) + 1 < Δ) (δ : ℝ) :
    mcB2_p2 Δ ℓ δ = mcBc2_p2 Δ ℓ δ := by
  have hL : (4 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hW : (2 * (ℓ : ℝ) + ((-1 : ℤ) : ℝ)) * (2 * (ℓ : ℝ) + ((1 : ℤ) : ℝ)) * (2 * (ℓ : ℝ) + ((3 : ℤ) : ℝ)) ≠ 0 := (mul_ne_zero (mul_ne_zero (two_mul_add_odd_ne0 ℓ (-1) (by decide)) (two_mul_add_odd_ne0 ℓ (1) (by decide))) (two_mul_add_odd_ne0 ℓ (3) (by decide)))
  have hbr := mcBracketc3_p2 Δ ℓ δ hL hΔ
  have hd0 : (2*((ℓ : ℝ) + 1) + 1) ≠ 0 := by
    rw [show (2*((ℓ : ℝ) + 1) + 1) = (2 * ((ℓ : ℝ) + ((1 : ℤ) : ℝ)) + ((1 : ℤ) : ℝ)) by push_cast; ring]
    exact (two_mul_add_odd_ne ℓ (1) (1) (by decide))
  have e0 : mkap2_p1 (casimir3d Δ ℓ) (Δ + 1) ((ℓ : ℝ) + 1) δ * ((2 * (ℓ : ℝ) + ((-1 : ℤ) : ℝ)) * (2 * (ℓ : ℝ) + ((1 : ℤ) : ℝ)) * (2 * (ℓ : ℝ) + ((3 : ℤ) : ℝ))) = (-16*Δ*δ*(ℓ : ℝ) - 32*Δ*δ + 8*Δ*(ℓ : ℝ) + 16*Δ - 8*δ^(2:ℕ)*(ℓ : ℝ) - 16*δ^(2:ℕ) - 16*δ*(ℓ : ℝ)^(2:ℕ) - 64*δ*(ℓ : ℝ) - 64*δ + 8*(ℓ : ℝ)^(2:ℕ) + 16*(ℓ : ℝ)) * ((2*(ℓ : ℝ) - 1)*(2*(ℓ : ℝ) + 1)) := by
    unfold mkap2_p1 casimir3d
    rw [div_mul_eq_mul_div, div_eq_iff hd0]
    ring
  have hd1 : (8*(ℓ : ℝ)^(3:ℕ) + 12*(ℓ : ℝ)^(2:ℕ) - 2*(ℓ : ℝ) - 3) ≠ 0 := by
    rw [show (8*(ℓ : ℝ)^(3:ℕ) + 12*(ℓ : ℝ)^(2:ℕ) - 2*(ℓ : ℝ) - 3) = (2 * ((ℓ : ℝ) + ((0 : ℤ) : ℝ)) + ((-1 : ℤ) : ℝ)) * (2 * ((ℓ : ℝ) + ((0 : ℤ) : ℝ)) + ((1 : ℤ) : ℝ)) * (2 * ((ℓ : ℝ) + ((0 : ℤ) : ℝ)) + ((3 : ℤ) : ℝ)) by push_cast; ring]
    exact (mul_ne_zero (mul_ne_zero (two_mul_add_odd_ne ℓ (0) (-1) (by decide)) (two_mul_add_odd_ne ℓ (0) (1) (by decide))) (two_mul_add_odd_ne ℓ (0) (3) (by decide)))
  have e1 : mkap3_p2 (casimir3d Δ ℓ) Δ (ℓ : ℝ) δ * ((2 * (ℓ : ℝ) + ((-1 : ℤ) : ℝ)) * (2 * (ℓ : ℝ) + ((1 : ℤ) : ℝ)) * (2 * (ℓ : ℝ) + ((3 : ℤ) : ℝ))) = (-64*Δ*δ*(ℓ : ℝ)^(3:ℕ) - 160*Δ*δ*(ℓ : ℝ)^(2:ℕ) - 32*Δ*δ*(ℓ : ℝ) + 64*Δ*δ - 32*Δ*(ℓ : ℝ)^(3:ℕ) - 80*Δ*(ℓ : ℝ)^(2:ℕ) - 16*Δ*(ℓ : ℝ) + 32*Δ + 32*δ^(2:ℕ)*(ℓ : ℝ)^(3:ℕ) + 80*δ^(2:ℕ)*(ℓ : ℝ)^(2:ℕ) + 16*δ^(2:ℕ)*(ℓ : ℝ) - 32*δ^(2:ℕ) - 64*δ*(ℓ : ℝ)^(4:ℕ) - 160*δ*(ℓ : ℝ)^(3:ℕ) - 32*δ*(ℓ : ℝ)^(2:ℕ) + 64*δ*(ℓ : ℝ) - 32*(ℓ : ℝ)^(4:ℕ) - 80*(ℓ : ℝ)^(3:ℕ) - 16*(ℓ : ℝ)^(2:ℕ) + 32*(ℓ : ℝ)) := by
    unfold mkap3_p2 casimir3d
    rw [div_mul_eq_mul_div, div_eq_iff hd1]
    ring
  rw [mcB2_p2, mcB1_p1_eq_closed hℓ hΔ δ]
  rw [div_eq_iff (mkap1_p0_pos_2_p2 hℓ hΔ δ).ne']
  apply mul_right_cancel₀ hW
  unfold mkap1_p0
  unfold casimir3d at *
  linear_combination (-(mcBc1_p1 Δ ℓ δ)) * e0 + (-(1)) * e1 + (-1 : ℝ) * hbr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem mcBracketc3_p0 (Δ L δ : ℝ) (hL : 4 ≤ L) (hΔ : L + 1 < Δ) :
    mcBc2_p0 Δ L δ * ((8*Δ - 4) * ((2*L - 1)*(2*L + 1)*(2*L + 3))) +
      mcBc1_p1 Δ L δ * ((-16*Δ*δ*L - 16*Δ*δ + 8*Δ*L + 8*Δ - 8*δ^(2:ℕ)*L - 8*δ^(2:ℕ) + 16*δ*L^(2:ℕ) + 32*δ*L + 16*δ + 8*L^(2:ℕ) + 8*L) * ((2*L - 1)*(2*L + 1))) +
      mcBc1_m1 Δ L δ * ((-16*Δ*δ*L + 8*Δ*L - 8*δ^(2:ℕ)*L - 16*δ*L^(2:ℕ) - 8*L^(2:ℕ) - 8*L) * ((2*L + 1)*(2*L + 3))) +
      1 * ((-128*Δ*δ*L^(3:ℕ) - 192*Δ*δ*L^(2:ℕ) + 32*Δ*δ - 32*Δ*L^(3:ℕ) - 48*Δ*L^(2:ℕ) - 8*Δ*L + 4*Δ - 64*δ^(2:ℕ)*L^(3:ℕ) - 96*δ^(2:ℕ)*L^(2:ℕ) + 32*δ^(2:ℕ)*L + 32*δ^(2:ℕ) + 64*δ*L^(3:ℕ) + 96*δ*L^(2:ℕ) + 32*δ*L + 32*L^(3:ℕ) + 48*L^(2:ℕ) + 16*L)) = 0 := by
  have hQ : ((2*Δ - 1) * (2*L - 1) * (2*L + 1) * (2*L + 3) * (-Δ + L + 1) * (Δ + L)) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (ne_of_gt (by linarith)) (ne_of_gt (by linarith))) (ne_of_gt (by linarith))) (ne_of_gt (by linarith))) (ne_of_lt (by linarith))) (ne_of_gt (by linarith)))
  have h0 := mcBc2_p0_mul Δ L δ hL hΔ
  have h1 := mcBc1_p1_mul Δ L δ hL hΔ
  have h2 := mcBc1_m1_mul Δ L δ hL hΔ
  simp only [mcBcD2_p0, mcBcN2_p0, mcBcN2_p0_0, mcBcN2_p0_1, mcBcD1_p1, mcBcN1_p1, mcBcN1_p1_0, mcBcD1_m1, mcBcN1_m1, mcBcN1_m1_0] at *
  refine (mul_eq_zero.mp ?_).resolve_right hQ
  linear_combination (4*(2*Δ - 1)*(2*L - 1)*(2*L + 1)^(2:ℕ)*(2*L + 3)) * h0 + (8*(2*Δ - 1)*(L + 1)*(2*L - 1)^(2:ℕ)*(2*L + 1)*(2*L + 3)*(-Δ + L + 1)*(-2*Δ*δ + Δ - δ^(2:ℕ) + 2*δ*L + 2*δ + L)) * h1 + (-8*L*(Δ + L)*(2*Δ - 1)*(2*L - 1)*(2*L + 1)*(2*L + 3)^(2:ℕ)*(2*Δ*δ - Δ + δ^(2:ℕ) + 2*δ*L + L + 1)) * h2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem mcB2_p0_eq_closed {Δ : ℝ} {ℓ : ℕ} (hℓ : 4 ≤ ℓ) (hΔ : (ℓ : ℝ) + 1 < Δ) (δ : ℝ) :
    mcB2_p0 Δ ℓ δ = mcBc2_p0 Δ ℓ δ := by
  have hL : (4 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hW : (2 * (ℓ : ℝ) + ((-1 : ℤ) : ℝ)) * (2 * (ℓ : ℝ) + ((1 : ℤ) : ℝ)) * (2 * (ℓ : ℝ) + ((3 : ℤ) : ℝ)) ≠ 0 := (mul_ne_zero (mul_ne_zero (two_mul_add_odd_ne0 ℓ (-1) (by decide)) (two_mul_add_odd_ne0 ℓ (1) (by decide))) (two_mul_add_odd_ne0 ℓ (3) (by decide)))
  have hbr := mcBracketc3_p0 Δ ℓ δ hL hΔ
  have hd0 : (2*((ℓ : ℝ) + 1) + 1) ≠ 0 := by
    rw [show (2*((ℓ : ℝ) + 1) + 1) = (2 * ((ℓ : ℝ) + ((1 : ℤ) : ℝ)) + ((1 : ℤ) : ℝ)) by push_cast; ring]
    exact (two_mul_add_odd_ne ℓ (1) (1) (by decide))
  have e0 : mkap2_m1 (casimir3d Δ ℓ) (Δ + 1) ((ℓ : ℝ) + 1) δ * ((2 * (ℓ : ℝ) + ((-1 : ℤ) : ℝ)) * (2 * (ℓ : ℝ) + ((1 : ℤ) : ℝ)) * (2 * (ℓ : ℝ) + ((3 : ℤ) : ℝ))) = (-16*Δ*δ*(ℓ : ℝ) - 16*Δ*δ + 8*Δ*(ℓ : ℝ) + 8*Δ - 8*δ^(2:ℕ)*(ℓ : ℝ) - 8*δ^(2:ℕ) + 16*δ*(ℓ : ℝ)^(2:ℕ) + 32*δ*(ℓ : ℝ) + 16*δ + 8*(ℓ : ℝ)^(2:ℕ) + 8*(ℓ : ℝ)) * ((2*(ℓ : ℝ) - 1)*(2*(ℓ : ℝ) + 1)) := by
    unfold mkap2_m1 casimir3d
    rw [div_mul_eq_mul_div, div_eq_iff hd0]
    ring
  have hd1 : (2*((ℓ : ℝ) + -1) + 1) ≠ 0 := by
    rw [show (2*((ℓ : ℝ) + -1) + 1) = (2 * ((ℓ : ℝ) + ((-1 : ℤ) : ℝ)) + ((1 : ℤ) : ℝ)) by push_cast; ring]
    exact (two_mul_add_odd_ne ℓ (-1) (1) (by decide))
  have e1 : mkap2_p1 (casimir3d Δ ℓ) (Δ + 1) ((ℓ : ℝ) + -1) δ * ((2 * (ℓ : ℝ) + ((-1 : ℤ) : ℝ)) * (2 * (ℓ : ℝ) + ((1 : ℤ) : ℝ)) * (2 * (ℓ : ℝ) + ((3 : ℤ) : ℝ))) = (-16*Δ*δ*(ℓ : ℝ) + 8*Δ*(ℓ : ℝ) - 8*δ^(2:ℕ)*(ℓ : ℝ) - 16*δ*(ℓ : ℝ)^(2:ℕ) - 8*(ℓ : ℝ)^(2:ℕ) - 8*(ℓ : ℝ)) * ((2*(ℓ : ℝ) + 1)*(2*(ℓ : ℝ) + 3)) := by
    unfold mkap2_p1 casimir3d
    rw [div_mul_eq_mul_div, div_eq_iff hd1]
    ring
  have hd2 : (8*(ℓ : ℝ)^(3:ℕ) + 12*(ℓ : ℝ)^(2:ℕ) - 2*(ℓ : ℝ) - 3) ≠ 0 := by
    rw [show (8*(ℓ : ℝ)^(3:ℕ) + 12*(ℓ : ℝ)^(2:ℕ) - 2*(ℓ : ℝ) - 3) = (2 * ((ℓ : ℝ) + ((0 : ℤ) : ℝ)) + ((-1 : ℤ) : ℝ)) * (2 * ((ℓ : ℝ) + ((0 : ℤ) : ℝ)) + ((1 : ℤ) : ℝ)) * (2 * ((ℓ : ℝ) + ((0 : ℤ) : ℝ)) + ((3 : ℤ) : ℝ)) by push_cast; ring]
    exact (mul_ne_zero (mul_ne_zero (two_mul_add_odd_ne ℓ (0) (-1) (by decide)) (two_mul_add_odd_ne ℓ (0) (1) (by decide))) (two_mul_add_odd_ne ℓ (0) (3) (by decide)))
  have e2 : mkap3_p0 (casimir3d Δ ℓ) Δ (ℓ : ℝ) δ * ((2 * (ℓ : ℝ) + ((-1 : ℤ) : ℝ)) * (2 * (ℓ : ℝ) + ((1 : ℤ) : ℝ)) * (2 * (ℓ : ℝ) + ((3 : ℤ) : ℝ))) = (-128*Δ*δ*(ℓ : ℝ)^(3:ℕ) - 192*Δ*δ*(ℓ : ℝ)^(2:ℕ) + 32*Δ*δ - 32*Δ*(ℓ : ℝ)^(3:ℕ) - 48*Δ*(ℓ : ℝ)^(2:ℕ) - 8*Δ*(ℓ : ℝ) + 4*Δ - 64*δ^(2:ℕ)*(ℓ : ℝ)^(3:ℕ) - 96*δ^(2:ℕ)*(ℓ : ℝ)^(2:ℕ) + 32*δ^(2:ℕ)*(ℓ : ℝ) + 32*δ^(2:ℕ) + 64*δ*(ℓ : ℝ)^(3:ℕ) + 96*δ*(ℓ : ℝ)^(2:ℕ) + 32*δ*(ℓ : ℝ) + 32*(ℓ : ℝ)^(3:ℕ) + 48*(ℓ : ℝ)^(2:ℕ) + 16*(ℓ : ℝ)) := by
    unfold mkap3_p0 casimir3d
    rw [div_mul_eq_mul_div, div_eq_iff hd2]
    ring
  rw [mcB2_p0, mcB1_m1_eq_closed hℓ hΔ δ, mcB1_p1_eq_closed hℓ hΔ δ]
  rw [div_eq_iff (mkap1_p0_pos_2_p0 hℓ hΔ δ).ne']
  apply mul_right_cancel₀ hW
  unfold mkap1_p0
  unfold casimir3d at *
  linear_combination (-(mcBc1_p1 Δ ℓ δ)) * e0 + (-(mcBc1_m1 Δ ℓ δ)) * e1 + (-(1)) * e2 + (-1 : ℝ) * hbr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem mcBracketc3_m2 (Δ L δ : ℝ) (hL : 4 ≤ L) (hΔ : L + 1 < Δ) :
    mcBc2_m2 Δ L δ * ((8*Δ - 8*L) * ((2*L - 1)*(2*L + 1)*(2*L + 3))) +
      mcBc1_m1 Δ L δ * ((-16*Δ*δ*L + 16*Δ*δ + 8*Δ*L - 8*Δ - 8*δ^(2:ℕ)*L + 8*δ^(2:ℕ) + 16*δ*L^(2:ℕ) - 32*δ*L + 16*δ - 8*L^(2:ℕ) + 8) * ((2*L + 1)*(2*L + 3))) +
      1 * ((-64*Δ*δ*L^(3:ℕ) - 32*Δ*δ*L^(2:ℕ) + 96*Δ*δ*L - 32*Δ*L^(3:ℕ) - 16*Δ*L^(2:ℕ) + 48*Δ*L + 32*δ^(2:ℕ)*L^(3:ℕ) + 16*δ^(2:ℕ)*L^(2:ℕ) - 48*δ^(2:ℕ)*L + 64*δ*L^(4:ℕ) + 96*δ*L^(3:ℕ) - 64*δ*L^(2:ℕ) - 96*δ*L + 32*L^(4:ℕ) + 48*L^(3:ℕ) - 32*L^(2:ℕ) - 48*L)) = 0 := by
  have hQ : ((2*L - 1) * (2*L + 1) * (-Δ + L) * (-Δ + L + 1)) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (ne_of_gt (by linarith)) (ne_of_gt (by linarith))) (ne_of_lt (by linarith))) (ne_of_lt (by linarith)))
  have h0 := mcBc2_m2_mul Δ L δ hL hΔ
  have h1 := mcBc1_m1_mul Δ L δ hL hΔ
  simp only [mcBcD2_m2, mcBcN2_m2, mcBcN2_m2_0, mcBcD1_m1, mcBcN1_m1, mcBcN1_m1_0] at *
  refine (mul_eq_zero.mp ?_).resolve_right hQ
  linear_combination (-8*(-Δ + L)*(2*L - 1)*(2*L + 1)*(2*L + 3)) * h0 + (8*(-Δ + L)*(L - 1)*(2*L - 1)*(2*L + 1)*(2*L + 3)*(-2*Δ*δ + Δ - δ^(2:ℕ) + 2*δ*L - 2*δ - L - 1)) * h1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem mcB2_m2_eq_closed {Δ : ℝ} {ℓ : ℕ} (hℓ : 4 ≤ ℓ) (hΔ : (ℓ : ℝ) + 1 < Δ) (δ : ℝ) :
    mcB2_m2 Δ ℓ δ = mcBc2_m2 Δ ℓ δ := by
  have hL : (4 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hW : (2 * (ℓ : ℝ) + ((-1 : ℤ) : ℝ)) * (2 * (ℓ : ℝ) + ((1 : ℤ) : ℝ)) * (2 * (ℓ : ℝ) + ((3 : ℤ) : ℝ)) ≠ 0 := (mul_ne_zero (mul_ne_zero (two_mul_add_odd_ne0 ℓ (-1) (by decide)) (two_mul_add_odd_ne0 ℓ (1) (by decide))) (two_mul_add_odd_ne0 ℓ (3) (by decide)))
  have hbr := mcBracketc3_m2 Δ ℓ δ hL hΔ
  have hd0 : (2*((ℓ : ℝ) + -1) + 1) ≠ 0 := by
    rw [show (2*((ℓ : ℝ) + -1) + 1) = (2 * ((ℓ : ℝ) + ((-1 : ℤ) : ℝ)) + ((1 : ℤ) : ℝ)) by push_cast; ring]
    exact (two_mul_add_odd_ne ℓ (-1) (1) (by decide))
  have e0 : mkap2_m1 (casimir3d Δ ℓ) (Δ + 1) ((ℓ : ℝ) + -1) δ * ((2 * (ℓ : ℝ) + ((-1 : ℤ) : ℝ)) * (2 * (ℓ : ℝ) + ((1 : ℤ) : ℝ)) * (2 * (ℓ : ℝ) + ((3 : ℤ) : ℝ))) = (-16*Δ*δ*(ℓ : ℝ) + 16*Δ*δ + 8*Δ*(ℓ : ℝ) - 8*Δ - 8*δ^(2:ℕ)*(ℓ : ℝ) + 8*δ^(2:ℕ) + 16*δ*(ℓ : ℝ)^(2:ℕ) - 32*δ*(ℓ : ℝ) + 16*δ - 8*(ℓ : ℝ)^(2:ℕ) + 8) * ((2*(ℓ : ℝ) + 1)*(2*(ℓ : ℝ) + 3)) := by
    unfold mkap2_m1 casimir3d
    rw [div_mul_eq_mul_div, div_eq_iff hd0]
    ring
  have hd1 : (8*(ℓ : ℝ)^(3:ℕ) + 12*(ℓ : ℝ)^(2:ℕ) - 2*(ℓ : ℝ) - 3) ≠ 0 := by
    rw [show (8*(ℓ : ℝ)^(3:ℕ) + 12*(ℓ : ℝ)^(2:ℕ) - 2*(ℓ : ℝ) - 3) = (2 * ((ℓ : ℝ) + ((0 : ℤ) : ℝ)) + ((-1 : ℤ) : ℝ)) * (2 * ((ℓ : ℝ) + ((0 : ℤ) : ℝ)) + ((1 : ℤ) : ℝ)) * (2 * ((ℓ : ℝ) + ((0 : ℤ) : ℝ)) + ((3 : ℤ) : ℝ)) by push_cast; ring]
    exact (mul_ne_zero (mul_ne_zero (two_mul_add_odd_ne ℓ (0) (-1) (by decide)) (two_mul_add_odd_ne ℓ (0) (1) (by decide))) (two_mul_add_odd_ne ℓ (0) (3) (by decide)))
  have e1 : mkap3_m2 (casimir3d Δ ℓ) Δ (ℓ : ℝ) δ * ((2 * (ℓ : ℝ) + ((-1 : ℤ) : ℝ)) * (2 * (ℓ : ℝ) + ((1 : ℤ) : ℝ)) * (2 * (ℓ : ℝ) + ((3 : ℤ) : ℝ))) = (-64*Δ*δ*(ℓ : ℝ)^(3:ℕ) - 32*Δ*δ*(ℓ : ℝ)^(2:ℕ) + 96*Δ*δ*(ℓ : ℝ) - 32*Δ*(ℓ : ℝ)^(3:ℕ) - 16*Δ*(ℓ : ℝ)^(2:ℕ) + 48*Δ*(ℓ : ℝ) + 32*δ^(2:ℕ)*(ℓ : ℝ)^(3:ℕ) + 16*δ^(2:ℕ)*(ℓ : ℝ)^(2:ℕ) - 48*δ^(2:ℕ)*(ℓ : ℝ) + 64*δ*(ℓ : ℝ)^(4:ℕ) + 96*δ*(ℓ : ℝ)^(3:ℕ) - 64*δ*(ℓ : ℝ)^(2:ℕ) - 96*δ*(ℓ : ℝ) + 32*(ℓ : ℝ)^(4:ℕ) + 48*(ℓ : ℝ)^(3:ℕ) - 32*(ℓ : ℝ)^(2:ℕ) - 48*(ℓ : ℝ)) := by
    unfold mkap3_m2 casimir3d
    rw [div_mul_eq_mul_div, div_eq_iff hd1]
    ring
  rw [mcB2_m2, mcB1_m1_eq_closed hℓ hΔ δ]
  rw [div_eq_iff (mkap1_p0_pos_2_m2 hℓ hΔ δ).ne']
  apply mul_right_cancel₀ hW
  unfold mkap1_p0
  unfold casimir3d at *
  linear_combination (-(mcBc1_m1 Δ ℓ δ)) * e0 + (-(1)) * e1 + (-1 : ℝ) * hbr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem mcBracketc4_p3 (Δ L δ : ℝ) (hL : 4 ≤ L) (hΔ : L + 1 < Δ) :
    mcBc3_p3 Δ L δ * ((12*Δ + 12*L + 24) * ((2*L - 3)*(2*L - 1)*(2*L + 1)*(2*L + 3)*(2*L + 5))) +
      mcBc2_p2 Δ L δ * ((-16*Δ*δ*L - 48*Δ*δ + 16*Δ*L + 48*Δ - 8*δ^(2:ℕ)*L - 24*δ^(2:ℕ) - 16*δ*L^(2:ℕ) - 112*δ*L - 192*δ + 16*L^(2:ℕ) + 64*L + 48) * ((2*L - 3)*(2*L - 1)*(2*L + 1)*(2*L + 3))) +
      mcBc1_p1 Δ L δ * ((-64*Δ*δ*L^(3:ℕ) - 352*Δ*δ*L^(2:ℕ) - 544*Δ*δ*L - 192*Δ*δ - 64*Δ*L^(3:ℕ) - 352*Δ*L^(2:ℕ) - 544*Δ*L - 192*Δ + 32*δ^(2:ℕ)*L^(3:ℕ) + 176*δ^(2:ℕ)*L^(2:ℕ) + 272*δ^(2:ℕ)*L + 96*δ^(2:ℕ) - 64*δ*L^(4:ℕ) - 480*δ*L^(3:ℕ) - 1248*δ*L^(2:ℕ) - 1280*δ*L - 384*δ - 64*L^(4:ℕ) - 416*L^(3:ℕ) - 896*L^(2:ℕ) - 736*L - 192) * ((2*L - 3)*(2*L - 1))) +
      1 * ((-128*Δ*L^(5:ℕ) - 512*Δ*L^(4:ℕ) + 32*Δ*L^(3:ℕ) + 1472*Δ*L^(2:ℕ) + 480*Δ*L - 576*Δ - 128*L^(6:ℕ) - 512*L^(5:ℕ) + 32*L^(4:ℕ) + 1472*L^(3:ℕ) + 480*L^(2:ℕ) - 576*L)) = 0 := by
  have hQ : ((2*L + 1) * (2*L + 3) * (2*L + 5) * (Δ + L) * (Δ + L + 1) * (Δ + L + 2)) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (ne_of_gt (by linarith)) (ne_of_gt (by linarith))) (ne_of_gt (by linarith))) (ne_of_gt (by linarith))) (ne_of_gt (by linarith))) (ne_of_gt (by linarith)))
  have h0 := mcBc3_p3_mul Δ L δ hL hΔ
  have h1 := mcBc2_p2_mul Δ L δ hL hΔ
  have h2 := mcBc1_p1_mul Δ L δ hL hΔ
  simp only [mcBcD3_p3, mcBcN3_p3, mcBcN3_p3_0, mcBcN3_p3_1, mcBcN3_p3_2, mcBcD2_p2, mcBcN2_p2, mcBcN2_p2_0, mcBcD1_p1, mcBcN1_p1, mcBcN1_p1_0] at *
  refine (mul_eq_zero.mp ?_).resolve_right hQ
  linear_combination (12*(2*L - 3)*(2*L - 1)*(2*L + 1)*(2*L + 3)*(2*L + 5)*(Δ + L + 2)) * h0 + (-8*(L + 3)*(2*L - 3)*(2*L - 1)*(2*L + 1)*(2*L + 3)*(2*L + 5)*(Δ + L + 2)*(2*Δ*δ - 2*Δ + δ^(2:ℕ) + 2*δ*L + 8*δ - 2*L - 2)) * h1 + (-16*(L + 2)*(L + 3)*(2*L - 3)*(2*L - 1)*(2*L + 1)*(2*L + 3)*(2*L + 5)*(Δ + L + 1)*(Δ + L + 2)*(2*Δ*δ + 2*Δ - δ^(2:ℕ) + 2*δ*L + 4*δ + 2*L + 2)) * h2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem mcB3_p3_eq_closed {Δ : ℝ} {ℓ : ℕ} (hℓ : 4 ≤ ℓ) (hΔ : (ℓ : ℝ) + 1 < Δ) (δ : ℝ) :
    mcB3_p3 Δ ℓ δ = mcBc3_p3 Δ ℓ δ := by
  have hL : (4 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hW : (2 * (ℓ : ℝ) + ((-3 : ℤ) : ℝ)) * (2 * (ℓ : ℝ) + ((-1 : ℤ) : ℝ)) * (2 * (ℓ : ℝ) + ((1 : ℤ) : ℝ)) * (2 * (ℓ : ℝ) + ((3 : ℤ) : ℝ)) * (2 * (ℓ : ℝ) + ((5 : ℤ) : ℝ)) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (two_mul_add_odd_ne0 ℓ (-3) (by decide)) (two_mul_add_odd_ne0 ℓ (-1) (by decide))) (two_mul_add_odd_ne0 ℓ (1) (by decide))) (two_mul_add_odd_ne0 ℓ (3) (by decide))) (two_mul_add_odd_ne0 ℓ (5) (by decide)))
  have hbr := mcBracketc4_p3 Δ ℓ δ hL hΔ
  have hd0 : (2*((ℓ : ℝ) + 2) + 1) ≠ 0 := by
    rw [show (2*((ℓ : ℝ) + 2) + 1) = (2 * ((ℓ : ℝ) + ((2 : ℤ) : ℝ)) + ((1 : ℤ) : ℝ)) by push_cast; ring]
    exact (two_mul_add_odd_ne ℓ (2) (1) (by decide))
  have e0 : mkap2_p1 (casimir3d Δ ℓ) (Δ + 2) ((ℓ : ℝ) + 2) δ * ((2 * (ℓ : ℝ) + ((-3 : ℤ) : ℝ)) * (2 * (ℓ : ℝ) + ((-1 : ℤ) : ℝ)) * (2 * (ℓ : ℝ) + ((1 : ℤ) : ℝ)) * (2 * (ℓ : ℝ) + ((3 : ℤ) : ℝ)) * (2 * (ℓ : ℝ) + ((5 : ℤ) : ℝ))) = (-16*Δ*δ*(ℓ : ℝ) - 48*Δ*δ + 16*Δ*(ℓ : ℝ) + 48*Δ - 8*δ^(2:ℕ)*(ℓ : ℝ) - 24*δ^(2:ℕ) - 16*δ*(ℓ : ℝ)^(2:ℕ) - 112*δ*(ℓ : ℝ) - 192*δ + 16*(ℓ : ℝ)^(2:ℕ) + 64*(ℓ : ℝ) + 48) * ((2*(ℓ : ℝ) - 3)*(2*(ℓ : ℝ) - 1)*(2*(ℓ : ℝ) + 1)*(2*(ℓ : ℝ) + 3)) := by
    unfold mkap2_p1 casimir3d
    rw [div_mul_eq_mul_div, div_eq_iff hd0]
    ring
  have hd1 : (8*((ℓ : ℝ) + 1)^(3:ℕ) + 12*((ℓ : ℝ) + 1)^(2:ℕ) - 2*((ℓ : ℝ) + 1) - 3) ≠ 0 := by
    rw [show (8*((ℓ : ℝ) + 1)^(3:ℕ) + 12*((ℓ : ℝ) + 1)^(2:ℕ) - 2*((ℓ : ℝ) + 1) - 3) = (2 * ((ℓ : ℝ) + ((1 : ℤ) : ℝ)) + ((-1 : ℤ) : ℝ)) * (2 * ((ℓ : ℝ) + ((1 : ℤ) : ℝ)) + ((1 : ℤ) : ℝ)) * (2 * ((ℓ : ℝ) + ((1 : ℤ) : ℝ)) + ((3 : ℤ) : ℝ)) by push_cast; ring]
    exact (mul_ne_zero (mul_ne_zero (two_mul_add_odd_ne ℓ (1) (-1) (by decide)) (two_mul_add_odd_ne ℓ (1) (1) (by decide))) (two_mul_add_odd_ne ℓ (1) (3) (by decide)))
  have e1 : mkap3_p2 (casimir3d Δ ℓ) (Δ + 1) ((ℓ : ℝ) + 1) δ * ((2 * (ℓ : ℝ) + ((-3 : ℤ) : ℝ)) * (2 * (ℓ : ℝ) + ((-1 : ℤ) : ℝ)) * (2 * (ℓ : ℝ) + ((1 : ℤ) : ℝ)) * (2 * (ℓ : ℝ) + ((3 : ℤ) : ℝ)) * (2 * (ℓ : ℝ) + ((5 : ℤ) : ℝ))) = (-64*Δ*δ*(ℓ : ℝ)^(3:ℕ) - 352*Δ*δ*(ℓ : ℝ)^(2:ℕ) - 544*Δ*δ*(ℓ : ℝ) - 192*Δ*δ - 64*Δ*(ℓ : ℝ)^(3:ℕ) - 352*Δ*(ℓ : ℝ)^(2:ℕ) - 544*Δ*(ℓ : ℝ) - 192*Δ + 32*δ^(2:ℕ)*(ℓ : ℝ)^(3:ℕ) + 176*δ^(2:ℕ)*(ℓ : ℝ)^(2:ℕ) + 272*δ^(2:ℕ)*(ℓ : ℝ) + 96*δ^(2:ℕ) - 64*δ*(ℓ : ℝ)^(4:ℕ) - 480*δ*(ℓ : ℝ)^(3:ℕ) - 1248*δ*(ℓ : ℝ)^(2:ℕ) - 1280*δ*(ℓ : ℝ) - 384*δ - 64*(ℓ : ℝ)^(4:ℕ) - 416*(ℓ : ℝ)^(3:ℕ) - 896*(ℓ : ℝ)^(2:ℕ) - 736*(ℓ : ℝ) - 192) * ((2*(ℓ : ℝ) - 3)*(2*(ℓ : ℝ) - 1)) := by
    unfold mkap3_p2 casimir3d
    rw [div_mul_eq_mul_div, div_eq_iff hd1]
    ring
  have hd2 : (32*(ℓ : ℝ)^(5:ℕ) + 80*(ℓ : ℝ)^(4:ℕ) - 80*(ℓ : ℝ)^(3:ℕ) - 200*(ℓ : ℝ)^(2:ℕ) + 18*(ℓ : ℝ) + 45) ≠ 0 := by
    rw [show (32*(ℓ : ℝ)^(5:ℕ) + 80*(ℓ : ℝ)^(4:ℕ) - 80*(ℓ : ℝ)^(3:ℕ) - 200*(ℓ : ℝ)^(2:ℕ) + 18*(ℓ : ℝ) + 45) = (2 * ((ℓ : ℝ) + ((0 : ℤ) : ℝ)) + ((-3 : ℤ) : ℝ)) * (2 * ((ℓ : ℝ) + ((0 : ℤ) : ℝ)) + ((-1 : ℤ) : ℝ)) * (2 * ((ℓ : ℝ) + ((0 : ℤ) : ℝ)) + ((1 : ℤ) : ℝ)) * (2 * ((ℓ : ℝ) + ((0 : ℤ) : ℝ)) + ((3 : ℤ) : ℝ)) * (2 * ((ℓ : ℝ) + ((0 : ℤ) : ℝ)) + ((5 : ℤ) : ℝ)) by push_cast; ring]
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (two_mul_add_odd_ne ℓ (0) (-3) (by decide)) (two_mul_add_odd_ne ℓ (0) (-1) (by decide))) (two_mul_add_odd_ne ℓ (0) (1) (by decide))) (two_mul_add_odd_ne ℓ (0) (3) (by decide))) (two_mul_add_odd_ne ℓ (0) (5) (by decide)))
  have e2 : mkap4_p3 (casimir3d Δ ℓ) Δ (ℓ : ℝ) δ * ((2 * (ℓ : ℝ) + ((-3 : ℤ) : ℝ)) * (2 * (ℓ : ℝ) + ((-1 : ℤ) : ℝ)) * (2 * (ℓ : ℝ) + ((1 : ℤ) : ℝ)) * (2 * (ℓ : ℝ) + ((3 : ℤ) : ℝ)) * (2 * (ℓ : ℝ) + ((5 : ℤ) : ℝ))) = (-128*Δ*(ℓ : ℝ)^(5:ℕ) - 512*Δ*(ℓ : ℝ)^(4:ℕ) + 32*Δ*(ℓ : ℝ)^(3:ℕ) + 1472*Δ*(ℓ : ℝ)^(2:ℕ) + 480*Δ*(ℓ : ℝ) - 576*Δ - 128*(ℓ : ℝ)^(6:ℕ) - 512*(ℓ : ℝ)^(5:ℕ) + 32*(ℓ : ℝ)^(4:ℕ) + 1472*(ℓ : ℝ)^(3:ℕ) + 480*(ℓ : ℝ)^(2:ℕ) - 576*(ℓ : ℝ)) := by
    unfold mkap4_p3 casimir3d
    rw [div_mul_eq_mul_div, div_eq_iff hd2]
    ring
  rw [mcB3_p3, mcB1_p1_eq_closed hℓ hΔ δ, mcB2_p2_eq_closed hℓ hΔ δ]
  rw [div_eq_iff (mkap1_p0_pos_3_p3 hℓ hΔ δ).ne']
  apply mul_right_cancel₀ hW
  unfold mkap1_p0
  unfold casimir3d at *
  linear_combination (-(mcBc2_p2 Δ ℓ δ)) * e0 + (-(mcBc1_p1 Δ ℓ δ)) * e1 + (-(1)) * e2 + (-1 : ℝ) * hbr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem mcBracketc4_p1 (Δ L δ : ℝ) (hL : 4 ≤ L) (hΔ : L + 1 < Δ) :
    mcBc3_p1 Δ L δ * ((12*Δ + 4*L + 4) * ((2*L - 3)*(2*L - 1)*(2*L + 1)*(2*L + 3)*(2*L + 5))) +
      mcBc2_p2 Δ L δ * ((-16*Δ*δ*L - 32*Δ*δ + 16*Δ*L + 32*Δ - 8*δ^(2:ℕ)*L - 16*δ^(2:ℕ) + 16*δ*L^(2:ℕ) + 48*δ*L + 32*δ + 16*L^(2:ℕ) + 48*L + 32) * ((2*L - 3)*(2*L - 1)*(2*L + 1)*(2*L + 3))) +
      mcBc2_p0 Δ L δ * ((-16*Δ*δ*L - 16*Δ*δ + 16*Δ*L + 16*Δ - 8*δ^(2:ℕ)*L - 8*δ^(2:ℕ) - 16*δ*L^(2:ℕ) - 48*δ*L - 32*δ - 8*L - 8) * ((2*L - 3)*(2*L - 1)*(2*L + 3)*(2*L + 5))) +
      mcBc1_p1 Δ L δ * ((-128*Δ*δ*L^(3:ℕ) - 576*Δ*δ*L^(2:ℕ) - 768*Δ*δ*L - 288*Δ*δ - 32*Δ*L^(3:ℕ) - 144*Δ*L^(2:ℕ) - 216*Δ*L - 108*Δ - 64*δ^(2:ℕ)*L^(3:ℕ) - 288*δ^(2:ℕ)*L^(2:ℕ) - 352*δ^(2:ℕ)*L - 96*δ^(2:ℕ) - 64*δ*L^(3:ℕ) - 288*δ*L^(2:ℕ) - 352*δ*L - 96*δ - 16*L^(2:ℕ) - 16*L + 12) * ((2*L - 3)*(2*L - 1))) +
      mcBc1_m1 Δ L δ * ((-64*Δ*δ*L^(3:ℕ) + 32*Δ*δ*L^(2:ℕ) + 96*Δ*δ*L - 64*Δ*L^(3:ℕ) + 32*Δ*L^(2:ℕ) + 96*Δ*L + 32*δ^(2:ℕ)*L^(3:ℕ) - 16*δ^(2:ℕ)*L^(2:ℕ) - 48*δ^(2:ℕ)*L - 64*δ*L^(4:ℕ) + 32*δ*L^(3:ℕ) + 96*δ*L^(2:ℕ) + 32*L^(3:ℕ) - 16*L^(2:ℕ) - 48*L) * ((2*L + 3)*(2*L + 5))) +
      1 * ((256*Δ*δ*L^(5:ℕ) + 768*Δ*δ*L^(4:ℕ) - 384*Δ*δ*L^(3:ℕ) - 2048*Δ*δ*L^(2:ℕ) - 432*Δ*δ*L + 720*Δ*δ - 256*Δ*L^(5:ℕ) - 768*Δ*L^(4:ℕ) + 288*Δ*L^(3:ℕ) + 1952*Δ*L^(2:ℕ) + 648*Δ*L - 504*Δ + 384*δ^(2:ℕ)*L^(5:ℕ) + 1152*δ^(2:ℕ)*L^(4:ℕ) - 576*δ^(2:ℕ)*L^(3:ℕ) - 3072*δ^(2:ℕ)*L^(2:ℕ) - 648*δ^(2:ℕ)*L + 1080*δ^(2:ℕ) - 256*δ*L^(6:ℕ) - 768*δ*L^(5:ℕ) + 384*δ*L^(4:ℕ) + 2048*δ*L^(3:ℕ) + 432*δ*L^(2:ℕ) - 720*δ*L - 128*L^(6:ℕ) - 256*L^(5:ℕ) + 544*L^(4:ℕ) + 960*L^(3:ℕ) - 576*L^(2:ℕ) - 864*L)) = 0 := by
  have hQ : ((2*Δ - 1) * (2*L - 1) * (2*L + 1) * (2*L + 3) * (2*L + 5) * (-Δ + L + 1) * (Δ + L) * (Δ + L + 1)) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (ne_of_gt (by linarith)) (ne_of_gt (by linarith))) (ne_of_gt (by linarith))) (ne_of_gt (by linarith))) (ne_of_gt (by linarith))) (ne_of_lt (by linarith))) (ne_of_gt (by linarith))) (ne_of_gt (by linarith)))
  have h0 := mcBc3_p1_mul Δ L δ hL hΔ
  have h1 := mcBc2_p2_mul Δ L δ hL hΔ
  have h2 := mcBc2_p0_mul Δ L δ hL hΔ
  have h3 := mcBc1_p1_mul Δ L δ hL hΔ
  have h4 := mcBc1_m1_mul Δ L δ hL hΔ
  simp only [mcBcD3_p1, mcBcN3_p1, mcBcN3_p1_0, mcBcN3_p1_1, mcBcN3_p1_2, mcBcD2_p2, mcBcN2_p2, mcBcN2_p2_0, mcBcD2_p0, mcBcN2_p0, mcBcN2_p0_0, mcBcN2_p0_1, mcBcD1_p1, mcBcN1_p1, mcBcN1_p1_0, mcBcD1_m1, mcBcN1_m1, mcBcN1_m1_0] at *
  refine (mul_eq_zero.mp ?_).resolve_right hQ
  linear_combination (4*(2*L - 3)*(2*L - 1)*(2*L + 1)*(2*L + 3)^(2:ℕ)*(2*L + 5)*(3*Δ + L + 1)) * h0 + (8*(2*Δ - 1)*(L + 2)*(2*L - 3)*(2*L - 1)^(2:ℕ)*(2*L + 1)*(2*L + 3)*(2*L + 5)*(-Δ + L + 1)*(-2*Δ*δ + 2*Δ - δ^(2:ℕ) + 2*δ*L + 2*δ + 2*L + 2)) * h1 + (-8*(L + 1)*(2*L - 3)*(2*L - 1)*(2*L + 1)*(2*L + 3)*(2*L + 5)^(2:ℕ)*(Δ + L + 1)*(2*Δ*δ - 2*Δ + δ^(2:ℕ) + 2*δ*L + 4*δ + 1)) * h2 + (-4*(2*Δ - 1)*(2*L - 3)*(2*L - 1)^(2:ℕ)*(2*L + 3)^(2:ℕ)*(2*L + 5)*(-Δ + L + 1)*(Δ + L + 1)*(16*Δ*δ*L^(2:ℕ) + 48*Δ*δ*L + 24*Δ*δ + 4*Δ*L^(2:ℕ) + 12*Δ*L + 9*Δ + 8*δ^(2:ℕ)*L^(2:ℕ) + 24*δ^(2:ℕ)*L + 8*δ^(2:ℕ) + 8*δ*L^(2:ℕ) + 24*δ*L + 8*δ + 2*L - 1)) * h3 + (-16*L*(Δ + L)*(2*Δ - 1)*(L + 1)*(2*L - 3)*(2*L - 1)*(2*L + 3)^(2:ℕ)*(2*L + 5)^(2:ℕ)*(Δ + L + 1)*(2*Δ*δ + 2*Δ - δ^(2:ℕ) + 2*δ*L - 1)) * h4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem mcB3_p1_eq_closed {Δ : ℝ} {ℓ : ℕ} (hℓ : 4 ≤ ℓ) (hΔ : (ℓ : ℝ) + 1 < Δ) (δ : ℝ) :
    mcB3_p1 Δ ℓ δ = mcBc3_p1 Δ ℓ δ := by
  have hL : (4 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hW : (2 * (ℓ : ℝ) + ((-3 : ℤ) : ℝ)) * (2 * (ℓ : ℝ) + ((-1 : ℤ) : ℝ)) * (2 * (ℓ : ℝ) + ((1 : ℤ) : ℝ)) * (2 * (ℓ : ℝ) + ((3 : ℤ) : ℝ)) * (2 * (ℓ : ℝ) + ((5 : ℤ) : ℝ)) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (two_mul_add_odd_ne0 ℓ (-3) (by decide)) (two_mul_add_odd_ne0 ℓ (-1) (by decide))) (two_mul_add_odd_ne0 ℓ (1) (by decide))) (two_mul_add_odd_ne0 ℓ (3) (by decide))) (two_mul_add_odd_ne0 ℓ (5) (by decide)))
  have hbr := mcBracketc4_p1 Δ ℓ δ hL hΔ
  have hd0 : (2*((ℓ : ℝ) + 2) + 1) ≠ 0 := by
    rw [show (2*((ℓ : ℝ) + 2) + 1) = (2 * ((ℓ : ℝ) + ((2 : ℤ) : ℝ)) + ((1 : ℤ) : ℝ)) by push_cast; ring]
    exact (two_mul_add_odd_ne ℓ (2) (1) (by decide))
  have e0 : mkap2_m1 (casimir3d Δ ℓ) (Δ + 2) ((ℓ : ℝ) + 2) δ * ((2 * (ℓ : ℝ) + ((-3 : ℤ) : ℝ)) * (2 * (ℓ : ℝ) + ((-1 : ℤ) : ℝ)) * (2 * (ℓ : ℝ) + ((1 : ℤ) : ℝ)) * (2 * (ℓ : ℝ) + ((3 : ℤ) : ℝ)) * (2 * (ℓ : ℝ) + ((5 : ℤ) : ℝ))) = (-16*Δ*δ*(ℓ : ℝ) - 32*Δ*δ + 16*Δ*(ℓ : ℝ) + 32*Δ - 8*δ^(2:ℕ)*(ℓ : ℝ) - 16*δ^(2:ℕ) + 16*δ*(ℓ : ℝ)^(2:ℕ) + 48*δ*(ℓ : ℝ) + 32*δ + 16*(ℓ : ℝ)^(2:ℕ) + 48*(ℓ : ℝ) + 32) * ((2*(ℓ : ℝ) - 3)*(2*(ℓ : ℝ) - 1)*(2*(ℓ : ℝ) + 1)*(2*(ℓ : ℝ) + 3)) := by
    unfold mkap2_m1 casimir3d
    rw [div_mul_eq_mul_div, div_eq_iff hd0]
    ring
  have hd1 : (2*(ℓ : ℝ) + 1) ≠ 0 := by
    rw [show (2*(ℓ : ℝ) + 1) = (2 * ((ℓ : ℝ) + ((0 : ℤ) : ℝ)) + ((1 : ℤ) : ℝ)) by push_cast; ring]
    exact (two_mul_add_odd_ne ℓ (0) (1) (by decide))
  have e1 : mkap2_p1 (casimir3d Δ ℓ) (Δ + 2) (ℓ : ℝ) δ * ((2 * (ℓ : ℝ) + ((-3 : ℤ) : ℝ)) * (2 * (ℓ : ℝ) + ((-1 : ℤ) : ℝ)) * (2 * (ℓ : ℝ) + ((1 : ℤ) : ℝ)) * (2 * (ℓ : ℝ) + ((3 : ℤ) : ℝ)) * (2 * (ℓ : ℝ) + ((5 : ℤ) : ℝ))) = (-16*Δ*δ*(ℓ : ℝ) - 16*Δ*δ + 16*Δ*(ℓ : ℝ) + 16*Δ - 8*δ^(2:ℕ)*(ℓ : ℝ) - 8*δ^(2:ℕ) - 16*δ*(ℓ : ℝ)^(2:ℕ) - 48*δ*(ℓ : ℝ) - 32*δ - 8*(ℓ : ℝ) - 8) * ((2*(ℓ : ℝ) - 3)*(2*(ℓ : ℝ) - 1)*(2*(ℓ : ℝ) + 3)*(2*(ℓ : ℝ) + 5)) := by
    unfold mkap2_p1 casimir3d
    rw [div_mul_eq_mul_div, div_eq_iff hd1]
    ring
  have hd2 : (8*((ℓ : ℝ) + 1)^(3:ℕ) + 12*((ℓ : ℝ) + 1)^(2:ℕ) - 2*((ℓ : ℝ) + 1) - 3) ≠ 0 := by
    rw [show (8*((ℓ : ℝ) + 1)^(3:ℕ) + 12*((ℓ : ℝ) + 1)^(2:ℕ) - 2*((ℓ : ℝ) + 1) - 3) = (2 * ((ℓ : ℝ) + ((1 : ℤ) : ℝ)) + ((-1 : ℤ) : ℝ)) * (2 * ((ℓ : ℝ) + ((1 : ℤ) : ℝ)) + ((1 : ℤ) : ℝ)) * (2 * ((ℓ : ℝ) + ((1 : ℤ) : ℝ)) + ((3 : ℤ) : ℝ)) by push_cast; ring]
    exact (mul_ne_zero (mul_ne_zero (two_mul_add_odd_ne ℓ (1) (-1) (by decide)) (two_mul_add_odd_ne ℓ (1) (1) (by decide))) (two_mul_add_odd_ne ℓ (1) (3) (by decide)))
  have e2 : mkap3_p0 (casimir3d Δ ℓ) (Δ + 1) ((ℓ : ℝ) + 1) δ * ((2 * (ℓ : ℝ) + ((-3 : ℤ) : ℝ)) * (2 * (ℓ : ℝ) + ((-1 : ℤ) : ℝ)) * (2 * (ℓ : ℝ) + ((1 : ℤ) : ℝ)) * (2 * (ℓ : ℝ) + ((3 : ℤ) : ℝ)) * (2 * (ℓ : ℝ) + ((5 : ℤ) : ℝ))) = (-128*Δ*δ*(ℓ : ℝ)^(3:ℕ) - 576*Δ*δ*(ℓ : ℝ)^(2:ℕ) - 768*Δ*δ*(ℓ : ℝ) - 288*Δ*δ - 32*Δ*(ℓ : ℝ)^(3:ℕ) - 144*Δ*(ℓ : ℝ)^(2:ℕ) - 216*Δ*(ℓ : ℝ) - 108*Δ - 64*δ^(2:ℕ)*(ℓ : ℝ)^(3:ℕ) - 288*δ^(2:ℕ)*(ℓ : ℝ)^(2:ℕ) - 352*δ^(2:ℕ)*(ℓ : ℝ) - 96*δ^(2:ℕ) - 64*δ*(ℓ : ℝ)^(3:ℕ) - 288*δ*(ℓ : ℝ)^(2:ℕ) - 352*δ*(ℓ : ℝ) - 96*δ - 16*(ℓ : ℝ)^(2:ℕ) - 16*(ℓ : ℝ) + 12) * ((2*(ℓ : ℝ) - 3)*(2*(ℓ : ℝ) - 1)) := by
    unfold mkap3_p0 casimir3d
    rw [div_mul_eq_mul_div, div_eq_iff hd2]
    ring
  have hd3 : (8*((ℓ : ℝ) + -1)^(3:ℕ) + 12*((ℓ : ℝ) + -1)^(2:ℕ) - 2*((ℓ : ℝ) + -1) - 3) ≠ 0 := by
    rw [show (8*((ℓ : ℝ) + -1)^(3:ℕ) + 12*((ℓ : ℝ) + -1)^(2:ℕ) - 2*((ℓ : ℝ) + -1) - 3) = (2 * ((ℓ : ℝ) + ((-1 : ℤ) : ℝ)) + ((-1 : ℤ) : ℝ)) * (2 * ((ℓ : ℝ) + ((-1 : ℤ) : ℝ)) + ((1 : ℤ) : ℝ)) * (2 * ((ℓ : ℝ) + ((-1 : ℤ) : ℝ)) + ((3 : ℤ) : ℝ)) by push_cast; ring]
    exact (mul_ne_zero (mul_ne_zero (two_mul_add_odd_ne ℓ (-1) (-1) (by decide)) (two_mul_add_odd_ne ℓ (-1) (1) (by decide))) (two_mul_add_odd_ne ℓ (-1) (3) (by decide)))
  have e3 : mkap3_p2 (casimir3d Δ ℓ) (Δ + 1) ((ℓ : ℝ) + -1) δ * ((2 * (ℓ : ℝ) + ((-3 : ℤ) : ℝ)) * (2 * (ℓ : ℝ) + ((-1 : ℤ) : ℝ)) * (2 * (ℓ : ℝ) + ((1 : ℤ) : ℝ)) * (2 * (ℓ : ℝ) + ((3 : ℤ) : ℝ)) * (2 * (ℓ : ℝ) + ((5 : ℤ) : ℝ))) = (-64*Δ*δ*(ℓ : ℝ)^(3:ℕ) + 32*Δ*δ*(ℓ : ℝ)^(2:ℕ) + 96*Δ*δ*(ℓ : ℝ) - 64*Δ*(ℓ : ℝ)^(3:ℕ) + 32*Δ*(ℓ : ℝ)^(2:ℕ) + 96*Δ*(ℓ : ℝ) + 32*δ^(2:ℕ)*(ℓ : ℝ)^(3:ℕ) - 16*δ^(2:ℕ)*(ℓ : ℝ)^(2:ℕ) - 48*δ^(2:ℕ)*(ℓ : ℝ) - 64*δ*(ℓ : ℝ)^(4:ℕ) + 32*δ*(ℓ : ℝ)^(3:ℕ) + 96*δ*(ℓ : ℝ)^(2:ℕ) + 32*(ℓ : ℝ)^(3:ℕ) - 16*(ℓ : ℝ)^(2:ℕ) - 48*(ℓ : ℝ)) * ((2*(ℓ : ℝ) + 3)*(2*(ℓ : ℝ) + 5)) := by
    unfold mkap3_p2 casimir3d
    rw [div_mul_eq_mul_div, div_eq_iff hd3]
    ring
  have hd4 : (32*(ℓ : ℝ)^(5:ℕ) + 80*(ℓ : ℝ)^(4:ℕ) - 80*(ℓ : ℝ)^(3:ℕ) - 200*(ℓ : ℝ)^(2:ℕ) + 18*(ℓ : ℝ) + 45) ≠ 0 := by
    rw [show (32*(ℓ : ℝ)^(5:ℕ) + 80*(ℓ : ℝ)^(4:ℕ) - 80*(ℓ : ℝ)^(3:ℕ) - 200*(ℓ : ℝ)^(2:ℕ) + 18*(ℓ : ℝ) + 45) = (2 * ((ℓ : ℝ) + ((0 : ℤ) : ℝ)) + ((-3 : ℤ) : ℝ)) * (2 * ((ℓ : ℝ) + ((0 : ℤ) : ℝ)) + ((-1 : ℤ) : ℝ)) * (2 * ((ℓ : ℝ) + ((0 : ℤ) : ℝ)) + ((1 : ℤ) : ℝ)) * (2 * ((ℓ : ℝ) + ((0 : ℤ) : ℝ)) + ((3 : ℤ) : ℝ)) * (2 * ((ℓ : ℝ) + ((0 : ℤ) : ℝ)) + ((5 : ℤ) : ℝ)) by push_cast; ring]
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (two_mul_add_odd_ne ℓ (0) (-3) (by decide)) (two_mul_add_odd_ne ℓ (0) (-1) (by decide))) (two_mul_add_odd_ne ℓ (0) (1) (by decide))) (two_mul_add_odd_ne ℓ (0) (3) (by decide))) (two_mul_add_odd_ne ℓ (0) (5) (by decide)))
  have e4 : mkap4_p1 (casimir3d Δ ℓ) Δ (ℓ : ℝ) δ * ((2 * (ℓ : ℝ) + ((-3 : ℤ) : ℝ)) * (2 * (ℓ : ℝ) + ((-1 : ℤ) : ℝ)) * (2 * (ℓ : ℝ) + ((1 : ℤ) : ℝ)) * (2 * (ℓ : ℝ) + ((3 : ℤ) : ℝ)) * (2 * (ℓ : ℝ) + ((5 : ℤ) : ℝ))) = (256*Δ*δ*(ℓ : ℝ)^(5:ℕ) + 768*Δ*δ*(ℓ : ℝ)^(4:ℕ) - 384*Δ*δ*(ℓ : ℝ)^(3:ℕ) - 2048*Δ*δ*(ℓ : ℝ)^(2:ℕ) - 432*Δ*δ*(ℓ : ℝ) + 720*Δ*δ - 256*Δ*(ℓ : ℝ)^(5:ℕ) - 768*Δ*(ℓ : ℝ)^(4:ℕ) + 288*Δ*(ℓ : ℝ)^(3:ℕ) + 1952*Δ*(ℓ : ℝ)^(2:ℕ) + 648*Δ*(ℓ : ℝ) - 504*Δ + 384*δ^(2:ℕ)*(ℓ : ℝ)^(5:ℕ) + 1152*δ^(2:ℕ)*(ℓ : ℝ)^(4:ℕ) - 576*δ^(2:ℕ)*(ℓ : ℝ)^(3:ℕ) - 3072*δ^(2:ℕ)*(ℓ : ℝ)^(2:ℕ) - 648*δ^(2:ℕ)*(ℓ : ℝ) + 1080*δ^(2:ℕ) - 256*δ*(ℓ : ℝ)^(6:ℕ) - 768*δ*(ℓ : ℝ)^(5:ℕ) + 384*δ*(ℓ : ℝ)^(4:ℕ) + 2048*δ*(ℓ : ℝ)^(3:ℕ) + 432*δ*(ℓ : ℝ)^(2:ℕ) - 720*δ*(ℓ : ℝ) - 128*(ℓ : ℝ)^(6:ℕ) - 256*(ℓ : ℝ)^(5:ℕ) + 544*(ℓ : ℝ)^(4:ℕ) + 960*(ℓ : ℝ)^(3:ℕ) - 576*(ℓ : ℝ)^(2:ℕ) - 864*(ℓ : ℝ)) := by
    unfold mkap4_p1 casimir3d
    rw [div_mul_eq_mul_div, div_eq_iff hd4]
    ring
  rw [mcB3_p1, mcB1_m1_eq_closed hℓ hΔ δ, mcB1_p1_eq_closed hℓ hΔ δ, mcB2_p0_eq_closed hℓ hΔ δ, mcB2_p2_eq_closed hℓ hΔ δ]
  rw [div_eq_iff (mkap1_p0_pos_3_p1 hℓ hΔ δ).ne']
  apply mul_right_cancel₀ hW
  unfold mkap1_p0
  unfold casimir3d at *
  linear_combination (-(mcBc2_p2 Δ ℓ δ)) * e0 + (-(mcBc2_p0 Δ ℓ δ)) * e1 + (-(mcBc1_p1 Δ ℓ δ)) * e2 + (-(mcBc1_m1 Δ ℓ δ)) * e3 + (-(1)) * e4 + (-1 : ℝ) * hbr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem mcBracketc4_m1 (Δ L δ : ℝ) (hL : 4 ≤ L) (hΔ : L + 1 < Δ) :
    mcBc3_m1 Δ L δ * ((12*Δ - 4*L) * ((2*L - 3)*(2*L - 1)*(2*L + 1)*(2*L + 3)*(2*L + 5))) +
      mcBc2_p0 Δ L δ * ((-16*Δ*δ*L + 16*Δ*L - 8*δ^(2:ℕ)*L + 16*δ*L^(2:ℕ) - 16*δ*L - 8*L) * ((2*L - 3)*(2*L - 1)*(2*L + 3)*(2*L + 5))) +
      mcBc2_m2 Δ L δ * ((-16*Δ*δ*L + 16*Δ*δ + 16*Δ*L - 16*Δ - 8*δ^(2:ℕ)*L + 8*δ^(2:ℕ) - 16*δ*L^(2:ℕ) + 16*δ*L - 16*L^(2:ℕ) + 16*L) * ((2*L - 1)*(2*L + 1)*(2*L + 3)*(2*L + 5))) +
      mcBc1_p1 Δ L δ * ((-64*Δ*δ*L^(3:ℕ) - 224*Δ*δ*L^(2:ℕ) - 160*Δ*δ*L - 64*Δ*L^(3:ℕ) - 224*Δ*L^(2:ℕ) - 160*Δ*L + 32*δ^(2:ℕ)*L^(3:ℕ) + 112*δ^(2:ℕ)*L^(2:ℕ) + 80*δ^(2:ℕ)*L + 64*δ*L^(4:ℕ) + 288*δ*L^(3:ℕ) + 384*δ*L^(2:ℕ) + 160*δ*L + 32*L^(3:ℕ) + 112*L^(2:ℕ) + 80*L) * ((2*L - 3)*(2*L - 1))) +
      mcBc1_m1 Δ L δ * ((-128*Δ*δ*L^(3:ℕ) + 192*Δ*δ*L^(2:ℕ) - 32*Δ*δ - 32*Δ*L^(3:ℕ) + 48*Δ*L^(2:ℕ) - 24*Δ*L + 4*Δ - 64*δ^(2:ℕ)*L^(3:ℕ) + 96*δ^(2:ℕ)*L^(2:ℕ) + 32*δ^(2:ℕ)*L - 32*δ^(2:ℕ) - 64*δ*L^(3:ℕ) + 96*δ*L^(2:ℕ) + 32*δ*L - 32*δ + 16*L^(2:ℕ) + 16*L - 12) * ((2*L + 3)*(2*L + 5))) +
      1 * ((256*Δ*δ*L^(5:ℕ) + 512*Δ*δ*L^(4:ℕ) - 896*Δ*δ*L^(3:ℕ) - 1152*Δ*δ*L^(2:ℕ) + 720*Δ*δ*L - 256*Δ*L^(5:ℕ) - 512*Δ*L^(4:ℕ) + 800*Δ*L^(3:ℕ) + 960*Δ*L^(2:ℕ) - 600*Δ*L + 384*δ^(2:ℕ)*L^(5:ℕ) + 768*δ^(2:ℕ)*L^(4:ℕ) - 1344*δ^(2:ℕ)*L^(3:ℕ) - 1728*δ^(2:ℕ)*L^(2:ℕ) + 1080*δ^(2:ℕ)*L + 256*δ*L^(6:ℕ) + 768*δ*L^(5:ℕ) - 384*δ*L^(4:ℕ) - 2048*δ*L^(3:ℕ) - 432*δ*L^(2:ℕ) + 720*δ*L + 128*L^(6:ℕ) + 512*L^(5:ℕ) + 96*L^(4:ℕ) - 1216*L^(3:ℕ) - 448*L^(2:ℕ) + 480*L)) = 0 := by
  have hQ : ((2*L - 3) * (2*Δ - 1) * (2*L - 1) * (2*L + 1) * (2*L + 3) * (-Δ + L) * (-Δ + L + 1) * (Δ + L)) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (ne_of_gt (by linarith)) (ne_of_gt (by linarith))) (ne_of_gt (by linarith))) (ne_of_gt (by linarith))) (ne_of_gt (by linarith))) (ne_of_lt (by linarith))) (ne_of_lt (by linarith))) (ne_of_gt (by linarith)))
  have h0 := mcBc3_m1_mul Δ L δ hL hΔ
  have h1 := mcBc2_p0_mul Δ L δ hL hΔ
  have h2 := mcBc2_m2_mul Δ L δ hL hΔ
  have h3 := mcBc1_p1_mul Δ L δ hL hΔ
  have h4 := mcBc1_m1_mul Δ L δ hL hΔ
  simp only [mcBcD3_m1, mcBcN3_m1, mcBcN3_m1_0, mcBcN3_m1_1, mcBcN3_m1_2, mcBcD2_p0, mcBcN2_p0, mcBcN2_p0_0, mcBcN2_p0_1, mcBcD2_m2, mcBcN2_m2, mcBcN2_m2_0, mcBcD1_p1, mcBcN1_p1, mcBcN1_p1_0, mcBcD1_m1, mcBcN1_m1, mcBcN1_m1_0] at *
  refine (mul_eq_zero.mp ?_).resolve_right hQ
  linear_combination (-4*(-3*Δ + L)*(2*L - 3)*(2*L - 1)^(2:ℕ)*(2*L + 1)*(2*L + 3)*(2*L + 5)) * h0 + (8*L*(-Δ + L)*(2*L - 3)^(2:ℕ)*(2*L - 1)*(2*L + 1)*(2*L + 3)*(2*L + 5)*(-2*Δ*δ + 2*Δ - δ^(2:ℕ) + 2*δ*L - 2*δ - 1)) * h1 + (-8*(Δ + L)*(2*Δ - 1)*(L - 1)*(2*L - 3)*(2*L - 1)*(2*L + 1)*(2*L + 3)^(2:ℕ)*(2*L + 5)*(2*Δ*δ - 2*Δ + δ^(2:ℕ) + 2*δ*L + 2*L)) * h2 + (16*L*(-Δ + L)*(2*Δ - 1)*(L + 1)*(2*L - 3)^(2:ℕ)*(2*L - 1)^(2:ℕ)*(2*L + 3)*(2*L + 5)*(-Δ + L + 1)*(-2*Δ*δ - 2*Δ + δ^(2:ℕ) + 2*δ*L + 2*δ + 1)) * h3 + (-4*(-Δ + L)*(Δ + L)*(2*Δ - 1)*(2*L - 3)*(2*L - 1)^(2:ℕ)*(2*L + 3)^(2:ℕ)*(2*L + 5)*(16*Δ*δ*L^(2:ℕ) - 16*Δ*δ*L - 8*Δ*δ + 4*Δ*L^(2:ℕ) - 4*Δ*L + Δ + 8*δ^(2:ℕ)*L^(2:ℕ) - 8*δ^(2:ℕ)*L - 8*δ^(2:ℕ) + 8*δ*L^(2:ℕ) - 8*δ*L - 8*δ - 2*L - 3)) * h4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem mcB3_m1_eq_closed {Δ : ℝ} {ℓ : ℕ} (hℓ : 4 ≤ ℓ) (hΔ : (ℓ : ℝ) + 1 < Δ) (δ : ℝ) :
    mcB3_m1 Δ ℓ δ = mcBc3_m1 Δ ℓ δ := by
  have hL : (4 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hW : (2 * (ℓ : ℝ) + ((-3 : ℤ) : ℝ)) * (2 * (ℓ : ℝ) + ((-1 : ℤ) : ℝ)) * (2 * (ℓ : ℝ) + ((1 : ℤ) : ℝ)) * (2 * (ℓ : ℝ) + ((3 : ℤ) : ℝ)) * (2 * (ℓ : ℝ) + ((5 : ℤ) : ℝ)) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (two_mul_add_odd_ne0 ℓ (-3) (by decide)) (two_mul_add_odd_ne0 ℓ (-1) (by decide))) (two_mul_add_odd_ne0 ℓ (1) (by decide))) (two_mul_add_odd_ne0 ℓ (3) (by decide))) (two_mul_add_odd_ne0 ℓ (5) (by decide)))
  have hbr := mcBracketc4_m1 Δ ℓ δ hL hΔ
  have hd0 : (2*(ℓ : ℝ) + 1) ≠ 0 := by
    rw [show (2*(ℓ : ℝ) + 1) = (2 * ((ℓ : ℝ) + ((0 : ℤ) : ℝ)) + ((1 : ℤ) : ℝ)) by push_cast; ring]
    exact (two_mul_add_odd_ne ℓ (0) (1) (by decide))
  have e0 : mkap2_m1 (casimir3d Δ ℓ) (Δ + 2) (ℓ : ℝ) δ * ((2 * (ℓ : ℝ) + ((-3 : ℤ) : ℝ)) * (2 * (ℓ : ℝ) + ((-1 : ℤ) : ℝ)) * (2 * (ℓ : ℝ) + ((1 : ℤ) : ℝ)) * (2 * (ℓ : ℝ) + ((3 : ℤ) : ℝ)) * (2 * (ℓ : ℝ) + ((5 : ℤ) : ℝ))) = (-16*Δ*δ*(ℓ : ℝ) + 16*Δ*(ℓ : ℝ) - 8*δ^(2:ℕ)*(ℓ : ℝ) + 16*δ*(ℓ : ℝ)^(2:ℕ) - 16*δ*(ℓ : ℝ) - 8*(ℓ : ℝ)) * ((2*(ℓ : ℝ) - 3)*(2*(ℓ : ℝ) - 1)*(2*(ℓ : ℝ) + 3)*(2*(ℓ : ℝ) + 5)) := by
    unfold mkap2_m1 casimir3d
    rw [div_mul_eq_mul_div, div_eq_iff hd0]
    ring
  have hd1 : (2*((ℓ : ℝ) + -2) + 1) ≠ 0 := by
    rw [show (2*((ℓ : ℝ) + -2) + 1) = (2 * ((ℓ : ℝ) + ((-2 : ℤ) : ℝ)) + ((1 : ℤ) : ℝ)) by push_cast; ring]
    exact (two_mul_add_odd_ne ℓ (-2) (1) (by decide))
  have e1 : mkap2_p1 (casimir3d Δ ℓ) (Δ + 2) ((ℓ : ℝ) + -2) δ * ((2 * (ℓ : ℝ) + ((-3 : ℤ) : ℝ)) * (2 * (ℓ : ℝ) + ((-1 : ℤ) : ℝ)) * (2 * (ℓ : ℝ) + ((1 : ℤ) : ℝ)) * (2 * (ℓ : ℝ) + ((3 : ℤ) : ℝ)) * (2 * (ℓ : ℝ) + ((5 : ℤ) : ℝ))) = (-16*Δ*δ*(ℓ : ℝ) + 16*Δ*δ + 16*Δ*(ℓ : ℝ) - 16*Δ - 8*δ^(2:ℕ)*(ℓ : ℝ) + 8*δ^(2:ℕ) - 16*δ*(ℓ : ℝ)^(2:ℕ) + 16*δ*(ℓ : ℝ) - 16*(ℓ : ℝ)^(2:ℕ) + 16*(ℓ : ℝ)) * ((2*(ℓ : ℝ) - 1)*(2*(ℓ : ℝ) + 1)*(2*(ℓ : ℝ) + 3)*(2*(ℓ : ℝ) + 5)) := by
    unfold mkap2_p1 casimir3d
    rw [div_mul_eq_mul_div, div_eq_iff hd1]
    ring
  have hd2 : (8*((ℓ : ℝ) + 1)^(3:ℕ) + 12*((ℓ : ℝ) + 1)^(2:ℕ) - 2*((ℓ : ℝ) + 1) - 3) ≠ 0 := by
    rw [show (8*((ℓ : ℝ) + 1)^(3:ℕ) + 12*((ℓ : ℝ) + 1)^(2:ℕ) - 2*((ℓ : ℝ) + 1) - 3) = (2 * ((ℓ : ℝ) + ((1 : ℤ) : ℝ)) + ((-1 : ℤ) : ℝ)) * (2 * ((ℓ : ℝ) + ((1 : ℤ) : ℝ)) + ((1 : ℤ) : ℝ)) * (2 * ((ℓ : ℝ) + ((1 : ℤ) : ℝ)) + ((3 : ℤ) : ℝ)) by push_cast; ring]
    exact (mul_ne_zero (mul_ne_zero (two_mul_add_odd_ne ℓ (1) (-1) (by decide)) (two_mul_add_odd_ne ℓ (1) (1) (by decide))) (two_mul_add_odd_ne ℓ (1) (3) (by decide)))
  have e2 : mkap3_m2 (casimir3d Δ ℓ) (Δ + 1) ((ℓ : ℝ) + 1) δ * ((2 * (ℓ : ℝ) + ((-3 : ℤ) : ℝ)) * (2 * (ℓ : ℝ) + ((-1 : ℤ) : ℝ)) * (2 * (ℓ : ℝ) + ((1 : ℤ) : ℝ)) * (2 * (ℓ : ℝ) + ((3 : ℤ) : ℝ)) * (2 * (ℓ : ℝ) + ((5 : ℤ) : ℝ))) = (-64*Δ*δ*(ℓ : ℝ)^(3:ℕ) - 224*Δ*δ*(ℓ : ℝ)^(2:ℕ) - 160*Δ*δ*(ℓ : ℝ) - 64*Δ*(ℓ : ℝ)^(3:ℕ) - 224*Δ*(ℓ : ℝ)^(2:ℕ) - 160*Δ*(ℓ : ℝ) + 32*δ^(2:ℕ)*(ℓ : ℝ)^(3:ℕ) + 112*δ^(2:ℕ)*(ℓ : ℝ)^(2:ℕ) + 80*δ^(2:ℕ)*(ℓ : ℝ) + 64*δ*(ℓ : ℝ)^(4:ℕ) + 288*δ*(ℓ : ℝ)^(3:ℕ) + 384*δ*(ℓ : ℝ)^(2:ℕ) + 160*δ*(ℓ : ℝ) + 32*(ℓ : ℝ)^(3:ℕ) + 112*(ℓ : ℝ)^(2:ℕ) + 80*(ℓ : ℝ)) * ((2*(ℓ : ℝ) - 3)*(2*(ℓ : ℝ) - 1)) := by
    unfold mkap3_m2 casimir3d
    rw [div_mul_eq_mul_div, div_eq_iff hd2]
    ring
  have hd3 : (8*((ℓ : ℝ) + -1)^(3:ℕ) + 12*((ℓ : ℝ) + -1)^(2:ℕ) - 2*((ℓ : ℝ) + -1) - 3) ≠ 0 := by
    rw [show (8*((ℓ : ℝ) + -1)^(3:ℕ) + 12*((ℓ : ℝ) + -1)^(2:ℕ) - 2*((ℓ : ℝ) + -1) - 3) = (2 * ((ℓ : ℝ) + ((-1 : ℤ) : ℝ)) + ((-1 : ℤ) : ℝ)) * (2 * ((ℓ : ℝ) + ((-1 : ℤ) : ℝ)) + ((1 : ℤ) : ℝ)) * (2 * ((ℓ : ℝ) + ((-1 : ℤ) : ℝ)) + ((3 : ℤ) : ℝ)) by push_cast; ring]
    exact (mul_ne_zero (mul_ne_zero (two_mul_add_odd_ne ℓ (-1) (-1) (by decide)) (two_mul_add_odd_ne ℓ (-1) (1) (by decide))) (two_mul_add_odd_ne ℓ (-1) (3) (by decide)))
  have e3 : mkap3_p0 (casimir3d Δ ℓ) (Δ + 1) ((ℓ : ℝ) + -1) δ * ((2 * (ℓ : ℝ) + ((-3 : ℤ) : ℝ)) * (2 * (ℓ : ℝ) + ((-1 : ℤ) : ℝ)) * (2 * (ℓ : ℝ) + ((1 : ℤ) : ℝ)) * (2 * (ℓ : ℝ) + ((3 : ℤ) : ℝ)) * (2 * (ℓ : ℝ) + ((5 : ℤ) : ℝ))) = (-128*Δ*δ*(ℓ : ℝ)^(3:ℕ) + 192*Δ*δ*(ℓ : ℝ)^(2:ℕ) - 32*Δ*δ - 32*Δ*(ℓ : ℝ)^(3:ℕ) + 48*Δ*(ℓ : ℝ)^(2:ℕ) - 24*Δ*(ℓ : ℝ) + 4*Δ - 64*δ^(2:ℕ)*(ℓ : ℝ)^(3:ℕ) + 96*δ^(2:ℕ)*(ℓ : ℝ)^(2:ℕ) + 32*δ^(2:ℕ)*(ℓ : ℝ) - 32*δ^(2:ℕ) - 64*δ*(ℓ : ℝ)^(3:ℕ) + 96*δ*(ℓ : ℝ)^(2:ℕ) + 32*δ*(ℓ : ℝ) - 32*δ + 16*(ℓ : ℝ)^(2:ℕ) + 16*(ℓ : ℝ) - 12) * ((2*(ℓ : ℝ) + 3)*(2*(ℓ : ℝ) + 5)) := by
    unfold mkap3_p0 casimir3d
    rw [div_mul_eq_mul_div, div_eq_iff hd3]
    ring
  have hd4 : (32*(ℓ : ℝ)^(5:ℕ) + 80*(ℓ : ℝ)^(4:ℕ) - 80*(ℓ : ℝ)^(3:ℕ) - 200*(ℓ : ℝ)^(2:ℕ) + 18*(ℓ : ℝ) + 45) ≠ 0 := by
    rw [show (32*(ℓ : ℝ)^(5:ℕ) + 80*(ℓ : ℝ)^(4:ℕ) - 80*(ℓ : ℝ)^(3:ℕ) - 200*(ℓ : ℝ)^(2:ℕ) + 18*(ℓ : ℝ) + 45) = (2 * ((ℓ : ℝ) + ((0 : ℤ) : ℝ)) + ((-3 : ℤ) : ℝ)) * (2 * ((ℓ : ℝ) + ((0 : ℤ) : ℝ)) + ((-1 : ℤ) : ℝ)) * (2 * ((ℓ : ℝ) + ((0 : ℤ) : ℝ)) + ((1 : ℤ) : ℝ)) * (2 * ((ℓ : ℝ) + ((0 : ℤ) : ℝ)) + ((3 : ℤ) : ℝ)) * (2 * ((ℓ : ℝ) + ((0 : ℤ) : ℝ)) + ((5 : ℤ) : ℝ)) by push_cast; ring]
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (two_mul_add_odd_ne ℓ (0) (-3) (by decide)) (two_mul_add_odd_ne ℓ (0) (-1) (by decide))) (two_mul_add_odd_ne ℓ (0) (1) (by decide))) (two_mul_add_odd_ne ℓ (0) (3) (by decide))) (two_mul_add_odd_ne ℓ (0) (5) (by decide)))
  have e4 : mkap4_m1 (casimir3d Δ ℓ) Δ (ℓ : ℝ) δ * ((2 * (ℓ : ℝ) + ((-3 : ℤ) : ℝ)) * (2 * (ℓ : ℝ) + ((-1 : ℤ) : ℝ)) * (2 * (ℓ : ℝ) + ((1 : ℤ) : ℝ)) * (2 * (ℓ : ℝ) + ((3 : ℤ) : ℝ)) * (2 * (ℓ : ℝ) + ((5 : ℤ) : ℝ))) = (256*Δ*δ*(ℓ : ℝ)^(5:ℕ) + 512*Δ*δ*(ℓ : ℝ)^(4:ℕ) - 896*Δ*δ*(ℓ : ℝ)^(3:ℕ) - 1152*Δ*δ*(ℓ : ℝ)^(2:ℕ) + 720*Δ*δ*(ℓ : ℝ) - 256*Δ*(ℓ : ℝ)^(5:ℕ) - 512*Δ*(ℓ : ℝ)^(4:ℕ) + 800*Δ*(ℓ : ℝ)^(3:ℕ) + 960*Δ*(ℓ : ℝ)^(2:ℕ) - 600*Δ*(ℓ : ℝ) + 384*δ^(2:ℕ)*(ℓ : ℝ)^(5:ℕ) + 768*δ^(2:ℕ)*(ℓ : ℝ)^(4:ℕ) - 1344*δ^(2:ℕ)*(ℓ : ℝ)^(3:ℕ) - 1728*δ^(2:ℕ)*(ℓ : ℝ)^(2:ℕ) + 1080*δ^(2:ℕ)*(ℓ : ℝ) + 256*δ*(ℓ : ℝ)^(6:ℕ) + 768*δ*(ℓ : ℝ)^(5:ℕ) - 384*δ*(ℓ : ℝ)^(4:ℕ) - 2048*δ*(ℓ : ℝ)^(3:ℕ) - 432*δ*(ℓ : ℝ)^(2:ℕ) + 720*δ*(ℓ : ℝ) + 128*(ℓ : ℝ)^(6:ℕ) + 512*(ℓ : ℝ)^(5:ℕ) + 96*(ℓ : ℝ)^(4:ℕ) - 1216*(ℓ : ℝ)^(3:ℕ) - 448*(ℓ : ℝ)^(2:ℕ) + 480*(ℓ : ℝ)) := by
    unfold mkap4_m1 casimir3d
    rw [div_mul_eq_mul_div, div_eq_iff hd4]
    ring
  rw [mcB3_m1, mcB1_m1_eq_closed hℓ hΔ δ, mcB1_p1_eq_closed hℓ hΔ δ, mcB2_m2_eq_closed hℓ hΔ δ, mcB2_p0_eq_closed hℓ hΔ δ]
  rw [div_eq_iff (mkap1_p0_pos_3_m1 hℓ hΔ δ).ne']
  apply mul_right_cancel₀ hW
  unfold mkap1_p0
  unfold casimir3d at *
  linear_combination (-(mcBc2_p0 Δ ℓ δ)) * e0 + (-(mcBc2_m2 Δ ℓ δ)) * e1 + (-(mcBc1_p1 Δ ℓ δ)) * e2 + (-(mcBc1_m1 Δ ℓ δ)) * e3 + (-(1)) * e4 + (-1 : ℝ) * hbr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem mcBracketc4_m3 (Δ L δ : ℝ) (hL : 4 ≤ L) (hΔ : L + 1 < Δ) :
    mcBc3_m3 Δ L δ * ((12*Δ - 12*L + 12) * ((2*L - 3)*(2*L - 1)*(2*L + 1)*(2*L + 3)*(2*L + 5))) +
      mcBc2_m2 Δ L δ * ((-16*Δ*δ*L + 32*Δ*δ + 16*Δ*L - 32*Δ - 8*δ^(2:ℕ)*L + 16*δ^(2:ℕ) + 16*δ*L^(2:ℕ) - 80*δ*L + 96*δ - 16*L^(2:ℕ) + 32*L) * ((2*L - 1)*(2*L + 1)*(2*L + 3)*(2*L + 5))) +
      mcBc1_m1 Δ L δ * ((-64*Δ*δ*L^(3:ℕ) + 160*Δ*δ*L^(2:ℕ) - 32*Δ*δ*L - 64*Δ*δ - 64*Δ*L^(3:ℕ) + 160*Δ*L^(2:ℕ) - 32*Δ*L - 64*Δ + 32*δ^(2:ℕ)*L^(3:ℕ) - 80*δ^(2:ℕ)*L^(2:ℕ) + 16*δ^(2:ℕ)*L + 32*δ^(2:ℕ) + 64*δ*L^(4:ℕ) - 224*δ*L^(3:ℕ) + 192*δ*L^(2:ℕ) + 32*δ*L - 64*δ + 64*L^(4:ℕ) - 160*L^(3:ℕ) + 32*L^(2:ℕ) + 64*L) * ((2*L + 3)*(2*L + 5))) +
      1 * ((-128*Δ*L^(5:ℕ) - 128*Δ*L^(4:ℕ) + 800*Δ*L^(3:ℕ) + 416*Δ*L^(2:ℕ) - 960*Δ*L + 128*L^(6:ℕ) + 256*L^(5:ℕ) - 672*L^(4:ℕ) - 1216*L^(3:ℕ) + 544*L^(2:ℕ) + 960*L)) = 0 := by
  have hQ : ((2*L - 3) * (2*L - 1) * (2*L + 1) * (-Δ + L - 1) * (-Δ + L) * (-Δ + L + 1)) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (ne_of_gt (by linarith)) (ne_of_gt (by linarith))) (ne_of_gt (by linarith))) (ne_of_lt (by linarith))) (ne_of_lt (by linarith))) (ne_of_lt (by linarith)))
  have h0 := mcBc3_m3_mul Δ L δ hL hΔ
  have h1 := mcBc2_m2_mul Δ L δ hL hΔ
  have h2 := mcBc1_m1_mul Δ L δ hL hΔ
  simp only [mcBcD3_m3, mcBcN3_m3, mcBcN3_m3_0, mcBcN3_m3_1, mcBcD2_m2, mcBcN2_m2, mcBcN2_m2_0, mcBcD1_m1, mcBcN1_m1, mcBcN1_m1_0] at *
  refine (mul_eq_zero.mp ?_).resolve_right hQ
  linear_combination (-12*(2*L - 3)*(2*L - 1)*(2*L + 1)*(2*L + 3)*(2*L + 5)*(-Δ + L - 1)) * h0 + (8*(L - 2)*(2*L - 3)*(2*L - 1)*(2*L + 1)*(2*L + 3)*(2*L + 5)*(-Δ + L - 1)*(-2*Δ*δ + 2*Δ - δ^(2:ℕ) + 2*δ*L - 6*δ - 2*L)) * h1 + (16*(-Δ + L)*(L - 2)*(L - 1)*(2*L - 3)*(2*L - 1)*(2*L + 1)*(2*L + 3)*(2*L + 5)*(-Δ + L - 1)*(-2*Δ*δ - 2*Δ + δ^(2:ℕ) + 2*δ*L - 2*δ + 2*L)) * h2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem mcB3_m3_eq_closed {Δ : ℝ} {ℓ : ℕ} (hℓ : 4 ≤ ℓ) (hΔ : (ℓ : ℝ) + 1 < Δ) (δ : ℝ) :
    mcB3_m3 Δ ℓ δ = mcBc3_m3 Δ ℓ δ := by
  have hL : (4 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hW : (2 * (ℓ : ℝ) + ((-3 : ℤ) : ℝ)) * (2 * (ℓ : ℝ) + ((-1 : ℤ) : ℝ)) * (2 * (ℓ : ℝ) + ((1 : ℤ) : ℝ)) * (2 * (ℓ : ℝ) + ((3 : ℤ) : ℝ)) * (2 * (ℓ : ℝ) + ((5 : ℤ) : ℝ)) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (two_mul_add_odd_ne0 ℓ (-3) (by decide)) (two_mul_add_odd_ne0 ℓ (-1) (by decide))) (two_mul_add_odd_ne0 ℓ (1) (by decide))) (two_mul_add_odd_ne0 ℓ (3) (by decide))) (two_mul_add_odd_ne0 ℓ (5) (by decide)))
  have hbr := mcBracketc4_m3 Δ ℓ δ hL hΔ
  have hd0 : (2*((ℓ : ℝ) + -2) + 1) ≠ 0 := by
    rw [show (2*((ℓ : ℝ) + -2) + 1) = (2 * ((ℓ : ℝ) + ((-2 : ℤ) : ℝ)) + ((1 : ℤ) : ℝ)) by push_cast; ring]
    exact (two_mul_add_odd_ne ℓ (-2) (1) (by decide))
  have e0 : mkap2_m1 (casimir3d Δ ℓ) (Δ + 2) ((ℓ : ℝ) + -2) δ * ((2 * (ℓ : ℝ) + ((-3 : ℤ) : ℝ)) * (2 * (ℓ : ℝ) + ((-1 : ℤ) : ℝ)) * (2 * (ℓ : ℝ) + ((1 : ℤ) : ℝ)) * (2 * (ℓ : ℝ) + ((3 : ℤ) : ℝ)) * (2 * (ℓ : ℝ) + ((5 : ℤ) : ℝ))) = (-16*Δ*δ*(ℓ : ℝ) + 32*Δ*δ + 16*Δ*(ℓ : ℝ) - 32*Δ - 8*δ^(2:ℕ)*(ℓ : ℝ) + 16*δ^(2:ℕ) + 16*δ*(ℓ : ℝ)^(2:ℕ) - 80*δ*(ℓ : ℝ) + 96*δ - 16*(ℓ : ℝ)^(2:ℕ) + 32*(ℓ : ℝ)) * ((2*(ℓ : ℝ) - 1)*(2*(ℓ : ℝ) + 1)*(2*(ℓ : ℝ) + 3)*(2*(ℓ : ℝ) + 5)) := by
    unfold mkap2_m1 casimir3d
    rw [div_mul_eq_mul_div, div_eq_iff hd0]
    ring
  have hd1 : (8*((ℓ : ℝ) + -1)^(3:ℕ) + 12*((ℓ : ℝ) + -1)^(2:ℕ) - 2*((ℓ : ℝ) + -1) - 3) ≠ 0 := by
    rw [show (8*((ℓ : ℝ) + -1)^(3:ℕ) + 12*((ℓ : ℝ) + -1)^(2:ℕ) - 2*((ℓ : ℝ) + -1) - 3) = (2 * ((ℓ : ℝ) + ((-1 : ℤ) : ℝ)) + ((-1 : ℤ) : ℝ)) * (2 * ((ℓ : ℝ) + ((-1 : ℤ) : ℝ)) + ((1 : ℤ) : ℝ)) * (2 * ((ℓ : ℝ) + ((-1 : ℤ) : ℝ)) + ((3 : ℤ) : ℝ)) by push_cast; ring]
    exact (mul_ne_zero (mul_ne_zero (two_mul_add_odd_ne ℓ (-1) (-1) (by decide)) (two_mul_add_odd_ne ℓ (-1) (1) (by decide))) (two_mul_add_odd_ne ℓ (-1) (3) (by decide)))
  have e1 : mkap3_m2 (casimir3d Δ ℓ) (Δ + 1) ((ℓ : ℝ) + -1) δ * ((2 * (ℓ : ℝ) + ((-3 : ℤ) : ℝ)) * (2 * (ℓ : ℝ) + ((-1 : ℤ) : ℝ)) * (2 * (ℓ : ℝ) + ((1 : ℤ) : ℝ)) * (2 * (ℓ : ℝ) + ((3 : ℤ) : ℝ)) * (2 * (ℓ : ℝ) + ((5 : ℤ) : ℝ))) = (-64*Δ*δ*(ℓ : ℝ)^(3:ℕ) + 160*Δ*δ*(ℓ : ℝ)^(2:ℕ) - 32*Δ*δ*(ℓ : ℝ) - 64*Δ*δ - 64*Δ*(ℓ : ℝ)^(3:ℕ) + 160*Δ*(ℓ : ℝ)^(2:ℕ) - 32*Δ*(ℓ : ℝ) - 64*Δ + 32*δ^(2:ℕ)*(ℓ : ℝ)^(3:ℕ) - 80*δ^(2:ℕ)*(ℓ : ℝ)^(2:ℕ) + 16*δ^(2:ℕ)*(ℓ : ℝ) + 32*δ^(2:ℕ) + 64*δ*(ℓ : ℝ)^(4:ℕ) - 224*δ*(ℓ : ℝ)^(3:ℕ) + 192*δ*(ℓ : ℝ)^(2:ℕ) + 32*δ*(ℓ : ℝ) - 64*δ + 64*(ℓ : ℝ)^(4:ℕ) - 160*(ℓ : ℝ)^(3:ℕ) + 32*(ℓ : ℝ)^(2:ℕ) + 64*(ℓ : ℝ)) * ((2*(ℓ : ℝ) + 3)*(2*(ℓ : ℝ) + 5)) := by
    unfold mkap3_m2 casimir3d
    rw [div_mul_eq_mul_div, div_eq_iff hd1]
    ring
  have hd2 : (32*(ℓ : ℝ)^(5:ℕ) + 80*(ℓ : ℝ)^(4:ℕ) - 80*(ℓ : ℝ)^(3:ℕ) - 200*(ℓ : ℝ)^(2:ℕ) + 18*(ℓ : ℝ) + 45) ≠ 0 := by
    rw [show (32*(ℓ : ℝ)^(5:ℕ) + 80*(ℓ : ℝ)^(4:ℕ) - 80*(ℓ : ℝ)^(3:ℕ) - 200*(ℓ : ℝ)^(2:ℕ) + 18*(ℓ : ℝ) + 45) = (2 * ((ℓ : ℝ) + ((0 : ℤ) : ℝ)) + ((-3 : ℤ) : ℝ)) * (2 * ((ℓ : ℝ) + ((0 : ℤ) : ℝ)) + ((-1 : ℤ) : ℝ)) * (2 * ((ℓ : ℝ) + ((0 : ℤ) : ℝ)) + ((1 : ℤ) : ℝ)) * (2 * ((ℓ : ℝ) + ((0 : ℤ) : ℝ)) + ((3 : ℤ) : ℝ)) * (2 * ((ℓ : ℝ) + ((0 : ℤ) : ℝ)) + ((5 : ℤ) : ℝ)) by push_cast; ring]
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (two_mul_add_odd_ne ℓ (0) (-3) (by decide)) (two_mul_add_odd_ne ℓ (0) (-1) (by decide))) (two_mul_add_odd_ne ℓ (0) (1) (by decide))) (two_mul_add_odd_ne ℓ (0) (3) (by decide))) (two_mul_add_odd_ne ℓ (0) (5) (by decide)))
  have e2 : mkap4_m3 (casimir3d Δ ℓ) Δ (ℓ : ℝ) δ * ((2 * (ℓ : ℝ) + ((-3 : ℤ) : ℝ)) * (2 * (ℓ : ℝ) + ((-1 : ℤ) : ℝ)) * (2 * (ℓ : ℝ) + ((1 : ℤ) : ℝ)) * (2 * (ℓ : ℝ) + ((3 : ℤ) : ℝ)) * (2 * (ℓ : ℝ) + ((5 : ℤ) : ℝ))) = (-128*Δ*(ℓ : ℝ)^(5:ℕ) - 128*Δ*(ℓ : ℝ)^(4:ℕ) + 800*Δ*(ℓ : ℝ)^(3:ℕ) + 416*Δ*(ℓ : ℝ)^(2:ℕ) - 960*Δ*(ℓ : ℝ) + 128*(ℓ : ℝ)^(6:ℕ) + 256*(ℓ : ℝ)^(5:ℕ) - 672*(ℓ : ℝ)^(4:ℕ) - 1216*(ℓ : ℝ)^(3:ℕ) + 544*(ℓ : ℝ)^(2:ℕ) + 960*(ℓ : ℝ)) := by
    unfold mkap4_m3 casimir3d
    rw [div_mul_eq_mul_div, div_eq_iff hd2]
    ring
  rw [mcB3_m3, mcB1_m1_eq_closed hℓ hΔ δ, mcB2_m2_eq_closed hℓ hΔ δ]
  rw [div_eq_iff (mkap1_p0_pos_3_m3 hℓ hΔ δ).ne']
  apply mul_right_cancel₀ hW
  unfold mkap1_p0
  unfold casimir3d at *
  linear_combination (-(mcBc2_m2 Δ ℓ δ)) * e0 + (-(mcBc1_m1 Δ ℓ δ)) * e1 + (-(1)) * e2 + (-1 : ℝ) * hbr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem mcR1_eq_closed {Δ : ℝ} {ℓ : ℕ} (hℓ : 4 ≤ ℓ) (hΔ : (ℓ : ℝ) + 1 < Δ) (δ : ℝ) :
    mcR1 Δ ℓ δ = mcRcl1 Δ ℓ δ := by
  have hL : (4 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  rw [mcR1, mcB1_p1_eq_closed hℓ hΔ δ, mcB1_m1_eq_closed hℓ hΔ δ]
  have h0 := mcBc1_p1_mul Δ ℓ δ hL hΔ
  have h1 := mcBc1_m1_mul Δ ℓ δ hL hΔ
  have hR := mcRcl1_mul Δ ℓ δ hL hΔ
  simp only [mcBcD1_p1, mcBcN1_p1, mcBcN1_p1_0, mcBcD1_m1, mcBcN1_m1, mcBcN1_m1_0, mcRclD1, mcRclN1] at *
  generalize (ℓ : ℝ) = L at *
  have hQ : ((2*L + 1) * (-Δ + L + 1) * (Δ + L)) ≠ 0 := (mul_ne_zero (mul_ne_zero (ne_of_gt (by linarith)) (ne_of_lt (by linarith))) (ne_of_gt (by linarith)))
  refine mul_right_cancel₀ hQ ?_
  linear_combination (-Δ + L + 1) * h0 + (Δ + L) * h1 + (-(2*L + 1)) * hR

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem mcR2_eq_closed {Δ : ℝ} {ℓ : ℕ} (hℓ : 4 ≤ ℓ) (hΔ : (ℓ : ℝ) + 1 < Δ) (δ : ℝ) :
    mcR2 Δ ℓ δ = mcRcl2 Δ ℓ δ := by
  have hL : (4 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  rw [mcR2, mcB2_p2_eq_closed hℓ hΔ δ, mcB2_p0_eq_closed hℓ hΔ δ, mcB2_m2_eq_closed hℓ hΔ δ]
  have h0 := mcBc2_p2_mul Δ ℓ δ hL hΔ
  have h1 := mcBc2_p0_mul Δ ℓ δ hL hΔ
  have h2 := mcBc2_m2_mul Δ ℓ δ hL hΔ
  have hR := mcRcl2_mul Δ ℓ δ hL hΔ
  simp only [mcBcD2_p2, mcBcN2_p2, mcBcN2_p2_0, mcBcD2_p0, mcBcN2_p0, mcBcN2_p0_0, mcBcN2_p0_1, mcBcD2_m2, mcBcN2_m2, mcBcN2_m2_0, mcRclD2, mcRclN2] at *
  generalize (ℓ : ℝ) = L at *
  have hQ : ((2*Δ - 1) * (2*L - 1) * (2*L + 1) * (2*L + 3) * (-Δ + L) * (-Δ + L + 1) * (Δ + L) * (Δ + L + 1)) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (ne_of_gt (by linarith)) (ne_of_gt (by linarith))) (ne_of_gt (by linarith))) (ne_of_gt (by linarith))) (ne_of_lt (by linarith))) (ne_of_lt (by linarith))) (ne_of_gt (by linarith))) (ne_of_gt (by linarith)))
  refine mul_right_cancel₀ hQ ?_
  linear_combination ((-Δ + L)*(2*Δ - 1)*(2*L - 1)*(-Δ + L + 1)) * h0 + ((-Δ + L)*(2*L + 1)*(Δ + L + 1)) * h1 + ((Δ + L)*(2*Δ - 1)*(2*L + 3)*(Δ + L + 1)) * h2 + (-((2*L - 1)*(2*L + 1)*(2*L + 3))) * hR

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem mcR3_eq_closed {Δ : ℝ} {ℓ : ℕ} (hℓ : 4 ≤ ℓ) (hΔ : (ℓ : ℝ) + 1 < Δ) (δ : ℝ) :
    mcR3 Δ ℓ δ = mcRcl3 Δ ℓ δ := by
  have hL : (4 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  rw [mcR3, mcB3_p3_eq_closed hℓ hΔ δ, mcB3_p1_eq_closed hℓ hΔ δ, mcB3_m1_eq_closed hℓ hΔ δ, mcB3_m3_eq_closed hℓ hΔ δ]
  have h0 := mcBc3_p3_mul Δ ℓ δ hL hΔ
  have h1 := mcBc3_p1_mul Δ ℓ δ hL hΔ
  have h2 := mcBc3_m1_mul Δ ℓ δ hL hΔ
  have h3 := mcBc3_m3_mul Δ ℓ δ hL hΔ
  have hR := mcRcl3_mul Δ ℓ δ hL hΔ
  simp only [mcBcD3_p3, mcBcN3_p3, mcBcN3_p3_0, mcBcN3_p3_1, mcBcN3_p3_2, mcBcD3_p1, mcBcN3_p1, mcBcN3_p1_0, mcBcN3_p1_1, mcBcN3_p1_2, mcBcD3_m1, mcBcN3_m1, mcBcN3_m1_0, mcBcN3_m1_1, mcBcN3_m1_2, mcBcD3_m3, mcBcN3_m3, mcBcN3_m3_0, mcBcN3_m3_1, mcRclD3, mcRclN3] at *
  generalize (ℓ : ℝ) = L at *
  have hQ : ((2*L - 3) * (2*Δ - 1) * (2*L - 1) * (2*L + 1) * (2*L + 3) * (2*L + 5) * (-Δ + L - 1) * (-Δ + L) * (-Δ + L + 1) * (Δ + L) * (Δ + L + 1) * (Δ + L + 2)) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (ne_of_gt (by linarith)) (ne_of_gt (by linarith))) (ne_of_gt (by linarith))) (ne_of_gt (by linarith))) (ne_of_gt (by linarith))) (ne_of_gt (by linarith))) (ne_of_lt (by linarith))) (ne_of_lt (by linarith))) (ne_of_lt (by linarith))) (ne_of_gt (by linarith))) (ne_of_gt (by linarith))) (ne_of_gt (by linarith)))
  refine mul_right_cancel₀ hQ ?_
  linear_combination ((-Δ + L)*(2*Δ - 1)*(2*L - 3)*(2*L - 1)*(-Δ + L - 1)*(-Δ + L + 1)) * h0 + ((-Δ + L)*(2*L - 3)*(2*L + 3)*(-Δ + L - 1)*(Δ + L + 2)) * h1 + ((2*L - 1)*(2*L + 5)*(-Δ + L - 1)*(Δ + L + 1)*(Δ + L + 2)) * h2 + ((Δ + L)*(2*Δ - 1)*(2*L + 3)*(2*L + 5)*(Δ + L + 1)*(Δ + L + 2)) * h3 + (-((2*L - 3)*(2*L - 1)*(2*L + 1)*(2*L + 3)*(2*L + 5))) * hR

end

end Bootstrap3D
end Criticality
end Ising
end StatMech
