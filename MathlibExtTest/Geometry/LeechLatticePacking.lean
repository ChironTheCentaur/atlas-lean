/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import WantedExt.Geometry.LeechLatticePacking

/-!
# The Leech lattice packing: API checks

Consumers with the exact binders of the public statements, the headline statements written out
against the Kepler-file definitions, and an axiom audit of every public declaration.
-/

@[expose] public section

namespace MathlibExtTest.Geometry.LeechLatticePacking

open MeasureTheory Metric
open MathlibExt.Geometry.LeechLattice
open WantedExt.Geometry.LeechLatticePacking
open MathlibExt.Geometry.KeplerConjectureWanted.Geometry.KeplerConjectureProblem

noncomputable section

/-- The Golay code has only the weights `0, 8, 12, 16, 24`. -/
example (c : ℕ) (hc : IsGolay c) :
    wt c = 0 ∨ wt c = 8 ∨ wt c = 12 ∨ wt c = 16 ∨ wt c = 24 := wt_of_isGolay hc

/-- The Leech conditions, written out. -/
example (x : Fin 24 → ℤ) : LeechPred x ↔ ∃ m : ℤ, (m = 0 ∨ m = 1) ∧ ∃ c, IsGolay c ∧
    (∀ i, (4 : ℤ) ∣ x i - m - 2 * bit c i) ∧ (8 : ℤ) ∣ ∑ i, x i - 4 * m := Iff.rfl

/-- Minimal norm in scaled integer coordinates. -/
example (x : Fin 24 → ℤ) (hx : LeechPred x) (h0 : x ≠ 0) : 32 ≤ ∑ i, x i ^ 2 :=
  thirtytwo_le_sum_sq hx h0

/-- The Leech lattice has minimal norm `2` and covolume `1`. -/
example : (∀ v ∈ Submodule.span ℤ (Set.range leechBasis), v ≠ 0 → 2 ≤ ‖v‖) ∧
    volume (ZSpan.fundamentalDomain leechBasis) = 1 :=
  ⟨fun v hv h0 => two_le_norm_of_mem_span (by rwa [leechBasis_coe] at hv) h0,
    volume_fundamentalDomain_leech⟩

example : leechPacking = (Submodule.span ℤ (Set.range leechBasis) : Set (E 24)) := rfl

example : IsPacking leechPacking := isPacking_leechPacking

/-- The headline: density exactly `π¹²/12!`, with `density` the Kepler file's limit superior. -/
example : Filter.limsup (coveredFraction leechPacking) Filter.atTop =
    Real.pi ^ 12 / (Nat.factorial 12 : ℝ) :=
  density_leechPacking

example : Real.pi ^ 12 / (Nat.factorial 12 : ℝ) ≤ Δ 24 :=
  pi_pow_twelve_div_factorial_le_Δ_twentyFour

/-- Any basis gives a fundamental cell of its lattice. -/
example {d : ℕ} (b : Module.Basis (Fin d) ℝ (E d)) :
    ∃ D, WantedExt.Geometry.E8LatticePacking.IsFundamentalCell
      (Submodule.span ℤ (Set.range b) : Set (E d)) (ZSpan.fundamentalDomain b) D :=
  isFundamentalCell_fundamentalDomain b

/-- info: 'MathlibExt.Geometry.LeechLattice.golayGens' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.LeechLattice.golayGens

/-- info: 'MathlibExt.Geometry.LeechLattice.combo' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.LeechLattice.combo

/-- info: 'MathlibExt.Geometry.LeechLattice.combo_xor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.LeechLattice.combo_xor

/-- info: 'MathlibExt.Geometry.LeechLattice.IsGolay' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.LeechLattice.IsGolay

/-- info: 'MathlibExt.Geometry.LeechLattice.isGolay_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.LeechLattice.isGolay_zero

/-- info: 'MathlibExt.Geometry.LeechLattice.isGolay_xor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.LeechLattice.isGolay_xor

/-- info: 'MathlibExt.Geometry.LeechLattice.allOnes' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.LeechLattice.allOnes

/-- info: 'MathlibExt.Geometry.LeechLattice.isGolay_allOnes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.LeechLattice.isGolay_allOnes

/-- info: 'MathlibExt.Geometry.LeechLattice.bit' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.LeechLattice.bit

/-- info: 'MathlibExt.Geometry.LeechLattice.bit_zero_or_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.LeechLattice.bit_zero_or_one

/-- info: 'MathlibExt.Geometry.LeechLattice.two_dvd_bit_xor' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.LeechLattice.two_dvd_bit_xor

/-- info: 'MathlibExt.Geometry.LeechLattice.bit_allOnes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.LeechLattice.bit_allOnes

/-- info: 'MathlibExt.Geometry.LeechLattice.bit_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.LeechLattice.bit_zero

/-- info: 'MathlibExt.Geometry.LeechLattice.wt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.LeechLattice.wt

/-- info: 'MathlibExt.Geometry.LeechLattice.wtNat' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.LeechLattice.wtNat

/-- info: 'MathlibExt.Geometry.LeechLattice.wtOK' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.LeechLattice.wtOK

/-- info: 'MathlibExt.Geometry.LeechLattice.allWts' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.LeechLattice.allWts

/-- info: 'MathlibExt.Geometry.LeechLattice.wt_eq_wtNat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.LeechLattice.wt_eq_wtNat

/-- info: 'MathlibExt.Geometry.LeechLattice.wt_of_isGolay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.LeechLattice.wt_of_isGolay

/-- info: 'MathlibExt.Geometry.LeechLattice.LeechPred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.LeechLattice.LeechPred

/-- info: 'MathlibExt.Geometry.LeechLattice.leechPred_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.LeechLattice.leechPred_zero

/-- info: 'MathlibExt.Geometry.LeechLattice.leechPred_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.LeechLattice.leechPred_add

/-- info: 'MathlibExt.Geometry.LeechLattice.leechPred_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.LeechLattice.leechPred_neg

/-- info: 'MathlibExt.Geometry.LeechLattice.leechInt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.LeechLattice.leechInt

/-- info: 'MathlibExt.Geometry.LeechLattice.four_le_sq_of_dvd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.LeechLattice.four_le_sq_of_dvd

/-- info: 'MathlibExt.Geometry.LeechLattice.sixteen_le_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.LeechLattice.sixteen_le_sq

/-- info: 'MathlibExt.Geometry.LeechLattice.sixtyfour_le_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.LeechLattice.sixtyfour_le_sq

/-- info: 'MathlibExt.Geometry.LeechLattice.eight_dvd_sq_sub_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.LeechLattice.eight_dvd_sq_sub_one

/-- info: 'MathlibExt.Geometry.LeechLattice.bit_eq_zero_of_wt_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.LeechLattice.bit_eq_zero_of_wt_eq_zero

/-- info: 'MathlibExt.Geometry.LeechLattice.thirtytwo_le_sum_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.LeechLattice.thirtytwo_le_sum_sq

/-- info: 'MathlibExt.Geometry.LeechLattice.leechRowsList' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.LeechLattice.leechRowsList

/-- info: 'MathlibExt.Geometry.LeechLattice.leechRow' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.LeechLattice.leechRow

/-- info: 'MathlibExt.Geometry.LeechLattice.rowM' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.LeechLattice.rowM

/-- info: 'MathlibExt.Geometry.LeechLattice.rowCodeList' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.LeechLattice.rowCodeList

/-- info: 'MathlibExt.Geometry.LeechLattice.rowCode' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.LeechLattice.rowCode

/-- info: 'MathlibExt.Geometry.LeechLattice.rows_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.LeechLattice.rows_check

/-- info: 'MathlibExt.Geometry.LeechLattice.leechPred_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.LeechLattice.leechPred_row

/-- info: 'MathlibExt.Geometry.LeechLattice.leechRow_triangular' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.LeechLattice.leechRow_triangular

/-- info: 'MathlibExt.Geometry.LeechLattice.prod_leechRow_diag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.LeechLattice.prod_leechRow_diag

/-- info: 'MathlibExt.Geometry.LeechLattice.E24' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.LeechLattice.E24

/-- info: 'MathlibExt.Geometry.LeechLattice.toE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.LeechLattice.toE

/-- info: 'MathlibExt.Geometry.LeechLattice.toE_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.LeechLattice.toE_apply

/-- info: 'MathlibExt.Geometry.LeechLattice.norm_toE_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.LeechLattice.norm_toE_sq

/-- info: 'MathlibExt.Geometry.LeechLattice.two_le_norm_toE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.LeechLattice.two_le_norm_toE

/-- info: 'MathlibExt.Geometry.LeechLattice.leechVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.LeechLattice.leechVec

/-- info: 'MathlibExt.Geometry.LeechLattice.exists_of_mem_span' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.LeechLattice.exists_of_mem_span

/-- info: 'MathlibExt.Geometry.LeechLattice.two_le_norm_of_mem_span' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.LeechLattice.two_le_norm_of_mem_span

/-- info: 'MathlibExt.Geometry.LeechLattice.b₀' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.LeechLattice.b₀

/-- info: 'MathlibExt.Geometry.LeechLattice.det_leechVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.LeechLattice.det_leechVec

/-- info: 'MathlibExt.Geometry.LeechLattice.leechVec_isBasis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.LeechLattice.leechVec_isBasis

/-- info: 'MathlibExt.Geometry.LeechLattice.leechBasis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.LeechLattice.leechBasis

/-- info: 'MathlibExt.Geometry.LeechLattice.leechBasis_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.LeechLattice.leechBasis_coe

/-- info: 'MathlibExt.Geometry.LeechLattice.volume_fundamentalDomain_leech' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MathlibExt.Geometry.LeechLattice.volume_fundamentalDomain_leech

/-- info: 'WantedExt.Geometry.LeechLatticePacking.eq_of_sub_mem_fundamentalDomain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms WantedExt.Geometry.LeechLatticePacking.eq_of_sub_mem_fundamentalDomain

/-- info: 'WantedExt.Geometry.LeechLatticePacking.exists_sub_mem_fundamentalDomain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms WantedExt.Geometry.LeechLatticePacking.exists_sub_mem_fundamentalDomain

/-- info: 'WantedExt.Geometry.LeechLatticePacking.isFundamentalCell_fundamentalDomain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms WantedExt.Geometry.LeechLatticePacking.isFundamentalCell_fundamentalDomain

/-- info: 'WantedExt.Geometry.LeechLatticePacking.isPacking_of_two_le_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms WantedExt.Geometry.LeechLatticePacking.isPacking_of_two_le_norm

/-- info: 'WantedExt.Geometry.LeechLatticePacking.leechPacking' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms WantedExt.Geometry.LeechLatticePacking.leechPacking

/-- info: 'WantedExt.Geometry.LeechLatticePacking.isPacking_leechPacking' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms WantedExt.Geometry.LeechLatticePacking.isPacking_leechPacking

/-- info: 'WantedExt.Geometry.LeechLatticePacking.volume_ball_twentyFour' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms WantedExt.Geometry.LeechLatticePacking.volume_ball_twentyFour

/-- info: 'WantedExt.Geometry.LeechLatticePacking.density_leechPacking' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms WantedExt.Geometry.LeechLatticePacking.density_leechPacking

/-- info: 'WantedExt.Geometry.LeechLatticePacking.pi_pow_twelve_div_factorial_le_Δ_twentyFour' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms WantedExt.Geometry.LeechLatticePacking.pi_pow_twelve_div_factorial_le_Δ_twentyFour

end

end MathlibExtTest.Geometry.LeechLatticePacking
