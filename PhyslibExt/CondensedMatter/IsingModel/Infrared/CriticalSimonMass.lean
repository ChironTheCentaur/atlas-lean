/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Sharpness.MeanfieldIsingIntegrated
public import PhyslibExt.CondensedMatter.IsingModel.Sharpness.IsingSharpnessTheorem
public import PhyslibExt.CondensedMatter.IsingModel.FKRepresentation.PcUpperAllDimensions

/-!
# CriticalSimonMass

## i. Overview

Continuity of finite-volume free correlations in `β`, Simon mass lower bound `φ_{β_c}(S) ≥ 1` at
the critical point, and identification of `IsingFK.betaC (magnetization d)` with `Ising.betaC d`
and `tildeBetaCIsing d` in every dimension `d ≥ 2`.

## ii. References

- B. Simon, *Correlation inequalities and the decay of correlations in ferromagnets*,
  Comm. Math. Phys. 77 (1980), 111–126.
- H. Duminil-Copin and V. Tassion, *A new proof of the sharpness of the phase transition for
  Bernoulli percolation and the Ising model*, Comm. Math. Phys. 343 (2016), 725–745.
- M. Aizenman, H. Duminil-Copin, and V. Sidoravicius, *Random currents and continuity
  of Ising model's spontaneous magnetization*, Comm. Math. Phys. 334 (2015), 719–742.
-/

@[expose] public section

open Finset Filter Set Topology
open scoped BigOperators

namespace StatMech.Ising.Infrared

open StatMech.Lattice StatMech.Percolation StatMech.Sharpness StatMech.Ising

theorem continuous_freeCorr_beta (d : Nat) (S : Finset (Site d))
    (a b : {v // v ∈ S}) :
    Continuous (fun beta ↦ freeCorr d beta S a b) := by
  by_cases hab : a = b
  · simpa [freeCorr, hab] using
      (continuous_const : Continuous (fun _ : Real ↦ (1 : Real)))
  · simp only [freeCorr, ite_eq_right hab]
    exact continuous_isingExpectation_beta (graphS d S) 0
      (spinProd {a, b})

theorem continuous_corrOriginInner_beta
    (d : Nat) (S : Finset (Site d)) (x : Site d) :
    Continuous (fun beta ↦ corrOriginInner d beta S x) := by
  classical
  unfold corrOriginInner
  split
  · split
    · exact continuous_freeCorr_beta d S _ _
    · exact continuous_const
  · exact continuous_const

theorem continuous_phiIsing_beta (d : Nat) (S : Finset (Site d)) :
    Continuous (fun beta ↦ phiIsing d beta S) := by
  unfold phiIsing
  have htanh : Continuous Real.tanh := by
    rw [show Real.tanh = fun x ↦ Real.sinh x / Real.cosh x by
      funext x
      exact Real.tanh_eq_sinh_div_cosh x]
    exact Real.continuous_sinh.div Real.continuous_cosh
      (fun x ↦ (Real.cosh_pos x).ne')
  exact htanh.mul (continuous_finsetSum (boundaryEdges d S) fun e _ ↦
    continuous_corrOriginInner_beta d S e.1)

theorem phiIsing_ge_one_at_tildeBetaC
    (d : Nat) (hbdd : BddAbove (tildeBetaCIsingSet d))
    (S : Finset (Site d)) (hS : Percolation.origin d ∈ S) :
    1 ≤ phiIsing d (tildeBetaCIsing d) S := by
  have hzero : (0 : Real) ∈ tildeBetaCIsingSet d := by
    refine ⟨le_rfl, {Percolation.origin d}, by simp, ?_⟩
    simp [phiIsing]
  have hcrit0 : 0 ≤ tildeBetaCIsing d := by
    unfold tildeBetaCIsing
    exact le_csSup hbdd hzero
  let b : Nat → Real := fun n ↦
    tildeBetaCIsing d + 1 / (n + 1 : Real)
  have hb : Tendsto b atTop (nhds (tildeBetaCIsing d)) := by
    simpa only [b, add_zero] using
      (tendsto_const_nhds.add
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := Real)))
  have hphi : Tendsto (fun n ↦ phiIsing d (b n) S) atTop
      (nhds (phiIsing d (tildeBetaCIsing d) S)) :=
    (continuous_phiIsing_beta d S).tendsto _ |>.comp hb
  apply ge_of_tendsto' hphi
  intro n
  have hfrac : 0 < (1 : Real) / (n + 1) := by positivity
  have hb0 : 0 ≤ b n := by
    dsimp only [b]
    linarith
  have hbcrit : tildeBetaCIsing d < b n := by
    dsimp only [b]
    linarith
  exact si4_phiIsing_ge_one_above_tildeBc d (b n) hb0 hbdd hbcrit S hS

theorem isingFK_betaC_eq_tildeBetaCIsing
    {d : Nat} (hd : 2 ≤ d) :
    IsingFK.betaC (magnetization d) = tildeBetaCIsing d := by
  have hbdd := tildeBetaCIsingSet_bddAbove (d := d) hd
  have hcrit := tildeBetaCIsing_pos (d := d) hd
  have hsqrt : ∀ beta, tildeBetaCIsing d ≤ beta →
      Real.sqrt (1 - (tildeBetaCIsing d / beta) ^ 2) ≤
        magnetization d beta :=
    fun beta hbeta ↦
      sct_magnetization_meanfield_lower_bound_integrated d hbdd hcrit hbeta
  have hEq : Ising.betaC d = tildeBetaCIsing d :=
    bc_eq_ising_of_sqrt_and_susceptibility (d := d) (by omega) hsqrt
  exact (IsingFK.ising_betaC_eq_sup_betaC_of_two_le hd).symm.trans hEq

theorem phiIsing_ge_one_at_isingFK_betaC
    {d : Nat} (hd : 2 ≤ d) (S : Finset (Site d))
    (hS : Percolation.origin d ∈ S) :
    1 ≤ phiIsing d (IsingFK.betaC (magnetization d)) S := by
  rw [isingFK_betaC_eq_tildeBetaCIsing hd]
  exact phiIsing_ge_one_at_tildeBetaC d
    (tildeBetaCIsingSet_bddAbove (d := d) hd) S hS

end StatMech.Ising.Infrared
