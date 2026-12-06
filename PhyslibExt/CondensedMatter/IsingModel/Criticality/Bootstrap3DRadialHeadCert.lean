/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBlockPolyReflect

/-!
# Arbitrary-`Λ` Radial-Head, Isolated-Block, and Full 2D-Rectangle Verifier (`P46-C2b-5`)

Completes the arbitrary-`Λ` (`Λ = 3, 5, …, 15, …`) kernel-decidable verifier for
`not_isingMixedL_on_rect`:

1. **Section A (`FastCasimirTableCert`):** Pointwise zero-allocation `casimirRowRHSCoeffI` /
   `casimirRowExpectedCoeffI` and per-row `checkCasimirRowStepW` / `checkRpTableRowW`, allowing
   full `Λ = 15` (`S = 10^30`) 2D Casimir tables to verify row-by-row in seconds with zero
   `maxHeartbeats` or `maxRecDepth`.
2. **Section B (`SIntervalExt` & `TM2`):** Optimal 1-ULP `SInterval.divPos` / `SInterval.div`,
   zero-avoidance `SInterval.neZero`, dyadic repeated-squaring `Real.rpow` enclosure `isoKappaI`
   for `(4 * rhoCoord (1 / 2)) ^ (ds - de)`, and quadratic Taylor model arithmetic `TM2`
   (`c0 + c1 t + c2 t² + rem` on `t ∈ [0, h]`) with 3-coefficient quadratic Bernstein positivity
   (handling near-double zeros across continuous `Δ`-intervals).
3. **Section C (`RadialHeadTM2`):** Linear 1-fill crossing head identities and exact `TM2`
   reflection of `eqTable` / `eqLevelSum` (automatically certifying `EqPivotsSymNe`),
   `mixTable` / `mixRpCoeff` (automatically certifying `MixPivotsSymNe`), `radialPowTaylorRec`,
   `casimirTransverseTaylor`, and polynomial-in-`(a - a₀)` crossing contraction.
4. **Section D (`FullRectExclusionCert`):** Unified kernel-decidable checkers for identity (`hid`),
   isolated `(ε, σ)` (`hiso`, discharging both infinite tails via the extended cone), even
   continuum (`hE`), and odd continuum (`hO`), assembling into `not_isingMixedL_on_rect_of_cert`.
-/

@[expose] public section

open Set Filter Topology BigOperators

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open StatMech.Ising.Criticality.Bootstrap

/-! ## A. Fast Pointwise Per-Row Casimir Table Verification (`Λ = 15` Ready) -/

section FastCasimirTableCert

/-- Pointwise shifted lookup `(i, j)` of `casimirRowRHS` using pre-extracted neighbor `WPolyI`s
(`p1_m1, p1_m, p1_p1, p1_p2` from `row1` at `m-1, m, m+1, m+2`; `p2_p1, p2_p2` from `row2` at
`m+1, m+2`). Zero intermediate `WPolyI.ofFn` allocations. -/
def casimirRowRHSCoeffI (S : ℕ) (sI pI : SInterval) (q1 m : ℕ)
    (p1_m1 p1_m p1_p1 p1_p2 p2_p1 p2_p2 : WPolyI) (i j : ℕ) : SInterval :=
  let sp1I := sI.add (SInterval.ofInt S 1)
  let yy1 : ℤ := ((2 * q1 * (2 * q1 - 1) : ℕ) : ℤ)
  let twoq1 : ℤ := ((2 * q1 : ℕ) : ℤ)
  let twoq2 : ℤ := ((2 * (q1 - 1) : ℕ) : ℤ)
  let c1_m1 := if 1 ≤ m then p1_m1.coeff i j else SInterval.zero
  let c1_m := p1_m.coeff i j
  let c1_mC := if 0 < i then p1_m.coeff (i - 1) j else SInterval.zero
  let c1_p1 := p1_p1.coeff i j
  let c1_p2 := p1_p2.coeff i j
  let c2_p1 := p2_p1.coeff i j
  let c2_p2 := p2_p2.coeff i j
  let d2_10 := c1_p2.smulInt (((m + 2) * (m + 1) : ℕ) : ℤ)
  let d2_11 := if 1 ≤ m then c1_p1.smulInt ((((m - 1 + 2) * (m - 1 + 1)) : ℕ) : ℤ)
    else SInterval.zero
  let d2_12 := if 2 ≤ m then c1_m.smulInt ((((m - 2 + 2) * (m - 2 + 1)) : ℕ) : ℤ)
    else SInterval.zero
  let d2_13 := if 3 ≤ m then c1_m1.smulInt ((((m - 3 + 2) * (m - 3 + 1)) : ℕ) : ℤ)
    else SInterval.zero
  let d2_20 := c2_p2.smulInt (((m + 2) * (m + 1) : ℕ) : ℤ)
  let d2_21 := if 1 ≤ m then c2_p1.smulInt ((((m - 1 + 2) * (m - 1 + 1)) : ℕ) : ℤ)
    else SInterval.zero
  let d1_10 := c1_p1.smulInt ((m + 1 : ℕ) : ℤ)
  let d1_11 := if 1 ≤ m then c1_m.smulInt ((m - 1 + 1 : ℕ) : ℤ) else SInterval.zero
  let d1_12 := if 2 ≤ m then c1_m1.smulInt ((m - 2 + 1 : ℕ) : ℤ) else SInterval.zero
  let t1 := (d2_10.divNat 4).add (((d2_11.divNat 2).sub d2_12).sub (d2_13.smulInt 2))
  let t2 := d2_20.neg.sub (d2_21.smulInt 6)
  let t3 := (c1_m.neg.sub (c1_m1.smulInt 6)).smulInt yy1
  let t4 := ((d1_10.sub (d1_11.smulInt 4)).sub (d1_12.smulInt 12)).smulInt twoq1
  let t5 := (sp1I.smulInt (-8 * twoq1)).mul S ((c1_m.divNat 2).add c1_m1)
  let t6 := ((c1_m.divNat 2).sub c1_m1).smulInt (-2 * twoq1)
  let t7 := c2_p1.smulInt (-4 * twoq2 * ((m + 1 : ℕ) : ℤ))
  let u2c := (sp1I.smulInt (-4)).sub (SInterval.ofInt S 2)
  let t8 := u2c.mul S (((d1_10.divNat 4).add d1_11).add d1_12)
  let r2c := ((sp1I.smulInt (-4)).add (SInterval.ofInt S 2)).smulInt ((m + 1 : ℕ) : ℤ)
  let t9 := r2c.mul S c2_p1
  let t10 := ((((pI.smulInt 2).mul S c1_m).add c1_mC).add
    ((pI.smulInt 4).mul S c1_m1)).smulInt (-2)
  (((t1.add t2).add (t3.add t4)).add ((t5.add t6).add t7)).add ((t8.add t9).add t10)

/-- Pointwise expected `(i, j)` coefficient for entry `(q1 + 1, m)` of a 2D Casimir table,
reading pre-extracted neighbor `WPolyI`s from `row1`, `row2`, and `rowOut`. -/
def casimirRowExpectedCoeffI (S : ℕ) (sI pI : SInterval) (q1 m : ℕ)
    (p1_m1 p1_m p1_p1 p1_p2 p2_p1 p2_p2 o_m1 o_m2 o_m3 : WPolyI) (i j : ℕ) : SInterval :=
  let piv : ℕ := (q1 + 1) ^ 2
  let fm := (casimirRowRHSCoeffI S sI pI q1 m p1_m1 p1_m p1_p1 p1_p2 p2_p1 p2_p2 i j).neg.divNat
    piv
  match m with
  | 0 => fm
  | 1 => fm.sub ((o_m1.coeff i j).smulInt 2)
  | 2 => (fm.sub ((o_m1.coeff i j).smulInt 2)).add ((o_m2.coeff i j).smulInt 4)
  | _ + 3 =>
      ((fm.sub ((o_m1.coeff i j).smulInt 2)).add ((o_m2.coeff i j).smulInt 4)).add
        ((o_m3.coeff i j).smulInt 8)

/-- Depth-1 pointwise checker for row `0` against `diagW`. -/
def checkCasimirRow0W (L : ℕ) (diagW row0 : List WPolyI) : Bool :=
  (List.range (L + 1)).all fun m =>
    WPolyI.checkEncloses m (diagW.getD m WPolyI.zero) (row0.getD m WPolyI.zero)

/-- Depth-1 pointwise zero-allocation checker for ONE transverse row step `rowOut = row (q1 + 1)`
from `row1 = row q1` and `row2 = row (q1 - 1)` (pass `[]` when `q1 = 0`). -/
def checkCasimirRowStepW (S L : ℕ) (sI pI : SInterval) (q1 : ℕ)
    (row1 row2 rowOut : List WPolyI) : Bool :=
  (List.range (L - 2 * (q1 + 1) + 1)).all fun m =>
    let d := 2 * (q1 + 1) + m
    let q := rowOut.getD m WPolyI.zero
    let p1_m1 := if 1 ≤ m then row1.getD (m - 1) WPolyI.zero else WPolyI.zero
    let p1_m := row1.getD m WPolyI.zero
    let p1_p1 := row1.getD (m + 1) WPolyI.zero
    let p1_p2 := row1.getD (m + 2) WPolyI.zero
    let p2_p1 := row2.getD (m + 1) WPolyI.zero
    let p2_p2 := row2.getD (m + 2) WPolyI.zero
    let o_m1 := if 1 ≤ m then rowOut.getD (m - 1) WPolyI.zero else WPolyI.zero
    let o_m2 := if 2 ≤ m then rowOut.getD (m - 2) WPolyI.zero else WPolyI.zero
    let o_m3 := if 3 ≤ m then rowOut.getD (m - 3) WPolyI.zero else WPolyI.zero
    WPolyI.hasDegBound d q &&
    (List.range (d / 2 + 1)).all fun i =>
      (List.range (d + 1 - 2 * i)).all fun j =>
        (casimirRowExpectedCoeffI S sI pI q1 m p1_m1 p1_m p1_p1 p1_p2 p2_p1 p2_p2
          o_m1 o_m2 o_m3 i j).subset (q.coeff i j)

theorem checkCasimirRow0W_encloses {S L : ℕ} (hS : 0 < S)
    {diagW row0 : List WPolyI} {diagR : ℝ → ℝ → ℕ → ℝ}
    (hdiag : ∀ m ≤ L, WPolyEncloses S m (diagW.getD m WPolyI.zero) (fun C p => diagR C p m))
    (hchk : checkCasimirRow0W L diagW row0 = true) :
    ∀ m, 2 * 0 + m ≤ L →
      WPolyEncloses S (2 * 0 + m) (row0.getD m WPolyI.zero) (fun C p => diagR C p m) := by
  unfold checkCasimirRow0W at hchk
  simp only [List.all_eq_true, List.mem_range] at hchk
  intro m hm
  simpa using (hdiag m (by omega)).of_checkEncloses hS (hchk m (by omega))

private theorem evalWeightedPolyR_ext {d : ℕ} {a b : ℕ → ℕ → ℝ} (C p : ℝ)
    (h : ∀ i j, 2 * i + j ≤ d → a i j = b i j) :
    evalWeightedPolyR d a C p = evalWeightedPolyR d b C p := by
  unfold evalWeightedPolyR
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs with hij
  · rw [h i.1 j.1 hij]
  · rfl

private theorem evalWeightedPolyR_mono_zero {d1 d2 : ℕ} (hd : d1 ≤ d2) {a : ℕ → ℕ → ℝ} (C p : ℝ)
    (hz : ∀ i j, ¬ 2 * i + j ≤ d1 → a i j = 0) :
    evalWeightedPolyR d1 a C p = evalWeightedPolyR d2 a C p := by
  unfold evalWeightedPolyR
  rw [Fin.sum_univ_eq_sum_range (fun i => ∑ j : Fin (d1 + 1),
    if 2 * i + j.1 ≤ d1 then a i j.1 * (C ^ i * p ^ j.1) else 0)]
  rw [Fin.sum_univ_eq_sum_range (fun i => ∑ j : Fin (d2 + 1),
    if 2 * i + j.1 ≤ d2 then a i j.1 * (C ^ i * p ^ j.1) else 0)]
  have hsub1 : Finset.range (d1 / 2 + 1) ⊆ Finset.range (d2 / 2 + 1) :=
    Finset.range_mono (by omega)
  rw [← Finset.sum_subset hsub1]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.sum_univ_eq_sum_range (fun j =>
      if 2 * i + j ≤ d1 then a i j * (C ^ i * p ^ j) else 0)]
    rw [Fin.sum_univ_eq_sum_range (fun j =>
      if 2 * i + j ≤ d2 then a i j * (C ^ i * p ^ j) else 0)]
    have hsub2 : Finset.range (d1 + 1) ⊆ Finset.range (d2 + 1) :=
      Finset.range_mono (by omega)
    rw [← Finset.sum_subset hsub2]
    · refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h1 : 2 * i + j ≤ d1
      · have h2 : 2 * i + j ≤ d2 := by omega
        simp [h1, h2]
      · simp [h1, hz i j h1]
    · intro j _ hj
      simp only [Finset.mem_range] at hj
      have h1 : ¬ 2 * i + j ≤ d1 := by omega
      simp [hz i j h1]
  · intro i _ hi
    simp only [Finset.mem_range] at hi
    exact Finset.sum_eq_zero fun j _ => by
      have h1 : ¬ 2 * i + j.1 ≤ d1 := by omega
      simp [hz i j.1 h1]

private theorem evalWeightedPolyR_shiftC {d : ℕ} {a : ℕ → ℕ → ℝ} (C p : ℝ)
    (_hz : ∀ i j, ¬ 2 * i + j ≤ d → a i j = 0) :
    evalWeightedPolyR (d + 2) (fun i j => if 0 < i then a (i - 1) j else 0) C p =
      C * evalWeightedPolyR d a C p := by
  unfold evalWeightedPolyR
  rw [Fin.sum_univ_eq_sum_range (fun i => ∑ j : Fin (d + 2 + 1),
    if 2 * i + j.1 ≤ d + 2 then (if 0 < i then a (i - 1) j.1 else 0) * (C ^ i * p ^ j.1) else 0)]
  rw [Fin.sum_univ_eq_sum_range (fun i => ∑ j : Fin (d + 1),
    if 2 * i + j.1 ≤ d then a i j.1 * (C ^ i * p ^ j.1) else 0)]
  have hd2 : (d + 2) / 2 + 1 = (d / 2 + 1) + 1 := by omega
  have h0 : (∑ j : Fin (d + 2 + 1),
      if 2 * 0 + j.1 ≤ d + 2 then (if 0 < 0 then a (0 - 1) j.1 else 0) * (C ^ 0 * p ^ j.1)
      else 0) = 0 := by simp
  rw [hd2, Finset.sum_range_succ', h0, add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_eq_sum_range (fun j =>
    if 2 * (i + 1) + j ≤ d + 2 then
      (if 0 < i + 1 then a (i + 1 - 1) j else 0) * (C ^ (i + 1) * p ^ j)
    else 0)]
  rw [Fin.sum_univ_eq_sum_range (fun j =>
    if 2 * i + j ≤ d then a i j * (C ^ i * p ^ j) else 0), Finset.mul_sum]
  have hsub : Finset.range (d + 1) ⊆ Finset.range (d + 2 + 1) := Finset.range_mono (by omega)
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun j _ => ?_
    have hiff : 2 * (i + 1) + j ≤ d + 2 ↔ 2 * i + j ≤ d := by omega
    simp only [hiff, Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel]
    split_ifs
    · rw [pow_succ]; ring
    · ring
  · intro j _ hj
    simp only [Finset.mem_range] at hj
    have hgt : ¬ 2 * (i + 1) + j ≤ d + 2 := by omega
    simp [hgt]

private theorem wpolyEncloses_extract_zero {S d : ℕ} {P : WPolyI} {f : ℝ → ℝ → ℝ}
    (hP : WPolyEncloses S d P f) :
    ∃ a : ℕ → ℕ → ℝ,
      (∀ i j, ¬ 2 * i + j ≤ d → a i j = 0) ∧
      (∀ i j, (P.coeff i j).Mem S (a i j)) ∧
      ∀ C p : ℝ, f C p = evalWeightedPolyR d a C p := by
  rcases hP with ⟨hz, a, ha, hf⟩
  refine ⟨fun i j => if 2 * i + j ≤ d then a i j else 0,
    fun i j hij => by simp [hij], fun i j => ?_, fun C p => ?_⟩
  · by_cases h : 2 * i + j ≤ d
    · simp only [h, ↓reduceIte]; exact ha i j h
    · simp only [h, ↓reduceIte, hz i j h]; exact SInterval.mem_zero S
  · rw [hf C p]
    exact evalWeightedPolyR_ext C p fun i j hij => by simp [hij]

private theorem casimirRowRHSCoeffI_encloses {S L q1 m : ℕ} (hS : 0 < S)
    (hm : 2 * (q1 + 1) + m ≤ L)
    {sI pI : SInterval} {sVal pVal : ℝ} (hsI : sI.Mem S sVal) (hpI : pI.Mem S pVal)
    {row1I row2I : List WPolyI} {row1R row2R : ℝ → ℝ → ℕ → ℝ}
    (h1 : ∀ j, 2 * q1 + j ≤ L → WPolyEncloses S (2 * q1 + j) (row1I.getD j WPolyI.zero)
      (fun C p => row1R C p j))
    (h2 : ∀ j, 2 * (q1 - 1) + j ≤ L → WPolyEncloses S (2 * (q1 - 1) + j)
      (row2I.getD j WPolyI.zero) (fun C p => row2R C p j)) :
    let D := 2 * (q1 + 1) + m
    let p1_m1 := if 1 ≤ m then row1I.getD (m - 1) WPolyI.zero else WPolyI.zero
    let p1_m := row1I.getD m WPolyI.zero
    let p1_p1 := row1I.getD (m + 1) WPolyI.zero
    let p1_p2 := row1I.getD (m + 2) WPolyI.zero
    let p2_p1 := row2I.getD (m + 1) WPolyI.zero
    let p2_p2 := row2I.getD (m + 2) WPolyI.zero
    ∃ a : ℕ → ℕ → ℝ,
      (∀ i j, 2 * i + j ≤ D →
        (casimirRowRHSCoeffI S sI pI q1 m p1_m1 p1_m p1_p1 p1_p2 p2_p1 p2_p2 i j).Mem S (a i j)) ∧
      ∀ C p, casimirRowRHS C sVal pVal q1 (row1R C p) (row2R C p) m =
        evalWeightedPolyR D a C p := by
  intro D p1_m1 p1_m p1_p1 p1_p2 p2_p1 p2_p2
  have h1_m1 : WPolyEncloses S D p1_m1 (fun C p => shiftLookup (row1R C p) m 1 0) := by
    dsimp only [p1_m1]; unfold shiftLookup
    split_ifs with h
    · simpa using (h1 (m - 1) (by omega)).mono (by omega : 2 * q1 + (m - 1) ≤ D)
    · exact WPolyEncloses.zero S D
  have h1_m0 : WPolyEncloses S (2 * q1 + m) p1_m (fun C p => row1R C p m) := h1 m (by omega)
  have h1_p1 : WPolyEncloses S D p1_p1 (fun C p => row1R C p (m + 1)) :=
    (h1 (m + 1) (by omega)).mono (by omega)
  have h1_p2 : WPolyEncloses S D p1_p2 (fun C p => row1R C p (m + 2)) :=
    (h1 (m + 2) (by omega)).mono (by omega)
  have h2_p1 : WPolyEncloses S D p2_p1 (fun C p => row2R C p (m + 1)) :=
    (h2 (m + 1) (by omega)).mono (by omega)
  have h2_p2 : WPolyEncloses S D p2_p2 (fun C p => row2R C p (m + 2)) :=
    (h2 (m + 2) (by omega)).mono (by omega)
  obtain ⟨a1_m1, _, hm1_mem, hm1_ev⟩ := wpolyEncloses_extract_zero h1_m1
  obtain ⟨a1_m, hm0_z, hm0_mem, hm0_ev⟩ := wpolyEncloses_extract_zero h1_m0
  obtain ⟨a1_p1, _, hp1_mem, hp1_ev⟩ := wpolyEncloses_extract_zero h1_p1
  obtain ⟨a1_p2, _, hp2_mem, hp2_ev⟩ := wpolyEncloses_extract_zero h1_p2
  obtain ⟨a2_p1, _, h2p1_mem, h2p1_ev⟩ := wpolyEncloses_extract_zero h2_p1
  obtain ⟨a2_p2, _, h2p2_mem, h2p2_ev⟩ := wpolyEncloses_extract_zero h2_p2
  let sp1 : ℝ := sVal + 1
  let yy1 : ℝ := ((2 * q1 * (2 * q1 - 1) : ℕ) : ℝ)
  let twoq1 : ℝ := ((2 * q1 : ℕ) : ℝ)
  let twoq2 : ℝ := ((2 * (q1 - 1) : ℕ) : ℝ)
  let aRHS : ℕ → ℕ → ℝ := fun i j =>
    let c1_m1 := if 1 ≤ m then a1_m1 i j else 0
    let c1_m := a1_m i j
    let c1_mC := if 0 < i then a1_m (i - 1) j else 0
    let c1_p1 := a1_p1 i j
    let c1_p2 := a1_p2 i j
    let c2_p1 := a2_p1 i j
    let c2_p2 := a2_p2 i j
    let d2_10 := (((m + 2) * (m + 1) : ℕ) : ℝ) * c1_p2
    let d2_11 := if 1 ≤ m then ((((m - 1 + 2) * (m - 1 + 1)) : ℕ) : ℝ) * c1_p1 else 0
    let d2_12 := if 2 ≤ m then ((((m - 2 + 2) * (m - 2 + 1)) : ℕ) : ℝ) * c1_m else 0
    let d2_13 := if 3 ≤ m then ((((m - 3 + 2) * (m - 3 + 1)) : ℕ) : ℝ) * c1_m1 else 0
    let d2_20 := (((m + 2) * (m + 1) : ℕ) : ℝ) * c2_p2
    let d2_21 := if 1 ≤ m then ((((m - 1 + 2) * (m - 1 + 1)) : ℕ) : ℝ) * c2_p1 else 0
    let d1_10 := ((m + 1 : ℕ) : ℝ) * c1_p1
    let d1_11 := if 1 ≤ m then ((m - 1 + 1 : ℕ) : ℝ) * c1_m else 0
    let d1_12 := if 2 ≤ m then ((m - 2 + 1 : ℕ) : ℝ) * c1_m1 else 0
    let t1 := d2_10 / 4 + ((d2_11 / 2 - d2_12) - 2 * d2_13)
    let t2 := -d2_20 - 6 * d2_21
    let t3 := yy1 * (-c1_m - 6 * c1_m1)
    let t4 := twoq1 * ((d1_10 - 4 * d1_11) - 12 * d1_12)
    let t5 := (-8 * twoq1 * sp1) * (c1_m / 2 + c1_m1)
    let t6 := (-2 * twoq1) * (c1_m / 2 - c1_m1)
    let t7 := (-4 * twoq2 * ((m + 1 : ℕ) : ℝ)) * c2_p1
    let u2c := (-4) * sp1 - 2
    let t8 := u2c * ((d1_10 / 4 + d1_11) + d1_12)
    let r2c := ((m + 1 : ℕ) : ℝ) * ((-4) * sp1 + 2)
    let t9 := r2c * c2_p1
    let t10 := (-2) * (((2 * pVal) * c1_m + c1_mC) + (4 * pVal) * c1_m1)
    (((t1 + t2) + (t3 + t4)) + ((t5 + t6) + t7)) + ((t8 + t9) + t10)
  refine ⟨aRHS, ?_, ?_⟩
  · intro i j _
    unfold casimirRowRHSCoeffI
    dsimp only [aRHS, sp1, yy1, twoq1, twoq2]
    have hsp1 : (sI.add (SInterval.ofInt S 1)).Mem S (sVal + 1) :=
      SInterval.mem_add hsI (by simpa using SInterval.mem_ofInt hS 1)
    have hc1_m1 : (if 1 ≤ m then p1_m1.coeff i j else SInterval.zero).Mem S
        (if 1 ≤ m then a1_m1 i j else 0) := by
      split_ifs
      · exact hm1_mem i j
      · exact SInterval.mem_zero S
    have hc1_mC : (if 0 < i then p1_m.coeff (i - 1) j else SInterval.zero).Mem S
        (if 0 < i then a1_m (i - 1) j else 0) := by
      split_ifs
      · exact hm0_mem (i - 1) j
      · exact SInterval.mem_zero S
    have hd2_10 := SInterval.mem_smulInt (((m + 2) * (m + 1) : ℕ) : ℤ) (hp2_mem i j)
    have hd2_11 : (if 1 ≤ m then (p1_p1.coeff i j).smulInt
        (((m - 1 + 2) * (m - 1 + 1) : ℕ) : ℤ) else SInterval.zero).Mem S
        (if 1 ≤ m then (((m - 1 + 2) * (m - 1 + 1) : ℕ) : ℝ) * a1_p1 i j else 0) := by
      split_ifs
      · simpa [Int.cast_natCast] using
          SInterval.mem_smulInt (((m - 1 + 2) * (m - 1 + 1) : ℕ) : ℤ) (hp1_mem i j)
      · exact SInterval.mem_zero S
    have hd2_12 : (if 2 ≤ m then (p1_m.coeff i j).smulInt
        (((m - 2 + 2) * (m - 2 + 1) : ℕ) : ℤ) else SInterval.zero).Mem S
        (if 2 ≤ m then (((m - 2 + 2) * (m - 2 + 1) : ℕ) : ℝ) * a1_m i j else 0) := by
      split_ifs
      · simpa [Int.cast_natCast] using
          SInterval.mem_smulInt (((m - 2 + 2) * (m - 2 + 1) : ℕ) : ℤ) (hm0_mem i j)
      · exact SInterval.mem_zero S
    have hd2_13 : (if 3 ≤ m then (if 1 ≤ m then p1_m1.coeff i j else SInterval.zero).smulInt
        (((m - 3 + 2) * (m - 3 + 1) : ℕ) : ℤ) else SInterval.zero).Mem S
        (if 3 ≤ m then (((m - 3 + 2) * (m - 3 + 1) : ℕ) : ℝ) *
          (if 1 ≤ m then a1_m1 i j else 0) else 0) := by
      split_ifs
      · simpa [Int.cast_natCast] using
          SInterval.mem_smulInt (((m - 3 + 2) * (m - 3 + 1) : ℕ) : ℤ) (hm1_mem i j)
      · omega
      · exact SInterval.mem_zero S
    have hd2_20 := SInterval.mem_smulInt (((m + 2) * (m + 1) : ℕ) : ℤ) (h2p2_mem i j)
    have hd2_21 : (if 1 ≤ m then (p2_p1.coeff i j).smulInt
        (((m - 1 + 2) * (m - 1 + 1) : ℕ) : ℤ) else SInterval.zero).Mem S
        (if 1 ≤ m then (((m - 1 + 2) * (m - 1 + 1) : ℕ) : ℝ) * a2_p1 i j else 0) := by
      split_ifs
      · simpa [Int.cast_natCast] using
          SInterval.mem_smulInt (((m - 1 + 2) * (m - 1 + 1) : ℕ) : ℤ) (h2p1_mem i j)
      · exact SInterval.mem_zero S
    have hd1_10 := SInterval.mem_smulInt ((m + 1 : ℕ) : ℤ) (hp1_mem i j)
    have hd1_11 : (if 1 ≤ m then (p1_m.coeff i j).smulInt ((m - 1 + 1 : ℕ) : ℤ)
        else SInterval.zero).Mem S
        (if 1 ≤ m then ((m - 1 + 1 : ℕ) : ℝ) * a1_m i j else 0) := by
      split_ifs
      · simpa [Int.cast_natCast] using SInterval.mem_smulInt ((m - 1 + 1 : ℕ) : ℤ) (hm0_mem i j)
      · exact SInterval.mem_zero S
    have hd1_12 : (if 2 ≤ m then (if 1 ≤ m then p1_m1.coeff i j else SInterval.zero).smulInt
        ((m - 2 + 1 : ℕ) : ℤ) else SInterval.zero).Mem S
        (if 2 ≤ m then ((m - 2 + 1 : ℕ) : ℝ) * (if 1 ≤ m then a1_m1 i j else 0) else 0) := by
      split_ifs
      · simpa [Int.cast_natCast] using SInterval.mem_smulInt ((m - 2 + 1 : ℕ) : ℤ) (hm1_mem i j)
      · omega
      · exact SInterval.mem_zero S
    have ht1 := SInterval.mem_add (SInterval.mem_divNat hS hd2_10 (by decide : 0 < 4))
      (SInterval.mem_sub (SInterval.mem_sub (SInterval.mem_divNat hS hd2_11 (by decide : 0 < 2))
        hd2_12) (SInterval.mem_smulInt 2 hd2_13))
    have ht2 := SInterval.mem_sub (SInterval.mem_neg hd2_20) (SInterval.mem_smulInt 6 hd2_21)
    have ht3 := SInterval.mem_smulInt ((2 * q1 * (2 * q1 - 1) : ℕ) : ℤ)
      (SInterval.mem_sub (SInterval.mem_neg (hm0_mem i j)) (SInterval.mem_smulInt 6 hc1_m1))
    have ht4 := SInterval.mem_smulInt ((2 * q1 : ℕ) : ℤ)
      (SInterval.mem_sub (SInterval.mem_sub hd1_10 (SInterval.mem_smulInt 4 hd1_11))
        (SInterval.mem_smulInt 12 hd1_12))
    have ht5 := SInterval.mem_mul hS
      (SInterval.mem_smulInt (-8 * ((2 * q1 : ℕ) : ℤ)) hsp1)
      (SInterval.mem_add (SInterval.mem_divNat hS (hm0_mem i j) (by decide : 0 < 2)) hc1_m1)
    have ht6 := SInterval.mem_smulInt (-2 * ((2 * q1 : ℕ) : ℤ))
      (SInterval.mem_sub (SInterval.mem_divNat hS (hm0_mem i j) (by decide : 0 < 2)) hc1_m1)
    have ht7 := SInterval.mem_smulInt (-4 * ((2 * (q1 - 1) : ℕ) : ℤ) * ((m + 1 : ℕ) : ℤ))
      (h2p1_mem i j)
    have hu2 := SInterval.mem_sub (SInterval.mem_smulInt (-4) hsp1) (SInterval.mem_ofInt hS 2)
    have ht8 := SInterval.mem_mul hS hu2
      (SInterval.mem_add (SInterval.mem_add (SInterval.mem_divNat hS hd1_10 (by decide : 0 < 4))
        hd1_11) hd1_12)
    have hr2 := SInterval.mem_smulInt ((m + 1 : ℕ) : ℤ)
      (SInterval.mem_add (SInterval.mem_smulInt (-4) hsp1) (SInterval.mem_ofInt hS 2))
    have ht9 := SInterval.mem_mul hS hr2 (h2p1_mem i j)
    have ht10 := SInterval.mem_smulInt (-2)
      (SInterval.mem_add
        (SInterval.mem_add (SInterval.mem_mul hS (SInterval.mem_smulInt 2 hpI) (hm0_mem i j))
          hc1_mC)
        (SInterval.mem_mul hS (SInterval.mem_smulInt 4 hpI) hc1_m1))
    have hall := SInterval.mem_add
      (SInterval.mem_add (SInterval.mem_add (SInterval.mem_add ht1 ht2)
        (SInterval.mem_add ht3 ht4))
        (SInterval.mem_add (SInterval.mem_add ht5 ht6) ht7))
      (SInterval.mem_add (SInterval.mem_add ht8 ht9) ht10)
    convert hall using 1
    push_cast; ring
  · intro C p
    have hm0_evD : row1R C p m = evalWeightedPolyR D a1_m C p := by
      rw [hm0_ev C p]
      exact evalWeightedPolyR_mono_zero (by omega : 2 * q1 + m ≤ D) C p hm0_z
    have hm0_evC : C * row1R C p m =
        evalWeightedPolyR D (fun i j => if 0 < i then a1_m (i - 1) j else 0) C p := by
      rw [hm0_ev C p, ← evalWeightedPolyR_shiftC (d := 2 * q1 + m) C p hm0_z]
      have hDeq : 2 * q1 + m + 2 = D := by omega
      rw [hDeq]
    have h1m1_ev : (if 1 ≤ m then row1R C p (m - 1) else 0) =
        evalWeightedPolyR D (fun i j => if 1 ≤ m then a1_m1 i j else 0) C p := by
      by_cases h : 1 ≤ m
      · simp only [h, ↓reduceIte]
        simpa [shiftLookup, h] using hm1_ev C p
      · simp [h, evalWeightedPolyR]
    have hsh1_0 : shiftLookup (row1R C p) m 0 0 = evalWeightedPolyR D a1_m C p := by
      simpa [shiftLookup] using hm0_evD
    have hsh1_1 : shiftLookup (row1R C p) m 1 0 =
        evalWeightedPolyR D (fun i j => if 1 ≤ m then a1_m1 i j else 0) C p := by
      simpa [shiftLookup] using h1m1_ev
    have hd2_10_ev : shiftLookupD2 (row1R C p) m 0 =
        evalWeightedPolyR D (fun i j => (((m + 2) * (m + 1) : ℕ) : ℝ) * a1_p2 i j) C p := by
      simp only [shiftLookupD2, Nat.zero_le, ↓reduceIte, Nat.sub_zero, hp2_ev C p,
        evalWeightedPolyR, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    have hd2_11_ev : shiftLookupD2 (row1R C p) m 1 = evalWeightedPolyR D
        (fun i j => if 1 ≤ m then (((m - 1 + 2) * (m - 1 + 1) : ℕ) : ℝ) * a1_p1 i j else 0)
        C p := by
      unfold shiftLookupD2
      by_cases h : 1 ≤ m
      · have hidx : m - 1 + 2 = m + 1 := by omega
        simp only [h, ↓reduceIte, hidx, hp1_ev C p, evalWeightedPolyR, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        split_ifs
        · push_cast [Nat.cast_sub h]; ring
        · ring
      · simp [h, evalWeightedPolyR]
    have hd2_12_ev : shiftLookupD2 (row1R C p) m 2 = evalWeightedPolyR D
        (fun i j => if 2 ≤ m then (((m - 2 + 2) * (m - 2 + 1) : ℕ) : ℝ) * a1_m i j else 0)
        C p := by
      unfold shiftLookupD2
      by_cases h : 2 ≤ m
      · have hidx : m - 2 + 2 = m := by omega
        simp only [h, ↓reduceIte, hidx, hm0_evD, evalWeightedPolyR, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        split_ifs
        · push_cast [Nat.cast_sub h]; ring
        · ring
      · simp [h, evalWeightedPolyR]
    have hd2_13_ev : shiftLookupD2 (row1R C p) m 3 = evalWeightedPolyR D
        (fun i j => if 3 ≤ m then (((m - 3 + 2) * (m - 3 + 1) : ℕ) : ℝ) *
          (if 1 ≤ m then a1_m1 i j else 0) else 0) C p := by
      unfold shiftLookupD2
      by_cases h : 3 ≤ m
      · have h1m : 1 ≤ m := by omega
        have hidx : m - 3 + 2 = m - 1 := by omega
        have hrow : row1R C p (m - 1) = evalWeightedPolyR D a1_m1 C p := by
          simpa [shiftLookup, h1m] using hm1_ev C p
        simp only [h, h1m, ↓reduceIte, hidx, hrow, evalWeightedPolyR, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        split_ifs
        · push_cast [Nat.cast_sub h]; ring
        · ring
      · simp [h, evalWeightedPolyR]
    have hd2_20_ev : shiftLookupD2 (row2R C p) m 0 =
        evalWeightedPolyR D (fun i j => (((m + 2) * (m + 1) : ℕ) : ℝ) * a2_p2 i j) C p := by
      simp only [shiftLookupD2, Nat.zero_le, ↓reduceIte, Nat.sub_zero, h2p2_ev C p,
        evalWeightedPolyR, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    have hd2_21_ev : shiftLookupD2 (row2R C p) m 1 = evalWeightedPolyR D
        (fun i j => if 1 ≤ m then (((m - 1 + 2) * (m - 1 + 1) : ℕ) : ℝ) * a2_p1 i j else 0)
        C p := by
      unfold shiftLookupD2
      by_cases h : 1 ≤ m
      · have hidx : m - 1 + 2 = m + 1 := by omega
        simp only [h, ↓reduceIte, hidx, h2p1_ev C p, evalWeightedPolyR, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        split_ifs
        · push_cast [Nat.cast_sub h]; ring
        · ring
      · simp [h, evalWeightedPolyR]
    have hd1_10_ev : shiftLookupD1 (row1R C p) m 0 =
        evalWeightedPolyR D (fun i j => ((m + 1 : ℕ) : ℝ) * a1_p1 i j) C p := by
      simp only [shiftLookupD1, Nat.zero_le, ↓reduceIte, Nat.sub_zero, hp1_ev C p,
        evalWeightedPolyR, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    have hd1_11_ev : shiftLookupD1 (row1R C p) m 1 = evalWeightedPolyR D
        (fun i j => if 1 ≤ m then ((m - 1 + 1 : ℕ) : ℝ) * a1_m i j else 0) C p := by
      unfold shiftLookupD1
      by_cases h : 1 ≤ m
      · have hidx : m - 1 + 1 = m := by omega
        simp only [h, ↓reduceIte, hidx, hm0_evD, evalWeightedPolyR, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        split_ifs
        · ring
        · ring
      · simp [h, evalWeightedPolyR]
    have hd1_12_ev : shiftLookupD1 (row1R C p) m 2 = evalWeightedPolyR D
        (fun i j => if 2 ≤ m then ((m - 2 + 1 : ℕ) : ℝ) *
          (if 1 ≤ m then a1_m1 i j else 0) else 0) C p := by
      unfold shiftLookupD1
      by_cases h : 2 ≤ m
      · have h1m : 1 ≤ m := by omega
        have hidx : m - 2 + 1 = m - 1 := by omega
        have hrow : row1R C p (m - 1) = evalWeightedPolyR D a1_m1 C p := by
          simpa [shiftLookup, h1m] using hm1_ev C p
        simp only [h, h1m, ↓reduceIte, hidx, hrow, evalWeightedPolyR, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        split_ifs
        · ring
        · ring
      · simp [h, evalWeightedPolyR]
    have hCterm : (-2 : ℝ) * ((2 * pVal + C) * shiftLookup (row1R C p) m 0 0 +
        (4 * pVal) * shiftLookup (row1R C p) m 1 0) =
        (-2 : ℝ) * ((2 * pVal) * evalWeightedPolyR D a1_m C p +
          evalWeightedPolyR D (fun i j => if 0 < i then a1_m (i - 1) j else 0) C p +
          (4 * pVal) * evalWeightedPolyR D (fun i j => if 1 ≤ m then a1_m1 i j else 0) C p) := by
      rw [← hm0_evC, hsh1_0, hsh1_1, hm0_evD]; ring
    unfold casimirRowRHS
    dsimp only
    rw [hCterm, hd2_10_ev, hd2_11_ev, hd2_12_ev, hd2_13_ev, hd2_20_ev, hd2_21_ev,
      hd1_10_ev, hd1_11_ev, hd1_12_ev, hsh1_0, hsh1_1, h2p1_ev C p]
    simp only [evalWeightedPolyR, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    dsimp only [aRHS, sp1, yy1, twoq1, twoq2]
    split_ifs <;> ring

/-- **Soundness of per-row zero-allocation `checkCasimirRowStepW`:** verifies row `q1 + 1` of
`casimirTransversePair` given verified `row1` (row `q1`) and `row2` (row `q1 - 1`, or `[]` when
`q1 = 0`). Enables splitting full `Λ = 15` (`S = 10^30`) Casimir tables into 7 fast `by decide`
lemmas with zero `maxHeartbeats` and zero `maxRecDepth`. -/
theorem checkCasimirRowStepW_encloses {S L : ℕ} (hS : 0 < S)
    {sI pI : SInterval} {sVal pVal : ℝ} (hsI : sI.Mem S sVal) (hpI : pI.Mem S pVal)
    {diagR : ℝ → ℝ → ℕ → ℝ} {q1 : ℕ} {row1 row2 rowOut : List WPolyI}
    (h1 : ∀ m, 2 * q1 + m ≤ L →
      WPolyEncloses S (2 * q1 + m) (row1.getD m WPolyI.zero)
        (fun C p => (casimirTransversePair C sVal pVal (diagR C p) q1).1 m))
    (h2 : ∀ m, 2 * (q1 - 1) + m ≤ L →
      WPolyEncloses S (2 * (q1 - 1) + m) (row2.getD m WPolyI.zero)
        (fun C p => (casimirTransversePair C sVal pVal (diagR C p) q1).2 m))
    (hchk : checkCasimirRowStepW S L sI pI q1 row1 row2 rowOut = true) :
    ∀ m, 2 * (q1 + 1) + m ≤ L →
      WPolyEncloses S (2 * (q1 + 1) + m) (rowOut.getD m WPolyI.zero)
        (fun C p => (casimirTransversePair C sVal pVal (diagR C p) (q1 + 1)).1 m) := by
  unfold checkCasimirRowStepW at hchk
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true] at hchk
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    have hstep := hchk m (by omega)
    have hdeg := hstep.1
    have hsub := hstep.2
    obtain ⟨aRHS, haRHS_mem, haRHS_ev⟩ := casimirRowRHSCoeffI_encloses (L := L) hS hm hsI hpI h1 h2
    have hpiv_pos : 0 < (q1 + 1) ^ 2 := by positivity
    let aFm : ℕ → ℕ → ℝ := fun i j => -aRHS i j / (((q1 + 1) ^ 2 : ℕ) : ℝ)
    have haFm_mem : ∀ i j, 2 * i + j ≤ 2 * (q1 + 1) + m →
        ((casimirRowRHSCoeffI S sI pI q1 m
          (if 1 ≤ m then row1.getD (m - 1) WPolyI.zero else WPolyI.zero)
          (row1.getD m WPolyI.zero) (row1.getD (m + 1) WPolyI.zero)
          (row1.getD (m + 2) WPolyI.zero) (row2.getD (m + 1) WPolyI.zero)
          (row2.getD (m + 2) WPolyI.zero) i j).neg.divNat ((q1 + 1) ^ 2)).Mem S (aFm i j) :=
      fun i j hij => SInterval.mem_divNat hS (SInterval.mem_neg (haRHS_mem i j hij)) hpiv_pos
    have haFm_ev : ∀ C p,
        -casimirRowRHS C sVal pVal q1
          (casimirTransversePair C sVal pVal (diagR C p) q1).1
          (casimirTransversePair C sVal pVal (diagR C p) q1).2 m /
          (((q1 + 1 : ℕ) : ℝ) ^ 2) = evalWeightedPolyR (2 * (q1 + 1) + m) aFm C p := by
      intro C p
      rw [haRHS_ev C p]
      unfold evalWeightedPolyR aFm
      rw [div_eq_mul_inv, ← Finset.sum_neg_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_neg_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs
      · push_cast; ring
      · ring
    rcases m with _ | _ | _ | t
    · refine ⟨fun _ _ hij => WPolyI.coeff_eq_zero_of_hasDegBound hdeg hij, aFm, ?_, ?_⟩
      · intro i j hij
        exact SInterval.mem_of_subset hS (hsub i (by omega) j (by omega)) (haFm_mem i j hij)
      · intro C p
        simpa [casimirTransversePair, casimirSolveRow] using haFm_ev C p
    · have hc0 := (ih 0 (by omega) (by omega)).mono
        (by omega : 2 * (q1 + 1) + 0 ≤ 2 * (q1 + 1) + 1)
      obtain ⟨b0, _, hb0_mem, hb0_ev⟩ := wpolyEncloses_extract_zero hc0
      refine ⟨fun _ _ hij => WPolyI.coeff_eq_zero_of_hasDegBound hdeg hij,
        fun i j => aFm i j - 2 * b0 i j, ?_, ?_⟩
      · intro i j hij
        have hm' := SInterval.mem_sub (haFm_mem i j hij) (SInterval.mem_smulInt 2 (hb0_mem i j))
        have hsubij := hsub i (by omega) j (by omega)
        exact SInterval.mem_of_subset hS hsubij (by simpa [casimirRowExpectedCoeffI] using hm')
      · intro C p
        change -casimirRowRHS C sVal pVal q1 _ _ 1 / (((q1 + 1 : ℕ) : ℝ) ^ 2) -
          2 * (casimirTransversePair C sVal pVal (diagR C p) (q1 + 1)).1 0 = _
        rw [haFm_ev C p, hb0_ev C p]
        simp only [evalWeightedPolyR, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> ring
    · have hc0 := (ih 0 (by omega) (by omega)).mono
        (by omega : 2 * (q1 + 1) + 0 ≤ 2 * (q1 + 1) + 2)
      have hc1 := (ih 1 (by omega) (by omega)).mono
        (by omega : 2 * (q1 + 1) + 1 ≤ 2 * (q1 + 1) + 2)
      obtain ⟨b0, _, hb0_mem, hb0_ev⟩ := wpolyEncloses_extract_zero hc0
      obtain ⟨b1, _, hb1_mem, hb1_ev⟩ := wpolyEncloses_extract_zero hc1
      refine ⟨fun _ _ hij => WPolyI.coeff_eq_zero_of_hasDegBound hdeg hij,
        fun i j => (aFm i j - 2 * b1 i j) + 4 * b0 i j, ?_, ?_⟩
      · intro i j hij
        have hm' := SInterval.mem_add
          (SInterval.mem_sub (haFm_mem i j hij) (SInterval.mem_smulInt 2 (hb1_mem i j)))
          (SInterval.mem_smulInt 4 (hb0_mem i j))
        have hsubij := hsub i (by omega) j (by omega)
        exact SInterval.mem_of_subset hS hsubij (by simpa [casimirRowExpectedCoeffI] using hm')
      · intro C p
        change -casimirRowRHS C sVal pVal q1 _ _ 2 / (((q1 + 1 : ℕ) : ℝ) ^ 2) -
          2 * (casimirTransversePair C sVal pVal (diagR C p) (q1 + 1)).1 1 +
          4 * (casimirTransversePair C sVal pVal (diagR C p) (q1 + 1)).1 0 = _
        rw [haFm_ev C p, hb1_ev C p, hb0_ev C p]
        simp only [evalWeightedPolyR, Finset.mul_sum, ← Finset.sum_sub_distrib,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> ring
    · have hc0 := (ih t (by omega) (by omega)).mono
        (by omega : 2 * (q1 + 1) + t ≤ 2 * (q1 + 1) + (t + 3))
      have hc1 := (ih (t + 1) (by omega) (by omega)).mono
        (by omega : 2 * (q1 + 1) + (t + 1) ≤ 2 * (q1 + 1) + (t + 3))
      have hc2 := (ih (t + 2) (by omega) (by omega)).mono
        (by omega : 2 * (q1 + 1) + (t + 2) ≤ 2 * (q1 + 1) + (t + 3))
      obtain ⟨b0, _, hb0_mem, hb0_ev⟩ := wpolyEncloses_extract_zero hc0
      obtain ⟨b1, _, hb1_mem, hb1_ev⟩ := wpolyEncloses_extract_zero hc1
      obtain ⟨b2, _, hb2_mem, hb2_ev⟩ := wpolyEncloses_extract_zero hc2
      refine ⟨fun _ _ hij => WPolyI.coeff_eq_zero_of_hasDegBound hdeg hij,
        fun i j => ((aFm i j - 2 * b2 i j) + 4 * b1 i j) + 8 * b0 i j, ?_, ?_⟩
      · intro i j hij
        have hm' := SInterval.mem_add
          (SInterval.mem_add
            (SInterval.mem_sub (haFm_mem i j hij) (SInterval.mem_smulInt 2 (hb2_mem i j)))
            (SInterval.mem_smulInt 4 (hb1_mem i j)))
          (SInterval.mem_smulInt 8 (hb0_mem i j))
        have hsubij := hsub i (by omega) j (by omega)
        exact SInterval.mem_of_subset hS hsubij (by simpa [casimirRowExpectedCoeffI] using hm')
      · intro C p
        change -casimirRowRHS C sVal pVal q1 _ _ (t + 3) / (((q1 + 1 : ℕ) : ℝ) ^ 2) -
          2 * (casimirTransversePair C sVal pVal (diagR C p) (q1 + 1)).1 (t + 2) +
          4 * (casimirTransversePair C sVal pVal (diagR C p) (q1 + 1)).1 (t + 1) +
          8 * (casimirTransversePair C sVal pVal (diagR C p) (q1 + 1)).1 t = _
        rw [haFm_ev C p, hb2_ev C p, hb1_ev C p, hb0_ev C p]
        simp only [evalWeightedPolyR, Finset.mul_sum, ← Finset.sum_sub_distrib,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> ring

/-- Per-row witness checker for `rpTableW` (row `n` of `mul2DTaylor (vPowTaylor a) ddR`). -/
def checkRpTableRowW (S L n : ℕ) (halfδI : SInterval) (ddTableW : List (List WPolyI))
    (rpRow : List WPolyI) : Bool :=
  (List.range (L - 2 * n + 1)).all fun m =>
    WPolyI.checkEncloses (2 * n + m) (mul2DVFlatI S L halfδI ddTableW n m)
      (rpRow.getD m WPolyI.zero)

theorem checkRpTableRowW_encloses {S L n : ℕ} (hS : 0 < S) {halfδI : SInterval} {a : ℝ}
    (ha : halfδI.Mem S a) {ddTableW : List (List WPolyI)} {ddR : ℝ → ℝ → ℕ → ℕ → ℝ}
    (hdd : ∀ n' m', 2 * n' + m' ≤ L →
      WPolyEncloses S (2 * n' + m') ((ddTableW.getD n' []).getD m' WPolyI.zero)
        (fun C p => ddR C p n' m'))
    {rpRow : List WPolyI} (hchk : checkRpTableRowW S L n halfδI ddTableW rpRow = true) :
    ∀ m, 2 * n + m ≤ L →
      WPolyEncloses S (2 * n + m) (rpRow.getD m WPolyI.zero)
        (fun C p => mul2DTaylor (vPowTaylor a) (ddR C p) n m) := by
  unfold checkRpTableRowW at hchk
  simp only [List.all_eq_true, List.mem_range] at hchk
  intro m hm
  exact (mul2DVFlatI_encloses hS ha hdd hm).of_checkEncloses hS (hchk m (by omega))

end FastCasimirTableCert

/-! ## B. `SInterval` Division, Dyadic `rpow`, and Quadratic Taylor Models (`TM2`) -/

section SIntervalExtAndTM2

namespace SInterval

/-- Strict positivity test `0 < lo`. -/
def isPos (I : SInterval) : Bool := decide (0 < I.lo)

/-- Strict negativity test `hi < 0`. -/
def isNeg (I : SInterval) : Bool := decide (I.hi < 0)

/-- Zero-avoidance test `0 < lo ∨ hi < 0`. -/
def neZero (I : SInterval) : Bool := I.isPos || I.isNeg

theorem pos_of_isPos {S : ℕ} (hS : 0 < S) {I : SInterval} {x : ℝ}
    (hx : I.Mem S x) (h : I.isPos = true) : 0 < x := by
  have hlo : (0 : ℝ) < (I.lo : ℝ) := by exact_mod_cast of_decide_eq_true h
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  exact lt_of_lt_of_le (div_pos hlo hSR) hx.1

theorem neg_of_isNeg {S : ℕ} (hS : 0 < S) {I : SInterval} {x : ℝ}
    (hx : I.Mem S x) (h : I.isNeg = true) : x < 0 := by
  have hhi : (I.hi : ℝ) < 0 := by exact_mod_cast of_decide_eq_true h
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  exact lt_of_le_of_lt hx.2 (div_neg_of_neg_of_pos hhi hSR)

theorem ne_zero_of_neZero {S : ℕ} (hS : 0 < S) {I : SInterval} {x : ℝ}
    (hx : I.Mem S x) (h : I.neZero = true) : x ≠ 0 := by
  unfold neZero at h
  rcases Bool.or_eq_true_iff.mp h with hp | hn
  · exact (pos_of_isPos hS hx hp).ne'
  · exact (neg_of_isNeg hS hx hn).ne

/-- Forces a `ℕ` to an atomic kernel literal before passing to `k`. -/
def forceNat {α : Type _} (n : ℕ) (k : ℕ → α) : α :=
  match n with
  | 0 => k 0
  | m + 1 => k (m + 1)

@[simp] theorem forceNat_eq {α : Type _} (n : ℕ) (k : ℕ → α) :
    forceNat n k = k n := by
  cases n <;> rfl

/-- Forces a `ℤ` (including its underlying `ℕ` payload) to an atomic kernel literal. -/
def forceInt {α : Type _} (x : ℤ) (k : ℤ → α) : α :=
  match x with
  | Int.ofNat n => forceNat n fun n' => k (Int.ofNat n')
  | Int.negSucc n => forceNat n fun n' => k (Int.negSucc n')

@[simp] theorem forceInt_eq {α : Type _} (x : ℤ) (k : ℤ → α) :
    forceInt x k = k x := by
  cases x <;> simp only [forceInt, forceNat_eq]

/-- Forces an `SInterval`'s endpoints to atomic kernel literals before passing to `k`, turning
call-by-name kernel reduction into call-by-value with zero recomputation. -/
def strict {α : Type _} (I : SInterval) (k : SInterval → α) : α :=
  match I with
  | ⟨a, b⟩ => forceInt a fun a' => forceInt b fun b' => k ⟨a', b'⟩

@[simp] theorem strict_eq {α : Type _} (I : SInterval) (k : SInterval → α) :
    I.strict k = k I := by
  rcases I with ⟨a, b⟩
  simp only [strict, forceInt_eq]

/-- Forces every `SInterval` in a list to kernel literals before passing to `k`. -/
def strictList {α : Type _} : List SInterval → (List SInterval → α) → α
  | [], k => k []
  | I :: Is, k => I.strict fun I' => strictList Is fun Is' => k (I' :: Is')

@[simp] theorem strictList_eq {α : Type _} (l : List SInterval) (k : List SInterval → α) :
    strictList l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons I Is ih => simp only [strictList, strict_eq, ih]

/-- Forces every `SInterval` in a 2D list to kernel literals before passing to `k`. -/
def strictTable {α : Type _} : List (List SInterval) → (List (List SInterval) → α) → α
  | [], k => k []
  | r :: rs, k => strictList r fun r' => strictTable rs fun rs' => k (r' :: rs')

@[simp] theorem strictTable_eq {α : Type _} (t : List (List SInterval))
    (k : List (List SInterval) → α) : strictTable t k = k t := by
  induction t generalizing k with
  | nil => rfl
  | cons r rs ih => simp only [strictTable, strictList_eq, ih]

/-- Forces every `SInterval` in a 3D grid (such as `vPowPolyGridI`) to kernel literals. -/
def strictGrid {α : Type _} :
    List (List (List SInterval)) → (List (List (List SInterval)) → α) → α
  | [], k => k []
  | g :: gs, k => strictTable g fun g' => strictGrid gs fun gs' => k (g' :: gs')

@[simp] theorem strictGrid_eq {α : Type _} (g : List (List (List SInterval)))
    (k : List (List (List SInterval)) → α) : strictGrid g k = k g := by
  induction g generalizing k with
  | nil => rfl
  | cons r rs ih => simp only [strictGrid, strictTable_eq, ih]

/-- Optimal 1-ULP outward-rounded division `I / J` for a strictly positive divisor `0 < J.lo`. -/
def divPos (S : ℕ) (I J : SInterval) : SInterval :=
  I.strict fun I => J.strict fun J =>
    let loDen := if 0 ≤ I.lo then J.hi else J.lo
    let hiDen := if 0 ≤ I.hi then J.lo else J.hi
    ⟨(I.lo * (S : ℤ)).ediv loDen, (I.hi * (S : ℤ) + hiDen - 1).ediv hiDen⟩

/-- Optimal 1-ULP outward-rounded division `I / J` for any zero-avoiding divisor `J`. -/
def div (S : ℕ) (I J : SInterval) : SInterval :=
  I.strict fun I => J.strict fun J =>
    if 0 < J.lo then I.divPos S J
    else if J.hi < 0 then I.neg.divPos S J.neg
    else zero

private theorem ediv_le_div_pos (a b : ℤ) (hb : 0 < b) :
    ((a.ediv b : ℤ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hmod : 0 ≤ a.emod b := Int.emod_nonneg a hb.ne'
  have hmul : b * (a.ediv b) ≤ a := by
    have h : b * (a.ediv b) + a.emod b = a := Int.mul_ediv_add_emod a b
    omega
  have hmulR : (b : ℝ) * ((a.ediv b : ℤ) : ℝ) ≤ (a : ℝ) := by exact_mod_cast hmul
  rw [le_div_iff₀ hbR]; linarith

private theorem div_le_ediv_ceil_pos (a b : ℤ) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (((a + b - 1).ediv b : ℤ) : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  set c := a + b - 1
  have hmod : c.emod b < b := Int.emod_lt_of_pos c hb
  have hmul : a ≤ b * (c.ediv b) := by
    have h : b * (c.ediv b) + c.emod b = c := Int.mul_ediv_add_emod c b
    omega
  have hmulR : (a : ℝ) ≤ (b : ℝ) * ((c.ediv b : ℤ) : ℝ) := by exact_mod_cast hmul
  rw [div_le_iff₀ hbR]; linarith

theorem mem_divPos {S : ℕ} (hS : 0 < S) {I J : SInterval} {x y : ℝ}
    (hx : I.Mem S x) (hy : J.Mem S y) (hJ : 0 < J.lo) :
    (I.divPos S J).Mem S (x / y) := by
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hJloR : (0 : ℝ) < (J.lo : ℝ) := by exact_mod_cast hJ
  have hy_pos : 0 < y := lt_of_lt_of_le (div_pos hJloR hSR) hy.1
  have hJle : J.lo ≤ J.hi := by
    have : (J.lo : ℝ) / (S : ℝ) ≤ (J.hi : ℝ) / (S : ℝ) := le_trans hy.1 hy.2
    have h' : (J.lo : ℝ) ≤ (J.hi : ℝ) := by rwa [div_le_div_iff_of_pos_right hSR] at this
    exact_mod_cast h'
  have hJhi : 0 < J.hi := by omega
  have hJhiR : (0 : ℝ) < (J.hi : ℝ) := by exact_mod_cast hJhi
  have hSY_lo : (J.lo : ℝ) ≤ (S : ℝ) * y := by
    have := (div_le_iff₀ hSR).mp hy.1; linarith
  have hSY_hi : (S : ℝ) * y ≤ (J.hi : ℝ) := by
    have := (le_div_iff₀ hSR).mp hy.2; linarith
  have hSX_lo : (I.lo : ℝ) ≤ (S : ℝ) * x := by
    have := (div_le_iff₀ hSR).mp hx.1; linarith
  have hSX_hi : (S : ℝ) * x ≤ (I.hi : ℝ) := by
    have := (le_div_iff₀ hSR).mp hx.2; linarith
  unfold Mem divPos; simp only [strict_eq]
  constructor
  · by_cases hI0 : 0 ≤ I.lo
    · simp only [hI0, ↓reduceIte]
      have h1 := ediv_le_div_pos (I.lo * (S : ℤ)) J.hi hJhi
      have hI0R : (0 : ℝ) ≤ (I.lo : ℝ) := by exact_mod_cast hI0
      have h2 : ((I.lo * (S : ℤ) : ℤ) : ℝ) / (J.hi : ℝ) / (S : ℝ) ≤ x / y := by
        push_cast
        have heq : (I.lo : ℝ) * (S : ℝ) / (J.hi : ℝ) / (S : ℝ) = (I.lo : ℝ) / (J.hi : ℝ) := by
          field_simp [hSR.ne', hJhiR.ne']
        rw [heq, div_le_div_iff₀ hJhiR hy_pos]
        have h3 : (I.lo : ℝ) * ((S : ℝ) * y) ≤ (I.lo : ℝ) * (J.hi : ℝ) :=
          mul_le_mul_of_nonneg_left hSY_hi hI0R
        have h4 : (I.lo : ℝ) * (J.hi : ℝ) ≤ ((S : ℝ) * x) * (J.hi : ℝ) :=
          mul_le_mul_of_nonneg_right hSX_lo hJhiR.le
        nlinarith [hSR]
      exact le_trans (div_le_div_of_nonneg_right h1 hSR.le) h2
    · simp only [hI0, ↓reduceIte]
      have h1 := ediv_le_div_pos (I.lo * (S : ℤ)) J.lo hJ
      have hI0R : (I.lo : ℝ) < 0 := by exact_mod_cast lt_of_not_ge hI0
      have h2 : ((I.lo * (S : ℤ) : ℤ) : ℝ) / (J.lo : ℝ) / (S : ℝ) ≤ x / y := by
        push_cast
        have heq : (I.lo : ℝ) * (S : ℝ) / (J.lo : ℝ) / (S : ℝ) = (I.lo : ℝ) / (J.lo : ℝ) := by
          field_simp [hSR.ne', hJloR.ne']
        rw [heq, div_le_div_iff₀ hJloR hy_pos]
        have h3 : (I.lo : ℝ) * ((S : ℝ) * y) ≤ (I.lo : ℝ) * (J.lo : ℝ) :=
          mul_le_mul_of_nonpos_left hSY_lo hI0R.le
        have h4 : (I.lo : ℝ) * (J.lo : ℝ) ≤ ((S : ℝ) * x) * (J.lo : ℝ) :=
          mul_le_mul_of_nonneg_right hSX_lo hJloR.le
        nlinarith [hSR]
      exact le_trans (div_le_div_of_nonneg_right h1 hSR.le) h2
  · by_cases hI1 : 0 ≤ I.hi
    · simp only [hI1, ↓reduceIte]
      have h1 := div_le_ediv_ceil_pos (I.hi * (S : ℤ)) J.lo hJ
      have hI1R : (0 : ℝ) ≤ (I.hi : ℝ) := by exact_mod_cast hI1
      have h2 : x / y ≤ ((I.hi * (S : ℤ) : ℤ) : ℝ) / (J.lo : ℝ) / (S : ℝ) := by
        push_cast
        have heq : (I.hi : ℝ) * (S : ℝ) / (J.lo : ℝ) / (S : ℝ) = (I.hi : ℝ) / (J.lo : ℝ) := by
          field_simp [hSR.ne', hJloR.ne']
        rw [heq, div_le_div_iff₀ hy_pos hJloR]
        have h3 : ((S : ℝ) * x) * (J.lo : ℝ) ≤ (I.hi : ℝ) * (J.lo : ℝ) :=
          mul_le_mul_of_nonneg_right hSX_hi hJloR.le
        have h4 : (I.hi : ℝ) * (J.lo : ℝ) ≤ (I.hi : ℝ) * ((S : ℝ) * y) :=
          mul_le_mul_of_nonneg_left hSY_lo hI1R
        nlinarith [hSR]
      exact le_trans h2 (div_le_div_of_nonneg_right h1 hSR.le)
    · simp only [hI1, ↓reduceIte]
      have h1 := div_le_ediv_ceil_pos (I.hi * (S : ℤ)) J.hi hJhi
      have hI1R : (I.hi : ℝ) < 0 := by exact_mod_cast lt_of_not_ge hI1
      have h2 : x / y ≤ ((I.hi * (S : ℤ) : ℤ) : ℝ) / (J.hi : ℝ) / (S : ℝ) := by
        push_cast
        have heq : (I.hi : ℝ) * (S : ℝ) / (J.hi : ℝ) / (S : ℝ) = (I.hi : ℝ) / (J.hi : ℝ) := by
          field_simp [hSR.ne', hJhiR.ne']
        rw [heq, div_le_div_iff₀ hy_pos hJhiR]
        have h3 : ((S : ℝ) * x) * (J.hi : ℝ) ≤ (I.hi : ℝ) * (J.hi : ℝ) :=
          mul_le_mul_of_nonneg_right hSX_hi hJhiR.le
        have h4 : (I.hi : ℝ) * (J.hi : ℝ) ≤ (I.hi : ℝ) * ((S : ℝ) * y) :=
          mul_le_mul_of_nonpos_left hSY_hi hI1R.le
        nlinarith [hSR]
      exact le_trans h2 (div_le_div_of_nonneg_right h1 hSR.le)

theorem mem_div {S : ℕ} (hS : 0 < S) {I J : SInterval} {x y : ℝ}
    (hx : I.Mem S x) (hy : J.Mem S y) (hJ : J.neZero = true) :
    (I.div S J).Mem S (x / y) := by
  unfold div; simp only [strict_eq]
  by_cases hp : 0 < J.lo
  · simp only [hp, ↓reduceIte]; exact mem_divPos hS hx hy hp
  · simp only [hp, ↓reduceIte]
    unfold neZero isPos isNeg at hJ
    rcases Bool.or_eq_true_iff.mp hJ with h1 | h2
    · exact absurd (of_decide_eq_true h1) hp
    · have hn : J.hi < 0 := of_decide_eq_true h2
      simp only [hn, ↓reduceIte]
      have hmem := mem_divPos hS (mem_neg hx) (mem_neg hy) (by simp [neg]; omega)
      simpa [neg_div_neg_eq] using hmem

/-- Outward-rounded natural power `I ^ k`. -/
def pow (S : ℕ) (I : SInterval) : ℕ → SInterval
  | 0 => ofInt S 1
  | k + 1 => (pow S I k).mul S I

theorem mem_pow {S : ℕ} (hS : 0 < S) {I : SInterval} {x : ℝ} (hx : I.Mem S x) (k : ℕ) :
    (I.pow S k).Mem S (x ^ k) := by
  induction k with
  | zero => simpa [pow] using mem_ofInt hS 1
  | succ k ih => simpa [pow, pow_succ] using mem_mul hS ih hx

/-- Precomputed list `[I^0, I^1, …, I^n]` in `O(n)` multiplications. -/
def powList (S : ℕ) (I : SInterval) : ℕ → List SInterval
  | 0 => [ofInt S 1]
  | n + 1 =>
      let prev := powList S I n
      prev ++ [(prev.getD n zero).mul S I]

private theorem powList_spec (S : ℕ) (I : SInterval) (n : ℕ) :
    (powList S I n).length = n + 1 ∧
    ∀ k ≤ n, (powList S I n).getD k zero = I.pow S k := by
  induction n with
  | zero =>
    refine ⟨rfl, fun k hk => ?_⟩
    obtain rfl : k = 0 := by omega
    rfl
  | succ n ih =>
    obtain ⟨hlen, hget⟩ := ih
    refine ⟨by simp [powList, hlen], fun k hk => ?_⟩
    unfold powList; dsimp only
    by_cases hkn : k ≤ n
    · have hlt : k < (powList S I n).length := by omega
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
      simpa [List.getD_eq_getElem?_getD] using hget k hkn
    · obtain rfl : k = n + 1 := by omega
      rw [hget n le_rfl]
      simp only [List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by omega : (powList S I n).length ≤ n + 1), hlen,
        Nat.sub_self]
      rfl

theorem mem_powList {S : ℕ} (hS : 0 < S) {I : SInterval} {x : ℝ} (hx : I.Mem S x)
    {n k : ℕ} (hk : k ≤ n) : ((I.powList S n).getD k zero).Mem S (x ^ k) := by
  rw [(powList_spec S I n).2 k hk]
  exact mem_pow hS hx k

/-- Enclosure of `rhoCoord (1 / 2) = 3 - 2 √2` from `sqrt2I`. -/
def rhoHalf (S : ℕ) (sqrt2I : SInterval) : SInterval :=
  (ofInt S 3).sub (sqrt2I.smulInt 2)

theorem mem_rhoHalf {S : ℕ} (hS : 0 < S) {sqrt2I : SInterval}
    (h2 : sqrt2I.Mem S (Real.sqrt 2)) : (rhoHalf S sqrt2I).Mem S (rhoCoord (1 / 2)) := by
  rw [rhoCoord_half_eq]
  unfold rhoHalf
  simpa using mem_sub (mem_ofInt hS 3) (mem_smulInt 2 h2)

/-- Exact `SInterval` enclosure of `casimir3d Δ ℓ = Δ(Δ - 3) + ℓ(ℓ + 1)`. -/
def casimir3d (S : ℕ) (ΔI : SInterval) (ℓ : ℕ) : SInterval :=
  (ΔI.mul S (ΔI.sub (ofInt S 3))).add (ofInt S ((ℓ * (ℓ + 1) : ℕ) : ℤ))

theorem mem_casimir3d {S : ℕ} (hS : 0 < S) {ΔI : SInterval} {Δ : ℝ} (hΔ : ΔI.Mem S Δ) (ℓ : ℕ) :
    (casimir3d S ΔI ℓ).Mem S (Bootstrap3D.casimir3d Δ ℓ) := by
  unfold casimir3d Bootstrap3D.casimir3d
  have h1 := mem_mul hS hΔ (mem_sub hΔ (mem_ofInt hS 3))
  have h2 := mem_ofInt hS ((ℓ * (ℓ + 1) : ℕ) : ℤ)
  simpa [Int.cast_natCast, Nat.cast_mul, Nat.cast_add, Nat.cast_one] using mem_add h1 h2

end SInterval

/-! ### B.1. Dyadic Repeated-Squaring Enclosure for `(4 * rhoCoord (1 / 2)) ^ (ds - de)` -/

/-- Base `c = (4 * rhoCoord (1 / 2))⁻¹ = (3 + 2 √2) / 4 > 1` for the isolated `(ε, σ)` ratio. -/
noncomputable def isoBase : ℝ := (3 + 2 * Real.sqrt 2) / 4

theorem isoBase_eq_inv : isoBase = (4 * rhoCoord (1 / 2))⁻¹ := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hmul : isoBase * (4 * rhoCoord (1 / 2)) = 1 := by
    rw [isoBase, rhoCoord_half_eq]
    linear_combination (-4 : ℝ) * hsq
  exact eq_inv_of_mul_eq_one_left hmul

theorem one_lt_isoBase : 1 < isoBase := by
  have hs : 1 < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  unfold isoBase; linarith

/-- Certifies a table `roots = [r_0, r_1, …, r_M]` enclosing `isoBase ^ (1 / 2^k)` via `M` simple
integer squarings. -/
def checkDyadicRoots (S M : ℕ) (sqrt2I : SInterval) (roots : List SInterval) : Bool :=
  let c0 := ((SInterval.ofInt S 3).add (sqrt2I.smulInt 2)).divNat 4
  c0.subset (roots.getD 0 SInterval.zero) &&
  (List.range M).all fun k =>
    let rk := roots.getD k SInterval.zero
    let rn := roots.getD (k + 1) SInterval.zero
    decide (0 ≤ rn.lo) && decide (0 ≤ rn.hi) &&
    decide (rn.lo * rn.lo ≤ (S : ℤ) * rk.lo) &&
    decide ((S : ℤ) * rk.hi ≤ rn.hi * rn.hi)

theorem checkDyadicRoots_mem {S M : ℕ} (hS : 0 < S) {sqrt2I : SInterval}
    (h2 : sqrt2I.Mem S (Real.sqrt 2)) {roots : List SInterval}
    (hchk : checkDyadicRoots S M sqrt2I roots = true) :
    ∀ k ≤ M, (roots.getD k SInterval.zero).Mem S (isoBase ^ ((1 : ℝ) / (2 : ℝ) ^ k)) := by
  unfold checkDyadicRoots at hchk
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hchk
  have hc_pos : 0 < isoBase := lt_trans zero_lt_one one_lt_isoBase
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  intro k hk
  induction k with
  | zero =>
    have hc0 : (((SInterval.ofInt S 3).add (sqrt2I.smulInt 2)).divNat 4).Mem S isoBase := by
      unfold isoBase
      simpa using SInterval.mem_divNat hS
        (SInterval.mem_add (SInterval.mem_ofInt hS 3) (SInterval.mem_smulInt 2 h2))
        (by decide : 0 < 4)
    simpa using SInterval.mem_of_subset hS hchk.1 hc0
  | succ k ih =>
    have hprev := ih (by omega)
    have hstep := hchk.2 k (by omega)
    set rk := roots.getD k SInterval.zero
    set rn := roots.getD (k + 1) SInterval.zero
    set y : ℝ := isoBase ^ ((1 : ℝ) / (2 : ℝ) ^ (k + 1))
    have hy_pos : 0 < y := Real.rpow_pos_of_pos hc_pos _
    have hy_sq : y * y = isoBase ^ ((1 : ℝ) / (2 : ℝ) ^ k) := by
      rw [← sq, ← Real.rpow_natCast, ← Real.rpow_mul hc_pos.le]
      congr 1; rw [pow_succ]; push_cast; ring
    have hlo0 : (0 : ℝ) ≤ (rn.lo : ℝ) := by exact_mod_cast hstep.1.1.1
    have hhi0 : (0 : ℝ) ≤ (rn.hi : ℝ) := by exact_mod_cast hstep.1.1.2
    have hlo2 : (rn.lo : ℝ) * (rn.lo : ℝ) ≤ (S : ℝ) * (rk.lo : ℝ) := by exact_mod_cast hstep.1.2
    have hhi2 : (S : ℝ) * (rk.hi : ℝ) ≤ (rn.hi : ℝ) * (rn.hi : ℝ) := by exact_mod_cast hstep.2
    have hlo_div : ((rn.lo : ℝ) / (S : ℝ)) * ((rn.lo : ℝ) / (S : ℝ)) ≤ y * y := by
      rw [hy_sq]
      calc ((rn.lo : ℝ) / (S : ℝ)) * ((rn.lo : ℝ) / (S : ℝ))
          = (rn.lo : ℝ) * (rn.lo : ℝ) / ((S : ℝ) * (S : ℝ)) := by ring
        _ ≤ (S : ℝ) * (rk.lo : ℝ) / ((S : ℝ) * (S : ℝ)) :=
            div_le_div_of_nonneg_right hlo2 (by positivity)
        _ = (rk.lo : ℝ) / (S : ℝ) := by field_simp [hSR.ne']
        _ ≤ isoBase ^ ((1 : ℝ) / (2 : ℝ) ^ k) := hprev.1
    have hhi_div : y * y ≤ ((rn.hi : ℝ) / (S : ℝ)) * ((rn.hi : ℝ) / (S : ℝ)) := by
      rw [hy_sq]
      calc isoBase ^ ((1 : ℝ) / (2 : ℝ) ^ k)
          ≤ (rk.hi : ℝ) / (S : ℝ) := hprev.2
        _ = (S : ℝ) * (rk.hi : ℝ) / ((S : ℝ) * (S : ℝ)) := by field_simp [hSR.ne']
        _ ≤ (rn.hi : ℝ) * (rn.hi : ℝ) / ((S : ℝ) * (S : ℝ)) :=
            div_le_div_of_nonneg_right hhi2 (by positivity)
        _ = ((rn.hi : ℝ) / (S : ℝ)) * ((rn.hi : ℝ) / (S : ℝ)) := by ring
    refine ⟨?_, ?_⟩
    · by_contra hlt; push Not at hlt
      have h1 : 0 ≤ (rn.lo : ℝ) / (S : ℝ) := div_nonneg hlo0 hSR.le
      nlinarith
    · by_contra hlt; push Not at hlt
      have h1 : 0 ≤ (rn.hi : ℝ) / (S : ℝ) := div_nonneg hhi0 hSR.le
      nlinarith

/-- Binary fractional product `∏_{k=0}^{j-1} (if bit k of m then roots[M - k] else 1)` enclosing
`isoBase ^ ((m % 2^j) / 2^M)`. -/
def dyadicFracPowI (S M : ℕ) (roots : List SInterval) (m : ℕ) : ℕ → SInterval
  | 0 => SInterval.ofInt S 1
  | j + 1 =>
      let prev := dyadicFracPowI S M roots m j
      if (m / 2 ^ j) % 2 == 1 then prev.mul S (roots.getD (M - j) SInterval.zero)
      else prev

private theorem dyadicFracPowI_mem {S M : ℕ} (hS : 0 < S) {roots : List SInterval}
    (hroots : ∀ k ≤ M, (roots.getD k SInterval.zero).Mem S (isoBase ^ ((1 : ℝ) / (2 : ℝ) ^ k)))
    (m : ℕ) : ∀ j ≤ M,
      (dyadicFracPowI S M roots m j).Mem S (isoBase ^ (((m % 2 ^ j : ℕ) : ℝ) / (2 : ℝ) ^ M)) := by
  have hc_pos : 0 < isoBase := lt_trans zero_lt_one one_lt_isoBase
  intro j hj
  induction j with
  | zero =>
    unfold dyadicFracPowI
    simp only [pow_zero, Nat.mod_one, Nat.cast_zero, zero_div, Real.rpow_zero]
    simpa using SInterval.mem_ofInt hS 1
  | succ j ih =>
    have hprev := ih (by omega)
    have hbit : m % 2 ^ (j + 1) = m % 2 ^ j + ((m / 2 ^ j) % 2) * 2 ^ j := by
      have hdiv := Nat.div_add_mod m (2 ^ j)
      have hmod2 := Nat.div_add_mod (m / 2 ^ j) 2
      have hpow : 2 ^ (j + 1) = 2 ^ j * 2 := by ring
      have hlt : m % 2 ^ j + (m / 2 ^ j) % 2 * 2 ^ j < 2 ^ (j + 1) := by
        have h1 : m % 2 ^ j < 2 ^ j := Nat.mod_lt m (by positivity)
        have h2 : (m / 2 ^ j) % 2 ≤ 1 := by omega
        have h3 : (m / 2 ^ j) % 2 * 2 ^ j ≤ 1 * 2 ^ j := Nat.mul_le_mul_right (2 ^ j) h2
        omega
      have heq : m = 2 ^ (j + 1) * ((m / 2 ^ j) / 2) +
          (m % 2 ^ j + (m / 2 ^ j) % 2 * 2 ^ j) := by
        calc m = 2 ^ j * (m / 2 ^ j) + m % 2 ^ j := hdiv.symm
          _ = 2 ^ j * (2 * ((m / 2 ^ j) / 2) + (m / 2 ^ j) % 2) + m % 2 ^ j := by rw [hmod2]
          _ = 2 ^ (j + 1) * ((m / 2 ^ j) / 2) + (m % 2 ^ j + (m / 2 ^ j) % 2 * 2 ^ j) := by
              rw [hpow]; ring
      conv_lhs => rw [heq]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    unfold dyadicFracPowI; dsimp only
    by_cases hb : (m / 2 ^ j) % 2 = 1
    · simp only [hb, beq_self_eq_true, ↓reduceIte]
      have hrt := hroots (M - j) (by omega)
      have hmul := SInterval.mem_mul hS hprev hrt
      convert hmul using 1
      rw [← Real.rpow_add hc_pos, hbit, hb, one_mul]
      congr 1
      have hpowM : (2 : ℝ) ^ M = (2 : ℝ) ^ (M - j) * (2 : ℝ) ^ j := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      push_cast; rw [hpowM]; field_simp
    · have hb0 : (m / 2 ^ j) % 2 = 0 := by omega
      simp only [hb0, beq_iff_eq, zero_ne_one, ↓reduceIte]
      simpa [hbit, hb0] using hprev

/-- Dyadic rational power `isoBase ^ (m / 2^M)` in `SInterval` for any `m : ℕ`. -/
def dyadicPowI (S M : ℕ) (roots : List SInterval) (m : ℕ) : SInterval :=
  let q := m / 2 ^ M
  ((roots.getD 0 SInterval.zero).pow S q).mul S (dyadicFracPowI S M roots m M)

theorem dyadicPowI_mem {S M : ℕ} (hS : 0 < S) {roots : List SInterval}
    (hroots : ∀ k ≤ M, (roots.getD k SInterval.zero).Mem S (isoBase ^ ((1 : ℝ) / (2 : ℝ) ^ k)))
    (m : ℕ) : (dyadicPowI S M roots m).Mem S (isoBase ^ ((m : ℝ) / (2 : ℝ) ^ M)) := by
  have hc_pos : 0 < isoBase := lt_trans zero_lt_one one_lt_isoBase
  have hq : ((roots.getD 0 SInterval.zero).pow S (m / 2 ^ M)).Mem S (isoBase ^ (m / 2 ^ M)) :=
    SInterval.mem_pow hS (by simpa using hroots 0 (Nat.zero_le M)) _
  have hf := dyadicFracPowI_mem hS hroots m M le_rfl
  have hmul := SInterval.mem_mul hS hq hf
  unfold dyadicPowI; dsimp only
  convert hmul using 1
  rw [← Real.rpow_natCast isoBase (m / 2 ^ M), ← Real.rpow_add hc_pos]
  congr 1
  have hdm : m = 2 ^ M * (m / 2 ^ M) + m % 2 ^ M := (Nat.div_add_mod m (2 ^ M)).symm
  have hdmR : (m : ℝ) = (2 : ℝ) ^ M * ((m / 2 ^ M : ℕ) : ℝ) + ((m % 2 ^ M : ℕ) : ℝ) := by
    exact_mod_cast hdm
  rw [hdmR]; field_simp

/-- Uniform 2D-rectangle enclosure of `(4 * rhoCoord (1 / 2)) ^ (ds - de)` for `ds ≤ de`
(`sHiN ≤ eLoN`) via dyadic squaring. -/
def isoKappaI (S M : ℕ) (roots : List SInterval) (sLoN sHiN eLoN eHiN : ℤ) (Dr : ℕ) :
    SInterval :=
  let p2 : ℤ := ((2 ^ M : ℕ) : ℤ)
  let mLo := ((eLoN - sHiN) * p2).ediv (Dr : ℤ)
  let mHi := ((eHiN - sLoN) * p2 + (Dr : ℤ) - 1).ediv (Dr : ℤ)
  ⟨(dyadicPowI S M roots mLo.toNat).lo, (dyadicPowI S M roots mHi.toNat).hi⟩

theorem isoKappaI_mem {S M : ℕ} (hS : 0 < S) {sqrt2I : SInterval}
    (h2 : sqrt2I.Mem S (Real.sqrt 2)) {roots : List SInterval}
    (hroots : checkDyadicRoots S M sqrt2I roots = true)
    {sLoN sHiN eLoN eHiN : ℤ} {Dr : ℕ} (hDr : 0 < Dr) (hle : sHiN ≤ eLoN)
    {ds de : ℝ}
    (hs0 : (sLoN : ℝ) / (Dr : ℝ) ≤ ds) (hs1 : ds ≤ (sHiN : ℝ) / (Dr : ℝ))
    (he0 : (eLoN : ℝ) / (Dr : ℝ) ≤ de) (he1 : de ≤ (eHiN : ℝ) / (Dr : ℝ)) :
    (isoKappaI S M roots sLoN sHiN eLoN eHiN Dr).Mem S ((4 * rhoCoord (1 / 2)) ^ (ds - de)) := by
  have hrt := checkDyadicRoots_mem hS h2 hroots
  have hDrR : (0 : ℝ) < (Dr : ℝ) := by exact_mod_cast hDr
  have hp2_pos : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
  have hbase_eq : (4 * rhoCoord (1 / 2)) ^ (ds - de) = isoBase ^ (de - ds) := by
    rw [isoBase_eq_inv, Real.inv_rpow four_rhoCoord_half_pos.le, ← Real.rpow_neg
      four_rhoCoord_half_pos.le]
    congr 1; ring
  rw [hbase_eq]
  set p2 : ℤ := ((2 ^ M : ℕ) : ℤ)
  set mLo := ((eLoN - sHiN) * p2).ediv (Dr : ℤ)
  set mHi := ((eHiN - sLoN) * p2 + (Dr : ℤ) - 1).ediv (Dr : ℤ)
  have hmLo_nn : 0 ≤ mLo := Int.ediv_nonneg (mul_nonneg (by omega) (by positivity)) (by omega)
  have hge0 : 0 ≤ eHiN - sLoN := by
    have h1 : (sLoN : ℝ) ≤ (sHiN : ℝ) := by
      have : (sLoN : ℝ) / (Dr : ℝ) ≤ (sHiN : ℝ) / (Dr : ℝ) := le_trans hs0 hs1
      rwa [div_le_div_iff_of_pos_right hDrR] at this
    have h2 : (eLoN : ℝ) ≤ (eHiN : ℝ) := by
      have : (eLoN : ℝ) / (Dr : ℝ) ≤ (eHiN : ℝ) / (Dr : ℝ) := le_trans he0 he1
      rwa [div_le_div_iff_of_pos_right hDrR] at this
    have h1Z : sLoN ≤ sHiN := by exact_mod_cast h1
    have h2Z : eLoN ≤ eHiN := by exact_mod_cast h2
    omega
  have hmHi_nn : 0 ≤ mHi := Int.ediv_nonneg (by
    have h1 : 0 ≤ (eHiN - sLoN) * p2 := mul_nonneg hge0 (by positivity)
    omega) (by omega)
  have hmLo_cast : ((mLo.toNat : ℕ) : ℝ) = (mLo : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hmLo_nn
  have hmHi_cast : ((mHi.toNat : ℕ) : ℝ) = (mHi : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hmHi_nn
  have hexp_lo : ((mLo.toNat : ℕ) : ℝ) / (2 : ℝ) ^ M ≤ de - ds := by
    rw [hmLo_cast]
    have h1 := SInterval.ediv_le_div_pos ((eLoN - sHiN) * p2) (Dr : ℤ) (by omega)
    have h2 : (mLo : ℝ) / (2 : ℝ) ^ M ≤ ((eLoN : ℝ) - (sHiN : ℝ)) / (Dr : ℝ) := by
      rw [div_le_div_iff₀ hp2_pos hDrR]
      have h1' : (mLo : ℝ) * (Dr : ℝ) ≤ (((eLoN - sHiN) * p2 : ℤ) : ℝ) :=
        (le_div_iff₀ hDrR).mp h1
      have hp2R : (((eLoN - sHiN) * p2 : ℤ) : ℝ) = ((eLoN : ℝ) - (sHiN : ℝ)) * (2 : ℝ) ^ M := by
        dsimp only [p2]; push_cast; ring
      linarith
    have h3 : ((eLoN : ℝ) - (sHiN : ℝ)) / (Dr : ℝ) =
        (eLoN : ℝ) / (Dr : ℝ) - (sHiN : ℝ) / (Dr : ℝ) := sub_div _ _ _
    linarith
  have hexp_hi : de - ds ≤ ((mHi.toNat : ℕ) : ℝ) / (2 : ℝ) ^ M := by
    rw [hmHi_cast]
    have h1 := SInterval.div_le_ediv_ceil_pos ((eHiN - sLoN) * p2) (Dr : ℤ) (by omega)
    have h2 : ((eHiN : ℝ) - (sLoN : ℝ)) / (Dr : ℝ) ≤ (mHi : ℝ) / (2 : ℝ) ^ M := by
      rw [div_le_div_iff₀ hDrR hp2_pos]
      have h1' : (((eHiN - sLoN) * p2 : ℤ) : ℝ) ≤ (mHi : ℝ) * (Dr : ℝ) :=
        (div_le_iff₀ hDrR).mp h1
      have hp2R : (((eHiN - sLoN) * p2 : ℤ) : ℝ) = ((eHiN : ℝ) - (sLoN : ℝ)) * (2 : ℝ) ^ M := by
        dsimp only [p2]; push_cast; ring
      linarith
    have h3 : ((eHiN : ℝ) - (sLoN : ℝ)) / (Dr : ℝ) =
        (eHiN : ℝ) / (Dr : ℝ) - (sLoN : ℝ) / (Dr : ℝ) := sub_div _ _ _
    linarith
  have hmemLo := dyadicPowI_mem hS hrt mLo.toNat
  have hmemHi := dyadicPowI_mem hS hrt mHi.toNat
  have hmonLo := Real.rpow_le_rpow_of_exponent_le one_lt_isoBase.le hexp_lo
  have hmonHi := Real.rpow_le_rpow_of_exponent_le one_lt_isoBase.le hexp_hi
  exact ⟨le_trans hmemLo.1 hmonLo, le_trans hmonHi hmemHi.2⟩

/-! ### B.2. Quadratic Taylor Model Arithmetic (`TM2`) with Quadratic Bernstein Positivity -/

/-- Quadratic Taylor model on `t ∈ [0, h]`: represents `f(t) = a₀ + a₁ t + a₂ t² + r(t)` with
`a₀ ∈ c0`, `a₁ ∈ c1`, `a₂ ∈ c2`, and `r(t) ∈ rem` for all `0 ≤ t ≤ h`. -/
structure TM2 where
  c0 : SInterval
  c1 : SInterval
  c2 : SInterval
  rem : SInterval
  deriving DecidableEq, Repr

namespace TM2

/-- Soundness predicate for a quadratic Taylor model on `[0, h]`. -/
def Mem (S : ℕ) (h : ℝ) (M : TM2) (f : ℝ → ℝ) : Prop :=
  ∃ a0 a1 a2 : ℝ,
    M.c0.Mem S a0 ∧ M.c1.Mem S a1 ∧ M.c2.Mem S a2 ∧
    ∀ t : ℝ, 0 ≤ t → t ≤ h → M.rem.Mem S (f t - (a0 + a1 * t + a2 * t ^ 2))

/-- Forces all four `SInterval` fields of a `TM2` to kernel literals before passing to `k`. -/
def strict {α : Type _} (M : TM2) (k : TM2 → α) : α :=
  match M with
  | ⟨c0, c1, c2, rem⟩ =>
      c0.strict fun c0' => c1.strict fun c1' => c2.strict fun c2' => rem.strict fun rem' =>
        k ⟨c0', c1', c2', rem'⟩

@[simp] theorem strict_eq {α : Type _} (M : TM2) (k : TM2 → α) :
    M.strict k = k M := by
  rcases M with ⟨c0, c1, c2, rem⟩
  simp only [strict, SInterval.strict_eq]

/-- Forces every `TM2` in a list to kernel literals before passing to `k`. -/
def strictList {α : Type _} : List TM2 → (List TM2 → α) → α
  | [], k => k []
  | m :: ms, k => m.strict fun m' => strictList ms fun ms' => k (m' :: ms')

@[simp] theorem strictList_eq {α : Type _} (l : List TM2) (k : List TM2 → α) :
    strictList l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons m ms ih => simp only [strictList, strict_eq, ih]

/-- Forces every `TM2` in a 2D table to kernel literals before passing to `k`. -/
def strictTable {α : Type _} : List (List TM2) → (List (List TM2) → α) → α
  | [], k => k []
  | r :: rs, k => strictList r fun r' => strictTable rs fun rs' => k (r' :: rs')

@[simp] theorem strictTable_eq {α : Type _} (t : List (List TM2)) (k : List (List TM2) → α) :
    strictTable t k = k t := by
  induction t generalizing k with
  | nil => rfl
  | cons r rs ih => simp only [strictTable, strictList_eq, ih]

def zero : TM2 := ⟨SInterval.zero, SInterval.zero, SInterval.zero, SInterval.zero⟩

def const (cI : SInterval) : TM2 := ⟨cI, SInterval.zero, SInterval.zero, SInterval.zero⟩

def ofInt (S : ℕ) (c : ℤ) : TM2 := const (SInterval.ofInt S c)

/-- Affine variable `t ↦ x0 + t`. -/
def var (S : ℕ) (x0I : SInterval) : TM2 :=
  ⟨x0I, SInterval.ofInt S 1, SInterval.zero, SInterval.zero⟩

def neg (M : TM2) : TM2 := ⟨M.c0.neg, M.c1.neg, M.c2.neg, M.rem.neg⟩

def add (M N : TM2) : TM2 :=
  ⟨M.c0.add N.c0, M.c1.add N.c1, M.c2.add N.c2, M.rem.add N.rem⟩

def sub (M N : TM2) : TM2 :=
  ⟨M.c0.sub N.c0, M.c1.sub N.c1, M.c2.sub N.c2, M.rem.sub N.rem⟩

def smulInt (c : ℤ) (M : TM2) : TM2 :=
  ⟨M.c0.smulInt c, M.c1.smulInt c, M.c2.smulInt c, M.rem.smulInt c⟩

def divNat (M : TM2) (d : ℕ) : TM2 :=
  ⟨M.c0.divNat d, M.c1.divNat d, M.c2.divNat d, M.rem.divNat d⟩

def smulI (S : ℕ) (cI : SInterval) (M : TM2) : TM2 :=
  cI.strict fun cI => M.strict fun M =>
    ⟨cI.mul S M.c0, cI.mul S M.c1, cI.mul S M.c2, cI.mul S M.rem⟩

/-- Enclosure of `[0, h]` given `hS` enclosing `h ≥ 0`. -/
def hBox (hS : SInterval) : SInterval := ⟨0, hS.hi⟩

/-- Range of the quadratic polynomial part `a0 + a1 t + a2 t²` on `t ∈ [0, h]`. -/
def polyRange (S : ℕ) (hS : SInterval) (M : TM2) : SInterval :=
  (hBox hS).strict fun hb => (hb.mul S hb).strict fun hb2 =>
    M.c0.add ((M.c1.mul S hb).add (M.c2.mul S hb2))

/-- Range enclosure of `f(t)` on `t ∈ [0, h]`. -/
def range (S : ℕ) (hS : SInterval) (M : TM2) : SInterval :=
  (M.polyRange S hS).add M.rem

/-- Exact quadratic Taylor multiplication on `t ∈ [0, h]`, pushing degree `3, 4` and remainder
products into `rem` (`O(h³)`). -/
def mul (S : ℕ) (hS : SInterval) (M N : TM2) : TM2 :=
  M.strict fun M => N.strict fun N =>
    (hBox hS).strict fun hb => (hb.mul S hb).strict fun hb2 =>
      (hb2.mul S hb).strict fun hb3 => (hb2.mul S hb2).strict fun hb4 =>
        let c0 := M.c0.mul S N.c0
        let c1 := (M.c0.mul S N.c1).add (M.c1.mul S N.c0)
        let c2 := ((M.c0.mul S N.c2).add (M.c1.mul S N.c1)).add (M.c2.mul S N.c0)
        let d3 := ((M.c1.mul S N.c2).add (M.c2.mul S N.c1)).mul S hb3
        let d4 := (M.c2.mul S N.c2).mul S hb4
        let rM := M.rem.mul S (N.polyRange S hS)
        let rN := (M.polyRange S hS).mul S N.rem
        let rMN := M.rem.mul S N.rem
        ⟨c0, c1, c2, (((d3.add d4).add rM).add rN).add rMN⟩

/-- Exact quadratic Taylor division `M / N` on `t ∈ [0, h]` when `N.c0.neZero` and
`(N.range S hS).neZero`, achieving `O(h³)` remainder without `q0 * b0 - a0` ULP blowup. -/
def div (S : ℕ) (hS : SInterval) (M N : TM2) : TM2 :=
  M.strict fun M => N.strict fun N =>
    (hBox hS).strict fun hb => (hb.mul S hb).strict fun hb2 =>
      (hb2.mul S hb).strict fun hb3 => (hb2.mul S hb2).strict fun hb4 =>
        (M.c0.div S N.c0).strict fun q0 =>
          ((M.c1.sub (q0.mul S N.c1)).div S N.c0).strict fun q1 =>
            (((M.c2.sub (q0.mul S N.c2)).sub (q1.mul S N.c1)).div S N.c0).strict fun q2 =>
              let qPoly : TM2 := ⟨q0, q1, q2, SInterval.zero⟩
              let qRange := qPoly.polyRange S hS
              let t3 := ((q1.mul S N.c2).add (q2.mul S N.c1)).mul S hb3
              let t4 := (q2.mul S N.c2).mul S hb4
              let numRem := M.rem.sub (((qRange.mul S N.rem).add t3).add t4)
              ⟨q0, q1, q2, numRem.div S (N.range S hS)⟩

/-- Structural sum in `TM2` (strict accumulator to avoid linear call-stack accumulation). -/
def sumRange : ℕ → (ℕ → TM2) → TM2
  | 0, _ => zero
  | k + 1, f => (sumRange k f).strict fun acc => (f k).strict fun fk => acc.add fk

/-- **3-coefficient quadratic Bernstein positivity test on `t ∈ [0, h]`** (also valid at `h = 0`):
certifies `0 ≤ f(t)` uniformly on `[0, h]`, even across near-double zeros. -/
def isNonneg (S : ℕ) (hS : SInterval) (M : TM2) : Bool :=
  M.strict fun M => hS.strict fun hS =>
    let b0 := M.c0.add M.rem
    let b1 := (M.c0.smulInt 2).add ((M.c1.mul S hS).add (M.rem.smulInt 2))
    let b2 := M.c0.add ((M.c1.mul S hS).add (((M.c2.mul S hS).mul S hS).add M.rem))
    b0.isNonneg && b1.isNonneg && b2.isNonneg

/-- Exact quadratic Taylor determinant `a(t) c(t) - b(t)²` on `t ∈ [0, h]` with degree-3 and
degree-4 cancellation before bounding `rem`, avoiding interval blowup across near-singular boxes. -/
def det2x2 (S : ℕ) (hS : SInterval) (a b c : TM2) : TM2 :=
  a.strict fun a => b.strict fun b => c.strict fun c =>
    (hBox hS).strict fun hb => (hb.mul S hb).strict fun hb2 =>
      (hb2.mul S hb).strict fun hb3 => (hb2.mul S hb2).strict fun hb4 =>
        let c0 := (a.c0.mul S c.c0).sub (b.c0.mul S b.c0)
        let c1 := ((a.c0.mul S c.c1).add (a.c1.mul S c.c0)).sub ((b.c0.mul S b.c1).smulInt 2)
        let c2 := (((a.c0.mul S c.c2).add (a.c1.mul S c.c1)).add (a.c2.mul S c.c0)).sub
          (((b.c0.mul S b.c2).smulInt 2).add (b.c1.mul S b.c1))
        let d3 := (((a.c1.mul S c.c2).add (a.c2.mul S c.c1)).sub
          ((b.c1.mul S b.c2).smulInt 2)).mul S hb3
        let d4 := ((a.c2.mul S c.c2).sub (b.c2.mul S b.c2)).mul S hb4
        let rA := a.rem.mul S (c.polyRange S hS)
        let rC := (a.polyRange S hS).mul S c.rem
        let rAC := a.rem.mul S c.rem
        let rB := ((b.polyRange S hS).smulInt 2).mul S b.rem
        let rBB := b.rem.mul S b.rem
        ⟨c0, c1, c2, ((((d3.add d4).add rA).add rC).add rAC).sub (rB.add rBB)⟩

/-- `2 × 2` PSD check in `TM2` on `t ∈ [0, h]` (with exact `O(h³)` determinant cancellation!). -/
def isPsd (S : ℕ) (hS : SInterval) (m11 m12 m22 : TM2) : Bool :=
  m11.strict fun m11 => m12.strict fun m12 => m22.strict fun m22 =>
    m11.isNonneg S hS && m22.isNonneg S hS &&
    (det2x2 S hS m11 m12 m22).isNonneg S hS

theorem mem_hBox {S : ℕ} {hS : SInterval} {h t : ℝ} (hh : hS.Mem S h)
    (ht0 : 0 ≤ t) (ht1 : t ≤ h) : (hBox hS).Mem S t := by
  refine ⟨by simp [hBox, ht0], le_trans ht1 hh.2⟩

theorem Mem.congr {S : ℕ} {h : ℝ} {M : TM2} {f g : ℝ → ℝ} (hM : M.Mem S h f)
    (heq : ∀ t, f t = g t) : M.Mem S h g :=
  (funext heq) ▸ hM

theorem mem_zero (S : ℕ) (h : ℝ) : zero.Mem S h (fun _ => 0) :=
  ⟨0, 0, 0, SInterval.mem_zero S, SInterval.mem_zero S, SInterval.mem_zero S,
    fun t _ _ => by
      have : (0 : ℝ) - (0 + 0 * t + 0 * t ^ 2) = 0 := by ring
      rw [this]; exact SInterval.mem_zero S⟩

theorem mem_const {S : ℕ} (h : ℝ) {cI : SInterval} {c : ℝ} (hc : cI.Mem S c) :
    (const cI).Mem S h (fun _ => c) :=
  ⟨c, 0, 0, hc, SInterval.mem_zero S, SInterval.mem_zero S,
    fun t _ _ => by
      have : c - (c + 0 * t + 0 * t ^ 2) = 0 := by ring
      rw [this]; exact SInterval.mem_zero S⟩

theorem mem_ofInt {S : ℕ} (hS : 0 < S) (h : ℝ) (c : ℤ) :
    (ofInt S c).Mem S h (fun _ => (c : ℝ)) :=
  mem_const h (SInterval.mem_ofInt hS c)

theorem mem_var {S : ℕ} (hS : 0 < S) (h : ℝ) {x0I : SInterval} {x0 : ℝ} (hx : x0I.Mem S x0) :
    (var S x0I).Mem S h (fun t => x0 + t) :=
  ⟨x0, 1, 0, hx, by simpa [var] using SInterval.mem_ofInt hS 1, SInterval.mem_zero S,
    fun t _ _ => by
      have : x0 + t - (x0 + 1 * t + 0 * t ^ 2) = 0 := by ring
      rw [this]; exact SInterval.mem_zero S⟩

theorem mem_neg {S : ℕ} {h : ℝ} {M : TM2} {f : ℝ → ℝ} (hM : M.Mem S h f) :
    M.neg.Mem S h (fun t => -f t) := by
  rcases hM with ⟨a0, a1, a2, h0, h1, h2, hr⟩
  refine ⟨-a0, -a1, -a2, SInterval.mem_neg h0, SInterval.mem_neg h1, SInterval.mem_neg h2,
    fun t ht0 ht1 => ?_⟩
  have hsub : -f t - (-a0 + -a1 * t + -a2 * t ^ 2) = -(f t - (a0 + a1 * t + a2 * t ^ 2)) := by
    ring
  rw [hsub]; exact SInterval.mem_neg (hr t ht0 ht1)

theorem mem_add {S : ℕ} {h : ℝ} {M N : TM2} {f g : ℝ → ℝ}
    (hM : M.Mem S h f) (hN : N.Mem S h g) : (M.add N).Mem S h (fun t => f t + g t) := by
  rcases hM with ⟨a0, a1, a2, ha0, ha1, ha2, hfa⟩
  rcases hN with ⟨b0, b1, b2, hb0, hb1, hb2, hfb⟩
  refine ⟨a0 + b0, a1 + b1, a2 + b2, SInterval.mem_add ha0 hb0, SInterval.mem_add ha1 hb1,
    SInterval.mem_add ha2 hb2, fun t ht0 ht1 => ?_⟩
  have hsub : f t + g t - (a0 + b0 + (a1 + b1) * t + (a2 + b2) * t ^ 2) =
      (f t - (a0 + a1 * t + a2 * t ^ 2)) + (g t - (b0 + b1 * t + b2 * t ^ 2)) := by ring
  rw [hsub]; exact SInterval.mem_add (hfa t ht0 ht1) (hfb t ht0 ht1)

theorem mem_sub {S : ℕ} {h : ℝ} {M N : TM2} {f g : ℝ → ℝ}
    (hM : M.Mem S h f) (hN : N.Mem S h g) : (M.sub N).Mem S h (fun t => f t - g t) := by
  rcases hM with ⟨a0, a1, a2, ha0, ha1, ha2, hfa⟩
  rcases hN with ⟨b0, b1, b2, hb0, hb1, hb2, hfb⟩
  refine ⟨a0 - b0, a1 - b1, a2 - b2, SInterval.mem_sub ha0 hb0, SInterval.mem_sub ha1 hb1,
    SInterval.mem_sub ha2 hb2, fun t ht0 ht1 => ?_⟩
  have hsub : f t - g t - (a0 - b0 + (a1 - b1) * t + (a2 - b2) * t ^ 2) =
      (f t - (a0 + a1 * t + a2 * t ^ 2)) - (g t - (b0 + b1 * t + b2 * t ^ 2)) := by ring
  rw [hsub]; exact SInterval.mem_sub (hfa t ht0 ht1) (hfb t ht0 ht1)

theorem mem_smulInt {S : ℕ} {h : ℝ} (c : ℤ) {M : TM2} {f : ℝ → ℝ} (hM : M.Mem S h f) :
    (M.smulInt c).Mem S h (fun t => (c : ℝ) * f t) := by
  rcases hM with ⟨a0, a1, a2, h0, h1, h2, hr⟩
  refine ⟨(c : ℝ) * a0, (c : ℝ) * a1, (c : ℝ) * a2, SInterval.mem_smulInt c h0,
    SInterval.mem_smulInt c h1, SInterval.mem_smulInt c h2, fun t ht0 ht1 => ?_⟩
  have hsub : (c : ℝ) * f t - ((c : ℝ) * a0 + (c : ℝ) * a1 * t + (c : ℝ) * a2 * t ^ 2) =
      (c : ℝ) * (f t - (a0 + a1 * t + a2 * t ^ 2)) := by ring
  rw [hsub]; exact SInterval.mem_smulInt c (hr t ht0 ht1)

theorem mem_divNat {S : ℕ} (hS : 0 < S) {h : ℝ} {M : TM2} {f : ℝ → ℝ}
    (hM : M.Mem S h f) {d : ℕ} (hd : 0 < d) :
    (M.divNat d).Mem S h (fun t => f t / (d : ℝ)) := by
  rcases hM with ⟨a0, a1, a2, h0, h1, h2, hr⟩
  refine ⟨a0 / (d : ℝ), a1 / (d : ℝ), a2 / (d : ℝ), SInterval.mem_divNat hS h0 hd,
    SInterval.mem_divNat hS h1 hd, SInterval.mem_divNat hS h2 hd, fun t ht0 ht1 => ?_⟩
  have hsub : f t / (d : ℝ) - (a0 / (d : ℝ) + a1 / (d : ℝ) * t + a2 / (d : ℝ) * t ^ 2) =
      (f t - (a0 + a1 * t + a2 * t ^ 2)) / (d : ℝ) := by ring
  rw [hsub]; exact SInterval.mem_divNat hS (hr t ht0 ht1) hd

theorem mem_smulI {S : ℕ} (hS : 0 < S) {h : ℝ} {cI : SInterval} {c : ℝ}
    (hc : cI.Mem S c) {M : TM2} {f : ℝ → ℝ} (hM : M.Mem S h f) :
    (M.smulI S cI).Mem S h (fun t => c * f t) := by
  simp only [smulI, SInterval.strict_eq, strict_eq]
  rcases hM with ⟨a0, a1, a2, h0, h1, h2, hr⟩
  refine ⟨c * a0, c * a1, c * a2, SInterval.mem_mul hS hc h0, SInterval.mem_mul hS hc h1,
    SInterval.mem_mul hS hc h2, fun t ht0 ht1 => ?_⟩
  have hsub : c * f t - (c * a0 + c * a1 * t + c * a2 * t ^ 2) =
      c * (f t - (a0 + a1 * t + a2 * t ^ 2)) := by ring
  rw [hsub]; exact SInterval.mem_mul hS hc (hr t ht0 ht1)

theorem mem_polyRange {S : ℕ} (hS : 0 < S) {hS_I : SInterval} {h : ℝ} (hh : hS_I.Mem S h)
    {M : TM2} {a0 a1 a2 : ℝ} (h0 : M.c0.Mem S a0) (h1 : M.c1.Mem S a1) (h2 : M.c2.Mem S a2)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ h) :
    (M.polyRange S hS_I).Mem S (a0 + a1 * t + a2 * t ^ 2) := by
  have ht := mem_hBox hh ht0 ht1
  have ht2 : ((hBox hS_I).mul S (hBox hS_I)).Mem S (t ^ 2) := by
    simpa [sq] using SInterval.mem_mul hS ht ht
  unfold polyRange
  simpa [SInterval.strict_eq, add_assoc] using SInterval.mem_add h0
    (SInterval.mem_add (SInterval.mem_mul hS h1 ht) (SInterval.mem_mul hS h2 ht2))

theorem mem_range {S : ℕ} (hS : 0 < S) {hS_I : SInterval} {h : ℝ} (hh : hS_I.Mem S h)
    {M : TM2} {f : ℝ → ℝ} (hM : M.Mem S h f) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ h) :
    (M.range S hS_I).Mem S (f t) := by
  rcases hM with ⟨a0, a1, a2, h0, h1, h2, hr⟩
  have hp := mem_polyRange hS hh h0 h1 h2 ht0 ht1
  have hsum := SInterval.mem_add hp (hr t ht0 ht1)
  simpa [range] using hsum

theorem mem_mul {S : ℕ} (hS : 0 < S) {hS_I : SInterval} {h : ℝ} (hh : hS_I.Mem S h)
    {M N : TM2} {f g : ℝ → ℝ} (hM : M.Mem S h f) (hN : N.Mem S h g) :
    (M.mul S hS_I N).Mem S h (fun t => f t * g t) := by
  simp only [mul, strict_eq, SInterval.strict_eq]
  rcases hM with ⟨a0, a1, a2, ha0, ha1, ha2, hfa⟩
  rcases hN with ⟨b0, b1, b2, hb0, hb1, hb2, hfb⟩
  refine ⟨a0 * b0, a0 * b1 + a1 * b0, a0 * b2 + a1 * b1 + a2 * b0,
    SInterval.mem_mul hS ha0 hb0,
    SInterval.mem_add (SInterval.mem_mul hS ha0 hb1) (SInterval.mem_mul hS ha1 hb0),
    SInterval.mem_add (SInterval.mem_add (SInterval.mem_mul hS ha0 hb2)
      (SInterval.mem_mul hS ha1 hb1)) (SInterval.mem_mul hS ha2 hb0),
    fun t ht0 ht1 => ?_⟩
  have ht := mem_hBox hh ht0 ht1
  have ht2 : ((hBox hS_I).mul S (hBox hS_I)).Mem S (t ^ 2) := by
    simpa [sq] using SInterval.mem_mul hS ht ht
  have ht3 : (((hBox hS_I).mul S (hBox hS_I)).mul S (hBox hS_I)).Mem S (t ^ 3) := by
    simpa [pow_succ] using SInterval.mem_mul hS ht2 ht
  have ht4 : (((hBox hS_I).mul S (hBox hS_I)).mul S ((hBox hS_I).mul S (hBox hS_I))).Mem S
      (t ^ 4) := by
    have : t ^ 2 * t ^ 2 = t ^ 4 := by ring
    rw [← this]; exact SInterval.mem_mul hS ht2 ht2
  have hd3 := SInterval.mem_mul hS
    (SInterval.mem_add (SInterval.mem_mul hS ha1 hb2) (SInterval.mem_mul hS ha2 hb1)) ht3
  have hd4 := SInterval.mem_mul hS (SInterval.mem_mul hS ha2 hb2) ht4
  have hrM := SInterval.mem_mul hS (hfa t ht0 ht1) (mem_polyRange hS hh hb0 hb1 hb2 ht0 ht1)
  have hrN := SInterval.mem_mul hS (mem_polyRange hS hh ha0 ha1 ha2 ht0 ht1) (hfb t ht0 ht1)
  have hrMN := SInterval.mem_mul hS (hfa t ht0 ht1) (hfb t ht0 ht1)
  have hall := SInterval.mem_add (SInterval.mem_add (SInterval.mem_add
    (SInterval.mem_add hd3 hd4) hrM) hrN) hrMN
  have heq : f t * g t - (a0 * b0 + (a0 * b1 + a1 * b0) * t +
      (a0 * b2 + a1 * b1 + a2 * b0) * t ^ 2) =
      ((a1 * b2 + a2 * b1) * t ^ 3 + a2 * b2 * t ^ 4 +
        (f t - (a0 + a1 * t + a2 * t ^ 2)) * (b0 + b1 * t + b2 * t ^ 2) +
        (a0 + a1 * t + a2 * t ^ 2) * (g t - (b0 + b1 * t + b2 * t ^ 2))) +
        (f t - (a0 + a1 * t + a2 * t ^ 2)) * (g t - (b0 + b1 * t + b2 * t ^ 2)) := by ring
  rw [heq]; exact hall

theorem mem_div {S : ℕ} (hS : 0 < S) {hS_I : SInterval} {h : ℝ} (hh : hS_I.Mem S h)
    {M N : TM2} {f g : ℝ → ℝ} (hM : M.Mem S h f) (hN : N.Mem S h g)
    (hN0 : N.c0.neZero = true) (hNr : (N.range S hS_I).neZero = true) :
    (M.div S hS_I N).Mem S h (fun t => f t / g t) := by
  simp only [div, strict_eq, SInterval.strict_eq]
  rcases hM with ⟨a0, a1, a2, ha0, ha1, ha2, hfa⟩
  rcases hN with ⟨b0, b1, b2, hb0, hb1, hb2, hfb⟩
  have hb0_ne : b0 ≠ 0 := SInterval.ne_zero_of_neZero hS hb0 hN0
  set d0 : ℝ := a0 / b0
  set d1 : ℝ := (a1 - d0 * b1) / b0
  set d2 : ℝ := (a2 - d0 * b2 - d1 * b1) / b0
  have hd0 : (M.c0.div S N.c0).Mem S d0 := SInterval.mem_div hS ha0 hb0 hN0
  have hd1 : ((M.c1.sub ((M.c0.div S N.c0).mul S N.c1)).div S N.c0).Mem S d1 :=
    SInterval.mem_div hS (SInterval.mem_sub ha1 (SInterval.mem_mul hS hd0 hb1)) hb0 hN0
  have hd2 : (((M.c2.sub ((M.c0.div S N.c0).mul S N.c2)).sub
      (((M.c1.sub ((M.c0.div S N.c0).mul S N.c1)).div S N.c0).mul S N.c1)).div S N.c0).Mem S d2 :=
    SInterval.mem_div hS
      (SInterval.mem_sub (SInterval.mem_sub ha2 (SInterval.mem_mul hS hd0 hb2))
        (SInterval.mem_mul hS hd1 hb1)) hb0 hN0
  refine ⟨d0, d1, d2, hd0, hd1, hd2, fun t ht0 ht1 => ?_⟩
  have hg_mem : (N.range S hS_I).Mem S (g t) :=
    mem_range hS hh ⟨b0, b1, b2, hb0, hb1, hb2, hfb⟩ ht0 ht1
  have hg_ne : g t ≠ 0 := SInterval.ne_zero_of_neZero hS hg_mem hNr
  have ht := mem_hBox hh ht0 ht1
  have ht2 : ((hBox hS_I).mul S (hBox hS_I)).Mem S (t ^ 2) := by
    simpa [sq] using SInterval.mem_mul hS ht ht
  have ht3 : (((hBox hS_I).mul S (hBox hS_I)).mul S (hBox hS_I)).Mem S (t ^ 3) := by
    simpa [pow_succ] using SInterval.mem_mul hS ht2 ht
  have ht4 : (((hBox hS_I).mul S (hBox hS_I)).mul S ((hBox hS_I).mul S (hBox hS_I))).Mem S
      (t ^ 4) := by
    have : t ^ 2 * t ^ 2 = t ^ 4 := by ring
    rw [← this]; exact SInterval.mem_mul hS ht2 ht2
  let qPoly : TM2 := ⟨M.c0.div S N.c0,
    (M.c1.sub ((M.c0.div S N.c0).mul S N.c1)).div S N.c0,
    ((M.c2.sub ((M.c0.div S N.c0).mul S N.c2)).sub
      (((M.c1.sub ((M.c0.div S N.c0).mul S N.c1)).div S N.c0).mul S N.c1)).div S N.c0,
    SInterval.zero⟩
  have hqR : (qPoly.polyRange S hS_I).Mem S (d0 + d1 * t + d2 * t ^ 2) :=
    mem_polyRange hS hh hd0 hd1 hd2 ht0 ht1
  have ht3m := SInterval.mem_mul hS
    (SInterval.mem_add (SInterval.mem_mul hS hd1 hb2) (SInterval.mem_mul hS hd2 hb1)) ht3
  have ht4m := SInterval.mem_mul hS (SInterval.mem_mul hS hd2 hb2) ht4
  have hnum := SInterval.mem_sub (hfa t ht0 ht1)
    (SInterval.mem_add (SInterval.mem_add (SInterval.mem_mul hS hqR (hfb t ht0 ht1)) ht3m) ht4m)
  have hdiv := SInterval.mem_div hS hnum hg_mem hNr
  have heq : f t / g t - (d0 + d1 * t + d2 * t ^ 2) =
      (f t - (a0 + a1 * t + a2 * t ^ 2) -
        (((d0 + d1 * t + d2 * t ^ 2) * (g t - (b0 + b1 * t + b2 * t ^ 2)) +
          (d1 * b2 + d2 * b1) * t ^ 3) + d2 * b2 * t ^ 4)) / g t := by
    dsimp only [d0, d1, d2]
    field_simp [hb0_ne, hg_ne]
    ring
  rw [heq]; exact hdiv

theorem mem_sumRange {S : ℕ} {h : ℝ} (n : ℕ) (fM : ℕ → TM2) (fR : ℕ → ℝ → ℝ)
    (hf : ∀ k < n, (fM k).Mem S h (fR k)) :
    (sumRange n fM).Mem S h (fun t => ∑ k ∈ Finset.range n, fR k t) := by
  induction n with
  | zero => simpa [sumRange] using mem_zero S h
  | succ k ih =>
    have hfn : (fun t => ∑ j ∈ Finset.range (k + 1), fR j t) =
        fun t => (∑ j ∈ Finset.range k, fR j t) + fR k t :=
      funext fun t => Finset.sum_range_succ _ k
    rw [sumRange, strict_eq, strict_eq, hfn]
    exact mem_add (ih fun j hj => hf j (Nat.lt_succ_of_lt hj)) (hf k (Nat.lt_succ_self k))

/-- **Soundness of 3-coefficient quadratic Bernstein check on `[0, h]`** (`h ≥ 0`). -/
theorem nonneg_of_isNonneg {S : ℕ} (hS : 0 < S) {hS_I : SInterval} {h : ℝ} (hh0 : 0 ≤ h)
    (hh : hS_I.Mem S h) {M : TM2} {f : ℝ → ℝ} (hM : M.Mem S h f)
    (hok : M.isNonneg S hS_I = true) : ∀ t, 0 ≤ t → t ≤ h → 0 ≤ f t := by
  unfold isNonneg at hok
  simp only [strict_eq, SInterval.strict_eq, Bool.and_eq_true] at hok
  rcases hM with ⟨a0, a1, a2, ha0, ha1, ha2, hfr⟩
  intro t ht0 ht1
  set r := f t - (a0 + a1 * t + a2 * t ^ 2)
  have hr : M.rem.Mem S r := hfr t ht0 ht1
  have hb0 : 0 ≤ a0 + r :=
    SInterval.nonneg_of_isNonneg hS (SInterval.mem_add ha0 hr) hok.1.1
  rcases eq_or_lt_of_le hh0 with rfl | hh_pos
  · have ht : t = 0 := le_antisymm ht1 ht0
    subst ht
    have : f 0 = a0 + r := by dsimp only [r]; ring
    linarith
  · have hb1 : 0 ≤ 2 * a0 + (a1 * h + 2 * r) :=
      SInterval.nonneg_of_isNonneg hS
        (SInterval.mem_add (SInterval.mem_smulInt 2 ha0)
          (SInterval.mem_add (SInterval.mem_mul hS ha1 hh) (SInterval.mem_smulInt 2 hr)))
        hok.1.2
    have hb2 : 0 ≤ a0 + (a1 * h + (a2 * h * h + r)) :=
      SInterval.nonneg_of_isNonneg hS
        (SInterval.mem_add ha0
          (SInterval.mem_add (SInterval.mem_mul hS ha1 hh)
            (SInterval.mem_add (SInterval.mem_mul hS (SInterval.mem_mul hS ha2 hh) hh) hr)))
        hok.2
    set u := t / h
    have hu0 : 0 ≤ u := div_nonneg ht0 hh_pos.le
    have hu1 : u ≤ 1 := (div_le_one hh_pos).mpr ht1
    have h1u : 0 ≤ 1 - u := by linarith
    have ht_eq : t = h * u := by dsimp only [u]; field_simp [hh_pos.ne']
    have hbern : f t = (a0 + r) * (1 - u) ^ 2 +
        (2 * a0 + (a1 * h + 2 * r)) * (u * (1 - u)) +
        (a0 + (a1 * h + (a2 * h * h + r))) * u ^ 2 := by
      have hf : f t = a0 + a1 * t + a2 * t ^ 2 + r := by dsimp only [r]; ring
      rw [hf, ht_eq]; ring
    rw [hbern]
    have hterm1 : 0 ≤ (a0 + r) * (1 - u) ^ 2 := mul_nonneg hb0 (sq_nonneg _)
    have hterm2 : 0 ≤ (2 * a0 + (a1 * h + 2 * r)) * (u * (1 - u)) :=
      mul_nonneg hb1 (mul_nonneg hu0 h1u)
    have hterm3 : 0 ≤ (a0 + (a1 * h + (a2 * h * h + r))) * u ^ 2 :=
      mul_nonneg hb2 (sq_nonneg _)
    linarith

theorem mem_det2x2 {S : ℕ} (hS : 0 < S) {hS_I : SInterval} {h : ℝ} (hh : hS_I.Mem S h)
    {a b c : TM2} {fa fb fc : ℝ → ℝ}
    (ha : a.Mem S h fa) (hb : b.Mem S h fb) (hc : c.Mem S h fc) :
    (det2x2 S hS_I a b c).Mem S h (fun t => fa t * fc t - fb t ^ 2) := by
  simp only [det2x2, strict_eq, SInterval.strict_eq]
  rcases ha with ⟨a0, a1, a2, ha0, ha1, ha2, hfa⟩
  rcases hb with ⟨b0, b1, b2, hb0, hb1, hb2, hfb⟩
  rcases hc with ⟨c0, c1, c2, hc0, hc1, hc2, hfc⟩
  refine ⟨a0 * c0 - b0 * b0,
    a0 * c1 + a1 * c0 - ((2 : ℤ) : ℝ) * (b0 * b1),
    a0 * c2 + a1 * c1 + a2 * c0 - (((2 : ℤ) : ℝ) * (b0 * b2) + b1 * b1),
    SInterval.mem_sub (SInterval.mem_mul hS ha0 hc0) (SInterval.mem_mul hS hb0 hb0),
    SInterval.mem_sub (SInterval.mem_add (SInterval.mem_mul hS ha0 hc1)
      (SInterval.mem_mul hS ha1 hc0)) (SInterval.mem_smulInt 2 (SInterval.mem_mul hS hb0 hb1)),
    SInterval.mem_sub (SInterval.mem_add (SInterval.mem_add (SInterval.mem_mul hS ha0 hc2)
      (SInterval.mem_mul hS ha1 hc1)) (SInterval.mem_mul hS ha2 hc0))
      (SInterval.mem_add (SInterval.mem_smulInt 2 (SInterval.mem_mul hS hb0 hb2))
        (SInterval.mem_mul hS hb1 hb1)),
    fun t ht0 ht1 => ?_⟩
  have ht := mem_hBox hh ht0 ht1
  have ht2 : ((hBox hS_I).mul S (hBox hS_I)).Mem S (t ^ 2) := by
    simpa [sq] using SInterval.mem_mul hS ht ht
  have ht3 : (((hBox hS_I).mul S (hBox hS_I)).mul S (hBox hS_I)).Mem S (t ^ 3) := by
    simpa [pow_succ] using SInterval.mem_mul hS ht2 ht
  have ht4 : (((hBox hS_I).mul S (hBox hS_I)).mul S ((hBox hS_I).mul S (hBox hS_I))).Mem S
      (t ^ 4) := by
    have : t ^ 2 * t ^ 2 = t ^ 4 := by ring
    rw [← this]; exact SInterval.mem_mul hS ht2 ht2
  have hd3 := SInterval.mem_mul hS
    (SInterval.mem_sub (SInterval.mem_add (SInterval.mem_mul hS ha1 hc2)
      (SInterval.mem_mul hS ha2 hc1)) (SInterval.mem_smulInt 2 (SInterval.mem_mul hS hb1 hb2))) ht3
  have hd4 := SInterval.mem_mul hS
    (SInterval.mem_sub (SInterval.mem_mul hS ha2 hc2) (SInterval.mem_mul hS hb2 hb2)) ht4
  have hrA := SInterval.mem_mul hS (hfa t ht0 ht1) (mem_polyRange hS hh hc0 hc1 hc2 ht0 ht1)
  have hrC := SInterval.mem_mul hS (mem_polyRange hS hh ha0 ha1 ha2 ht0 ht1) (hfc t ht0 ht1)
  have hrAC := SInterval.mem_mul hS (hfa t ht0 ht1) (hfc t ht0 ht1)
  have hrB := SInterval.mem_mul hS
    (SInterval.mem_smulInt 2 (mem_polyRange hS hh hb0 hb1 hb2 ht0 ht1)) (hfb t ht0 ht1)
  have hrBB := SInterval.mem_mul hS (hfb t ht0 ht1) (hfb t ht0 ht1)
  have hall := SInterval.mem_sub
    (SInterval.mem_add (SInterval.mem_add (SInterval.mem_add (SInterval.mem_add hd3 hd4) hrA) hrC)
      hrAC)
    (SInterval.mem_add hrB hrBB)
  have heq : fa t * fc t - fb t ^ 2 -
      (a0 * c0 - b0 * b0 + (a0 * c1 + a1 * c0 - ((2 : ℤ) : ℝ) * (b0 * b1)) * t +
        (a0 * c2 + a1 * c1 + a2 * c0 - (((2 : ℤ) : ℝ) * (b0 * b2) + b1 * b1)) * t ^ 2) =
      ((((a1 * c2 + a2 * c1 - ((2 : ℤ) : ℝ) * (b1 * b2)) * t ^ 3 +
          (a2 * c2 - b2 * b2) * t ^ 4 +
          (fa t - (a0 + a1 * t + a2 * t ^ 2)) * (c0 + c1 * t + c2 * t ^ 2)) +
          (a0 + a1 * t + a2 * t ^ 2) * (fc t - (c0 + c1 * t + c2 * t ^ 2))) +
          (fa t - (a0 + a1 * t + a2 * t ^ 2)) * (fc t - (c0 + c1 * t + c2 * t ^ 2))) -
        (((2 : ℤ) : ℝ) * (b0 + b1 * t + b2 * t ^ 2) * (fb t - (b0 + b1 * t + b2 * t ^ 2)) +
          (fb t - (b0 + b1 * t + b2 * t ^ 2)) * (fb t - (b0 + b1 * t + b2 * t ^ 2))) := by
    push_cast; ring
  rw [heq]; exact hall

/-- **Soundness of `2 × 2` PSD check in `TM2` on `[0, h]`.** -/
theorem quadForm_nonneg_of_isPsd {S : ℕ} (hS : 0 < S) {hS_I : SInterval} {h : ℝ} (hh0 : 0 ≤ h)
    (hh : hS_I.Mem S h) {m11 m12 m22 : TM2} {f11 f12 f22 : ℝ → ℝ}
    (h11 : m11.Mem S h f11) (h12 : m12.Mem S h f12) (h22 : m22.Mem S h f22)
    (hok : isPsd S hS_I m11 m12 m22 = true) :
    ∀ t, 0 ≤ t → t ≤ h → ∀ x y : ℝ,
      0 ≤ x ^ 2 * f11 t + 2 * x * y * f12 t + y ^ 2 * f22 t := by
  unfold isPsd at hok
  simp only [strict_eq, Bool.and_eq_true] at hok
  have hm11 := nonneg_of_isNonneg hS hh0 hh h11 hok.1.1
  have hm22 := nonneg_of_isNonneg hS hh0 hh h22 hok.1.2
  have hdet := nonneg_of_isNonneg hS hh0 hh (mem_det2x2 hS hh h11 h12 h22) hok.2
  intro t ht0 ht1 x y
  have hdt : (f12 t) ^ 2 ≤ f11 t * f22 t := by
    have := hdet t ht0 ht1; linarith
  have hq := quadForm_nonneg_of_psd (hm11 t ht0 ht1) (hm22 t ht0 ht1) hdt x y
  linarith

end TM2

end SIntervalExtAndTM2

/-! ## C. Linear 1-Fill Crossing Identities & Quadratic Taylor-Model Radial Heads -/

section RadialHeadTM2

/-! ### C.1. Linear 1-Fill Crossing Head Identities -/

private theorem mul1DTaylor_zero_right (f : ℕ → ℝ) (m : ℕ) :
    mul1DTaylor f (fun _ => 0) m = 0 := by
  simp [mul1DTaylor]

private theorem mul2DTaylor_zero_right (A : ℕ → ℕ → ℝ) (n m : ℕ) :
    mul2DTaylor A (fun _ _ => 0) n m = 0 := by
  simp [mul2DTaylor]

private theorem casimirTransversePair_zero (C2 S P : ℝ) (n : ℕ) :
    (∀ m, (casimirTransversePair C2 S P (fun _ => 0) n).1 m = 0) ∧
    (∀ m, (casimirTransversePair C2 S P (fun _ => 0) n).2 m = 0) := by
  have h := casimirTransversePair_smul C2 S P 0 (fun _ => 0) n
  refine ⟨fun m => ?_, fun m => ?_⟩
  · have h1 := h.1 m; simpa using h1
  · have h2 := h.2 m; simpa using h2

private theorem casimirTransverseTaylor_zero_diag (C2 S P : ℝ) (n m : ℕ) :
    casimirTransverseTaylor C2 S P (fun _ => 0) n m = 0 :=
  (casimirTransversePair_zero C2 S P n).1 m

private theorem mul1DTaylor_finset_sum {ι : Type*} (s : Finset ι) (f : ℕ → ℝ)
    (g : ι → ℕ → ℝ) (m : ℕ) :
    mul1DTaylor f (fun k => ∑ i ∈ s, g i k) m = ∑ i ∈ s, mul1DTaylor f (g i) m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mul1DTaylor_zero_right]
  | insert a s ha ih =>
    have hfn : (fun k => ∑ i ∈ insert a s, g i k) =
        fun k => g a k + ∑ i ∈ s, g i k := funext fun k => Finset.sum_insert ha
    rw [hfn, mul1DTaylor_add_right, ih, Finset.sum_insert ha]

private theorem mul2DTaylor_finset_sum {ι : Type*} (s : Finset ι) (A : ℕ → ℕ → ℝ)
    (B : ι → ℕ → ℕ → ℝ) (n m : ℕ) :
    mul2DTaylor A (fun i j => ∑ k ∈ s, B k i j) n m = ∑ k ∈ s, mul2DTaylor A (B k) n m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mul2DTaylor_zero_right]
  | insert a s ha ih =>
    have hfn : (fun i j => ∑ k ∈ insert a s, B k i j) =
        fun i j => B a i j + ∑ k ∈ s, B k i j := by
      ext i j; exact Finset.sum_insert ha
    rw [hfn, mul2DTaylor_add_right, ih, Finset.sum_insert ha]

private theorem casimirTransverseTaylor_finset_sum {ι : Type*} (s : Finset ι) (C2 S P : ℝ)
    (g : ι → ℕ → ℝ) (n m : ℕ) :
    casimirTransverseTaylor C2 S P (fun k => ∑ i ∈ s, g i k) n m =
      ∑ i ∈ s, casimirTransverseTaylor C2 S P (g i) n m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [casimirTransverseTaylor_zero_diag]
  | insert a s ha ih =>
    have hfn : (fun k => ∑ i ∈ insert a s, g i k) =
        fun k => g a k + ∑ i ∈ s, g i k := funext fun k => Finset.sum_insert ha
    rw [hfn, casimirTransverseTaylor_add, ih, Finset.sum_insert ha]

theorem crossingDeriv_finset_sum {ι : Type*} (s : Finset ι) (a : ℝ)
    (G : ι → ℕ → ℕ → ℝ) (n m : ℕ) :
    crossingDeriv a (fun i j => ∑ k ∈ s, G k i j) n m =
      ∑ k ∈ s, crossingDeriv a (G k) n m := by
  simp only [crossingDeriv, mul2DTaylor_finset_sum, Finset.mul_sum]

theorem eqBlockTaylor_linear_comb (K : ℕ) (C : ℝ) (w : ℕ → ℝ) (g : ℕ → ℕ → ℝ) (n m : ℕ) :
    ∑ k ∈ Finset.range K, w k * eqBlockTaylor C (g k) n m =
      eqBlockTaylor C (fun r => ∑ k ∈ Finset.range K, w k * g k r) n m := by
  unfold eqBlockTaylor
  rw [casimirTransverseTaylor_finset_sum]
  exact Finset.sum_congr rfl fun k _ => (casimirTransverseTaylor_smul C 0 0 (w k) (g k) n m).symm

theorem pmBlockTaylor_linear_comb (K : ℕ) (C δ : ℝ) (w : ℕ → ℝ) (g : ℕ → ℕ → ℝ) (n m : ℕ) :
    ∑ k ∈ Finset.range K, w k * pmBlockTaylor C δ (g k) n m =
      pmBlockTaylor C δ (fun r => ∑ k ∈ Finset.range K, w k * g k r) n m := by
  unfold pmBlockTaylor
  rw [casimirTransverseTaylor_finset_sum]
  exact Finset.sum_congr rfl fun k _ =>
    (casimirTransverseTaylor_smul C 0 (-(δ ^ 2) / 4) (w k) (g k) n m).symm

theorem rpBlockTaylor_linear_comb (K : ℕ) (C δ : ℝ) (w : ℕ → ℝ) (g : ℕ → ℕ → ℝ) (n m : ℕ) :
    ∑ k ∈ Finset.range K, w k * rpBlockTaylor C δ (g k) n m =
      rpBlockTaylor C δ (fun r => ∑ k ∈ Finset.range K, w k * g k r) n m := by
  unfold rpBlockTaylor
  have h1 : (fun r => mul1DTaylor (vPowTaylor (-(δ / 2)) 0)
      (fun q => ∑ k ∈ Finset.range K, w k * g k q) r) =
      fun r => ∑ k ∈ Finset.range K, w k * mul1DTaylor (vPowTaylor (-(δ / 2)) 0) (g k) r := by
    ext r
    rw [mul1DTaylor_finset_sum]
    exact Finset.sum_congr rfl fun k _ => mul1DTaylor_smul_right _ _ _ _
  have h2 : (fun i j => casimirTransverseTaylor C δ (δ ^ 2 / 4)
      (fun r => ∑ k ∈ Finset.range K, w k * mul1DTaylor (vPowTaylor (-(δ / 2)) 0) (g k) r) i j) =
      fun i j => ∑ k ∈ Finset.range K, w k *
        casimirTransverseTaylor C δ (δ ^ 2 / 4) (mul1DTaylor (vPowTaylor (-(δ / 2)) 0) (g k))
          i j := by
    ext i j
    rw [casimirTransverseTaylor_finset_sum]
    exact Finset.sum_congr rfl fun k _ => casimirTransverseTaylor_smul _ _ _ _ _ _ _
  rw [show mul1DTaylor (vPowTaylor (-(δ / 2)) 0)
      (fun r => ∑ k ∈ Finset.range K, w k * g k r) = _ from h1]
  rw [show casimirTransverseTaylor C δ (δ ^ 2 / 4)
      (fun r => ∑ k ∈ Finset.range K, w k * mul1DTaylor (vPowTaylor (-(δ / 2)) 0) (g k) r) = _
      from h2]
  rw [mul2DTaylor_finset_sum]
  exact Finset.sum_congr rfl fun k _ => (mul2DTaylor_smul_right _ _ _ _ _).symm

/-- **Linear 1-fill identity for `ℤ₂`-even radial heads:** summing the 1D radial diagonal jet
first and running `eqBlockTaylor` once gives the exact scaled weighted sum of `evenQuadL`. -/
theorem evenHeadSum_eq_single_fill {L : ℕ} (hL : Odd L) (Dα : ℕ) (hDα : 0 < Dα)
    (αList : Fin 5 → List ℤ) (ds de C : ℝ) (K : ℕ) (w p : ℕ → ℝ) (x y : ℝ) :
    let diag : ℕ → ℝ := fun r => ∑ k ∈ Finset.range K, w k * radialPowTaylorRec r (p k)
    let G : ℕ → ℕ → ℝ := eqBlockTaylor C diag
    (Dα : ℝ) * ∑ k ∈ Finset.range K,
      w k * evenQuadL hL (mixedVecOfIntList L Dα αList) ds de C (p k) x y =
      x ^ 2 * (∑ j : Fin (derivKeysOdd L).length,
          ((αList 0).getD j.1 0 : ℝ) *
            crossingDeriv ds G ((derivKeysOdd L).get j).1 ((derivKeysOdd L).get j).2) +
      2 * x * y * ((∑ j : Fin (derivKeysOdd L).length,
          ((αList 3).getD j.1 0 : ℝ) *
            crossingDeriv ((ds + de) / 2) G ((derivKeysOdd L).get j).1
              ((derivKeysOdd L).get j).2 +
        ∑ j : Fin (derivKeysEven L).length,
          ((αList 4).getD j.1 0 : ℝ) *
            crossingDeriv ((ds + de) / 2) G ((derivKeysEven L).get j).1
              ((derivKeysEven L).get j).2) / 2) +
      y ^ 2 * (∑ j : Fin (derivKeysOdd L).length,
          ((αList 1).getD j.1 0 : ℝ) *
            crossingDeriv de G ((derivKeysOdd L).get j).1 ((derivKeysOdd L).get j).2) := by
  intro diag G
  have hDαne : (Dα : ℝ) ≠ 0 := by exact_mod_cast hDα.ne'
  have hG : ∀ n m, G n m = ∑ k ∈ Finset.range K,
      w k * eqBlockTaylor C (fun r => radialPowTaylorRec r (p k)) n m :=
    fun n m => (eqBlockTaylor_linear_comb K C w (fun k r => radialPowTaylorRec r (p k)) n m).symm
  have hcd : ∀ (a : ℝ) (n m : ℕ), crossingDeriv a G n m =
      ∑ k ∈ Finset.range K,
        w k * crossingDeriv a (eqBlockTaylor C (fun r => radialPowTaylorRec r (p k))) n m := by
    intro a n m
    rw [show G = fun i j => ∑ k ∈ Finset.range K,
        w k * eqBlockTaylor C (fun r => radialPowTaylorRec r (p k)) i j from
      funext fun i => funext fun j => hG i j]
    rw [crossingDeriv_finset_sum]
    exact Finset.sum_congr rfl fun k _ => crossingDeriv_smul _ _ _ _ _
  have hterm : ∀ k, (Dα : ℝ) * (w k * evenQuadL hL (mixedVecOfIntList L Dα αList) ds de C (p k)
      x y) =
      x ^ 2 * (∑ j : Fin (derivKeysOdd L).length,
        ((αList 0).getD j.1 0 : ℝ) *
          (w k * crossingDeriv ds (eqBlockTaylor C (fun r => radialPowTaylorRec r (p k)))
            ((derivKeysOdd L).get j).1 ((derivKeysOdd L).get j).2)) +
      2 * x * y * ((∑ j : Fin (derivKeysOdd L).length,
          ((αList 3).getD j.1 0 : ℝ) *
            (w k * crossingDeriv ((ds + de) / 2)
              (eqBlockTaylor C (fun r => radialPowTaylorRec r (p k)))
              ((derivKeysOdd L).get j).1 ((derivKeysOdd L).get j).2) +
        ∑ j : Fin (derivKeysEven L).length,
          ((αList 4).getD j.1 0 : ℝ) *
            (w k * crossingDeriv ((ds + de) / 2)
              (eqBlockTaylor C (fun r => radialPowTaylorRec r (p k)))
              ((derivKeysEven L).get j).1 ((derivKeysEven L).get j).2)) / 2) +
      y ^ 2 * (∑ j : Fin (derivKeysOdd L).length,
        ((αList 1).getD j.1 0 : ℝ) *
          (w k * crossingDeriv de (eqBlockTaylor C (fun r => radialPowTaylorRec r (p k)))
            ((derivKeysOdd L).get j).1 ((derivKeysOdd L).get j).2)) := by
    intro k
    unfold evenQuadL mixedPairL
    rw [Fin.sum_univ_five]
    simp only [evenTermVecL, mixedVecOfIntList, oddCrossingVecL, evenCrossingVecL,
      mul_zero, Finset.sum_const_zero, add_zero]
    have hpull : ∀ (e : Fin 5) (f : Fin (nCompL L) → ℝ) (c : ℝ),
        (Dα : ℝ) * (w k * ∑ j : Fin (nCompL L),
          (((αList e).getD j.1 0 : ℝ) / (Dα : ℝ)) * (c * f j)) =
          c * ∑ j : Fin (nCompL L), ((αList e).getD j.1 0 : ℝ) * (w k * f j) := by
      intro e f c
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      field_simp [hDαne]
    have h4eq : (∑ j : Fin (nCompL L), ((αList 4).getD j.1 0 : ℝ) *
        (w k * crossingDeriv ((ds + de) / 2)
          (eqBlockTaylor C (fun r => radialPowTaylorRec r (p k)))
          ((derivKeysEven L).get (j.cast (derivKeysEven_length_eq_odd hL).symm)).1
          ((derivKeysEven L).get (j.cast (derivKeysEven_length_eq_odd hL).symm)).2)) =
        ∑ j : Fin (derivKeysEven L).length, ((αList 4).getD j.1 0 : ℝ) *
          (w k * crossingDeriv ((ds + de) / 2)
            (eqBlockTaylor C (fun r => radialPowTaylorRec r (p k)))
            ((derivKeysEven L).get j).1 ((derivKeysEven L).get j).2) := by
      refine Fintype.sum_equiv (finCongr (derivKeysEven_length_eq_odd hL).symm) _ _ fun _ => rfl
    rw [mul_add, mul_add, mul_add, mul_add, mul_add, mul_add,
      hpull 0 _ (x ^ 2), hpull 1 _ (y ^ 2), hpull 3 _ (x * y), hpull 4 _ (x * y), h4eq]
    ring
  rw [Finset.mul_sum]
  simp_rw [hterm]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hdiv2 : ∀ (f : ℕ → ℝ),
      (∑ k ∈ Finset.range K, f k / 2) = (∑ k ∈ Finset.range K, f k) / 2 := by
    intro f; simp only [div_eq_mul_inv, ← Finset.sum_mul]
  have hchan : ∀ (keys : List (ℕ × ℕ)) (αRow : List ℤ) (a : ℝ),
      (∑ k ∈ Finset.range K, ∑ j : Fin keys.length,
        ((αRow.getD j.1 0 : ℤ) : ℝ) *
          (w k * crossingDeriv a (eqBlockTaylor C (fun r => radialPowTaylorRec r (p k)))
            (keys.get j).1 (keys.get j).2)) =
      ∑ j : Fin keys.length, ((αRow.getD j.1 0 : ℤ) : ℝ) *
        crossingDeriv a G (keys.get j).1 (keys.get j).2 := by
    intro keys αRow a
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hcd a, Finset.mul_sum]
  rw [hdiv2, Finset.sum_add_distrib, hchan, hchan, hchan, hchan]

/-- **Linear 1-fill identity for `ℤ₂`-odd radial heads:** summing the 1D radial diagonal jets
first (with signs `s k` folded into `diagPm`) and running `pmBlockTaylor` and `rpBlockTaylor`
once each gives the exact scaled weighted sum of `oddPsiL`. -/
theorem oddHeadSum_eq_single_fill {L : ℕ} (hL : Odd L) (Dα : ℕ) (hDα : 0 < Dα)
    (αList : Fin 5 → List ℤ) (ds de C : ℝ) (K : ℕ) (w s p : ℕ → ℝ) :
    let diagPm : ℕ → ℝ := fun r => ∑ k ∈ Finset.range K, (w k * s k) * radialPowTaylorRec r (p k)
    let diagRp : ℕ → ℝ := fun r => ∑ k ∈ Finset.range K, w k * radialPowTaylorRec r (p k)
    let Gpm : ℕ → ℕ → ℝ := pmBlockTaylor C (de - ds) diagPm
    let Grp : ℕ → ℕ → ℝ := rpBlockTaylor C (de - ds) diagRp
    (Dα : ℝ) * ∑ k ∈ Finset.range K,
      w k * oddPsiL hL (mixedVecOfIntList L Dα αList) ds de C (s k) (p k) =
      (∑ j : Fin (derivKeysOdd L).length,
          ((αList 2).getD j.1 0 : ℝ) *
            crossingDeriv ((ds + de) / 2) Gpm ((derivKeysOdd L).get j).1
              ((derivKeysOdd L).get j).2 +
       ∑ j : Fin (derivKeysOdd L).length,
          ((αList 3).getD j.1 0 : ℝ) *
            crossingDeriv ((ds + de) / 2) Grp ((derivKeysOdd L).get j).1
              ((derivKeysOdd L).get j).2) -
       ∑ j : Fin (derivKeysEven L).length,
          ((αList 4).getD j.1 0 : ℝ) *
            crossingDeriv ((ds + de) / 2) Grp ((derivKeysEven L).get j).1
              ((derivKeysEven L).get j).2 := by
  intro diagPm diagRp Gpm Grp
  have hDαne : (Dα : ℝ) ≠ 0 := by exact_mod_cast hDα.ne'
  have hGpm : ∀ n m, Gpm n m = ∑ k ∈ Finset.range K,
      (w k * s k) * pmBlockTaylor C (de - ds) (fun r => radialPowTaylorRec r (p k)) n m :=
    fun n m => (pmBlockTaylor_linear_comb K C (de - ds) (fun k => w k * s k)
      (fun k r => radialPowTaylorRec r (p k)) n m).symm
  have hGrp : ∀ n m, Grp n m = ∑ k ∈ Finset.range K,
      w k * rpBlockTaylor C (de - ds) (fun r => radialPowTaylorRec r (p k)) n m :=
    fun n m => (rpBlockTaylor_linear_comb K C (de - ds) w
      (fun k r => radialPowTaylorRec r (p k)) n m).symm
  have hcdPm : ∀ (a : ℝ) (n m : ℕ), crossingDeriv a Gpm n m =
      ∑ k ∈ Finset.range K, (w k * s k) *
        crossingDeriv a (pmBlockTaylor C (de - ds) (fun r => radialPowTaylorRec r (p k))) n m := by
    intro a n m
    rw [show Gpm = fun i j => ∑ k ∈ Finset.range K,
        (w k * s k) * pmBlockTaylor C (de - ds) (fun r => radialPowTaylorRec r (p k)) i j from
      funext fun i => funext fun j => hGpm i j]
    rw [crossingDeriv_finset_sum]
    exact Finset.sum_congr rfl fun k _ => crossingDeriv_smul _ _ _ _ _
  have hcdRp : ∀ (a : ℝ) (n m : ℕ), crossingDeriv a Grp n m =
      ∑ k ∈ Finset.range K, w k *
        crossingDeriv a (rpBlockTaylor C (de - ds) (fun r => radialPowTaylorRec r (p k))) n m := by
    intro a n m
    rw [show Grp = fun i j => ∑ k ∈ Finset.range K,
        w k * rpBlockTaylor C (de - ds) (fun r => radialPowTaylorRec r (p k)) i j from
      funext fun i => funext fun j => hGrp i j]
    rw [crossingDeriv_finset_sum]
    exact Finset.sum_congr rfl fun k _ => crossingDeriv_smul _ _ _ _ _
  have hterm : ∀ k, (Dα : ℝ) * (w k * oddPsiL hL (mixedVecOfIntList L Dα αList) ds de C (s k)
      (p k)) =
      (∑ j : Fin (derivKeysOdd L).length,
          ((αList 2).getD j.1 0 : ℝ) *
            ((w k * s k) * crossingDeriv ((ds + de) / 2)
              (pmBlockTaylor C (de - ds) (fun r => radialPowTaylorRec r (p k)))
              ((derivKeysOdd L).get j).1 ((derivKeysOdd L).get j).2) +
       ∑ j : Fin (derivKeysOdd L).length,
          ((αList 3).getD j.1 0 : ℝ) *
            (w k * crossingDeriv ((ds + de) / 2)
              (rpBlockTaylor C (de - ds) (fun r => radialPowTaylorRec r (p k)))
              ((derivKeysOdd L).get j).1 ((derivKeysOdd L).get j).2)) -
       ∑ j : Fin (derivKeysEven L).length,
          ((αList 4).getD j.1 0 : ℝ) *
            (w k * crossingDeriv ((ds + de) / 2)
              (rpBlockTaylor C (de - ds) (fun r => radialPowTaylorRec r (p k)))
              ((derivKeysEven L).get j).1 ((derivKeysEven L).get j).2) := by
    intro k
    unfold oddPsiL mixedPairL
    rw [Fin.sum_univ_five]
    simp only [oddTermVecL, mixedVecOfIntList, oddCrossingVecL, evenCrossingVecL,
      mul_zero, Finset.sum_const_zero, zero_add]
    have h2 : (Dα : ℝ) * (w k * ∑ j : Fin (nCompL L),
        (((αList 2).getD j.1 0 : ℝ) / (Dα : ℝ)) *
          (s k * crossingDeriv ((ds + de) / 2)
            (pmBlockTaylor C (de - ds) (fun r => radialPowTaylorRec r (p k)))
            ((derivKeysOdd L).get j).1 ((derivKeysOdd L).get j).2)) =
        ∑ j : Fin (derivKeysOdd L).length, ((αList 2).getD j.1 0 : ℝ) *
          ((w k * s k) * crossingDeriv ((ds + de) / 2)
            (pmBlockTaylor C (de - ds) (fun r => radialPowTaylorRec r (p k)))
            ((derivKeysOdd L).get j).1 ((derivKeysOdd L).get j).2) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_; field_simp [hDαne]
    have h3 : (Dα : ℝ) * (w k * ∑ j : Fin (nCompL L),
        (((αList 3).getD j.1 0 : ℝ) / (Dα : ℝ)) *
          crossingDeriv ((ds + de) / 2)
            (rpBlockTaylor C (de - ds) (fun r => radialPowTaylorRec r (p k)))
            ((derivKeysOdd L).get j).1 ((derivKeysOdd L).get j).2) =
        ∑ j : Fin (derivKeysOdd L).length, ((αList 3).getD j.1 0 : ℝ) *
          (w k * crossingDeriv ((ds + de) / 2)
            (rpBlockTaylor C (de - ds) (fun r => radialPowTaylorRec r (p k)))
            ((derivKeysOdd L).get j).1 ((derivKeysOdd L).get j).2) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_; field_simp [hDαne]
    have h4 : (Dα : ℝ) * (w k * ∑ j : Fin (nCompL L),
        (((αList 4).getD j.1 0 : ℝ) / (Dα : ℝ)) *
          (-crossingDeriv ((ds + de) / 2)
            (rpBlockTaylor C (de - ds) (fun r => radialPowTaylorRec r (p k)))
            ((derivKeysEven L).get (j.cast (derivKeysEven_length_eq_odd hL).symm)).1
            ((derivKeysEven L).get (j.cast (derivKeysEven_length_eq_odd hL).symm)).2)) =
        -(∑ j : Fin (derivKeysEven L).length, ((αList 4).getD j.1 0 : ℝ) *
          (w k * crossingDeriv ((ds + de) / 2)
            (rpBlockTaylor C (de - ds) (fun r => radialPowTaylorRec r (p k)))
            ((derivKeysEven L).get j).1 ((derivKeysEven L).get j).2)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Fintype.sum_equiv (finCongr (derivKeysEven_length_eq_odd hL).symm) _ _ fun j => ?_
      simp only [finCongr_apply, Fin.val_cast]
      field_simp [hDαne]
    rw [mul_add, mul_add, mul_add, mul_add, h2, h3, h4]; ring
  rw [Finset.mul_sum]
  simp_rw [hterm]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hchanPm : ∀ (keys : List (ℕ × ℕ)) (αRow : List ℤ),
      (∑ k ∈ Finset.range K, ∑ j : Fin keys.length,
        ((αRow.getD j.1 0 : ℤ) : ℝ) *
          ((w k * s k) * crossingDeriv ((ds + de) / 2)
            (pmBlockTaylor C (de - ds) (fun r => radialPowTaylorRec r (p k)))
            (keys.get j).1 (keys.get j).2)) =
      ∑ j : Fin keys.length, ((αRow.getD j.1 0 : ℤ) : ℝ) *
        crossingDeriv ((ds + de) / 2) Gpm (keys.get j).1 (keys.get j).2 := by
    intro keys αRow
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hcdPm, Finset.mul_sum]
  have hchanRp : ∀ (keys : List (ℕ × ℕ)) (αRow : List ℤ),
      (∑ k ∈ Finset.range K, ∑ j : Fin keys.length,
        ((αRow.getD j.1 0 : ℤ) : ℝ) *
          (w k * crossingDeriv ((ds + de) / 2)
            (rpBlockTaylor C (de - ds) (fun r => radialPowTaylorRec r (p k)))
            (keys.get j).1 (keys.get j).2)) =
      ∑ j : Fin keys.length, ((αRow.getD j.1 0 : ℤ) : ℝ) *
        crossingDeriv ((ds + de) / 2) Grp (keys.get j).1 (keys.get j).2 := by
    intro keys αRow
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hcdRp, Finset.mul_sum]
  rw [hchanPm, hchanRp, hchanRp]

/-! ### C.2. Shifted 1D `vPowPolyI` Contraction & `TM2` Block Evaluation -/

/-- Exact midpoint-plus-deviation decomposition of `a ∈ [loN/Dr, hiN/Dr]`:
`aMid = (loN + hiN) / (2 Dr)` and `|a - aMid| ≤ (hiN - loN) / (2 Dr)`. -/
def rectMidI (S : ℕ) (loN hiN : ℤ) (Dr : ℕ) : SInterval :=
  SInterval.ofRat S (loN + hiN) (2 * Dr)

def rectDevI (S : ℕ) (loN hiN : ℤ) (Dr : ℕ) : SInterval :=
  let hI := SInterval.ofRat S (hiN - loN) (2 * Dr)
  ⟨-hI.hi, hI.hi⟩

theorem mem_rectMidI {S : ℕ} (hS : 0 < S) (loN hiN : ℤ) {Dr : ℕ} (hDr : 0 < Dr) :
    (rectMidI S loN hiN Dr).Mem S (((loN : ℝ) + (hiN : ℝ)) / (2 * (Dr : ℝ))) := by
  have h := SInterval.mem_ofRat hS (loN + hiN) (by omega : 0 < 2 * Dr)
  simpa [rectMidI, Int.cast_add, Nat.cast_mul, Nat.cast_ofNat] using h

theorem mem_rectDevI {S : ℕ} (hS : 0 < S) {loN hiN : ℤ} {Dr : ℕ} (hDr : 0 < Dr) {a : ℝ}
    (ha0 : (loN : ℝ) / (Dr : ℝ) ≤ a) (ha1 : a ≤ (hiN : ℝ) / (Dr : ℝ)) :
    (rectDevI S loN hiN Dr).Mem S (a - ((loN : ℝ) + (hiN : ℝ)) / (2 * (Dr : ℝ))) := by
  have hDrR : (0 : ℝ) < (Dr : ℝ) := by exact_mod_cast hDr
  have hmid : (SInterval.ofRat S (hiN - loN) (2 * Dr)).Mem S
      (((hiN : ℝ) - (loN : ℝ)) / (2 * (Dr : ℝ))) := by
    have h := SInterval.mem_ofRat hS (hiN - loN) (by omega : 0 < 2 * Dr)
    simpa [Int.cast_sub, Nat.cast_mul, Nat.cast_ofNat] using h
  have hlo : -(((hiN : ℝ) - (loN : ℝ)) / (2 * (Dr : ℝ))) ≤
      a - ((loN : ℝ) + (hiN : ℝ)) / (2 * (Dr : ℝ)) := by
    have : ((loN : ℝ) + (hiN : ℝ)) / (2 * (Dr : ℝ)) -
        ((hiN : ℝ) - (loN : ℝ)) / (2 * (Dr : ℝ)) = (loN : ℝ) / (Dr : ℝ) := by
      field_simp [hDrR.ne']; ring
    linarith
  have hhi : a - ((loN : ℝ) + (hiN : ℝ)) / (2 * (Dr : ℝ)) ≤
      ((hiN : ℝ) - (loN : ℝ)) / (2 * (Dr : ℝ)) := by
    have : ((loN : ℝ) + (hiN : ℝ)) / (2 * (Dr : ℝ)) +
        ((hiN : ℝ) - (loN : ℝ)) / (2 * (Dr : ℝ)) = (hiN : ℝ) / (Dr : ℝ) := by
      field_simp [hDrR.ne']; ring
    linarith
  refine ⟨?_, ?_⟩
  · unfold rectDevI; dsimp only
    have : (((-(SInterval.ofRat S (hiN - loN) (2 * Dr)).hi : ℤ) : ℝ) / (S : ℝ)) =
        -(((SInterval.ofRat S (hiN - loN) (2 * Dr)).hi : ℝ) / (S : ℝ)) := by
      push_cast; ring
    rw [this]; linarith [hmid.2]
  · exact le_trans hhi hmid.2

/-- 1D polynomial in `δa = a - aMid` with `SInterval` coefficients (`p[d]` = coeff of `δa^d`). -/
abbrev Poly1I := List SInterval

/-- Soundness predicate for `Poly1I` representing `δa ↦ f δa` of degree `≤ d`. -/
def Poly1I.Mem (S d : ℕ) (P : Poly1I) (f : ℝ → ℝ) : Prop :=
  ∃ c : ℕ → ℝ, (∀ k ≤ d, (P.getD k SInterval.zero).Mem S (c k)) ∧
    ∀ δa : ℝ, f δa = ∑ k ∈ Finset.range (d + 1), c k * δa ^ k

def Poly1I.mulLin (S : ℕ) (P : Poly1I) (c0I c1I : SInterval) : Poly1I :=
  let n := P.length
  (List.range (n + 1)).map fun k =>
    let t0 := if k < n then (P.getD k SInterval.zero).mul S c0I else SInterval.zero
    let t1 := if 0 < k then (P.getD (k - 1) SInterval.zero).mul S c1I else SInterval.zero
    t0.add t1

def Poly1I.mul (S : ℕ) (P Q : Poly1I) (d : ℕ) : Poly1I :=
  (List.range (d + 1)).map fun k =>
    SInterval.sumRange (k + 1) fun j =>
      (P.getD j SInterval.zero).mul S (Q.getD (k - j) SInterval.zero)

def Poly1I.smulInt (c : ℤ) (P : Poly1I) : Poly1I :=
  P.map (SInterval.smulInt c)

def Poly1I.divNat (P : Poly1I) (d : ℕ) : Poly1I :=
  P.map (fun I => I.divNat d)

private theorem getD_map_range_poly {α : Type*} (dflt : α) (n : ℕ) (f : ℕ → α)
    (k : ℕ) (hk : k < n) : ((List.range n).map f).getD k dflt = f k := by
  simp [List.getD_eq_getElem?_getD, hk]

private theorem getD_map_poly {α β : Type*} (d1 : α) (d2 : β) (f : α → β)
    (hf : f d1 = d2) (l : List α) (k : ℕ) :
    (l.map f).getD k d2 = f (l.getD k d1) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[k]? <;> simp [hf]

theorem Poly1I.mem_mulLin {S d : ℕ} (hS : 0 < S) {P : Poly1I} {f : ℝ → ℝ}
    (hlen : P.length = d + 1) (hP : Poly1I.Mem S d P f)
    {c0I c1I : SInterval} {c0 c1 : ℝ} (hc0 : c0I.Mem S c0) (hc1 : c1I.Mem S c1) :
    (Poly1I.mulLin S P c0I c1I).length = d + 2 ∧
    Poly1I.Mem S (d + 1) (Poly1I.mulLin S P c0I c1I) (fun δa => f δa * (c0 + c1 * δa)) := by
  rcases hP with ⟨c, hc, hf⟩
  refine ⟨by simp [Poly1I.mulLin, hlen], fun k =>
    (if k ≤ d then c k * c0 else 0) + (if 0 < k then c (k - 1) * c1 else 0), ?_, ?_⟩
  · intro k hk
    unfold Poly1I.mulLin; dsimp only
    rw [getD_map_range_poly _ (P.length + 1) _ k (by omega)]
    have ht0 : (if k < P.length then (P.getD k SInterval.zero).mul S c0I else SInterval.zero).Mem S
        (if k ≤ d then c k * c0 else 0) := by
      by_cases hkd : k ≤ d
      · have hkl : k < P.length := by omega
        simp only [hkl, hkd, ↓reduceIte]
        exact SInterval.mem_mul hS (hc k hkd) hc0
      · have hkl : ¬ k < P.length := by omega
        simp only [hkl, hkd, ↓reduceIte]
        exact SInterval.mem_zero S
    have ht1 : (if 0 < k then (P.getD (k - 1) SInterval.zero).mul S c1I else SInterval.zero).Mem S
        (if 0 < k then c (k - 1) * c1 else 0) := by
      by_cases hk0 : 0 < k
      · simp only [hk0, ↓reduceIte]
        exact SInterval.mem_mul hS (hc (k - 1) (by omega)) hc1
      · simp only [hk0, ↓reduceIte]
        exact SInterval.mem_zero S
    exact SInterval.mem_add ht0 ht1
  · intro δa
    dsimp only
    rw [hf δa, mul_add, Finset.sum_mul, Finset.sum_mul]
    simp only [add_mul, Finset.sum_add_distrib]
    congr 1
    · symm
      rw [Finset.sum_range_succ]
      have hlast : (if d + 1 ≤ d then c (d + 1) * c0 else 0) * δa ^ (d + 1) = 0 := by
        simp [show ¬ d + 1 ≤ d by omega]
      rw [hlast, add_zero]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      simp only [hkd, ↓reduceIte]; ring
    · symm
      rw [Finset.sum_range_succ']
      simp only [Nat.lt_irrefl, ↓reduceIte, zero_mul, add_zero, Nat.succ_pos, Nat.add_sub_cancel]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [pow_succ]; ring

/-- Degree-`k` polynomial in `δa` for `descPochReal (aMid + δa) k`. -/
def polyDescPochI (S : ℕ) (aMidI : SInterval) : ℕ → Poly1I
  | 0 => [SInterval.ofInt S 1]
  | k + 1 =>
      Poly1I.mulLin S (polyDescPochI S aMidI k)
        (aMidI.sub (SInterval.ofInt S (k : ℤ))) (SInterval.ofInt S 1)

theorem polyDescPochI_mem {S : ℕ} (hS : 0 < S) {aMidI : SInterval} {aMid : ℝ}
    (ha : aMidI.Mem S aMid) (k : ℕ) :
    (polyDescPochI S aMidI k).length = k + 1 ∧
    Poly1I.Mem S k (polyDescPochI S aMidI k) (fun δa => descPochReal (aMid + δa) k) := by
  induction k with
  | zero =>
    refine ⟨rfl, fun _ => 1, fun j hj => ?_, fun δa => by simp [descPochReal]⟩
    obtain rfl : j = 0 := by omega
    simpa [polyDescPochI] using SInterval.mem_ofInt hS 1
  | succ k ih =>
    have hstep := Poly1I.mem_mulLin hS ih.1 ih.2
      (SInterval.mem_sub ha (SInterval.mem_ofInt hS (k : ℤ))) (SInterval.mem_ofInt hS 1)
    have hfn : (fun δa => descPochReal (aMid + δa) (k + 1)) =
        fun δa => descPochReal (aMid + δa) k * (aMid - ((k : ℤ) : ℝ) + ((1 : ℤ) : ℝ) * δa) := by
      ext δa; rw [descPochReal]; push_cast; ring
    refine ⟨hstep.1, ?_⟩
    rw [hfn]; exact hstep.2

/-- Degree-`m` polynomial in `δa` for `descPochReal (2 * (aMid + δa) - 2 * n) m`. -/
def polyDescPoch2I (S : ℕ) (aMidI : SInterval) (n : ℕ) : ℕ → Poly1I
  | 0 => [SInterval.ofInt S 1]
  | m + 1 =>
      Poly1I.mulLin S (polyDescPoch2I S aMidI n m)
        ((aMidI.smulInt 2).sub (SInterval.ofInt S ((2 * n + m : ℕ) : ℤ)))
        (SInterval.ofInt S 2)

theorem polyDescPoch2I_mem {S : ℕ} (hS : 0 < S) {aMidI : SInterval} {aMid : ℝ}
    (ha : aMidI.Mem S aMid) (n m : ℕ) :
    (polyDescPoch2I S aMidI n m).length = m + 1 ∧
    Poly1I.Mem S m (polyDescPoch2I S aMidI n m)
      (fun δa => descPochReal (2 * (aMid + δa) - 2 * (n : ℝ)) m) := by
  induction m with
  | zero =>
    refine ⟨rfl, fun _ => 1, fun j hj => ?_, fun δa => by simp [descPochReal]⟩
    obtain rfl : j = 0 := by omega
    simpa [polyDescPoch2I] using SInterval.mem_ofInt hS 1
  | succ m ih =>
    have hc0 : ((aMidI.smulInt 2).sub (SInterval.ofInt S ((2 * n + m : ℕ) : ℤ))).Mem S
        (2 * aMid - (2 * (n : ℝ) + (m : ℝ))) := by
      have h := SInterval.mem_sub (SInterval.mem_smulInt 2 ha)
        (SInterval.mem_ofInt hS ((2 * n + m : ℕ) : ℤ))
      simpa [Int.cast_natCast, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using h
    have hstep := Poly1I.mem_mulLin hS ih.1 ih.2 hc0 (SInterval.mem_ofInt hS 2)
    have hfn : (fun δa => descPochReal (2 * (aMid + δa) - 2 * (n : ℝ)) (m + 1)) =
        fun δa => descPochReal (2 * (aMid + δa) - 2 * (n : ℝ)) m *
          (2 * aMid - (2 * (n : ℝ) + (m : ℝ)) + ((2 : ℤ) : ℝ) * δa) := by
      ext δa; rw [descPochReal]; push_cast; ring
    refine ⟨hstep.1, ?_⟩
    rw [hfn]; exact hstep.2

/-- Degree-`(n + m)` shifted 1D polynomial in `δa = a - aMid` for `vPowTaylor (aMid + δa) n m`. -/
def vPowPolyI (S : ℕ) (aMidI : SInterval) (n m : ℕ) : Poly1I :=
  let p1 := Poly1I.smulInt ((-4 : ℤ) ^ n) (Poly1I.divNat (polyDescPochI S aMidI n) n.factorial)
  let p2 := Poly1I.smulInt ((-2 : ℤ) ^ m) (Poly1I.divNat (polyDescPoch2I S aMidI n m) m.factorial)
  Poly1I.mul S p1 p2 (n + m)

theorem vPowPolyI_mem {S : ℕ} (hS : 0 < S) {aMidI : SInterval} {aMid : ℝ}
    (ha : aMidI.Mem S aMid) (n m : ℕ) :
    Poly1I.Mem S (n + m) (vPowPolyI S aMidI n m) (fun δa => vPowTaylor (aMid + δa) n m) := by
  obtain ⟨h1len, c1, hc1, hf1⟩ := polyDescPochI_mem hS ha n
  obtain ⟨h2len, c2, hc2, hf2⟩ := polyDescPoch2I_mem hS ha n m
  let a1 : ℕ → ℝ := fun j => if j ≤ n then (-4 : ℝ) ^ n * (c1 j / (n.factorial : ℝ)) else 0
  let a2 : ℕ → ℝ := fun j => if j ≤ m then (-2 : ℝ) ^ m * (c2 j / (m.factorial : ℝ)) else 0
  have ha1 : ∀ j,
      ((Poly1I.smulInt ((-4 : ℤ) ^ n)
        (Poly1I.divNat (polyDescPochI S aMidI n) n.factorial)).getD j SInterval.zero).Mem S
        (a1 j) := by
    intro j
    rw [Poly1I.smulInt, Poly1I.divNat,
      getD_map_poly SInterval.zero SInterval.zero _ (by simp [SInterval.smulInt, SInterval.zero]),
      getD_map_poly SInterval.zero SInterval.zero _
        (SInterval.divNat_zero (Nat.factorial_pos n))]
    by_cases hjn : j ≤ n
    · simp only [a1, hjn, ↓reduceIte]
      have h := SInterval.mem_smulInt ((-4 : ℤ) ^ n)
        (SInterval.mem_divNat hS (hc1 j hjn) (Nat.factorial_pos n))
      simpa [Int.cast_pow, Int.cast_neg, Int.cast_ofNat] using h
    · simp only [a1, hjn, ↓reduceIte]
      have hnone : (polyDescPochI S aMidI n).getD j SInterval.zero = SInterval.zero := by
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (by omega : (polyDescPochI S aMidI n).length ≤ j)]
        rfl
      rw [hnone, SInterval.divNat_zero (Nat.factorial_pos n)]
      simpa using SInterval.mem_smulInt ((-4 : ℤ) ^ n) (SInterval.mem_zero S)
  have ha2 : ∀ j,
      ((Poly1I.smulInt ((-2 : ℤ) ^ m)
        (Poly1I.divNat (polyDescPoch2I S aMidI n m) m.factorial)).getD j SInterval.zero).Mem S
        (a2 j) := by
    intro j
    rw [Poly1I.smulInt, Poly1I.divNat,
      getD_map_poly SInterval.zero SInterval.zero _ (by simp [SInterval.smulInt, SInterval.zero]),
      getD_map_poly SInterval.zero SInterval.zero _
        (SInterval.divNat_zero (Nat.factorial_pos m))]
    by_cases hjm : j ≤ m
    · simp only [a2, hjm, ↓reduceIte]
      have h := SInterval.mem_smulInt ((-2 : ℤ) ^ m)
        (SInterval.mem_divNat hS (hc2 j hjm) (Nat.factorial_pos m))
      simpa [Int.cast_pow, Int.cast_neg, Int.cast_ofNat] using h
    · simp only [a2, hjm, ↓reduceIte]
      have hnone : (polyDescPoch2I S aMidI n m).getD j SInterval.zero = SInterval.zero := by
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (by omega : (polyDescPoch2I S aMidI n m).length ≤ j)]
        rfl
      rw [hnone, SInterval.divNat_zero (Nat.factorial_pos m)]
      simpa using SInterval.mem_smulInt ((-2 : ℤ) ^ m) (SInterval.mem_zero S)
  refine ⟨fun k => ∑ j ∈ Finset.range (k + 1), a1 j * a2 (k - j), ?_, ?_⟩
  · intro k hk
    unfold vPowPolyI Poly1I.mul; dsimp only
    rw [getD_map_range_poly _ (n + m + 1) _ k (by omega)]
    exact SInterval.sumRange_mem (k + 1) _ _ fun j _ => SInterval.mem_mul hS (ha1 j) (ha2 (k - j))
  · intro δa
    dsimp only at hf1 hf2 ⊢
    unfold vPowTaylor
    rw [hf1 δa, hf2 δa]
    have h1 : (-4 : ℝ) ^ n * ((∑ k ∈ Finset.range (n + 1), c1 k * δa ^ k) / (n.factorial : ℝ)) =
        ∑ j ∈ Finset.range (n + 1), a1 j * δa ^ j := by
      rw [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      simp only [a1, hjn, ↓reduceIte]; ring
    have h2 : (-2 : ℝ) ^ m * ((∑ k ∈ Finset.range (m + 1), c2 k * δa ^ k) / (m.factorial : ℝ)) =
        ∑ j ∈ Finset.range (m + 1), a2 j * δa ^ j := by
      rw [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      simp only [a2, hjm, ↓reduceIte]; ring
    rw [h1, h2]
    have hprod : (∑ j ∈ Finset.range (n + 1), a1 j * δa ^ j) *
        (∑ l ∈ Finset.range (m + 1), a2 l * δa ^ l) =
        ∑ k ∈ Finset.range (n + m + 1),
          (∑ j ∈ Finset.range (k + 1), a1 j * a2 (k - j)) * δa ^ k := by
      rw [Finset.sum_mul_sum, ← Finset.sum_product']
      have hbig : (∑ x ∈ Finset.range (n + 1) ×ˢ Finset.range (m + 1),
            (a1 x.1 * δa ^ x.1) * (a2 x.2 * δa ^ x.2)) =
          ∑ x ∈ Finset.range (n + m + 1) ×ˢ Finset.range (n + m + 1),
            if x.1 + x.2 ≤ n + m then a1 x.1 * a2 x.2 * δa ^ (x.1 + x.2) else 0 := by
        symm
        rw [← Finset.sum_subset (Finset.product_subset_product
          (Finset.range_mono (by omega : n + 1 ≤ n + m + 1))
          (Finset.range_mono (by omega : m + 1 ≤ n + m + 1)))]
        · refine Finset.sum_congr rfl fun x hx => ?_
          simp only [Finset.mem_product, Finset.mem_range] at hx
          have hle : x.1 + x.2 ≤ n + m := by omega
          simp only [hle, ↓reduceIte, pow_add]; ring
        · intro x _ hx
          simp only [Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hx
          split_ifs with hle
          · rcases hx with h1 | h2
            · simp [a1, show ¬ x.1 ≤ n by omega]
            · simp [a2, show ¬ x.2 ≤ m by omega]
          · rfl
      rw [hbig]
      have htri : (∑ k ∈ Finset.range (n + m + 1),
            (∑ j ∈ Finset.range (k + 1), a1 j * a2 (k - j)) * δa ^ k) =
          ∑ k ∈ Finset.range (n + m + 1),
            ∑ j ∈ Finset.range (k + 1), a1 j * a2 (k - j) * δa ^ k := by
        refine Finset.sum_congr rfl fun k _ => Finset.sum_mul _ _ _
      rw [htri, Finset.sum_sigma']
      have hsig : (∑ x ∈ Finset.range (n + m + 1) ×ˢ Finset.range (n + m + 1),
            if x.1 + x.2 ≤ n + m then a1 x.1 * a2 x.2 * δa ^ (x.1 + x.2) else 0) =
          ∑ x ∈ (Finset.range (n + m + 1) ×ˢ Finset.range (n + m + 1)).filter
            (fun x => x.1 + x.2 ≤ n + m), a1 x.1 * a2 x.2 * δa ^ (x.1 + x.2) := by
        rw [Finset.sum_filter]
      rw [hsig]
      refine Finset.sum_bij (fun x _ => ⟨x.1 + x.2, x.1⟩) ?_ ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx
        simp only [Finset.mem_sigma, Finset.mem_range]
        omega
      · intro x hx y hy heq
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
        ext <;> omega
      · intro b hb
        simp only [Finset.mem_sigma, Finset.mem_range] at hb
        refine ⟨(b.2, b.1 - b.2), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
        · exact Sigma.ext (by dsimp only; omega) (heq_of_eq rfl)
      · intro x _; simp only [add_tsub_cancel_left]
    exact hprod

/-- Precomputed `vPowPolyI` grid for `2 * n + m ≤ L` at midpoint `aMidI`. -/
def vPowPolyGridI (S L : ℕ) (aMidI : SInterval) : List (List Poly1I) :=
  (List.range (L / 2 + 1)).map fun n =>
    (List.range (L - 2 * n + 1)).map fun m => vPowPolyI S aMidI n m

/-- Shifted-polynomial contraction of a constant `SInterval` 2D table (used for `checkIdRectI`). -/
def channelPairPolyI (S L : ℕ) (keys : List (ℕ × ℕ)) (αRow : List ℤ)
    (aMidI daI : SInterval) (G : List (List SInterval)) : SInterval :=
  let vGrid := vPowPolyGridI S L aMidI
  let daPows := daI.powList S L
  let coeffs := (List.range (L + 1)).map fun d =>
    SInterval.sumRange keys.length fun j =>
      let nm := keys.getD j (0, 0)
      let c := αRow.getD j 0
      if c = 0 then SInterval.zero
      else
        let fac : ℤ := c * ((nm.2.factorial * (2 * nm.1).factorial : ℕ) : ℤ)
        let inner := SInterval.sumRange (nm.1 + 1) fun n1 =>
          SInterval.sumRange (nm.2 + 1) fun m1 =>
            let vp := ((vGrid.getD n1 []).getD m1 []).getD d SInterval.zero
            vp.mul S ((G.getD (nm.1 - n1) []).getD (nm.2 - m1) SInterval.zero)
        inner.smulInt fac
  SInterval.sumRange (L + 1) fun d =>
    (coeffs.getD d SInterval.zero).mul S (daPows.getD d SInterval.zero)

theorem channelPairPolyI_mem {S L : ℕ} (hS : 0 < S) (keys : List (ℕ × ℕ))
    (hkeys : ∀ nm ∈ keys, 2 * nm.1 + nm.2 ≤ L) (αRow : List ℤ)
    {aMidI daI : SInterval} {aMid δa : ℝ} (haM : aMidI.Mem S aMid) (hda : daI.Mem S δa)
    {G : List (List SInterval)} {GR : ℕ → ℕ → ℝ}
    (hG : ∀ n m, 2 * n + m ≤ L →
      ((G.getD n []).getD m SInterval.zero).Mem S (GR n m)) :
    (channelPairPolyI S L keys αRow aMidI daI G).Mem S
      (∑ j : Fin keys.length, ((αRow.getD j.1 0 : ℤ) : ℝ) *
        crossingDeriv (aMid + δa) GR (keys.get j).1 (keys.get j).2) := by
  have hvp : ∀ n1 m1, 2 * n1 + m1 ≤ L →
      Poly1I.Mem S (n1 + m1) (((vPowPolyGridI S L aMidI).getD n1 []).getD m1 [])
        (fun x => vPowTaylor (aMid + x) n1 m1) := by
    intro n1 m1 hnm
    unfold vPowPolyGridI
    rw [getD_map_range_poly _ (L / 2 + 1) _ n1 (by omega),
      getD_map_range_poly _ (L - 2 * n1 + 1) _ m1 (by omega)]
    exact vPowPolyI_mem hS haM n1 m1
  choose vc hvc hvf using hvp
  let coeffR : ℕ → ℝ := fun d =>
    ∑ j ∈ Finset.range keys.length,
      if hj : j < keys.length then
        let nm := keys[j]'hj
        if αRow.getD j 0 = 0 then 0
        else
          (((αRow.getD j 0) * ((nm.2.factorial * (2 * nm.1).factorial : ℕ) : ℤ) : ℤ) : ℝ) *
            ∑ n1 ∈ Finset.range (nm.1 + 1), ∑ m1 ∈ Finset.range (nm.2 + 1),
              (if h : 2 * n1 + m1 ≤ L ∧ d ≤ n1 + m1 then vc n1 m1 h.1 d else 0) *
                GR (nm.1 - n1) (nm.2 - m1)
      else 0
  have hcoeff : ∀ d ≤ L,
      (((List.range (L + 1)).map fun d' =>
        SInterval.sumRange keys.length fun j =>
          let nm := keys.getD j (0, 0)
          let c := αRow.getD j 0
          if c = 0 then SInterval.zero
          else
            let fac : ℤ := c * ((nm.2.factorial * (2 * nm.1).factorial : ℕ) : ℤ)
            let inner := SInterval.sumRange (nm.1 + 1) fun n1 =>
              SInterval.sumRange (nm.2 + 1) fun m1 =>
                let vp := (((vPowPolyGridI S L aMidI).getD n1 []).getD m1 []).getD d'
                  SInterval.zero
                vp.mul S ((G.getD (nm.1 - n1) []).getD (nm.2 - m1) SInterval.zero)
            inner.smulInt fac).getD d SInterval.zero).Mem S (coeffR d) := by
    intro d hd
    rw [getD_map_range_poly _ (L + 1) _ d (by omega)]
    refine SInterval.sumRange_mem keys.length _ _ fun j hj => ?_
    have hget : keys.getD j (0, 0) = keys[j]'hj := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    have hle : 2 * (keys[j]'hj).1 + (keys[j]'hj).2 ≤ L := hkeys _ (List.getElem_mem hj)
    simp only [hj, ↓reduceDIte, hget]
    by_cases hc0 : αRow.getD j 0 = 0
    · simp only [hc0, ↓reduceIte]; exact SInterval.mem_zero S
    · simp only [hc0, ↓reduceIte]
      refine SInterval.mem_smulInt _ ?_
      refine SInterval.sumRange_mem ((keys[j]'hj).1 + 1) _ _ fun n1 hn1 => ?_
      refine SInterval.sumRange_mem ((keys[j]'hj).2 + 1) _ _ fun m1 hm1 => ?_
      have hnm1 : 2 * n1 + m1 ≤ L := by omega
      have hG1 := hG ((keys[j]'hj).1 - n1) ((keys[j]'hj).2 - m1) (by omega)
      by_cases hdn : d ≤ n1 + m1
      · simp only [hnm1, hdn, and_self, ↓reduceDIte]
        exact SInterval.mem_mul hS (hvc n1 m1 hnm1 d hdn) hG1
      · simp only [show ¬ (2 * n1 + m1 ≤ L ∧ d ≤ n1 + m1) from fun h => hdn h.2, ↓reduceDIte]
        have hlen : (((vPowPolyGridI S L aMidI).getD n1 []).getD m1 []).length = n1 + m1 + 1 := by
          unfold vPowPolyGridI
          rw [getD_map_range_poly _ (L / 2 + 1) _ n1 (by omega),
            getD_map_range_poly _ (L - 2 * n1 + 1) _ m1 (by omega)]
          simp [vPowPolyI, Poly1I.mul]
        have hnone : ((((vPowPolyGridI S L aMidI).getD n1 []).getD m1 []).getD d SInterval.zero) =
            SInterval.zero := by
          rw [List.getD_eq_getElem?_getD,
            List.getElem?_eq_none (by omega :
              (((vPowPolyGridI S L aMidI).getD n1 []).getD m1 []).length ≤ d)]
          rfl
        rw [hnone]
        exact SInterval.mem_mul hS (SInterval.mem_zero S) hG1
  have hsum := SInterval.sumRange_mem (L + 1)
    (fun d => (((List.range (L + 1)).map fun d' =>
      SInterval.sumRange keys.length fun j =>
        let nm := keys.getD j (0, 0)
        let c := αRow.getD j 0
        if c = 0 then SInterval.zero
        else
          let fac : ℤ := c * ((nm.2.factorial * (2 * nm.1).factorial : ℕ) : ℤ)
          let inner := SInterval.sumRange (nm.1 + 1) fun n1 =>
            SInterval.sumRange (nm.2 + 1) fun m1 =>
              let vp := (((vPowPolyGridI S L aMidI).getD n1 []).getD m1 []).getD d'
                SInterval.zero
              vp.mul S ((G.getD (nm.1 - n1) []).getD (nm.2 - m1) SInterval.zero)
          inner.smulInt fac).getD d SInterval.zero).mul S
      ((daI.powList S L).getD d SInterval.zero))
    (fun d => coeffR d * δa ^ d)
    (fun d hd => SInterval.mem_mul hS (hcoeff d (by omega))
      (SInterval.mem_powList hS hda (by omega)))
  have heq : ∑ d ∈ Finset.range (L + 1), coeffR d * δa ^ d =
      ∑ j : Fin keys.length, ((αRow.getD j.1 0 : ℤ) : ℝ) *
        crossingDeriv (aMid + δa) GR (keys.get j).1 (keys.get j).2 := by
    have h1 : ∑ d ∈ Finset.range (L + 1), coeffR d * δa ^ d =
        ∑ d ∈ Finset.range (L + 1), ∑ j ∈ Finset.range keys.length,
          (if hj : j < keys.length then
            let nm := keys[j]'hj
            if αRow.getD j 0 = 0 then 0
            else
              (((αRow.getD j 0) * ((nm.2.factorial * (2 * nm.1).factorial : ℕ) : ℤ) : ℤ) : ℝ) *
                (∑ n1 ∈ Finset.range (nm.1 + 1), ∑ m1 ∈ Finset.range (nm.2 + 1),
                  (if h : 2 * n1 + m1 ≤ L ∧ d ≤ n1 + m1 then vc n1 m1 h.1 d else 0) *
                    GR (nm.1 - n1) (nm.2 - m1))
          else 0) * δa ^ d :=
      Finset.sum_congr rfl fun d _ => Finset.sum_mul _ _ _
    rw [h1, Finset.sum_comm, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : j.1 < keys.length := j.2
    have hle : 2 * (keys[j.1]'hj).1 + (keys[j.1]'hj).2 ≤ L := hkeys _ (List.getElem_mem hj)
    simp only [hj, ↓reduceDIte, List.get_eq_getElem]
    by_cases hc0 : αRow.getD j.1 0 = 0
    · simp only [hc0, ↓reduceIte, zero_mul, Finset.sum_const_zero, Int.cast_zero]
    · simp only [hc0, ↓reduceIte]
      have hfac : (((αRow.getD j.1 0 *
          (((keys[j.1]'hj).2.factorial * (2 * (keys[j.1]'hj).1).factorial : ℕ) : ℤ) : ℤ) : ℝ)) =
          ((αRow.getD j.1 0 : ℤ) : ℝ) *
            (((keys[j.1]'hj).2.factorial : ℝ) * ((2 * (keys[j.1]'hj).1).factorial : ℝ)) := by
        push_cast; ring
      have hpull : (∑ d ∈ Finset.range (L + 1),
          ((((αRow.getD j.1 0 *
            (((keys[j.1]'hj).2.factorial * (2 * (keys[j.1]'hj).1).factorial : ℕ) : ℤ) : ℤ) : ℝ)) *
            ∑ n1 ∈ Finset.range ((keys[j.1]'hj).1 + 1),
              ∑ m1 ∈ Finset.range ((keys[j.1]'hj).2 + 1),
                (if h : 2 * n1 + m1 ≤ L ∧ d ≤ n1 + m1 then vc n1 m1 h.1 d else 0) *
                  GR ((keys[j.1]'hj).1 - n1) ((keys[j.1]'hj).2 - m1)) * δa ^ d) =
          ((αRow.getD j.1 0 : ℤ) : ℝ) *
            (((keys[j.1]'hj).2.factorial : ℝ) * ((2 * (keys[j.1]'hj).1).factorial : ℝ)) *
          ∑ d ∈ Finset.range (L + 1),
            (∑ n1 ∈ Finset.range ((keys[j.1]'hj).1 + 1),
              ∑ m1 ∈ Finset.range ((keys[j.1]'hj).2 + 1),
                (if h : 2 * n1 + m1 ≤ L ∧ d ≤ n1 + m1 then vc n1 m1 h.1 d else 0) *
                  GR ((keys[j.1]'hj).1 - n1) ((keys[j.1]'hj).2 - m1)) * δa ^ d := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => ?_; rw [hfac]; ring
      rw [hpull, crossingDeriv, mul2DTaylor]
      have hinner : ∑ d ∈ Finset.range (L + 1),
          (∑ n1 ∈ Finset.range ((keys[j.1]'hj).1 + 1),
            ∑ m1 ∈ Finset.range ((keys[j.1]'hj).2 + 1),
              (if h : 2 * n1 + m1 ≤ L ∧ d ≤ n1 + m1 then vc n1 m1 h.1 d else 0) *
                GR ((keys[j.1]'hj).1 - n1) ((keys[j.1]'hj).2 - m1)) * δa ^ d =
          ∑ n1 ∈ Finset.range ((keys[j.1]'hj).1 + 1),
            ∑ m1 ∈ Finset.range ((keys[j.1]'hj).2 + 1),
              vPowTaylor (aMid + δa) n1 m1 *
                GR ((keys[j.1]'hj).1 - n1) ((keys[j.1]'hj).2 - m1) := by
        simp only [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun n1 hn1 => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m1 hm1 => ?_
        have hn1' : n1 ≤ (keys[j.1]'hj).1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn1)
        have hm1' : m1 ≤ (keys[j.1]'hj).2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm1)
        have hnm1 : 2 * n1 + m1 ≤ L := by omega
        have hnmL : n1 + m1 ≤ L := by omega
        have hvf' := hvf n1 m1 hnm1 δa
        dsimp only at hvf'
        rw [hvf', Finset.sum_mul]
        rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hnmL))]
        · refine Finset.sum_congr rfl fun d hd => ?_
          have hdn : d ≤ n1 + m1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
          simp only [hnm1, hdn, and_self, ↓reduceDIte]; ring
        · intro d _ hd
          have hdn : ¬ d ≤ n1 + m1 := by simp only [Finset.mem_range] at hd; omega
          simp [show ¬ (2 * n1 + m1 ≤ L ∧ d ≤ n1 + m1) from fun h => hdn h.2]
      rw [hinner]; ring
  rw [← heq]; exact hsum

/-- Shifted-polynomial contraction of a `TM2` 2D table `G` (eliminating `(ds, de)` wrapping). -/
def channelPairPolyTM2 (S L : ℕ) (keys : List (ℕ × ℕ)) (αRow : List ℤ)
    (aMidI daI : SInterval) (G : List (List TM2)) : TM2 :=
  TM2.strictTable G fun G =>
  SInterval.strictList (daI.powList S L) fun daPows =>
  SInterval.strictGrid (vPowPolyGridI S L aMidI) fun vGrid =>
  let coeffs := (List.range (L + 1)).map fun d =>
    TM2.sumRange keys.length fun j =>
      let nm := keys.getD j (0, 0)
      let c := αRow.getD j 0
      if c = 0 then TM2.zero
      else
        let fac : ℤ := c * ((nm.2.factorial * (2 * nm.1).factorial : ℕ) : ℤ)
        let inner := TM2.sumRange (nm.1 + 1) fun n1 =>
          TM2.sumRange (nm.2 + 1) fun m1 =>
            let vp := ((vGrid.getD n1 []).getD m1 []).getD d SInterval.zero
            ((G.getD (nm.1 - n1) []).getD (nm.2 - m1) TM2.zero).smulI S vp
        inner.smulInt fac
  TM2.strictList coeffs fun coeffs =>
  TM2.sumRange (L + 1) fun d =>
    (coeffs.getD d TM2.zero).smulI S (daPows.getD d SInterval.zero)

theorem channelPairPolyTM2_mem {S L : ℕ} (hS : 0 < S) {h : ℝ} (keys : List (ℕ × ℕ))
    (hkeys : ∀ nm ∈ keys, 2 * nm.1 + nm.2 ≤ L) (αRow : List ℤ)
    {aMidI daI : SInterval} {aMid δa : ℝ} (haM : aMidI.Mem S aMid) (hda : daI.Mem S δa)
    {G : List (List TM2)} {GR : ℝ → ℕ → ℕ → ℝ}
    (hG : ∀ n m, 2 * n + m ≤ L →
      ((G.getD n []).getD m TM2.zero).Mem S h (fun t => GR t n m)) :
    (channelPairPolyTM2 S L keys αRow aMidI daI G).Mem S h
      (fun t => ∑ j : Fin keys.length, ((αRow.getD j.1 0 : ℤ) : ℝ) *
        crossingDeriv (aMid + δa) (GR t) (keys.get j).1 (keys.get j).2) := by
  have hvp : ∀ n1 m1, 2 * n1 + m1 ≤ L →
      Poly1I.Mem S (n1 + m1) (((vPowPolyGridI S L aMidI).getD n1 []).getD m1 [])
        (fun x => vPowTaylor (aMid + x) n1 m1) := by
    intro n1 m1 hnm
    unfold vPowPolyGridI
    rw [getD_map_range_poly _ (L / 2 + 1) _ n1 (by omega),
      getD_map_range_poly _ (L - 2 * n1 + 1) _ m1 (by omega)]
    exact vPowPolyI_mem hS haM n1 m1
  choose vc hvc hvf using hvp
  let coeffR : ℕ → ℝ → ℝ := fun d t =>
    ∑ j ∈ Finset.range keys.length,
      if hj : j < keys.length then
        let nm := keys[j]'hj
        if αRow.getD j 0 = 0 then 0
        else
          (((αRow.getD j 0) * ((nm.2.factorial * (2 * nm.1).factorial : ℕ) : ℤ) : ℤ) : ℝ) *
            ∑ n1 ∈ Finset.range (nm.1 + 1), ∑ m1 ∈ Finset.range (nm.2 + 1),
              (if h : 2 * n1 + m1 ≤ L ∧ d ≤ n1 + m1 then vc n1 m1 h.1 d else 0) *
                GR t (nm.1 - n1) (nm.2 - m1)
      else 0
  have hcoeff : ∀ d ≤ L,
      (((List.range (L + 1)).map fun d' =>
        TM2.sumRange keys.length fun j =>
          let nm := keys.getD j (0, 0)
          let c := αRow.getD j 0
          if c = 0 then TM2.zero
          else
            let fac : ℤ := c * ((nm.2.factorial * (2 * nm.1).factorial : ℕ) : ℤ)
            let inner := TM2.sumRange (nm.1 + 1) fun n1 =>
              TM2.sumRange (nm.2 + 1) fun m1 =>
                let vp := (((vPowPolyGridI S L aMidI).getD n1 []).getD m1 []).getD d'
                  SInterval.zero
                ((G.getD (nm.1 - n1) []).getD (nm.2 - m1) TM2.zero).smulI S vp
            inner.smulInt fac).getD d TM2.zero).Mem S h (coeffR d) := by
    intro d hd
    rw [getD_map_range_poly _ (L + 1) _ d (by omega)]
    refine TM2.mem_sumRange keys.length _ _ fun j hj => ?_
    have hget : keys.getD j (0, 0) = keys[j]'hj := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    have hle : 2 * (keys[j]'hj).1 + (keys[j]'hj).2 ≤ L := hkeys _ (List.getElem_mem hj)
    simp only [hj, ↓reduceDIte, hget]
    by_cases hc0 : αRow.getD j 0 = 0
    · simp only [hc0, ↓reduceIte]; exact TM2.mem_zero S h
    · simp only [hc0, ↓reduceIte]
      refine TM2.mem_smulInt _ ?_
      refine TM2.mem_sumRange ((keys[j]'hj).1 + 1) _ _ fun n1 hn1 => ?_
      refine TM2.mem_sumRange ((keys[j]'hj).2 + 1) _ _ fun m1 hm1 => ?_
      have hnm1 : 2 * n1 + m1 ≤ L := by omega
      have hG1 := hG ((keys[j]'hj).1 - n1) ((keys[j]'hj).2 - m1) (by omega)
      by_cases hdn : d ≤ n1 + m1
      · simp only [hnm1, hdn, and_self, ↓reduceDIte]
        exact TM2.mem_smulI hS (hvc n1 m1 hnm1 d hdn) hG1
      · simp only [show ¬ (2 * n1 + m1 ≤ L ∧ d ≤ n1 + m1) from fun h => hdn h.2, ↓reduceDIte]
        have hlen : (((vPowPolyGridI S L aMidI).getD n1 []).getD m1 []).length = n1 + m1 + 1 := by
          unfold vPowPolyGridI
          rw [getD_map_range_poly _ (L / 2 + 1) _ n1 (by omega),
            getD_map_range_poly _ (L - 2 * n1 + 1) _ m1 (by omega)]
          simp [vPowPolyI, Poly1I.mul]
        have hnone : ((((vPowPolyGridI S L aMidI).getD n1 []).getD m1 []).getD d SInterval.zero) =
            SInterval.zero := by
          rw [List.getD_eq_getElem?_getD,
            List.getElem?_eq_none (by omega :
              (((vPowPolyGridI S L aMidI).getD n1 []).getD m1 []).length ≤ d)]
          rfl
        rw [hnone]
        exact TM2.mem_smulI hS (SInterval.mem_zero S) hG1
  have hsum := TM2.mem_sumRange (L + 1)
    (fun d => (((List.range (L + 1)).map fun d' =>
      TM2.sumRange keys.length fun j =>
        let nm := keys.getD j (0, 0)
        let c := αRow.getD j 0
        if c = 0 then TM2.zero
        else
          let fac : ℤ := c * ((nm.2.factorial * (2 * nm.1).factorial : ℕ) : ℤ)
          let inner := TM2.sumRange (nm.1 + 1) fun n1 =>
            TM2.sumRange (nm.2 + 1) fun m1 =>
              let vp := (((vPowPolyGridI S L aMidI).getD n1 []).getD m1 []).getD d'
                SInterval.zero
              ((G.getD (nm.1 - n1) []).getD (nm.2 - m1) TM2.zero).smulI S vp
          inner.smulInt fac).getD d TM2.zero).smulI S
      ((daI.powList S L).getD d SInterval.zero))
    (fun d t => δa ^ d * coeffR d t)
    (fun d hd => TM2.mem_smulI hS (SInterval.mem_powList hS hda (by omega))
      (hcoeff d (by omega)))
  have heq : (fun t => ∑ d ∈ Finset.range (L + 1), δa ^ d * coeffR d t) =
      fun t => ∑ j : Fin keys.length, ((αRow.getD j.1 0 : ℤ) : ℝ) *
        crossingDeriv (aMid + δa) (GR t) (keys.get j).1 (keys.get j).2 := by
    ext t
    have h1 : ∑ d ∈ Finset.range (L + 1), δa ^ d * coeffR d t =
        ∑ d ∈ Finset.range (L + 1), ∑ j ∈ Finset.range keys.length,
          δa ^ d * (if hj : j < keys.length then
            let nm := keys[j]'hj
            if αRow.getD j 0 = 0 then 0
            else
              (((αRow.getD j 0) * ((nm.2.factorial * (2 * nm.1).factorial : ℕ) : ℤ) : ℤ) : ℝ) *
                (∑ n1 ∈ Finset.range (nm.1 + 1), ∑ m1 ∈ Finset.range (nm.2 + 1),
                  (if h : 2 * n1 + m1 ≤ L ∧ d ≤ n1 + m1 then vc n1 m1 h.1 d else 0) *
                    GR t (nm.1 - n1) (nm.2 - m1))
          else 0) :=
      Finset.sum_congr rfl fun d _ => Finset.mul_sum _ _ _
    rw [h1, Finset.sum_comm, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : j.1 < keys.length := j.2
    have hle : 2 * (keys[j.1]'hj).1 + (keys[j.1]'hj).2 ≤ L := hkeys _ (List.getElem_mem hj)
    simp only [hj, ↓reduceDIte, List.get_eq_getElem]
    by_cases hc0 : αRow.getD j.1 0 = 0
    · simp only [hc0, ↓reduceIte, mul_zero, Finset.sum_const_zero, Int.cast_zero, zero_mul]
    · simp only [hc0, ↓reduceIte]
      have hfac : (((αRow.getD j.1 0 *
          (((keys[j.1]'hj).2.factorial * (2 * (keys[j.1]'hj).1).factorial : ℕ) : ℤ) : ℤ) : ℝ)) =
          ((αRow.getD j.1 0 : ℤ) : ℝ) *
            (((keys[j.1]'hj).2.factorial : ℝ) * ((2 * (keys[j.1]'hj).1).factorial : ℝ)) := by
        push_cast; ring
      have hpull : (∑ d ∈ Finset.range (L + 1), δa ^ d *
          ((((αRow.getD j.1 0 *
            (((keys[j.1]'hj).2.factorial * (2 * (keys[j.1]'hj).1).factorial : ℕ) : ℤ) : ℤ) : ℝ)) *
            ∑ n1 ∈ Finset.range ((keys[j.1]'hj).1 + 1),
              ∑ m1 ∈ Finset.range ((keys[j.1]'hj).2 + 1),
                (if h : 2 * n1 + m1 ≤ L ∧ d ≤ n1 + m1 then vc n1 m1 h.1 d else 0) *
                  GR t ((keys[j.1]'hj).1 - n1) ((keys[j.1]'hj).2 - m1))) =
          ((αRow.getD j.1 0 : ℤ) : ℝ) *
            (((keys[j.1]'hj).2.factorial : ℝ) * ((2 * (keys[j.1]'hj).1).factorial : ℝ)) *
          ∑ d ∈ Finset.range (L + 1),
            (∑ n1 ∈ Finset.range ((keys[j.1]'hj).1 + 1),
              ∑ m1 ∈ Finset.range ((keys[j.1]'hj).2 + 1),
                (if h : 2 * n1 + m1 ≤ L ∧ d ≤ n1 + m1 then vc n1 m1 h.1 d else 0) *
                  GR t ((keys[j.1]'hj).1 - n1) ((keys[j.1]'hj).2 - m1)) * δa ^ d := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => ?_; rw [hfac]; ring
      rw [hpull, crossingDeriv, mul2DTaylor]
      have hinner : ∑ d ∈ Finset.range (L + 1),
          (∑ n1 ∈ Finset.range ((keys[j.1]'hj).1 + 1),
            ∑ m1 ∈ Finset.range ((keys[j.1]'hj).2 + 1),
              (if h : 2 * n1 + m1 ≤ L ∧ d ≤ n1 + m1 then vc n1 m1 h.1 d else 0) *
                GR t ((keys[j.1]'hj).1 - n1) ((keys[j.1]'hj).2 - m1)) * δa ^ d =
          ∑ n1 ∈ Finset.range ((keys[j.1]'hj).1 + 1),
            ∑ m1 ∈ Finset.range ((keys[j.1]'hj).2 + 1),
              vPowTaylor (aMid + δa) n1 m1 *
                GR t ((keys[j.1]'hj).1 - n1) ((keys[j.1]'hj).2 - m1) := by
        simp only [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun n1 hn1 => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m1 hm1 => ?_
        have hn1' : n1 ≤ (keys[j.1]'hj).1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn1)
        have hm1' : m1 ≤ (keys[j.1]'hj).2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm1)
        have hnm1 : 2 * n1 + m1 ≤ L := by omega
        have hnmL : n1 + m1 ≤ L := by omega
        have hvf' := hvf n1 m1 hnm1 δa
        dsimp only at hvf'
        rw [hvf', Finset.sum_mul]
        rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hnmL))]
        · refine Finset.sum_congr rfl fun d hd => ?_
          have hdn : d ≤ n1 + m1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
          simp only [hnm1, hdn, and_self, ↓reduceDIte]; ring
        · intro d _ hd
          have hdn : ¬ d ≤ n1 + m1 := by simp only [Finset.mem_range] at hd; omega
          simp [show ¬ (2 * n1 + m1 ≤ L ∧ d ≤ n1 + m1) from fun h => hdn h.2]
      rw [hinner]; ring
  unfold channelPairPolyTM2
  simp only [TM2.strictTable_eq, TM2.strictList_eq, SInterval.strictList_eq,
    SInterval.strictGrid_eq]
  rw [← heq]; exact hsum

/-- Memoized `TM2` list for `radialPowDerivRec 0..n` evaluated at `pTM`. -/
def radialPowDerivListTM2 (S : ℕ) (hS_I : SInterval) (logd : List SInterval) (pTM : TM2) :
    ℕ → List TM2
  | 0 => [TM2.ofInt S 1]
  | n + 1 =>
      TM2.strictList (radialPowDerivListTM2 S hS_I logd pTM n) fun prev =>
        let s := TM2.sumRange (n + 1) fun j =>
          (prev.getD (n - j) TM2.zero).smulI S
            ((logd.getD j SInterval.zero).smulInt (n.choose j : ℤ))
        (pTM.mul S hS_I s).strict fun nxt => prev ++ [nxt]

private theorem radialPowDerivListTM2_spec {S L : ℕ} (hS : 0 < S) {hS_I : SInterval} {h : ℝ}
    (hh : hS_I.Mem S h) {logd : List SInterval}
    (hlog : ∀ j ≤ L, (logd.getD j SInterval.zero).Mem S (radialLogDerivRec j))
    {pTM : TM2} {pR : ℝ → ℝ} (hp : pTM.Mem S h pR) :
    ∀ n ≤ L, (radialPowDerivListTM2 S hS_I logd pTM n).length = n + 1 ∧
      ∀ k ≤ n, ((radialPowDerivListTM2 S hS_I logd pTM n).getD k TM2.zero).Mem S h
        (fun t => radialPowDerivRec k (pR t)) := by
  intro n
  induction n with
  | zero =>
    intro _
    refine ⟨rfl, fun k hk => ?_⟩
    obtain rfl : k = 0 := by omega
    simpa [radialPowDerivListTM2, radialPowDerivRec] using TM2.mem_ofInt hS h 1
  | succ n ih =>
    intro hn
    obtain ⟨hlen, hprev⟩ := ih (by omega)
    refine ⟨by simp [radialPowDerivListTM2, hlen], fun k hk => ?_⟩
    unfold radialPowDerivListTM2
    simp only [TM2.strictList_eq, TM2.strict_eq]
    by_cases hkn : k ≤ n
    · have hlt : k < (radialPowDerivListTM2 S hS_I logd pTM n).length := by omega
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
      simpa [List.getD_eq_getElem?_getD] using hprev k hkn
    · obtain rfl : k = n + 1 := by omega
      simp only [List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by omega :
          (radialPowDerivListTM2 S hS_I logd pTM n).length ≤ n + 1), hlen, Nat.sub_self,
        List.getElem?_cons_zero, Option.getD_some]
      have hs := TM2.mem_sumRange (n + 1)
        (fun j => ((radialPowDerivListTM2 S hS_I logd pTM n).getD (n - j) TM2.zero).smulI S
          ((logd.getD j SInterval.zero).smulInt (n.choose j : ℤ)))
        (fun j t => ((n.choose j : ℝ) * radialLogDerivRec j) * radialPowDerivRec (n - j) (pR t))
        (fun j hj => TM2.mem_smulI hS
          (by simpa using SInterval.mem_smulInt (n.choose j : ℤ) (hlog j (by omega)))
          (hprev (n - j) (by omega)))
      have hm := TM2.mem_mul hS hh hp hs
      simpa [radialPowDerivRec] using hm

/-- Memoized `TM2` list for `radialPowTaylorRec 0..L` evaluated at `pTM`. -/
def radialPowTaylorListTM2 (S L : ℕ) (hS_I : SInterval) (logd : List SInterval)
    (pTM : TM2) : List TM2 :=
  TM2.strictList (radialPowDerivListTM2 S hS_I logd pTM L) fun dl =>
    (List.range (L + 1)).map fun k => (dl.getD k TM2.zero).divNat k.factorial

theorem radialPowTaylorListTM2_mem {S L : ℕ} (hS : 0 < S) {hS_I : SInterval} {h : ℝ}
    (hh : hS_I.Mem S h) {logd : List SInterval}
    (hlog : ∀ j ≤ L, (logd.getD j SInterval.zero).Mem S (radialLogDerivRec j))
    {pTM : TM2} {pR : ℝ → ℝ} (hp : pTM.Mem S h pR) {k : ℕ} (hk : k ≤ L) :
    ((radialPowTaylorListTM2 S L hS_I logd pTM).getD k TM2.zero).Mem S h
      (fun t => radialPowTaylorRec k (pR t)) := by
  unfold radialPowTaylorListTM2
  simp only [TM2.strictList_eq]
  rw [getD_map_range_poly _ (L + 1) _ k (by omega)]
  have h := (radialPowDerivListTM2_spec hS hh hlog hp L le_rfl).2 k hk
  simpa [radialPowTaylorRec] using TM2.mem_divNat hS h (Nat.factorial_pos k)

/-- 1D Cauchy product of an `SInterval` list and a `TM2` list. -/
def mul1DTM2 (S L : ℕ) (fRow : List SInterval) (gRow : List TM2) : List TM2 :=
  (List.range (L + 1)).map fun m =>
    TM2.sumRange (m + 1) fun j =>
      (gRow.getD (m - j) TM2.zero).smulI S (fRow.getD j SInterval.zero)

theorem mul1DTM2_mem {S L : ℕ} (hS : 0 < S) {h : ℝ}
    {fRow : List SInterval} {fR : ℕ → ℝ} (hf : ∀ j ≤ L, (fRow.getD j SInterval.zero).Mem S (fR j))
    {gRow : List TM2} {gR : ℝ → ℕ → ℝ}
    (hg : ∀ j ≤ L, (gRow.getD j TM2.zero).Mem S h (fun t => gR t j))
    {m : ℕ} (hm : m ≤ L) :
    ((mul1DTM2 S L fRow gRow).getD m TM2.zero).Mem S h (fun t => mul1DTaylor fR (gR t) m) := by
  unfold mul1DTM2
  rw [getD_map_range_poly _ (L + 1) _ m (by omega)]
  exact TM2.mem_sumRange (m + 1) _ _ fun j hj =>
    TM2.mem_smulI hS (hf j (by omega)) (hg (m - j) (by omega))

/-- Shifted lookups on a `List TM2` row for the 2D Casimir transverse recurrence. -/
def shiftLookupTM2 (row : List TM2) (m d k : ℕ) : TM2 :=
  if d ≤ m then row.getD (m - d + k) TM2.zero else TM2.zero

def shiftLookupD1TM2 (row : List TM2) (m d : ℕ) : TM2 :=
  if d ≤ m then (row.getD (m - d + 1) TM2.zero).smulInt ((m - d + 1 : ℕ) : ℤ) else TM2.zero

def shiftLookupD2TM2 (row : List TM2) (m d : ℕ) : TM2 :=
  if d ≤ m then
    (row.getD (m - d + 2) TM2.zero).smulInt (((m - d + 2 : ℕ) * (m - d + 1 : ℕ) : ℕ) : ℤ)
  else TM2.zero

/-- `TM2` reflection of `casimirRowRHS` (`C2TM` depends on `t`; `sI, pI` are `SInterval`s). -/
def casimirRowRHSTM2 (S : ℕ) (hS_I : SInterval) (C2TM : TM2) (sI pI : SInterval) (q1 : ℕ)
    (row1 row2 : List TM2) (m : ℕ) : TM2 :=
  let sp1I := sI.add (SInterval.ofInt S 1)
  let yy1 : ℤ := ((2 * q1 * (2 * q1 - 1) : ℕ) : ℤ)
  let twoq1 : ℤ := ((2 * q1 : ℕ) : ℤ)
  let twoq2 : ℤ := ((2 * (q1 - 1) : ℕ) : ℤ)
  let r1_0 := shiftLookupTM2 row1 m 0 0
  let r1_1 := shiftLookupTM2 row1 m 1 0
  let d1_0 := shiftLookupD1TM2 row1 m 0
  let d1_1 := shiftLookupD1TM2 row1 m 1
  let d1_2 := shiftLookupD1TM2 row1 m 2
  let t1 := ((shiftLookupD2TM2 row1 m 0).divNat 4).add
    ((((shiftLookupD2TM2 row1 m 1).divNat 2).sub (shiftLookupD2TM2 row1 m 2)).sub
      ((shiftLookupD2TM2 row1 m 3).smulInt 2))
  let t2 := (shiftLookupD2TM2 row2 m 0).neg.sub ((shiftLookupD2TM2 row2 m 1).smulInt 6)
  let t3 := (r1_0.neg.sub (r1_1.smulInt 6)).smulInt yy1
  let t4 := ((d1_0.sub (d1_1.smulInt 4)).sub (d1_2.smulInt 12)).smulInt twoq1
  let t5 := ((r1_0.divNat 2).add r1_1).smulI S (sp1I.smulInt (-8 * twoq1))
  let t6 := ((r1_0.divNat 2).sub r1_1).smulInt (-2 * twoq1)
  let r2m1 := row2.getD (m + 1) TM2.zero
  let t7 := r2m1.smulInt (-4 * twoq2 * ((m + 1 : ℕ) : ℤ))
  let u2c := (sp1I.smulInt (-4)).sub (SInterval.ofInt S 2)
  let t8 := (((d1_0.divNat 4).add d1_1).add d1_2).smulI S u2c
  let r2c := ((sp1I.smulInt (-4)).add (SInterval.ofInt S 2)).smulInt ((m + 1 : ℕ) : ℤ)
  let t9 := r2m1.smulI S r2c
  let t10 := (((r1_0.smulI S (pI.smulInt 2)).add (C2TM.mul S hS_I r1_0)).add
    (r1_1.smulI S (pI.smulInt 4))).smulInt (-2)
  (((t1.add t2).add (t3.add t4)).add ((t5.add t6).add t7)).add ((t8.add t9).add t10)

private theorem casimirRowRHSTM2_mem {S L q1 m : ℕ} (hS : 0 < S) (hm : 2 * (q1 + 1) + m ≤ L)
    {hS_I : SInterval} {h : ℝ} (hh : hS_I.Mem S h)
    {C2TM : TM2} {C2R : ℝ → ℝ} (hC2 : C2TM.Mem S h C2R)
    {sI pI : SInterval} {sVal pVal : ℝ} (hsI : sI.Mem S sVal) (hpI : pI.Mem S pVal)
    {row1 row2 : List TM2} {row1R row2R : ℝ → ℕ → ℝ}
    (h1 : ∀ j, 2 * q1 + j ≤ L → (row1.getD j TM2.zero).Mem S h (fun t => row1R t j))
    (h2 : ∀ j, 2 * (q1 - 1) + j ≤ L → (row2.getD j TM2.zero).Mem S h (fun t => row2R t j)) :
    (casimirRowRHSTM2 S hS_I C2TM sI pI q1 row1 row2 m).Mem S h
      (fun t => casimirRowRHS (C2R t) sVal pVal q1 (row1R t) (row2R t) m) := by
  have hsh1 : ∀ d, (shiftLookupTM2 row1 m d 0).Mem S h (fun t => shiftLookup (row1R t) m d 0) := by
    intro d; unfold shiftLookupTM2 shiftLookup; split_ifs with hd
    · exact h1 (m - d + 0) (by omega)
    · exact TM2.mem_zero S h
  have hsh1D1 : ∀ d, (shiftLookupD1TM2 row1 m d).Mem S h
      (fun t => shiftLookupD1 (row1R t) m d) := by
    intro d; unfold shiftLookupD1TM2 shiftLookupD1; split_ifs with hd
    · simpa using TM2.mem_smulInt ((m - d + 1 : ℕ) : ℤ) (h1 (m - d + 1) (by omega))
    · exact TM2.mem_zero S h
  have hsh1D2 : ∀ d, (shiftLookupD2TM2 row1 m d).Mem S h
      (fun t => shiftLookupD2 (row1R t) m d) := by
    intro d; unfold shiftLookupD2TM2 shiftLookupD2; split_ifs with hd
    · simpa using TM2.mem_smulInt (((m - d + 2) * (m - d + 1) : ℕ) : ℤ) (h1 (m - d + 2) (by omega))
    · exact TM2.mem_zero S h
  have hsh2D2 : ∀ d, (shiftLookupD2TM2 row2 m d).Mem S h
      (fun t => shiftLookupD2 (row2R t) m d) := by
    intro d; unfold shiftLookupD2TM2 shiftLookupD2; split_ifs with hd
    · simpa using TM2.mem_smulInt (((m - d + 2) * (m - d + 1) : ℕ) : ℤ) (h2 (m - d + 2) (by omega))
    · exact TM2.mem_zero S h
  have hr2m1 := h2 (m + 1) (by omega)
  have hsp1 : (sI.add (SInterval.ofInt S 1)).Mem S (sVal + 1) :=
    SInterval.mem_add hsI (by simpa using SInterval.mem_ofInt hS 1)
  have ht1 := TM2.mem_add (TM2.mem_divNat hS (hsh1D2 0) (by decide : 0 < 4))
    (TM2.mem_sub (TM2.mem_sub (TM2.mem_divNat hS (hsh1D2 1) (by decide : 0 < 2)) (hsh1D2 2))
      (TM2.mem_smulInt 2 (hsh1D2 3)))
  have ht2 := TM2.mem_sub (TM2.mem_neg (hsh2D2 0)) (TM2.mem_smulInt 6 (hsh2D2 1))
  have ht3 := TM2.mem_smulInt ((2 * q1 * (2 * q1 - 1) : ℕ) : ℤ)
    (TM2.mem_sub (TM2.mem_neg (hsh1 0)) (TM2.mem_smulInt 6 (hsh1 1)))
  have ht4 := TM2.mem_smulInt ((2 * q1 : ℕ) : ℤ)
    (TM2.mem_sub (TM2.mem_sub (hsh1D1 0) (TM2.mem_smulInt 4 (hsh1D1 1)))
      (TM2.mem_smulInt 12 (hsh1D1 2)))
  have ht5 := TM2.mem_smulI hS (SInterval.mem_smulInt (-8 * ((2 * q1 : ℕ) : ℤ)) hsp1)
    (TM2.mem_add (TM2.mem_divNat hS (hsh1 0) (by decide : 0 < 2)) (hsh1 1))
  have ht6 := TM2.mem_smulInt (-2 * ((2 * q1 : ℕ) : ℤ))
    (TM2.mem_sub (TM2.mem_divNat hS (hsh1 0) (by decide : 0 < 2)) (hsh1 1))
  have ht7 := TM2.mem_smulInt (-4 * ((2 * (q1 - 1) : ℕ) : ℤ) * ((m + 1 : ℕ) : ℤ)) hr2m1
  have hu2c := SInterval.mem_sub (SInterval.mem_smulInt (-4) hsp1) (SInterval.mem_ofInt hS 2)
  have ht8 := TM2.mem_smulI hS hu2c
    (TM2.mem_add (TM2.mem_add (TM2.mem_divNat hS (hsh1D1 0) (by decide : 0 < 4)) (hsh1D1 1))
      (hsh1D1 2))
  have hr2c := SInterval.mem_smulInt ((m + 1 : ℕ) : ℤ)
    (SInterval.mem_add (SInterval.mem_smulInt (-4) hsp1) (SInterval.mem_ofInt hS 2))
  have ht9 := TM2.mem_smulI hS hr2c hr2m1
  have ht10 := TM2.mem_smulInt (-2)
    (TM2.mem_add (TM2.mem_add (TM2.mem_smulI hS (SInterval.mem_smulInt 2 hpI) (hsh1 0))
      (TM2.mem_mul hS hh hC2 (hsh1 0)))
      (TM2.mem_smulI hS (SInterval.mem_smulInt 4 hpI) (hsh1 1)))
  have hall := TM2.mem_add
    (TM2.mem_add (TM2.mem_add (TM2.mem_add ht1 ht2) (TM2.mem_add ht3 ht4))
      (TM2.mem_add (TM2.mem_add ht5 ht6) ht7))
    (TM2.mem_add (TM2.mem_add ht8 ht9) ht10)
  unfold casimirRowRHSTM2; dsimp only
  convert hall using 1
  ext t; unfold casimirRowRHS; push_cast; ring

/-- Memoized `TM2` solver for `(1 + 2x - 4x^2 - 8x^3) c(x) = f(x)`. -/
def casimirSolveRowListTM2 (fRow : List TM2) : ℕ → List TM2
  | 0 => [fRow.getD 0 TM2.zero]
  | 1 =>
      TM2.strictList (casimirSolveRowListTM2 fRow 0) fun prev =>
        let c0 := prev.getD 0 TM2.zero
        ((fRow.getD 1 TM2.zero).sub (c0.smulInt 2)).strict fun nxt => prev ++ [nxt]
  | 2 =>
      TM2.strictList (casimirSolveRowListTM2 fRow 1) fun prev =>
        let c0 := prev.getD 0 TM2.zero
        let c1 := prev.getD 1 TM2.zero
        (((fRow.getD 2 TM2.zero).sub (c1.smulInt 2)).add (c0.smulInt 4)).strict fun nxt =>
          prev ++ [nxt]
  | k + 3 =>
      TM2.strictList (casimirSolveRowListTM2 fRow (k + 2)) fun prev =>
        let c0 := prev.getD k TM2.zero
        let c1 := prev.getD (k + 1) TM2.zero
        let c2 := prev.getD (k + 2) TM2.zero
        ((((fRow.getD (k + 3) TM2.zero).sub (c2.smulInt 2)).add (c1.smulInt 4)).add
          (c0.smulInt 8)).strict fun nxt => prev ++ [nxt]

private theorem casimirSolveRowListTM2_spec {S : ℕ} {h : ℝ} {fRow : List TM2} {fR : ℝ → ℕ → ℝ}
    (M : ℕ) (hf : ∀ m ≤ M, (fRow.getD m TM2.zero).Mem S h (fun t => fR t m)) :
    (casimirSolveRowListTM2 fRow M).length = M + 1 ∧
    ∀ m ≤ M, ((casimirSolveRowListTM2 fRow M).getD m TM2.zero).Mem S h
      (fun t => casimirSolveRow (fR t) m) := by
  induction M with
  | zero =>
    refine ⟨rfl, fun m hm => ?_⟩
    obtain rfl : m = 0 := by omega
    simpa [casimirSolveRowListTM2, casimirSolveRow] using hf 0 le_rfl
  | succ k ih =>
    obtain ⟨hlen, hprev⟩ := ih fun m hm => hf m (by omega)
    match k with
    | 0 =>
      refine ⟨by simp [casimirSolveRowListTM2], fun m hm => ?_⟩
      by_cases hm0 : m = 0
      · subst hm0
        simpa [casimirSolveRowListTM2, casimirSolveRow] using hprev 0 le_rfl
      · obtain rfl : m = 1 := by omega
        have hc0 := hprev 0 le_rfl
        have hres := TM2.mem_sub (hf 1 le_rfl) (TM2.mem_smulInt 2 hc0)
        simpa [casimirSolveRowListTM2, casimirSolveRow] using hres
    | 1 =>
      refine ⟨by simp [casimirSolveRowListTM2], fun m hm => ?_⟩
      by_cases hm1 : m ≤ 1
      · have hlt : m < (casimirSolveRowListTM2 fRow 1).length := by omega
        rw [show casimirSolveRowListTM2 fRow 2 =
          casimirSolveRowListTM2 fRow 1 ++
            [((fRow.getD 2 TM2.zero).sub
              (((casimirSolveRowListTM2 fRow 1).getD 1 TM2.zero).smulInt 2)).add
              (((casimirSolveRowListTM2 fRow 1).getD 0 TM2.zero).smulInt 4)] from by
          simp [casimirSolveRowListTM2]]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
        simpa [List.getD_eq_getElem?_getD] using hprev m hm1
      · obtain rfl : m = 2 := by omega
        have hc0 := hprev 0 (by omega)
        have hc1 := hprev 1 le_rfl
        have hres := TM2.mem_add (TM2.mem_sub (hf 2 le_rfl) (TM2.mem_smulInt 2 hc1))
          (TM2.mem_smulInt 4 hc0)
        rw [show casimirSolveRowListTM2 fRow 2 =
          casimirSolveRowListTM2 fRow 1 ++
            [((fRow.getD 2 TM2.zero).sub
              (((casimirSolveRowListTM2 fRow 1).getD 1 TM2.zero).smulInt 2)).add
              (((casimirSolveRowListTM2 fRow 1).getD 0 TM2.zero).smulInt 4)] from by
          simp [casimirSolveRowListTM2]]
        simp only [List.getD_eq_getElem?_getD,
          List.getElem?_append_right (by omega : (casimirSolveRowListTM2 fRow 1).length ≤ 2),
          hlen, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
        have hfn : (fun t => casimirSolveRow (fR t) 2) =
            fun t => fR t 2 - ((2 : ℤ) : ℝ) * casimirSolveRow (fR t) 1 +
              ((4 : ℤ) : ℝ) * casimirSolveRow (fR t) 0 := by
          ext t; simp [casimirSolveRow]
        rw [hfn]; exact hres
    | t + 2 =>
      refine ⟨by simp [casimirSolveRowListTM2, hlen], fun m hm => ?_⟩
      by_cases hmt : m ≤ t + 2
      · have hlt : m < (casimirSolveRowListTM2 fRow (t + 2)).length := by omega
        rw [show casimirSolveRowListTM2 fRow (t + 3) =
          casimirSolveRowListTM2 fRow (t + 2) ++
            [(((fRow.getD (t + 3) TM2.zero).sub
              (((casimirSolveRowListTM2 fRow (t + 2)).getD (t + 2) TM2.zero).smulInt 2)).add
              (((casimirSolveRowListTM2 fRow (t + 2)).getD (t + 1) TM2.zero).smulInt 4)).add
              (((casimirSolveRowListTM2 fRow (t + 2)).getD t TM2.zero).smulInt 8)] from by
          simp [casimirSolveRowListTM2]]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
        simpa [List.getD_eq_getElem?_getD] using hprev m hmt
      · obtain rfl : m = t + 3 := by omega
        have hc0 := hprev t (by omega)
        have hc1 := hprev (t + 1) (by omega)
        have hc2 := hprev (t + 2) le_rfl
        have hres := TM2.mem_add
          (TM2.mem_add (TM2.mem_sub (hf (t + 3) le_rfl) (TM2.mem_smulInt 2 hc2))
            (TM2.mem_smulInt 4 hc1))
          (TM2.mem_smulInt 8 hc0)
        rw [show casimirSolveRowListTM2 fRow (t + 3) =
          casimirSolveRowListTM2 fRow (t + 2) ++
            [(((fRow.getD (t + 3) TM2.zero).sub
              (((casimirSolveRowListTM2 fRow (t + 2)).getD (t + 2) TM2.zero).smulInt 2)).add
              (((casimirSolveRowListTM2 fRow (t + 2)).getD (t + 1) TM2.zero).smulInt 4)).add
              (((casimirSolveRowListTM2 fRow (t + 2)).getD t TM2.zero).smulInt 8)] from by
          simp [casimirSolveRowListTM2]]
        simp only [List.getD_eq_getElem?_getD,
          List.getElem?_append_right (by omega :
            (casimirSolveRowListTM2 fRow (t + 2)).length ≤ t + 3),
          hlen, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
        have hfn : (fun x => casimirSolveRow (fR x) (t + 3)) =
            fun x => fR x (t + 3) - ((2 : ℤ) : ℝ) * casimirSolveRow (fR x) (t + 2) +
              ((4 : ℤ) : ℝ) * casimirSolveRow (fR x) (t + 1) +
              ((8 : ℤ) : ℝ) * casimirSolveRow (fR x) t := by
          ext x
          change fR x (t + 3) - 2 * casimirSolveRow (fR x) (t + 2) +
            4 * casimirSolveRow (fR x) (t + 1) + 8 * casimirSolveRow (fR x) t = _
          push_cast; ring
        rw [hfn]; exact hres

/-- Consecutive row pair `(row n, row (n - 1))` of `casimirTransverseTaylor` in `TM2`. -/
def casimirTransversePairTM2 (S L : ℕ) (hS_I : SInterval) (C2TM : TM2) (sI pI : SInterval)
    (diagRow : List TM2) : ℕ → List TM2 × List TM2
  | 0 => (diagRow, [])
  | q1 + 1 =>
      let prev := casimirTransversePairTM2 S L hS_I C2TM sI pI diagRow q1
      TM2.strictList prev.1 fun r1 =>
        TM2.strictList prev.2 fun r2 =>
          let mMax := L - 2 * (q1 + 1)
          let piv := (q1 + 1) ^ 2
          let fRow := (List.range (mMax + 1)).map fun m =>
            (casimirRowRHSTM2 S hS_I C2TM sI pI q1 r1 r2 m).neg.divNat piv
          TM2.strictList fRow fun fRow =>
            (casimirSolveRowListTM2 fRow mMax, r1)

/-- Full 2D Casimir transverse Taylor table in `TM2` for `2 * n + m ≤ L`. -/
def casimirTransverseTableTM2 (S L : ℕ) (hS_I : SInterval) (C2TM : TM2) (sI pI : SInterval)
    (diagRow : List TM2) : List (List TM2) :=
  TM2.strictList diagRow fun diagRow =>
    (List.range (L / 2 + 1)).map fun n =>
      (casimirTransversePairTM2 S L hS_I C2TM sI pI diagRow n).1

theorem casimirTransverseTableTM2_mem {S L : ℕ} (hS : 0 < S) {hS_I : SInterval} {h : ℝ}
    (hh : hS_I.Mem S h) {C2TM : TM2} {C2R : ℝ → ℝ} (hC2 : C2TM.Mem S h C2R)
    {sI pI : SInterval} {sVal pVal : ℝ} (hsI : sI.Mem S sVal) (hpI : pI.Mem S pVal)
    {diagRow : List TM2} {diagR : ℝ → ℕ → ℝ}
    (hdiag : ∀ m ≤ L, (diagRow.getD m TM2.zero).Mem S h (fun t => diagR t m)) :
    ∀ n m, 2 * n + m ≤ L →
      (((casimirTransverseTableTM2 S L hS_I C2TM sI pI diagRow).getD n []).getD m TM2.zero).Mem S h
        (fun t => casimirTransverseTaylor (C2R t) sVal pVal (diagR t) n m) := by
  have hpair : ∀ n, 2 * n ≤ L →
      (∀ m, 2 * n + m ≤ L →
        ((casimirTransversePairTM2 S L hS_I C2TM sI pI diagRow n).1.getD m TM2.zero).Mem S h
          (fun t => (casimirTransversePair (C2R t) sVal pVal (diagR t) n).1 m)) ∧
      (∀ m, 2 * (n - 1) + m ≤ L →
        ((casimirTransversePairTM2 S L hS_I C2TM sI pI diagRow n).2.getD m TM2.zero).Mem S h
          (fun t => (casimirTransversePair (C2R t) sVal pVal (diagR t) n).2 m)) := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨fun m hm => ?_, fun m _ => ?_⟩
      · simpa [casimirTransversePairTM2, casimirTransversePair] using hdiag m (by omega)
      · simpa [casimirTransversePairTM2, casimirTransversePair] using TM2.mem_zero S h
    | succ q1 ih =>
      intro h2n
      obtain ⟨hprev1, hprev2⟩ := ih (by omega)
      refine ⟨fun m hm => ?_, fun j hj => ?_⟩
      · simp only [casimirTransversePairTM2, TM2.strictList_eq, casimirTransversePair]
        set mMax := L - 2 * (q1 + 1)
        have hstep := (casimirSolveRowListTM2_spec (S := S) (h := h) mMax
          (fRow := (List.range (mMax + 1)).map fun j =>
            (casimirRowRHSTM2 S hS_I C2TM sI pI q1
              (casimirTransversePairTM2 S L hS_I C2TM sI pI diagRow q1).1
              (casimirTransversePairTM2 S L hS_I C2TM sI pI diagRow q1).2 j).neg.divNat
                ((q1 + 1) ^ 2))
          (fR := fun t j =>
            -casimirRowRHS (C2R t) sVal pVal q1
              (casimirTransversePair (C2R t) sVal pVal (diagR t) q1).1
              (casimirTransversePair (C2R t) sVal pVal (diagR t) q1).2 j /
                (((q1 + 1 : ℕ) : ℝ) ^ 2))
          (fun j hj => by
            rw [getD_map_range_poly _ (mMax + 1) _ j (by omega)]
            have hrhs := casimirRowRHSTM2_mem (L := L) (m := j) hS (by omega) hh hC2 hsI hpI
              hprev1 hprev2
            have hdiv := TM2.mem_divNat hS (TM2.mem_neg hrhs) (by positivity : 0 < (q1 + 1) ^ 2)
            simpa [Nat.cast_pow] using hdiv)).2 m (by omega)
        exact hstep
      · simpa [casimirTransversePairTM2, TM2.strictList_eq, casimirTransversePair] using
          hprev1 j (by omega)
  intro n m hnm
  unfold casimirTransverseTableTM2
  simp only [TM2.strictList_eq]
  rw [getD_map_range_poly _ (L / 2 + 1) _ n (by omega)]
  exact (hpair n (by omega)).1 m hnm

/-- 2D Cauchy product `mul2DTaylor (vPowTaylor a) G n m` in `TM2`. -/
def mul2DVTableTM2 (S L : ℕ) (aI : SInterval) (G : List (List TM2)) : List (List TM2) :=
  let vGrid := (List.range (L / 2 + 1)).map fun n =>
    (List.range (L - 2 * n + 1)).map fun m => vPowTaylorI S aI n m
  (List.range (L / 2 + 1)).map fun n =>
    (List.range (L - 2 * n + 1)).map fun m =>
      TM2.sumRange (n + 1) fun n1 =>
        TM2.sumRange (m + 1) fun m1 =>
          ((G.getD (n - n1) []).getD (m - m1) TM2.zero).smulI S
            ((vGrid.getD n1 []).getD m1 SInterval.zero)

theorem mul2DVTableTM2_mem {S L : ℕ} (hS : 0 < S) {h : ℝ} {aI : SInterval} {a : ℝ}
    (ha : aI.Mem S a) {G : List (List TM2)} {GR : ℝ → ℕ → ℕ → ℝ}
    (hG : ∀ n m, 2 * n + m ≤ L →
      ((G.getD n []).getD m TM2.zero).Mem S h (fun t => GR t n m)) :
    ∀ n m, 2 * n + m ≤ L →
      (((mul2DVTableTM2 S L aI G).getD n []).getD m TM2.zero).Mem S h
        (fun t => mul2DTaylor (vPowTaylor a) (GR t) n m) := by
  intro n m hnm
  unfold mul2DVTableTM2; dsimp only
  rw [getD_map_range_poly _ (L / 2 + 1) _ n (by omega),
    getD_map_range_poly _ (L - 2 * n + 1) _ m (by omega)]
  refine TM2.mem_sumRange (n + 1) _ _ fun n1 hn1 => ?_
  refine TM2.mem_sumRange (m + 1) _ _ fun m1 hm1 => ?_
  rw [getD_map_range_poly _ (L / 2 + 1) _ n1 (by omega),
    getD_map_range_poly _ (L - 2 * n1 + 1) _ m1 (by omega)]
  exact TM2.mem_smulI hS (vPowTaylorI_mem hS ha n1 m1) (hG (n - n1) (m - m1) (by omega))

/-! ### C.3. Affine `TM2` Reflections of `eqTable`, `mixTable`, and Pole-Cancelling `tMixTable` -/

/-- Exact affine evaluation of `casTerm Δ ℓ s (2 * ph) (2 * qh) a n m` (cancelling `Δ²`
identically with zero division by `2`). -/
def casTermAffineTM2 (S : ℕ) (hS_I : SInterval) (ΔTM : TM2) (ℓ : ℕ)
    (s ph qh n m : ℤ) (v : TM2) : TM2 :=
  let c1 : ℤ := s * (ph + qh - 2 * n - 3)
  let c0 : ℤ := s * (((ℓ * (ℓ + 1) : ℕ) : ℤ) - n * n - m * m + (ph + qh) * n + (ph - qh) * m)
  ((ΔTM.smulInt c1).add (TM2.ofInt S c0)).mul S hS_I v

private theorem casTermAffineTM2_mem {S : ℕ} (hS : 0 < S) {hS_I : SInterval} {h : ℝ}
    (hh : hS_I.Mem S h) {ΔTM v : TM2} {ΔR : ℝ → ℝ} {aR : ℝ → ℤ → ℤ → ℝ}
    (hΔ : ΔTM.Mem S h ΔR) (ℓ : ℕ) (s ph qh n m : ℤ) (hv : v.Mem S h (fun t => aR t n m)) :
    (casTermAffineTM2 S hS_I ΔTM ℓ s ph qh n m v).Mem S h
      (fun t => casTerm (ΔR t) ℓ (s : ℝ) ((2 * ph : ℤ) : ℝ) ((2 * qh : ℤ) : ℝ) (aR t) n m) := by
  have hlin := TM2.mem_add (TM2.mem_smulInt (s * (ph + qh - 2 * n - 3)) hΔ)
    (TM2.mem_ofInt hS h (s * (((ℓ * (ℓ + 1) : ℕ) : ℤ) - n * n - m * m +
      (ph + qh) * n + (ph - qh) * m)))
  have hmul := TM2.mem_mul hS hh hlin hv
  have hfn : (fun t => casTerm (ΔR t) ℓ (s : ℝ) ((2 * ph : ℤ) : ℝ) ((2 * qh : ℤ) : ℝ)
        (aR t) n m) =
      fun t => (((s * (ph + qh - 2 * n - 3) : ℤ) : ℝ) * ΔR t +
        ((s * (((ℓ * (ℓ + 1) : ℕ) : ℤ) - n * n - m * m +
          (ph + qh) * n + (ph - qh) * m) : ℤ) : ℝ)) * aR t n m := by
    ext t; unfold casTerm casimir3d; push_cast; ring
  rw [hfn]; exact hmul

/-- Affine `TM2` reflection of `eqPivotL Δ ℓ n m` (also equal to `mixPivot Δ ℓ n m`). -/
def eqPivotLTM2 (S : ℕ) (ΔTM : TM2) (ℓ : ℕ) (n m : ℤ) : TM2 :=
  let c1 : ℤ := -4 * n
  let c0 : ℤ := 2 * (((ℓ * (ℓ + 1) : ℕ) : ℤ) - m * (m - 1) - n * (n - 3))
  (ΔTM.smulInt c1).add (TM2.ofInt S c0)

/-- Affine `TM2` reflection of `eqPivotR Δ ℓ n m` (also equal to `mixPivotRight Δ ℓ n m`). -/
def eqPivotRTM2 (S : ℕ) (ΔTM : TM2) (ℓ : ℕ) (n m : ℤ) : TM2 :=
  let c1 : ℤ := 4 * n
  let c0 : ℤ := -2 * (((ℓ * (ℓ + 1) : ℕ) : ℤ) - m * (m + 1) - n * (n - 3))
  (ΔTM.smulInt c1).add (TM2.ofInt S c0)

private theorem eqPivotLTM2_mem {S : ℕ} (hS : 0 < S) {h : ℝ} {ΔTM : TM2} {ΔR : ℝ → ℝ}
    (hΔ : ΔTM.Mem S h ΔR) (ℓ : ℕ) (n m : ℤ) :
    (eqPivotLTM2 S ΔTM ℓ n m).Mem S h (fun t => eqPivotL (ΔR t) ℓ n m) := by
  have h1 := TM2.mem_add (TM2.mem_smulInt (-4 * n) hΔ)
    (TM2.mem_ofInt hS h (2 * (((ℓ * (ℓ + 1) : ℕ) : ℤ) - m * (m - 1) - n * (n - 3))))
  have hfn : (fun t => eqPivotL (ΔR t) ℓ n m) =
      fun t => ((-4 * n : ℤ) : ℝ) * ΔR t +
        ((2 * (((ℓ * (ℓ + 1) : ℕ) : ℤ) - m * (m - 1) - n * (n - 3)) : ℤ) : ℝ) := by
    ext t; unfold eqPivotL; push_cast; ring
  rw [hfn]; exact h1

private theorem eqPivotRTM2_mem {S : ℕ} (hS : 0 < S) {h : ℝ} {ΔTM : TM2} {ΔR : ℝ → ℝ}
    (hΔ : ΔTM.Mem S h ΔR) (ℓ : ℕ) (n m : ℤ) :
    (eqPivotRTM2 S ΔTM ℓ n m).Mem S h (fun t => eqPivotR (ΔR t) ℓ n m) := by
  have h1 := TM2.mem_add (TM2.mem_smulInt (4 * n) hΔ)
    (TM2.mem_ofInt hS h (-2 * (((ℓ * (ℓ + 1) : ℕ) : ℤ) - m * (m + 1) - n * (n - 3))))
  have hfn : (fun t => eqPivotR (ΔR t) ℓ n m) =
      fun t => ((4 * n : ℤ) : ℝ) * ΔR t +
        ((-2 * (((ℓ * (ℓ + 1) : ℕ) : ℤ) - m * (m + 1) - n * (n - 3)) : ℤ) : ℝ) := by
    ext t; unfold eqPivotR; push_cast; ring
  rw [hfn]; exact h1

private theorem mixPivot_eq_eqPivotL (Δ : ℝ) (ℓ : ℕ) (n m : ℤ) :
    mixPivot Δ ℓ n m = eqPivotL Δ ℓ n m := rfl

private theorem mixPivotRight_eq_eqPivotR (Δ : ℝ) (ℓ : ℕ) (n m : ℤ) :
    mixPivotRight Δ ℓ n m = eqPivotR Δ ℓ n m := rfl

/-- Lookup into an even-level `TM2` table `tbl` (row `r` = level `2 * r`, slot `k` =
`2 * k - (ℓ + 2 * r)`). -/
def eqTblGet (tbl : List (List TM2)) (ℓ : ℕ) (n m : ℤ) : Option TM2 :=
  if 0 ≤ n ∧ n % 2 = 0 then
    let r := (n / 2).toNat
    if r < tbl.length then
      let num := m + (ℓ : ℤ) + n
      if 0 ≤ num ∧ num % 2 = 0 then
        let k := (num / 2).toNat
        if k ≤ ℓ + 2 * r then some ((tbl.getD r []).getD k TM2.zero) else none
      else none
    else none
  else none

def casTermOptTM2 (S : ℕ) (hS_I : SInterval) (ΔTM : TM2) (ℓ : ℕ)
    (s ph qh n m : ℤ) : Option TM2 → TM2
  | none => TM2.zero
  | some v => casTermAffineTM2 S hS_I ΔTM ℓ s ph qh n m v

/-- Lower-level 6 terms of `casEqn (n + 1) M` (levels `n - 2, n - 4, n - 6`) in `TM2`. -/
def casEqnLowerTM2 (S : ℕ) (hS_I : SInterval) (ΔTM : TM2) (ℓ : ℕ) (prevTbl : List (List TM2))
    (n M : ℤ) : TM2 :=
  let t3 := casTermOptTM2 S hS_I ΔTM ℓ (-2) 2 (-1) (n - 2) (M + 3)
    (eqTblGet prevTbl ℓ (n - 2) (M + 3))
  let t4 := casTermOptTM2 S hS_I ΔTM ℓ 2 (-1) 2 (n - 2) (M - 3)
    (eqTblGet prevTbl ℓ (n - 2) (M - 3))
  let t5 := casTermOptTM2 S hS_I ΔTM ℓ 2 1 (-2) (n - 4) (M + 3)
    (eqTblGet prevTbl ℓ (n - 4) (M + 3))
  let t6 := casTermOptTM2 S hS_I ΔTM ℓ (-2) (-2) 1 (n - 4) (M - 3)
    (eqTblGet prevTbl ℓ (n - 4) (M - 3))
  let t7 := casTermOptTM2 S hS_I ΔTM ℓ (-2) (-1) (-2) (n - 6) (M + 1)
    (eqTblGet prevTbl ℓ (n - 6) (M + 1))
  let t8 := casTermOptTM2 S hS_I ΔTM ℓ 2 (-2) (-1) (n - 6) (M - 1)
    (eqTblGet prevTbl ℓ (n - 6) (M - 1))
  ((t3.add t4).add (t5.add t6)).add (t7.add t8)

/-- Left-step `casEqn (n + 1) (m - 1)` in `TM2`, given `prevVal` at `(n, m - 2)` and `prevTbl`. -/
def casEqnLeftTM2 (S : ℕ) (hS_I : SInterval) (ΔTM : TM2) (ℓ : ℕ) (prevTbl : List (List TM2))
    (prevVal : TM2) (n m : ℤ) : TM2 :=
  (casTermAffineTM2 S hS_I ΔTM ℓ (-2) 1 2 n (m - 2) prevVal).add
    (casEqnLowerTM2 S hS_I ΔTM ℓ prevTbl n (m - 1))

/-- Right-step `casEqn (n + 1) (m + 1)` in `TM2`, given `prevVal` at `(n, m + 2)` and `prevTbl`. -/
def casEqnRightTM2 (S : ℕ) (hS_I : SInterval) (ΔTM : TM2) (ℓ : ℕ) (prevTbl : List (List TM2))
    (prevVal : TM2) (n m : ℤ) : TM2 :=
  (casTermAffineTM2 S hS_I ΔTM ℓ 2 2 1 n (m + 2) prevVal).add
    (casEqnLowerTM2 S hS_I ΔTM ℓ prevTbl n (m + 1))

/-- Left sweep of `j` slots starting at slot `s` of level `n` in `TM2`, returning reversed
accumulator and pivot-safety flag. -/
def eqFillLeftTM2 (S : ℕ) (hS_I : SInterval) (ΔTM : TM2) (ℓ : ℕ) (prevTbl : List (List TM2))
    (n : ℤ) (s : ℕ) (acc0 : List TM2) : ℕ → List TM2 × Bool
  | 0 => (acc0, true)
  | j + 1 =>
      let (acc, ok) := eqFillLeftTM2 S hS_I ΔTM ℓ prevTbl n s acc0 j
      TM2.strictList acc fun acc =>
      let prevVal := acc.headD TM2.zero
      let m := eqSlot ℓ n (s + j)
      let rhs := casEqnLeftTM2 S hS_I ΔTM ℓ prevTbl prevVal n m
      let piv := eqPivotLTM2 S ΔTM ℓ n m
      let okPiv := piv.c0.neZero && (piv.range S hS_I).neZero
      (rhs.neg.div S hS_I piv).strict fun v => (v :: acc, ok && okPiv)

/-- Right sweep of `j` slots of level `n` in `TM2`, returning ascending right-half slots and
pivot-safety flag. -/
def eqFillRightTM2 (S : ℕ) (hS_I : SInterval) (ΔTM : TM2) (ℓ : ℕ) (prevTbl : List (List TM2))
    (n : ℤ) : ℕ → List TM2 × Bool
  | 0 => ([], true)
  | j + 1 =>
      let (acc, ok) := eqFillRightTM2 S hS_I ΔTM ℓ prevTbl n j
      TM2.strictList acc fun acc =>
      let prevVal := acc.headD TM2.zero
      let m := eqSlotR ℓ n j
      let rhs := casEqnRightTM2 S hS_I ΔTM ℓ prevTbl prevVal n m
      let piv := eqPivotRTM2 S ΔTM ℓ n m
      let okPiv := piv.c0.neZero && (piv.range S hS_I).neZero
      (rhs.neg.div S hS_I piv).strict fun v => (v :: acc, ok && okPiv)

/-- Full even-level recursion table `eqTable Δ ℓ P` in `TM2` (levels `0, 2, …, 2 * P`) together
with automatic `EqPivotsSymNe` flag `ok`. -/
def eqTableTM2 (S : ℕ) (hS_I : SInterval) (ℓ : ℕ) (ΔTM : TM2) : ℕ → List (List TM2) × Bool
  | 0 =>
      let (acc, ok) := eqFillLeftTM2 S hS_I ΔTM ℓ [] 0 1 [TM2.ofInt S 1] ℓ
      ([acc.reverse], ok)
  | p + 1 =>
      let (prevTbl, okPrev) := eqTableTM2 S hS_I ℓ ΔTM p
      TM2.strictTable prevTbl fun prevTbl =>
      let n : ℕ := 2 * (p + 1)
      let (lAcc, okL) := eqFillLeftTM2 S hS_I ΔTM ℓ prevTbl (n : ℤ) 0 [] ((ℓ + n) / 2 + 1)
      let (rAcc, okR) := eqFillRightTM2 S hS_I ΔTM ℓ prevTbl (n : ℤ) ((ℓ + n) / 2)
      (prevTbl ++ [lAcc.reverse ++ rAcc], okPrev && okL && okR)

/-- `TM2` reflection of `eqLevelSum Δ ℓ (2 * r)` from row `r` of `eqTableTM2`. -/
def eqLevelSumTM2 (tbl : List (List TM2)) (ℓ r : ℕ) : TM2 :=
  let row := tbl.getD r []
  TM2.sumRange (ℓ + 2 * r + 1) fun k => row.getD k TM2.zero

private theorem eqFillL_other_level (Δ : ℝ) (ℓ : ℕ) (T : ℤ → ℤ → ℝ) (n : ℤ) (s j : ℕ)
    {n' m' : ℤ} (hn : n' ≠ n) : eqFillL Δ ℓ T n s j n' m' = T n' m' := by
  induction j with
  | zero => rfl
  | succ j ih => simp [eqFillL, eqStepL, eqSet, hn, ih]

private theorem eqFillR_other_level (Δ : ℝ) (ℓ : ℕ) (T : ℤ → ℤ → ℝ) (n : ℤ) (j : ℕ)
    {n' m' : ℤ} (hn : n' ≠ n) : eqFillR Δ ℓ T n j n' m' = T n' m' := by
  induction j with
  | zero => rfl
  | succ j ih => simp [eqFillR, eqStepR, eqSet, hn, ih]

private theorem eqFillL_same_level_spec (Δ : ℝ) (ℓ : ℕ) (T : ℤ → ℤ → ℝ) (n : ℤ) (s j : ℕ) :
    (∀ m', (∀ r < j, m' ≠ eqSlot ℓ n (s + r)) → eqFillL Δ ℓ T n s j n m' = T n m') := by
  induction j with
  | zero => intro m' _; rfl
  | succ j ih =>
    intro m' hm'
    have hne : m' ≠ eqSlot ℓ n (s + j) := hm' j (Nat.lt_succ_self j)
    simp only [eqFillL, eqStepL, eqSet, true_and, hne, ↓reduceIte]
    exact ih m' fun r hr => hm' r (Nat.lt_succ_of_lt hr)

private theorem eqFillR_same_level_spec (Δ : ℝ) (ℓ : ℕ) (T : ℤ → ℤ → ℝ) (n : ℤ) (j : ℕ) :
    (∀ m', (∀ r < j, m' ≠ eqSlotR ℓ n r) → eqFillR Δ ℓ T n j n m' = T n m') := by
  induction j with
  | zero => intro m' _; rfl
  | succ j ih =>
    intro m' hm'
    have hne : m' ≠ eqSlotR ℓ n j := hm' j (Nat.lt_succ_self j)
    simp only [eqFillR, eqStepR, eqSet, true_and, hne, ↓reduceIte]
    exact ih m' fun r hr => hm' r (Nat.lt_succ_of_lt hr)

private theorem eqTable_zero_above (Δ : ℝ) {ℓ : ℕ} (hℓ : Even ℓ) :
    ∀ p : ℕ, ∀ n' m' : ℤ,
      (n' < 0 ∨ (2 * p : ℤ) < n' ∨ n' % 2 ≠ 0 ∨ ¬ eqSupp ℓ n' m') →
      eqTable Δ ℓ p n' m' = 0 := by
  have hℓ2 : ℓ % 2 = 0 := Nat.even_iff.mp hℓ
  intro p
  induction p with
  | zero =>
    intro n' m' hout
    by_cases hn0 : n' = 0
    · subst hn0
      have hnot : ∀ r < ℓ, m' ≠ eqSlot ℓ 0 (1 + r) := by
        intro r hr heq
        rcases hout with h | h | h | hs
        · omega
        · omega
        · omega
        · exact hs (by simp only [eqSupp, heq, eqSlot]; omega)
      rw [eqTable, eqFillL_same_level_spec _ _ _ _ _ _ _ hnot]
      simp only [eqSet, true_and]
      split_ifs with hm
      · exfalso
        rcases hout with h | h | h | hs
        · omega
        · omega
        · omega
        · exact hs (by simp only [eqSupp, hm]; omega)
      · rfl
    · rw [eqTable, eqFillL_other_level _ _ _ _ _ _ hn0]
      simp [eqSet, hn0]
  | succ p ih =>
    intro n' m' hout
    set n : ℕ := 2 * (p + 1)
    by_cases hnn : n' = (n : ℤ)
    · subst hnn
      have hnotR : ∀ r < (ℓ + n) / 2, m' ≠ eqSlotR ℓ (n : ℤ) r := by
        intro r hr heq
        rcases hout with h | h | h | hs
        · omega
        · omega
        · omega
        · exact hs (by simp only [eqSupp, heq, eqSlotR]; omega)
      have hnotL : ∀ r < (ℓ + n) / 2 + 1, m' ≠ eqSlot ℓ (n : ℤ) (0 + r) := by
        intro r hr heq
        rcases hout with h | h | h | hs
        · omega
        · omega
        · omega
        · exact hs (by simp only [eqSupp, heq, eqSlot]; omega)
      rw [eqTable, eqLevel, eqFillR_same_level_spec _ _ _ _ _ _ hnotR,
        eqFillL_same_level_spec _ _ _ _ _ _ _ hnotL]
      exact ih (n : ℤ) m' (Or.inr (Or.inl (by omega)))
    · rw [eqTable, eqLevel, eqFillR_other_level _ _ _ _ _ hnn,
        eqFillL_other_level _ _ _ _ _ _ hnn]
      rcases hout with h | h | h | hs
      · exact ih n' m' (Or.inl h)
      · exact ih n' m' (Or.inr (Or.inl (by omega)))
      · exact ih n' m' (Or.inr (Or.inr (Or.inl h)))
      · exact ih n' m' (Or.inr (Or.inr (Or.inr hs)))

private theorem eqTable_stable (Δ : ℝ) (ℓ : ℕ) (p q : ℕ) (hpq : p ≤ q) (n' m' : ℤ)
    (hn : n' ≤ (2 * p : ℤ)) : eqTable Δ ℓ q n' m' = eqTable Δ ℓ p n' m' := by
  induction q with
  | zero =>
    obtain rfl : p = 0 := by omega
    rfl
  | succ q ih =>
    rcases Nat.eq_or_lt_of_le hpq with rfl | hlt
    · rfl
    · have hne : n' ≠ ((2 * (q + 1) : ℕ) : ℤ) := by omega
      rw [eqTable, eqLevel, eqFillR_other_level _ _ _ _ _ hne,
        eqFillL_other_level _ _ _ _ _ _ hne, ih (by omega)]

private theorem casEqnLowerTM2_mem {S : ℕ} (hS : 0 < S) {hS_I : SInterval} {h : ℝ}
    (hh : hS_I.Mem S h) {ΔTM : TM2} {ΔR : ℝ → ℝ} (hΔ : ΔTM.Mem S h ΔR) (ℓ : ℕ)
    {prevTbl : List (List TM2)} {TR : ℝ → ℤ → ℤ → ℝ} {n : ℤ}
    (hget : ∀ n' m' : ℤ, n' < n →
      match eqTblGet prevTbl ℓ n' m' with
      | none => ∀ t, TR t n' m' = 0
      | some v => v.Mem S h (fun t => TR t n' m')) (M : ℤ) :
    (casEqnLowerTM2 S hS_I ΔTM ℓ prevTbl n M).Mem S h
      (fun t =>
        casTerm (ΔR t) ℓ (-2) 4 (-2) (TR t) (n - 2) (M + 3) +
        casTerm (ΔR t) ℓ 2 (-2) 4 (TR t) (n - 2) (M - 3) +
        casTerm (ΔR t) ℓ 2 2 (-4) (TR t) (n - 4) (M + 3) +
        casTerm (ΔR t) ℓ (-2) (-4) 2 (TR t) (n - 4) (M - 3) +
        casTerm (ΔR t) ℓ (-2) (-2) (-4) (TR t) (n - 6) (M + 1) +
        casTerm (ΔR t) ℓ 2 (-4) (-2) (TR t) (n - 6) (M - 1)) := by
  have hopt : ∀ s ph qh n' m', n' < n →
      (casTermOptTM2 S hS_I ΔTM ℓ s ph qh n' m' (eqTblGet prevTbl ℓ n' m')).Mem S h
        (fun t => casTerm (ΔR t) ℓ (s : ℝ) ((2 * ph : ℤ) : ℝ) ((2 * qh : ℤ) : ℝ)
          (TR t) n' m') := by
    intro s ph qh n' m' hn'
    have hg := hget n' m' hn'
    unfold casTermOptTM2
    cases hq : eqTblGet prevTbl ℓ n' m' with
    | none =>
      rw [hq] at hg
      have hz : (fun t => casTerm (ΔR t) ℓ (s : ℝ) ((2 * ph : ℤ) : ℝ) ((2 * qh : ℤ) : ℝ)
          (TR t) n' m') = fun _ => 0 := by
        ext t; simp [casTerm, hg t]
      rw [hz]; exact TM2.mem_zero S h
    | some v =>
      rw [hq] at hg
      exact casTermAffineTM2_mem hS hh hΔ ℓ s ph qh n' m' hg
  have ht3 := hopt (-2) 2 (-1) (n - 2) (M + 3) (by omega)
  have ht4 := hopt 2 (-1) 2 (n - 2) (M - 3) (by omega)
  have ht5 := hopt 2 1 (-2) (n - 4) (M + 3) (by omega)
  have ht6 := hopt (-2) (-2) 1 (n - 4) (M - 3) (by omega)
  have ht7 := hopt (-2) (-1) (-2) (n - 6) (M + 1) (by omega)
  have ht8 := hopt 2 (-2) (-1) (n - 6) (M - 1) (by omega)
  have hall := TM2.mem_add (TM2.mem_add (TM2.mem_add ht3 ht4) (TM2.mem_add ht5 ht6))
    (TM2.mem_add ht7 ht8)
  have hfn : (fun t =>
        casTerm (ΔR t) ℓ (-2) 4 (-2) (TR t) (n - 2) (M + 3) +
        casTerm (ΔR t) ℓ 2 (-2) 4 (TR t) (n - 2) (M - 3) +
        casTerm (ΔR t) ℓ 2 2 (-4) (TR t) (n - 4) (M + 3) +
        casTerm (ΔR t) ℓ (-2) (-4) 2 (TR t) (n - 4) (M - 3) +
        casTerm (ΔR t) ℓ (-2) (-2) (-4) (TR t) (n - 6) (M + 1) +
        casTerm (ΔR t) ℓ 2 (-4) (-2) (TR t) (n - 6) (M - 1)) =
      fun t =>
        ((casTerm (ΔR t) ℓ ((-2 : ℤ) : ℝ) ((2 * 2 : ℤ) : ℝ) ((2 * (-1) : ℤ) : ℝ)
            (TR t) (n - 2) (M + 3) +
          casTerm (ΔR t) ℓ ((2 : ℤ) : ℝ) ((2 * (-1) : ℤ) : ℝ) ((2 * 2 : ℤ) : ℝ)
            (TR t) (n - 2) (M - 3)) +
         (casTerm (ΔR t) ℓ ((2 : ℤ) : ℝ) ((2 * 1 : ℤ) : ℝ) ((2 * (-2) : ℤ) : ℝ)
            (TR t) (n - 4) (M + 3) +
          casTerm (ΔR t) ℓ ((-2 : ℤ) : ℝ) ((2 * (-2) : ℤ) : ℝ) ((2 * 1 : ℤ) : ℝ)
            (TR t) (n - 4) (M - 3))) +
        (casTerm (ΔR t) ℓ ((-2 : ℤ) : ℝ) ((2 * (-1) : ℤ) : ℝ) ((2 * (-2) : ℤ) : ℝ)
            (TR t) (n - 6) (M + 1) +
         casTerm (ΔR t) ℓ ((2 : ℤ) : ℝ) ((2 * (-2) : ℤ) : ℝ) ((2 * (-1) : ℤ) : ℝ)
            (TR t) (n - 6) (M - 1)) := by
    ext t; norm_num; ring
  rw [hfn]; exact hall

private theorem eqFillLeftTM2_spec {S : ℕ} (hS : 0 < S) {hS_I : SInterval} {h : ℝ}
    (hh : hS_I.Mem S h) {ΔTM : TM2} {ΔR : ℝ → ℝ} (hΔ : ΔTM.Mem S h ΔR) (ℓ : ℕ)
    {prevTbl : List (List TM2)} {T0 : ℝ → ℤ → ℤ → ℝ} (n : ℤ) (s : ℕ) (acc0 : List TM2)
    (hlen0 : acc0.length = s)
    (hget : ∀ n' m' : ℤ, n' < n →
      match eqTblGet prevTbl ℓ n' m' with
      | none => ∀ t, T0 t n' m' = 0
      | some v => v.Mem S h (fun t => T0 t n' m'))
    (hacc0 : ∀ k < s, (acc0.reverse.getD k TM2.zero).Mem S h (fun t => T0 t n (eqSlot ℓ n k)))
    (hzero0 : ∀ m', (∀ k < s, m' ≠ eqSlot ℓ n k) → ∀ t, T0 t n m' = 0) :
    ∀ j : ℕ,
      let res := eqFillLeftTM2 S hS_I ΔTM ℓ prevTbl n s acc0 j
      res.1.length = s + j ∧
      (res.2 = true →
        (∀ k < s + j, (res.1.reverse.getD k TM2.zero).Mem S h
          (fun t => eqFillL (ΔR t) ℓ (T0 t) n s j n (eqSlot ℓ n k))) ∧
        (∀ r < j, ∀ t, 0 ≤ t → t ≤ h → eqPivotL (ΔR t) ℓ n (eqSlot ℓ n (s + r)) ≠ 0)) := by
  intro j
  induction j with
  | zero =>
    refine ⟨by simpa [eqFillLeftTM2] using hlen0, fun _ => ⟨fun k hk => ?_, fun r hr => by omega⟩⟩
    simpa [eqFillLeftTM2, eqFillL] using hacc0 k hk
  | succ j ih =>
    obtain ⟨hlen, hok⟩ := ih
    dsimp only [eqFillLeftTM2]
    simp only [TM2.strictList_eq, TM2.strict_eq]
    set prev := eqFillLeftTM2 S hS_I ΔTM ℓ prevTbl n s acc0 j
    refine ⟨by simp [hlen]; omega, fun htrue => ?_⟩
    simp only [Bool.and_eq_true] at htrue
    obtain ⟨hmemPrev, hpivPrev⟩ := hok htrue.1
    set m : ℤ := eqSlot ℓ n (s + j)
    have hprevVal : (prev.1.headD TM2.zero).Mem S h
        (fun t => eqFillL (ΔR t) ℓ (T0 t) n s j n (m - 2)) := by
      cases hsj : s + j with
      | zero =>
        have hlen0' : prev.1.length = 0 := by omega
        have hnil : prev.1 = [] := List.eq_nil_of_length_eq_zero hlen0'
        rw [hnil]; simp only [List.headD_nil]
        have hz : ∀ t, eqFillL (ΔR t) ℓ (T0 t) n s j n (m - 2) = 0 := by
          intro t
          rw [eqFillL_same_level_spec _ _ _ _ _ _ _ (fun r hr => by
            simp only [m, eqSlot]; omega)]
          exact hzero0 (m - 2) (fun k hk => by simp only [m, eqSlot]; omega) t
        simp_rw [hz]; exact TM2.mem_zero S h
      | succ k0 =>
        have hlast : prev.1.headD TM2.zero = prev.1.reverse.getD k0 TM2.zero := by
          cases hl : prev.1 with
          | nil => simp [hl] at hlen; omega
          | cons hd tl =>
            have hlen_tl : tl.length = k0 := by simp [hl] at hlen; omega
            simp only [List.headD_cons, List.reverse_cons, List.getD_eq_getElem?_getD]
            rw [List.getElem?_append_right (by simp [hlen_tl]), List.length_reverse, hlen_tl,
              Nat.sub_self]
            rfl
        rw [hlast]
        have hm2 : m - 2 = eqSlot ℓ n k0 := by simp only [m, eqSlot]; omega
        rw [hm2]
        exact hmemPrev k0 (by omega)
    have hgetCur : ∀ n' m' : ℤ, n' < n →
        match eqTblGet prevTbl ℓ n' m' with
        | none => ∀ t, eqFillL (ΔR t) ℓ (T0 t) n s j n' m' = 0
        | some v => v.Mem S h (fun t => eqFillL (ΔR t) ℓ (T0 t) n s j n' m') := by
      intro n' m' hn'
      have hne : n' ≠ n := by omega
      have hg := hget n' m' hn'
      cases hq : eqTblGet prevTbl ℓ n' m' with
      | none =>
        rw [hq] at hg; intro t; rw [eqFillL_other_level _ _ _ _ _ _ hne]; exact hg t
      | some v =>
        rw [hq] at hg
        have hfn : (fun t => eqFillL (ΔR t) ℓ (T0 t) n s j n' m') = fun t => T0 t n' m' :=
          funext fun t => eqFillL_other_level _ _ _ _ _ _ hne
        rw [hfn]; exact hg
    have hlow := casEqnLowerTM2_mem hS hh hΔ ℓ hgetCur (m - 1)
    have ht2 := casTermAffineTM2_mem hS hh hΔ ℓ (-2) 1 2 n (m - 2) hprevVal
    have hrhs : (casEqnLeftTM2 S hS_I ΔTM ℓ prevTbl (prev.1.headD TM2.zero) n m).Mem S h
        (fun t => casEqn (ΔR t) ℓ (eqFillL (ΔR t) ℓ (T0 t) n s j) (n + 1) (m - 1)) := by
      have hadd := TM2.mem_add ht2 hlow
      have hTm0 : ∀ t, eqFillL (ΔR t) ℓ (T0 t) n s j n m = 0 := by
        intro t
        rw [eqFillL_same_level_spec _ _ _ _ _ _ _ (fun r hr => by simp only [m, eqSlot]; omega)]
        exact hzero0 m (fun k hk => by simp only [m, eqSlot]; omega) t
      have hfn : (fun t => casEqn (ΔR t) ℓ (eqFillL (ΔR t) ℓ (T0 t) n s j) (n + 1) (m - 1)) =
          fun t => casTerm (ΔR t) ℓ ((-2 : ℤ) : ℝ) ((2 * 1 : ℤ) : ℝ) ((2 * 2 : ℤ) : ℝ)
            (eqFillL (ΔR t) ℓ (T0 t) n s j) n (m - 2) +
            (casTerm (ΔR t) ℓ (-2) 4 (-2) (eqFillL (ΔR t) ℓ (T0 t) n s j) (n - 2) (m - 1 + 3) +
             casTerm (ΔR t) ℓ 2 (-2) 4 (eqFillL (ΔR t) ℓ (T0 t) n s j) (n - 2) (m - 1 - 3) +
             casTerm (ΔR t) ℓ 2 2 (-4) (eqFillL (ΔR t) ℓ (T0 t) n s j) (n - 4) (m - 1 + 3) +
             casTerm (ΔR t) ℓ (-2) (-4) 2 (eqFillL (ΔR t) ℓ (T0 t) n s j) (n - 4) (m - 1 - 3) +
             casTerm (ΔR t) ℓ (-2) (-2) (-4) (eqFillL (ΔR t) ℓ (T0 t) n s j) (n - 6) (m - 1 + 1) +
             casTerm (ΔR t) ℓ 2 (-4) (-2) (eqFillL (ΔR t) ℓ (T0 t) n s j) (n - 6) (m - 1 - 1)) := by
        ext t; unfold casEqn
        have i1 : n + 1 - 1 = n := by omega
        have i2 : m - 1 + 1 = m := by omega
        have i3 : m - 1 - 1 = m - 2 := by omega
        have i4 : n + 1 - 3 = n - 2 := by omega
        have i5 : n + 1 - 5 = n - 4 := by omega
        have i6 : n + 1 - 7 = n - 6 := by omega
        rw [i1, i2, i3, i4, i5, i6]
        have ht1 : casTerm (ΔR t) ℓ 2 4 2 (eqFillL (ΔR t) ℓ (T0 t) n s j) n m = 0 := by
          simp [casTerm, hTm0 t]
        rw [ht1, zero_add]; norm_num; ring
      rw [hfn]; exact hadd
    have hpiv := eqPivotLTM2_mem hS hΔ ℓ n m
    have hval := TM2.mem_div hS hh (TM2.mem_neg hrhs) hpiv htrue.2.1 htrue.2.2
    refine ⟨fun k hk => ?_, fun r hr t ht0 ht1 => ?_⟩
    · simp only [List.reverse_cons, List.getD_eq_getElem?_getD]
      by_cases hkl : k < s + j
      · rw [List.getElem?_append_left (by simp [hlen, hkl])]
        have hne : eqSlot ℓ n k ≠ m := by simp only [m, eqSlot]; omega
        have hfn : (fun t => eqFillL (ΔR t) ℓ (T0 t) n s (j + 1) n (eqSlot ℓ n k)) =
            fun t => eqFillL (ΔR t) ℓ (T0 t) n s j n (eqSlot ℓ n k) := by
          ext t; simp [eqFillL, eqStepL, eqSet, m, hne]
        rw [hfn]
        simpa [List.getD_eq_getElem?_getD] using hmemPrev k hkl
      · obtain rfl : k = s + j := by omega
        rw [List.getElem?_append_right (by simp [hlen]), List.length_reverse, hlen, Nat.sub_self,
          List.getElem?_cons_zero, Option.getD_some]
        have hfn : (fun t => eqFillL (ΔR t) ℓ (T0 t) n s (j + 1) n (eqSlot ℓ n (s + j))) =
            fun t => -casEqn (ΔR t) ℓ (eqFillL (ΔR t) ℓ (T0 t) n s j) (n + 1) (m - 1) /
              eqPivotL (ΔR t) ℓ n m := by
          ext t; simp [eqFillL, eqStepL, eqSet, m]
        rw [hfn]; exact hval
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hr' | rfl
      · exact hpivPrev r hr' t ht0 ht1
      · exact SInterval.ne_zero_of_neZero hS (TM2.mem_range hS hh hpiv ht0 ht1) htrue.2.2

private theorem eqFillRightTM2_spec {S : ℕ} (hS : 0 < S) {hS_I : SInterval} {h : ℝ}
    (hh : hS_I.Mem S h) {ΔTM : TM2} {ΔR : ℝ → ℝ} (hΔ : ΔTM.Mem S h ΔR) (ℓ : ℕ)
    {prevTbl : List (List TM2)} {T0 : ℝ → ℤ → ℤ → ℝ} (n : ℤ)
    (hget : ∀ n' m' : ℤ, n' < n →
      match eqTblGet prevTbl ℓ n' m' with
      | none => ∀ t, T0 t n' m' = 0
      | some v => v.Mem S h (fun t => T0 t n' m'))
    (hzeroPos : ∀ m', 0 < m' → ∀ t, T0 t n m' = 0) :
    ∀ j : ℕ, (2 * j : ℤ) ≤ (ℓ : ℤ) + n →
      let res := eqFillRightTM2 S hS_I ΔTM ℓ prevTbl n j
      res.1.length = j ∧
      (res.2 = true →
        (∀ idx < j, (res.1.getD idx TM2.zero).Mem S h
          (fun t => eqFillR (ΔR t) ℓ (T0 t) n j n (eqSlotR ℓ n (j - 1 - idx)))) ∧
        (∀ r < j, ∀ t, 0 ≤ t → t ≤ h → eqPivotR (ΔR t) ℓ n (eqSlotR ℓ n r) ≠ 0)) := by
  intro j
  induction j with
  | zero =>
    intro _
    exact ⟨rfl, fun _ => ⟨fun _ h => by omega, fun _ h => by omega⟩⟩
  | succ j ih =>
    intro hj
    obtain ⟨hlen, hok⟩ := ih (by omega)
    dsimp only [eqFillRightTM2]
    simp only [TM2.strictList_eq, TM2.strict_eq]
    set prev := eqFillRightTM2 S hS_I ΔTM ℓ prevTbl n j
    refine ⟨by simp [hlen], fun htrue => ?_⟩
    simp only [Bool.and_eq_true] at htrue
    obtain ⟨hmemPrev, hpivPrev⟩ := hok htrue.1
    set m : ℤ := eqSlotR ℓ n j
    have hm_pos : 0 < m := by simp only [m, eqSlotR]; omega
    have hprevVal : (prev.1.headD TM2.zero).Mem S h
        (fun t => eqFillR (ΔR t) ℓ (T0 t) n j n (m + 2)) := by
      cases j with
      | zero =>
        have hlen0' : prev.1.length = 0 := by omega
        have hnil : prev.1 = [] := List.eq_nil_of_length_eq_zero hlen0'
        rw [hnil]; simp only [List.headD_nil]
        have hz : ∀ t, eqFillR (ΔR t) ℓ (T0 t) n 0 n (m + 2) = 0 := fun t =>
          hzeroPos (m + 2) (by omega) t
        simp_rw [hz]; exact TM2.mem_zero S h
      | succ j0 =>
        have hhd : prev.1.headD TM2.zero = prev.1.getD 0 TM2.zero := by
          cases prev.1 <;> rfl
        rw [hhd]
        have hm2 : m + 2 = eqSlotR ℓ n (j0 + 1 - 1 - 0) := by
          simp only [m, eqSlotR]; omega
        rw [hm2]
        exact hmemPrev 0 (by omega)
    have hgetCur : ∀ n' m' : ℤ, n' < n →
        match eqTblGet prevTbl ℓ n' m' with
        | none => ∀ t, eqFillR (ΔR t) ℓ (T0 t) n j n' m' = 0
        | some v => v.Mem S h (fun t => eqFillR (ΔR t) ℓ (T0 t) n j n' m') := by
      intro n' m' hn'
      have hne : n' ≠ n := by omega
      have hg := hget n' m' hn'
      cases hq : eqTblGet prevTbl ℓ n' m' with
      | none =>
        rw [hq] at hg; intro t; rw [eqFillR_other_level _ _ _ _ _ hne]; exact hg t
      | some v =>
        rw [hq] at hg
        have hfn : (fun t => eqFillR (ΔR t) ℓ (T0 t) n j n' m') = fun t => T0 t n' m' :=
          funext fun t => eqFillR_other_level _ _ _ _ _ hne
        rw [hfn]; exact hg
    have hlow := casEqnLowerTM2_mem hS hh hΔ ℓ hgetCur (m + 1)
    have hterm1 := casTermAffineTM2_mem hS hh hΔ ℓ 2 2 1 n (m + 2) hprevVal
    have hrhs : (casEqnRightTM2 S hS_I ΔTM ℓ prevTbl (prev.1.headD TM2.zero) n m).Mem S h
        (fun t => casEqn (ΔR t) ℓ (eqFillR (ΔR t) ℓ (T0 t) n j) (n + 1) (m + 1)) := by
      have hadd := TM2.mem_add hterm1 hlow
      have hTm0 : ∀ t, eqFillR (ΔR t) ℓ (T0 t) n j n m = 0 := by
        intro t
        rw [eqFillR_same_level_spec _ _ _ _ _ _ (fun r hr => by simp only [m, eqSlotR]; omega)]
        exact hzeroPos m hm_pos t
      have hfn : (fun t => casEqn (ΔR t) ℓ (eqFillR (ΔR t) ℓ (T0 t) n j) (n + 1) (m + 1)) =
          fun t => casTerm (ΔR t) ℓ ((2 : ℤ) : ℝ) ((2 * 2 : ℤ) : ℝ) ((2 * 1 : ℤ) : ℝ)
            (eqFillR (ΔR t) ℓ (T0 t) n j) n (m + 2) +
            (casTerm (ΔR t) ℓ (-2) 4 (-2) (eqFillR (ΔR t) ℓ (T0 t) n j) (n - 2) (m + 1 + 3) +
             casTerm (ΔR t) ℓ 2 (-2) 4 (eqFillR (ΔR t) ℓ (T0 t) n j) (n - 2) (m + 1 - 3) +
             casTerm (ΔR t) ℓ 2 2 (-4) (eqFillR (ΔR t) ℓ (T0 t) n j) (n - 4) (m + 1 + 3) +
             casTerm (ΔR t) ℓ (-2) (-4) 2 (eqFillR (ΔR t) ℓ (T0 t) n j) (n - 4) (m + 1 - 3) +
             casTerm (ΔR t) ℓ (-2) (-2) (-4) (eqFillR (ΔR t) ℓ (T0 t) n j) (n - 6) (m + 1 + 1) +
             casTerm (ΔR t) ℓ 2 (-4) (-2) (eqFillR (ΔR t) ℓ (T0 t) n j) (n - 6) (m + 1 - 1)) := by
        ext t; unfold casEqn
        have i1 : n + 1 - 1 = n := by omega
        have i2 : m + 1 + 1 = m + 2 := by omega
        have i3 : m + 1 - 1 = m := by omega
        have i4 : n + 1 - 3 = n - 2 := by omega
        have i5 : n + 1 - 5 = n - 4 := by omega
        have i6 : n + 1 - 7 = n - 6 := by omega
        rw [i1, i2, i3, i4, i5, i6]
        have ht2 : casTerm (ΔR t) ℓ (-2) 2 4 (eqFillR (ΔR t) ℓ (T0 t) n j) n m = 0 := by
          simp [casTerm, hTm0 t]
        rw [ht2, add_zero]; norm_num; ring
      rw [hfn]; exact hadd
    have hpiv := eqPivotRTM2_mem hS hΔ ℓ n m
    have hval := TM2.mem_div hS hh (TM2.mem_neg hrhs) hpiv htrue.2.1 htrue.2.2
    refine ⟨fun idx hidx => ?_, fun r hr t ht0 ht1 => ?_⟩
    · cases idx with
      | zero =>
        simp only [Nat.sub_zero, Nat.add_sub_cancel, List.getD_cons_zero]
        have hfn : (fun t => eqFillR (ΔR t) ℓ (T0 t) n (j + 1) n (eqSlotR ℓ n j)) =
            fun t => -casEqn (ΔR t) ℓ (eqFillR (ΔR t) ℓ (T0 t) n j) (n + 1) (m + 1) /
              eqPivotR (ΔR t) ℓ n m := by
          ext t; simp [eqFillR, eqStepR, eqSet, m]
        rw [hfn]; exact hval
      | succ idx' =>
        simp only [List.getD_cons_succ]
        have hsub : j + 1 - 1 - (idx' + 1) = j - 1 - idx' := by omega
        rw [hsub]
        have hne : eqSlotR ℓ n (j - 1 - idx') ≠ m := by simp only [m, eqSlotR]; omega
        have hfn : (fun t => eqFillR (ΔR t) ℓ (T0 t) n (j + 1) n (eqSlotR ℓ n (j - 1 - idx'))) =
            fun t => eqFillR (ΔR t) ℓ (T0 t) n j n (eqSlotR ℓ n (j - 1 - idx')) := by
          ext t; simp [eqFillR, eqStepR, eqSet, m, hne]
        rw [hfn]; exact hmemPrev idx' (by omega)
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hr' | rfl
      · exact hpivPrev r hr' t ht0 ht1
      · exact SInterval.ne_zero_of_neZero hS (TM2.mem_range hS hh hpiv ht0 ht1) htrue.2.2

/-- **Soundness of `eqTableTM2`:** certifies BOTH `TM2` enclosure of every `eqRec` slot up to
level `2 * P` AND `EqPivotsSymNe (ΔR t) ℓ (2 * P)` uniformly for all `0 ≤ t ≤ h`. -/
theorem eqTableTM2_spec {S : ℕ} (hS : 0 < S) {hS_I : SInterval} {h : ℝ}
    (hh : hS_I.Mem S h) {ΔTM : TM2} {ΔR : ℝ → ℝ} (hΔ : ΔTM.Mem S h ΔR) {ℓ : ℕ} (hℓ : Even ℓ) :
    ∀ P : ℕ,
      let res := eqTableTM2 S hS_I ℓ ΔTM P
      res.1.length = P + 1 ∧
      (res.2 = true →
        (∀ r ≤ P, ∀ k ≤ ℓ + 2 * r,
          ((res.1.getD r []).getD k TM2.zero).Mem S h
            (fun t => eqRec (ΔR t) ℓ (2 * r) (eqSlot ℓ (2 * r) k))) ∧
        (∀ t, 0 ≤ t → t ≤ h → EqPivotsSymNe (ΔR t) ℓ (2 * P))) := by
  have hgetOf : ∀ (P : ℕ) (tbl : List (List TM2)),
      tbl.length = P + 1 →
      (∀ r ≤ P, ∀ k ≤ ℓ + 2 * r,
        ((tbl.getD r []).getD k TM2.zero).Mem S h
          (fun t => eqTable (ΔR t) ℓ P (2 * r) (eqSlot ℓ (2 * r) k))) →
      ∀ n' m' : ℤ, n' < ((2 * (P + 1) : ℕ) : ℤ) →
        match eqTblGet tbl ℓ n' m' with
        | none => ∀ t, eqTable (ΔR t) ℓ P n' m' = 0
        | some v => v.Mem S h (fun t => eqTable (ΔR t) ℓ P n' m') := by
    intro P tbl hlen hmem n' m' hn'
    have hℓ2 : ℓ % 2 = 0 := Nat.even_iff.mp hℓ
    unfold eqTblGet; dsimp only
    split_ifs with h1 h2 h3 h4
    · set r := (n' / 2).toNat
      set k := ((m' + (ℓ : ℤ) + n') / 2).toNat
      have hr : (2 * r : ℤ) = n' := by omega
      have hrP : r ≤ P := by omega
      have hslot : eqSlot ℓ (2 * r) k = m' := by simp only [eqSlot]; omega
      exact (hmem r hrP k h4).congr fun t => by rw [hslot, hr]
    · intro t; exact eqTable_zero_above _ hℓ _ _ _ (Or.inr (Or.inr (Or.inr fun hs => by
        simp only [eqSupp] at hs; omega)))
    · intro t; exact eqTable_zero_above _ hℓ _ _ _ (Or.inr (Or.inr (Or.inr fun hs => by
        simp only [eqSupp] at hs; omega)))
    · omega
    · intro t; exact eqTable_zero_above _ hℓ _ _ _ (by omega)
  intro P
  induction P with
  | zero =>
    dsimp only [eqTableTM2]
    have hL := eqFillLeftTM2_spec hS hh hΔ ℓ (prevTbl := [])
      (T0 := fun _ => eqSet (fun _ _ => 0) 0 (-(ℓ : ℤ)) 1) 0 1 [TM2.ofInt S 1] rfl
      (fun n' m' hn' => by
        have hnone : eqTblGet [] ℓ n' m' = none := by simp [eqTblGet]
        rw [hnone]; intro t; simp [eqSet, show n' ≠ 0 by omega])
      (fun k hk => by
        obtain rfl : k = 0 := by omega
        simpa [eqSet, eqSlot] using TM2.mem_ofInt hS h 1)
      (fun m' hm' t => by
        have hne : m' ≠ -(ℓ : ℤ) := by
          have := hm' 0 (by omega); simpa [eqSlot] using this
        simp [eqSet, hne]) ℓ
    refine ⟨rfl, fun hok => ⟨fun r hr k hk => ?_, fun t _ _ n j hn hn0 => by omega⟩⟩
    obtain rfl : r = 0 := by omega
    have hmem := (hL.2 hok).1 k (by omega)
    simpa [eqRec, eqTable] using hmem
  | succ P ih =>
    obtain ⟨hlenP, hokP⟩ := ih
    dsimp only [eqTableTM2]
    simp only [TM2.strictTable_eq]
    set prev := eqTableTM2 S hS_I ℓ ΔTM P
    set n : ℕ := 2 * (P + 1)
    set nL : ℕ := (ℓ + n) / 2 + 1
    set nR : ℕ := (ℓ + n) / 2
    refine ⟨by simp [hlenP], fun htrue => ?_⟩
    simp only [Bool.and_eq_true] at htrue
    obtain ⟨hmemPrev, hpivPrev⟩ := hokP htrue.1.1
    have hmemPrevT : ∀ r ≤ P, ∀ k ≤ ℓ + 2 * r,
        ((prev.1.getD r []).getD k TM2.zero).Mem S h
          (fun t => eqTable (ΔR t) ℓ P (2 * r) (eqSlot ℓ (2 * r) k)) := by
      intro r hr k hk
      have hfn : (fun t => eqTable (ΔR t) ℓ P (2 * r) (eqSlot ℓ (2 * r) k)) =
          fun t => eqRec (ΔR t) ℓ (2 * r) (eqSlot ℓ (2 * r) k) := by
        ext t
        rw [eqRec, show ((2 * r : ℤ)).toNat / 2 = r by omega]
        exact eqTable_stable _ _ r P hr _ _ (by omega)
      rw [hfn]; exact hmemPrev r hr k hk
    have hgetP := hgetOf P prev.1 hlenP hmemPrevT
    have hL := eqFillLeftTM2_spec hS hh hΔ ℓ (prevTbl := prev.1)
      (T0 := fun t => eqTable (ΔR t) ℓ P) (n : ℤ) 0 [] rfl hgetP
      (fun _ hk => by omega)
      (fun m' _ t => eqTable_zero_above _ hℓ _ _ _ (Or.inr (Or.inl (by omega)))) nL
    obtain ⟨hlenL, hokL⟩ := hL
    obtain ⟨hmemL, hpivL⟩ := hokL htrue.1.2
    have hgetL : ∀ n' m' : ℤ, n' < (n : ℤ) →
        match eqTblGet prev.1 ℓ n' m' with
        | none => ∀ t, eqFillL (ΔR t) ℓ (eqTable (ΔR t) ℓ P) (n : ℤ) 0 nL n' m' = 0
        | some v => v.Mem S h
            (fun t => eqFillL (ΔR t) ℓ (eqTable (ΔR t) ℓ P) (n : ℤ) 0 nL n' m') := by
      intro n' m' hn'
      have hne : n' ≠ (n : ℤ) := by omega
      have hg := hgetP n' m' hn'
      cases hq : eqTblGet prev.1 ℓ n' m' with
      | none => rw [hq] at hg; intro t; rw [eqFillL_other_level _ _ _ _ _ _ hne]; exact hg t
      | some v =>
        rw [hq] at hg
        have hfn : (fun t => eqFillL (ΔR t) ℓ (eqTable (ΔR t) ℓ P) (n : ℤ) 0 nL n' m') =
            fun t => eqTable (ΔR t) ℓ P n' m' :=
          funext fun t => eqFillL_other_level _ _ _ _ _ _ hne
        rw [hfn]; exact hg
    have hℓ2 : ℓ % 2 = 0 := Nat.even_iff.mp hℓ
    have hR := eqFillRightTM2_spec hS hh hΔ ℓ (prevTbl := prev.1)
      (T0 := fun t => eqFillL (ΔR t) ℓ (eqTable (ΔR t) ℓ P) (n : ℤ) 0 nL) (n : ℤ) hgetL
      (fun m' hm' t => by
        rw [eqFillL_same_level_spec _ _ _ _ _ _ _ (fun r hr => by simp only [eqSlot]; omega)]
        exact eqTable_zero_above _ hℓ _ _ _ (Or.inr (Or.inl (by omega)))) nR (by omega)
    obtain ⟨hlenR, hokR⟩ := hR
    obtain ⟨hmemR, _⟩ := hokR htrue.2
    refine ⟨fun r hr k hk => ?_, fun t ht0 ht1 n' j hn' hn'le hn'e hj hje => ?_⟩
    · by_cases hrP : r ≤ P
      · have hlt : r < prev.1.length := by omega
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
        simpa [List.getD_eq_getElem?_getD] using hmemPrev r hrP k hk
      · obtain rfl : r = P + 1 := by omega
        simp only [List.getD_eq_getElem?_getD,
          List.getElem?_append_right (by omega : prev.1.length ≤ P + 1), hlenP, Nat.sub_self,
          List.getElem?_cons_zero, Option.getD_some]
        have hrec : ∀ m', (fun t => eqRec (ΔR t) ℓ (2 * ((P + 1 : ℕ) : ℤ)) m') =
            fun t => eqFillR (ΔR t) ℓ (eqFillL (ΔR t) ℓ (eqTable (ΔR t) ℓ P) (n : ℤ) 0 nL)
              (n : ℤ) nR (n : ℤ) m' := by
          intro m'; ext t
          rw [eqRec, show ((2 * ((P + 1 : ℕ) : ℤ))).toNat / 2 = P + 1 by omega]
          rfl
        rw [hrec]
        by_cases hkL : k < nL
        · rw [List.getElem?_append_left (by simp [hlenL, hkL])]
          have hne : ∀ j' < nR, eqSlot ℓ (n : ℤ) k ≠ eqSlotR ℓ (n : ℤ) j' := by
            intro j' hj'; simp only [eqSlot, eqSlotR]; omega
          have hfn : (fun t => eqFillR (ΔR t) ℓ
                (eqFillL (ΔR t) ℓ (eqTable (ΔR t) ℓ P) (n : ℤ) 0 nL) (n : ℤ) nR (n : ℤ)
                (eqSlot ℓ (2 * ((P + 1 : ℕ) : ℤ)) k)) =
              fun t => eqFillL (ΔR t) ℓ (eqTable (ΔR t) ℓ P) (n : ℤ) 0 nL (n : ℤ)
                (eqSlot ℓ (n : ℤ) k) := by
            ext t
            have hs : eqSlot ℓ (2 * ((P + 1 : ℕ) : ℤ)) k = eqSlot ℓ (n : ℤ) k := by
              simp only [eqSlot, n]; omega
            rw [hs, eqFillR_same_level_spec _ _ _ _ _ _ hne]
          rw [hfn]
          simpa [List.getD_eq_getElem?_getD] using hmemL k (by omega)
        · rw [List.getElem?_append_right (by simp [hlenL]; omega), List.length_reverse, hlenL]
          have hidx : k - nL < nR := by omega
          have hslot : eqSlot ℓ (2 * ((P + 1 : ℕ) : ℤ)) k =
              eqSlotR ℓ (n : ℤ) (nR - 1 - (k - nL)) := by
            simp only [eqSlot, eqSlotR, n, nL, nR]; omega
          rw [hslot]
          simpa [List.getD_eq_getElem?_getD] using hmemR (k - nL) hidx
    · by_cases hn'P : n' ≤ 2 * P
      · exact hpivPrev t ht0 ht1 n' j hn' hn'P hn'e hj hje
      · have hn'eq : n' = n := by
          obtain ⟨q, rfl⟩ := hn'e; omega
        subst hn'eq
        have hj2 : j % 2 = 0 := Nat.even_iff.mp hje
        set r0 := (ℓ + n - j) / 2
        have hr0 : r0 < nL := by omega
        have hp := hpivL r0 hr0 t ht0 ht1
        have hslot : eqSlot ℓ (n : ℤ) (0 + r0) = -(j : ℤ) := by simp only [eqSlot, r0]; omega
        rw [hslot] at hp
        intro hres; apply hp
        unfold eqPivotL; unfold eqRes at hres; push_cast at hres ⊢; linear_combination 2 * hres

theorem eqLevelSumTM2_mem {S : ℕ} (hS : 0 < S) {hS_I : SInterval} {h : ℝ}
    (hh : hS_I.Mem S h) {ΔTM : TM2} {ΔR : ℝ → ℝ} (hΔ : ΔTM.Mem S h ΔR) {ℓ : ℕ} (hℓ : Even ℓ)
    {P : ℕ} (hok : (eqTableTM2 S hS_I ℓ ΔTM P).2 = true) {r : ℕ} (hr : r ≤ P) :
    (eqLevelSumTM2 (eqTableTM2 S hS_I ℓ ΔTM P).1 ℓ r).Mem S h
      (fun t => eqLevelSum (ΔR t) ℓ (2 * r)) := by
  have hmem := ((eqTableTM2_spec hS hh hΔ hℓ P).2 hok).1 r hr
  have hs := TM2.mem_sumRange (ℓ + 2 * r + 1) _ _ fun k hk => hmem k (by omega)
  have hfn : (fun t => eqLevelSum (ΔR t) ℓ (2 * r)) =
      fun t => ∑ k ∈ Finset.range (ℓ + 2 * r + 1),
        eqRec (ΔR t) ℓ (2 * r) (eqSlot ℓ (2 * r) k) := by
    ext t; unfold eqLevelSum eqSlot; push_cast; rfl
  rw [hfn]; exact hs

/-! #### Unequal-external `mixTableTM2`, `tMixTableTM2`, `rpPrefListI`, and `mixRpCoeffTM2` -/

/-- Exact affine `TM2` reflection of `mixTerm Δ ℓ δ a n m e α (2*bh) (2*gh) (2*ph) (2*qh)`. -/
def mixTermAffineTM2 (S : ℕ) (hS_I : SInterval) (ΔTM : TM2) (δI δ2I : SInterval)
    (ℓ : ℕ) (n m e α bh gh ph qh : ℤ) (v : TM2) : TM2 :=
  let c1I := (SInterval.ofInt S (e * (-2 * n - 3) + (ph + qh))).add (δI.smulInt (bh + gh))
  let c0Z : ℤ := e * (((ℓ * (ℓ + 1) : ℕ) : ℤ) - n * n - m * m) +
    (ph + qh) * n + (ph - qh) * m
  let c0I := ((SInterval.ofInt S c0Z).add (δ2I.smulInt α)).add
    (δI.smulInt ((bh + gh) * n + (bh - gh) * m))
  ((ΔTM.smulI S c1I).add (TM2.const c0I)).mul S hS_I v

private theorem mixTermAffineTM2_mem {S : ℕ} (hS : 0 < S) {hS_I : SInterval} {h : ℝ}
    (hh : hS_I.Mem S h) {ΔTM v : TM2} {ΔR : ℝ → ℝ} {δI δ2I : SInterval} {δ : ℝ}
    {aR : ℝ → ℤ → ℤ → ℝ} (hΔ : ΔTM.Mem S h ΔR) (hδ : δI.Mem S δ) (hδ2 : δ2I.Mem S (δ ^ 2))
    (ℓ : ℕ) (n m e α bh gh ph qh : ℤ) (hv : v.Mem S h (fun t => aR t n m)) :
    (mixTermAffineTM2 S hS_I ΔTM δI δ2I ℓ n m e α bh gh ph qh v).Mem S h
      (fun t => mixTerm (ΔR t) ℓ δ (aR t) n m (e : ℝ) (α : ℝ) ((2 * bh : ℤ) : ℝ)
        ((2 * gh : ℤ) : ℝ) ((2 * ph : ℤ) : ℝ) ((2 * qh : ℤ) : ℝ)) := by
  have hc1 := SInterval.mem_add
    (SInterval.mem_ofInt hS (e * (-2 * n - 3) + (ph + qh)))
    (SInterval.mem_smulInt (bh + gh) hδ)
  have hc0 := SInterval.mem_add
    (SInterval.mem_add
      (SInterval.mem_ofInt hS (e * (((ℓ * (ℓ + 1) : ℕ) : ℤ) - n * n - m * m) +
        (ph + qh) * n + (ph - qh) * m))
      (SInterval.mem_smulInt α hδ2))
    (SInterval.mem_smulInt ((bh + gh) * n + (bh - gh) * m) hδ)
  have hlin := TM2.mem_add (TM2.mem_smulI hS hc1 hΔ) (TM2.mem_const h hc0)
  have hmul := TM2.mem_mul hS hh hlin hv
  have hfn : (fun t => mixTerm (ΔR t) ℓ δ (aR t) n m (e : ℝ) (α : ℝ) ((2 * bh : ℤ) : ℝ)
        ((2 * gh : ℤ) : ℝ) ((2 * ph : ℤ) : ℝ) ((2 * qh : ℤ) : ℝ)) =
      fun t => (((((e * (-2 * n - 3) + (ph + qh) : ℤ) : ℝ) + ((bh + gh : ℤ) : ℝ) * δ) * ΔR t +
        ((((e * (((ℓ * (ℓ + 1) : ℕ) : ℤ) - n * n - m * m) + (ph + qh) * n +
          (ph - qh) * m : ℤ) : ℝ) + (α : ℝ) * δ ^ 2) +
          (((bh + gh) * n + (bh - gh) * m : ℤ) : ℝ) * δ)) * aR t n m) := by
    ext t; unfold mixTerm mixCoef mixMu mixNu casimir3d; push_cast; ring
  rw [hfn]; exact hmul

/-- Support-checked lookup into a mixed-block `TM2` table `tbl` (row `n` has slots `0..ℓ+n`). -/
def mixTblGet (tbl : List (List TM2)) (ℓ : ℕ) (n m : ℤ) : Option TM2 :=
  if 0 ≤ n then
    let nn := n.toNat
    if nn < tbl.length then
      let num := m + (ℓ : ℤ) + n
      if 0 ≤ num ∧ num % 2 = 0 then
        let k := (num / 2).toNat
        if k ≤ ℓ + nn then some ((tbl.getD nn []).getD k TM2.zero) else none
      else none
    else none
  else none

def mixTermOptTM2 (S : ℕ) (hS_I : SInterval) (ΔTM : TM2) (δI δ2I : SInterval)
    (ℓ : ℕ) (n m e α bh gh ph qh : ℤ) : Option TM2 → TM2
  | none => TM2.zero
  | some v => mixTermAffineTM2 S hS_I ΔTM δI δ2I ℓ n m e α bh gh ph qh v

/-- The 30 lower-level (`dn ≥ 2`) terms of `mixCasEqn Δ ℓ δ a N M`, shared by left, right, and
pole-cancelling sweeps. -/
def mixCasEqnLowerTM2 (S : ℕ) (hS_I : SInterval) (ΔTM : TM2) (δI δ2I : SInterval)
    (ℓ : ℕ) (prevTbl : List (List TM2)) (N M : ℤ) : TM2 :=
  let mt (dn dm e α bh gh ph qh : ℤ) : TM2 :=
    mixTermOptTM2 S hS_I ΔTM δI δ2I ℓ (N - dn) (M + dm) e α bh gh ph qh
      (mixTblGet prevTbl ℓ (N - dn) (M + dm))
  let g1 := (((mt 2 2 2 4 0 8 4 2).add (mt 3 3 (-2) (-4) 0 8 (-4) 2)).add
    ((mt 4 4 (-2) 0 0 0 (-4) 2).add (mt 2 0 0 0 8 (-8) 2 (-2)))).add
    (((mt 3 1 2 12 8 0 4 2).add (mt 4 2 (-2) (-12) (-8) 0 (-4) 2)).add
    ((mt 5 3 0 0 (-8) (-8) (-2) (-2)).add (mt 6 4 2 0 0 0 2 (-4))))
  let g2 := (((mt 2 (-2) (-2) (-4) (-8) 0 (-2) (-4)).add
    (mt 3 (-1) (-2) (-12) 0 (-8) (-2) (-4))).add
    ((mt 4 0 0 0 8 (-8) 0 0).add (mt 5 1 0 0 (-8) (-8) 0 0))).add
    (((mt 6 2 2 12 0 (-8) 2 (-4)).add (mt 7 3 2 4 8 0 2 (-4))).add
    ((mt 3 (-3) 2 4 (-8) 0 (-2) 4).add (mt 4 (-2) 2 12 0 8 (-2) 4)))
  let g3 := (((mt 5 (-1) 0 0 8 8 0 0).add (mt 6 0 0 0 (-8) 8 0 0)).add
    ((mt 7 1 (-2) (-12) 0 8 2 4).add (mt 8 2 (-2) (-4) 8 0 2 4))).add
    (((mt 4 (-4) 2 0 0 0 (-2) 4).add (mt 5 (-3) 0 0 8 8 2 2)).add
    ((mt 6 (-2) (-2) (-12) 8 0 4 (-2)).add (mt 7 (-1) 2 12 (-8) 0 (-4) (-2))))
  let g4 := (((mt 8 0 0 0 (-8) 8 (-2) 2).add (mt 9 1 (-2) 0 0 0 2 4)).add
    ((mt 6 (-4) (-2) 0 0 0 4 (-2)).add (mt 7 (-3) (-2) (-4) 0 (-8) 4 (-2)))).add
    ((mt 8 (-2) 2 4 0 (-8) (-4) (-2)).add (mt 9 (-1) 2 0 0 0 (-4) (-2)))
  (g1.add g2).add (g3.add g4)

/-- Left-step `mixCasEqn (n + 1) (m - 1)` in `TM2`, given `prevVal` at `(n, m - 2)`. -/
def mixCasEqnLeftTM2 (S : ℕ) (hS_I : SInterval) (ΔTM : TM2) (δI δ2I : SInterval)
    (ℓ : ℕ) (prevTbl : List (List TM2)) (prevVal : TM2) (n m : ℤ) : TM2 :=
  (mixTermAffineTM2 S hS_I ΔTM δI δ2I ℓ n (m - 2) (-2) 0 0 0 (-2) (-4) prevVal).add
    (mixCasEqnLowerTM2 S hS_I ΔTM δI δ2I ℓ prevTbl (n + 1) (m - 1))

/-- Right-step `mixCasEqn (n + 1) (m + 1)` in `TM2`, given `prevVal` at `(n, m + 2)`. -/
def mixCasEqnRightTM2 (S : ℕ) (hS_I : SInterval) (ΔTM : TM2) (δI δ2I : SInterval)
    (ℓ : ℕ) (prevTbl : List (List TM2)) (prevVal : TM2) (n m : ℤ) : TM2 :=
  (mixTermAffineTM2 S hS_I ΔTM δI δ2I ℓ n (m + 2) 2 0 0 0 4 2 prevVal).add
    (mixCasEqnLowerTM2 S hS_I ΔTM δI δ2I ℓ prevTbl (n + 1) (m + 1))

/-- Left sweep of `j` slots starting at slot `s` of level `n` for `mixTable` in `TM2`. -/
def mixFillLeftTM2 (S : ℕ) (hS_I : SInterval) (ΔTM : TM2) (δI δ2I : SInterval)
    (ℓ : ℕ) (prevTbl : List (List TM2)) (n : ℤ) (s : ℕ) (acc0 : List TM2) : ℕ → List TM2 × Bool
  | 0 => (acc0, true)
  | j + 1 =>
      let (acc, ok) := mixFillLeftTM2 S hS_I ΔTM δI δ2I ℓ prevTbl n s acc0 j
      TM2.strictList acc fun acc =>
      let prevVal := acc.headD TM2.zero
      let m := mixSlot ℓ n (s + j)
      let rhs := mixCasEqnLeftTM2 S hS_I ΔTM δI δ2I ℓ prevTbl prevVal n m
      let piv := eqPivotLTM2 S ΔTM ℓ n m
      let okPiv := piv.c0.neZero && (piv.range S hS_I).neZero
      (rhs.neg.div S hS_I piv).strict fun v => (v :: acc, ok && okPiv)

/-- Right sweep of `j` slots starting at right-index `sR` (slots `ℓ + n - sR, …`) of level `n`
for `mixTable` in `TM2`. -/
def mixFillRightTM2 (S : ℕ) (hS_I : SInterval) (ΔTM : TM2) (δI δ2I : SInterval)
    (ℓ : ℕ) (prevTbl : List (List TM2)) (n : ℕ) (sR : ℕ) (acc0 : List TM2) : ℕ → List TM2 × Bool
  | 0 => (acc0, true)
  | j + 1 =>
      let (acc, ok) := mixFillRightTM2 S hS_I ΔTM δI δ2I ℓ prevTbl n sR acc0 j
      TM2.strictList acc fun acc =>
      let prevVal := acc.headD TM2.zero
      let m := mixSlot ℓ (n : ℤ) (ℓ + n - (sR + j))
      let rhs := mixCasEqnRightTM2 S hS_I ΔTM δI δ2I ℓ prevTbl prevVal (n : ℤ) m
      let piv := eqPivotRTM2 S ΔTM ℓ (n : ℤ) m
      let okPiv := piv.c0.neZero && (piv.range S hS_I).neZero
      (rhs.neg.div S hS_I piv).strict fun v => (v :: acc, ok && okPiv)

/-- Two-sided level-`n` sweep (`n ≥ 1`) in `TM2` for `mixTable` (and `tMixTable` levels `≥ 2`). -/
def mixLevelSymTM2 (S : ℕ) (hS_I : SInterval) (ΔTM : TM2) (δI δ2I : SInterval)
    (ℓ : ℕ) (prevTbl : List (List TM2)) (n : ℕ) : List TM2 × Bool :=
  let nL := (ℓ + n) / 2 + 1
  let nR := (ℓ + n + 1) / 2
  let (lAcc, okL) := mixFillLeftTM2 S hS_I ΔTM δI δ2I ℓ prevTbl (n : ℤ) 0 [] nL
  let (rAcc, okR) := mixFillRightTM2 S hS_I ΔTM δI δ2I ℓ prevTbl n 0 [] nR
  (lAcc.reverse ++ rAcc, okL && okR)

/-- Full mixed-block recursion table `mixTable Δ ℓ δ K` in `TM2` (levels `0..K`) together with
automatic `MixPivotsSymNe` flag `ok`. -/
def mixTableTM2 (S : ℕ) (hS_I : SInterval) (ℓ : ℕ) (ΔTM : TM2) (δI δ2I : SInterval) :
    ℕ → List (List TM2) × Bool
  | 0 =>
      let (acc, ok) := mixFillLeftTM2 S hS_I ΔTM δI δ2I ℓ [] 0 1 [TM2.ofInt S 1] ℓ
      ([acc.reverse], ok)
  | n + 1 =>
      let (prevTbl, okPrev) := mixTableTM2 S hS_I ℓ ΔTM δI δ2I n
      TM2.strictTable prevTbl fun prevTbl =>
      let (row, okRow) := mixLevelSymTM2 S hS_I ΔTM δI δ2I ℓ prevTbl (n + 1)
      (prevTbl ++ [row], okPrev && okRow)

/-- **Pole-cancelling `t`-scaled mixed-block recursion (`t = Δ - (ℓ + 1) ∈ (0, h]`, `ℓ ≥ 1`):**
computes `t * mixTable (ℓ + 1 + t) ℓ δ K` in `TM2` with ZERO division by `t` by cancelling the
simple pole `mixPivot = -4 t` at `(n = 1, m = 1 - ℓ)` and `mixPivotRight = +4 t` at
`(n = 1, m = ℓ - 1)` identically against `t`. Returns `(rawRow0, scaledTbl, ok)`. -/
def tMixTableTM2 (S : ℕ) (hS_I : SInterval) (ℓ : ℕ) (δI δ2I : SInterval) :
    ℕ → List TM2 × List (List TM2) × Bool
  | 0 =>
      let ΔTM := TM2.var S (SInterval.ofInt S ((ℓ + 1 : ℕ) : ℤ))
      let tTM := TM2.var S SInterval.zero
      let (raw0, ok0) := mixFillLeftTM2 S hS_I ΔTM δI δ2I ℓ [] 0 1 [TM2.ofInt S 1] ℓ
      TM2.strictList raw0.reverse fun rawRow0 =>
      let scaledRow0 := rawRow0.map (TM2.mul S hS_I tTM)
      (rawRow0, [scaledRow0], ok0)
  | 1 =>
      let ΔTM := TM2.var S (SInterval.ofInt S ((ℓ + 1 : ℕ) : ℤ))
      let tTM := TM2.var S SInterval.zero
      let (rawRow0, prevTbl, ok0) := tMixTableTM2 S hS_I ℓ δI δ2I 0
      TM2.strictList rawRow0 fun rawRow0 =>
      TM2.strictTable prevTbl fun prevTbl =>
      let rawTbl0 := [rawRow0]
      let nL := (ℓ + 1) / 2 + 1
      let nR := (ℓ + 2) / 2
      -- Left slot k = 0 (m = -(ℓ + 1)): non-vanishing pivot
      let mL0 := mixSlot ℓ 1 0
      let rhsL0 := mixCasEqnLeftTM2 S hS_I ΔTM δI δ2I ℓ rawTbl0 TM2.zero 1 mL0
      let pivL0 := eqPivotLTM2 S ΔTM ℓ 1 mL0
      let okL0 := pivL0.c0.neZero && (pivL0.range S hS_I).neZero
      (rhsL0.neg.div S hS_I pivL0).strict fun raw1_0 =>
      (tTM.mul S hS_I raw1_0).strict fun sc1_0 =>
      -- Left slot k = 1 (m = 1 - ℓ): pivot = -4 t cancels t identically!
      let mL1 := mixSlot ℓ 1 1
      let rhsL1 := mixCasEqnLeftTM2 S hS_I ΔTM δI δ2I ℓ rawTbl0 raw1_0 1 mL1
      (rhsL1.divNat 4).strict fun sc1_1 =>
      -- Remaining left slots k = 2..nL-1 on scaled table
      let (lAcc, okLRest) := mixFillLeftTM2 S hS_I ΔTM δI δ2I ℓ prevTbl 1 2 [sc1_1, sc1_0] (nL - 2)
      -- Right slot r = 0 (m = ℓ + 1): non-vanishing pivot
      let mR0 := mixSlot ℓ 1 (ℓ + 1)
      let rhsR0 := mixCasEqnRightTM2 S hS_I ΔTM δI δ2I ℓ rawTbl0 TM2.zero 1 mR0
      let pivR0 := eqPivotRTM2 S ΔTM ℓ 1 mR0
      let okR0 := pivR0.c0.neZero && (pivR0.range S hS_I).neZero
      (rhsR0.neg.div S hS_I pivR0).strict fun raw1_top =>
      (tTM.mul S hS_I raw1_top).strict fun sc1_top =>
      -- Right slot r = 1 (m = ℓ - 1, when nR ≥ 2 i.e. ℓ ≥ 2): pivot = +4 t cancels t identically!
      let (rAcc, okR) :=
        if nR ≤ 1 then ([sc1_top], okR0)
        else
          let mR1 := mixSlot ℓ 1 ℓ
          let rhsR1 := mixCasEqnRightTM2 S hS_I ΔTM δI δ2I ℓ rawTbl0 raw1_top 1 mR1
          (rhsR1.neg.divNat 4).strict fun sc1_r1 =>
          let (rFull, okRRest) := mixFillRightTM2 S hS_I ΔTM δI δ2I ℓ prevTbl 1 2
            [sc1_r1, sc1_top] (nR - 2)
          (rFull, okR0 && okRRest)
      (rawRow0, prevTbl ++ [lAcc.reverse ++ rAcc], ok0 && okL0 && okLRest && okR)
  | n + 2 =>
      let ΔTM := TM2.var S (SInterval.ofInt S ((ℓ + 1 : ℕ) : ℤ))
      let (rawRow0, prevTbl, okPrev) := tMixTableTM2 S hS_I ℓ δI δ2I (n + 1)
      TM2.strictList rawRow0 fun rawRow0 =>
      TM2.strictTable prevTbl fun prevTbl =>
      let (row, okRow) := mixLevelSymTM2 S hS_I ΔTM δI δ2I ℓ prevTbl (n + 2)
      (rawRow0, prevTbl ++ [row], okPrev && okRow)

/-- Memoized `SInterval` list for `rpPref δ 0..K`. -/
def rpPrefListI (S : ℕ) (δI : SInterval) : ℕ → List SInterval
  | 0 => [SInterval.ofInt S 1]
  | 1 => [SInterval.ofInt S 1, δI.smulInt (-4)]
  | k + 2 =>
      SInterval.strictList (rpPrefListI S δI (k + 1)) fun prev =>
      let pk := prev.getD k SInterval.zero
      let pk1 := prev.getD (k + 1) SInterval.zero
      (((pk.smulInt (k : ℤ)).sub ((δI.smulInt 4).mul S pk1)).divNat (k + 2)).strict fun next =>
      prev ++ [next]

theorem rpPrefListI_spec {S : ℕ} (hS : 0 < S) {δI : SInterval} {δ : ℝ} (hδ : δI.Mem S δ) :
    ∀ K : ℕ, (rpPrefListI S δI K).length = K + 1 ∧
      ∀ k ≤ K, ((rpPrefListI S δI K).getD k SInterval.zero).Mem S (rpPref δ k) := by
  intro K
  induction K with
  | zero =>
    refine ⟨rfl, fun k hk => ?_⟩
    obtain rfl : k = 0 := by omega
    simpa [rpPrefListI, rpPref] using SInterval.mem_ofInt hS 1
  | succ n ih =>
    obtain ⟨hlen, hprev⟩ := ih
    match n with
    | 0 =>
      refine ⟨rfl, fun k hk => ?_⟩
      match k with
      | 0 => simpa [rpPrefListI, rpPref] using SInterval.mem_ofInt hS 1
      | 1 => simpa [rpPrefListI, rpPref] using SInterval.mem_smulInt (-4) hδ
    | k + 1 =>
      have hrp : rpPrefListI S δI (k + 2) = rpPrefListI S δI (k + 1) ++
          [((((rpPrefListI S δI (k + 1)).getD k SInterval.zero).smulInt (k : ℤ)).sub
            ((δI.smulInt 4).mul S
              ((rpPrefListI S δI (k + 1)).getD (k + 1) SInterval.zero))).divNat (k + 2)] := by
        simp [rpPrefListI]
      refine ⟨by simp [hrp, hlen], fun j hj => ?_⟩
      by_cases hjk : j ≤ k + 1
      · have hlt : j < (rpPrefListI S δI (k + 1)).length := by omega
        rw [hrp]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
        simpa [List.getD_eq_getElem?_getD] using hprev j hjk
      · obtain rfl : j = k + 2 := by omega
        rw [hrp]
        simp only [List.getD_eq_getElem?_getD,
          List.getElem?_append_right (by omega : (rpPrefListI S δI (k + 1)).length ≤ k + 2),
          hlen, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
        have h1 := hprev k (by omega)
        have h2 := hprev (k + 1) le_rfl
        have hd := SInterval.mem_divNat hS
          (SInterval.mem_sub (SInterval.mem_smulInt (k : ℤ) h1)
            (SInterval.mem_mul hS (SInterval.mem_smulInt 4 hδ) h2)) (by omega : 0 < k + 2)
        have hval : (((k : ℤ) : ℝ) * rpPref δ k - ((4 : ℤ) : ℝ) * δ * rpPref δ (k + 1)) /
            ((k + 2 : ℕ) : ℝ) = rpPref δ (k + 2) := by
          symm; rw [rpPref]; push_cast; ring
        rw [← hval]; exact hd

/-- `TM2` reflection of `mixLevelSum Δ ℓ δ n` (or `t * mixLevelSum` for `tMixTableTM2`). -/
def mixLevelSumTM2 (tbl : List (List TM2)) (ℓ n : ℕ) : TM2 :=
  let row := tbl.getD n []
  TM2.sumRange (ℓ + n + 1) fun k => row.getD k TM2.zero

/-- `TM2` reflection of `mixRpCoeff Δ ℓ δ k` (or `t * mixRpCoeff` for `tMixTableTM2`). -/
def mixRpCoeffTM2 (S : ℕ) (pref : List SInterval) (tbl : List (List TM2)) (ℓ k : ℕ) : TM2 :=
  TM2.sumRange (k + 1) fun i =>
    (mixLevelSumTM2 tbl ℓ i).smulI S (pref.getD (k - i) SInterval.zero)

private theorem mixFillLeft_other_level (Δ : ℝ) (ℓ : ℕ) (δ : ℝ) (T : ℤ → ℤ → ℝ) (n : ℤ) (j : ℕ)
    {n' m' : ℤ} (hn : n' ≠ n) : mixFillLeft Δ ℓ δ T n j n' m' = T n' m' := by
  induction j with
  | zero => rfl
  | succ j ih => simp [mixFillLeft, mixStep, hn, ih]

private theorem mixFillRight_other_level (Δ : ℝ) (ℓ : ℕ) (δ : ℝ) (T : ℤ → ℤ → ℝ) (n : ℤ) (j : ℕ)
    {n' m' : ℤ} (hn : n' ≠ n) : mixFillRight Δ ℓ δ T n j n' m' = T n' m' := by
  induction j with
  | zero => rfl
  | succ j ih => simp [mixFillRight, mixStepRight, hn, ih]

private theorem mixFillLeft_same_level_spec (Δ : ℝ) (ℓ : ℕ) (δ : ℝ) (T : ℤ → ℤ → ℝ) (n : ℤ)
    (j : ℕ) : ∀ m', (∀ r < j, m' ≠ mixSlot ℓ n r) → mixFillLeft Δ ℓ δ T n j n m' = T n m' := by
  induction j with
  | zero => intro m' _; rfl
  | succ j ih =>
    intro m' hm'
    have hne : m' ≠ mixSlot ℓ n j := hm' j (Nat.lt_succ_self j)
    simp only [mixFillLeft, mixStep, true_and, hne, ↓reduceIte]
    exact ih m' fun r hr => hm' r (Nat.lt_succ_of_lt hr)

private theorem mixFillRight_same_level_spec (Δ : ℝ) (ℓ : ℕ) (δ : ℝ) (T : ℤ → ℤ → ℝ) (n : ℤ)
    (j : ℕ) : ∀ m', (∀ r < j, m' ≠ mixSlot ℓ n (ℓ + n.toNat - r)) →
      mixFillRight Δ ℓ δ T n j n m' = T n m' := by
  induction j with
  | zero => intro m' _; rfl
  | succ j ih =>
    intro m' hm'
    have hne : m' ≠ mixSlot ℓ n (ℓ + n.toNat - j) := hm' j (Nat.lt_succ_self j)
    simp only [mixFillRight, mixStepRight, true_and, hne, ↓reduceIte]
    exact ih m' fun r hr => hm' r (Nat.lt_succ_of_lt hr)

private theorem mixTable_zero_outside (Δ : ℝ) (ℓ : ℕ) (δ : ℝ) :
    ∀ K : ℕ, ∀ n' m' : ℤ,
      (n' < 0 ∨ (K : ℤ) < n' ∨ m' < -((ℓ : ℤ) + n') ∨ (ℓ : ℤ) + n' < m' ∨
        (n' + m' + (ℓ : ℤ)) % 2 ≠ 0) →
      mixTable Δ ℓ δ K n' m' = 0 := by
  intro K
  induction K with
  | zero =>
    intro n' m' hout
    by_cases hn0 : n' = 0
    · subst hn0
      rw [mixTable, mixFillLeft_same_level_spec _ _ _ _ _ _ _ (fun r hr heq => by
        rcases hout with h | h | h | h | h <;> (try simp only [heq, mixSlot] at h) <;> omega)]
    · rw [mixTable, mixFillLeft_other_level _ _ _ _ _ _ hn0]
  | succ K ih =>
    intro n' m' hout
    by_cases hnn : n' = ((K + 1 : ℕ) : ℤ)
    · subst hnn
      rw [mixTable, mixFillSym,
        mixFillRight_same_level_spec _ _ _ _ _ _ _ (fun r hr heq => by
          rcases hout with h | h | h | h | h <;> (try simp only [heq, mixSlot] at h) <;> omega),
        mixFillLeft_same_level_spec _ _ _ _ _ _ _ (fun r hr heq => by
          rcases hout with h | h | h | h | h <;> (try simp only [heq, mixSlot] at h) <;> omega)]
      exact ih _ _ (Or.inr (Or.inl (by omega)))
    · rw [mixTable, mixFillSym, mixFillRight_other_level _ _ _ _ _ _ hnn,
        mixFillLeft_other_level _ _ _ _ _ _ hnn]
      rcases hout with h | h | h | h | h
      · exact ih n' m' (Or.inl h)
      · exact ih n' m' (Or.inr (Or.inl (by omega)))
      · exact ih n' m' (Or.inr (Or.inr (Or.inl h)))
      · exact ih n' m' (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact ih n' m' (Or.inr (Or.inr (Or.inr (Or.inr h))))

private theorem mixTable_stable (Δ : ℝ) (ℓ : ℕ) (δ : ℝ) (p q : ℕ) (hpq : p ≤ q) (n' m' : ℤ)
    (hn : n' ≤ (p : ℤ)) : mixTable Δ ℓ δ q n' m' = mixTable Δ ℓ δ p n' m' := by
  induction q with
  | zero =>
    obtain rfl : p = 0 := by omega
    rfl
  | succ q ih =>
    rcases Nat.eq_or_lt_of_le hpq with rfl | hlt
    · rfl
    · have hne : n' ≠ ((q + 1 : ℕ) : ℤ) := by omega
      rw [mixTable, mixFillSym, mixFillRight_other_level _ _ _ _ _ _ hne,
        mixFillLeft_other_level _ _ _ _ _ _ hne, ih (by omega)]

/-- The 30 lower-level (`n' ≤ N - 2`) terms of `mixCasEqn Δ ℓ δ a N M`. -/
private noncomputable def mixCasEqnLowerR (Δ : ℝ) (ℓ : ℕ) (δ : ℝ) (a : ℤ → ℤ → ℝ)
    (N M : ℤ) : ℝ :=
  mixTerm Δ ℓ δ a (N - 2) (M + 2) 2 4 0 16 8 4 +
  mixTerm Δ ℓ δ a (N - 3) (M + 3) (-2) (-4) 0 16 (-8) 4 +
  mixTerm Δ ℓ δ a (N - 4) (M + 4) (-2) 0 0 0 (-8) 4 +
  mixTerm Δ ℓ δ a (N - 2) M 0 0 16 (-16) 4 (-4) +
  mixTerm Δ ℓ δ a (N - 3) (M + 1) 2 12 16 0 8 4 +
  mixTerm Δ ℓ δ a (N - 4) (M + 2) (-2) (-12) (-16) 0 (-8) 4 +
  mixTerm Δ ℓ δ a (N - 5) (M + 3) 0 0 (-16) (-16) (-4) (-4) +
  mixTerm Δ ℓ δ a (N - 6) (M + 4) 2 0 0 0 4 (-8) +
  mixTerm Δ ℓ δ a (N - 2) (M - 2) (-2) (-4) (-16) 0 (-4) (-8) +
  mixTerm Δ ℓ δ a (N - 3) (M - 1) (-2) (-12) 0 (-16) (-4) (-8) +
  mixTerm Δ ℓ δ a (N - 4) M 0 0 16 (-16) 0 0 +
  mixTerm Δ ℓ δ a (N - 5) (M + 1) 0 0 (-16) (-16) 0 0 +
  mixTerm Δ ℓ δ a (N - 6) (M + 2) 2 12 0 (-16) 4 (-8) +
  mixTerm Δ ℓ δ a (N - 7) (M + 3) 2 4 16 0 4 (-8) +
  mixTerm Δ ℓ δ a (N - 3) (M - 3) 2 4 (-16) 0 (-4) 8 +
  mixTerm Δ ℓ δ a (N - 4) (M - 2) 2 12 0 16 (-4) 8 +
  mixTerm Δ ℓ δ a (N - 5) (M - 1) 0 0 16 16 0 0 +
  mixTerm Δ ℓ δ a (N - 6) M 0 0 (-16) 16 0 0 +
  mixTerm Δ ℓ δ a (N - 7) (M + 1) (-2) (-12) 0 16 4 8 +
  mixTerm Δ ℓ δ a (N - 8) (M + 2) (-2) (-4) 16 0 4 8 +
  mixTerm Δ ℓ δ a (N - 4) (M - 4) 2 0 0 0 (-4) 8 +
  mixTerm Δ ℓ δ a (N - 5) (M - 3) 0 0 16 16 4 4 +
  mixTerm Δ ℓ δ a (N - 6) (M - 2) (-2) (-12) 16 0 8 (-4) +
  mixTerm Δ ℓ δ a (N - 7) (M - 1) 2 12 (-16) 0 (-8) (-4) +
  mixTerm Δ ℓ δ a (N - 8) M 0 0 (-16) 16 (-4) 4 +
  mixTerm Δ ℓ δ a (N - 9) (M + 1) (-2) 0 0 0 4 8 +
  mixTerm Δ ℓ δ a (N - 6) (M - 4) (-2) 0 0 0 8 (-4) +
  mixTerm Δ ℓ δ a (N - 7) (M - 3) (-2) (-4) 0 (-16) 8 (-4) +
  mixTerm Δ ℓ δ a (N - 8) (M - 2) 2 4 0 (-16) (-8) (-4) +
  mixTerm Δ ℓ δ a (N - 9) (M - 1) 2 0 0 0 (-8) (-4)

private theorem mixCasEqn_split_lower (Δ : ℝ) (ℓ : ℕ) (δ : ℝ) (a : ℤ → ℤ → ℝ) (N M : ℤ) :
    mixCasEqn Δ ℓ δ a N M =
      mixTerm Δ ℓ δ a (N - 1) (M + 1) 2 0 0 0 8 4 +
      mixTerm Δ ℓ δ a (N - 1) (M - 1) (-2) 0 0 0 (-4) (-8) +
      mixCasEqnLowerR Δ ℓ δ a N M := by
  unfold mixCasEqn mixCasEqnLowerR; ring

private theorem mixCasEqnLowerTM2_mem {S : ℕ} (hS : 0 < S) {hS_I : SInterval} {h : ℝ}
    (hh : hS_I.Mem S h) {ΔTM : TM2} {ΔR : ℝ → ℝ} {δI δ2I : SInterval} {δ : ℝ}
    (hΔ : ΔTM.Mem S h ΔR) (hδ : δI.Mem S δ) (hδ2 : δ2I.Mem S (δ ^ 2)) (ℓ : ℕ)
    {prevTbl : List (List TM2)} {TR : ℝ → ℤ → ℤ → ℝ} {N : ℤ}
    (hget : ∀ n' m' : ℤ, n' ≤ N - 2 →
      match mixTblGet prevTbl ℓ n' m' with
      | none => ∀ t, TR t n' m' = 0
      | some v => v.Mem S h (fun t => TR t n' m')) (M : ℤ) :
    (mixCasEqnLowerTM2 S hS_I ΔTM δI δ2I ℓ prevTbl N M).Mem S h
      (fun t => mixCasEqnLowerR (ΔR t) ℓ δ (TR t) N M) := by
  have hmt : ∀ dn dm e α bh gh ph qh, 2 ≤ dn →
      (mixTermOptTM2 S hS_I ΔTM δI δ2I ℓ (N - dn) (M + dm) e α bh gh ph qh
        (mixTblGet prevTbl ℓ (N - dn) (M + dm))).Mem S h
        (fun t => mixTerm (ΔR t) ℓ δ (TR t) (N - dn) (M + dm) (e : ℝ) (α : ℝ)
          ((2 * bh : ℤ) : ℝ) ((2 * gh : ℤ) : ℝ) ((2 * ph : ℤ) : ℝ) ((2 * qh : ℤ) : ℝ)) := by
    intro dn dm e α bh gh ph qh hdn
    have hg := hget (N - dn) (M + dm) (by omega)
    unfold mixTermOptTM2
    cases hq : mixTblGet prevTbl ℓ (N - dn) (M + dm) with
    | none =>
      rw [hq] at hg
      have hz : (fun t => mixTerm (ΔR t) ℓ δ (TR t) (N - dn) (M + dm) (e : ℝ) (α : ℝ)
          ((2 * bh : ℤ) : ℝ) ((2 * gh : ℤ) : ℝ) ((2 * ph : ℤ) : ℝ) ((2 * qh : ℤ) : ℝ)) =
          fun _ => 0 := by ext t; simp [mixTerm, hg t]
      rw [hz]; exact TM2.mem_zero S h
    | some v =>
      rw [hq] at hg
      exact mixTermAffineTM2_mem hS hh hΔ hδ hδ2 ℓ (N - dn) (M + dm) e α bh gh ph qh hg
  have hg1 := TM2.mem_add
    (TM2.mem_add
      (TM2.mem_add (hmt 2 2 2 4 0 8 4 2 (by omega)) (hmt 3 3 (-2) (-4) 0 8 (-4) 2 (by omega)))
      (TM2.mem_add (hmt 4 4 (-2) 0 0 0 (-4) 2 (by omega)) (hmt 2 0 0 0 8 (-8) 2 (-2) (by omega))))
    (TM2.mem_add
      (TM2.mem_add (hmt 3 1 2 12 8 0 4 2 (by omega)) (hmt 4 2 (-2) (-12) (-8) 0 (-4) 2 (by omega)))
      (TM2.mem_add (hmt 5 3 0 0 (-8) (-8) (-2) (-2) (by omega))
        (hmt 6 4 2 0 0 0 2 (-4) (by omega))))
  have hg2 := TM2.mem_add
    (TM2.mem_add
      (TM2.mem_add (hmt 2 (-2) (-2) (-4) (-8) 0 (-2) (-4) (by omega))
        (hmt 3 (-1) (-2) (-12) 0 (-8) (-2) (-4) (by omega)))
      (TM2.mem_add (hmt 4 0 0 0 8 (-8) 0 0 (by omega)) (hmt 5 1 0 0 (-8) (-8) 0 0 (by omega))))
    (TM2.mem_add
      (TM2.mem_add (hmt 6 2 2 12 0 (-8) 2 (-4) (by omega)) (hmt 7 3 2 4 8 0 2 (-4) (by omega)))
      (TM2.mem_add (hmt 3 (-3) 2 4 (-8) 0 (-2) 4 (by omega))
        (hmt 4 (-2) 2 12 0 8 (-2) 4 (by omega))))
  have hg3 := TM2.mem_add
    (TM2.mem_add
      (TM2.mem_add (hmt 5 (-1) 0 0 8 8 0 0 (by omega)) (hmt 6 0 0 0 (-8) 8 0 0 (by omega)))
      (TM2.mem_add (hmt 7 1 (-2) (-12) 0 8 2 4 (by omega)) (hmt 8 2 (-2) (-4) 8 0 2 4 (by omega))))
    (TM2.mem_add
      (TM2.mem_add (hmt 4 (-4) 2 0 0 0 (-2) 4 (by omega)) (hmt 5 (-3) 0 0 8 8 2 2 (by omega)))
      (TM2.mem_add (hmt 6 (-2) (-2) (-12) 8 0 4 (-2) (by omega))
        (hmt 7 (-1) 2 12 (-8) 0 (-4) (-2) (by omega))))
  have hg4 := TM2.mem_add
    (TM2.mem_add
      (TM2.mem_add (hmt 8 0 0 0 (-8) 8 (-2) 2 (by omega)) (hmt 9 1 (-2) 0 0 0 2 4 (by omega)))
      (TM2.mem_add (hmt 6 (-4) (-2) 0 0 0 4 (-2) (by omega))
        (hmt 7 (-3) (-2) (-4) 0 (-8) 4 (-2) (by omega))))
    (TM2.mem_add (hmt 8 (-2) 2 4 0 (-8) (-4) (-2) (by omega))
      (hmt 9 (-1) 2 0 0 0 (-4) (-2) (by omega)))
  have hall := TM2.mem_add (TM2.mem_add hg1 hg2) (TM2.mem_add hg3 hg4)
  unfold mixCasEqnLowerTM2; dsimp only
  refine hall.congr fun t => ?_
  unfold mixCasEqnLowerR; simp only [sub_eq_add_neg, add_zero]
  norm_num; simp only [add_assoc]

/-- Fill `j` left slots `s, …, s + j - 1` of level `n` starting from table `T`. -/
noncomputable def mixFillLeftFrom (Δ : ℝ) (ℓ : ℕ) (δ : ℝ) (T : ℤ → ℤ → ℝ) (n : ℤ)
    (s : ℕ) : ℕ → ℤ → ℤ → ℝ
  | 0 => T
  | j + 1 => mixStep Δ ℓ δ (mixFillLeftFrom Δ ℓ δ T n s j) n (s + j)

/-- Fill `j` right slots `sR, …, sR + j - 1` (from top `ℓ + n`) of level `n` starting from `T`. -/
noncomputable def mixFillRightFrom (Δ : ℝ) (ℓ : ℕ) (δ : ℝ) (T : ℤ → ℤ → ℝ) (n : ℤ)
    (sR : ℕ) : ℕ → ℤ → ℤ → ℝ
  | 0 => T
  | j + 1 => mixStepRight Δ ℓ δ (mixFillRightFrom Δ ℓ δ T n sR j) n (ℓ + n.toNat - (sR + j))

private theorem mixFillLeftFrom_eq_mixFillLeft (Δ : ℝ) (ℓ : ℕ) (δ : ℝ) (T : ℤ → ℤ → ℝ) (n : ℤ)
    (s j : ℕ) :
    mixFillLeftFrom Δ ℓ δ (mixFillLeft Δ ℓ δ T n s) n s j = mixFillLeft Δ ℓ δ T n (s + j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [show s + (j + 1) = (s + j) + 1 by omega]
    simp [mixFillLeftFrom, mixFillLeft, ih]

private theorem mixFillRightFrom_eq_mixFillRight (Δ : ℝ) (ℓ : ℕ) (δ : ℝ) (T : ℤ → ℤ → ℝ) (n : ℤ)
    (sR j : ℕ) :
    mixFillRightFrom Δ ℓ δ (mixFillRight Δ ℓ δ T n sR) n sR j =
      mixFillRight Δ ℓ δ T n (sR + j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [show sR + (j + 1) = (sR + j) + 1 by omega]
    simp [mixFillRightFrom, mixFillRight, ih]

private theorem mixFillLeftFrom_zero (Δ : ℝ) (ℓ : ℕ) (δ : ℝ) (T : ℤ → ℤ → ℝ) (n : ℤ) (j : ℕ) :
    mixFillLeftFrom Δ ℓ δ T n 0 j = mixFillLeft Δ ℓ δ T n j := by
  have h := mixFillLeftFrom_eq_mixFillLeft Δ ℓ δ T n 0 j
  simpa [mixFillLeft] using h

private theorem mixFillRightFrom_zero (Δ : ℝ) (ℓ : ℕ) (δ : ℝ) (T : ℤ → ℤ → ℝ) (n : ℤ) (j : ℕ) :
    mixFillRightFrom Δ ℓ δ T n 0 j = mixFillRight Δ ℓ δ T n j := by
  have h := mixFillRightFrom_eq_mixFillRight Δ ℓ δ T n 0 j
  simpa [mixFillRight] using h

private theorem mixFillLeftFrom_other_level (Δ : ℝ) (ℓ : ℕ) (δ : ℝ) (T : ℤ → ℤ → ℝ) (n : ℤ)
    (s j : ℕ) {n' m' : ℤ} (hn : n' ≠ n) : mixFillLeftFrom Δ ℓ δ T n s j n' m' = T n' m' := by
  induction j with
  | zero => rfl
  | succ j ih => simp [mixFillLeftFrom, mixStep, hn, ih]

private theorem mixFillRightFrom_other_level (Δ : ℝ) (ℓ : ℕ) (δ : ℝ) (T : ℤ → ℤ → ℝ) (n : ℤ)
    (sR j : ℕ) {n' m' : ℤ} (hn : n' ≠ n) : mixFillRightFrom Δ ℓ δ T n sR j n' m' = T n' m' := by
  induction j with
  | zero => rfl
  | succ j ih => simp [mixFillRightFrom, mixStepRight, hn, ih]

private theorem mixFillLeftFrom_same_level_spec (Δ : ℝ) (ℓ : ℕ) (δ : ℝ) (T : ℤ → ℤ → ℝ) (n : ℤ)
    (s j : ℕ) : ∀ m', (∀ r < j, m' ≠ mixSlot ℓ n (s + r)) →
      mixFillLeftFrom Δ ℓ δ T n s j n m' = T n m' := by
  induction j with
  | zero => intro m' _; rfl
  | succ j ih =>
    intro m' hm'
    have hne : m' ≠ mixSlot ℓ n (s + j) := hm' j (Nat.lt_succ_self j)
    simp only [mixFillLeftFrom, mixStep, true_and, hne, ↓reduceIte]
    exact ih m' fun r hr => hm' r (Nat.lt_succ_of_lt hr)

private theorem mixFillRightFrom_same_level_spec (Δ : ℝ) (ℓ : ℕ) (δ : ℝ) (T : ℤ → ℤ → ℝ) (n : ℤ)
    (sR j : ℕ) : ∀ m', (∀ r < j, m' ≠ mixSlot ℓ n (ℓ + n.toNat - (sR + r))) →
      mixFillRightFrom Δ ℓ δ T n sR j n m' = T n m' := by
  induction j with
  | zero => intro m' _; rfl
  | succ j ih =>
    intro m' hm'
    have hne : m' ≠ mixSlot ℓ n (ℓ + n.toNat - (sR + j)) := hm' j (Nat.lt_succ_self j)
    simp only [mixFillRightFrom, mixStepRight, true_and, hne, ↓reduceIte]
    exact ih m' fun r hr => hm' r (Nat.lt_succ_of_lt hr)

private theorem mixStep_const_mul (Δ : ℝ) (ℓ : ℕ) (δ c : ℝ) (T : ℤ → ℤ → ℝ) (n : ℤ) (k : ℕ)
    (hnk : ¬ (n = 0 ∧ k = 0)) :
    mixStep Δ ℓ δ (fun n' m' => c * T n' m') n k = fun n' m' => c * mixStep Δ ℓ δ T n k n' m' := by
  ext n' m'
  unfold mixStep
  split_ifs
  · simp only [mixCasEqn_const_mul]; ring
  · rfl

private theorem mixStepRight_const_mul (Δ : ℝ) (ℓ : ℕ) (δ c : ℝ) (T : ℤ → ℤ → ℝ) (n : ℤ) (k : ℕ) :
    mixStepRight Δ ℓ δ (fun n' m' => c * T n' m') n k =
      fun n' m' => c * mixStepRight Δ ℓ δ T n k n' m' := by
  ext n' m'
  unfold mixStepRight
  split_ifs
  · simp only [mixCasEqn_const_mul]; ring
  · rfl

private theorem mixFillLeftFrom_const_mul (Δ : ℝ) (ℓ : ℕ) (δ c : ℝ) (T : ℤ → ℤ → ℝ) (n : ℤ)
    (s j : ℕ) (hns : ∀ r, ¬ (n = 0 ∧ s + r = 0)) :
    mixFillLeftFrom Δ ℓ δ (fun n' m' => c * T n' m') n s j =
      fun n' m' => c * mixFillLeftFrom Δ ℓ δ T n s j n' m' := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [mixFillLeftFrom, ih]
    exact mixStep_const_mul Δ ℓ δ c _ n (s + j) (hns j)

private theorem mixFillRightFrom_const_mul (Δ : ℝ) (ℓ : ℕ) (δ c : ℝ) (T : ℤ → ℤ → ℝ) (n : ℤ)
    (sR j : ℕ) :
    mixFillRightFrom Δ ℓ δ (fun n' m' => c * T n' m') n sR j =
      fun n' m' => c * mixFillRightFrom Δ ℓ δ T n sR j n' m' := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [mixFillRightFrom, ih]
    exact mixStepRight_const_mul Δ ℓ δ c _ n (ℓ + n.toNat - (sR + j))

private theorem mixFillSym_const_mul (Δ : ℝ) (ℓ : ℕ) (δ c : ℝ) (T : ℤ → ℤ → ℝ) (n : ℤ)
    (hn : n ≠ 0) :
    mixFillSym Δ ℓ δ (fun n' m' => c * T n' m') n =
      fun n' m' => c * mixFillSym Δ ℓ δ T n n' m' := by
  unfold mixFillSym
  rw [← mixFillLeftFrom_zero, mixFillLeftFrom_const_mul _ _ _ _ _ _ _ _ (fun _ h => hn h.1),
    mixFillLeftFrom_zero, ← mixFillRightFrom_zero, mixFillRightFrom_const_mul,
    mixFillRightFrom_zero]

private theorem mixFillLeftTM2_from_spec {S : ℕ} (hS : 0 < S) {hS_I : SInterval} {h : ℝ}
    (hh : hS_I.Mem S h) {ΔTM : TM2} {ΔR : ℝ → ℝ} {δI δ2I : SInterval} {δ : ℝ}
    (hΔ : ΔTM.Mem S h ΔR) (hδ : δI.Mem S δ) (hδ2 : δ2I.Mem S (δ ^ 2)) (ℓ : ℕ)
    {prevTbl : List (List TM2)} {T0 : ℝ → ℤ → ℤ → ℝ} (n : ℤ) (s : ℕ) (acc0 : List TM2)
    (hlen0 : acc0.length = s)
    (hget : ∀ n' m' : ℤ, n' < n →
      match mixTblGet prevTbl ℓ n' m' with
      | none => ∀ t, T0 t n' m' = 0
      | some v => v.Mem S h (fun t => T0 t n' m'))
    (hacc0 : ∀ k < s, (acc0.reverse.getD k TM2.zero).Mem S h (fun t => T0 t n (mixSlot ℓ n k)))
    (hzero0 : ∀ m', (∀ k < s, m' ≠ mixSlot ℓ n k) → ∀ t, T0 t n m' = 0)
    (hns : ∀ j, ¬ (n = 0 ∧ s + j = 0)) :
    ∀ j : ℕ,
      let res := mixFillLeftTM2 S hS_I ΔTM δI δ2I ℓ prevTbl n s acc0 j
      res.1.length = s + j ∧
      (res.2 = true →
        (∀ k < s + j, (res.1.reverse.getD k TM2.zero).Mem S h
          (fun t => mixFillLeftFrom (ΔR t) ℓ δ (T0 t) n s j n (mixSlot ℓ n k))) ∧
        (∀ r < j, ∀ t, 0 ≤ t → t ≤ h → mixPivot (ΔR t) ℓ n (mixSlot ℓ n (s + r)) ≠ 0)) := by
  intro j
  induction j with
  | zero =>
    refine ⟨by simpa [mixFillLeftTM2] using hlen0, fun _ => ⟨fun k hk => ?_, fun r hr => by omega⟩⟩
    simpa [mixFillLeftTM2, mixFillLeftFrom] using hacc0 k hk
  | succ j ih =>
    obtain ⟨hlen, hok⟩ := ih
    dsimp only [mixFillLeftTM2]
    simp only [TM2.strictList_eq, TM2.strict_eq]
    set prev := mixFillLeftTM2 S hS_I ΔTM δI δ2I ℓ prevTbl n s acc0 j
    refine ⟨by simp [hlen]; omega, fun htrue => ?_⟩
    simp only [Bool.and_eq_true] at htrue
    obtain ⟨hmemPrev, hpivPrev⟩ := hok htrue.1
    set m : ℤ := mixSlot ℓ n (s + j)
    have hzero_cur : ∀ t m', (∀ k < s + j, m' ≠ mixSlot ℓ n k) →
        mixFillLeftFrom (ΔR t) ℓ δ (T0 t) n s j n m' = 0 := by
      intro t m' hm'
      rw [mixFillLeftFrom_same_level_spec _ _ _ _ _ _ _ _ (fun r hr => hm' (s + r) (by omega))]
      exact hzero0 m' (fun k hk => hm' k (by omega)) t
    have hprevVal : (prev.1.headD TM2.zero).Mem S h
        (fun t => mixFillLeftFrom (ΔR t) ℓ δ (T0 t) n s j n (m - 2)) := by
      cases hsj : s + j with
      | zero =>
        have hlen0' : prev.1.length = 0 := by omega
        have hnil : prev.1 = [] := List.eq_nil_of_length_eq_zero hlen0'
        rw [hnil]; simp only [List.headD_nil]
        have hz : ∀ t, mixFillLeftFrom (ΔR t) ℓ δ (T0 t) n s j n (m - 2) = 0 := fun t =>
          hzero_cur t (m - 2) (fun k hk => by omega)
        simp_rw [hz]; exact TM2.mem_zero S h
      | succ k0 =>
        have hlast : prev.1.headD TM2.zero = prev.1.reverse.getD k0 TM2.zero := by
          cases hl : prev.1 with
          | nil => simp [hl] at hlen; omega
          | cons hd tl =>
            have hlen_tl : tl.length = k0 := by simp [hl] at hlen; omega
            simp only [List.headD_cons, List.reverse_cons, List.getD_eq_getElem?_getD]
            rw [List.getElem?_append_right (by simp [hlen_tl]), List.length_reverse, hlen_tl,
              Nat.sub_self]
            rfl
        rw [hlast]
        have hm2 : m - 2 = mixSlot ℓ n k0 := by simp only [m, mixSlot]; omega
        rw [hm2]; exact hmemPrev k0 (by omega)
    have hgetCur : ∀ n' m' : ℤ, n' ≤ (n + 1) - 2 →
        match mixTblGet prevTbl ℓ n' m' with
        | none => ∀ t, mixFillLeftFrom (ΔR t) ℓ δ (T0 t) n s j n' m' = 0
        | some v => v.Mem S h (fun t => mixFillLeftFrom (ΔR t) ℓ δ (T0 t) n s j n' m') := by
      intro n' m' hn'
      have hne : n' ≠ n := by omega
      have hg := hget n' m' (by omega)
      cases hq : mixTblGet prevTbl ℓ n' m' with
      | none =>
        rw [hq] at hg; intro t
        rw [mixFillLeftFrom_other_level _ _ _ _ _ _ _ hne]; exact hg t
      | some v =>
        rw [hq] at hg
        have hfn : (fun t => mixFillLeftFrom (ΔR t) ℓ δ (T0 t) n s j n' m') =
            fun t => T0 t n' m' :=
          funext fun t => mixFillLeftFrom_other_level _ _ _ _ _ _ _ hne
        rw [hfn]; exact hg
    have hlow := mixCasEqnLowerTM2_mem hS hh hΔ hδ hδ2 ℓ (N := n + 1) hgetCur (m - 1)
    have ht5 := mixTermAffineTM2_mem hS hh hΔ hδ hδ2 ℓ n (m - 2) (-2) 0 0 0 (-2) (-4) hprevVal
    have hrhs : (mixCasEqnLeftTM2 S hS_I ΔTM δI δ2I ℓ prevTbl (prev.1.headD TM2.zero) n m).Mem S h
        (fun t => mixCasEqn (ΔR t) ℓ δ (mixFillLeftFrom (ΔR t) ℓ δ (T0 t) n s j)
          (n + 1) (m - 1)) := by
      refine (TM2.mem_add ht5 hlow).congr fun t => ?_
      rw [mixCasEqn_split_lower]
      have i1 : n + 1 - 1 = n := by omega
      have i2 : m - 1 + 1 = m := by omega
      have i3 : m - 1 - 1 = m - 2 := by omega
      rw [i1, i2, i3]
      have hTm0 : mixFillLeftFrom (ΔR t) ℓ δ (T0 t) n s j n m = 0 :=
        hzero_cur t m (fun k hk => by simp only [m, mixSlot]; omega)
      have ht1 : mixTerm (ΔR t) ℓ δ (mixFillLeftFrom (ΔR t) ℓ δ (T0 t) n s j)
          n m 2 0 0 0 8 4 = 0 := by simp [mixTerm, hTm0]
      rw [ht1, zero_add]; norm_num
    have hpiv : (eqPivotLTM2 S ΔTM ℓ n m).Mem S h (fun t => mixPivot (ΔR t) ℓ n m) :=
      eqPivotLTM2_mem hS hΔ ℓ n m
    have hval := TM2.mem_div hS hh (TM2.mem_neg hrhs) hpiv htrue.2.1 htrue.2.2
    refine ⟨fun k hk => ?_, fun r hr t ht0 ht1 => ?_⟩
    · simp only [List.reverse_cons, List.getD_eq_getElem?_getD]
      by_cases hkl : k < s + j
      · rw [List.getElem?_append_left (by simp [hlen, hkl])]
        have hne : mixSlot ℓ n k ≠ m := by simp only [m, mixSlot]; omega
        have hfn : (fun t => mixFillLeftFrom (ΔR t) ℓ δ (T0 t) n s (j + 1) n (mixSlot ℓ n k)) =
            fun t => mixFillLeftFrom (ΔR t) ℓ δ (T0 t) n s j n (mixSlot ℓ n k) := by
          ext t; simp [mixFillLeftFrom, mixStep, m, hne]
        rw [hfn]
        simpa [List.getD_eq_getElem?_getD] using hmemPrev k hkl
      · obtain rfl : k = s + j := by omega
        rw [List.getElem?_append_right (by simp [hlen]), List.length_reverse, hlen, Nat.sub_self,
          List.getElem?_cons_zero, Option.getD_some]
        have hfn : (fun t => mixFillLeftFrom (ΔR t) ℓ δ (T0 t) n s (j + 1) n
              (mixSlot ℓ n (s + j))) =
            fun t => -mixCasEqn (ΔR t) ℓ δ (mixFillLeftFrom (ΔR t) ℓ δ (T0 t) n s j)
              (n + 1) (m - 1) / mixPivot (ΔR t) ℓ n m := by
          ext t
          have hnsj : ¬ (n = 0 ∧ s + j = 0) := hns j
          simp only [mixFillLeftFrom, mixStep, m, and_self, ↓reduceIte, hnsj]
        rw [hfn]; exact hval
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hr' | rfl
      · exact hpivPrev r hr' t ht0 ht1
      · exact SInterval.ne_zero_of_neZero hS (TM2.mem_range hS hh hpiv ht0 ht1) htrue.2.2

private theorem mixFillRightTM2_from_spec {S : ℕ} (hS : 0 < S) {hS_I : SInterval} {h : ℝ}
    (hh : hS_I.Mem S h) {ΔTM : TM2} {ΔR : ℝ → ℝ} {δI δ2I : SInterval} {δ : ℝ}
    (hΔ : ΔTM.Mem S h ΔR) (hδ : δI.Mem S δ) (hδ2 : δ2I.Mem S (δ ^ 2)) (ℓ : ℕ)
    {prevTbl : List (List TM2)} {T0 : ℝ → ℤ → ℤ → ℝ} (n : ℕ) (sR : ℕ) (acc0 : List TM2)
    (hlen0 : acc0.length = sR)
    (hget : ∀ n' m' : ℤ, n' < (n : ℤ) →
      match mixTblGet prevTbl ℓ n' m' with
      | none => ∀ t, T0 t n' m' = 0
      | some v => v.Mem S h (fun t => T0 t n' m'))
    (hacc0 : ∀ idx < sR, (acc0.getD idx TM2.zero).Mem S h
      (fun t => T0 t (n : ℤ) (mixSlot ℓ (n : ℤ) (ℓ + n - (sR - 1 - idx)))))
    (hzeroPos : ∀ m', 0 < m' → (∀ r < sR, m' ≠ mixSlot ℓ (n : ℤ) (ℓ + n - r)) →
      ∀ t, T0 t (n : ℤ) m' = 0) :
    ∀ j : ℕ, sR + j ≤ (ℓ + n + 1) / 2 →
      let res := mixFillRightTM2 S hS_I ΔTM δI δ2I ℓ prevTbl n sR acc0 j
      res.1.length = sR + j ∧
      (res.2 = true →
        (∀ idx < sR + j, (res.1.getD idx TM2.zero).Mem S h
          (fun t => mixFillRightFrom (ΔR t) ℓ δ (T0 t) (n : ℤ) sR j (n : ℤ)
            (mixSlot ℓ (n : ℤ) (ℓ + n - (sR + j - 1 - idx))))) ∧
        (∀ r < j, ∀ t, 0 ≤ t → t ≤ h →
          mixPivotRight (ΔR t) ℓ (n : ℤ) (mixSlot ℓ (n : ℤ) (ℓ + n - (sR + r))) ≠ 0)) := by
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨by simpa [mixFillRightTM2] using hlen0, fun _ => ⟨fun idx hidx => ?_,
      fun r hr => by omega⟩⟩
    simpa [mixFillRightTM2, mixFillRightFrom] using hacc0 idx hidx
  | succ j ih =>
    intro hj
    obtain ⟨hlen, hok⟩ := ih (by omega)
    dsimp only [mixFillRightTM2]
    simp only [TM2.strictList_eq, TM2.strict_eq]
    set prev := mixFillRightTM2 S hS_I ΔTM δI δ2I ℓ prevTbl n sR acc0 j
    refine ⟨by simp [hlen]; omega, fun htrue => ?_⟩
    simp only [Bool.and_eq_true] at htrue
    obtain ⟨hmemPrev, hpivPrev⟩ := hok htrue.1
    set m : ℤ := mixSlot ℓ (n : ℤ) (ℓ + n - (sR + j))
    have hm_pos : 0 < m := by simp only [m, mixSlot]; omega
    have hzero_cur : ∀ t m', 0 < m' → (∀ r < sR + j, m' ≠ mixSlot ℓ (n : ℤ) (ℓ + n - r)) →
        mixFillRightFrom (ΔR t) ℓ δ (T0 t) (n : ℤ) sR j (n : ℤ) m' = 0 := by
      intro t m' hm'pos hm'
      rw [mixFillRightFrom_same_level_spec _ _ _ _ _ _ _ _ (fun r hr => by
        simpa [Int.toNat_natCast] using hm' (sR + r) (by omega))]
      exact hzeroPos m' hm'pos (fun r hr => hm' r (by omega)) t
    have hprevVal : (prev.1.headD TM2.zero).Mem S h
        (fun t => mixFillRightFrom (ΔR t) ℓ δ (T0 t) (n : ℤ) sR j (n : ℤ) (m + 2)) := by
      cases hsj : sR + j with
      | zero =>
        have hlen0' : prev.1.length = 0 := by omega
        have hnil : prev.1 = [] := List.eq_nil_of_length_eq_zero hlen0'
        rw [hnil]; simp only [List.headD_nil]
        have hz : ∀ t, mixFillRightFrom (ΔR t) ℓ δ (T0 t) (n : ℤ) sR j (n : ℤ) (m + 2) = 0 :=
          fun t => hzero_cur t (m + 2) (by omega) (fun r hr => by omega)
        simp_rw [hz]; exact TM2.mem_zero S h
      | succ k0 =>
        have hhd : prev.1.headD TM2.zero = prev.1.getD 0 TM2.zero := by
          cases prev.1 <;> rfl
        rw [hhd]
        have hm2 : m + 2 = mixSlot ℓ (n : ℤ) (ℓ + n - (sR + j - 1 - 0)) := by
          simp only [m, mixSlot]; omega
        rw [hm2]; exact hmemPrev 0 (by omega)
    have hgetCur : ∀ n' m' : ℤ, n' ≤ ((n : ℤ) + 1) - 2 →
        match mixTblGet prevTbl ℓ n' m' with
        | none => ∀ t, mixFillRightFrom (ΔR t) ℓ δ (T0 t) (n : ℤ) sR j n' m' = 0
        | some v => v.Mem S h
            (fun t => mixFillRightFrom (ΔR t) ℓ δ (T0 t) (n : ℤ) sR j n' m') := by
      intro n' m' hn'
      have hne : n' ≠ (n : ℤ) := by omega
      have hg := hget n' m' (by omega)
      cases hq : mixTblGet prevTbl ℓ n' m' with
      | none =>
        rw [hq] at hg; intro t; rw [mixFillRightFrom_other_level _ _ _ _ _ _ _ hne]; exact hg t
      | some v =>
        rw [hq] at hg
        have hfn : (fun t => mixFillRightFrom (ΔR t) ℓ δ (T0 t) (n : ℤ) sR j n' m') =
            fun t => T0 t n' m' :=
          funext fun t => mixFillRightFrom_other_level _ _ _ _ _ _ _ hne
        rw [hfn]; exact hg
    have hlow := mixCasEqnLowerTM2_mem hS hh hΔ hδ hδ2 ℓ (N := (n : ℤ) + 1) hgetCur (m + 1)
    have hterm1 := mixTermAffineTM2_mem hS hh hΔ hδ hδ2 ℓ (n : ℤ) (m + 2) 2 0 0 0 4 2 hprevVal
    have hrhs : (mixCasEqnRightTM2 S hS_I ΔTM δI δ2I ℓ prevTbl (prev.1.headD TM2.zero) (n : ℤ)
        m).Mem S h
        (fun t => mixCasEqn (ΔR t) ℓ δ (mixFillRightFrom (ΔR t) ℓ δ (T0 t) (n : ℤ) sR j)
          ((n : ℤ) + 1) (m + 1)) := by
      refine (TM2.mem_add hterm1 hlow).congr fun t => ?_
      rw [mixCasEqn_split_lower]
      have i1 : (n : ℤ) + 1 - 1 = (n : ℤ) := by omega
      have i2 : m + 1 + 1 = m + 2 := by omega
      have i3 : m + 1 - 1 = m := by omega
      rw [i1, i2, i3]
      have hTm0 : mixFillRightFrom (ΔR t) ℓ δ (T0 t) (n : ℤ) sR j (n : ℤ) m = 0 :=
        hzero_cur t m hm_pos (fun r hr => by simp only [m, mixSlot]; omega)
      have ht5 : mixTerm (ΔR t) ℓ δ (mixFillRightFrom (ΔR t) ℓ δ (T0 t) (n : ℤ) sR j)
          (n : ℤ) m (-2) 0 0 0 (-4) (-8) = 0 := by simp [mixTerm, hTm0]
      rw [ht5, add_zero]; norm_num
    have hpiv : (eqPivotRTM2 S ΔTM ℓ (n : ℤ) m).Mem S h
        (fun t => mixPivotRight (ΔR t) ℓ (n : ℤ) m) := eqPivotRTM2_mem hS hΔ ℓ (n : ℤ) m
    have hval := TM2.mem_div hS hh (TM2.mem_neg hrhs) hpiv htrue.2.1 htrue.2.2
    refine ⟨fun idx hidx => ?_, fun r hr t ht0 ht1 => ?_⟩
    · cases idx with
      | zero =>
        simp only [List.getD_cons_zero]
        have hsub : sR + (j + 1) - 1 - 0 = sR + j := by omega
        rw [hsub]
        have hfn : (fun t => mixFillRightFrom (ΔR t) ℓ δ (T0 t) (n : ℤ) sR (j + 1) (n : ℤ)
              (mixSlot ℓ (n : ℤ) (ℓ + n - (sR + j)))) =
            fun t => -mixCasEqn (ΔR t) ℓ δ (mixFillRightFrom (ΔR t) ℓ δ (T0 t) (n : ℤ) sR j)
              ((n : ℤ) + 1) (m + 1) / mixPivotRight (ΔR t) ℓ (n : ℤ) m := by
          ext t; simp [mixFillRightFrom, mixStepRight, m]
        rw [hfn]; exact hval
      | succ idx' =>
        simp only [List.getD_cons_succ]
        have hsub : sR + (j + 1) - 1 - (idx' + 1) = sR + j - 1 - idx' := by omega
        rw [hsub]
        have hne : mixSlot ℓ (n : ℤ) (ℓ + n - (sR + j - 1 - idx')) ≠ m := by
          simp only [m, mixSlot]; omega
        have hfn : (fun t => mixFillRightFrom (ΔR t) ℓ δ (T0 t) (n : ℤ) sR (j + 1) (n : ℤ)
              (mixSlot ℓ (n : ℤ) (ℓ + n - (sR + j - 1 - idx')))) =
            fun t => mixFillRightFrom (ΔR t) ℓ δ (T0 t) (n : ℤ) sR j (n : ℤ)
              (mixSlot ℓ (n : ℤ) (ℓ + n - (sR + j - 1 - idx'))) := by
          ext t; simp [mixFillRightFrom, mixStepRight, hne, m]
        rw [hfn]; exact hmemPrev idx' (by omega)
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hr' | rfl
      · exact hpivPrev r hr' t ht0 ht1
      · exact SInterval.ne_zero_of_neZero hS (TM2.mem_range hS hh hpiv ht0 ht1) htrue.2.2

private theorem mixTblGet_of_table {S : ℕ} {h : ℝ} {Tprev : ℝ → ℤ → ℤ → ℝ} {ℓ P : ℕ}
    {tbl : List (List TM2)} (hlen : tbl.length = P + 1)
    (hzero : ∀ t n' m',
      (n' < 0 ∨ (P : ℤ) < n' ∨ m' < -((ℓ : ℤ) + n') ∨ (ℓ : ℤ) + n' < m' ∨
        (n' + m' + (ℓ : ℤ)) % 2 ≠ 0) → Tprev t n' m' = 0)
    (hmem : ∀ r ≤ P, ∀ k ≤ ℓ + r,
      ((tbl.getD r []).getD k TM2.zero).Mem S h (fun t => Tprev t (r : ℤ) (mixSlot ℓ (r : ℤ) k))) :
    ∀ n' m' : ℤ, n' < ((P + 1 : ℕ) : ℤ) →
      match mixTblGet tbl ℓ n' m' with
      | none => ∀ t, Tprev t n' m' = 0
      | some v => v.Mem S h (fun t => Tprev t n' m') := by
  intro n' m' hn'
  unfold mixTblGet; dsimp only
  split_ifs with h1 h2 h3 h4
  · set r := n'.toNat
    set k := ((m' + (ℓ : ℤ) + n') / 2).toNat
    have hr : (r : ℤ) = n' := Int.toNat_of_nonneg h1
    have hrP : r ≤ P := by omega
    have hslot : mixSlot ℓ (r : ℤ) k = m' := by simp only [mixSlot]; omega
    exact (hmem r hrP k h4).congr fun t => by rw [hslot, hr]
  · intro t; exact hzero t n' m' (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
  · intro t
    by_cases hneg : m' + (ℓ : ℤ) + n' < 0
    · exact hzero t n' m' (Or.inr (Or.inr (Or.inl (by omega))))
    · exact hzero t n' m' (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))
  · omega
  · intro t; exact hzero t n' m' (Or.inl (by omega))

private theorem mixLevelSymTM2_from_spec {S : ℕ} (hS : 0 < S) {hS_I : SInterval} {h : ℝ}
    (hh : hS_I.Mem S h) {ΔTM : TM2} {ΔR : ℝ → ℝ} {δI δ2I : SInterval} {δ : ℝ}
    (hΔ : ΔTM.Mem S h ΔR) (hδ : δI.Mem S δ) (hδ2 : δ2I.Mem S (δ ^ 2)) {ℓ P : ℕ}
    {prevTbl : List (List TM2)} {Tprev : ℝ → ℤ → ℤ → ℝ} (hlenP : prevTbl.length = P + 1)
    (hzero : ∀ t n' m',
      (n' < 0 ∨ (P : ℤ) < n' ∨ m' < -((ℓ : ℤ) + n') ∨ (ℓ : ℤ) + n' < m' ∨
        (n' + m' + (ℓ : ℤ)) % 2 ≠ 0) → Tprev t n' m' = 0)
    (hmemPrev : ∀ r ≤ P, ∀ k ≤ ℓ + r,
      ((prevTbl.getD r []).getD k TM2.zero).Mem S h
        (fun t => Tprev t (r : ℤ) (mixSlot ℓ (r : ℤ) k)))
    (hok : (mixLevelSymTM2 S hS_I ΔTM δI δ2I ℓ prevTbl (P + 1)).2 = true) :
    (∀ k ≤ ℓ + (P + 1),
      ((mixLevelSymTM2 S hS_I ΔTM δI δ2I ℓ prevTbl (P + 1)).1.getD k TM2.zero).Mem S h
        (fun t => mixFillSym (ΔR t) ℓ δ (Tprev t) ((P + 1 : ℕ) : ℤ)
          ((P + 1 : ℕ) : ℤ) (mixSlot ℓ ((P + 1 : ℕ) : ℤ) k))) ∧
    (∀ k ≤ ℓ + (P + 1), ∀ t, 0 ≤ t → t ≤ h →
      mixPivotSym (ΔR t) ℓ ((P + 1 : ℕ) : ℤ) (mixSlot ℓ ((P + 1 : ℕ) : ℤ) k) ≠ 0) := by
  have hgetP := mixTblGet_of_table hlenP hzero hmemPrev
  unfold mixLevelSymTM2 at hok ⊢
  dsimp only at hok ⊢
  simp only [Bool.and_eq_true] at hok
  set n : ℕ := P + 1
  set nL : ℕ := (ℓ + n) / 2 + 1
  set nR : ℕ := (ℓ + n + 1) / 2
  have hL := mixFillLeftTM2_from_spec hS hh hΔ hδ hδ2 ℓ (prevTbl := prevTbl) (T0 := Tprev)
    (n : ℤ) 0 [] rfl hgetP (fun _ hk => by omega)
    (fun m' _ t => hzero t (n : ℤ) m' (Or.inr (Or.inl (by omega))))
    (fun _ h0 => by omega) nL
  obtain ⟨hlenL, hokL⟩ := hL
  obtain ⟨hmemL, hpivL⟩ := hokL hok.1
  have hL_eq : ∀ t, mixFillLeftFrom (ΔR t) ℓ δ (Tprev t) (n : ℤ) 0 nL =
      mixFillLeft (ΔR t) ℓ δ (Tprev t) (n : ℤ) nL := fun t =>
    mixFillLeftFrom_zero (ΔR t) ℓ δ (Tprev t) (n : ℤ) nL
  have hgetL : ∀ n' m' : ℤ, n' < (n : ℤ) →
      match mixTblGet prevTbl ℓ n' m' with
      | none => ∀ t, mixFillLeft (ΔR t) ℓ δ (Tprev t) (n : ℤ) nL n' m' = 0
      | some v => v.Mem S h (fun t => mixFillLeft (ΔR t) ℓ δ (Tprev t) (n : ℤ) nL n' m') := by
    intro n' m' hn'
    have hne : n' ≠ (n : ℤ) := by omega
    have hg := hgetP n' m' hn'
    cases hq : mixTblGet prevTbl ℓ n' m' with
    | none => rw [hq] at hg; intro t; rw [mixFillLeft_other_level _ _ _ _ _ _ hne]; exact hg t
    | some v =>
      rw [hq] at hg
      have hfn : (fun t => mixFillLeft (ΔR t) ℓ δ (Tprev t) (n : ℤ) nL n' m') =
          fun t => Tprev t n' m' :=
        funext fun t => mixFillLeft_other_level _ _ _ _ _ _ hne
      rw [hfn]; exact hg
  have hR := mixFillRightTM2_from_spec hS hh hΔ hδ hδ2 ℓ (prevTbl := prevTbl)
    (T0 := fun t => mixFillLeft (ΔR t) ℓ δ (Tprev t) (n : ℤ) nL) n 0 [] rfl hgetL
    (fun _ hk => by omega)
    (fun m' hm' _ t => by
      rw [mixFillLeft_same_level_spec _ _ _ _ _ _ _ (fun r hr => by simp only [mixSlot]; omega)]
      exact hzero t (n : ℤ) m' (Or.inr (Or.inl (by omega)))) nR (by omega)
  obtain ⟨hlenR, hokR⟩ := hR
  obtain ⟨hmemR, hpivR⟩ := hokR hok.2
  have hR_eq : ∀ t, mixFillRightFrom (ΔR t) ℓ δ
      (mixFillLeft (ΔR t) ℓ δ (Tprev t) (n : ℤ) nL) (n : ℤ) 0 nR =
      mixFillSym (ΔR t) ℓ δ (Tprev t) (n : ℤ) := fun t => by
    rw [mixFillRightFrom_zero]; rfl
  refine ⟨fun k hk => ?_, fun k hk t ht0 ht1 => ?_⟩
  · simp only [List.getD_eq_getElem?_getD]
    by_cases hkL : k < nL
    · rw [List.getElem?_append_left (by simp [hlenL, hkL])]
      have hne : ∀ r < nR, mixSlot ℓ (n : ℤ) k ≠ mixSlot ℓ (n : ℤ) (ℓ + (n : ℤ).toNat - r) := by
        intro r hr; simp only [mixSlot, Int.toNat_natCast]; omega
      have hfn : (fun t => mixFillSym (ΔR t) ℓ δ (Tprev t) (n : ℤ) (n : ℤ) (mixSlot ℓ (n : ℤ) k)) =
          fun t => mixFillLeftFrom (ΔR t) ℓ δ (Tprev t) (n : ℤ) 0 nL (n : ℤ)
            (mixSlot ℓ (n : ℤ) k) := by
        ext t; rw [hL_eq]; unfold mixFillSym
        exact mixFillRight_same_level_spec _ _ _ _ _ _ _ hne
      rw [hfn]
      simpa [List.getD_eq_getElem?_getD] using hmemL k (by omega)
    · rw [List.getElem?_append_right (by simp [hlenL]; omega), List.length_reverse, hlenL]
      have hslot : mixSlot ℓ (n : ℤ) k = mixSlot ℓ (n : ℤ) (ℓ + n - (0 + nR - 1 - (k - nL))) := by
        simp only [mixSlot, nL, nR]; omega
      have hfn : (fun t => mixFillSym (ΔR t) ℓ δ (Tprev t) (n : ℤ) (n : ℤ) (mixSlot ℓ (n : ℤ) k)) =
          fun t => mixFillRightFrom (ΔR t) ℓ δ (mixFillLeft (ΔR t) ℓ δ (Tprev t) (n : ℤ) nL)
            (n : ℤ) 0 nR (n : ℤ) (mixSlot ℓ (n : ℤ) (ℓ + n - (0 + nR - 1 - (k - nL)))) := by
        ext t; rw [← hR_eq t, hslot]
      rw [hfn]
      simpa [List.getD_eq_getElem?_getD] using hmemR (k - nL) (by omega)
  · by_cases hm : mixSlot ℓ (n : ℤ) k ≤ 0
    · rw [mixPivotSym_of_nonpos hm]
      have hkL : k < nL := by simp only [mixSlot] at hm; omega
      simpa using hpivL k hkL t ht0 ht1
    · rw [mixPivotSym_of_pos hm]
      have hr : ℓ + n - k < nR := by simp only [mixSlot] at hm; omega
      have hkeq : ℓ + n - (ℓ + n - k) = k := by omega
      have hp := hpivR (ℓ + n - k) hr t ht0 ht1
      simpa [hkeq] using hp

/-- **Soundness of `mixTableTM2`:** certifies BOTH `TM2` enclosure of every `mixRec` slot up to
level `K` AND `MixPivotsSymNe (ΔR t) ℓ K` uniformly for all `0 ≤ t ≤ h`. -/
theorem mixTableTM2_spec {S : ℕ} (hS : 0 < S) {hS_I : SInterval} {h : ℝ}
    (hh : hS_I.Mem S h) {ΔTM : TM2} {ΔR : ℝ → ℝ} {δI δ2I : SInterval} {δ : ℝ}
    (hΔ : ΔTM.Mem S h ΔR) (hδ : δI.Mem S δ) (hδ2 : δ2I.Mem S (δ ^ 2)) (ℓ : ℕ) :
    ∀ K : ℕ,
      let res := mixTableTM2 S hS_I ℓ ΔTM δI δ2I K
      res.1.length = K + 1 ∧
      (res.2 = true →
        (∀ r ≤ K, ∀ k ≤ ℓ + r,
          ((res.1.getD r []).getD k TM2.zero).Mem S h
            (fun t => mixRec (ΔR t) ℓ δ (r : ℤ) (mixSlot ℓ (r : ℤ) k))) ∧
        (∀ t, 0 ≤ t → t ≤ h → MixPivotsSymNe (ΔR t) ℓ K)) := by
  intro K
  induction K with
  | zero =>
    dsimp only [mixTableTM2]
    have hL := mixFillLeftTM2_from_spec hS hh hΔ hδ hδ2 ℓ (prevTbl := [])
      (T0 := fun t => mixFillLeft (ΔR t) ℓ δ (fun _ _ => 0) 0 1) 0 1 [TM2.ofInt S 1] rfl
      (fun n' m' hn' => by
        have hnone : mixTblGet [] ℓ n' m' = none := by simp [mixTblGet]
        rw [hnone]; intro t; simp [mixFillLeft, mixStep, show n' ≠ 0 by omega])
      (fun k hk => by
        obtain rfl : k = 0 := by omega
        simpa [mixFillLeft, mixStep] using TM2.mem_ofInt hS h 1)
      (fun m' hm' t => by
        have hne : m' ≠ mixSlot ℓ 0 0 := hm' 0 (by omega)
        simp [mixFillLeft, mixStep, hne])
      (fun _ h0 => by omega) ℓ
    refine ⟨rfl, fun hok => ⟨fun r hr k hk => ?_, fun t _ _ n hn1 hn0 => by omega⟩⟩
    obtain rfl : r = 0 := by omega
    simp only [Nat.cast_zero, List.getD_cons_zero]
    exact ((hL.2 hok).1 k (by omega)).congr fun t => by
      rw [mixFillLeftFrom_eq_mixFillLeft, show 1 + ℓ = ℓ + 1 by omega]; rfl
  | succ K ih =>
    obtain ⟨hlenK, hokK⟩ := ih
    dsimp only [mixTableTM2]
    simp only [TM2.strictTable_eq]
    set prev := mixTableTM2 S hS_I ℓ ΔTM δI δ2I K
    refine ⟨by simp [hlenK], fun htrue => ?_⟩
    simp only [Bool.and_eq_true] at htrue
    obtain ⟨hmemPrev, hpivPrev⟩ := hokK htrue.1
    have hmemPrevT : ∀ r ≤ K, ∀ k ≤ ℓ + r,
        ((prev.1.getD r []).getD k TM2.zero).Mem S h
          (fun t => mixTable (ΔR t) ℓ δ K (r : ℤ) (mixSlot ℓ (r : ℤ) k)) := by
      intro r hr k hk
      have hfn : (fun t => mixTable (ΔR t) ℓ δ K (r : ℤ) (mixSlot ℓ (r : ℤ) k)) =
          fun t => mixRec (ΔR t) ℓ δ (r : ℤ) (mixSlot ℓ (r : ℤ) k) := by
        ext t; rw [mixRec, Int.toNat_natCast, mixTable_stable _ _ _ r K hr _ _ (by omega)]
      rw [hfn]; exact hmemPrev r hr k hk
    have hstep := mixLevelSymTM2_from_spec hS hh hΔ hδ hδ2 hlenK
      (fun t => mixTable_zero_outside (ΔR t) ℓ δ K) hmemPrevT htrue.2
    refine ⟨fun r hr k hk => ?_, fun t ht0 ht1 n hn1 hnle k hk => ?_⟩
    · by_cases hrK : r ≤ K
      · have hlt : r < prev.1.length := by omega
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
        simpa [List.getD_eq_getElem?_getD] using hmemPrev r hrK k hk
      · obtain rfl : r = K + 1 := by omega
        simp only [List.getD_eq_getElem?_getD,
          List.getElem?_append_right (by omega : prev.1.length ≤ K + 1), hlenK, Nat.sub_self,
          List.getElem?_cons_zero, Option.getD_some]
        have hfn : (fun t => mixRec (ΔR t) ℓ δ ((K + 1 : ℕ) : ℤ)
              (mixSlot ℓ ((K + 1 : ℕ) : ℤ) k)) =
            fun t => mixFillSym (ΔR t) ℓ δ (mixTable (ΔR t) ℓ δ K) ((K + 1 : ℕ) : ℤ)
              ((K + 1 : ℕ) : ℤ) (mixSlot ℓ ((K + 1 : ℕ) : ℤ) k) := by
          ext t; simp [mixRec, mixTable]
        rw [hfn]
        simpa [List.getD_eq_getElem?_getD] using hstep.1 k hk
    · by_cases hnK : n ≤ K
      · exact hpivPrev t ht0 ht1 n hn1 hnK k hk
      · obtain rfl : n = K + 1 := by omega
        exact hstep.2 k hk t ht0 ht1

/-- Continuous extension of `t * mixTable (ℓ + 1 + t) ℓ δ K` to `t = 0` (`ℓ ≥ 1`), cancelling the
simple poles at `(n = 1, m = 1 - ℓ)` and `(n = 1, m = ℓ - 1)`. Equals `t * mixTable` identically
for every `t > 0` (`tMixTableR_eq_mul_of_pos`). -/
noncomputable def tMixTableR (ℓ : ℕ) (δ : ℝ) : ℕ → ℝ → ℤ → ℤ → ℝ
  | 0, t => fun n' m' => t * mixTable ((ℓ : ℝ) + 1 + t) ℓ δ 0 n' m'
  | 1, t =>
      let Δ := (ℓ : ℝ) + 1 + t
      let raw0 := mixTable Δ ℓ δ 0
      let T0 := fun n' m' => t * raw0 n' m'
      let nL := (ℓ + 1) / 2 + 1
      let nR := (ℓ + 2) / 2
      let mL0 := mixSlot ℓ 1 0
      let mL1 := mixSlot ℓ 1 1
      let rawL1 := mixFillLeft Δ ℓ δ raw0 1 1
      let scL0 := t * rawL1 1 mL0
      let scL1 := mixCasEqn Δ ℓ δ rawL1 2 (mL1 - 1) / 4
      let TL2 := eqSet (eqSet T0 1 mL0 scL0) 1 mL1 scL1
      let TL := mixFillLeftFrom Δ ℓ δ TL2 1 2 (nL - 2)
      let mR0 := mixSlot ℓ 1 (ℓ + 1)
      let rawR1 := mixFillRight Δ ℓ δ raw0 1 1
      let scR0 := t * rawR1 1 mR0
      if nR ≤ 1 then eqSet TL 1 mR0 scR0
      else
        let mR1 := mixSlot ℓ 1 ℓ
        let scR1 := -(mixCasEqn Δ ℓ δ rawR1 2 (mR1 + 1)) / 4
        let TR2 := eqSet (eqSet TL 1 mR0 scR0) 1 mR1 scR1
        mixFillRightFrom Δ ℓ δ TR2 1 2 (nR - 2)
  | n + 2, t =>
      mixFillSym ((ℓ : ℝ) + 1 + t) ℓ δ (tMixTableR ℓ δ (n + 1) t) ((n + 2 : ℕ) : ℤ)

/-- Continuous extension of `t * mixRec (ℓ + 1 + t) ℓ δ n m` to `t = 0`. -/
noncomputable def tMixRecR (ℓ : ℕ) (δ : ℝ) (t : ℝ) (n m : ℤ) : ℝ :=
  tMixTableR ℓ δ n.toNat t n m

/-- Continuous extension of `t * mixLevelSum (ℓ + 1 + t) ℓ δ n` to `t = 0`. -/
noncomputable def tMixLevelSumR (ℓ : ℕ) (δ : ℝ) (t : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (ℓ + n + 1), tMixRecR ℓ δ t (n : ℤ) (mixSlot ℓ (n : ℤ) k)

/-- Continuous extension of `t * mixRpCoeff (ℓ + 1 + t) ℓ δ k` to `t = 0`. -/
noncomputable def tMixRpCoeffR (ℓ : ℕ) (δ : ℝ) (t : ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (k + 1), rpPref δ (k - i) * tMixLevelSumR ℓ δ t i

private theorem mixCasEqn_congr_right_lvl1 (Δ : ℝ) (ℓ : ℕ) (δ : ℝ) (a b : ℤ → ℤ → ℝ) (M : ℤ)
    (hlow : ∀ n' m', n' ≤ 0 → a n' m' = b n' m') (hpos : ∀ m', 0 < m' → a 1 m' = b 1 m')
    (hM : 2 ≤ M) : mixCasEqn Δ ℓ δ a 2 M = mixCasEqn Δ ℓ δ b 2 M := by
  rw [mixCasEqn_split_lower, mixCasEqn_split_lower]
  have i1 : (2 : ℤ) - 1 = 1 := by omega
  rw [i1]
  have ha1 : a 1 (M + 1) = b 1 (M + 1) := hpos (M + 1) (by omega)
  have ha2 : a 1 (M - 1) = b 1 (M - 1) := hpos (M - 1) (by omega)
  have h1 : mixTerm Δ ℓ δ a 1 (M + 1) 2 0 0 0 8 4 = mixTerm Δ ℓ δ b 1 (M + 1) 2 0 0 0 8 4 := by
    simp [mixTerm, ha1]
  have h2 : mixTerm Δ ℓ δ a 1 (M - 1) (-2) 0 0 0 (-4) (-8) =
      mixTerm Δ ℓ δ b 1 (M - 1) (-2) 0 0 0 (-4) (-8) := by
    simp [mixTerm, ha2]
  have h3 : mixCasEqnLowerR Δ ℓ δ a 2 M = mixCasEqnLowerR Δ ℓ δ b 2 M := by
    unfold mixCasEqnLowerR
    have ht : ∀ dn dm e α β γ p q, 2 ≤ dn →
        mixTerm Δ ℓ δ a (2 - dn) (M + dm) e α β γ p q =
        mixTerm Δ ℓ δ b (2 - dn) (M + dm) e α β γ p q := fun dn dm e α β γ p q hdn => by
      simp [mixTerm, hlow (2 - dn) (M + dm) (by omega)]
    simp only [mixTerm]
    repeat rw [hlow _ _ (by omega)]
  rw [h1, h2, h3]

private theorem tMixTableR_zero_outside {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (δ : ℝ) :
    ∀ K : ℕ, ∀ t : ℝ, ∀ n' m' : ℤ,
      (n' < 0 ∨ (K : ℤ) < n' ∨ m' < -((ℓ : ℤ) + n') ∨ (ℓ : ℤ) + n' < m' ∨
        (n' + m' + (ℓ : ℤ)) % 2 ≠ 0) →
      tMixTableR ℓ δ K t n' m' = 0 := by
  intro K
  induction K with
  | zero =>
    intro t n' m' hout
    simp [tMixTableR, mixTable_zero_outside _ _ _ 0 n' m' hout]
  | succ K ih =>
    cases K with
    | zero =>
      intro t n' m' hout
      unfold tMixTableR; dsimp only
      set Δ := (ℓ : ℝ) + 1 + t
      set raw0 := mixTable Δ ℓ δ 0
      set T0 : ℤ → ℤ → ℝ := fun n' m' => t * raw0 n' m'
      set nL := (ℓ + 1) / 2 + 1
      set nR := (ℓ + 2) / 2
      set mL0 := mixSlot ℓ 1 0
      set mL1 := mixSlot ℓ 1 1
      set rawL1 := mixFillLeft Δ ℓ δ raw0 1 1
      set TL2 := eqSet (eqSet T0 1 mL0 (t * rawL1 1 mL0)) 1 mL1
        (mixCasEqn Δ ℓ δ rawL1 2 (mL1 - 1) / 4)
      set TL := mixFillLeftFrom Δ ℓ δ TL2 1 2 (nL - 2)
      set mR0 := mixSlot ℓ 1 (ℓ + 1)
      set rawR1 := mixFillRight Δ ℓ δ raw0 1 1
      by_cases hn1 : n' = 1
      · subst hn1
        have hout1 : m' < -((ℓ : ℤ) + 1) ∨ (ℓ : ℤ) + 1 < m' ∨ (1 + m' + (ℓ : ℤ)) % 2 ≠ 0 := by
          rcases hout with h | h | h | h | h
          · omega
          · omega
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
        have hTL0 : TL 1 m' = 0 := by
          dsimp only [TL]
          rw [mixFillLeftFrom_same_level_spec _ _ _ _ _ _ _ _ (fun r hr heq => by
            rcases hout1 with h | h | h <;> simp only [heq, mixSlot] at h <;> omega)]
          have hne1 : m' ≠ mL1 := by
            intro heq
            rcases hout1 with h | h | h <;> simp only [heq, mL1, mixSlot] at h <;> omega
          have hne0 : m' ≠ mL0 := by
            intro heq
            rcases hout1 with h | h | h <;> simp only [heq, mL0, mixSlot] at h <;> omega
          simp only [TL2, eqSet, true_and, hne1, hne0, ↓reduceIte, T0, raw0]
          rw [mixTable_zero_outside _ _ _ 0 1 m' (Or.inr (Or.inl (by omega))), mul_zero]
        have hneR0 : m' ≠ mR0 := by
          intro heq
          rcases hout1 with h | h | h <;> simp only [heq, mR0, mixSlot] at h <;> omega
        split_ifs with hR1
        · simp [eqSet, hneR0, hTL0]
        · rw [mixFillRightFrom_same_level_spec _ _ _ _ _ _ _ _ (fun r hr heq => by
            rcases hout1 with h | h | h <;> simp only [heq, mixSlot] at h <;> omega)]
          have hneR1 : m' ≠ mixSlot ℓ 1 ℓ := by
            intro heq; rcases hout1 with h | h | h <;> simp only [heq, mixSlot] at h <;> omega
          simp [eqSet, hneR1, hneR0, hTL0]
      · have hTL : TL n' m' = T0 n' m' := by
          dsimp only [TL]
          rw [mixFillLeftFrom_other_level _ _ _ _ _ _ _ hn1]
          simp [TL2, eqSet, hn1]
        have hT0 : T0 n' m' = 0 := by
          have hout0 : n' < 0 ∨ (0 : ℤ) < n' ∨ m' < -((ℓ : ℤ) + n') ∨ (ℓ : ℤ) + n' < m' ∨
              (n' + m' + (ℓ : ℤ)) % 2 ≠ 0 := by
            rcases hout with h | h | h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl (by omega))
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
          simp [T0, raw0, mixTable_zero_outside _ _ _ 0 n' m' hout0]
        split_ifs with hR1
        · simp [eqSet, hn1, hTL, hT0]
        · rw [mixFillRightFrom_other_level _ _ _ _ _ _ _ hn1]
          simp [eqSet, hn1, hTL, hT0]
    | succ K' =>
      intro t n' m' hout
      set n : ℕ := K' + 2
      by_cases hnn : n' = (n : ℤ)
      · subst hnn
        rw [tMixTableR, mixFillSym,
          mixFillRight_same_level_spec _ _ _ _ _ _ _ (fun r hr heq => by
            rcases hout with h | h | h | h | h <;> (try simp only [heq, mixSlot] at h) <;> omega),
          mixFillLeft_same_level_spec _ _ _ _ _ _ _ (fun r hr heq => by
            rcases hout with h | h | h | h | h <;> (try simp only [heq, mixSlot] at h) <;> omega)]
        exact ih t (n : ℤ) m' (Or.inr (Or.inl (by omega)))
      · rw [tMixTableR, mixFillSym, mixFillRight_other_level _ _ _ _ _ _ hnn,
          mixFillLeft_other_level _ _ _ _ _ _ hnn]
        rcases hout with h | h | h | h | h
        · exact ih t n' m' (Or.inl h)
        · exact ih t n' m' (Or.inr (Or.inl (by omega)))
        · exact ih t n' m' (Or.inr (Or.inr (Or.inl h)))
        · exact ih t n' m' (Or.inr (Or.inr (Or.inr (Or.inl h))))
        · exact ih t n' m' (Or.inr (Or.inr (Or.inr (Or.inr h))))

private theorem tMixTableR_stable (ℓ : ℕ) (δ : ℝ) (t : ℝ) (p q : ℕ) (hpq : p ≤ q)
    (n' m' : ℤ) (hn : n' ≤ (p : ℤ)) :
    tMixTableR ℓ δ q t n' m' = tMixTableR ℓ δ p t n' m' := by
  induction q with
  | zero =>
    obtain rfl : p = 0 := by omega
    rfl
  | succ q ih =>
    rcases Nat.eq_or_lt_of_le hpq with rfl | hlt
    · rfl
    · cases q with
      | zero =>
        obtain rfl : p = 0 := by omega
        have hn1 : n' ≠ 1 := by omega
        unfold tMixTableR; dsimp only
        split_ifs
        · simp [eqSet, hn1, mixFillLeftFrom_other_level _ _ _ _ _ _ _ hn1]
        · rw [mixFillRightFrom_other_level _ _ _ _ _ _ _ hn1]
          simp [eqSet, hn1, mixFillLeftFrom_other_level _ _ _ _ _ _ _ hn1]
      | succ q' =>
        have hne : n' ≠ ((q' + 2 : ℕ) : ℤ) := by omega
        rw [tMixTableR, mixFillSym, mixFillRight_other_level _ _ _ _ _ _ hne,
          mixFillLeft_other_level _ _ _ _ _ _ hne, ih (by omega)]

/-- For every `t > 0`, `tMixTableR ℓ δ K t` equals `t * mixTable (ℓ + 1 + t) ℓ δ K` identically. -/
theorem tMixTableR_eq_mul_of_pos {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (δ : ℝ) {t : ℝ} (ht : 0 < t) :
    ∀ K : ℕ, ∀ n' m' : ℤ,
      tMixTableR ℓ δ K t n' m' = t * mixTable ((ℓ : ℝ) + 1 + t) ℓ δ K n' m' := by
  intro K
  induction K with
  | zero => intro n' m'; rfl
  | succ K ih =>
    cases K with
    | zero =>
      intro n' m'
      set Δ := (ℓ : ℝ) + 1 + t
      set raw0 := mixTable Δ ℓ δ 0
      set T0 : ℤ → ℤ → ℝ := fun n' m' => t * raw0 n' m'
      set nL := (ℓ + 1) / 2 + 1
      set nR := (ℓ + 2) / 2
      set mL0 := mixSlot ℓ 1 0
      set mL1 := mixSlot ℓ 1 1
      set rawL1 := mixFillLeft Δ ℓ δ raw0 1 1
      set rawL2 := mixFillLeft Δ ℓ δ raw0 1 2
      set rawL := mixFillLeft Δ ℓ δ raw0 1 nL
      set TL2 := eqSet (eqSet T0 1 mL0 (t * rawL1 1 mL0)) 1 mL1
        (mixCasEqn Δ ℓ δ rawL1 2 (mL1 - 1) / 4)
      have hpivL1 : mixPivot Δ ℓ 1 mL1 = -4 * t := by
        simp only [mixPivot, Δ, mL1, mixSlot]; push_cast; ring
      have hTL2_eq : TL2 = fun a b => t * rawL2 a b := by
        ext a b
        by_cases h1 : a = 1 ∧ b = mL1
        · rcases h1 with ⟨rfl, rfl⟩
          simp only [TL2, eqSet, and_self, ↓reduceIte, rawL2, mixFillLeft, mixStep,
            show mixSlot ℓ 1 1 = mL1 from rfl, one_ne_zero, hpivL1]
          have hrawL1_eq : mixStep Δ ℓ δ raw0 1 0 = rawL1 := rfl
          have h2eq : (1 + 1 : ℤ) = 2 := by omega
          rw [hrawL1_eq, h2eq]
          have htne : t ≠ 0 := ht.ne'
          field_simp [htne]
        · by_cases h0 : a = 1 ∧ b = mL0
          · rcases h0 with ⟨rfl, rfl⟩
            have hne : mL0 ≠ mL1 := by simp only [mL0, mL1, mixSlot]; omega
            simp only [TL2, eqSet, true_and, hne, ↓reduceIte, rawL2, mixFillLeft, mixStep,
              show mixSlot ℓ 1 1 = mL1 from rfl, rawL1]
          · simp only [TL2, eqSet, h1, h0, ↓reduceIte, T0, rawL2, mixFillLeft, mixStep,
              show mixSlot ℓ 1 1 = mL1 from rfl, show mixSlot ℓ 1 0 = mL0 from rfl]
      have hTL_eq : mixFillLeftFrom Δ ℓ δ TL2 1 2 (nL - 2) = fun a b => t * rawL a b := by
        rw [hTL2_eq, mixFillLeftFrom_const_mul Δ ℓ δ t rawL2 1 2 (nL - 2) (fun _ h => by omega),
          mixFillLeftFrom_eq_mixFillLeft, show 2 + (nL - 2) = nL by omega]
      set mR0 := mixSlot ℓ 1 (ℓ + 1)
      set rawR1 := mixFillRight Δ ℓ δ raw0 1 1
      have hrawL_pos : ∀ m', 0 < m' → rawL 1 m' = raw0 1 m' := fun m' hm' =>
        mixFillLeft_same_level_spec Δ ℓ δ raw0 1 nL m' (fun r hr => by simp only [mixSlot]; omega)
      have hrawL_low : ∀ a b, a ≤ 0 → rawL a b = raw0 a b := fun a b ha =>
        mixFillLeft_other_level Δ ℓ δ raw0 1 nL (by omega)
      have hR0_eq : rawR1 1 mR0 = mixFillRight Δ ℓ δ rawL 1 1 1 mR0 := by
        simp only [rawR1, mixFillRight, mixStepRight, Int.toNat_one, Nat.sub_zero,
          show mixSlot ℓ 1 (ℓ + 1) = mR0 from rfl, and_self, ↓reduceIte]
        have h2eq : (1 + 1 : ℤ) = 2 := by omega
        rw [h2eq, mixCasEqn_congr_right_lvl1 Δ ℓ δ raw0 rawL (mR0 + 1)
          (fun a b ha => (hrawL_low a b ha).symm)
          (fun m' hm' => (hrawL_pos m' hm').symm) (by simp only [mR0, mixSlot]; omega)]
      have hmt1 : mixTable Δ ℓ δ 1 = mixFillRight Δ ℓ δ rawL 1 nR := by
        unfold mixTable mixFillSym; rfl
      unfold tMixTableR; dsimp only
      change (if nR ≤ 1 then eqSet (mixFillLeftFrom Δ ℓ δ TL2 1 2 (nL - 2)) 1 mR0 (t * rawR1 1 mR0)
        else mixFillRightFrom Δ ℓ δ
          (eqSet (eqSet (mixFillLeftFrom Δ ℓ δ TL2 1 2 (nL - 2)) 1 mR0 (t * rawR1 1 mR0)) 1
            (mixSlot ℓ 1 ℓ) (-(mixCasEqn Δ ℓ δ rawR1 2 (mixSlot ℓ 1 ℓ + 1)) / 4))
          1 2 (nR - 2)) n' m' = t * mixTable Δ ℓ δ 1 n' m'
      rw [hTL_eq, hmt1]
      split_ifs with hR1
      · have hnR1 : nR = 1 := by omega
        rw [hnR1]
        by_cases h0 : n' = 1 ∧ m' = mR0
        · rcases h0 with ⟨rfl, rfl⟩
          simp [eqSet, hR0_eq]
        · simp [eqSet, h0, mixFillRight, mixStepRight, show mixSlot ℓ 1 (ℓ + 1) = mR0 from rfl]
      · set mR1 := mixSlot ℓ 1 ℓ
        have hℓ2 : 2 ≤ ℓ := by omega
        have hpivR1 : mixPivotRight Δ ℓ 1 mR1 = 4 * t := by
          simp only [mixPivotRight, Δ, mR1, mixSlot]; push_cast; ring
        have hcasR1 : mixCasEqn Δ ℓ δ rawR1 2 (mR1 + 1) =
            mixCasEqn Δ ℓ δ (mixFillRight Δ ℓ δ rawL 1 1) 2 (mR1 + 1) := by
          apply mixCasEqn_congr_right_lvl1 Δ ℓ δ _ _ (mR1 + 1)
          · intro a b ha
            dsimp only [rawR1]
            rw [mixFillRight_other_level _ _ _ _ _ _ (by omega),
              mixFillRight_other_level _ _ _ _ _ _ (by omega)]
            exact (hrawL_low a b ha).symm
          · intro m'' hm''
            by_cases hmR0 : m'' = mR0
            · subst hmR0; exact hR0_eq
            · dsimp only [rawR1]
              rw [mixFillRight_same_level_spec _ _ _ _ _ _ _ (fun r hr => by
                have hr0 : r = 0 := by omega
                subst hr0; simpa [mR0, Int.toNat_one] using hmR0),
                mixFillRight_same_level_spec _ _ _ _ _ _ _ (fun r hr => by
                have hr0 : r = 0 := by omega
                subst hr0; simpa [mR0, Int.toNat_one] using hmR0)]
              exact (hrawL_pos m'' hm'').symm
          · simp only [mR1, mixSlot]; omega
        have hTR2_eq : eqSet (eqSet (fun a b => t * rawL a b) 1 mR0 (t * rawR1 1 mR0)) 1 mR1
            (-(mixCasEqn Δ ℓ δ rawR1 2 (mR1 + 1)) / 4) =
            fun a b => t * mixFillRight Δ ℓ δ rawL 1 2 a b := by
          ext a b
          by_cases h1 : a = 1 ∧ b = mR1
          · rcases h1 with ⟨rfl, rfl⟩
            simp only [eqSet, and_self, ↓reduceIte, mixFillRight, mixStepRight, Int.toNat_one,
              Nat.add_sub_cancel, Nat.sub_zero, show mixSlot ℓ 1 ℓ = mR1 from rfl, hpivR1]
            have h2eq : (1 + 1 : ℤ) = 2 := by omega
            have hraw1 : mixStepRight Δ ℓ δ rawL 1 (ℓ + 1) = mixFillRight Δ ℓ δ rawL 1 1 := by
              simp [mixFillRight, Int.toNat_one]
            rw [h2eq, hraw1, hcasR1]
            have htne : t ≠ 0 := ht.ne'
            field_simp [htne]
          · by_cases h0 : a = 1 ∧ b = mR0
            · rcases h0 with ⟨rfl, rfl⟩
              have hne : mR0 ≠ mR1 := by simp only [mR0, mR1, mixSlot]; omega
              simp only [eqSet, true_and, hne, ↓reduceIte, hR0_eq, mixFillRight, mixStepRight,
                Int.toNat_one, Nat.add_sub_cancel, Nat.sub_zero,
                show mixSlot ℓ 1 ℓ = mR1 from rfl, show mixSlot ℓ 1 (ℓ + 1) = mR0 from rfl,
                and_self, ↓reduceIte]
            · simp only [eqSet, h1, h0, ↓reduceIte, mixFillRight, mixStepRight, Int.toNat_one,
                Nat.add_sub_cancel, Nat.sub_zero, show mixSlot ℓ 1 ℓ = mR1 from rfl,
                show mixSlot ℓ 1 (ℓ + 1) = mR0 from rfl]
        rw [hTR2_eq, mixFillRightFrom_const_mul, mixFillRightFrom_eq_mixFillRight,
          show 2 + (nR - 2) = nR by omega]
    | succ K' =>
      intro n' m'
      have hprev : tMixTableR ℓ δ (K' + 1) t =
          fun a b => t * mixTable ((ℓ : ℝ) + 1 + t) ℓ δ (K' + 1) a b := by
        ext a b; exact ih a b
      rw [tMixTableR, hprev, mixFillSym_const_mul _ _ _ _ _ _ (by omega)]
      rfl

/-- For `ℓ ≥ 1` and `t > 0`, `tMixRpCoeffR ℓ δ t k = t * mixRpCoeff (ℓ + 1 + t) ℓ δ k`. -/
theorem tMixRpCoeffR_eq_mul_of_pos {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (δ : ℝ) {t : ℝ} (ht : 0 < t) (k : ℕ) :
    tMixRpCoeffR ℓ δ t k = t * mixRpCoeff ((ℓ : ℝ) + 1 + t) ℓ δ k := by
  unfold tMixRpCoeffR mixRpCoeff tMixLevelSumR mixLevelSum tMixRecR mixRec
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, ← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Int.toNat_natCast]
  rw [tMixTableR_eq_mul_of_pos hℓ δ ht i (i : ℤ) (mixSlot ℓ (i : ℤ) j)]
  simp only [mixSlot]; ring

/-- **Soundness of pole-cancelling `tMixTableTM2` (`Δ(t) = ℓ + 1 + t`, `ℓ ≥ 1`):**
certifies on ALL `0 ≤ t ≤ h`:
1. `rawRow0` encloses unscaled `mixRec (ℓ + 1 + t) ℓ δ 0 (mixSlot ℓ 0 k)`,
2. `scaledTbl` encloses the smooth extension `tMixRecR ℓ δ t r (mixSlot ℓ r k)` (which equals
   `t * mixRec (ℓ + 1 + t) ℓ δ r (mixSlot ℓ r k)` for ALL `0 < t ≤ h`), and
3. `MixPivotsSymNe (ℓ + 1 + t) ℓ K` holds for ALL `0 < t ≤ h`! -/
theorem tMixTableTM2_spec {S : ℕ} (hS : 0 < S) {hS_I : SInterval} {h : ℝ}
    (hh : hS_I.Mem S h) {δI δ2I : SInterval} {δ : ℝ}
    (hδ : δI.Mem S δ) (hδ2 : δ2I.Mem S (δ ^ 2)) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ∀ K : ℕ,
      let res := tMixTableTM2 S hS_I ℓ δI δ2I K
      res.2.1.length = K + 1 ∧
      (res.2.2 = true →
        (∀ k ≤ ℓ, (res.1.getD k TM2.zero).Mem S h
          (fun t => mixRec ((ℓ : ℝ) + 1 + t) ℓ δ 0 (mixSlot ℓ 0 k))) ∧
        (∀ r ≤ K, ∀ k ≤ ℓ + r,
          ((res.2.1.getD r []).getD k TM2.zero).Mem S h
            (fun t => tMixRecR ℓ δ t (r : ℤ) (mixSlot ℓ (r : ℤ) k))) ∧
        (∀ t, 0 < t → t ≤ h → MixPivotsSymNe ((ℓ : ℝ) + 1 + t) ℓ K)) := by
  set ΔTM := TM2.var S (SInterval.ofInt S ((ℓ + 1 : ℕ) : ℤ))
  set tTM := TM2.var S SInterval.zero
  have hΔ : ΔTM.Mem S h (fun t => (ℓ : ℝ) + 1 + t) := by
    have hv := TM2.mem_var hS h (SInterval.mem_ofInt hS ((ℓ + 1 : ℕ) : ℤ))
    simpa [ΔTM, Int.cast_natCast, Nat.cast_add, Nat.cast_one] using hv
  have htTM : tTM.Mem S h (fun t => t) := by
    simpa [tTM] using TM2.mem_var hS h (SInterval.mem_zero S)
  intro K
  induction K with
  | zero =>
    dsimp only [tMixTableTM2]
    simp only [TM2.strictList_eq]
    have hL := mixFillLeftTM2_from_spec hS hh hΔ hδ hδ2 ℓ (prevTbl := [])
      (T0 := fun t => mixFillLeft ((ℓ : ℝ) + 1 + t) ℓ δ (fun _ _ => 0) 0 1) 0 1
      [TM2.ofInt S 1] rfl
      (fun n' m' hn' => by
        have hnone : mixTblGet [] ℓ n' m' = none := by simp [mixTblGet]
        rw [hnone]; intro t; simp [mixFillLeft, mixStep, show n' ≠ 0 by omega])
      (fun k hk => by
        obtain rfl : k = 0 := by omega
        simpa [mixFillLeft, mixStep] using TM2.mem_ofInt hS h 1)
      (fun m' hm' t => by
        have hne : m' ≠ mixSlot ℓ 0 0 := hm' 0 (by omega)
        simp [mixFillLeft, mixStep, hne])
      (fun _ h0 => by omega) ℓ
    refine ⟨rfl, fun hok => ?_⟩
    set raw0List := (mixFillLeftTM2 S hS_I ΔTM δI δ2I ℓ [] 0 1 [TM2.ofInt S 1] ℓ).1.reverse
    have hrawLen : raw0List.length = ℓ + 1 := by simp [raw0List, hL.1]; omega
    have hraw : ∀ k ≤ ℓ, (raw0List.getD k TM2.zero).Mem S h
        (fun t => mixRec ((ℓ : ℝ) + 1 + t) ℓ δ 0 (mixSlot ℓ 0 k)) := by
      intro k hk
      exact ((hL.2 hok).1 k (by omega)).congr fun t => by
        rw [mixFillLeftFrom_eq_mixFillLeft, show 1 + ℓ = ℓ + 1 by omega]; rfl
    refine ⟨hraw, fun r hr k hk => ?_, fun t _ _ n hn1 hn0 => by omega⟩
    obtain rfl : r = 0 := by omega
    simp only [Nat.cast_zero, List.getD_cons_zero]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map]
    have hlt : k < raw0List.length := by omega
    rw [List.getElem?_eq_getElem hlt, Option.map_some, Option.getD_some]
    have hrawk : raw0List[k].Mem S h (fun t => mixRec ((ℓ : ℝ) + 1 + t) ℓ δ 0 (mixSlot ℓ 0 k)) := by
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt] using hraw k hk
    exact (TM2.mem_mul hS hh htTM hrawk).congr fun t => rfl
  | succ K ih =>
    cases K with
    | zero =>
      change let res := tMixTableTM2 S hS_I ℓ δI δ2I 1
        res.2.1.length = 1 + 1 ∧ _
      rw [tMixTableTM2]
      simp only [TM2.strictList_eq, TM2.strictTable_eq, TM2.strict_eq]
      rw [show TM2.var S (SInterval.ofInt S ((ℓ + 1 : ℕ) : ℤ)) = ΔTM from rfl,
        show TM2.var S SInterval.zero = tTM from rfl]
      set base0 := tMixTableTM2 S hS_I ℓ δI δ2I 0
      obtain ⟨hlen0, hok0⟩ := ih
      set rawTbl0 := [base0.1]
      set nL := (ℓ + 1) / 2 + 1
      set nR := (ℓ + 2) / 2
      refine ⟨by simp [base0, hlen0], fun htrue => ?_⟩
      simp only [Bool.and_eq_true] at htrue
      obtain ⟨hraw0, hsc0, _⟩ := hok0 htrue.1.1.1
      have hraw0T : ∀ r ≤ 0, ∀ k ≤ ℓ + r,
          ((rawTbl0.getD r []).getD k TM2.zero).Mem S h
            (fun t => mixTable ((ℓ : ℝ) + 1 + t) ℓ δ 0 (r : ℤ) (mixSlot ℓ (r : ℤ) k)) := by
        intro r hr k hk; obtain rfl : r = 0 := by omega
        simpa [rawTbl0, mixRec] using hraw0 k hk
      have hgetRaw0 := mixTblGet_of_table (P := 0)
        (Tprev := fun t => mixTable ((ℓ : ℝ) + 1 + t) ℓ δ 0)
        rfl (fun t => mixTable_zero_outside ((ℓ : ℝ) + 1 + t) ℓ δ 0) hraw0T
      have hsc0T : ∀ r ≤ 0, ∀ k ≤ ℓ + r,
          ((base0.2.1.getD r []).getD k TM2.zero).Mem S h
            (fun t => tMixTableR ℓ δ 0 t (r : ℤ) (mixSlot ℓ (r : ℤ) k)) := by
        intro r hr k hk; obtain rfl : r = 0 := by omega
        simpa [tMixRecR] using hsc0 0 le_rfl k hk
      have hgetSc0 := mixTblGet_of_table (P := 0) (Tprev := tMixTableR ℓ δ 0) hlen0
        (tMixTableR_zero_outside hℓ δ 0) hsc0T
      -- Left k = 0 (unscaled → scaled)
      set mL0 := mixSlot ℓ 1 0
      have hgetRaw0_le : ∀ n' m' : ℤ, n' ≤ (1 + 1 : ℤ) - 2 →
          match mixTblGet rawTbl0 ℓ n' m' with
          | none => ∀ t, mixTable ((ℓ : ℝ) + 1 + t) ℓ δ 0 n' m' = 0
          | some v => v.Mem S h (fun t => mixTable ((ℓ : ℝ) + 1 + t) ℓ δ 0 n' m') :=
        fun n' m' hn' => hgetRaw0 n' m' (by omega)
      have hlowL0 := mixCasEqnLowerTM2_mem hS hh hΔ hδ hδ2 ℓ (N := (1 : ℤ) + 1)
        hgetRaw0_le (mL0 - 1)
      have hzL0 : (TM2.zero).Mem S h
          (fun t => mixTable ((ℓ : ℝ) + 1 + t) ℓ δ 0 1 (mL0 - 2)) := by
        have hz : ∀ t, mixTable ((ℓ : ℝ) + 1 + t) ℓ δ 0 1 (mL0 - 2) = 0 := fun t =>
          mixTable_zero_outside _ _ _ _ _ _ (Or.inr (Or.inl (by omega)))
        simp_rw [hz]; exact TM2.mem_zero S h
      have ht5L0 := mixTermAffineTM2_mem hS hh hΔ hδ hδ2 ℓ 1 (mL0 - 2) (-2) 0 0 0 (-2) (-4) hzL0
      have hrhsL0 : (mixCasEqnLeftTM2 S hS_I ΔTM δI δ2I ℓ rawTbl0 TM2.zero 1 mL0).Mem S h
          (fun t => mixCasEqn ((ℓ : ℝ) + 1 + t) ℓ δ (mixTable ((ℓ : ℝ) + 1 + t) ℓ δ 0)
            (1 + 1) (mL0 - 1)) := by
        refine (TM2.mem_add ht5L0 hlowL0).congr fun t => ?_
        rw [mixCasEqn_split_lower]
        have h10 : mixTable ((ℓ : ℝ) + 1 + t) ℓ δ 0 1 mL0 = 0 :=
          mixTable_zero_outside _ _ _ _ _ _ (Or.inr (Or.inl (by omega)))
        have i1 : (1 + 1 : ℤ) - 1 = 1 := by omega
        have i2 : mL0 - 1 + 1 = mL0 := by omega
        have i3 : mL0 - 1 - 1 = mL0 - 2 := by omega
        rw [i1, i2, i3]
        have ht1 : mixTerm ((ℓ : ℝ) + 1 + t) ℓ δ (mixTable ((ℓ : ℝ) + 1 + t) ℓ δ 0)
            1 mL0 2 0 0 0 8 4 = 0 := by simp [mixTerm, h10]
        rw [ht1, zero_add]; norm_num
      have hpivL0 := eqPivotLTM2_mem hS hΔ ℓ 1 mL0
      have hokL0_t : (eqPivotLTM2 S ΔTM ℓ 1 mL0).c0.neZero = true ∧
          ((eqPivotLTM2 S ΔTM ℓ 1 mL0).range S hS_I).neZero = true := htrue.1.1.2
      set raw1_0 := (mixCasEqnLeftTM2 S hS_I ΔTM δI δ2I ℓ rawTbl0 TM2.zero 1 mL0).neg.div S hS_I
        (eqPivotLTM2 S ΔTM ℓ 1 mL0)
      have hraw1_0 : raw1_0.Mem S h
          (fun t => mixFillLeft ((ℓ : ℝ) + 1 + t) ℓ δ (mixTable ((ℓ : ℝ) + 1 + t) ℓ δ 0) 1 1 1
            mL0) := by
        have hd := TM2.mem_div hS hh (TM2.mem_neg hrhsL0) hpivL0 hokL0_t.1 hokL0_t.2
        exact hd.congr fun t => by simp [mixFillLeft, mixStep, mL0, mixPivot_eq_eqPivotL]
      set sc1_0 := tTM.mul S hS_I raw1_0
      have hsc1_0 : sc1_0.Mem S h
          (fun t => t * mixFillLeft ((ℓ : ℝ) + 1 + t) ℓ δ (mixTable ((ℓ : ℝ) + 1 + t) ℓ δ 0)
            1 1 1 mL0) := TM2.mem_mul hS hh htTM hraw1_0
      -- Left k = 1 (mL1 = 1 - ℓ): smooth pole-cancelled value
      set mL1 := mixSlot ℓ 1 1
      have hgetRaw1_le : ∀ n' m' : ℤ, n' ≤ (1 + 1 : ℤ) - 2 →
          match mixTblGet rawTbl0 ℓ n' m' with
          | none => ∀ t, mixFillLeft ((ℓ : ℝ) + 1 + t) ℓ δ
              (mixTable ((ℓ : ℝ) + 1 + t) ℓ δ 0) 1 1 n' m' = 0
          | some v => v.Mem S h (fun t => mixFillLeft ((ℓ : ℝ) + 1 + t) ℓ δ
              (mixTable ((ℓ : ℝ) + 1 + t) ℓ δ 0) 1 1 n' m') := by
        intro n' m' hn'
        have hne : n' ≠ 1 := by omega
        have hg := hgetRaw0_le n' m' hn'
        cases hq : mixTblGet rawTbl0 ℓ n' m' with
        | none => rw [hq] at hg; intro t; rw [mixFillLeft_other_level _ _ _ _ _ _ hne]; exact hg t
        | some v =>
          rw [hq] at hg
          have hfn : (fun t => mixFillLeft ((ℓ : ℝ) + 1 + t) ℓ δ
                (mixTable ((ℓ : ℝ) + 1 + t) ℓ δ 0) 1 1 n' m') =
              fun t => mixTable ((ℓ : ℝ) + 1 + t) ℓ δ 0 n' m' :=
            funext fun t => mixFillLeft_other_level _ _ _ _ _ _ hne
          rw [hfn]; exact hg
      have hlowL1 := mixCasEqnLowerTM2_mem hS hh hΔ hδ hδ2 ℓ (N := (1 : ℤ) + 1)
        hgetRaw1_le (mL1 - 1)
      have hraw1_0' : raw1_0.Mem S h
          (fun t => mixFillLeft ((ℓ : ℝ) + 1 + t) ℓ δ (mixTable ((ℓ : ℝ) + 1 + t) ℓ δ 0) 1 1 1
            (mL1 - 2)) := by
        have hm2 : mL1 - 2 = mL0 := by simp only [mL1, mL0, mixSlot]; omega
        rw [hm2]; exact hraw1_0
      have ht5L1 := mixTermAffineTM2_mem hS hh hΔ hδ hδ2 ℓ 1 (mL1 - 2) (-2) 0 0 0 (-2) (-4) hraw1_0'
      have hrhsL1 : (mixCasEqnLeftTM2 S hS_I ΔTM δI δ2I ℓ rawTbl0 raw1_0 1 mL1).Mem S h
          (fun t => mixCasEqn ((ℓ : ℝ) + 1 + t) ℓ δ
            (mixFillLeft ((ℓ : ℝ) + 1 + t) ℓ δ (mixTable ((ℓ : ℝ) + 1 + t) ℓ δ 0) 1 1)
            2 (mL1 - 1)) := by
        refine (TM2.mem_add ht5L1 hlowL1).congr fun t => ?_
        rw [mixCasEqn_split_lower]
        have h11 : mixFillLeft ((ℓ : ℝ) + 1 + t) ℓ δ
            (mixTable ((ℓ : ℝ) + 1 + t) ℓ δ 0) 1 1 1 mL1 = 0 := by
          rw [mixFillLeft_same_level_spec _ _ _ _ _ _ _ (fun r hr => by
            simp [mL1, mixSlot]; omega)]
          exact mixTable_zero_outside _ _ _ _ _ _ (Or.inr (Or.inl (by omega)))
        have i1 : (2 : ℤ) - 1 = 1 := by omega
        have i2 : mL1 - 1 + 1 = mL1 := by omega
        have i3 : mL1 - 1 - 1 = mL1 - 2 := by omega
        rw [i1, i2, i3]
        have ht1 : mixTerm ((ℓ : ℝ) + 1 + t) ℓ δ (mixFillLeft ((ℓ : ℝ) + 1 + t) ℓ δ
            (mixTable ((ℓ : ℝ) + 1 + t) ℓ δ 0) 1 1) 1 mL1 2 0 0 0 8 4 = 0 := by
          simp [mixTerm, h11]
        rw [ht1, zero_add]; norm_num
      set sc1_1 := (mixCasEqnLeftTM2 S hS_I ΔTM δI δ2I ℓ rawTbl0 raw1_0 1 mL1).divNat 4
      have hsc1_1 : sc1_1.Mem S h (fun t => mixCasEqn ((ℓ : ℝ) + 1 + t) ℓ δ
          (mixFillLeft ((ℓ : ℝ) + 1 + t) ℓ δ (mixTable ((ℓ : ℝ) + 1 + t) ℓ δ 0) 1 1)
          2 (mL1 - 1) / 4) := by
        simpa using TM2.mem_divNat hS hrhsL1 (by omega : 0 < 4)
      -- Remaining left slots k = 2..nL-1
      let TL2R : ℝ → ℤ → ℤ → ℝ := fun t =>
        let Δ := (ℓ : ℝ) + 1 + t
        let rawL1 := mixFillLeft Δ ℓ δ (mixTable Δ ℓ δ 0) 1 1
        eqSet (eqSet (tMixTableR ℓ δ 0 t) 1 mL0 (t * rawL1 1 mL0)) 1 mL1
          (mixCasEqn Δ ℓ δ rawL1 2 (mL1 - 1) / 4)
      have hLrest := mixFillLeftTM2_from_spec hS hh hΔ hδ hδ2 ℓ (prevTbl := base0.2.1)
        (T0 := TL2R) 1 2 [sc1_1, sc1_0] rfl
        (fun n' m' hn' => by
          have hne : n' ≠ 1 := by omega
          have hg := hgetSc0 n' m' (by omega)
          cases hq : mixTblGet base0.2.1 ℓ n' m' with
          | none => rw [hq] at hg; intro t; simp [TL2R, eqSet, hne, hg t]
          | some v =>
            rw [hq] at hg
            have hfn : (fun t => TL2R t n' m') = fun t => tMixTableR ℓ δ 0 t n' m' :=
              funext fun t => by simp [TL2R, eqSet, hne]
            rw [hfn]; exact hg)
        (fun k hk => by
          match k with
          | 0 =>
            have hne : mL0 ≠ mL1 := by simp [mL0, mL1, mixSlot]; omega
            have hfn : (fun t => TL2R t 1 (mixSlot ℓ 1 0)) =
                fun t => t * mixFillLeft ((ℓ : ℝ) + 1 + t) ℓ δ (mixTable ((ℓ : ℝ) + 1 + t) ℓ δ 0)
                  1 1 1 mL0 := funext fun t => by simp [TL2R, eqSet, mL0, hne]
            rw [hfn]; simpa using hsc1_0
          | 1 =>
            have hfn : (fun t => TL2R t 1 (mixSlot ℓ 1 1)) =
                fun t => mixCasEqn ((ℓ : ℝ) + 1 + t) ℓ δ
                  (mixFillLeft ((ℓ : ℝ) + 1 + t) ℓ δ (mixTable ((ℓ : ℝ) + 1 + t) ℓ δ 0) 1 1)
                  2 (mL1 - 1) / 4 := funext fun t => by simp [TL2R, eqSet, mL1]
            rw [hfn]; simpa using hsc1_1)
        (fun m' hm' t => by
          have hne0 : m' ≠ mL0 := hm' 0 (by omega)
          have hne1 : m' ≠ mL1 := hm' 1 (by omega)
          simp only [TL2R, eqSet, true_and, hne1, hne0, ↓reduceIte]
          exact tMixTableR_zero_outside hℓ δ 0 t 1 m' (Or.inr (Or.inl (by omega))))
        (fun _ h0 => by omega) (nL - 2)
      obtain ⟨hlenL, hokL⟩ := hLrest
      obtain ⟨hmemL, hpivL⟩ := hokL htrue.1.2
      let TLR : ℝ → ℤ → ℤ → ℝ := fun t =>
        mixFillLeftFrom ((ℓ : ℝ) + 1 + t) ℓ δ (TL2R t) 1 2 (nL - 2)
      have hTLR_pos : ∀ t m', 0 < m' → TLR t 1 m' = 0 := by
        intro t m' hm'
        dsimp only [TLR]
        rw [mixFillLeftFrom_same_level_spec _ _ _ _ _ _ _ _ (fun r hr => by
          simp only [mixSlot]; omega)]
        have hne0 : m' ≠ mL0 := by simp only [mL0, mixSlot]; omega
        have hne1 : m' ≠ mL1 := by simp only [mL1, mixSlot]; omega
        simp only [TL2R, eqSet, true_and, hne1, hne0, ↓reduceIte]
        exact tMixTableR_zero_outside hℓ δ 0 t 1 m' (Or.inr (Or.inl (by omega)))
      -- Right r = 0 (mR0 = ℓ + 1): unscaled → scaled
      set mR0 := mixSlot ℓ 1 (ℓ + 1)
      have hlowR0 := mixCasEqnLowerTM2_mem hS hh hΔ hδ hδ2 ℓ (N := (1 : ℤ) + 1)
        hgetRaw0_le (mR0 + 1)
      have hzR0 : (TM2.zero).Mem S h
          (fun t => mixTable ((ℓ : ℝ) + 1 + t) ℓ δ 0 1 (mR0 + 2)) := by
        have hz : ∀ t, mixTable ((ℓ : ℝ) + 1 + t) ℓ δ 0 1 (mR0 + 2) = 0 := fun t =>
          mixTable_zero_outside _ _ _ _ _ _ (Or.inr (Or.inl (by omega)))
        simp_rw [hz]; exact TM2.mem_zero S h
      have ht1R0 := mixTermAffineTM2_mem hS hh hΔ hδ hδ2 ℓ 1 (mR0 + 2) 2 0 0 0 4 2 hzR0
      have hrhsR0 : (mixCasEqnRightTM2 S hS_I ΔTM δI δ2I ℓ rawTbl0 TM2.zero 1 mR0).Mem S h
          (fun t => mixCasEqn ((ℓ : ℝ) + 1 + t) ℓ δ (mixTable ((ℓ : ℝ) + 1 + t) ℓ δ 0)
            2 (mR0 + 1)) := by
        refine (TM2.mem_add ht1R0 hlowR0).congr fun t => ?_
        rw [mixCasEqn_split_lower]
        have h10 : mixTable ((ℓ : ℝ) + 1 + t) ℓ δ 0 1 mR0 = 0 :=
          mixTable_zero_outside _ _ _ _ _ _ (Or.inr (Or.inl (by omega)))
        have i1 : (2 : ℤ) - 1 = 1 := by omega
        have i2 : mR0 + 1 + 1 = mR0 + 2 := by omega
        have i3 : mR0 + 1 - 1 = mR0 := by omega
        rw [i1, i2, i3]
        have ht5 : mixTerm ((ℓ : ℝ) + 1 + t) ℓ δ (mixTable ((ℓ : ℝ) + 1 + t) ℓ δ 0)
            1 mR0 (-2) 0 0 0 (-4) (-8) = 0 := by simp [mixTerm, h10]
        rw [ht5, add_zero]; norm_num
      have hpivR0 := eqPivotRTM2_mem hS hΔ ℓ 1 mR0
      set raw1_top := (mixCasEqnRightTM2 S hS_I ΔTM δI δ2I ℓ rawTbl0 TM2.zero 1 mR0).neg.div S hS_I
        (eqPivotRTM2 S ΔTM ℓ 1 mR0)
      set sc1_top := tTM.mul S hS_I raw1_top
      set pivR0 := eqPivotRTM2 S ΔTM ℓ 1 mR0
      set okR0 := pivR0.c0.neZero && (pivR0.range S hS_I).neZero
      -- Split on nR ≤ 1 vs nR ≥ 2
      have hokR_flag := htrue.2
      by_cases hR1 : nR ≤ 1
      · simp only [hR1, ↓reduceIte] at hokR_flag ⊢
        have hokR0_t : pivR0.c0.neZero = true ∧ (pivR0.range S hS_I).neZero = true :=
          Bool.and_eq_true _ _ |>.mp hokR_flag
        have hraw1_top : raw1_top.Mem S h
            (fun t => mixFillRight ((ℓ : ℝ) + 1 + t) ℓ δ (mixTable ((ℓ : ℝ) + 1 + t) ℓ δ 0)
              1 1 1 mR0) := by
          have hd := TM2.mem_div hS hh (TM2.mem_neg hrhsR0) hpivR0 hokR0_t.1 hokR0_t.2
          exact hd.congr fun t => by
            simp [mixFillRight, mixStepRight, mR0, mixPivotRight_eq_eqPivotR]
        have hsc1_top : sc1_top.Mem S h
            (fun t => t * mixFillRight ((ℓ : ℝ) + 1 + t) ℓ δ (mixTable ((ℓ : ℝ) + 1 + t) ℓ δ 0)
              1 1 1 mR0) := TM2.mem_mul hS hh htTM hraw1_top
        refine ⟨hraw0, fun r hr k hk => ?_, fun t ht0 ht1 n hn1 hnle k hk => ?_⟩
        · by_cases hr0 : r = 0
          · subst hr0
            simp only [List.getD_eq_getElem?_getD,
              List.getElem?_append_left (by omega : 0 < base0.2.1.length)]
            simpa [List.getD_eq_getElem?_getD] using hsc0 0 le_rfl k hk
          · obtain rfl : r = 1 := by omega
            simp only [List.getD_eq_getElem?_getD,
              List.getElem?_append_right (by omega : base0.2.1.length ≤ 1), hlen0, Nat.sub_self,
              List.getElem?_cons_zero, Option.getD_some, Nat.cast_one]
            have ht1 : ∀ m', (fun t => tMixRecR ℓ δ t 1 m') =
                fun t => eqSet (TLR t) 1 mR0 (t * mixFillRight ((ℓ : ℝ) + 1 + t) ℓ δ
                  (mixTable ((ℓ : ℝ) + 1 + t) ℓ δ 0) 1 1 1 mR0) 1 m' := by
              intro m'; ext t
              have hR1' : (ℓ + 2) / 2 ≤ 1 := hR1
              dsimp only [tMixRecR, Int.toNat_one, tMixTableR]
              simp only [hR1', ↓reduceIte]; rfl
            rw [ht1]
            by_cases hkL : k < nL
            · rw [List.getElem?_append_left (by simp [hlenL]; omega)]
              have hne : mixSlot ℓ 1 k ≠ mR0 := by simp [mR0, mixSlot]; omega
              have h1 := hmemL k (by omega)
              simp only [List.getD_eq_getElem?_getD] at h1
              exact h1.congr fun t => by simp [eqSet, hne, TLR]
            · have hkR : k = ℓ + 1 := by omega
              subst hkR
              rw [List.getElem?_append_right (by simp [hlenL]; omega), List.length_reverse, hlenL,
                show ℓ + 1 - (2 + (nL - 2)) = 0 by omega, List.getElem?_cons_zero, Option.getD_some]
              exact hsc1_top.congr fun t => by simp [eqSet, mR0]
        · obtain rfl : n = 1 := by omega
          simp only [Nat.cast_one]
          by_cases hm : mixSlot ℓ 1 k ≤ 0
          · rw [mixPivotSym_of_nonpos hm]
            by_cases hk0 : k = 0
            · subst hk0
              exact SInterval.ne_zero_of_neZero hS
                (TM2.mem_range hS hh hpivL0 (le_of_lt ht0) ht1) hokL0_t.2
            · by_cases hk1 : k = 1
              · subst hk1
                have hp : mixPivot ((ℓ : ℝ) + 1 + t) ℓ 1 (mixSlot ℓ 1 1) = -4 * t := by
                  simp only [mixPivot, mixSlot]; push_cast; ring
                rw [hp]; linarith
              · exact hpivL (k - 2) (by simp only [mixSlot] at hm; omega) t (le_of_lt ht0) ht1
                  |> fun h => by simpa [show 2 + (k - 2) = k by omega] using h
          · rw [mixPivotSym_of_pos hm]
            have hkR : k = ℓ + 1 := by simp only [mixSlot] at hm; omega
            subst hkR
            exact SInterval.ne_zero_of_neZero hS
              (TM2.mem_range hS hh hpivR0 (le_of_lt ht0) ht1) hokR0_t.2
      · simp only [hR1, ↓reduceIte] at hokR_flag ⊢
        simp only [Bool.and_eq_true] at hokR_flag
        have hokR0_t : pivR0.c0.neZero = true ∧ (pivR0.range S hS_I).neZero = true :=
          Bool.and_eq_true _ _ |>.mp hokR_flag.1
        have hraw1_top : raw1_top.Mem S h
            (fun t => mixFillRight ((ℓ : ℝ) + 1 + t) ℓ δ (mixTable ((ℓ : ℝ) + 1 + t) ℓ δ 0)
              1 1 1 mR0) := by
          have hd := TM2.mem_div hS hh (TM2.mem_neg hrhsR0) hpivR0 hokR0_t.1 hokR0_t.2
          exact hd.congr fun t => by
            simp [mixFillRight, mixStepRight, mR0, mixPivotRight_eq_eqPivotR]
        have hsc1_top : sc1_top.Mem S h
            (fun t => t * mixFillRight ((ℓ : ℝ) + 1 + t) ℓ δ (mixTable ((ℓ : ℝ) + 1 + t) ℓ δ 0)
              1 1 1 mR0) := TM2.mem_mul hS hh htTM hraw1_top
        set mR1 := mixSlot ℓ 1 ℓ
        have hgetRawR1_le : ∀ n' m' : ℤ, n' ≤ (1 + 1 : ℤ) - 2 →
            match mixTblGet rawTbl0 ℓ n' m' with
            | none => ∀ t, mixFillRight ((ℓ : ℝ) + 1 + t) ℓ δ
                (mixTable ((ℓ : ℝ) + 1 + t) ℓ δ 0) 1 1 n' m' = 0
            | some v => v.Mem S h (fun t => mixFillRight ((ℓ : ℝ) + 1 + t) ℓ δ
                (mixTable ((ℓ : ℝ) + 1 + t) ℓ δ 0) 1 1 n' m') := by
          intro n' m' hn'
          have hne : n' ≠ 1 := by omega
          have hg := hgetRaw0_le n' m' hn'
          cases hq : mixTblGet rawTbl0 ℓ n' m' with
          | none =>
            rw [hq] at hg; intro t
            rw [mixFillRight_other_level _ _ _ _ _ _ hne]; exact hg t
          | some v =>
            rw [hq] at hg
            have hfn : (fun t => mixFillRight ((ℓ : ℝ) + 1 + t) ℓ δ
                  (mixTable ((ℓ : ℝ) + 1 + t) ℓ δ 0) 1 1 n' m') =
                fun t => mixTable ((ℓ : ℝ) + 1 + t) ℓ δ 0 n' m' :=
              funext fun t => mixFillRight_other_level _ _ _ _ _ _ hne
            rw [hfn]; exact hg
        have hlowR1 := mixCasEqnLowerTM2_mem hS hh hΔ hδ hδ2 ℓ (N := (1 : ℤ) + 1)
          hgetRawR1_le (mR1 + 1)
        have hraw1_top' : raw1_top.Mem S h
            (fun t => mixFillRight ((ℓ : ℝ) + 1 + t) ℓ δ (mixTable ((ℓ : ℝ) + 1 + t) ℓ δ 0)
              1 1 1 (mR1 + 2)) := by
          have hm2 : mR1 + 2 = mR0 := by simp only [mR1, mR0, mixSlot]; omega
          rw [hm2]; exact hraw1_top
        have ht1R1 := mixTermAffineTM2_mem hS hh hΔ hδ hδ2 ℓ 1 (mR1 + 2) 2 0 0 0 4 2 hraw1_top'
        have hrhsR1 : (mixCasEqnRightTM2 S hS_I ΔTM δI δ2I ℓ rawTbl0 raw1_top 1 mR1).Mem S h
            (fun t => mixCasEqn ((ℓ : ℝ) + 1 + t) ℓ δ
              (mixFillRight ((ℓ : ℝ) + 1 + t) ℓ δ (mixTable ((ℓ : ℝ) + 1 + t) ℓ δ 0) 1 1)
              2 (mR1 + 1)) := by
          refine (TM2.mem_add ht1R1 hlowR1).congr fun t => ?_
          rw [mixCasEqn_split_lower]
          have h11 : mixFillRight ((ℓ : ℝ) + 1 + t) ℓ δ
              (mixTable ((ℓ : ℝ) + 1 + t) ℓ δ 0) 1 1 1 mR1 = 0 := by
            rw [mixFillRight_same_level_spec _ _ _ _ _ _ _ (fun r hr => by
              simp [mR1, mixSlot]; omega)]
            exact mixTable_zero_outside _ _ _ _ _ _ (Or.inr (Or.inl (by omega)))
          have i1 : (2 : ℤ) - 1 = 1 := by omega
          have i2 : mR1 + 1 + 1 = mR1 + 2 := by omega
          have i3 : mR1 + 1 - 1 = mR1 := by omega
          rw [i1, i2, i3]
          have ht5 : mixTerm ((ℓ : ℝ) + 1 + t) ℓ δ (mixFillRight ((ℓ : ℝ) + 1 + t) ℓ δ
              (mixTable ((ℓ : ℝ) + 1 + t) ℓ δ 0) 1 1) 1 mR1 (-2) 0 0 0 (-4) (-8) = 0 := by
            simp [mixTerm, h11]
          rw [ht5, add_zero]; norm_num
        set sc1_r1 := (mixCasEqnRightTM2 S hS_I ΔTM δI δ2I ℓ rawTbl0 raw1_top 1 mR1).neg.divNat 4
        have hsc1_r1 : sc1_r1.Mem S h (fun t => -(mixCasEqn ((ℓ : ℝ) + 1 + t) ℓ δ
            (mixFillRight ((ℓ : ℝ) + 1 + t) ℓ δ (mixTable ((ℓ : ℝ) + 1 + t) ℓ δ 0) 1 1)
            2 (mR1 + 1)) / 4) := by
          simpa using TM2.mem_divNat hS (TM2.mem_neg hrhsR1) (by omega : 0 < 4)
        let TR2R : ℝ → ℤ → ℤ → ℝ := fun t =>
          let Δ := (ℓ : ℝ) + 1 + t
          let rawR1 := mixFillRight Δ ℓ δ (mixTable Δ ℓ δ 0) 1 1
          eqSet (eqSet (TLR t) 1 mR0 (t * rawR1 1 mR0)) 1 mR1
            (-(mixCasEqn Δ ℓ δ rawR1 2 (mR1 + 1)) / 4)
        have hRrest := mixFillRightTM2_from_spec hS hh hΔ hδ hδ2 ℓ (prevTbl := base0.2.1)
          (T0 := TR2R) 1 2 [sc1_r1, sc1_top] rfl
          (fun n' m' hn' => by
            have hne : n' ≠ 1 := by omega
            have hg := hgetSc0 n' m' (by omega)
            have hTR2_other : ∀ t, TR2R t n' m' = tMixTableR ℓ δ 0 t n' m' := fun t => by
              simp only [TR2R, eqSet, hne, false_and, ↓reduceIte, TLR]
              rw [mixFillLeftFrom_other_level _ _ _ _ _ _ _ hne]
              simp [TL2R, eqSet, hne]
            cases hq : mixTblGet base0.2.1 ℓ n' m' with
            | none => rw [hq] at hg; intro t; rw [hTR2_other, hg t]
            | some v =>
              rw [hq] at hg
              have hfn : (fun t => TR2R t n' m') = fun t => tMixTableR ℓ δ 0 t n' m' :=
                funext hTR2_other
              rw [hfn]; exact hg)
          (fun idx hidx => by
            match idx with
            | 0 =>
              refine hsc1_r1.congr fun t => ?_
              simp only [Nat.cast_one, TR2R, show ℓ + 1 - (2 - 1 - 0) = ℓ by omega,
                show mixSlot ℓ 1 ℓ = mR1 from rfl, eqSet, and_self, ↓reduceIte]
            | 1 =>
              have hne : mR0 ≠ mR1 := by simp only [mR0, mR1, mixSlot]; omega
              refine hsc1_top.congr fun t => ?_
              simp only [Nat.cast_one, TR2R, show ℓ + 1 - (2 - 1 - 1) = ℓ + 1 by omega,
                show mixSlot ℓ 1 (ℓ + 1) = mR0 from rfl, eqSet, true_and, hne, and_self,
                ↓reduceIte])
          (fun m' hm'pos hm' t => by
            have hne0 : m' ≠ mR0 := by simpa [Nat.cast_one, mR0] using hm' 0 (by omega)
            have hne1 : m' ≠ mR1 := by simpa [Nat.cast_one, mR1] using hm' 1 (by omega)
            simp only [Nat.cast_one, TR2R, eqSet, true_and, hne1, hne0, ↓reduceIte]
            exact hTLR_pos t m' hm'pos)
          (nR - 2) (by omega)
        obtain ⟨hlenR, hokR⟩ := hRrest
        obtain ⟨hmemR, hpivR⟩ := hokR hokR_flag.2
        refine ⟨hraw0, fun r hr k hk => ?_, fun t ht0 ht1 n hn1 hnle k hk => ?_⟩
        · by_cases hr0 : r = 0
          · subst hr0
            simp only [List.getD_eq_getElem?_getD,
              List.getElem?_append_left (by omega : 0 < base0.2.1.length)]
            simpa [List.getD_eq_getElem?_getD] using hsc0 0 le_rfl k hk
          · obtain rfl : r = 1 := by omega
            simp only [List.getD_eq_getElem?_getD,
              List.getElem?_append_right (by omega : base0.2.1.length ≤ 1), hlen0, Nat.sub_self,
              List.getElem?_cons_zero, Option.getD_some, Nat.cast_one]
            have ht1 : ∀ m', (fun t => tMixRecR ℓ δ t 1 m') =
                fun t => mixFillRightFrom ((ℓ : ℝ) + 1 + t) ℓ δ (TR2R t) 1 2 (nR - 2) 1 m' := by
              intro m'; ext t
              have hR1' : ¬ ((ℓ + 2) / 2 ≤ 1) := hR1
              dsimp only [tMixRecR, Int.toNat_one, tMixTableR]
              simp only [hR1', ↓reduceIte]; rfl
            rw [ht1]
            by_cases hkL : k < nL
            · rw [List.getElem?_append_left (by simp [hlenL]; omega)]
              have hneR : ∀ j < nR - 2,
                  mixSlot ℓ 1 k ≠ mixSlot ℓ 1 (ℓ + (1 : ℤ).toNat - (2 + j)) := by
                intro j hj; simp only [mixSlot, Int.toNat_one]; omega
              have hne1 : mixSlot ℓ 1 k ≠ mR1 := by simp [mR1, mixSlot]; omega
              have hne0 : mixSlot ℓ 1 k ≠ mR0 := by simp [mR0, mixSlot]; omega
              have hfn : (fun t => mixFillRightFrom ((ℓ : ℝ) + 1 + t) ℓ δ (TR2R t) 1 2 (nR - 2) 1
                    (mixSlot ℓ 1 k)) = fun t => TLR t 1 (mixSlot ℓ 1 k) := by
                ext t
                rw [mixFillRightFrom_same_level_spec _ _ _ _ _ _ _ _ hneR]
                simp [TR2R, eqSet, hne1, hne0]
              rw [hfn]
              simpa [List.getD_eq_getElem?_getD, TLR] using hmemL k (by omega)
            · rw [List.getElem?_append_right (by simp [hlenL]; omega), List.length_reverse, hlenL]
              have hidx : k - (2 + (nL - 2)) < 2 + (nR - 2) := by omega
              have hslot : mixSlot ℓ 1 k =
                  mixSlot ℓ 1 (ℓ + 1 - (2 + (nR - 2) - 1 - (k - (2 + (nL - 2))))) := by
                simp only [mixSlot, nL, nR]; omega
              rw [hslot]
              simpa [List.getD_eq_getElem?_getD, Nat.cast_one] using
                hmemR (k - (2 + (nL - 2))) hidx
        · obtain rfl : n = 1 := by omega
          simp only [Nat.cast_one]
          by_cases hm : mixSlot ℓ 1 k ≤ 0
          · rw [mixPivotSym_of_nonpos hm]
            by_cases hk0 : k = 0
            · subst hk0
              exact SInterval.ne_zero_of_neZero hS
                (TM2.mem_range hS hh hpivL0 (le_of_lt ht0) ht1) hokL0_t.2
            · by_cases hk1 : k = 1
              · subst hk1
                have hp : mixPivot ((ℓ : ℝ) + 1 + t) ℓ 1 (mixSlot ℓ 1 1) = -4 * t := by
                  simp only [mixPivot, mixSlot]; push_cast; ring
                rw [hp]; linarith
              · exact hpivL (k - 2) (by simp only [mixSlot] at hm; omega) t (le_of_lt ht0) ht1
                  |> fun h => by simpa [show 2 + (k - 2) = k by omega] using h
          · rw [mixPivotSym_of_pos hm]
            by_cases hkR0 : k = ℓ + 1
            · subst hkR0
              exact SInterval.ne_zero_of_neZero hS
                (TM2.mem_range hS hh hpivR0 (le_of_lt ht0) ht1) hokR0_t.2
            · by_cases hkR1 : k = ℓ
              · rw [hkR1]
                have hp : mixPivotRight ((ℓ : ℝ) + 1 + t) ℓ 1 (mixSlot ℓ 1 ℓ) = 4 * t := by
                  simp only [mixPivotRight, mixSlot]; push_cast; ring
                rw [hp]; linarith
              · have hr : ℓ + 1 - k - 2 < nR - 2 := by simp only [mixSlot] at hm; omega
                have hkeq : ℓ + 1 - (2 + (ℓ + 1 - k - 2)) = k := by omega
                simpa [hkeq, Nat.cast_one] using hpivR (ℓ + 1 - k - 2) hr t (le_of_lt ht0) ht1
    | succ K' =>
      change let res := tMixTableTM2 S hS_I ℓ δI δ2I (K' + 2)
        res.2.1.length = K' + 2 + 1 ∧ _
      rw [tMixTableTM2]
      simp only [TM2.strictList_eq, TM2.strictTable_eq]
      rw [show TM2.var S (SInterval.ofInt S ((ℓ + 1 : ℕ) : ℤ)) = ΔTM from rfl]
      set prev := tMixTableTM2 S hS_I ℓ δI δ2I (K' + 1)
      obtain ⟨hlenP, hokP⟩ := ih
      refine ⟨by simp [prev, hlenP], fun htrue => ?_⟩
      simp only [Bool.and_eq_true] at htrue
      obtain ⟨hraw0, hmemPrev, hpivPrev⟩ := hokP htrue.1
      have hmemPrevT : ∀ r ≤ K' + 1, ∀ k ≤ ℓ + r,
          ((prev.2.1.getD r []).getD k TM2.zero).Mem S h
            (fun t => tMixTableR ℓ δ (K' + 1) t (r : ℤ) (mixSlot ℓ (r : ℤ) k)) := by
        intro r hr k hk
        have hfn : (fun t => tMixTableR ℓ δ (K' + 1) t (r : ℤ) (mixSlot ℓ (r : ℤ) k)) =
            fun t => tMixRecR ℓ δ t (r : ℤ) (mixSlot ℓ (r : ℤ) k) := by
          ext t
          rw [tMixRecR, Int.toNat_natCast, tMixTableR_stable ℓ δ t r (K' + 1) hr _ _ (by omega)]
        rw [hfn]; exact hmemPrev r hr k hk
      have hstep := mixLevelSymTM2_from_spec hS hh hΔ hδ hδ2 hlenP
        (tMixTableR_zero_outside hℓ δ (K' + 1)) hmemPrevT htrue.2
      refine ⟨hraw0, fun r hr k hk => ?_, fun t ht0 ht1 n hn1 hnle k hk => ?_⟩
      · by_cases hrP : r ≤ K' + 1
        · have hlt : r < prev.2.1.length := by omega
          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
          simpa [List.getD_eq_getElem?_getD] using hmemPrev r hrP k hk
        · obtain rfl : r = K' + 2 := by omega
          simp only [List.getD_eq_getElem?_getD,
            List.getElem?_append_right (by omega : prev.2.1.length ≤ K' + 2), hlenP, Nat.sub_self,
            List.getElem?_cons_zero, Option.getD_some]
          have hfn : (fun t => tMixRecR ℓ δ t ((K' + 2 : ℕ) : ℤ)
                (mixSlot ℓ ((K' + 2 : ℕ) : ℤ) k)) =
              fun t => mixFillSym ((ℓ : ℝ) + 1 + t) ℓ δ (tMixTableR ℓ δ (K' + 1) t)
                ((K' + 2 : ℕ) : ℤ) ((K' + 2 : ℕ) : ℤ) (mixSlot ℓ ((K' + 2 : ℕ) : ℤ) k) := by
            ext t; rw [tMixRecR, Int.toNat_natCast, tMixTableR]
          rw [hfn]
          have h1 := hstep.1 k hk
          simp only [List.getD_eq_getElem?_getD] at h1
          exact h1
      · by_cases hnP : n ≤ K' + 1
        · exact hpivPrev t ht0 ht1 n hn1 hnP k hk
        · obtain rfl : n = K' + 2 := by omega
          exact hstep.2 k hk t (le_of_lt ht0) ht1

theorem mixLevelSumTM2_mem {S : ℕ} (hS : 0 < S) {hS_I : SInterval} {h : ℝ}
    (hh : hS_I.Mem S h) {ΔTM : TM2} {ΔR : ℝ → ℝ} {δI δ2I : SInterval} {δ : ℝ}
    (hΔ : ΔTM.Mem S h ΔR) (hδ : δI.Mem S δ) (hδ2 : δ2I.Mem S (δ ^ 2)) {ℓ K : ℕ}
    (hok : (mixTableTM2 S hS_I ℓ ΔTM δI δ2I K).2 = true) {r : ℕ} (hr : r ≤ K) :
    (mixLevelSumTM2 (mixTableTM2 S hS_I ℓ ΔTM δI δ2I K).1 ℓ r).Mem S h
      (fun t => mixLevelSum (ΔR t) ℓ δ r) := by
  have hmem := ((mixTableTM2_spec hS hh hΔ hδ hδ2 ℓ K).2 hok).1 r hr
  have hs := TM2.mem_sumRange (ℓ + r + 1) _ _ fun k hk => hmem k (by omega)
  have hfn : (fun t => mixLevelSum (ΔR t) ℓ δ r) =
      fun t => ∑ k ∈ Finset.range (ℓ + r + 1), mixRec (ΔR t) ℓ δ (r : ℤ) (mixSlot ℓ (r : ℤ) k) := by
    ext t; unfold mixLevelSum mixSlot; rfl
  rw [hfn]; exact hs

theorem mixRpCoeffTM2_mem {S : ℕ} (hS : 0 < S) {hS_I : SInterval} {h : ℝ}
    (hh : hS_I.Mem S h) {ΔTM : TM2} {ΔR : ℝ → ℝ} {δI δ2I : SInterval} {δ : ℝ}
    (hΔ : ΔTM.Mem S h ΔR) (hδ : δI.Mem S δ) (hδ2 : δ2I.Mem S (δ ^ 2)) {ℓ K : ℕ}
    (hok : (mixTableTM2 S hS_I ℓ ΔTM δI δ2I K).2 = true) {k : ℕ} (hk : k ≤ K) :
    (mixRpCoeffTM2 S (rpPrefListI S δI K) (mixTableTM2 S hS_I ℓ ΔTM δI δ2I K).1 ℓ k).Mem S h
      (fun t => mixRpCoeff (ΔR t) ℓ δ k) := by
  have hpref := (rpPrefListI_spec hS hδ K).2
  have hs := TM2.mem_sumRange (k + 1) _ _ fun i hi =>
    TM2.mem_smulI hS (hpref (k - i) (by omega))
      (mixLevelSumTM2_mem hS hh hΔ hδ hδ2 hok (by omega : i ≤ K))
  simpa [mixRpCoeffTM2, mixRpCoeff] using hs

theorem tMixLevelSumTM2_mem {S : ℕ} (hS : 0 < S) {hS_I : SInterval} {h : ℝ}
    (hh : hS_I.Mem S h) {δI δ2I : SInterval} {δ : ℝ}
    (hδ : δI.Mem S δ) (hδ2 : δ2I.Mem S (δ ^ 2)) {ℓ K : ℕ} (hℓ : 1 ≤ ℓ)
    (hok : (tMixTableTM2 S hS_I ℓ δI δ2I K).2.2 = true) {r : ℕ} (hr : r ≤ K) :
    (mixLevelSumTM2 (tMixTableTM2 S hS_I ℓ δI δ2I K).2.1 ℓ r).Mem S h
      (fun t => tMixLevelSumR ℓ δ t r) := by
  have hmem := ((tMixTableTM2_spec hS hh hδ hδ2 hℓ K).2 hok).2.1 r hr
  have hs := TM2.mem_sumRange (ℓ + r + 1) _ _ fun k hk => hmem k (by omega)
  simpa [mixLevelSumTM2, tMixLevelSumR] using hs

theorem tMixRpCoeffTM2_mem {S : ℕ} (hS : 0 < S) {hS_I : SInterval} {h : ℝ}
    (hh : hS_I.Mem S h) {δI δ2I : SInterval} {δ : ℝ}
    (hδ : δI.Mem S δ) (hδ2 : δ2I.Mem S (δ ^ 2)) {ℓ K : ℕ} (hℓ : 1 ≤ ℓ)
    (hok : (tMixTableTM2 S hS_I ℓ δI δ2I K).2.2 = true) {k : ℕ} (hk : k ≤ K) :
    (mixRpCoeffTM2 S (rpPrefListI S δI K) (tMixTableTM2 S hS_I ℓ δI δ2I K).2.1 ℓ k).Mem S h
      (fun t => tMixRpCoeffR ℓ δ t k) := by
  have hpref := (rpPrefListI_spec hS hδ K).2
  have hs := TM2.mem_sumRange (k + 1) _ _ fun i hi =>
    TM2.mem_smulI hS (hpref (k - i) (by omega))
      (tMixLevelSumTM2_mem hS hh hδ hδ2 hℓ hok (by omega : i ≤ K))
  simpa [mixRpCoeffTM2, tMixRpCoeffR] using hs

end RadialHeadTM2

/-! ## D. Full 2D-Rectangle Exclusion Certifier (`FullRectExclusionCert`) -/

section FullRectExclusionCert

/-- `TM2` reflection of `casimir3d (ΔR t) ℓ = Δ(t) (Δ(t) - 3) + ℓ (ℓ + 1)`. -/
def casimir3dTM2 (S : ℕ) (hS_I : SInterval) (ΔTM : TM2) (ℓ : ℕ) : TM2 :=
  (ΔTM.mul S hS_I (ΔTM.sub (TM2.ofInt S 3))).add (TM2.ofInt S ((ℓ * (ℓ + 1) : ℕ) : ℤ))

theorem casimir3dTM2_mem {S : ℕ} (hS : 0 < S) {hS_I : SInterval} {h : ℝ}
    (hh : hS_I.Mem S h) {ΔTM : TM2} {ΔR : ℝ → ℝ} (hΔ : ΔTM.Mem S h ΔR) (ℓ : ℕ) :
    (casimir3dTM2 S hS_I ΔTM ℓ).Mem S h (fun t => casimir3d (ΔR t) ℓ) := by
  have h1 := TM2.mem_mul hS hh hΔ (TM2.mem_sub hΔ (TM2.mem_ofInt hS h 3))
  have h2 := TM2.mem_ofInt hS h ((ℓ * (ℓ + 1) : ℕ) : ℤ)
  exact (TM2.mem_add h1 h2).congr fun t => by
    unfold casimir3d; push_cast; ring

theorem eqLevelSum_spin0_zero (Δ : ℝ) : eqLevelSum Δ 0 0 = 1 := by
  simp [eqLevelSum, eqRec, eqTable, eqFillL, eqSet]

theorem mixRpCoeff_spin0_zero (Δ δ : ℝ) : mixRpCoeff Δ 0 δ 0 = 1 := by
  simp [mixRpCoeff, rpPref, mixLevelSum, mixRec, mixTable, mixFillLeft, mixStep, mixSlot]

private theorem derivKeysOdd_le (L : ℕ) : ∀ nm ∈ derivKeysOdd L, 2 * nm.1 + nm.2 ≤ L := by
  intro nm hnm
  unfold derivKeysOdd at hnm
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter] at hnm
  rcases hnm with ⟨n, hn, m, ⟨hm, _⟩, rfl⟩
  omega

private theorem derivKeysEven_le (L : ℕ) : ∀ nm ∈ derivKeysEven L, 2 * nm.1 + nm.2 ≤ L := by
  intro nm hnm
  unfold derivKeysEven at hnm
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter] at hnm
  rcases hnm with ⟨n, hn, m, ⟨hm, _⟩, rfl⟩
  omega

private theorem avg_rect_bounds {sLoN sHiN eLoN eHiN : ℤ} {Dr : ℕ} (hDr : 0 < Dr) {ds de : ℝ}
    (hs0 : (sLoN : ℝ) / (Dr : ℝ) ≤ ds) (hs1 : ds ≤ (sHiN : ℝ) / (Dr : ℝ))
    (he0 : (eLoN : ℝ) / (Dr : ℝ) ≤ de) (he1 : de ≤ (eHiN : ℝ) / (Dr : ℝ)) :
    ((sLoN + eLoN : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ) ≤ (ds + de) / 2 ∧
    (ds + de) / 2 ≤ ((sHiN + eHiN : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ) := by
  have hDrR : (0 : ℝ) < (Dr : ℝ) := by exact_mod_cast hDr
  have h1 : ((sLoN + eLoN : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ) =
      ((sLoN : ℝ) / (Dr : ℝ) + (eLoN : ℝ) / (Dr : ℝ)) / 2 := by
    push_cast; field_simp [hDrR.ne']
  have h2 : ((sHiN + eHiN : ℤ) : ℝ) / ((2 * Dr : ℕ) : ℝ) =
      ((sHiN : ℝ) / (Dr : ℝ) + (eHiN : ℝ) / (Dr : ℝ)) / 2 := by
    push_cast; field_simp [hDrR.ne']
  constructor <;> linarith

/-- General extended-cone containment for any nonnegative scalar `ℓ = 0` (including the isolated
`σ, ε` scalars with `Δ ∈ (1/2, 3)` where `C = Δ(Δ - 3) ∈ [-9/4, 0]`): whenever
`8 * wStart * p0N^2 ≤ -9 * Dw * Dp^2`, `0 < p0N`, and `p0N / Dp ≤ p`, every `0 ≤ Δ ≤ p` satisfies
`2 * (wStart / Dw) * p² ≤ casimir3d Δ 0 ≤ 2 * p²`. -/
theorem casimir3d_scalar_in_extended_cone_gen {wStart p0N : ℤ} {Dw Dp : ℕ}
    (hDw : 0 < Dw) (hDp : 0 < Dp) (hp0 : 0 < p0N)
    (hbound : 8 * wStart * p0N ^ 2 ≤ -9 * (Dw : ℤ) * (Dp : ℤ) ^ 2)
    {Δ p : ℝ} (hΔ0 : 0 ≤ Δ) (hΔp : Δ ≤ p) (hp : (p0N : ℝ) / (Dp : ℝ) ≤ p) :
    2 * ((wStart : ℝ) / (Dw : ℝ)) * p ^ 2 ≤ casimir3d Δ 0 ∧ casimir3d Δ 0 ≤ 2 * p ^ 2 := by
  have hDwR : (0 : ℝ) < (Dw : ℝ) := by exact_mod_cast hDw
  have hDpR : (0 : ℝ) < (Dp : ℝ) := by exact_mod_cast hDp
  have hp0R : (0 : ℝ) < (p0N : ℝ) := by exact_mod_cast hp0
  have hboundR : 8 * (wStart : ℝ) * (p0N : ℝ) ^ 2 ≤ -9 * (Dw : ℝ) * (Dp : ℝ) ^ 2 := by
    exact_mod_cast hbound
  have hw_neg : (wStart : ℝ) ≤ 0 := by
    by_contra hpos; push Not at hpos
    have h1 : (0 : ℝ) < 8 * (wStart : ℝ) * (p0N : ℝ) ^ 2 := by positivity
    have h2 : -9 * (Dw : ℝ) * (Dp : ℝ) ^ 2 < 0 := by nlinarith [mul_pos hDwR (sq_pos_of_pos hDpR)]
    linarith
  have hp_pos : 0 < p := lt_of_lt_of_le (div_pos hp0R hDpR) hp
  have hp2 : ((p0N : ℝ) / (Dp : ℝ)) ^ 2 ≤ p ^ 2 := by nlinarith [div_pos hp0R hDpR]
  have hlow1 : 2 * ((wStart : ℝ) / (Dw : ℝ)) * p ^ 2 ≤
      2 * ((wStart : ℝ) / (Dw : ℝ)) * ((p0N : ℝ) / (Dp : ℝ)) ^ 2 := by
    have hcoef : 2 * ((wStart : ℝ) / (Dw : ℝ)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by norm_num) (div_nonpos_of_nonpos_of_nonneg hw_neg hDwR.le)
    nlinarith
  have hlow2 : 2 * ((wStart : ℝ) / (Dw : ℝ)) * ((p0N : ℝ) / (Dp : ℝ)) ^ 2 ≤ -(9 / 4 : ℝ) := by
    have hden : (0 : ℝ) < 4 * (Dw : ℝ) * (Dp : ℝ) ^ 2 := by positivity
    have hlhs : 2 * ((wStart : ℝ) / (Dw : ℝ)) * ((p0N : ℝ) / (Dp : ℝ)) ^ 2 =
        (8 * (wStart : ℝ) * (p0N : ℝ) ^ 2) / (4 * (Dw : ℝ) * (Dp : ℝ) ^ 2) := by
      field_simp [hDwR.ne', hDpR.ne']; ring
    have hrhs : -(9 / 4 : ℝ) = (-9 * (Dw : ℝ) * (Dp : ℝ) ^ 2) / (4 * (Dw : ℝ) * (Dp : ℝ) ^ 2) := by
      field_simp [hDwR.ne', hDpR.ne']
    rw [hlhs, hrhs]
    exact div_le_div_of_nonneg_right hboundR hden.le
  unfold casimir3d
  simp only [Nat.cast_zero, zero_add, zero_mul, add_zero]
  constructor
  · nlinarith [sq_nonneg (Δ - 3 / 2)]
  · nlinarith

/-! ### D.1. Identity Positivity on a 2D Rectangle (`checkIdRectI`) -/

/-- `SInterval` 2D Taylor table of the identity block `unitTaylor`. -/
def unitTableI (S L : ℕ) : List (List SInterval) :=
  (List.range (L / 2 + 1)).map fun n =>
    (List.range (L - 2 * n + 1)).map fun m =>
      if n = 0 ∧ m = 0 then SInterval.ofInt S 1 else SInterval.zero

theorem unitTableI_mem {S L : ℕ} (hS : 0 < S) {n m : ℕ} (hnm : 2 * n + m ≤ L) :
    (((unitTableI S L).getD n []).getD m SInterval.zero).Mem S (unitTaylor n m) := by
  unfold unitTableI unitTaylor
  rw [getD_map_range_poly _ (L / 2 + 1) _ n (by omega),
    getD_map_range_poly _ (L - 2 * n + 1) _ m (by omega)]
  split_ifs
  · simpa using SInterval.mem_ofInt hS 1
  · exact SInterval.mem_zero S

/-- Kernel-decidable shifted-polynomial identity positivity check on `[sLo, sHi] × [eLo, eHi]`. -/
def checkIdRectI (S L : ℕ) (αList : Fin 5 → List ℤ) (sLoN sHiN eLoN eHiN : ℤ) (Dr : ℕ) : Bool :=
  let uTab := unitTableI S L
  let keysO := derivKeysOdd L
  let keysE := derivKeysEven L
  let sMid := rectMidI S sLoN sHiN Dr
  let sDev := rectDevI S sLoN sHiN Dr
  let eMid := rectMidI S eLoN eHiN Dr
  let eDev := rectDevI S eLoN eHiN Dr
  let sigMid := rectMidI S (sLoN + eLoN) (sHiN + eHiN) (2 * Dr)
  let sigDev := rectDevI S (sLoN + eLoN) (sHiN + eHiN) (2 * Dr)
  let c0 := channelPairPolyI S L keysO (αList 0) sMid sDev uTab
  let c1 := channelPairPolyI S L keysO (αList 1) eMid eDev uTab
  let c3 := channelPairPolyI S L keysO (αList 3) sigMid sigDev uTab
  let c4 := channelPairPolyI S L keysE (αList 4) sigMid sigDev uTab
  (((c0.add c1).add c3).add c4).isPos

theorem mixedPairL_identity_pos_of_checkIdRectI {S L : ℕ} (hL : Odd L) (hS : 0 < S)
    {Dα : ℕ} (hDα : 0 < Dα) (αList : Fin 5 → List ℤ)
    {sLoN sHiN eLoN eHiN : ℤ} {Dr : ℕ} (hDr : 0 < Dr)
    (hid : checkIdRectI S L αList sLoN sHiN eLoN eHiN Dr = true)
    {ds de : ℝ}
    (hs0 : (sLoN : ℝ) / (Dr : ℝ) ≤ ds) (hs1 : ds ≤ (sHiN : ℝ) / (Dr : ℝ))
    (he0 : (eLoN : ℝ) / (Dr : ℝ) ≤ de) (he1 : de ≤ (eHiN : ℝ) / (Dr : ℝ)) :
    0 < mixedPairL (mixedVecOfIntList L Dα αList) (mixedIdentityVecL L hL ds de) := by
  have hDαR : (0 : ℝ) < (Dα : ℝ) := by exact_mod_cast hDα
  obtain ⟨hsig0, hsig1⟩ := avg_rect_bounds hDr hs0 hs1 he0 he1
  have hu : ∀ n m, 2 * n + m ≤ L →
      (((unitTableI S L).getD n []).getD m SInterval.zero).Mem S (unitTaylor n m) :=
    fun _ _ hnm => unitTableI_mem hS hnm
  have hc0 := channelPairPolyI_mem hS (derivKeysOdd L) (derivKeysOdd_le L) (αList 0)
    (mem_rectMidI hS sLoN sHiN hDr) (mem_rectDevI hS hDr hs0 hs1) hu
  have hc1 := channelPairPolyI_mem hS (derivKeysOdd L) (derivKeysOdd_le L) (αList 1)
    (mem_rectMidI hS eLoN eHiN hDr) (mem_rectDevI hS hDr he0 he1) hu
  have hc3 := channelPairPolyI_mem hS (derivKeysOdd L) (derivKeysOdd_le L) (αList 3)
    (mem_rectMidI hS (sLoN + eLoN) (sHiN + eHiN) (by omega : 0 < 2 * Dr))
    (mem_rectDevI hS (by omega : 0 < 2 * Dr) hsig0 hsig1) hu
  have hc4 := channelPairPolyI_mem hS (derivKeysEven L) (derivKeysEven_le L) (αList 4)
    (mem_rectMidI hS (sLoN + eLoN) (sHiN + eHiN) (by omega : 0 < 2 * Dr))
    (mem_rectDevI hS (by omega : 0 < 2 * Dr) hsig0 hsig1) hu
  have hsum := SInterval.mem_add (SInterval.mem_add (SInterval.mem_add hc0 hc1) hc3) hc4
  have hpos := SInterval.pos_of_isPos hS hsum hid
  have hds_eq : ((sLoN : ℝ) + (sHiN : ℝ)) / (2 * (Dr : ℝ)) +
      (ds - ((sLoN : ℝ) + (sHiN : ℝ)) / (2 * (Dr : ℝ))) = ds := by ring
  have hde_eq : ((eLoN : ℝ) + (eHiN : ℝ)) / (2 * (Dr : ℝ)) +
      (de - ((eLoN : ℝ) + (eHiN : ℝ)) / (2 * (Dr : ℝ))) = de := by ring
  have hsig_eq : (((sLoN + eLoN : ℤ) : ℝ) + ((sHiN + eHiN : ℤ) : ℝ)) / (2 * ((2 * Dr : ℕ) : ℝ)) +
      ((ds + de) / 2 -
        (((sLoN + eLoN : ℤ) : ℝ) + ((sHiN + eHiN : ℤ) : ℝ)) / (2 * ((2 * Dr : ℕ) : ℝ))) =
      (ds + de) / 2 := by ring
  rw [hds_eq, hde_eq, hsig_eq] at hpos
  have hscaled : (Dα : ℝ) * mixedPairL (mixedVecOfIntList L Dα αList)
      (mixedIdentityVecL L hL ds de) =
      ((∑ j : Fin (derivKeysOdd L).length,
          ((αList 0).getD j.1 0 : ℝ) *
            crossingDeriv ds unitTaylor ((derivKeysOdd L).get j).1 ((derivKeysOdd L).get j).2) +
        ∑ j : Fin (derivKeysOdd L).length,
          ((αList 1).getD j.1 0 : ℝ) *
            crossingDeriv de unitTaylor ((derivKeysOdd L).get j).1 ((derivKeysOdd L).get j).2) +
        (∑ j : Fin (derivKeysOdd L).length,
          ((αList 3).getD j.1 0 : ℝ) *
            crossingDeriv ((ds + de) / 2) unitTaylor ((derivKeysOdd L).get j).1
              ((derivKeysOdd L).get j).2) +
        ∑ j : Fin (derivKeysEven L).length,
          ((αList 4).getD j.1 0 : ℝ) *
            crossingDeriv ((ds + de) / 2) unitTaylor ((derivKeysEven L).get j).1
              ((derivKeysEven L).get j).2 := by
    unfold mixedPairL
    rw [Fin.sum_univ_five]
    simp only [mixedIdentityVecL, mixedVecOfIntList, oddCrossingVecL, evenCrossingVecL,
      mul_zero, Finset.sum_const_zero, add_zero]
    have hpull : ∀ (e : Fin 5) (f : Fin (nCompL L) → ℝ),
        (Dα : ℝ) * ∑ j : Fin (nCompL L), (((αList e).getD j.1 0 : ℝ) / (Dα : ℝ)) * f j =
          ∑ j : Fin (nCompL L), ((αList e).getD j.1 0 : ℝ) * f j := by
      intro e f; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by field_simp [hDαR.ne']
    have h4eq : (∑ j : Fin (nCompL L), ((αList 4).getD j.1 0 : ℝ) *
        crossingDeriv ((ds + de) / 2) unitTaylor
          ((derivKeysEven L).get (j.cast (derivKeysEven_length_eq_odd hL).symm)).1
          ((derivKeysEven L).get (j.cast (derivKeysEven_length_eq_odd hL).symm)).2) =
        ∑ j : Fin (derivKeysEven L).length, ((αList 4).getD j.1 0 : ℝ) *
          crossingDeriv ((ds + de) / 2) unitTaylor ((derivKeysEven L).get j).1
            ((derivKeysEven L).get j).2 :=
      Fintype.sum_equiv (finCongr (derivKeysEven_length_eq_odd hL).symm) _ _ fun _ => rfl
    rw [mul_add, mul_add, mul_add, hpull 0, hpull 1, hpull 3, hpull 4, h4eq]
  exact pos_of_mul_pos_right (by linarith) hDαR.le

/-! ### D.2. Exact Truncation Reductions (Using Level `K - 1` Pivots Only) -/

/-- Exact `K`-term even-block lower bound using only pivots up to level `2 * (K - 1)` and
preserving the `B.F.levelSum 0 * radialPow Δ 0` normalization (used for both continuum and
isolated `ε`). -/
theorem MixedEvenBlockDataL.pair_ge_of_trunc_exact {L : ℕ} {hL : Odd L} {ds de Δ : ℝ} {ℓ : ℕ}
    (B : MixedEvenBlockDataL L hL ds de Δ ℓ) (α : MixedVecL L) {K : ℕ} (hK : 1 ≤ K)
    (hp : EqPivotsSymNe Δ ℓ (2 * (K - 1))) (x y : ℝ)
    (htail : ∀ k : ℕ, K ≤ k →
      0 ≤ evenQuadL hL α ds de (casimir3d Δ ℓ) (Δ + 2 * k) x y) :
    B.F.levelSum 0 * radialPow Δ 0 * ∑ k ∈ Finset.range K,
      (eqLevelSum Δ ℓ (2 * k) / eqLevelSum Δ ℓ 0) * rhoCoord (1 / 2) ^ (2 * k) *
        evenQuadL hL α ds de (casimir3d Δ ℓ) (Δ + 2 * k) x y ≤
      mixedPairL α (B.vec x y) := by
  set C := casimir3d Δ ℓ
  set f : ℕ → ℝ := fun k => B.F.levelSum (2 * k) * radialPow (Δ + 2 * k) 0 *
    evenQuadL hL α ds de C (Δ + 2 * k) x y with hf
  obtain ⟨hsf, heq⟩ := mixedPairL_tsum α (fun k => B.F.levelSum (2 * k) * radialPow (Δ + 2 * k) 0)
    (fun k => evenTermVecL L hL ds de C (Δ + 2 * k) x y) (B.hsumm x y)
  rw [show mixedPairL α (B.vec x y) = ∑' k, f k from heq]
  rw [← (show Summable f from hsf).sum_add_tsum_nat_add K]
  have htail_nn : 0 ≤ ∑' k, f (k + K) := tsum_nonneg fun k =>
    mul_nonneg (mul_nonneg (B.hc_nonneg (k + K)) (radialPow_zero_pos _).le)
      (htail (k + K) (by omega))
  have hrho_pos : 0 < rhoCoord (1 / 2) := by
    have := four_rhoCoord_half_pos; linarith
  have hhead_eq : ∑ k ∈ Finset.range K, f k =
      B.F.levelSum 0 * radialPow Δ 0 * ∑ k ∈ Finset.range K,
        (eqLevelSum Δ ℓ (2 * k) / eqLevelSum Δ ℓ 0) * rhoCoord (1 / 2) ^ (2 * k) *
          evenQuadL hL α ds de C (Δ + 2 * k) x y := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Finset.mem_range] at hk
    have hrat := B.levelSum_div_eq hp (by omega : 2 * k ≤ 2 * (K - 1))
    have hpow : radialPow (Δ + 2 * k) 0 = radialPow Δ 0 * rhoCoord (1 / 2) ^ (2 * k) := by
      simp only [radialPow, add_zero]
      rw [Real.rpow_add hrho_pos, show (2 : ℝ) * (k : ℝ) = ((2 * k : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast]
    simp only [hf, hrat, hpow]; ring
  linarith

/-- Exact `K`-term odd-block lower bound using only pivots up to level `K - 1` and preserving the
`B.F.rpCoeff 0 * radialPow Δ 0` normalization (used for both continuum and isolated `σ`). -/
theorem MixedOddBlockDataL.pair_ge_of_trunc_exact {L : ℕ} {hL : Odd L} {ds de Δ : ℝ} {ℓ : ℕ}
    (B : MixedOddBlockDataL L hL ds de Δ ℓ) (α : MixedVecL L) {K : ℕ} (hK : 1 ≤ K)
    (hp : MixPivotsSymNe Δ ℓ (K - 1))
    (htail : ∀ k : ℕ, K ≤ k →
      0 ≤ oddPsiL hL α ds de (casimir3d Δ ℓ) ((-1) ^ (ℓ + k)) (Δ + k)) :
    B.F.rpCoeff 0 * radialPow Δ 0 * ∑ k ∈ Finset.range K,
      (mixRpCoeff Δ ℓ (de - ds) k / mixRpCoeff Δ ℓ (de - ds) 0) * rhoCoord (1 / 2) ^ k *
        oddPsiL hL α ds de (casimir3d Δ ℓ) ((-1) ^ (ℓ + k)) (Δ + k) ≤
      mixedPairL α B.vec := by
  set C := casimir3d Δ ℓ
  set f : ℕ → ℝ := fun k => B.F.rpCoeff k * radialPow (Δ + k) 0 *
    oddPsiL hL α ds de C ((-1) ^ (ℓ + k)) (Δ + k) with hf
  obtain ⟨hsf, heq⟩ := mixedPairL_tsum α (fun k => B.F.rpCoeff k * radialPow (Δ + k) 0)
    (fun k => oddTermVecL L hL ds de C ((-1) ^ (ℓ + k)) (Δ + k)) B.hsumm
  rw [show mixedPairL α B.vec = ∑' k, f k from heq]
  rw [← (show Summable f from hsf).sum_add_tsum_nat_add K]
  have htail_nn : 0 ≤ ∑' k, f (k + K) := tsum_nonneg fun k =>
    mul_nonneg (mul_nonneg (B.hc_nonneg (k + K)) (radialPow_zero_pos _).le)
      (htail (k + K) (by omega))
  have hrho_pos : 0 < rhoCoord (1 / 2) := by
    have := four_rhoCoord_half_pos; linarith
  have hhead_eq : ∑ k ∈ Finset.range K, f k =
      B.F.rpCoeff 0 * radialPow Δ 0 * ∑ k ∈ Finset.range K,
        (mixRpCoeff Δ ℓ (de - ds) k / mixRpCoeff Δ ℓ (de - ds) 0) * rhoCoord (1 / 2) ^ k *
          oddPsiL hL α ds de C ((-1) ^ (ℓ + k)) (Δ + k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Finset.mem_range] at hk
    have hrat := B.F.rpCoeff_div_eq hp (by omega : k ≤ K - 1)
    have hpow : radialPow (Δ + k) 0 = radialPow Δ 0 * rhoCoord (1 / 2) ^ k := by
      simp only [radialPow, add_zero]
      rw [Real.rpow_add hrho_pos, Real.rpow_natCast]
    simp only [hf, hrat, hpow]; ring
  linarith

/-! ### D.3. `ℤ₂`-Even Radial-Head `TM2` Evaluation & Continuum Certification -/

/-- One interval box `[loN / DΔ, hiN / DΔ]` for an even continuum spin `ℓ` with radial head
truncation `K ≥ 1`. -/
structure EvenHeadBox where
  loN : ℤ
  hiN : ℤ
  DΔ : ℕ
  K : ℕ
  deriving DecidableEq, Repr

/-- Evaluates the `2 × 2` scaled even radial-head matrix `(m11, m12, m22)` in `TM2` across
`Δ = ΔLoN/DΔ + t`, `t ∈ [0, (ΔHiN - ΔLoN)/DΔ]`, together with the `EqPivotsSymNe` flag `ok`. -/
def evenHeadMatTM2 (S L : ℕ) (sqrt2I : SInterval) (αList : Fin 5 → List ℤ)
    (sLoN sHiN eLoN eHiN : ℤ) (Dr : ℕ)
    (ℓ K : ℕ) (ΔLoN ΔHiN : ℤ) (DΔ : ℕ) : TM2 × TM2 × TM2 × Bool :=
  (SInterval.ofRat S (ΔHiN - ΔLoN) DΔ).strict fun hI =>
  (TM2.var S (SInterval.ofRat S ΔLoN DΔ)).strict fun ΔTM =>
  (casimir3dTM2 S hI ΔTM ℓ).strict fun CTM =>
  SInterval.strictList (radialLogDerivListI sqrt2I L) fun logd =>
  SInterval.strictList (((SInterval.rhoHalf S sqrt2I).pow S 2).powList S K) fun rho2Pows =>
  let (eqTbl, okEq) := eqTableTM2 S hI ℓ ΔTM (K - 1)
  TM2.strictTable eqTbl fun eqTbl =>
  let wList := (List.range K).map fun k =>
    (eqLevelSumTM2 eqTbl ℓ k).smulI S (rho2Pows.getD k SInterval.zero)
  TM2.strictList wList fun wList =>
  let rRows := (List.range K).map fun k =>
    radialPowTaylorListTM2 S L hI logd (ΔTM.add (TM2.ofInt S ((2 * k : ℕ) : ℤ)))
  TM2.strictTable rRows fun rRows =>
  let diagRow := (List.range (L + 1)).map fun r =>
    TM2.sumRange K fun k =>
      (wList.getD k TM2.zero).mul S hI ((rRows.getD k []).getD r TM2.zero)
  TM2.strictList diagRow fun diagRow =>
  let G := casimirTransverseTableTM2 S L hI CTM SInterval.zero SInterval.zero diagRow
  TM2.strictTable G fun G =>
  let keysO := derivKeysOdd L
  let keysE := derivKeysEven L
  let sMid := rectMidI S sLoN sHiN Dr
  let sDev := rectDevI S sLoN sHiN Dr
  let eMid := rectMidI S eLoN eHiN Dr
  let eDev := rectDevI S eLoN eHiN Dr
  let sigMid := rectMidI S (sLoN + eLoN) (sHiN + eHiN) (2 * Dr)
  let sigDev := rectDevI S (sLoN + eLoN) (sHiN + eHiN) (2 * Dr)
  let m11 := channelPairPolyTM2 S L keysO (αList 0) sMid sDev G
  let m22 := channelPairPolyTM2 S L keysO (αList 1) eMid eDev G
  let e3 := channelPairPolyTM2 S L keysO (αList 3) sigMid sigDev G
  let e4 := channelPairPolyTM2 S L keysE (αList 4) sigMid sigDev G
  let m12 := (e3.add e4).divNat 2
  (m11, m12, m22, okEq)

theorem evenHeadMatTM2_spec {S L : ℕ} (hL : Odd L) (hS : 0 < S) {sqrt2I : SInterval}
    (h2 : sqrt2I.Mem S (Real.sqrt 2)) {Dα : ℕ} (hDα : 0 < Dα) (αList : Fin 5 → List ℤ)
    {sLoN sHiN eLoN eHiN : ℤ} {Dr : ℕ} (hDr : 0 < Dr)
    {ℓ K : ℕ} (hℓ : Even ℓ) (hK : 1 ≤ K) {ΔLoN ΔHiN : ℤ} {DΔ : ℕ} (hDΔ : 0 < DΔ)
    {ds de : ℝ}
    (hs0 : (sLoN : ℝ) / (Dr : ℝ) ≤ ds) (hs1 : ds ≤ (sHiN : ℝ) / (Dr : ℝ))
    (he0 : (eLoN : ℝ) / (Dr : ℝ) ≤ de) (he1 : de ≤ (eHiN : ℝ) / (Dr : ℝ))
    (hok : (evenHeadMatTM2 S L sqrt2I αList sLoN sHiN eLoN eHiN Dr ℓ K ΔLoN ΔHiN DΔ).2.2.2 =
      true) :
    let res := evenHeadMatTM2 S L sqrt2I αList sLoN sHiN eLoN eHiN Dr ℓ K ΔLoN ΔHiN DΔ
    let h := ((ΔHiN - ΔLoN : ℤ) : ℝ) / (DΔ : ℝ)
    let ΔR : ℝ → ℝ := fun t => (ΔLoN : ℝ) / (DΔ : ℝ) + t
    (∃ f11 f12 f22 : ℝ → ℝ,
      res.1.Mem S h f11 ∧ res.2.1.Mem S h f12 ∧ res.2.2.1.Mem S h f22 ∧
      ∀ t x y : ℝ,
        (Dα : ℝ) * ∑ k ∈ Finset.range K,
          (eqLevelSum (ΔR t) ℓ (2 * k) * rhoCoord (1 / 2) ^ (2 * k)) *
            evenQuadL hL (mixedVecOfIntList L Dα αList) ds de (casimir3d (ΔR t) ℓ)
              (ΔR t + 2 * (k : ℝ)) x y =
          x ^ 2 * f11 t + 2 * x * y * f12 t + y ^ 2 * f22 t) ∧
    (∀ t, 0 ≤ t → t ≤ h → EqPivotsSymNe (ΔR t) ℓ (2 * (K - 1))) := by
  dsimp only
  simp only [evenHeadMatTM2, SInterval.strict_eq, SInterval.strictList_eq, TM2.strict_eq,
    TM2.strictList_eq, TM2.strictTable_eq] at hok ⊢
  set hI := SInterval.ofRat S (ΔHiN - ΔLoN) DΔ
  set h : ℝ := ((ΔHiN - ΔLoN : ℤ) : ℝ) / (DΔ : ℝ)
  have hh : hI.Mem S h := SInterval.mem_ofRat hS (ΔHiN - ΔLoN) hDΔ
  set ΔTM := TM2.var S (SInterval.ofRat S ΔLoN DΔ)
  let ΔR : ℝ → ℝ := fun t => (ΔLoN : ℝ) / (DΔ : ℝ) + t
  have hΔ : ΔTM.Mem S h ΔR := TM2.mem_var hS h (SInterval.mem_ofRat hS ΔLoN hDΔ)
  have hC : (casimir3dTM2 S hI ΔTM ℓ).Mem S h (fun t => casimir3d (ΔR t) ℓ) :=
    casimir3dTM2_mem hS hh hΔ ℓ
  have hlog := radialLogDerivListI_mem h2 L
  have hrho2 : ((SInterval.rhoHalf S sqrt2I).pow S 2).Mem S (rhoCoord (1 / 2) ^ 2) :=
    SInterval.mem_pow hS (SInterval.mem_rhoHalf hS h2) 2
  have hokEq : (eqTableTM2 S hI ℓ ΔTM (K - 1)).2 = true := hok
  have hpiv := ((eqTableTM2_spec hS hh hΔ hℓ (K - 1)).2 hokEq).2
  set eqTbl := (eqTableTM2 S hI ℓ ΔTM (K - 1)).1
  set rho2Pows := ((SInterval.rhoHalf S sqrt2I).pow S 2).powList S K
  set logd := radialLogDerivListI sqrt2I L
  set wList := (List.range K).map fun k =>
    (eqLevelSumTM2 eqTbl ℓ k).smulI S (rho2Pows.getD k SInterval.zero)
  set rRows := (List.range K).map fun k =>
    radialPowTaylorListTM2 S L hI logd (ΔTM.add (TM2.ofInt S ((2 * k : ℕ) : ℤ)))
  let wR : ℝ → ℕ → ℝ := fun t k => eqLevelSum (ΔR t) ℓ (2 * k) * rhoCoord (1 / 2) ^ (2 * k)
  let diagR : ℝ → ℕ → ℝ := fun t r =>
    ∑ k ∈ Finset.range K, wR t k * radialPowTaylorRec r (ΔR t + 2 * (k : ℝ))
  have hdiag : ∀ r ≤ L,
      (((List.range (L + 1)).map fun r' =>
        TM2.sumRange K fun k =>
          (wList.getD k TM2.zero).mul S hI ((rRows.getD k []).getD r' TM2.zero)).getD r
        TM2.zero).Mem S h (fun t => diagR t r) := by
    intro r hr
    rw [getD_map_range_poly _ (L + 1) _ r (by omega)]
    refine TM2.mem_sumRange K _ _ fun k hk => ?_
    have hw : (wList.getD k TM2.zero).Mem S h (fun t => wR t k) := by
      dsimp only [wList]
      rw [getD_map_range_poly _ K _ k hk]
      have hls := eqLevelSumTM2_mem hS hh hΔ hℓ hokEq (by omega : k ≤ K - 1)
      have hrp := SInterval.mem_powList hS hrho2 (by omega : k ≤ K)
      exact (TM2.mem_smulI hS hrp hls).congr fun t => by
        dsimp only [wR]; rw [← pow_mul]; ring
    have hrk : ((rRows.getD k []).getD r TM2.zero).Mem S h
        (fun t => radialPowTaylorRec r (ΔR t + 2 * (k : ℝ))) := by
      dsimp only [rRows]
      rw [getD_map_range_poly _ K _ k hk]
      have hp_k : (ΔTM.add (TM2.ofInt S ((2 * k : ℕ) : ℤ))).Mem S h
          (fun t => ΔR t + 2 * (k : ℝ)) :=
        (TM2.mem_add hΔ (TM2.mem_ofInt hS h ((2 * k : ℕ) : ℤ))).congr fun t => by push_cast; ring
      exact radialPowTaylorListTM2_mem hS hh hlog hp_k hr
    exact TM2.mem_mul hS hh hw hrk
  have hG := casimirTransverseTableTM2_mem hS hh hC (SInterval.mem_zero S) (SInterval.mem_zero S)
    hdiag
  obtain ⟨hsig0, hsig1⟩ := avg_rect_bounds hDr hs0 hs1 he0 he1
  have hds_eq : ((sLoN : ℝ) + (sHiN : ℝ)) / (2 * (Dr : ℝ)) +
      (ds - ((sLoN : ℝ) + (sHiN : ℝ)) / (2 * (Dr : ℝ))) = ds := by ring
  have hde_eq : ((eLoN : ℝ) + (eHiN : ℝ)) / (2 * (Dr : ℝ)) +
      (de - ((eLoN : ℝ) + (eHiN : ℝ)) / (2 * (Dr : ℝ))) = de := by ring
  have hsig_eq : (((sLoN + eLoN : ℤ) : ℝ) + ((sHiN + eHiN : ℤ) : ℝ)) / (2 * ((2 * Dr : ℕ) : ℝ)) +
      ((ds + de) / 2 -
        (((sLoN + eLoN : ℤ) : ℝ) + ((sHiN + eHiN : ℤ) : ℝ)) / (2 * ((2 * Dr : ℕ) : ℝ))) =
      (ds + de) / 2 := by ring
  have hm11 := (channelPairPolyTM2_mem hS (derivKeysOdd L) (derivKeysOdd_le L) (αList 0)
    (mem_rectMidI hS sLoN sHiN hDr) (mem_rectDevI hS hDr hs0 hs1) hG).congr fun t => by
    simp only [hds_eq]; rfl
  have hm22 := (channelPairPolyTM2_mem hS (derivKeysOdd L) (derivKeysOdd_le L) (αList 1)
    (mem_rectMidI hS eLoN eHiN hDr) (mem_rectDevI hS hDr he0 he1) hG).congr fun t => by
    simp only [hde_eq]; rfl
  have he3 := (channelPairPolyTM2_mem hS (derivKeysOdd L) (derivKeysOdd_le L) (αList 3)
    (mem_rectMidI hS (sLoN + eLoN) (sHiN + eHiN) (by omega : 0 < 2 * Dr))
    (mem_rectDevI hS (by omega : 0 < 2 * Dr) hsig0 hsig1) hG).congr fun t => by
    simp only [hsig_eq]; rfl
  have he4 := (channelPairPolyTM2_mem hS (derivKeysEven L) (derivKeysEven_le L) (αList 4)
    (mem_rectMidI hS (sLoN + eLoN) (sHiN + eHiN) (by omega : 0 < 2 * Dr))
    (mem_rectDevI hS (by omega : 0 < 2 * Dr) hsig0 hsig1) hG).congr fun t => by
    simp only [hsig_eq]; rfl
  have hm12 := TM2.mem_divNat hS (TM2.mem_add he3 he4) (by decide : 0 < 2)
  refine ⟨⟨_, _, _, hm11, hm12, hm22, fun t x y => ?_⟩, hpiv⟩
  exact evenHeadSum_eq_single_fill hL Dα hDα αList ds de (casimir3d (ΔR t) ℓ) K (wR t)
    (fun k => ΔR t + 2 * (k : ℝ)) x y

/-- Checks `2 × 2` PSD and pivot safety of one `EvenHeadBox` for spin `ℓ`. -/
def checkEvenHeadBoxTM2 (S L : ℕ) (sqrt2I : SInterval) (αList : Fin 5 → List ℤ)
    (sLoN sHiN eLoN eHiN : ℤ) (Dr : ℕ) (ℓ : ℕ) (b : EvenHeadBox) : Bool :=
  let hI := SInterval.ofRat S (b.hiN - b.loN) b.DΔ
  let (m11, m12, m22, ok) :=
    evenHeadMatTM2 S L sqrt2I αList sLoN sHiN eLoN eHiN Dr ℓ b.K b.loN b.hiN b.DΔ
  ok && TM2.isPsd S hI m11 m12 m22

/-- Checks gap-free box coverage of `[curN / curD, p0N / Dp]` for even spin `ℓ`. -/
def checkEvenSpinBoxesTM2 (S L : ℕ) (sqrt2I : SInterval) (αList : Fin 5 → List ℤ)
    (sLoN sHiN eLoN eHiN : ℤ) (Dr : ℕ) (p0N : ℤ) (Dp : ℕ) (ℓ : ℕ) :
    ℤ → ℕ → List EvenHeadBox → Bool
  | curN, curD, [] => decide (p0N * (curD : ℤ) ≤ curN * (Dp : ℤ))
  | curN, curD, b :: rest =>
      decide (0 < b.DΔ) && decide (1 ≤ b.K) && decide (b.loN ≤ b.hiN) &&
      decide (b.loN * (curD : ℤ) ≤ curN * (b.DΔ : ℤ)) &&
      decide (p0N * (b.DΔ : ℤ) ≤ (b.loN + 2 * (b.K : ℤ) * (b.DΔ : ℤ)) * (Dp : ℤ)) &&
      checkEvenHeadBoxTM2 S L sqrt2I αList sLoN sHiN eLoN eHiN Dr ℓ b &&
      checkEvenSpinBoxesTM2 S L sqrt2I αList sLoN sHiN eLoN eHiN Dr p0N Dp ℓ b.hiN b.DΔ rest

/-- Checks all even continuum spins `ℓ = 0, 2, …, 2*(n-1)` with spin cutoff `p₀ ≤ 2n + 1`. -/
def checkEvenContinuumTM2 (S L : ℕ) (sqrt2I : SInterval) (αList : Fin 5 → List ℤ)
    (sLoN sHiN eLoN eHiN : ℤ) (Dr : ℕ) (p0N : ℤ) (Dp : ℕ)
    (evenSpins : List (List EvenHeadBox)) : Bool :=
  decide (p0N ≤ ((2 * evenSpins.length + 1 : ℕ) : ℤ) * (Dp : ℤ)) &&
  (List.range evenSpins.length).all fun idx =>
    let ℓ := 2 * idx
    let startN : ℤ := if ℓ = 0 then 3 else ((ℓ + 1 : ℕ) : ℤ)
    checkEvenSpinBoxesTM2 S L sqrt2I αList sLoN sHiN eLoN eHiN Dr p0N Dp ℓ startN 1
      (evenSpins.getD idx [])

/-- Per-box decomposition lemma for `checkEvenSpinBoxesTM2` (enables parallel low-RAM kernel
verification across independent box theorems). -/
theorem checkEvenSpinBoxesTM2_cons {S L : ℕ} {sqrt2I : SInterval} {αList : Fin 5 → List ℤ}
    {sLoN sHiN eLoN eHiN : ℤ} {Dr : ℕ} {p0N : ℤ} {Dp ℓ : ℕ}
    {curN : ℤ} {curD : ℕ} {b : EvenHeadBox} {rest : List EvenHeadBox}
    (hmeta : (decide (0 < b.DΔ) && decide (1 ≤ b.K) && decide (b.loN ≤ b.hiN) &&
      decide (b.loN * (curD : ℤ) ≤ curN * (b.DΔ : ℤ)) &&
      decide (p0N * (b.DΔ : ℤ) ≤ (b.loN + 2 * (b.K : ℤ) * (b.DΔ : ℤ)) * (Dp : ℤ))) = true)
    (hbox : checkEvenHeadBoxTM2 S L sqrt2I αList sLoN sHiN eLoN eHiN Dr ℓ b = true)
    (hrest : checkEvenSpinBoxesTM2 S L sqrt2I αList sLoN sHiN eLoN eHiN Dr p0N Dp ℓ
      b.hiN b.DΔ rest = true) :
    checkEvenSpinBoxesTM2 S L sqrt2I αList sLoN sHiN eLoN eHiN Dr p0N Dp ℓ curN curD
      (b :: rest) = true := by
  simp [checkEvenSpinBoxesTM2, hmeta, hbox, hrest]

/-- Per-spin decomposition lemma for `checkEvenContinuumTM2`. -/
theorem checkEvenContinuumTM2_of_spins {S L : ℕ} {sqrt2I : SInterval} {αList : Fin 5 → List ℤ}
    {sLoN sHiN eLoN eHiN : ℤ} {Dr : ℕ} {p0N : ℤ} {Dp : ℕ}
    {evenSpins : List (List EvenHeadBox)}
    (hcut : decide (p0N ≤ ((2 * evenSpins.length + 1 : ℕ) : ℤ) * (Dp : ℤ)) = true)
    (hspins : ∀ idx < evenSpins.length,
      let ℓ := 2 * idx
      let startN : ℤ := if ℓ = 0 then 3 else ((ℓ + 1 : ℕ) : ℤ)
      checkEvenSpinBoxesTM2 S L sqrt2I αList sLoN sHiN eLoN eHiN Dr p0N Dp ℓ startN 1
        (evenSpins.getD idx []) = true) :
    checkEvenContinuumTM2 S L sqrt2I αList sLoN sHiN eLoN eHiN Dr p0N Dp evenSpins = true := by
  unfold checkEvenContinuumTM2
  simp only [hcut, Bool.true_and, List.all_eq_true, List.mem_range]
  exact hspins

private theorem checkEvenSpinBoxesTM2_sound {S L : ℕ} (hL : Odd L) (hS : 0 < S)
    {sqrt2I : SInterval} (h2 : sqrt2I.Mem S (Real.sqrt 2)) {Dα : ℕ} (hDα : 0 < Dα)
    (αList : Fin 5 → List ℤ) {sLoN sHiN eLoN eHiN : ℤ} {Dr : ℕ} (hDr : 0 < Dr)
    {p0N : ℤ} {Dp : ℕ} (hDp : 0 < Dp) {ds de Δ : ℝ} {ℓ : ℕ}
    (hs0 : (sLoN : ℝ) / (Dr : ℝ) ≤ ds) (hs1 : ds ≤ (sHiN : ℝ) / (Dr : ℝ))
    (he0 : (eLoN : ℝ) / (Dr : ℝ) ≤ de) (he1 : de ≤ (eHiN : ℝ) / (Dr : ℝ))
    (B : MixedEvenBlockDataL L hL ds de Δ ℓ) (hgap : ℓ = 0 → 3 ≤ Δ)
    (hcone : ∀ C p : ℝ, (p0N : ℝ) / (Dp : ℝ) ≤ p → 0 ≤ C → C ≤ 2 * p ^ 2 →
      ∀ x y : ℝ, 0 ≤ evenQuadL hL (mixedVecOfIntList L Dα αList) ds de C p x y)
    (hΔlt : Δ < (p0N : ℝ) / (Dp : ℝ)) :
    ∀ (boxes : List EvenHeadBox) (curN : ℤ) (curD : ℕ), 0 < curD →
      (curN : ℝ) / (curD : ℝ) ≤ Δ →
      checkEvenSpinBoxesTM2 S L sqrt2I αList sLoN sHiN eLoN eHiN Dr p0N Dp ℓ curN curD boxes =
        true →
      ∀ x y : ℝ, 0 ≤ mixedPairL (mixedVecOfIntList L Dα αList) (B.vec x y) := by
  have hDpR : (0 : ℝ) < (Dp : ℝ) := by exact_mod_cast hDp
  have hDαR : (0 : ℝ) < (Dα : ℝ) := by exact_mod_cast hDα
  have hspec : (ℓ = 0 ∧ 3 ≤ Δ) ∨ (1 ≤ ℓ ∧ (ℓ : ℝ) + 1 ≤ Δ) := by
    rcases B.hunit with ⟨rfl, _⟩ | ⟨hℓ2, _, hΔ'⟩
    · exact Or.inl ⟨rfl, hgap rfl⟩
    · exact Or.inr ⟨by omega, hΔ'⟩
  intro boxes
  induction boxes with
  | nil =>
    intro curN curD hcurD hcur hchk
    have hcurDR : (0 : ℝ) < (curD : ℝ) := by exact_mod_cast hcurD
    have hle : (p0N : ℝ) * (curD : ℝ) ≤ (curN : ℝ) * (Dp : ℝ) := by
      exact_mod_cast of_decide_eq_true hchk
    have hdiv : (p0N : ℝ) / (Dp : ℝ) ≤ (curN : ℝ) / (curD : ℝ) :=
      (div_le_div_iff₀ hDpR hcurDR).mpr hle
    linarith
  | cons b rest ih =>
    intro curN curD hcurD hcur hchk x y
    unfold checkEvenSpinBoxesTM2 at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    have hDΔ : 0 < b.DΔ := hchk.1.1.1.1.1.1
    have hK : 1 ≤ b.K := hchk.1.1.1.1.1.2
    have hlo_hi : b.loN ≤ b.hiN := hchk.1.1.1.1.2
    have hcov : b.loN * (curD : ℤ) ≤ curN * (b.DΔ : ℤ) := hchk.1.1.1.2
    have htailZ : p0N * (b.DΔ : ℤ) ≤ (b.loN + 2 * (b.K : ℤ) * (b.DΔ : ℤ)) * (Dp : ℤ) := hchk.1.1.2
    have hbox : checkEvenHeadBoxTM2 S L sqrt2I αList sLoN sHiN eLoN eHiN Dr ℓ b = true := hchk.1.2
    have hrest := hchk.2
    have hDΔR : (0 : ℝ) < (b.DΔ : ℝ) := by exact_mod_cast hDΔ
    have hcurDR : (0 : ℝ) < (curD : ℝ) := by exact_mod_cast hcurD
    by_cases hle : Δ ≤ (b.hiN : ℝ) / (b.DΔ : ℝ)
    · have hlo : (b.loN : ℝ) / (b.DΔ : ℝ) ≤ Δ := by
        have hcovR : (b.loN : ℝ) * (curD : ℝ) ≤ (curN : ℝ) * (b.DΔ : ℝ) := by exact_mod_cast hcov
        exact le_trans ((div_le_div_iff₀ hDΔR hcurDR).mpr hcovR) hcur
      unfold checkEvenHeadBoxTM2 at hbox
      simp only [Bool.and_eq_true] at hbox
      obtain ⟨⟨f11, f12, f22, hf11, hf12, hf22, hquad⟩, hpiv⟩ :=
        evenHeadMatTM2_spec hL hS h2 hDα αList hDr B.even_spin hK hDΔ hs0 hs1 he0 he1 hbox.1
      set h : ℝ := ((b.hiN - b.loN : ℤ) : ℝ) / (b.DΔ : ℝ)
      have hh0 : 0 ≤ h := div_nonneg (by exact_mod_cast (by omega : 0 ≤ b.hiN - b.loN)) hDΔR.le
      have hh : (SInterval.ofRat S (b.hiN - b.loN) b.DΔ).Mem S h :=
        SInterval.mem_ofRat hS (b.hiN - b.loN) hDΔ
      set t : ℝ := Δ - (b.loN : ℝ) / (b.DΔ : ℝ)
      have ht0 : 0 ≤ t := by dsimp only [t]; linarith
      have ht1 : t ≤ h := by
        dsimp only [t, h]; push_cast; rw [sub_div]; linarith
      have hΔeq : (b.loN : ℝ) / (b.DΔ : ℝ) + t = Δ := by dsimp only [t]; ring
      have hpsd := TM2.quadForm_nonneg_of_isPsd hS hh0 hh hf11 hf12 hf22 hbox.2 t ht0 ht1 x y
      have hq := hquad t x y
      dsimp only at hq
      simp only [hΔeq] at hq
      have hhead_sc : 0 ≤ ∑ k ∈ Finset.range b.K,
          (eqLevelSum Δ ℓ (2 * k) * rhoCoord (1 / 2) ^ (2 * k)) *
            evenQuadL hL (mixedVecOfIntList L Dα αList) ds de (casimir3d Δ ℓ) (Δ + 2 * (k : ℝ))
              x y := nonneg_of_mul_nonneg_right (by linarith) hDαR
      have h0pos : 0 < eqLevelSum Δ ℓ 0 := lt_of_lt_of_le one_pos (one_le_eqLevelSum_zero Δ ℓ)
      have hhead_div : 0 ≤ ∑ k ∈ Finset.range b.K,
          (eqLevelSum Δ ℓ (2 * k) / eqLevelSum Δ ℓ 0) * rhoCoord (1 / 2) ^ (2 * k) *
            evenQuadL hL (mixedVecOfIntList L Dα αList) ds de (casimir3d Δ ℓ) (Δ + 2 * (k : ℝ))
              x y := by
        have hfac : ∑ k ∈ Finset.range b.K,
            (eqLevelSum Δ ℓ (2 * k) / eqLevelSum Δ ℓ 0) * rhoCoord (1 / 2) ^ (2 * k) *
              evenQuadL hL (mixedVecOfIntList L Dα αList) ds de (casimir3d Δ ℓ) (Δ + 2 * (k : ℝ))
                x y =
            (∑ k ∈ Finset.range b.K,
              (eqLevelSum Δ ℓ (2 * k) * rhoCoord (1 / 2) ^ (2 * k)) *
                evenQuadL hL (mixedVecOfIntList L Dα αList) ds de (casimir3d Δ ℓ)
                  (Δ + 2 * (k : ℝ)) x y) / eqLevelSum Δ ℓ 0 := by
          simp only [div_eq_mul_inv, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => by ring
        rw [hfac]; exact div_nonneg hhead_sc h0pos.le
      have hpivΔ : EqPivotsSymNe Δ ℓ (2 * (b.K - 1)) := by
        have := hpiv t ht0 ht1; dsimp only at this; rwa [hΔeq] at this
      have hKreach : (p0N : ℝ) / (Dp : ℝ) ≤ Δ + 2 * (b.K : ℝ) := by
        have htailR : (p0N : ℝ) * (b.DΔ : ℝ) ≤
            ((b.loN : ℝ) + 2 * (b.K : ℝ) * (b.DΔ : ℝ)) * (Dp : ℝ) := by exact_mod_cast htailZ
        have hdiv : (p0N : ℝ) / (Dp : ℝ) ≤
            ((b.loN : ℝ) + 2 * (b.K : ℝ) * (b.DΔ : ℝ)) / (b.DΔ : ℝ) :=
          (div_le_div_iff₀ hDpR hDΔR).mpr htailR
        have hrhs : ((b.loN : ℝ) + 2 * (b.K : ℝ) * (b.DΔ : ℝ)) / (b.DΔ : ℝ) =
            (b.loN : ℝ) / (b.DΔ : ℝ) + 2 * (b.K : ℝ) := by field_simp [hDΔR.ne']
        linarith
      have hge := B.pair_ge_of_trunc_exact (mixedVecOfIntList L Dα αList) hK hpivΔ x y
        (fun k hk => by
          have hkR : (b.K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          have hc := casimir3d_in_physical_cone hspec (by linarith : Δ ≤ Δ + 2 * (k : ℝ))
          exact hcone _ _ (by linarith) hc.1 hc.2 x y)
      exact le_trans (mul_nonneg (mul_nonneg B.hc0_pos.le (radialPow_zero_pos Δ).le) hhead_div) hge
    · push Not at hle
      exact ih b.hiN b.DΔ hDΔ hle.le hrest x y

theorem evenContinuum_nonneg_on_rect_of_check {S L : ℕ} (hL : Odd L) (hS : 0 < S)
    {sqrt2I : SInterval} (h2 : sqrt2I.Mem S (Real.sqrt 2)) {Dα : ℕ} (hDα : 0 < Dα)
    (αList : Fin 5 → List ℤ) {sLoN sHiN eLoN eHiN : ℤ} {Dr : ℕ} (hDr : 0 < Dr)
    {p0N : ℤ} {Dp : ℕ} (hDp : 0 < Dp) (evenSpins : List (List EvenHeadBox))
    (hE : checkEvenContinuumTM2 S L sqrt2I αList sLoN sHiN eLoN eHiN Dr p0N Dp evenSpins = true)
    {ds de Δ : ℝ} {ℓ : ℕ}
    (hs0 : (sLoN : ℝ) / (Dr : ℝ) ≤ ds) (hs1 : ds ≤ (sHiN : ℝ) / (Dr : ℝ))
    (he0 : (eLoN : ℝ) / (Dr : ℝ) ≤ de) (he1 : de ≤ (eHiN : ℝ) / (Dr : ℝ))
    (B : MixedEvenBlockDataL L hL ds de Δ ℓ) (hgap : ℓ = 0 → 3 ≤ Δ)
    (hcone : ∀ C p : ℝ, (p0N : ℝ) / (Dp : ℝ) ≤ p → 0 ≤ C → C ≤ 2 * p ^ 2 →
      ∀ x y : ℝ, 0 ≤ evenQuadL hL (mixedVecOfIntList L Dα αList) ds de C p x y)
    (x y : ℝ) :
    0 ≤ mixedPairL (mixedVecOfIntList L Dα αList) (B.vec x y) := by
  by_cases hΔge : (p0N : ℝ) / (Dp : ℝ) ≤ Δ
  · exact B.pair_nonneg_of_cone_K0 (mixedVecOfIntList L Dα αList) hgap hΔge x y
      (fun C p hp hC0 hC1 => hcone C p hp hC0 hC1 x y)
  · push Not at hΔge
    unfold checkEvenContinuumTM2 at hE
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hE
    have hDpR : (0 : ℝ) < (Dp : ℝ) := by exact_mod_cast hDp
    have hspin_cut : (p0N : ℝ) / (Dp : ℝ) ≤ ((2 * evenSpins.length + 1 : ℕ) : ℝ) := by
      have h1 : (p0N : ℝ) ≤ ((2 * evenSpins.length + 1 : ℕ) : ℝ) * (Dp : ℝ) := by
        exact_mod_cast hE.1
      exact (div_le_iff₀ hDpR).mpr h1
    obtain ⟨idx, rfl⟩ : ∃ idx, ℓ = 2 * idx := by
      obtain ⟨k, hk⟩ := B.even_spin; exact ⟨k, by omega⟩
    have hidx : idx < evenSpins.length := by
      by_contra hge; push Not at hge
      rcases B.hunit with ⟨h0, _⟩ | ⟨_, _, hΔ1⟩
      · have h0' : idx = 0 := by omega
        subst h0'
        have hlen0 : evenSpins.length = 0 := by omega
        have h3 := hgap rfl
        simp only [hlen0, mul_zero, zero_add, Nat.cast_one] at hspin_cut
        linarith
      · have hle : ((2 * evenSpins.length + 1 : ℕ) : ℝ) ≤ ((2 * idx : ℕ) : ℝ) + 1 := by
          push_cast; linarith [show (evenSpins.length : ℝ) ≤ (idx : ℝ) by exact_mod_cast hge]
        linarith
    have hbox := hE.2 idx hidx
    set startN : ℤ := if 2 * idx = 0 then 3 else ((2 * idx + 1 : ℕ) : ℤ)
    have hstart : (startN : ℝ) / ((1 : ℕ) : ℝ) ≤ Δ := by
      dsimp only [startN]
      simp only [Nat.cast_one, div_one]
      split_ifs with h0
      · exact_mod_cast hgap h0
      · rcases B.hunit with ⟨h0', _⟩ | ⟨_, _, hΔ1⟩
        · exact absurd h0' h0
        · simpa [Int.cast_natCast, Nat.cast_add, Nat.cast_one] using hΔ1
    exact checkEvenSpinBoxesTM2_sound hL hS h2 hDα αList hDr hDp hs0 hs1 he0 he1 B hgap hcone hΔge
      (evenSpins.getD idx []) startN 1 (by decide) hstart hbox x y

/-! ### D.4. `ℤ₂`-Odd Radial-Head `TM2` Evaluation (Regular & Pole-Cancelled) & Continuum -/

/-- One interval box `[loN / DΔ, hiN / DΔ]` for an odd continuum spin `ℓ` with radial head
truncation `K ≥ 1` and optional unitarity-pole cancellation (`isPole = true` iff
`loN = (ℓ + 1) * DΔ` with `1 ≤ ℓ`). -/
structure OddHeadBox where
  loN : ℤ
  hiN : ℤ
  DΔ : ℕ
  K : ℕ
  isPole : Bool := false
  deriving DecidableEq, Repr

/-- Evaluates the scaled odd radial-head scalar `val` in `TM2` across `Δ = ΔLoN/DΔ + t`,
`t ∈ [0, (ΔHiN - ΔLoN)/DΔ]`, together with the `MixPivotsSymNe` flag `ok`. When `isPole = true`,
uses `tMixTableTM2` at `Δ = (ℓ + 1) + t` to cancel the simple pole at the unitarity bound. -/
def oddHeadValTM2 (S L : ℕ) (sqrt2I : SInterval) (αList : Fin 5 → List ℤ)
    (sLoN sHiN eLoN eHiN : ℤ) (Dr : ℕ)
    (ℓ K : ℕ) (ΔLoN ΔHiN : ℤ) (DΔ : ℕ) (isPole : Bool) : TM2 × Bool :=
  (SInterval.ofRat S (ΔHiN - ΔLoN) DΔ).strict fun hI =>
  (if isPole then TM2.var S (SInterval.ofInt S ((ℓ + 1 : ℕ) : ℤ))
    else TM2.var S (SInterval.ofRat S ΔLoN DΔ)).strict fun ΔTM =>
  (casimir3dTM2 S hI ΔTM ℓ).strict fun CTM =>
  SInterval.strictList (radialLogDerivListI sqrt2I L) fun logd =>
  SInterval.strictList ((SInterval.rhoHalf S sqrt2I).powList S K) fun rhoPows =>
  let dsI := rectSideI S sLoN sHiN Dr
  let deI := rectSideI S eLoN eHiN Dr
  (deI.sub dsI).strict fun δI =>
  (δI.mul S δI).strict fun δ2I =>
  SInterval.strictList (rpPrefListI S δI (K - 1)) fun pref =>
  let (mixTbl, okMix) :=
    if isPole then
      let res := tMixTableTM2 S hI ℓ δI δ2I (K - 1)
      (res.2.1, res.2.2)
    else mixTableTM2 S hI ℓ ΔTM δI δ2I (K - 1)
  TM2.strictTable mixTbl fun mixTbl =>
  let wList := (List.range K).map fun k =>
    (mixRpCoeffTM2 S pref mixTbl ℓ k).smulI S (rhoPows.getD k SInterval.zero)
  TM2.strictList wList fun wList =>
  let rRows := (List.range K).map fun (k : ℕ) =>
    radialPowTaylorListTM2 S L hI logd (ΔTM.add (TM2.ofInt S (k : ℤ)))
  TM2.strictTable rRows fun rRows =>
  let diagPm := (List.range (L + 1)).map fun r =>
    TM2.sumRange K fun k =>
      let w_k := wList.getD k TM2.zero
      let ws := if (ℓ + k) % 2 == 0 then w_k else w_k.neg
      ws.mul S hI ((rRows.getD k []).getD r TM2.zero)
  TM2.strictList diagPm fun diagPm =>
  let diagRp := (List.range (L + 1)).map fun r =>
    TM2.sumRange K fun k =>
      (wList.getD k TM2.zero).mul S hI ((rRows.getD k []).getD r TM2.zero)
  TM2.strictList diagRp fun diagRp =>
  (δI.divNat 2).strict fun halfδI =>
  let Gpm := casimirTransverseTableTM2 S L hI CTM SInterval.zero (δ2I.neg.divNat 4) diagPm
  TM2.strictTable Gpm fun Gpm =>
  let stripRow := (List.range (L + 1)).map fun m => vPowTaylorI S halfδI.neg 0 m
  SInterval.strictList stripRow fun stripRow =>
  let diagDd := mul1DTM2 S L stripRow diagRp
  TM2.strictList diagDd fun diagDd =>
  let Gdd := casimirTransverseTableTM2 S L hI CTM δI (δ2I.divNat 4) diagDd
  TM2.strictTable Gdd fun Gdd =>
  let Grp := mul2DVTableTM2 S L halfδI Gdd
  TM2.strictTable Grp fun Grp =>
  let keysO := derivKeysOdd L
  let keysE := derivKeysEven L
  let sigMid := rectMidI S (sLoN + eLoN) (sHiN + eHiN) (2 * Dr)
  let sigDev := rectDevI S (sLoN + eLoN) (sHiN + eHiN) (2 * Dr)
  let o2 := channelPairPolyTM2 S L keysO (αList 2) sigMid sigDev Gpm
  let o3 := channelPairPolyTM2 S L keysO (αList 3) sigMid sigDev Grp
  let o4 := channelPairPolyTM2 S L keysE (αList 4) sigMid sigDev Grp
  ((o2.add o3).sub o4, okMix)

private theorem oddHeadValTM2_body_mem {S L : ℕ} (hL : Odd L) (hS : 0 < S) {sqrt2I : SInterval}
    (h2 : sqrt2I.Mem S (Real.sqrt 2)) {Dα : ℕ} (hDα : 0 < Dα) (αList : Fin 5 → List ℤ)
    {sLoN sHiN eLoN eHiN : ℤ} {Dr : ℕ} (hDr : 0 < Dr)
    {hI : SInterval} {h : ℝ} (hh : hI.Mem S h)
    {ΔTM : TM2} {ΔR : ℝ → ℝ} (hΔ : ΔTM.Mem S h ΔR)
    {ℓ K : ℕ} {mixTbl : List (List TM2)} {cR : ℝ → ℕ → ℝ}
    {ds de : ℝ}
    (hs0 : (sLoN : ℝ) / (Dr : ℝ) ≤ ds) (hs1 : ds ≤ (sHiN : ℝ) / (Dr : ℝ))
    (he0 : (eLoN : ℝ) / (Dr : ℝ) ≤ de) (he1 : de ≤ (eHiN : ℝ) / (Dr : ℝ))
    (hcR : ∀ k < K,
      (mixRpCoeffTM2 S (rpPrefListI S ((rectSideI S eLoN eHiN Dr).sub
        (rectSideI S sLoN sHiN Dr)) (K - 1)) mixTbl ℓ k).Mem S h (fun t => cR t k)) :
    let CTM := casimir3dTM2 S hI ΔTM ℓ
    let logd := radialLogDerivListI sqrt2I L
    let rhoPows := (SInterval.rhoHalf S sqrt2I).powList S K
    let δI := (rectSideI S eLoN eHiN Dr).sub (rectSideI S sLoN sHiN Dr)
    let δ2I := δI.mul S δI
    let pref := rpPrefListI S δI (K - 1)
    let wList := (List.range K).map fun k =>
      (mixRpCoeffTM2 S pref mixTbl ℓ k).smulI S (rhoPows.getD k SInterval.zero)
    let rRows := (List.range K).map fun (k : ℕ) =>
      radialPowTaylorListTM2 S L hI logd (ΔTM.add (TM2.ofInt S (k : ℤ)))
    let diagPm := (List.range (L + 1)).map fun r =>
      TM2.sumRange K fun k =>
        let w_k := wList.getD k TM2.zero
        let ws := if (ℓ + k) % 2 == 0 then w_k else w_k.neg
        ws.mul S hI ((rRows.getD k []).getD r TM2.zero)
    let diagRp := (List.range (L + 1)).map fun r =>
      TM2.sumRange K fun k =>
        (wList.getD k TM2.zero).mul S hI ((rRows.getD k []).getD r TM2.zero)
    let halfδI := δI.divNat 2
    let Gpm := casimirTransverseTableTM2 S L hI CTM SInterval.zero (δ2I.neg.divNat 4) diagPm
    let stripRow := (List.range (L + 1)).map fun m => vPowTaylorI S halfδI.neg 0 m
    let diagDd := mul1DTM2 S L stripRow diagRp
    let Gdd := casimirTransverseTableTM2 S L hI CTM δI (δ2I.divNat 4) diagDd
    let Grp := mul2DVTableTM2 S L halfδI Gdd
    let keysO := derivKeysOdd L
    let keysE := derivKeysEven L
    let sigMid := rectMidI S (sLoN + eLoN) (sHiN + eHiN) (2 * Dr)
    let sigDev := rectDevI S (sLoN + eLoN) (sHiN + eHiN) (2 * Dr)
    let o2 := channelPairPolyTM2 S L keysO (αList 2) sigMid sigDev Gpm
    let o3 := channelPairPolyTM2 S L keysO (αList 3) sigMid sigDev Grp
    let o4 := channelPairPolyTM2 S L keysE (αList 4) sigMid sigDev Grp
    ((o2.add o3).sub o4).Mem S h (fun t =>
      (Dα : ℝ) * ∑ k ∈ Finset.range K,
        (cR t k * rhoCoord (1 / 2) ^ k) *
          oddPsiL hL (mixedVecOfIntList L Dα αList) ds de (casimir3d (ΔR t) ℓ)
            ((-1) ^ (ℓ + k)) (ΔR t + (k : ℝ))) := by
  dsimp only
  have hdsI : (rectSideI S sLoN sHiN Dr).Mem S ds :=
    SInterval.mem_ofRat_bounds hS sLoN sHiN hDr hs0 hs1
  have hdeI : (rectSideI S eLoN eHiN Dr).Mem S de :=
    SInterval.mem_ofRat_bounds hS eLoN eHiN hDr he0 he1
  have hδI : ((rectSideI S eLoN eHiN Dr).sub (rectSideI S sLoN sHiN Dr)).Mem S (de - ds) :=
    SInterval.mem_sub hdeI hdsI
  set δI := (rectSideI S eLoN eHiN Dr).sub (rectSideI S sLoN sHiN Dr)
  have hδ2I : (δI.mul S δI).Mem S ((de - ds) ^ 2) := by
    simpa [sq] using SInterval.mem_mul hS hδI hδI
  have hhalf : (δI.divNat 2).Mem S ((de - ds) / 2) := by
    simpa using SInterval.mem_divNat hS hδI (by decide : 0 < 2)
  have hneghalf : (δI.divNat 2).neg.Mem S (-((de - ds) / 2)) := SInterval.mem_neg hhalf
  have hpPm : ((δI.mul S δI).neg.divNat 4).Mem S (-((de - ds) ^ 2) / 4) := by
    simpa using SInterval.mem_divNat hS (SInterval.mem_neg hδ2I) (by decide : 0 < 4)
  have hpDd : ((δI.mul S δI).divNat 4).Mem S ((de - ds) ^ 2 / 4) := by
    simpa using SInterval.mem_divNat hS hδ2I (by decide : 0 < 4)
  have hC := casimir3dTM2_mem hS hh hΔ ℓ
  have hlog := radialLogDerivListI_mem h2 L
  have hrho := SInterval.mem_rhoHalf hS h2
  set pref := rpPrefListI S δI (K - 1)
  set rhoPows := (SInterval.rhoHalf S sqrt2I).powList S K
  set logd := radialLogDerivListI sqrt2I L
  set wList := (List.range K).map fun k =>
    (mixRpCoeffTM2 S pref mixTbl ℓ k).smulI S (rhoPows.getD k SInterval.zero)
  set rRows := (List.range K).map fun (k : ℕ) =>
    radialPowTaylorListTM2 S L hI logd (ΔTM.add (TM2.ofInt S (k : ℤ)))
  let wR : ℝ → ℕ → ℝ := fun t k => cR t k * rhoCoord (1 / 2) ^ k
  have hw : ∀ k < K, (wList.getD k TM2.zero).Mem S h (fun t => wR t k) := by
    intro k hk
    dsimp only [wList]
    rw [getD_map_range_poly _ K _ k hk]
    exact (TM2.mem_smulI hS (SInterval.mem_powList hS hrho (by omega : k ≤ K)) (hcR k hk)).congr
      fun t => by dsimp only [wR]; ring
  have hrk : ∀ k < K, ∀ r ≤ L, ((rRows.getD k []).getD r TM2.zero).Mem S h
      (fun t => radialPowTaylorRec r (ΔR t + (k : ℝ))) := by
    intro k hk r hr
    dsimp only [rRows]
    rw [getD_map_range_poly _ K _ k hk]
    have hp_k : (ΔTM.add (TM2.ofInt S (k : ℤ))).Mem S h (fun t => ΔR t + (k : ℝ)) :=
      (TM2.mem_add hΔ (TM2.mem_ofInt hS h (k : ℤ))).congr fun t => by push_cast; ring
    exact radialPowTaylorListTM2_mem hS hh hlog hp_k hr
  let diagPmR : ℝ → ℕ → ℝ := fun t r =>
    ∑ k ∈ Finset.range K, (wR t k * (-1 : ℝ) ^ (ℓ + k)) * radialPowTaylorRec r (ΔR t + (k : ℝ))
  let diagRpR : ℝ → ℕ → ℝ := fun t r =>
    ∑ k ∈ Finset.range K, wR t k * radialPowTaylorRec r (ΔR t + (k : ℝ))
  have hdiagPm : ∀ r ≤ L,
      (((List.range (L + 1)).map fun r' =>
        TM2.sumRange K fun k =>
          let w_k := wList.getD k TM2.zero
          let ws := if (ℓ + k) % 2 == 0 then w_k else w_k.neg
          ws.mul S hI ((rRows.getD k []).getD r' TM2.zero)).getD r TM2.zero).Mem S h
        (fun t => diagPmR t r) := by
    intro r hr
    rw [getD_map_range_poly _ (L + 1) _ r (by omega)]
    refine TM2.mem_sumRange K _ _ fun k hk => ?_
    have hws : (if (ℓ + k) % 2 == 0 then wList.getD k TM2.zero else
        (wList.getD k TM2.zero).neg).Mem S h (fun t => wR t k * (-1 : ℝ) ^ (ℓ + k)) := by
      by_cases hev : (ℓ + k) % 2 = 0
      · simp only [hev, beq_self_eq_true, ↓reduceIte]
        have h1 : (-1 : ℝ) ^ (ℓ + k) = 1 := Even.neg_one_pow (Nat.even_iff.mpr hev)
        exact (hw k hk).congr fun t => by rw [h1, mul_one]
      · simp only [hev, beq_iff_eq, ↓reduceIte]
        have h1 : (-1 : ℝ) ^ (ℓ + k) = -1 := Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))
        exact (TM2.mem_neg (hw k hk)).congr fun t => by rw [h1]; ring
    exact TM2.mem_mul hS hh hws (hrk k hk r hr)
  have hdiagRp : ∀ r ≤ L,
      (((List.range (L + 1)).map fun r' =>
        TM2.sumRange K fun k =>
          (wList.getD k TM2.zero).mul S hI ((rRows.getD k []).getD r' TM2.zero)).getD r
        TM2.zero).Mem S h (fun t => diagRpR t r) := by
    intro r hr
    rw [getD_map_range_poly _ (L + 1) _ r (by omega)]
    exact TM2.mem_sumRange K _ _ fun k hk => TM2.mem_mul hS hh (hw k hk) (hrk k hk r hr)
  have hGpm := casimirTransverseTableTM2_mem hS hh hC (SInterval.mem_zero S) hpPm hdiagPm
  have hstrip : ∀ m ≤ L,
      (((List.range (L + 1)).map fun m' => vPowTaylorI S (δI.divNat 2).neg 0 m').getD m
        SInterval.zero).Mem S (vPowTaylor (-((de - ds) / 2)) 0 m) := by
    intro m hm
    rw [getD_map_range_poly _ (L + 1) _ m (by omega)]
    exact vPowTaylorI_mem hS hneghalf 0 m
  have hdiagDd : ∀ m ≤ L,
      ((mul1DTM2 S L ((List.range (L + 1)).map fun m' => vPowTaylorI S (δI.divNat 2).neg 0 m')
        ((List.range (L + 1)).map fun r' =>
          TM2.sumRange K fun k =>
            (wList.getD k TM2.zero).mul S hI ((rRows.getD k []).getD r' TM2.zero))).getD m
        TM2.zero).Mem S h (fun t => mul1DTaylor (vPowTaylor (-((de - ds) / 2)) 0) (diagRpR t) m) :=
    fun _ hm => mul1DTM2_mem hS hstrip hdiagRp hm
  have hGdd := casimirTransverseTableTM2_mem hS hh hC hδI hpDd hdiagDd
  have hGrp := mul2DVTableTM2_mem hS hhalf hGdd
  obtain ⟨hsig0, hsig1⟩ := avg_rect_bounds hDr hs0 hs1 he0 he1
  have hsig_eq : (((sLoN + eLoN : ℤ) : ℝ) + ((sHiN + eHiN : ℤ) : ℝ)) / (2 * ((2 * Dr : ℕ) : ℝ)) +
      ((ds + de) / 2 -
        (((sLoN + eLoN : ℤ) : ℝ) + ((sHiN + eHiN : ℤ) : ℝ)) / (2 * ((2 * Dr : ℕ) : ℝ))) =
      (ds + de) / 2 := by ring
  have ho2 := (channelPairPolyTM2_mem hS (derivKeysOdd L) (derivKeysOdd_le L) (αList 2)
    (mem_rectMidI hS (sLoN + eLoN) (sHiN + eHiN) (by omega : 0 < 2 * Dr))
    (mem_rectDevI hS (by omega : 0 < 2 * Dr) hsig0 hsig1) hGpm).congr fun t => by
    simp only [hsig_eq]; rfl
  have ho3 := (channelPairPolyTM2_mem hS (derivKeysOdd L) (derivKeysOdd_le L) (αList 3)
    (mem_rectMidI hS (sLoN + eLoN) (sHiN + eHiN) (by omega : 0 < 2 * Dr))
    (mem_rectDevI hS (by omega : 0 < 2 * Dr) hsig0 hsig1) hGrp).congr fun t => by
    simp only [hsig_eq]; rfl
  have ho4 := (channelPairPolyTM2_mem hS (derivKeysEven L) (derivKeysEven_le L) (αList 4)
    (mem_rectMidI hS (sLoN + eLoN) (sHiN + eHiN) (by omega : 0 < 2 * Dr))
    (mem_rectDevI hS (by omega : 0 < 2 * Dr) hsig0 hsig1) hGrp).congr fun t => by
    simp only [hsig_eq]; rfl
  exact (TM2.mem_sub (TM2.mem_add ho2 ho3) ho4).congr fun t =>
    (oddHeadSum_eq_single_fill hL Dα hDα αList ds de (casimir3d (ΔR t) ℓ) K (wR t)
      (fun k => (-1 : ℝ) ^ (ℓ + k)) (fun k => ΔR t + (k : ℝ))).symm

theorem oddHeadValTM2_spec_regular {S L : ℕ} (hL : Odd L) (hS : 0 < S) {sqrt2I : SInterval}
    (h2 : sqrt2I.Mem S (Real.sqrt 2)) {Dα : ℕ} (hDα : 0 < Dα) (αList : Fin 5 → List ℤ)
    {sLoN sHiN eLoN eHiN : ℤ} {Dr : ℕ} (hDr : 0 < Dr)
    {ℓ K : ℕ} (hK : 1 ≤ K) {ΔLoN ΔHiN : ℤ} {DΔ : ℕ} (hDΔ : 0 < DΔ)
    {ds de : ℝ}
    (hs0 : (sLoN : ℝ) / (Dr : ℝ) ≤ ds) (hs1 : ds ≤ (sHiN : ℝ) / (Dr : ℝ))
    (he0 : (eLoN : ℝ) / (Dr : ℝ) ≤ de) (he1 : de ≤ (eHiN : ℝ) / (Dr : ℝ))
    (hok : (oddHeadValTM2 S L sqrt2I αList sLoN sHiN eLoN eHiN Dr ℓ K ΔLoN ΔHiN DΔ false).2 =
      true) :
    let res := oddHeadValTM2 S L sqrt2I αList sLoN sHiN eLoN eHiN Dr ℓ K ΔLoN ΔHiN DΔ false
    let h := ((ΔHiN - ΔLoN : ℤ) : ℝ) / (DΔ : ℝ)
    let ΔR : ℝ → ℝ := fun t => (ΔLoN : ℝ) / (DΔ : ℝ) + t
    res.1.Mem S h (fun t =>
      (Dα : ℝ) * ∑ k ∈ Finset.range K,
        (mixRpCoeff (ΔR t) ℓ (de - ds) k * rhoCoord (1 / 2) ^ k) *
          oddPsiL hL (mixedVecOfIntList L Dα αList) ds de (casimir3d (ΔR t) ℓ)
            ((-1) ^ (ℓ + k)) (ΔR t + (k : ℝ))) ∧
    (∀ t, 0 ≤ t → t ≤ h → MixPivotsSymNe (ΔR t) ℓ (K - 1)) := by
  set hI := SInterval.ofRat S (ΔHiN - ΔLoN) DΔ
  set h : ℝ := ((ΔHiN - ΔLoN : ℤ) : ℝ) / (DΔ : ℝ)
  have hh : hI.Mem S h := SInterval.mem_ofRat hS (ΔHiN - ΔLoN) hDΔ
  set ΔTM := TM2.var S (SInterval.ofRat S ΔLoN DΔ)
  let ΔR : ℝ → ℝ := fun t => (ΔLoN : ℝ) / (DΔ : ℝ) + t
  have hΔ : ΔTM.Mem S h ΔR := TM2.mem_var hS h (SInterval.mem_ofRat hS ΔLoN hDΔ)
  set δI := (rectSideI S eLoN eHiN Dr).sub (rectSideI S sLoN sHiN Dr)
  set δ2I := δI.mul S δI
  have hδI : δI.Mem S (de - ds) :=
    SInterval.mem_sub (SInterval.mem_ofRat_bounds hS eLoN eHiN hDr he0 he1)
      (SInterval.mem_ofRat_bounds hS sLoN sHiN hDr hs0 hs1)
  have hδ2I : δ2I.Mem S ((de - ds) ^ 2) := by
    simpa [δ2I, sq] using SInterval.mem_mul hS hδI hδI
  have hokM : (mixTableTM2 S hI ℓ ΔTM δI δ2I (K - 1)).2 = true := by
    simpa [oddHeadValTM2, hI, ΔTM, δI, δ2I] using hok
  have hpiv := ((mixTableTM2_spec hS hh hΔ hδI hδ2I ℓ (K - 1)).2 hokM).2
  have hcR : ∀ k < K, (mixRpCoeffTM2 S (rpPrefListI S δI (K - 1))
      (mixTableTM2 S hI ℓ ΔTM δI δ2I (K - 1)).1 ℓ k).Mem S h
      (fun t => mixRpCoeff (ΔR t) ℓ (de - ds) k) :=
    fun k hk => mixRpCoeffTM2_mem hS hh hΔ hδI hδ2I hokM (by omega)
  dsimp only
  simp only [oddHeadValTM2, Bool.false_eq_true, ↓reduceIte, SInterval.strict_eq,
    SInterval.strictList_eq, TM2.strict_eq, TM2.strictList_eq, TM2.strictTable_eq]
  exact ⟨oddHeadValTM2_body_mem hL hS h2 hDα αList hDr hh hΔ hs0 hs1 he0 he1 hcR, hpiv⟩

theorem oddHeadValTM2_spec_pole {S L : ℕ} (hL : Odd L) (hS : 0 < S) {sqrt2I : SInterval}
    (h2 : sqrt2I.Mem S (Real.sqrt 2)) {Dα : ℕ} (hDα : 0 < Dα) (αList : Fin 5 → List ℤ)
    {sLoN sHiN eLoN eHiN : ℤ} {Dr : ℕ} (hDr : 0 < Dr)
    {ℓ K : ℕ} (hℓ : 1 ≤ ℓ) (hK : 1 ≤ K) {ΔLoN ΔHiN : ℤ} {DΔ : ℕ} (hDΔ : 0 < DΔ)
    {ds de : ℝ}
    (hs0 : (sLoN : ℝ) / (Dr : ℝ) ≤ ds) (hs1 : ds ≤ (sHiN : ℝ) / (Dr : ℝ))
    (he0 : (eLoN : ℝ) / (Dr : ℝ) ≤ de) (he1 : de ≤ (eHiN : ℝ) / (Dr : ℝ))
    (hok : (oddHeadValTM2 S L sqrt2I αList sLoN sHiN eLoN eHiN Dr ℓ K ΔLoN ΔHiN DΔ true).2 =
      true) :
    let res := oddHeadValTM2 S L sqrt2I αList sLoN sHiN eLoN eHiN Dr ℓ K ΔLoN ΔHiN DΔ true
    let h := ((ΔHiN - ΔLoN : ℤ) : ℝ) / (DΔ : ℝ)
    let ΔR : ℝ → ℝ := fun t => (ℓ : ℝ) + 1 + t
    res.1.Mem S h (fun t =>
      (Dα : ℝ) * ∑ k ∈ Finset.range K,
        (tMixRpCoeffR ℓ (de - ds) t k * rhoCoord (1 / 2) ^ k) *
          oddPsiL hL (mixedVecOfIntList L Dα αList) ds de (casimir3d (ΔR t) ℓ)
            ((-1) ^ (ℓ + k)) (ΔR t + (k : ℝ))) ∧
    (∀ t, 0 < t → t ≤ h → MixPivotsSymNe (ΔR t) ℓ (K - 1)) := by
  set hI := SInterval.ofRat S (ΔHiN - ΔLoN) DΔ
  set h : ℝ := ((ΔHiN - ΔLoN : ℤ) : ℝ) / (DΔ : ℝ)
  have hh : hI.Mem S h := SInterval.mem_ofRat hS (ΔHiN - ΔLoN) hDΔ
  set ΔTM := TM2.var S (SInterval.ofInt S ((ℓ + 1 : ℕ) : ℤ))
  let ΔR : ℝ → ℝ := fun t => (ℓ : ℝ) + 1 + t
  have hΔ : ΔTM.Mem S h ΔR := by
    have hv := TM2.mem_var hS h (SInterval.mem_ofInt hS ((ℓ + 1 : ℕ) : ℤ))
    simpa [ΔTM, ΔR, Int.cast_natCast, Nat.cast_add, Nat.cast_one] using hv
  set δI := (rectSideI S eLoN eHiN Dr).sub (rectSideI S sLoN sHiN Dr)
  set δ2I := δI.mul S δI
  have hδI : δI.Mem S (de - ds) :=
    SInterval.mem_sub (SInterval.mem_ofRat_bounds hS eLoN eHiN hDr he0 he1)
      (SInterval.mem_ofRat_bounds hS sLoN sHiN hDr hs0 hs1)
  have hδ2I : δ2I.Mem S ((de - ds) ^ 2) := by
    simpa [δ2I, sq] using SInterval.mem_mul hS hδI hδI
  have hokM : (tMixTableTM2 S hI ℓ δI δ2I (K - 1)).2.2 = true := by
    simpa [oddHeadValTM2, hI, δI, δ2I] using hok
  have hpiv := ((tMixTableTM2_spec hS hh hδI hδ2I hℓ (K - 1)).2 hokM).2.2
  have hcR : ∀ k < K, (mixRpCoeffTM2 S (rpPrefListI S δI (K - 1))
      (tMixTableTM2 S hI ℓ δI δ2I (K - 1)).2.1 ℓ k).Mem S h
      (fun t => tMixRpCoeffR ℓ (de - ds) t k) :=
    fun k hk => tMixRpCoeffTM2_mem hS hh hδI hδ2I hℓ hokM (by omega)
  dsimp only
  simp only [oddHeadValTM2, ↓reduceIte, SInterval.strict_eq, SInterval.strictList_eq,
    TM2.strict_eq, TM2.strictList_eq, TM2.strictTable_eq]
  exact ⟨oddHeadValTM2_body_mem hL hS h2 hDα αList hDr hh hΔ hs0 hs1 he0 he1 hcR, hpiv⟩

/-- Checks nonnegativity and pivot safety of one `OddHeadBox` for spin `ℓ`. -/
def checkOddHeadBoxTM2 (S L : ℕ) (sqrt2I : SInterval) (αList : Fin 5 → List ℤ)
    (sLoN sHiN eLoN eHiN : ℤ) (Dr : ℕ) (ℓ : ℕ) (b : OddHeadBox) : Bool :=
  let hI := SInterval.ofRat S (b.hiN - b.loN) b.DΔ
  let (val, ok) :=
    oddHeadValTM2 S L sqrt2I αList sLoN sHiN eLoN eHiN Dr ℓ b.K b.loN b.hiN b.DΔ b.isPole
  ok && val.isNonneg S hI

/-- Checks gap-free box coverage of `[curN / curD, p0N / Dp]` for odd spin `ℓ`. -/
def checkOddSpinBoxesTM2 (S L : ℕ) (sqrt2I : SInterval) (αList : Fin 5 → List ℤ)
    (sLoN sHiN eLoN eHiN : ℤ) (Dr : ℕ) (p0N : ℤ) (Dp : ℕ) (ℓ : ℕ) :
    ℤ → ℕ → List OddHeadBox → Bool
  | curN, curD, [] => decide (p0N * (curD : ℤ) ≤ curN * (Dp : ℤ))
  | curN, curD, b :: rest =>
      decide (0 < b.DΔ) && decide (1 ≤ b.K) && decide (b.loN ≤ b.hiN) &&
      (!b.isPole || (decide (1 ≤ ℓ) && decide (b.loN = ((ℓ + 1 : ℕ) : ℤ) * (b.DΔ : ℤ)))) &&
      decide (b.loN * (curD : ℤ) ≤ curN * (b.DΔ : ℤ)) &&
      decide (p0N * (b.DΔ : ℤ) ≤ (b.loN + (b.K : ℤ) * (b.DΔ : ℤ)) * (Dp : ℤ)) &&
      checkOddHeadBoxTM2 S L sqrt2I αList sLoN sHiN eLoN eHiN Dr ℓ b &&
      checkOddSpinBoxesTM2 S L sqrt2I αList sLoN sHiN eLoN eHiN Dr p0N Dp ℓ b.hiN b.DΔ rest

/-- Checks all odd continuum spins `ℓ = 0, 1, …, n - 1` with spin cutoff `p₀ ≤ n + 1`. -/
def checkOddContinuumTM2 (S L : ℕ) (sqrt2I : SInterval) (αList : Fin 5 → List ℤ)
    (sLoN sHiN eLoN eHiN : ℤ) (Dr : ℕ) (p0N : ℤ) (Dp : ℕ)
    (oddSpins : List (List OddHeadBox)) : Bool :=
  decide (p0N ≤ ((oddSpins.length + 1 : ℕ) : ℤ) * (Dp : ℤ)) &&
  (List.range oddSpins.length).all fun ℓ =>
    let startN : ℤ := if ℓ = 0 then 3 else ((ℓ + 1 : ℕ) : ℤ)
    checkOddSpinBoxesTM2 S L sqrt2I αList sLoN sHiN eLoN eHiN Dr p0N Dp ℓ startN 1
      (oddSpins.getD ℓ [])

/-- Per-box decomposition lemma for `checkOddSpinBoxesTM2` (enables parallel low-RAM kernel
verification across independent box theorems). -/
theorem checkOddSpinBoxesTM2_cons {S L : ℕ} {sqrt2I : SInterval} {αList : Fin 5 → List ℤ}
    {sLoN sHiN eLoN eHiN : ℤ} {Dr : ℕ} {p0N : ℤ} {Dp ℓ : ℕ}
    {curN : ℤ} {curD : ℕ} {b : OddHeadBox} {rest : List OddHeadBox}
    (hmeta : (decide (0 < b.DΔ) && decide (1 ≤ b.K) && decide (b.loN ≤ b.hiN) &&
      (!b.isPole || (decide (1 ≤ ℓ) && decide (b.loN = ((ℓ + 1 : ℕ) : ℤ) * (b.DΔ : ℤ)))) &&
      decide (b.loN * (curD : ℤ) ≤ curN * (b.DΔ : ℤ)) &&
      decide (p0N * (b.DΔ : ℤ) ≤ (b.loN + (b.K : ℤ) * (b.DΔ : ℤ)) * (Dp : ℤ))) = true)
    (hbox : checkOddHeadBoxTM2 S L sqrt2I αList sLoN sHiN eLoN eHiN Dr ℓ b = true)
    (hrest : checkOddSpinBoxesTM2 S L sqrt2I αList sLoN sHiN eLoN eHiN Dr p0N Dp ℓ
      b.hiN b.DΔ rest = true) :
    checkOddSpinBoxesTM2 S L sqrt2I αList sLoN sHiN eLoN eHiN Dr p0N Dp ℓ curN curD
      (b :: rest) = true := by
  unfold checkOddSpinBoxesTM2
  rw [hmeta, hbox, hrest]; rfl

/-- Per-spin decomposition lemma for `checkOddContinuumTM2`. -/
theorem checkOddContinuumTM2_of_spins {S L : ℕ} {sqrt2I : SInterval} {αList : Fin 5 → List ℤ}
    {sLoN sHiN eLoN eHiN : ℤ} {Dr : ℕ} {p0N : ℤ} {Dp : ℕ}
    {oddSpins : List (List OddHeadBox)}
    (hcut : decide (p0N ≤ ((oddSpins.length + 1 : ℕ) : ℤ) * (Dp : ℤ)) = true)
    (hspins : ∀ ℓ < oddSpins.length,
      let startN : ℤ := if ℓ = 0 then 3 else ((ℓ + 1 : ℕ) : ℤ)
      checkOddSpinBoxesTM2 S L sqrt2I αList sLoN sHiN eLoN eHiN Dr p0N Dp ℓ startN 1
        (oddSpins.getD ℓ []) = true) :
    checkOddContinuumTM2 S L sqrt2I αList sLoN sHiN eLoN eHiN Dr p0N Dp oddSpins = true := by
  unfold checkOddContinuumTM2
  simp only [hcut, Bool.true_and, List.all_eq_true, List.mem_range]
  exact hspins

private theorem checkOddSpinBoxesTM2_sound {S L : ℕ} (hL : Odd L) (hS : 0 < S)
    {sqrt2I : SInterval} (h2 : sqrt2I.Mem S (Real.sqrt 2)) {Dα : ℕ} (hDα : 0 < Dα)
    (αList : Fin 5 → List ℤ) {sLoN sHiN eLoN eHiN : ℤ} {Dr : ℕ} (hDr : 0 < Dr)
    {p0N : ℤ} {Dp : ℕ} (hDp : 0 < Dp) {ds de Δ : ℝ} {ℓ : ℕ}
    (hs0 : (sLoN : ℝ) / (Dr : ℝ) ≤ ds) (hs1 : ds ≤ (sHiN : ℝ) / (Dr : ℝ))
    (he0 : (eLoN : ℝ) / (Dr : ℝ) ≤ de) (he1 : de ≤ (eHiN : ℝ) / (Dr : ℝ))
    (B : MixedOddBlockDataL L hL ds de Δ ℓ) (hgap : ℓ = 0 → 3 ≤ Δ)
    (hcone : ∀ C p : ℝ, (p0N : ℝ) / (Dp : ℝ) ≤ p → 0 ≤ C → C ≤ 2 * p ^ 2 →
      0 ≤ oddPsiL hL (mixedVecOfIntList L Dα αList) ds de C 1 p ∧
      0 ≤ oddPsiL hL (mixedVecOfIntList L Dα αList) ds de C (-1) p)
    (hΔlt : Δ < (p0N : ℝ) / (Dp : ℝ)) :
    ∀ (boxes : List OddHeadBox) (curN : ℤ) (curD : ℕ), 0 < curD →
      (curN : ℝ) / (curD : ℝ) ≤ Δ →
      checkOddSpinBoxesTM2 S L sqrt2I αList sLoN sHiN eLoN eHiN Dr p0N Dp ℓ curN curD boxes =
        true →
      0 ≤ mixedPairL (mixedVecOfIntList L Dα αList) B.vec := by
  have hDpR : (0 : ℝ) < (Dp : ℝ) := by exact_mod_cast hDp
  have hDαR : (0 : ℝ) < (Dα : ℝ) := by exact_mod_cast hDα
  have hspec : (ℓ = 0 ∧ 3 ≤ Δ) ∨ (1 ≤ ℓ ∧ (ℓ : ℝ) + 1 ≤ Δ) := by
    rcases B.hunit with ⟨rfl, _⟩ | ⟨hℓ1, hΔ'⟩
    · exact Or.inl ⟨rfl, hgap rfl⟩
    · exact Or.inr ⟨hℓ1, hΔ'.le⟩
  intro boxes
  induction boxes with
  | nil =>
    intro curN curD hcurD hcur hchk
    have hcurDR : (0 : ℝ) < (curD : ℝ) := by exact_mod_cast hcurD
    have hle : (p0N : ℝ) * (curD : ℝ) ≤ (curN : ℝ) * (Dp : ℝ) := by
      exact_mod_cast of_decide_eq_true hchk
    have hdiv : (p0N : ℝ) / (Dp : ℝ) ≤ (curN : ℝ) / (curD : ℝ) :=
      (div_le_div_iff₀ hDpR hcurDR).mpr hle
    linarith
  | cons b rest ih =>
    intro curN curD hcurD hcur hchk
    unfold checkOddSpinBoxesTM2 at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    have hDΔ : 0 < b.DΔ := hchk.1.1.1.1.1.1.1
    have hK : 1 ≤ b.K := hchk.1.1.1.1.1.1.2
    have hlo_hi : b.loN ≤ b.hiN := hchk.1.1.1.1.1.2
    have hpole_flag := hchk.1.1.1.1.2
    have hcov : b.loN * (curD : ℤ) ≤ curN * (b.DΔ : ℤ) := hchk.1.1.1.2
    have htailZ : p0N * (b.DΔ : ℤ) ≤ (b.loN + (b.K : ℤ) * (b.DΔ : ℤ)) * (Dp : ℤ) := hchk.1.1.2
    have hbox : checkOddHeadBoxTM2 S L sqrt2I αList sLoN sHiN eLoN eHiN Dr ℓ b = true := hchk.1.2
    have hrest := hchk.2
    have hDΔR : (0 : ℝ) < (b.DΔ : ℝ) := by exact_mod_cast hDΔ
    have hcurDR : (0 : ℝ) < (curD : ℝ) := by exact_mod_cast hcurD
    by_cases hle : Δ ≤ (b.hiN : ℝ) / (b.DΔ : ℝ)
    · have hlo : (b.loN : ℝ) / (b.DΔ : ℝ) ≤ Δ := by
        have hcovR : (b.loN : ℝ) * (curD : ℝ) ≤ (curN : ℝ) * (b.DΔ : ℝ) := by exact_mod_cast hcov
        exact le_trans ((div_le_div_iff₀ hDΔR hcurDR).mpr hcovR) hcur
      have hKreach : (p0N : ℝ) / (Dp : ℝ) ≤ Δ + (b.K : ℝ) := by
        have htailR : (p0N : ℝ) * (b.DΔ : ℝ) ≤
            ((b.loN : ℝ) + (b.K : ℝ) * (b.DΔ : ℝ)) * (Dp : ℝ) := by exact_mod_cast htailZ
        have hdiv : (p0N : ℝ) / (Dp : ℝ) ≤
            ((b.loN : ℝ) + (b.K : ℝ) * (b.DΔ : ℝ)) / (b.DΔ : ℝ) :=
          (div_le_div_iff₀ hDpR hDΔR).mpr htailR
        have hrhs : ((b.loN : ℝ) + (b.K : ℝ) * (b.DΔ : ℝ)) / (b.DΔ : ℝ) =
            (b.loN : ℝ) / (b.DΔ : ℝ) + (b.K : ℝ) := by field_simp [hDΔR.ne']
        linarith
      have htail_fn : ∀ k : ℕ, b.K ≤ k →
          0 ≤ oddPsiL hL (mixedVecOfIntList L Dα αList) ds de (casimir3d Δ ℓ)
            ((-1) ^ (ℓ + k)) (Δ + k) := fun k hk => by
        have hkR : (b.K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        have hc := casimir3d_in_physical_cone hspec (by linarith : Δ ≤ Δ + (k : ℝ))
        have hcp := hcone _ _ (by linarith) hc.1 hc.2
        rcases neg_one_pow_eq_or ℝ (ℓ + k) with hs | hs <;> rw [hs]
        · exact hcp.1
        · exact hcp.2
      have h0pos : 0 < mixRpCoeff Δ ℓ (de - ds) 0 :=
        lt_of_lt_of_le one_pos (one_le_mixRpCoeff_zero Δ ℓ (de - ds))
      unfold checkOddHeadBoxTM2 at hbox
      simp only [Bool.and_eq_true] at hbox
      set h : ℝ := ((b.hiN - b.loN : ℤ) : ℝ) / (b.DΔ : ℝ)
      have hh0 : 0 ≤ h := div_nonneg (by exact_mod_cast (by omega : 0 ≤ b.hiN - b.loN)) hDΔR.le
      have hh : (SInterval.ofRat S (b.hiN - b.loN) b.DΔ).Mem S h :=
        SInterval.mem_ofRat hS (b.hiN - b.loN) hDΔ
      cases hp : b.isPole
      · rw [hp] at hbox
        obtain ⟨hval, hpiv⟩ :=
          oddHeadValTM2_spec_regular hL hS h2 hDα αList hDr hK hDΔ hs0 hs1 he0 he1 hbox.1
        set t : ℝ := Δ - (b.loN : ℝ) / (b.DΔ : ℝ)
        have ht0 : 0 ≤ t := by dsimp only [t]; linarith
        have ht1 : t ≤ h := by dsimp only [t, h]; push_cast; rw [sub_div]; linarith
        have hΔeq : (b.loN : ℝ) / (b.DΔ : ℝ) + t = Δ := by dsimp only [t]; ring
        have hnn := TM2.nonneg_of_isNonneg hS hh0 hh hval hbox.2 t ht0 ht1
        dsimp only at hnn
        simp only [hΔeq] at hnn
        have hhead_sc := nonneg_of_mul_nonneg_right hnn hDαR
        have hhead_div : 0 ≤ ∑ k ∈ Finset.range b.K,
            (mixRpCoeff Δ ℓ (de - ds) k / mixRpCoeff Δ ℓ (de - ds) 0) * rhoCoord (1 / 2) ^ k *
              oddPsiL hL (mixedVecOfIntList L Dα αList) ds de (casimir3d Δ ℓ)
                ((-1) ^ (ℓ + k)) (Δ + k) := by
          have hfac : ∑ k ∈ Finset.range b.K,
              (mixRpCoeff Δ ℓ (de - ds) k / mixRpCoeff Δ ℓ (de - ds) 0) * rhoCoord (1 / 2) ^ k *
                oddPsiL hL (mixedVecOfIntList L Dα αList) ds de (casimir3d Δ ℓ)
                  ((-1) ^ (ℓ + k)) (Δ + k) =
              (∑ k ∈ Finset.range b.K,
                (mixRpCoeff Δ ℓ (de - ds) k * rhoCoord (1 / 2) ^ k) *
                  oddPsiL hL (mixedVecOfIntList L Dα αList) ds de (casimir3d Δ ℓ)
                    ((-1) ^ (ℓ + k)) (Δ + k)) / mixRpCoeff Δ ℓ (de - ds) 0 := by
            simp only [div_eq_mul_inv, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => by ring
          rw [hfac]; exact div_nonneg hhead_sc h0pos.le
        have hpivΔ : MixPivotsSymNe Δ ℓ (b.K - 1) := by
          have := hpiv t ht0 ht1; dsimp only at this; rwa [hΔeq] at this
        have hge := B.pair_ge_of_trunc_exact (mixedVecOfIntList L Dα αList) hK hpivΔ htail_fn
        exact le_trans (mul_nonneg (mul_nonneg B.hc0_pos.le (radialPow_zero_pos Δ).le) hhead_div)
          hge
      · rw [hp] at hbox hpole_flag
        simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hpole_flag
        obtain ⟨hℓ1, hlo_eq⟩ := hpole_flag
        obtain ⟨hval, hpiv⟩ :=
          oddHeadValTM2_spec_pole hL hS h2 hDα αList hDr hℓ1 hK hDΔ hs0 hs1 he0 he1 hbox.1
        have hΔgt : (ℓ : ℝ) + 1 < Δ := by
          rcases B.hunit with ⟨rfl, _⟩ | ⟨_, hgt⟩
          · omega
          · exact hgt
        have hloR : (b.loN : ℝ) / (b.DΔ : ℝ) = (ℓ : ℝ) + 1 := by
          have : (b.loN : ℝ) = ((ℓ : ℝ) + 1) * (b.DΔ : ℝ) := by
            have h1 : (b.loN : ℝ) = (((ℓ + 1 : ℕ) : ℤ) : ℝ) * (b.DΔ : ℝ) := by
              exact_mod_cast hlo_eq
            simpa [Int.cast_natCast, Nat.cast_add, Nat.cast_one] using h1
          rw [this, mul_div_cancel_right₀ _ hDΔR.ne']
        set t : ℝ := Δ - ((ℓ : ℝ) + 1)
        have ht0 : 0 < t := by dsimp only [t]; linarith
        have ht1 : t ≤ h := by
          dsimp only [t, h]; push_cast; rw [sub_div, hloR]; linarith
        have hΔeq : (ℓ : ℝ) + 1 + t = Δ := by dsimp only [t]; ring
        have hnn := TM2.nonneg_of_isNonneg hS hh0 hh hval hbox.2 t ht0.le ht1
        dsimp only at hnn
        have hrew : ∑ k ∈ Finset.range b.K,
            (tMixRpCoeffR ℓ (de - ds) t k * rhoCoord (1 / 2) ^ k) *
              oddPsiL hL (mixedVecOfIntList L Dα αList) ds de (casimir3d ((ℓ : ℝ) + 1 + t) ℓ)
                ((-1) ^ (ℓ + k)) ((ℓ : ℝ) + 1 + t + (k : ℝ)) =
            t * mixRpCoeff Δ ℓ (de - ds) 0 * ∑ k ∈ Finset.range b.K,
              (mixRpCoeff Δ ℓ (de - ds) k / mixRpCoeff Δ ℓ (de - ds) 0) * rhoCoord (1 / 2) ^ k *
                oddPsiL hL (mixedVecOfIntList L Dα αList) ds de (casimir3d Δ ℓ)
                  ((-1) ^ (ℓ + k)) (Δ + (k : ℝ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [tMixRpCoeffR_eq_mul_of_pos hℓ1 (de - ds) ht0 k, hΔeq]
          field_simp [h0pos.ne']
        rw [hrew] at hnn
        have hhead_div : 0 ≤ ∑ k ∈ Finset.range b.K,
            (mixRpCoeff Δ ℓ (de - ds) k / mixRpCoeff Δ ℓ (de - ds) 0) * rhoCoord (1 / 2) ^ k *
              oddPsiL hL (mixedVecOfIntList L Dα αList) ds de (casimir3d Δ ℓ)
                ((-1) ^ (ℓ + k)) (Δ + (k : ℝ)) := by
          have hmul_pos : 0 < (Dα : ℝ) * (t * mixRpCoeff Δ ℓ (de - ds) 0) :=
            mul_pos hDαR (mul_pos ht0 h0pos)
          exact nonneg_of_mul_nonneg_right (by linarith) hmul_pos
        have hpivΔ : MixPivotsSymNe Δ ℓ (b.K - 1) := by
          have := hpiv t ht0 ht1; dsimp only at this; rwa [hΔeq] at this
        have hge := B.pair_ge_of_trunc_exact (mixedVecOfIntList L Dα αList) hK hpivΔ htail_fn
        exact le_trans (mul_nonneg (mul_nonneg B.hc0_pos.le (radialPow_zero_pos Δ).le) hhead_div)
          hge
    · push Not at hle
      exact ih b.hiN b.DΔ hDΔ hle.le hrest

theorem oddContinuum_nonneg_on_rect_of_check {S L : ℕ} (hL : Odd L) (hS : 0 < S)
    {sqrt2I : SInterval} (h2 : sqrt2I.Mem S (Real.sqrt 2)) {Dα : ℕ} (hDα : 0 < Dα)
    (αList : Fin 5 → List ℤ) {sLoN sHiN eLoN eHiN : ℤ} {Dr : ℕ} (hDr : 0 < Dr)
    {p0N : ℤ} {Dp : ℕ} (hDp : 0 < Dp) (oddSpins : List (List OddHeadBox))
    (hO : checkOddContinuumTM2 S L sqrt2I αList sLoN sHiN eLoN eHiN Dr p0N Dp oddSpins = true)
    {ds de Δ : ℝ} {ℓ : ℕ}
    (hs0 : (sLoN : ℝ) / (Dr : ℝ) ≤ ds) (hs1 : ds ≤ (sHiN : ℝ) / (Dr : ℝ))
    (he0 : (eLoN : ℝ) / (Dr : ℝ) ≤ de) (he1 : de ≤ (eHiN : ℝ) / (Dr : ℝ))
    (B : MixedOddBlockDataL L hL ds de Δ ℓ) (hgap : ℓ = 0 → 3 ≤ Δ)
    (hcone : ∀ C p : ℝ, (p0N : ℝ) / (Dp : ℝ) ≤ p → 0 ≤ C → C ≤ 2 * p ^ 2 →
      0 ≤ oddPsiL hL (mixedVecOfIntList L Dα αList) ds de C 1 p ∧
      0 ≤ oddPsiL hL (mixedVecOfIntList L Dα αList) ds de C (-1) p) :
    0 ≤ mixedPairL (mixedVecOfIntList L Dα αList) B.vec := by
  by_cases hΔge : (p0N : ℝ) / (Dp : ℝ) ≤ Δ
  · exact B.pair_nonneg_of_cone_K0 (mixedVecOfIntList L Dα αList) hgap hΔge
      (fun C p hp hC0 hC1 => (hcone C p hp hC0 hC1).1)
      (fun C p hp hC0 hC1 => (hcone C p hp hC0 hC1).2)
  · push Not at hΔge
    unfold checkOddContinuumTM2 at hO
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hO
    have hDpR : (0 : ℝ) < (Dp : ℝ) := by exact_mod_cast hDp
    have hspin_cut : (p0N : ℝ) / (Dp : ℝ) ≤ ((oddSpins.length + 1 : ℕ) : ℝ) := by
      have h1 : (p0N : ℝ) ≤ ((oddSpins.length + 1 : ℕ) : ℝ) * (Dp : ℝ) := by
        exact_mod_cast hO.1
      exact (div_le_iff₀ hDpR).mpr h1
    have hℓ_lt : ℓ < oddSpins.length := by
      by_contra hge; push Not at hge
      rcases B.hunit with ⟨rfl, _⟩ | ⟨_, hΔ1⟩
      · have hlen0 : oddSpins.length = 0 := by omega
        have h3 := hgap rfl
        simp only [hlen0, zero_add, Nat.cast_one] at hspin_cut
        linarith
      · have hle : ((oddSpins.length + 1 : ℕ) : ℝ) ≤ (ℓ : ℝ) + 1 := by
          push_cast; linarith [show (oddSpins.length : ℝ) ≤ (ℓ : ℝ) by exact_mod_cast hge]
        linarith
    have hbox := hO.2 ℓ hℓ_lt
    set startN : ℤ := if ℓ = 0 then 3 else ((ℓ + 1 : ℕ) : ℤ)
    have hstart : (startN : ℝ) / ((1 : ℕ) : ℝ) ≤ Δ := by
      dsimp only [startN]
      simp only [Nat.cast_one, div_one]
      split_ifs with h0
      · exact_mod_cast hgap h0
      · rcases B.hunit with ⟨h0', _⟩ | ⟨_, hΔ1⟩
        · exact absurd h0' h0
        · simpa [Int.cast_natCast, Nat.cast_add, Nat.cast_one] using hΔ1.le
    exact checkOddSpinBoxesTM2_sound hL hS h2 hDα αList hDr hDp hs0 hs1 he0 he1 B hgap hcone hΔge
      (oddSpins.getD ℓ []) startN 1 (by decide) hstart hbox

/-! ### D.5. Isolated `(ε, σ)` Matrix Certification & Master Rectangle Exclusion Theorem -/

/-- Kernel-decidable isolated `(ε, σ)` `2 × 2` PSD check across `[sLo, sHi] × [eLo, eHi]`,
combining `evenHeadMatTM2` for `ε`, `oddHeadValTM2` for `σ`, and dyadic `isoKappaI` for
`(4 * rhoCoord (1 / 2)) ^ (ds - de)`, with infinite radial tails discharged by the extended
cone `p ≥ p0N / Dp`. -/
def checkIsoRectTM2 (S L M : ℕ) (sqrt2I : SInterval) (roots : List SInterval)
    (αList : Fin 5 → List ℤ) (sLoN sHiN eLoN eHiN : ℤ) (Dr : ℕ)
    (p0N : ℤ) (Dp Keps Ksig : ℕ) : Bool :=
  decide (1 ≤ Keps) && decide (1 ≤ Ksig) &&
  decide (0 < sLoN) && decide (sLoN ≤ sHiN) && decide (sHiN ≤ eLoN) && decide (eLoN ≤ eHiN) &&
  decide (p0N * (Dr : ℤ) ≤ (eLoN + 2 * (Keps : ℤ) * (Dr : ℤ)) * (Dp : ℤ)) &&
  decide (p0N * (Dr : ℤ) ≤ (sLoN + (Ksig : ℤ) * (Dr : ℤ)) * (Dp : ℤ)) &&
  let (m11E, m12E, m22E, okE) :=
    evenHeadMatTM2 S L sqrt2I αList sLoN sHiN eLoN eHiN Dr 0 Keps eLoN eHiN Dr
  let (valS, okS) :=
    oddHeadValTM2 S L sqrt2I αList sLoN sHiN eLoN eHiN Dr 0 Ksig sLoN sHiN Dr false
  let hsI := SInterval.ofRat S (sHiN - sLoN) Dr
  let heI := SInterval.ofRat S (eHiN - eLoN) Dr
  let κI := isoKappaI S M roots sLoN sHiN eLoN eHiN Dr
  let sigTermI := κI.mul S (valS.range S hsI)
  okE && okS && TM2.isPsd S heI (m11E.add (TM2.const sigTermI)) m12E m22E

theorem iso_nonneg_on_rect_of_check.{u, v} {S L M : ℕ} (hL : Odd L) (hS : 0 < S)
    {sqrt2I : SInterval} (h2 : sqrt2I.Mem S (Real.sqrt 2)) {roots : List SInterval}
    (hroots : checkDyadicRoots S M sqrt2I roots = true)
    {Dα : ℕ} (hDα : 0 < Dα) (αList : Fin 5 → List ℤ)
    {sLoN sHiN eLoN eHiN : ℤ} {Dr : ℕ} (hDr : 0 < Dr)
    {wStart p0N : ℤ} {Dw Dp Keps Ksig : ℕ} (hDw : 0 < Dw) (hDp : 0 < Dp) (hp0 : 0 < p0N)
    (hbound : 8 * wStart * p0N ^ 2 ≤ -9 * (Dw : ℤ) * (Dp : ℤ) ^ 2)
    (hiso : checkIsoRectTM2 S L M sqrt2I roots αList sLoN sHiN eLoN eHiN Dr p0N Dp Keps Ksig =
      true)
    {ds de : ℝ}
    (hs0 : (sLoN : ℝ) / (Dr : ℝ) ≤ ds) (hs1 : ds ≤ (sHiN : ℝ) / (Dr : ℝ))
    (he0 : (eLoN : ℝ) / (Dr : ℝ) ≤ de) (he1 : de ≤ (eHiN : ℝ) / (Dr : ℝ))
    (hconeE : ∀ C p : ℝ, (p0N : ℝ) / (Dp : ℝ) ≤ p →
      2 * ((wStart : ℝ) / (Dw : ℝ)) * p ^ 2 ≤ C → C ≤ 2 * p ^ 2 →
      ∀ x y : ℝ, 0 ≤ evenQuadL hL (mixedVecOfIntList L Dα αList) ds de C p x y)
    (hconeO : ∀ C p : ℝ, (p0N : ℝ) / (Dp : ℝ) ≤ p →
      2 * ((wStart : ℝ) / (Dw : ℝ)) * p ^ 2 ≤ C → C ≤ 2 * p ^ 2 →
      0 ≤ oddPsiL hL (mixedVecOfIntList L Dα αList) ds de C 1 p ∧
      0 ≤ oddPsiL hL (mixedVecOfIntList L Dα αList) ds de C (-1) p)
    (Sol : MixedCorrelator3DSolutionL.{u, v} L hL ds de) (x y : ℝ) :
    0 ≤ mixedPairL (mixedVecOfIntList L Dα αList) (Sol.epsBlock.vec x y) +
      x ^ 2 * mixedPairL (mixedVecOfIntList L Dα αList) Sol.sigBlock.vec := by
  unfold checkIsoRectTM2 at hiso
  dsimp only at hiso
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hiso
  have hcond := hiso.1
  have hbody := hiso.2
  have hKeps : 1 ≤ Keps := hcond.1.1.1.1.1.1.1
  have hKsig : 1 ≤ Ksig := hcond.1.1.1.1.1.1.2
  have hsLo_pos : 0 < sLoN := hcond.1.1.1.1.1.2
  have hs_le : sLoN ≤ sHiN := hcond.1.1.1.1.2
  have hse_le : sHiN ≤ eLoN := hcond.1.1.1.2
  have he_le : eLoN ≤ eHiN := hcond.1.1.2
  have htailE_Z : p0N * (Dr : ℤ) ≤ (eLoN + 2 * (Keps : ℤ) * (Dr : ℤ)) * (Dp : ℤ) := hcond.1.2
  have htailS_Z : p0N * (Dr : ℤ) ≤ (sLoN + (Ksig : ℤ) * (Dr : ℤ)) * (Dp : ℤ) := hcond.2
  have hokE := hbody.1.1
  have hokS := hbody.1.2
  have hpsd_flag := hbody.2
  have hDrR : (0 : ℝ) < (Dr : ℝ) := by exact_mod_cast hDr
  have hDpR : (0 : ℝ) < (Dp : ℝ) := by exact_mod_cast hDp
  have hDαR : (0 : ℝ) < (Dα : ℝ) := by exact_mod_cast hDα
  have hds0 : 0 ≤ ds := le_trans (div_nonneg (by exact_mod_cast hsLo_pos.le) hDrR.le) hs0
  have hde0 : 0 ≤ de := by
    have heLo0 : 0 ≤ eLoN := by omega
    exact le_trans (div_nonneg (by exact_mod_cast heLo0) hDrR.le) he0
  obtain ⟨⟨f11E, f12E, f22E, hf11E, hf12E, hf22E, hquadE⟩, hpivE⟩ :=
    evenHeadMatTM2_spec hL hS h2 hDα αList hDr Even.zero hKeps hDr hs0 hs1 he0 he1 hokE
  obtain ⟨hvalS, hpivS⟩ :=
    oddHeadValTM2_spec_regular hL hS h2 hDα αList hDr hKsig hDr hs0 hs1 he0 he1 hokS
  set hs : ℝ := ((sHiN - sLoN : ℤ) : ℝ) / (Dr : ℝ)
  set he : ℝ := ((eHiN - eLoN : ℤ) : ℝ) / (Dr : ℝ)
  have hhs0 : 0 ≤ hs := div_nonneg (by exact_mod_cast (by omega : 0 ≤ sHiN - sLoN)) hDrR.le
  have hhe0 : 0 ≤ he := div_nonneg (by exact_mod_cast (by omega : 0 ≤ eHiN - eLoN)) hDrR.le
  have hhsI : (SInterval.ofRat S (sHiN - sLoN) Dr).Mem S hs :=
    SInterval.mem_ofRat hS (sHiN - sLoN) hDr
  have hheI : (SInterval.ofRat S (eHiN - eLoN) Dr).Mem S he :=
    SInterval.mem_ofRat hS (eHiN - eLoN) hDr
  set ts : ℝ := ds - (sLoN : ℝ) / (Dr : ℝ)
  set te : ℝ := de - (eLoN : ℝ) / (Dr : ℝ)
  have hts0 : 0 ≤ ts := by dsimp only [ts]; linarith
  have hts1 : ts ≤ hs := by dsimp only [ts, hs]; push_cast; rw [sub_div]; linarith
  have hte0 : 0 ≤ te := by dsimp only [te]; linarith
  have hte1 : te ≤ he := by dsimp only [te, he]; push_cast; rw [sub_div]; linarith
  have hds_eq : (sLoN : ℝ) / (Dr : ℝ) + ts = ds := by dsimp only [ts]; ring
  have hde_eq : (eLoN : ℝ) / (Dr : ℝ) + te = de := by dsimp only [te]; ring
  have hκ := isoKappaI_mem hS h2 hroots hDr hse_le hs0 hs1 he0 he1
  have hS_at := TM2.mem_range hS hhsI hvalS hts0 hts1
  dsimp only at hS_at
  simp only [hds_eq] at hS_at
  have hsigTerm := SInterval.mem_mul hS hκ hS_at
  have hm11_comb := TM2.mem_add hf11E (TM2.mem_const he hsigTerm)
  have hpsd := TM2.quadForm_nonneg_of_isPsd hS hhe0 hheI hm11_comb hf12E hf22E hpsd_flag te hte0
    hte1 x y
  have hqE := hquadE te x y
  dsimp only at hqE
  simp only [hde_eq] at hqE
  have hbracket : 0 ≤ (∑ k ∈ Finset.range Keps,
      (eqLevelSum de 0 (2 * k) * rhoCoord (1 / 2) ^ (2 * k)) *
        evenQuadL hL (mixedVecOfIntList L Dα αList) ds de (casimir3d de 0) (de + 2 * (k : ℝ))
          x y) +
      x ^ 2 * ((4 * rhoCoord (1 / 2)) ^ (ds - de) * ∑ k ∈ Finset.range Ksig,
        (mixRpCoeff ds 0 (de - ds) k * rhoCoord (1 / 2) ^ k) *
          oddPsiL hL (mixedVecOfIntList L Dα αList) ds de (casimir3d ds 0)
            ((-1) ^ (0 + k)) (ds + (k : ℝ))) := by
    have hsc : 0 ≤ (Dα : ℝ) * ((∑ k ∈ Finset.range Keps,
        (eqLevelSum de 0 (2 * k) * rhoCoord (1 / 2) ^ (2 * k)) *
          evenQuadL hL (mixedVecOfIntList L Dα αList) ds de (casimir3d de 0) (de + 2 * (k : ℝ))
            x y) +
        x ^ 2 * ((4 * rhoCoord (1 / 2)) ^ (ds - de) * ∑ k ∈ Finset.range Ksig,
          (mixRpCoeff ds 0 (de - ds) k * rhoCoord (1 / 2) ^ k) *
            oddPsiL hL (mixedVecOfIntList L Dα αList) ds de (casimir3d ds 0)
              ((-1) ^ (0 + k)) (ds + (k : ℝ)))) := by
      have hlin : (Dα : ℝ) * ((∑ k ∈ Finset.range Keps,
            (eqLevelSum de 0 (2 * k) * rhoCoord (1 / 2) ^ (2 * k)) *
              evenQuadL hL (mixedVecOfIntList L Dα αList) ds de (casimir3d de 0)
                (de + 2 * (k : ℝ)) x y) +
          x ^ 2 * ((4 * rhoCoord (1 / 2)) ^ (ds - de) * ∑ k ∈ Finset.range Ksig,
            (mixRpCoeff ds 0 (de - ds) k * rhoCoord (1 / 2) ^ k) *
              oddPsiL hL (mixedVecOfIntList L Dα αList) ds de (casimir3d ds 0)
                ((-1) ^ (0 + k)) (ds + (k : ℝ)))) =
          x ^ 2 * (f11E te + (4 * rhoCoord (1 / 2)) ^ (ds - de) * ((Dα : ℝ) *
            ∑ k ∈ Finset.range Ksig, (mixRpCoeff ds 0 (de - ds) k * rhoCoord (1 / 2) ^ k) *
              oddPsiL hL (mixedVecOfIntList L Dα αList) ds de (casimir3d ds 0)
                ((-1) ^ (0 + k)) (ds + (k : ℝ)))) +
            2 * x * y * f12E te + y ^ 2 * f22E te := by
        rw [mul_add, hqE]; ring
      rw [hlin]; exact hpsd
    exact nonneg_of_mul_nonneg_right hsc hDαR
  have hpivE' : EqPivotsSymNe de 0 (2 * (Keps - 1)) := by
    have := hpivE te hte0 hte1; dsimp only at this; rwa [hde_eq] at this
  have hpivS' : MixPivotsSymNe ds 0 (Ksig - 1) := by
    have := hpivS ts hts0 hts1; dsimp only at this; rwa [hds_eq] at this
  have hreachE : (p0N : ℝ) / (Dp : ℝ) ≤ de + 2 * (Keps : ℝ) := by
    have h1 : (p0N : ℝ) * (Dr : ℝ) ≤ ((eLoN : ℝ) + 2 * (Keps : ℝ) * (Dr : ℝ)) * (Dp : ℝ) := by
      exact_mod_cast htailE_Z
    have h2' := (div_le_div_iff₀ hDpR hDrR).mpr h1
    have h3 : ((eLoN : ℝ) + 2 * (Keps : ℝ) * (Dr : ℝ)) / (Dr : ℝ) =
        (eLoN : ℝ) / (Dr : ℝ) + 2 * (Keps : ℝ) := by field_simp [hDrR.ne']
    linarith
  have hreachS : (p0N : ℝ) / (Dp : ℝ) ≤ ds + (Ksig : ℝ) := by
    have h1 : (p0N : ℝ) * (Dr : ℝ) ≤ ((sLoN : ℝ) + (Ksig : ℝ) * (Dr : ℝ)) * (Dp : ℝ) := by
      exact_mod_cast htailS_Z
    have h2' := (div_le_div_iff₀ hDpR hDrR).mpr h1
    have h3 : ((sLoN : ℝ) + (Ksig : ℝ) * (Dr : ℝ)) / (Dr : ℝ) =
        (sLoN : ℝ) / (Dr : ℝ) + (Ksig : ℝ) := by field_simp [hDrR.ne']
    linarith
  have hgeE := Sol.epsBlock.pair_ge_of_trunc_exact (mixedVecOfIntList L Dα αList) hKeps hpivE' x y
    (fun k hk => by
      have hkR : (Keps : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hc := casimir3d_scalar_in_extended_cone_gen hDw hDp hp0 hbound hde0
        (by linarith : de ≤ de + 2 * (k : ℝ)) (by linarith)
      exact hconeE _ _ (by linarith) hc.1 hc.2 x y)
  have hgeS := Sol.sigBlock.pair_ge_of_trunc_exact (mixedVecOfIntList L Dα αList) hKsig hpivS'
    (fun k hk => by
      have hkR : (Ksig : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hc := casimir3d_scalar_in_extended_cone_gen hDw hDp hp0 hbound hds0
        (by linarith : ds ≤ ds + (k : ℝ)) (by linarith)
      have hcp := hconeO _ _ (by linarith) hc.1 hc.2
      rcases neg_one_pow_eq_or ℝ (0 + k) with hs' | hs' <;> rw [hs']
      · exact hcp.1
      · exact hcp.2)
  have hrho_pos : 0 < rhoCoord (1 / 2) := by
    have := four_rhoCoord_half_pos; linarith
  have hnormE : Sol.epsBlock.F.levelSum 0 * radialPow de 0 = (4 * rhoCoord (1 / 2)) ^ de := by
    rw [Sol.heps_norm, radialPow, add_zero, Real.mul_rpow (by norm_num) hrho_pos.le]
  have hnormS : Sol.sigBlock.F.rpCoeff 0 * radialPow ds 0 = (4 * rhoCoord (1 / 2)) ^ ds := by
    rw [Sol.hsig_norm, radialPow, add_zero, Real.mul_rpow (by norm_num) hrho_pos.le]
  rw [hnormE] at hgeE
  rw [hnormS] at hgeS
  simp only [eqLevelSum_spin0_zero, div_one] at hgeE
  simp only [mixRpCoeff_spin0_zero, div_one] at hgeS
  have hpow_split : (4 * rhoCoord (1 / 2)) ^ ds =
      (4 * rhoCoord (1 / 2)) ^ de * (4 * rhoCoord (1 / 2)) ^ (ds - de) := by
    rw [← Real.rpow_add four_rhoCoord_half_pos]; congr 1; ring
  have hpowE_pos : 0 ≤ (4 * rhoCoord (1 / 2)) ^ de :=
    (Real.rpow_pos_of_pos four_rhoCoord_half_pos de).le
  have hmul := mul_nonneg hpowE_pos hbracket
  have hS_x2 := mul_le_mul_of_nonneg_left hgeS (sq_nonneg x)
  rw [hpow_split] at hS_x2
  have hsum_eq : (4 * rhoCoord (1 / 2)) ^ de * ((∑ k ∈ Finset.range Keps,
        (eqLevelSum de 0 (2 * k) * rhoCoord (1 / 2) ^ (2 * k)) *
          evenQuadL hL (mixedVecOfIntList L Dα αList) ds de (casimir3d de 0) (de + 2 * (k : ℝ))
            x y) +
        x ^ 2 * ((4 * rhoCoord (1 / 2)) ^ (ds - de) * ∑ k ∈ Finset.range Ksig,
          (mixRpCoeff ds 0 (de - ds) k * rhoCoord (1 / 2) ^ k) *
            oddPsiL hL (mixedVecOfIntList L Dα αList) ds de (casimir3d ds 0)
              ((-1) ^ (0 + k)) (ds + (k : ℝ)))) =
      (4 * rhoCoord (1 / 2)) ^ de * (∑ k ∈ Finset.range Keps,
        eqLevelSum de 0 (2 * k) * rhoCoord (1 / 2) ^ (2 * k) *
          evenQuadL hL (mixedVecOfIntList L Dα αList) ds de (casimir3d de 0) (de + 2 * (k : ℝ))
            x y) +
      x ^ 2 * ((4 * rhoCoord (1 / 2)) ^ de * (4 * rhoCoord (1 / 2)) ^ (ds - de) *
        ∑ k ∈ Finset.range Ksig,
          mixRpCoeff ds 0 (de - ds) k * rhoCoord (1 / 2) ^ k *
            oddPsiL hL (mixedVecOfIntList L Dα αList) ds de (casimir3d ds 0)
              ((-1) ^ (0 + k)) (ds + (k : ℝ))) := by ring
  linarith

/-- **Master arbitrary-`Λ` 2D-rectangle exclusion theorem (`P46-C2b-5`):**
given a verified extended physical cone `p ≥ p0N/Dp, 2(wStart/Dw) p² ≤ C ≤ 2 p²` (via either
zero-witness or witness-checked `Bootstrap3DBlockPolyReflect`) and the four kernel-decidable
checks `hid`, `hroots`, `hiso`, `hE`, `hO`, excludes `isingMixedL.{u, v} L hL ds de` across the
entire 2D rectangle `[sLoN/Dr, sHiN/Dr] × [eLoN/Dr, eHiN/Dr]`. -/
theorem not_isingMixedL_on_rect_of_cert.{u, v} {S L M : ℕ} (hL : Odd L) (hS : 0 < S)
    {sqrt2I : SInterval} (h2 : sqrt2I.Mem S (Real.sqrt 2)) {roots : List SInterval}
    (hroots : checkDyadicRoots S M sqrt2I roots = true)
    {Dα : ℕ} (hDα : 0 < Dα) (αList : Fin 5 → List ℤ)
    {sLoN sHiN eLoN eHiN : ℤ} {Dr : ℕ} (hDr : 0 < Dr)
    {wStart p0N : ℤ} {Dw Dp Keps Ksig : ℕ} (hDw : 0 < Dw) (hDp : 0 < Dp) (hp0 : 0 < p0N)
    (hbound : 8 * wStart * p0N ^ 2 ≤ -9 * (Dw : ℤ) * (Dp : ℤ) ^ 2)
    (evenSpins : List (List EvenHeadBox)) (oddSpins : List (List OddHeadBox))
    (hid : checkIdRectI S L αList sLoN sHiN eLoN eHiN Dr = true)
    (hiso : checkIsoRectTM2 S L M sqrt2I roots αList sLoN sHiN eLoN eHiN Dr p0N Dp Keps Ksig =
      true)
    (hE : checkEvenContinuumTM2 S L sqrt2I αList sLoN sHiN eLoN eHiN Dr p0N Dp evenSpins = true)
    (hO : checkOddContinuumTM2 S L sqrt2I αList sLoN sHiN eLoN eHiN Dr p0N Dp oddSpins = true)
    (hconeE : ∀ ds de C p : ℝ,
      (sLoN : ℝ) / (Dr : ℝ) ≤ ds → ds ≤ (sHiN : ℝ) / (Dr : ℝ) →
      (eLoN : ℝ) / (Dr : ℝ) ≤ de → de ≤ (eHiN : ℝ) / (Dr : ℝ) →
      (p0N : ℝ) / (Dp : ℝ) ≤ p →
      2 * ((wStart : ℝ) / (Dw : ℝ)) * p ^ 2 ≤ C → C ≤ 2 * p ^ 2 →
      ∀ x y : ℝ, 0 ≤ evenQuadL hL (mixedVecOfIntList L Dα αList) ds de C p x y)
    (hconeO : ∀ ds de C p : ℝ,
      (sLoN : ℝ) / (Dr : ℝ) ≤ ds → ds ≤ (sHiN : ℝ) / (Dr : ℝ) →
      (eLoN : ℝ) / (Dr : ℝ) ≤ de → de ≤ (eHiN : ℝ) / (Dr : ℝ) →
      (p0N : ℝ) / (Dp : ℝ) ≤ p →
      2 * ((wStart : ℝ) / (Dw : ℝ)) * p ^ 2 ≤ C → C ≤ 2 * p ^ 2 →
      0 ≤ oddPsiL hL (mixedVecOfIntList L Dα αList) ds de C 1 p ∧
      0 ≤ oddPsiL hL (mixedVecOfIntList L Dα αList) ds de C (-1) p)
    {ds de : ℝ}
    (hs0 : (sLoN : ℝ) / (Dr : ℝ) ≤ ds) (hs1 : ds ≤ (sHiN : ℝ) / (Dr : ℝ))
    (he0 : (eLoN : ℝ) / (Dr : ℝ) ≤ de) (he1 : de ≤ (eHiN : ℝ) / (Dr : ℝ)) :
    ¬ isingMixedL.{u, v} L hL ds de := by
  have hw_nonpos : (wStart : ℝ) ≤ 0 := by
    have hDwR : (0 : ℝ) < (Dw : ℝ) := by exact_mod_cast hDw
    have hDpR : (0 : ℝ) < (Dp : ℝ) := by exact_mod_cast hDp
    have hp0R : (0 : ℝ) < (p0N : ℝ) := by exact_mod_cast hp0
    have hbR : 8 * (wStart : ℝ) * (p0N : ℝ) ^ 2 ≤ -9 * (Dw : ℝ) * (Dp : ℝ) ^ 2 := by
      exact_mod_cast hbound
    by_contra hpos; push Not at hpos
    have h1 : (0 : ℝ) < 8 * (wStart : ℝ) * (p0N : ℝ) ^ 2 := by positivity
    have h2' : -9 * (Dw : ℝ) * (Dp : ℝ) ^ 2 < 0 := by
      nlinarith [mul_pos hDwR (sq_pos_of_pos hDpR)]
    linarith
  have hDwR : (0 : ℝ) < (Dw : ℝ) := by exact_mod_cast hDw
  have hconeE_phys : ∀ ds' de', (sLoN : ℝ) / (Dr : ℝ) ≤ ds' → ds' ≤ (sHiN : ℝ) / (Dr : ℝ) →
      (eLoN : ℝ) / (Dr : ℝ) ≤ de' → de' ≤ (eHiN : ℝ) / (Dr : ℝ) →
      ∀ C p : ℝ, (p0N : ℝ) / (Dp : ℝ) ≤ p → 0 ≤ C → C ≤ 2 * p ^ 2 →
      ∀ x y : ℝ, 0 ≤ evenQuadL hL (mixedVecOfIntList L Dα αList) ds' de' C p x y :=
    fun ds' de' hs0' hs1' he0' he1' C p hp hC0 hC1 x y =>
      hconeE ds' de' C p hs0' hs1' he0' he1' hp (by
        have : 2 * ((wStart : ℝ) / (Dw : ℝ)) * p ^ 2 ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonneg_of_nonpos (by norm_num)
              (div_nonpos_of_nonpos_of_nonneg hw_nonpos hDwR.le))
            (sq_nonneg p)
        linarith) hC1 x y
  have hconeO_phys : ∀ ds' de', (sLoN : ℝ) / (Dr : ℝ) ≤ ds' → ds' ≤ (sHiN : ℝ) / (Dr : ℝ) →
      (eLoN : ℝ) / (Dr : ℝ) ≤ de' → de' ≤ (eHiN : ℝ) / (Dr : ℝ) →
      ∀ C p : ℝ, (p0N : ℝ) / (Dp : ℝ) ≤ p → 0 ≤ C → C ≤ 2 * p ^ 2 →
      0 ≤ oddPsiL hL (mixedVecOfIntList L Dα αList) ds' de' C 1 p ∧
      0 ≤ oddPsiL hL (mixedVecOfIntList L Dα αList) ds' de' C (-1) p :=
    fun ds' de' hs0' hs1' he0' he1' C p hp hC0 hC1 =>
      hconeO ds' de' C p hs0' hs1' he0' he1' hp (by
        have : 2 * ((wStart : ℝ) / (Dw : ℝ)) * p ^ 2 ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonneg_of_nonpos (by norm_num)
              (div_nonpos_of_nonpos_of_nonneg hw_nonpos hDwR.le))
            (sq_nonneg p)
        linarith) hC1
  exact not_isingMixedL_on_rect (mixedVecOfIntList L Dα αList)
    (fun ds' de' hs0' hs1' he0' he1' =>
      mixedPairL_identity_pos_of_checkIdRectI hL hS hDα αList hDr hid hs0' hs1' he0' he1')
    (fun ds' de' hs0' hs1' he0' he1' Sol x y =>
      iso_nonneg_on_rect_of_check hL hS h2 hroots hDα αList hDr hDw hDp hp0 hbound hiso
        hs0' hs1' he0' he1'
        (fun C p hp hC0 hC1 => hconeE ds' de' C p hs0' hs1' he0' he1' hp hC0 hC1)
        (fun C p hp hC0 hC1 => hconeO ds' de' C p hs0' hs1' he0' he1' hp hC0 hC1)
        Sol x y)
    (fun ds' de' hs0' hs1' he0' he1' Sol i x y =>
      evenContinuum_nonneg_on_rect_of_check hL hS h2 hDα αList hDr hDp evenSpins hE
        hs0' hs1' he0' he1' (Sol.blockE i) (Sol.gapE i)
        (hconeE_phys ds' de' hs0' hs1' he0' he1') x y)
    (fun ds' de' hs0' hs1' he0' he1' Sol k =>
      oddContinuum_nonneg_on_rect_of_check hL hS h2 hDα αList hDr hDp oddSpins hO
        hs0' hs1' he0' he1' (Sol.blockO k) (Sol.gapO k)
        (hconeO_phys ds' de' hs0' hs1' he0' he1'))
    hs0 hs1 he0 he1

end FullRectExclusionCert

end Bootstrap3D
end Criticality
end Ising
end StatMech

