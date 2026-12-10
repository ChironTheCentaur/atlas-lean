/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Onsager.OnsagerFormula
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Onsager's 2D Ising Phase Transition Capstone

Complete thermodynamic-limit free energy for all real inverse temperatures `β : ℝ`, exact
logarithmic divergence of the second derivative (specific heat, critical exponent `α = 0`) as
`β → β_c⁺`, non-analyticity of the free energy at `β_c = ½ log (1 + √2)`, and the unconditional
2D Ising phase-transition theorem.

## i. Overview

`OnsagerFormula.lean` establishes the ferromagnetic thermodynamic limit (`β ≥ 0`) of the `L × L`
torus Ising pressure `log Z_L(β) / L² → ons_pressure β` and its continuity at `β_c`. This module
closes the remaining three gaps needed for the full Onsager phase-transition capstone:

1. **Direct torus Hamiltonian bridge (`L > 2`):** identifies the standard `ZMod L × ZMod L`
   nearest-neighbor torus partition function `torusPartitionFunction L β` with
   `ons_Z (onsTorusGraph L) β` by partitioning `(onsTorusGraph L).edgeFinset` into horizontal and
   vertical bonds.
2. **All-`β` thermodynamic limit (including antiferromagnetic `β < 0`):** the checkerboard spin
   involution flips every interior bond sign on `ZMod L × ZMod L` and changes the energy by at
   most `4 L` along the two wrap-around seams (`i = L - 1` or `j = L - 1`), proving
   `|p_L(-β) - p_L(β)| ≤ 4 |β| / L → 0` for all `L ≥ 1` (both even and odd) and hence
   `torusFreeEnergySeq n β → ons_pressure |β|` for every `β : ℝ`.
3. **Logarithmic specific-heat divergence (`α = 0`) and non-analyticity at `β_c`:** reparametrizing
   `ons_pressure β = log 2 + (1 / 8π²) Φ(sinh (2β))`, differentiating `Φ(s)` twice under the double
   integral for `s > 1`, and integrating the positive core `2 / (9 u)` over disjoint dyadic
   momentum squares `[2^{-m-1}, 2^{-m}]²` yields an explicit logarithmic lower bound
   `deriv (deriv ons_pressure) β ≥ c * log (1 / (β - ons_betaC)) - C` on
   `(ons_betaC, ons_betaC + δ]`. In particular `deriv (deriv ons_pressure) β → +∞` as
   `β → ons_betaC⁺`, ruling out `AnalyticAt ℝ (fun β => ons_pressure |β|) ons_betaC`.

## ii. Key results

- `torusPartitionFunction_eq_ons_Z` : exact match with `ons_Z (onsTorusGraph L) β` for `2 < L`
- `torusFreeEnergy_neg_dist_le` : checkerboard seam bound `|p_L(-β) - p_L(β)| ≤ 4 |β| / L`
- `onsager_free_energy_all_beta` : convergence `torusFreeEnergySeq n β → ons_pressure |β|` for all
  `β : ℝ`
- `onsager_specific_heat_log_lower_bound` : explicit logarithmic divergence of `p''(β)` as
  `β → β_c⁺` (`α = 0`)
- `onsager_second_deriv_tendsto_atTop` : `deriv (deriv ons_pressure) β → +∞` as `β → β_c⁺`
- `onsager_free_energy_not_analyticAt_betaC` :
  `¬ AnalyticAt ℝ (fun β => ons_pressure |β|) ons_betaC`
- `onsager_2d_phase_transition` : unconditional 2D Ising phase-transition capstone matching
  Onsager (1944)

## iii. Table of contents

- A. Torus Ising definitions and `ons_Z` bridge
- B. Antiferromagnetic symmetry and all-`β` thermodynamic limit
- C. Twice differentiating Onsager's double integral for `s > 1`
- D. Elementary trigonometric and dyadic-shell lower bounds
- E. Logarithmic specific-heat divergence and non-analyticity at `β_c`
- F. Unconditional 2D Onsager phase-transition capstone

## iv. References

- L. Onsager, *Crystal statistics. I. A two-dimensional model with an order-disorder transition*,
  Phys. Rev. 65 (1944), 117–149.
- B. M. McCoy and T. T. Wu, *The Two-Dimensional Ising Model*, Harvard University Press (1973).
- S. Friedli and Y. Velenik, *Statistical Mechanics of Lattice Systems*, Cambridge University Press
  (2017), Chapter 3.
-/

@[expose] public section

open Filter Finset MeasureTheory Set Topology
open scoped BigOperators Real Interval

namespace StatMech.Onsager

open StatMech.Ising

/-! ## A. Torus Ising definitions and `ons_Z` bridge -/

section TorusBridge

/-- Sites of the periodic `L × L` square lattice `ℤ/Lℤ × ℤ/Lℤ`. -/
abbrev TorusIsingSite (L : ℕ) [NeZero L] : Type := ZMod L × ZMod L

/-- Numerical spin value `+1` for `true` and `-1` for `false`. -/
def torusSpinValue (b : Bool) : ℝ := if b then 1 else -1

/-- Right neighbor `(i + 1, j)` on the periodic `L × L` square lattice. -/
def torusRightNeighbour {L : ℕ} [NeZero L] (p : TorusIsingSite L) : TorusIsingSite L :=
  ((p.1 + 1 : ZMod L), p.2)

/-- Upward neighbor `(i, j + 1)` on the periodic `L × L` square lattice. -/
def torusUpNeighbour {L : ℕ} [NeZero L] (p : TorusIsingSite L) : TorusIsingSite L :=
  (p.1, (p.2 + 1 : ZMod L))

/-- Zero-field ferromagnetic Ising energy on the periodic `L × L` square lattice. -/
noncomputable def torusIsingEnergy (L : ℕ) [NeZero L] (σ : TorusIsingSite L → Bool) : ℝ :=
  -((∑ p : TorusIsingSite L, torusSpinValue (σ p) * torusSpinValue (σ (torusRightNeighbour p))) +
      ∑ p : TorusIsingSite L, torusSpinValue (σ p) * torusSpinValue (σ (torusUpNeighbour p)))

/-- Partition function `Z_L(β) = ∑_σ exp(-β H_L(σ))` on the periodic `L × L` square lattice. -/
noncomputable def torusPartitionFunction (L : ℕ) [NeZero L] (β : ℝ) : ℝ :=
  ∑ σ : TorusIsingSite L → Bool, Real.exp (-β * torusIsingEnergy L σ)

/-- Finite-volume free energy density `log Z_L(β) / L²` on the periodic `L × L` square lattice. -/
noncomputable def torusFreeEnergy (L : ℕ) [NeZero L] (β : ℝ) : ℝ :=
  Real.log (torusPartitionFunction L β) / (L : ℝ) ^ 2

/-- Finite-volume free energy density sequence along side lengths `n + 1`. -/
noncomputable def torusFreeEnergySeq (n : ℕ) (β : ℝ) : ℝ :=
  torusFreeEnergy (n + 1) β

private lemma zmod_one_ne_zero {L : ℕ} [Fact (2 < L)] : (1 : ZMod L) ≠ 0 := by
  rw [Ne, ← Nat.cast_one, ZMod.natCast_eq_zero_iff]
  intro hdvd
  have hle := Nat.le_of_dvd (by norm_num) hdvd
  have hL := (Fact.out : 2 < L)
  omega

private lemma zmod_two_ne_zero {L : ℕ} [Fact (2 < L)] : (2 : ZMod L) ≠ 0 := by
  have h2 : ((2 : ℕ) : ZMod L) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hdvd
    have hle := Nat.le_of_dvd (by norm_num) hdvd
    have hL := (Fact.out : 2 < L)
    omega
  simpa using h2

private lemma horizEdge_injective (L : ℕ) [Fact (2 < L)] :
    Function.Injective (fun p : ZMod L × ZMod L => s(p, torusRightNeighbour p)) := by
  intro p q h
  rw [Sym2.eq_iff] at h
  rcases h with ⟨hpq, _⟩ | ⟨h1, h2⟩
  · exact hpq
  · exfalso
    have h1' := congrArg Prod.fst h1
    have h2' := congrArg Prod.fst h2
    simp only [torusRightNeighbour] at h1' h2'
    have htwo : (2 : ZMod L) = 0 := by
      calc (2 : ZMod L) = (q.1 + 1 + 1) - q.1 := by ring
        _ = (p.1 + 1) - q.1 := by rw [← h1']
        _ = q.1 - q.1 := by rw [h2']
        _ = 0 := sub_self _
    exact zmod_two_ne_zero htwo

private lemma vertEdge_injective (L : ℕ) [Fact (2 < L)] :
    Function.Injective (fun p : ZMod L × ZMod L => s(p, torusUpNeighbour p)) := by
  intro p q h
  rw [Sym2.eq_iff] at h
  rcases h with ⟨hpq, _⟩ | ⟨h1, h2⟩
  · exact hpq
  · exfalso
    have h1' := congrArg Prod.snd h1
    have h2' := congrArg Prod.snd h2
    simp only [torusUpNeighbour] at h1' h2'
    have htwo : (2 : ZMod L) = 0 := by
      calc (2 : ZMod L) = (q.2 + 1 + 1) - q.2 := by ring
        _ = (p.2 + 1) - q.2 := by rw [← h1']
        _ = q.2 - q.2 := by rw [h2']
        _ = 0 := sub_self _
    exact zmod_two_ne_zero htwo

private lemma horiz_vert_disjoint (L : ℕ) [Fact (2 < L)] :
    Disjoint
      (Finset.univ.image (fun p : ZMod L × ZMod L => s(p, torusRightNeighbour p)))
      (Finset.univ.image (fun p : ZMod L × ZMod L => s(p, torusUpNeighbour p))) := by
  rw [Finset.disjoint_left]
  intro e hH hV
  rcases Finset.mem_image.mp hH with ⟨p, _, rfl⟩
  rcases Finset.mem_image.mp hV with ⟨q, _, hEq⟩
  rw [Sym2.eq_iff] at hEq
  rcases hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hf1 := congrArg Prod.fst h1
    have hf2 := congrArg Prod.fst h2
    simp only [torusRightNeighbour, torusUpNeighbour] at hf1 hf2
    have hone : (1 : ZMod L) = 0 := by
      calc (1 : ZMod L) = (p.1 + 1) - p.1 := by ring
        _ = q.1 - p.1 := by rw [← hf2]
        _ = p.1 - p.1 := by rw [hf1]
        _ = 0 := sub_self _
    exact zmod_one_ne_zero hone
  · have hf1 := congrArg Prod.fst h1
    have hf2 := congrArg Prod.fst h2
    simp only [torusRightNeighbour, torusUpNeighbour] at hf1 hf2
    have hone : (1 : ZMod L) = 0 := by
      calc (1 : ZMod L) = (p.1 + 1) - p.1 := by ring
        _ = q.1 - p.1 := by rw [← hf1]
        _ = p.1 - p.1 := by rw [hf2]
        _ = 0 := sub_self _
    exact zmod_one_ne_zero hone

private lemma onsTorus_edgeFinset_eq_union (L : ℕ) [Fact (2 < L)] :
    (onsTorusGraph L).edgeFinset =
      Finset.univ.image (fun p : ZMod L × ZMod L => s(p, torusRightNeighbour p)) ∪
        Finset.univ.image (fun p : ZMod L × ZMod L => s(p, torusUpNeighbour p)) := by
  set EH := Finset.univ.image (fun p : ZMod L × ZMod L => s(p, torusRightNeighbour p))
  set EV := Finset.univ.image (fun p : ZMod L × ZMod L => s(p, torusUpNeighbour p))
  have hsub : EH ∪ EV ⊆ (onsTorusGraph L).edgeFinset := by
    intro e he
    rw [SimpleGraph.mem_edgeFinset]
    rcases Finset.mem_union.mp he with hH | hV
    · rcases Finset.mem_image.mp hH with ⟨p, _, rfl⟩
      rw [SimpleGraph.mem_edgeSet]
      exact Or.inr ⟨rfl, Or.inr (by simp [torusRightNeighbour])⟩
    · rcases Finset.mem_image.mp hV with ⟨p, _, rfl⟩
      rw [SimpleGraph.mem_edgeSet]
      exact Or.inl ⟨rfl, Or.inr (by simp [torusUpNeighbour])⟩
  have hcard : (onsTorusGraph L).edgeFinset.card ≤ (EH ∪ EV).card := by
    rw [Finset.card_union_of_disjoint (horiz_vert_disjoint L),
      Finset.card_image_of_injective _ (horizEdge_injective L),
      Finset.card_image_of_injective _ (vertEdge_injective L),
      Finset.card_univ, onsTorus_card_verts, onsTorus_card_edges]
    omega
  exact (Finset.eq_of_subset_of_card_le hsub hcard).symm

/-- For `L > 2`, the zero-field `onsTorusGraph L` Hamiltonian equals `torusIsingEnergy L`. -/
lemma hamiltonian_onsTorus_eq_torusIsingEnergy (L : ℕ) [Fact (2 < L)]
    (σ : TorusIsingSite L → Bool) :
    hamiltonian (onsTorusGraph L) 0 σ = torusIsingEnergy L σ := by
  unfold hamiltonian torusIsingEnergy
  simp only [zero_mul, sub_zero]
  congr 1
  rw [onsTorus_edgeFinset_eq_union L, Finset.sum_union (horiz_vert_disjoint L),
    Finset.sum_image (fun a _ b _ h => horizEdge_injective L h),
    Finset.sum_image (fun a _ b _ h => vertEdge_injective L h)]
  rfl

/-- For `L > 2`, `torusPartitionFunction L β` equals `ons_Z (onsTorusGraph L) β`. -/
lemma torusPartitionFunction_eq_ons_Z (L : ℕ) [Fact (2 < L)] (β : ℝ) :
    torusPartitionFunction L β = ons_Z (onsTorusGraph L) β := by
  unfold torusPartitionFunction ons_Z isingZ isingWeight
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [hamiltonian_onsTorus_eq_torusIsingEnergy L σ]

/-- For `L > 2`, `torusFreeEnergy L β` equals `ons_pressureFinite (onsTorusGraph L) β`. -/
lemma torusFreeEnergy_eq_ons_pressureFinite (L : ℕ) [Fact (2 < L)] (β : ℝ) :
    torusFreeEnergy L β = ons_pressureFinite (onsTorusGraph L) β := by
  unfold torusFreeEnergy ons_pressureFinite
  rw [torusPartitionFunction_eq_ons_Z L β, onsTorus_card_verts]
  push_cast
  rfl

end TorusBridge

/-! ## B. Antiferromagnetic symmetry and all-`β` thermodynamic limit -/

section AntiferromagneticSymmetry

/-- Checkerboard spin flip on the `L × L` torus: flips spins at sites with odd `i.val + j.val`. -/
def checkerFlip (L : ℕ) [NeZero L] (σ : TorusIsingSite L → Bool) : TorusIsingSite L → Bool :=
  fun p => if (p.1.val + p.2.val) % 2 = 1 then !σ p else σ p

private lemma checkerFlip_involutive (L : ℕ) [NeZero L] :
    Function.Involutive (checkerFlip L) := by
  intro σ
  funext p
  unfold checkerFlip
  split_ifs <;> simp

private def checkerSign (L : ℕ) [NeZero L] (p : TorusIsingSite L) : ℝ :=
  if (p.1.val + p.2.val) % 2 = 1 then -1 else 1

private lemma torusSpinValue_checkerFlip (L : ℕ) [NeZero L]
    (σ : TorusIsingSite L → Bool) (p : TorusIsingSite L) :
    torusSpinValue (checkerFlip L σ p) = checkerSign L p * torusSpinValue (σ p) := by
  unfold checkerFlip checkerSign torusSpinValue
  cases h : σ p <;> split_ifs <;> simp_all

private lemma abs_torusSpinValue (b : Bool) : |torusSpinValue b| = 1 := by
  cases b <;> simp [torusSpinValue]

private lemma zmod_add_one_val_of_lt {L : ℕ} [NeZero L] {x : ZMod L} (hx : x.val + 1 < L) :
    (x + 1 : ZMod L).val = x.val + 1 := by
  have h1 : (1 : ZMod L).val = 1 := ZMod.val_one_eq_one_mod L ▸ Nat.mod_eq_of_lt (by omega)
  rw [ZMod.val_add, h1, Nat.mod_eq_of_lt hx]

private lemma checkerSign_mul_right_of_lt {L : ℕ} [NeZero L] {p : TorusIsingSite L}
    (hp : p.1.val + 1 < L) :
    checkerSign L p * checkerSign L (torusRightNeighbour p) = -1 := by
  unfold checkerSign torusRightNeighbour
  rw [zmod_add_one_val_of_lt hp]
  have hpar : (p.1.val + p.2.val) % 2 = 1 ↔ (p.1.val + 1 + p.2.val) % 2 ≠ 1 := by omega
  by_cases h : (p.1.val + p.2.val) % 2 = 1
  · have h' : (p.1.val + 1 + p.2.val) % 2 ≠ 1 := hpar.mp h
    simp [h, h']
  · have h' : (p.1.val + 1 + p.2.val) % 2 = 1 := by omega
    simp [h, h']

private lemma checkerSign_mul_up_of_lt {L : ℕ} [NeZero L] {p : TorusIsingSite L}
    (hp : p.2.val + 1 < L) :
    checkerSign L p * checkerSign L (torusUpNeighbour p) = -1 := by
  unfold checkerSign torusUpNeighbour
  rw [zmod_add_one_val_of_lt hp]
  by_cases h : (p.1.val + p.2.val) % 2 = 1
  · have h' : (p.1.val + (p.2.val + 1)) % 2 ≠ 1 := by omega
    simp [h, h']
  · have h' : (p.1.val + (p.2.val + 1)) % 2 = 1 := by omega
    simp [h, h']

private lemma abs_checkerSign (L : ℕ) [NeZero L] (p : TorusIsingSite L) :
    |checkerSign L p| = 1 := by
  unfold checkerSign
  split_ifs <;> norm_num

private lemma card_seam_fst (L : ℕ) [NeZero L] :
    (Finset.univ.filter (fun p : TorusIsingSite L => ¬ p.1.val + 1 < L)).card ≤ L := by
  have hLpos : 0 < L := NeZero.pos L
  let a0 : ZMod L := ((L - 1 : ℕ) : ZMod L)
  have hsub :
      Finset.univ.filter (fun p : TorusIsingSite L => ¬ p.1.val + 1 < L) ⊆
        Finset.univ.image (fun j : ZMod L => (a0, j)) := by
    intro p hp
    rw [Finset.mem_filter] at hp
    have hlt : p.1.val < L := ZMod.val_lt p.1
    have hval : p.1.val = L - 1 := by omega
    refine Finset.mem_image.mpr ⟨p.2, Finset.mem_univ _, ?_⟩
    ext
    · have hp1 : ((p.1.val : ℕ) : ZMod L) = p.1 := ZMod.natCast_zmod_val p.1
      dsimp only [a0]
      rw [← hval, hp1]
    · rfl
  calc (Finset.univ.filter (fun p : TorusIsingSite L => ¬ p.1.val + 1 < L)).card
      ≤ (Finset.univ.image (fun j : ZMod L => (a0, j))).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (ZMod L)).card := Finset.card_image_le
    _ = L := ZMod.card L

private lemma card_seam_snd (L : ℕ) [NeZero L] :
    (Finset.univ.filter (fun p : TorusIsingSite L => ¬ p.2.val + 1 < L)).card ≤ L := by
  have hLpos : 0 < L := NeZero.pos L
  let b0 : ZMod L := ((L - 1 : ℕ) : ZMod L)
  have hsub :
      Finset.univ.filter (fun p : TorusIsingSite L => ¬ p.2.val + 1 < L) ⊆
        Finset.univ.image (fun i : ZMod L => (i, b0)) := by
    intro p hp
    rw [Finset.mem_filter] at hp
    have hlt : p.2.val < L := ZMod.val_lt p.2
    have hval : p.2.val = L - 1 := by omega
    refine Finset.mem_image.mpr ⟨p.1, Finset.mem_univ _, ?_⟩
    ext
    · rfl
    · have hp2 : ((p.2.val : ℕ) : ZMod L) = p.2 := ZMod.natCast_zmod_val p.2
      dsimp only [b0]
      rw [← hval, hp2]
  calc (Finset.univ.filter (fun p : TorusIsingSite L => ¬ p.2.val + 1 < L)).card
      ≤ (Finset.univ.image (fun i : ZMod L => (i, b0))).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (ZMod L)).card := Finset.card_image_le
    _ = L := ZMod.card L

/-- The checkerboard flip negates `torusIsingEnergy` up to a seam error of at most `4 L`. -/
lemma abs_torusIsingEnergy_checkerFlip_add_le (L : ℕ) [NeZero L]
    (σ : TorusIsingSite L → Bool) :
    |torusIsingEnergy L (checkerFlip L σ) + torusIsingEnergy L σ| ≤ 4 * (L : ℝ) := by
  unfold torusIsingEnergy
  have hrew :
      -((∑ p : TorusIsingSite L,
          torusSpinValue (checkerFlip L σ p) *
            torusSpinValue (checkerFlip L σ (torusRightNeighbour p))) +
        ∑ p : TorusIsingSite L,
          torusSpinValue (checkerFlip L σ p) *
            torusSpinValue (checkerFlip L σ (torusUpNeighbour p))) +
      -((∑ p : TorusIsingSite L,
          torusSpinValue (σ p) * torusSpinValue (σ (torusRightNeighbour p))) +
        ∑ p : TorusIsingSite L,
          torusSpinValue (σ p) * torusSpinValue (σ (torusUpNeighbour p))) =
      -((∑ p : TorusIsingSite L,
          (checkerSign L p * checkerSign L (torusRightNeighbour p) + 1) *
            (torusSpinValue (σ p) * torusSpinValue (σ (torusRightNeighbour p)))) +
        ∑ p : TorusIsingSite L,
          (checkerSign L p * checkerSign L (torusUpNeighbour p) + 1) *
            (torusSpinValue (σ p) * torusSpinValue (σ (torusUpNeighbour p)))) := by
    simp_rw [torusSpinValue_checkerFlip]
    rw [← neg_add]
    congr 1
    rw [add_add_add_comm, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    congr 1 <;> refine Finset.sum_congr rfl fun p _ => by ring
  rw [hrew, abs_neg]
  have hH :
      |∑ p : TorusIsingSite L,
        (checkerSign L p * checkerSign L (torusRightNeighbour p) + 1) *
          (torusSpinValue (σ p) * torusSpinValue (σ (torusRightNeighbour p)))| ≤ 2 * (L : ℝ) := by
    calc
      _ ≤ ∑ p : TorusIsingSite L,
            |(checkerSign L p * checkerSign L (torusRightNeighbour p) + 1) *
              (torusSpinValue (σ p) * torusSpinValue (σ (torusRightNeighbour p)))| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p : TorusIsingSite L, if ¬ p.1.val + 1 < L then (2 : ℝ) else 0 := by
        refine Finset.sum_le_sum fun p _ => ?_
        by_cases hp : p.1.val + 1 < L
        · rw [checkerSign_mul_right_of_lt hp]
          simp [hp]
        · simp only [hp, not_false_eq_true, ↓reduceIte, abs_mul, abs_torusSpinValue, mul_one]
          have h1 := abs_add_le (checkerSign L p * checkerSign L (torusRightNeighbour p)) 1
          rw [abs_mul, abs_checkerSign, abs_checkerSign] at h1
          norm_num at h1
          exact h1
      _ = 2 * ((Finset.univ.filter (fun p : TorusIsingSite L => ¬ p.1.val + 1 < L)).card : ℝ) := by
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul,
          mul_comm]
      _ ≤ 2 * (L : ℝ) := by
        gcongr
        exact_mod_cast card_seam_fst L
  have hV :
      |∑ p : TorusIsingSite L,
        (checkerSign L p * checkerSign L (torusUpNeighbour p) + 1) *
          (torusSpinValue (σ p) * torusSpinValue (σ (torusUpNeighbour p)))| ≤ 2 * (L : ℝ) := by
    calc
      _ ≤ ∑ p : TorusIsingSite L,
            |(checkerSign L p * checkerSign L (torusUpNeighbour p) + 1) *
              (torusSpinValue (σ p) * torusSpinValue (σ (torusUpNeighbour p)))| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p : TorusIsingSite L, if ¬ p.2.val + 1 < L then (2 : ℝ) else 0 := by
        refine Finset.sum_le_sum fun p _ => ?_
        by_cases hp : p.2.val + 1 < L
        · rw [checkerSign_mul_up_of_lt hp]
          simp [hp]
        · simp only [hp, not_false_eq_true, ↓reduceIte, abs_mul, abs_torusSpinValue, mul_one]
          have h1 := abs_add_le (checkerSign L p * checkerSign L (torusUpNeighbour p)) 1
          rw [abs_mul, abs_checkerSign, abs_checkerSign] at h1
          norm_num at h1
          exact h1
      _ = 2 * ((Finset.univ.filter (fun p : TorusIsingSite L => ¬ p.2.val + 1 < L)).card : ℝ) := by
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul,
          mul_comm]
      _ ≤ 2 * (L : ℝ) := by
        gcongr
        exact_mod_cast card_seam_snd L
  exact (abs_add_le _ _).trans (by linarith)

private lemma torusPartitionFunction_pos (L : ℕ) [NeZero L] (β : ℝ) :
    0 < torusPartitionFunction L β := by
  unfold torusPartitionFunction
  exact Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

/-- Antiferromagnetic/ferromagnetic free-energy comparison on the `L × L` torus:
`|p_L(-β) - p_L(β)| ≤ 4 |β| / L` for every `L ≥ 1` and `β : ℝ`. -/
lemma torusFreeEnergy_neg_dist_le (L : ℕ) [NeZero L] (β : ℝ) :
    |torusFreeEnergy L (-β) - torusFreeEnergy L β| ≤ 4 * |β| / (L : ℝ) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  have hreindex :
      torusPartitionFunction L (-β) =
        ∑ σ : TorusIsingSite L → Bool,
          Real.exp (β * torusIsingEnergy L (checkerFlip L σ)) := by
    unfold torusPartitionFunction
    have hbij : Function.Bijective (checkerFlip L) := (checkerFlip_involutive L).bijective
    simpa [neg_neg] using
      (Fintype.sum_bijective (checkerFlip L) hbij _ _ (fun _ => by simp)).symm
  have hupper_Z :
      torusPartitionFunction L (-β) ≤
        Real.exp (4 * |β| * (L : ℝ)) * torusPartitionFunction L β := by
    rw [hreindex, torusPartitionFunction, Finset.mul_sum]
    refine Finset.sum_le_sum fun σ _ => ?_
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hdiff := abs_torusIsingEnergy_checkerFlip_add_le L σ
    have h1 :
        β * torusIsingEnergy L (checkerFlip L σ) - (-β * torusIsingEnergy L σ) ≤
          4 * |β| * (L : ℝ) := by
      have hmul :
          |β * (torusIsingEnergy L (checkerFlip L σ) + torusIsingEnergy L σ)| ≤
            |β| * (4 * (L : ℝ)) := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)
      have hle := (le_abs_self _).trans hmul
      linarith
    linarith
  have hlower_Z :
      Real.exp (-(4 * |β| * (L : ℝ))) * torusPartitionFunction L β ≤
        torusPartitionFunction L (-β) := by
    rw [hreindex, torusPartitionFunction, Finset.mul_sum]
    refine Finset.sum_le_sum fun σ _ => ?_
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hdiff := abs_torusIsingEnergy_checkerFlip_add_le L σ
    have hmul :
        |β * (torusIsingEnergy L (checkerFlip L σ) + torusIsingEnergy L σ)| ≤
          |β| * (4 * (L : ℝ)) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)
    have hneg := neg_le_of_abs_le hmul
    linarith
  have hZpos := torusPartitionFunction_pos L β
  have hZneg_pos := torusPartitionFunction_pos L (-β)
  have hlog_upper :
      Real.log (torusPartitionFunction L (-β)) - Real.log (torusPartitionFunction L β) ≤
        4 * |β| * (L : ℝ) := by
    have h1 := Real.log_le_log hZneg_pos hupper_Z
    rw [Real.log_mul (Real.exp_pos _).ne' hZpos.ne', Real.log_exp] at h1
    linarith
  have hlog_lower :
      -(4 * |β| * (L : ℝ)) ≤
        Real.log (torusPartitionFunction L (-β)) - Real.log (torusPartitionFunction L β) := by
    have h1 := Real.log_le_log (mul_pos (Real.exp_pos _) hZpos) hlower_Z
    rw [Real.log_mul (Real.exp_pos _).ne' hZpos.ne', Real.log_exp] at h1
    linarith
  have hlog_abs :
      |Real.log (torusPartitionFunction L (-β)) - Real.log (torusPartitionFunction L β)| ≤
        4 * |β| * (L : ℝ) := abs_le.mpr ⟨hlog_lower, hlog_upper⟩
  unfold torusFreeEnergy
  rw [← sub_div, abs_div, abs_of_pos (sq_pos_of_pos hLpos)]
  calc
    |Real.log (torusPartitionFunction L (-β)) - Real.log (torusPartitionFunction L β)| /
        (L : ℝ) ^ 2
        ≤ (4 * |β| * (L : ℝ)) / (L : ℝ) ^ 2 := by gcongr
    _ = 4 * |β| / (L : ℝ) := by field_simp [hLpos.ne']

/-- **All-`β` Onsager thermodynamic limit.** For every real `β : ℝ` (ferromagnetic, zero, or
antiferromagnetic), the finite-volume torus free energy `log Z_{n+1}(β) / (n + 1)²` converges to
`ons_pressure |β|`. -/
theorem onsager_free_energy_all_beta (β : ℝ) :
    Tendsto (fun n : ℕ => torusFreeEnergySeq n β) atTop (𝓝 (ons_pressure |β|)) := by
  have hpos : Tendsto (fun n : ℕ => torusFreeEnergySeq n |β|) atTop (𝓝 (ons_pressure |β|)) := by
    have hmain := (ons_free_energy |β| (abs_nonneg β)).comp (tendsto_add_atTop_nat 1)
    refine hmain.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hgt : 2 < n + 1 := by omega
    have : Fact (2 < n + 1) := ⟨hgt⟩
    simp only [Function.comp_apply, ons_torusPressureSeq, hgt, ↓reduceDIte, torusFreeEnergySeq]
    exact (torusFreeEnergy_eq_ons_pressureFinite (n + 1) |β|).symm
  by_cases hβ : 0 ≤ β
  · simpa [abs_of_nonneg hβ] using hpos
  · have hβneg : β < 0 := lt_of_not_ge hβ
    have habs : |β| = -β := abs_of_neg hβneg
    have hdiff_zero :
        Tendsto (fun n : ℕ => torusFreeEnergySeq n β - torusFreeEnergySeq n |β|) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hbound :
          Tendsto (fun n : ℕ => 4 * |β| / ((n : ℝ) + 1)) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using
          (tendsto_const_nhds (x := 4 * |β|)).mul
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hbound
      rw [Real.norm_eq_abs]
      unfold torusFreeEnergySeq
      have h := torusFreeEnergy_neg_dist_le (n + 1) |β|
      rw [habs, neg_neg, abs_neg, abs_of_neg hβneg] at h
      simpa [Nat.cast_add, Nat.cast_one, habs] using h
    have hsum := hpos.add hdiff_zero
    simpa [add_zero] using hsum

end AntiferromagneticSymmetry

/-! ## C. Twice differentiating Onsager's double integral for `s > 1` -/

section OnsagerDerivatives

/-- Momentum dispersion `u(k₁, k₂) = 2 - cos k₁ - cos k₂ = (1 - cos k₁) + (1 - cos k₂) ∈ [0, 4]`. -/
noncomputable def onsU (k1 k2 : ℝ) : ℝ := 2 - Real.cos k1 - Real.cos k2

private lemma onsU_nonneg (k1 k2 : ℝ) : 0 ≤ onsU k1 k2 := by
  unfold onsU
  linarith [Real.cos_le_one k1, Real.cos_le_one k2]

private lemma onsU_le_four (k1 k2 : ℝ) : onsU k1 k2 ≤ 4 := by
  unfold onsU
  linarith [Real.neg_one_le_cos k1, Real.neg_one_le_cos k2]

/-- Reparametrized Onsager integrand denominator `D(s, u) = (s - 1)² + s u`. -/
noncomputable def onsDen (s u : ℝ) : ℝ := (s - 1) ^ 2 + s * u

private lemma onsDen_ge_sq {s u : ℝ} (hs : 0 ≤ s) (hu : 0 ≤ u) :
    (s - 1) ^ 2 ≤ onsDen s u := by
  unfold onsDen
  nlinarith

private lemma onsDen_pos {s u : ℝ} (hs : 1 < s) (hu : 0 ≤ u) : 0 < onsDen s u := by
  have hsq : 0 < (s - 1) ^ 2 := sq_pos_of_pos (by linarith)
  exact lt_of_lt_of_le hsq (onsDen_ge_sq (by linarith) hu)

/-- First `s`-derivative of `log((s - 1)² + s u)`. -/
noncomputable def onsF1 (s u : ℝ) : ℝ := (2 * (s - 1) + u) / onsDen s u

/-- Second `s`-derivative of `log((s - 1)² + s u)`. -/
noncomputable def onsF2 (s u : ℝ) : ℝ :=
  (-2 * (s - 1) ^ 2 + (4 - 2 * s) * u - u ^ 2) / (onsDen s u) ^ 2

/-- Reparametrized Onsager double integral `Φ(s) = ∫∫ log((s - 1)² + s u(k₁, k₂)) dk₂ dk₁`. -/
noncomputable def onsPhi (s : ℝ) : ℝ :=
  ∫ k1 in (-Real.pi)..Real.pi, ∫ k2 in (-Real.pi)..Real.pi, Real.log (onsDen s (onsU k1 k2))

/-- First derivative `Φ'(s)` of the reparametrized Onsager double integral. -/
noncomputable def onsPhi1 (s : ℝ) : ℝ :=
  ∫ k1 in (-Real.pi)..Real.pi, ∫ k2 in (-Real.pi)..Real.pi, onsF1 s (onsU k1 k2)

/-- Second derivative `Φ''(s)` of the reparametrized Onsager double integral. -/
noncomputable def onsPhi2 (s : ℝ) : ℝ :=
  ∫ k1 in (-Real.pi)..Real.pi, ∫ k2 in (-Real.pi)..Real.pi, onsF2 s (onsU k1 k2)

/-- Inner `k₂`-integral of `log D(s, u)`. -/
noncomputable def onsInner0 (s k1 : ℝ) : ℝ :=
  ∫ k2 in (-Real.pi)..Real.pi, Real.log (onsDen s (onsU k1 k2))

/-- Inner `k₂`-integral of `onsF1 s (onsU k1 k2)`. -/
noncomputable def onsInner1 (s k1 : ℝ) : ℝ :=
  ∫ k2 in (-Real.pi)..Real.pi, onsF1 s (onsU k1 k2)

/-- Inner `k₂`-integral of `onsF2 s (onsU k1 k2)`. -/
noncomputable def onsInner2 (s k1 : ℝ) : ℝ :=
  ∫ k2 in (-Real.pi)..Real.pi, onsF2 s (onsU k1 k2)

lemma ons_pressure_eq_onsPhi (β : ℝ) :
    ons_pressure β = Real.log 2 + (1 / (8 * Real.pi ^ 2)) * onsPhi (Real.sinh (2 * β)) := by
  unfold ons_pressure ons_freeEnergyIntegral onsPhi onsDen onsU
  congr 2
  refine intervalIntegral.integral_congr fun k1 _ => ?_
  refine intervalIntegral.integral_congr fun k2 _ => ?_
  rw [ons_gInt_decompose]

private lemma hasDerivAt_onsDen (s u : ℝ) :
    HasDerivAt (fun t => onsDen t u) (2 * (s - 1) + u) s := by
  unfold onsDen
  have h1 : HasDerivAt (fun t : ℝ => (t - 1) ^ 2) (2 * (s - 1)) s := by
    have h0 := ((hasDerivAt_id s).sub_const (1 : ℝ)).pow 2
    exact h0.congr_deriv (by simp only [id_eq]; ring)
  have h2 : HasDerivAt (fun t : ℝ => t * u) u s := by
    simpa using (hasDerivAt_id s).mul_const u
  exact h1.add h2

private lemma hasDerivAt_log_onsDen {s u : ℝ} (hs : 1 < s) (hu : 0 ≤ u) :
    HasDerivAt (fun t => Real.log (onsDen t u)) (onsF1 s u) s := by
  have hd := hasDerivAt_onsDen s u
  have hpos := onsDen_pos hs hu
  have h := hd.log hpos.ne'
  simpa only [onsF1] using h

private lemma hasDerivAt_onsF1 {s u : ℝ} (hs : 1 < s) (hu : 0 ≤ u) :
    HasDerivAt (fun t => onsF1 t u) (onsF2 s u) s := by
  unfold onsF1 onsF2
  have hpos := onsDen_pos hs hu
  have hnum : HasDerivAt (fun t : ℝ => 2 * (t - 1) + u) 2 s := by
    have h1 : HasDerivAt (fun t : ℝ => 2 * (t - 1)) 2 s := by
      simpa using ((hasDerivAt_id s).sub_const 1).const_mul 2
    exact h1.add_const u
  have hden := hasDerivAt_onsDen s u
  refine (hnum.div hden hpos.ne').congr_deriv ?_
  unfold onsDen
  ring

private lemma abs_onsF1_le {s s0 u : ℝ} (hlo : (s0 + 1) / 2 < s) (hhi : s < s0 + 1)
    (hs0 : 1 < s0) (hu0 : 0 ≤ u) (hu4 : u ≤ 4) :
    |onsF1 s u| ≤ (2 * s0 + 4) / ((s0 - 1) / 2) ^ 2 := by
  have hδ : 0 < (s0 - 1) / 2 := by linarith
  have hs1 : 1 < s := by linarith
  have hDge : ((s0 - 1) / 2) ^ 2 ≤ onsDen s u := by
    have h1 : (s0 - 1) / 2 ≤ s - 1 := by linarith
    have hsq : ((s0 - 1) / 2) ^ 2 ≤ (s - 1) ^ 2 := by nlinarith
    exact hsq.trans (onsDen_ge_sq (by linarith) hu0)
  have hDpos : 0 < onsDen s u := lt_of_lt_of_le (sq_pos_of_pos hδ) hDge
  unfold onsF1
  rw [abs_div, abs_of_pos hDpos]
  have hnum_nonneg : 0 ≤ 2 * (s - 1) + u := by linarith
  rw [abs_of_nonneg hnum_nonneg]
  calc (2 * (s - 1) + u) / onsDen s u
      ≤ (2 * s0 + 4) / onsDen s u := by gcongr; linarith
    _ ≤ (2 * s0 + 4) / ((s0 - 1) / 2) ^ 2 := by gcongr

private lemma abs_onsF2_le {s s0 u : ℝ} (hlo : (s0 + 1) / 2 < s) (hhi : s < s0 + 1)
    (hs0 : 1 < s0) (hu0 : 0 ≤ u) (hu4 : u ≤ 4) :
    |onsF2 s u| ≤ (2 * s0 ^ 2 + 16 + 8 * (s0 + 1) + 16) / ((s0 - 1) / 2) ^ 4 := by
  have hδ : 0 < (s0 - 1) / 2 := by linarith
  have hs1 : 1 < s := by linarith
  have hDge : ((s0 - 1) / 2) ^ 2 ≤ onsDen s u := by
    have h1 : (s0 - 1) / 2 ≤ s - 1 := by linarith
    have hsq : ((s0 - 1) / 2) ^ 2 ≤ (s - 1) ^ 2 := by nlinarith
    exact hsq.trans (onsDen_ge_sq (by linarith) hu0)
  have hD2ge : ((s0 - 1) / 2) ^ 4 ≤ (onsDen s u) ^ 2 := by
    have : (((s0 - 1) / 2) ^ 2) ^ 2 ≤ (onsDen s u) ^ 2 := by nlinarith [sq_nonneg ((s0 - 1) / 2)]
    linarith [show (((s0 - 1) / 2) ^ 2) ^ 2 = ((s0 - 1) / 2) ^ 4 by ring]
  have hD2pos : 0 < (onsDen s u) ^ 2 := sq_pos_of_pos (lt_of_lt_of_le (sq_pos_of_pos hδ) hDge)
  unfold onsF2
  rw [abs_div, abs_of_pos hD2pos]
  have hnum_le : |-2 * (s - 1) ^ 2 + (4 - 2 * s) * u - u ^ 2| ≤
      2 * s0 ^ 2 + 16 + 8 * (s0 + 1) + 16 := by
    have h1 : 2 * (s - 1) ^ 2 ≤ 2 * s0 ^ 2 := by nlinarith
    have h2 : |(4 - 2 * s) * u| ≤ (4 + 2 * (s0 + 1)) * 4 := by
      rw [abs_mul, abs_of_nonneg hu0]
      have h42s : |4 - 2 * s| ≤ 4 + 2 * (s0 + 1) := by
        rw [abs_le]
        constructor <;> linarith
      exact mul_le_mul h42s hu4 hu0 (by positivity)
    have h3 : u ^ 2 ≤ 16 := by nlinarith
    have htri :
        |-2 * (s - 1) ^ 2 + (4 - 2 * s) * u - u ^ 2| ≤
          |-2 * (s - 1) ^ 2| + |(4 - 2 * s) * u| + |u ^ 2| := by
      calc |-2 * (s - 1) ^ 2 + (4 - 2 * s) * u - u ^ 2|
          ≤ |-2 * (s - 1) ^ 2 + (4 - 2 * s) * u| + |u ^ 2| := abs_sub _ _
        _ ≤ |-2 * (s - 1) ^ 2| + |(4 - 2 * s) * u| + |u ^ 2| := by
            gcongr; exact abs_add_le _ _
    have ha1 : |-2 * (s - 1) ^ 2| = 2 * (s - 1) ^ 2 := by
      rw [show -2 * (s - 1) ^ 2 = -(2 * (s - 1) ^ 2) by ring, abs_neg,
        abs_of_nonneg (by positivity)]
    have ha3 : |u ^ 2| = u ^ 2 := abs_of_nonneg (sq_nonneg u)
    linarith
  calc |-2 * (s - 1) ^ 2 + (4 - 2 * s) * u - u ^ 2| / (onsDen s u) ^ 2
      ≤ (2 * s0 ^ 2 + 16 + 8 * (s0 + 1) + 16) / (onsDen s u) ^ 2 := by gcongr
    _ ≤ (2 * s0 ^ 2 + 16 + 8 * (s0 + 1) + 16) / ((s0 - 1) / 2) ^ 4 := by gcongr

private lemma continuous_log_onsDen_k2 {s : ℝ} (hs : 1 < s) (k1 : ℝ) :
    Continuous (fun k2 : ℝ => Real.log (onsDen s (onsU k1 k2))) := by
  refine Continuous.log ?_ (fun k2 => (onsDen_pos hs (onsU_nonneg k1 k2)).ne')
  unfold onsDen onsU
  fun_prop

private lemma continuous_onsF1_k2 {s : ℝ} (hs : 1 < s) (k1 : ℝ) :
    Continuous (fun k2 : ℝ => onsF1 s (onsU k1 k2)) := by
  unfold onsF1
  refine Continuous.div ?_ ?_ (fun k2 => (onsDen_pos hs (onsU_nonneg k1 k2)).ne')
  · unfold onsU; fun_prop
  · unfold onsDen onsU; fun_prop

private lemma continuous_onsF2_k2 {s : ℝ} (hs : 1 < s) (k1 : ℝ) :
    Continuous (fun k2 : ℝ => onsF2 s (onsU k1 k2)) := by
  unfold onsF2
  refine Continuous.div ?_ ?_ (fun k2 => (sq_pos_of_pos (onsDen_pos hs (onsU_nonneg k1 k2))).ne')
  · unfold onsU; fun_prop
  · unfold onsDen onsU; fun_prop

private lemma hasDerivAt_onsInner0 {s0 : ℝ} (hs0 : 1 < s0) (k1 : ℝ) :
    HasDerivAt (fun s => onsInner0 s k1) (onsInner1 s0 k1) s0 := by
  let U : Set ℝ := Set.Ioo ((s0 + 1) / 2) (s0 + 1)
  have hU : U ∈ 𝓝 s0 := Ioo_mem_nhds (by linarith) (by linarith)
  let B : ℝ := (2 * s0 + 4) / ((s0 - 1) / 2) ^ 2
  have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (a := -Real.pi) (b := Real.pi) (μ := volume)
    (F := fun s k2 => Real.log (onsDen s (onsU k1 k2)))
    (F' := fun s k2 => onsF1 s (onsU k1 k2))
    (bound := fun _ => B) hU ?_ ?_ ?_ ?_ intervalIntegrable_const ?_
  · exact h.2
  · filter_upwards [hU] with s hs
    exact (continuous_log_onsDen_k2 (by linarith [hs.1]) k1).aestronglyMeasurable
  · exact (continuous_log_onsDen_k2 hs0 k1).intervalIntegrable _ _
  · exact (continuous_onsF1_k2 hs0 k1).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun k2 _ s hs => by
      rw [Real.norm_eq_abs]
      exact abs_onsF1_le hs.1 hs.2 hs0 (onsU_nonneg k1 k2) (onsU_le_four k1 k2)
  · exact Filter.Eventually.of_forall fun k2 _ s hs =>
      hasDerivAt_log_onsDen (by linarith [hs.1]) (onsU_nonneg k1 k2)

private lemma hasDerivAt_onsInner1 {s0 : ℝ} (hs0 : 1 < s0) (k1 : ℝ) :
    HasDerivAt (fun s => onsInner1 s k1) (onsInner2 s0 k1) s0 := by
  let U : Set ℝ := Set.Ioo ((s0 + 1) / 2) (s0 + 1)
  have hU : U ∈ 𝓝 s0 := Ioo_mem_nhds (by linarith) (by linarith)
  let B : ℝ := (2 * s0 ^ 2 + 16 + 8 * (s0 + 1) + 16) / ((s0 - 1) / 2) ^ 4
  have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (a := -Real.pi) (b := Real.pi) (μ := volume)
    (F := fun s k2 => onsF1 s (onsU k1 k2))
    (F' := fun s k2 => onsF2 s (onsU k1 k2))
    (bound := fun _ => B) hU ?_ ?_ ?_ ?_ intervalIntegrable_const ?_
  · exact h.2
  · filter_upwards [hU] with s hs
    exact (continuous_onsF1_k2 (by linarith [hs.1]) k1).aestronglyMeasurable
  · exact (continuous_onsF1_k2 hs0 k1).intervalIntegrable _ _
  · exact (continuous_onsF2_k2 hs0 k1).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun k2 _ s hs => by
      rw [Real.norm_eq_abs]
      exact abs_onsF2_le hs.1 hs.2 hs0 (onsU_nonneg k1 k2) (onsU_le_four k1 k2)
  · exact Filter.Eventually.of_forall fun k2 _ s hs =>
      hasDerivAt_onsF1 (by linarith [hs.1]) (onsU_nonneg k1 k2)

private lemma continuous_onsInner0 {s : ℝ} (hs : 1 < s) : Continuous (onsInner0 s) := by
  rw [continuous_iff_continuousAt]
  intro k1
  let B : ℝ := |Real.log ((s - 1) ^ 2)| + |Real.log ((s - 1) ^ 2 + 4 * s)|
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => B)
  · exact Filter.Eventually.of_forall fun k1' =>
      (continuous_log_onsDen_k2 hs k1').aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun k1' => Filter.Eventually.of_forall fun k2 _ => ?_
    rw [Real.norm_eq_abs]
    have hlo : (s - 1) ^ 2 ≤ onsDen s (onsU k1' k2) :=
      onsDen_ge_sq (by linarith) (onsU_nonneg k1' k2)
    have hhi : onsDen s (onsU k1' k2) ≤ (s - 1) ^ 2 + 4 * s := by
      unfold onsDen
      nlinarith [onsU_le_four k1' k2]
    have hsqpos : 0 < (s - 1) ^ 2 := sq_pos_of_pos (by linarith)
    have hDpos : 0 < onsDen s (onsU k1' k2) := lt_of_lt_of_le hsqpos hlo
    have hl1 : Real.log ((s - 1) ^ 2) ≤ Real.log (onsDen s (onsU k1' k2)) :=
      Real.log_le_log hsqpos hlo
    have hl2 : Real.log (onsDen s (onsU k1' k2)) ≤ Real.log ((s - 1) ^ 2 + 4 * s) :=
      Real.log_le_log hDpos hhi
    rw [abs_le]
    constructor
    · linarith [neg_abs_le (Real.log ((s - 1) ^ 2)), abs_nonneg (Real.log ((s - 1) ^ 2 + 4 * s))]
    · linarith [le_abs_self (Real.log ((s - 1) ^ 2 + 4 * s)), abs_nonneg (Real.log ((s - 1) ^ 2))]
  · exact intervalIntegrable_const
  · refine Filter.Eventually.of_forall fun k2 _ => ?_
    have hc : ContinuousAt (fun k1' => Real.log (onsDen s (onsU k1' k2))) k1 := by
      refine ContinuousAt.log ?_ (onsDen_pos hs (onsU_nonneg k1 k2)).ne'
      unfold onsDen onsU; fun_prop
    exact hc.tendsto

private lemma continuous_onsInner1 {s : ℝ} (hs : 1 < s) : Continuous (onsInner1 s) := by
  rw [continuous_iff_continuousAt]
  intro k1
  let B : ℝ := (2 * s + 4) / ((s - 1) / 2) ^ 2
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => B)
  · exact Filter.Eventually.of_forall fun k1' =>
      (continuous_onsF1_k2 hs k1').aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun k1' => Filter.Eventually.of_forall fun k2 _ => ?_
    rw [Real.norm_eq_abs]
    exact abs_onsF1_le (by linarith) (by linarith) hs (onsU_nonneg k1' k2) (onsU_le_four k1' k2)
  · exact intervalIntegrable_const
  · refine Filter.Eventually.of_forall fun k2 _ => ?_
    have hc : ContinuousAt (fun k1' => onsF1 s (onsU k1' k2)) k1 := by
      unfold onsF1
      refine ContinuousAt.div ?_ ?_ (onsDen_pos hs (onsU_nonneg k1 k2)).ne'
      · unfold onsU; fun_prop
      · unfold onsDen onsU; fun_prop
    exact hc.tendsto

private lemma continuous_onsInner2 {s : ℝ} (hs : 1 < s) : Continuous (onsInner2 s) := by
  rw [continuous_iff_continuousAt]
  intro k1
  let B : ℝ := (2 * s ^ 2 + 16 + 8 * (s + 1) + 16) / ((s - 1) / 2) ^ 4
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => B)
  · exact Filter.Eventually.of_forall fun k1' =>
      (continuous_onsF2_k2 hs k1').aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun k1' => Filter.Eventually.of_forall fun k2 _ => ?_
    rw [Real.norm_eq_abs]
    exact abs_onsF2_le (by linarith) (by linarith) hs (onsU_nonneg k1' k2) (onsU_le_four k1' k2)
  · exact intervalIntegrable_const
  · refine Filter.Eventually.of_forall fun k2 _ => ?_
    have hc : ContinuousAt (fun k1' => onsF2 s (onsU k1' k2)) k1 := by
      unfold onsF2
      refine ContinuousAt.div ?_ ?_ (sq_pos_of_pos (onsDen_pos hs (onsU_nonneg k1 k2))).ne'
      · unfold onsU; fun_prop
      · unfold onsDen onsU; fun_prop
    exact hc.tendsto

private lemma norm_onsInner1_le {s s0 : ℝ} (hlo : (s0 + 1) / 2 < s) (hhi : s < s0 + 1)
    (hs0 : 1 < s0) (k1 : ℝ) :
    ‖onsInner1 s k1‖ ≤ ((2 * s0 + 4) / ((s0 - 1) / 2) ^ 2) * (2 * Real.pi) := by
  let B : ℝ := (2 * s0 + 4) / ((s0 - 1) / 2) ^ 2
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := -Real.pi) (b := Real.pi)
    (f := fun k2 => onsF1 s (onsU k1 k2)) (C := B) (fun k2 _ => by
      rw [Real.norm_eq_abs]
      exact abs_onsF1_le hlo hhi hs0 (onsU_nonneg k1 k2) (onsU_le_four k1 k2))
  have hlen : |Real.pi - -Real.pi| = 2 * Real.pi := by
    rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity)]
  rw [hlen] at h
  exact h

private lemma norm_onsInner2_le {s s0 : ℝ} (hlo : (s0 + 1) / 2 < s) (hhi : s < s0 + 1)
    (hs0 : 1 < s0) (k1 : ℝ) :
    ‖onsInner2 s k1‖ ≤
      ((2 * s0 ^ 2 + 16 + 8 * (s0 + 1) + 16) / ((s0 - 1) / 2) ^ 4) * (2 * Real.pi) := by
  let B : ℝ := (2 * s0 ^ 2 + 16 + 8 * (s0 + 1) + 16) / ((s0 - 1) / 2) ^ 4
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := -Real.pi) (b := Real.pi)
    (f := fun k2 => onsF2 s (onsU k1 k2)) (C := B) (fun k2 _ => by
      rw [Real.norm_eq_abs]
      exact abs_onsF2_le hlo hhi hs0 (onsU_nonneg k1 k2) (onsU_le_four k1 k2))
  have hlen : |Real.pi - -Real.pi| = 2 * Real.pi := by
    rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity)]
  rw [hlen] at h
  exact h

/-- First derivative of `onsPhi` for `s > 1`. -/
lemma hasDerivAt_onsPhi {s0 : ℝ} (hs0 : 1 < s0) :
    HasDerivAt onsPhi (onsPhi1 s0) s0 := by
  let U : Set ℝ := Set.Ioo ((s0 + 1) / 2) (s0 + 1)
  have hU : U ∈ 𝓝 s0 := Ioo_mem_nhds (by linarith) (by linarith)
  let B : ℝ := ((2 * s0 + 4) / ((s0 - 1) / 2) ^ 2) * (2 * Real.pi)
  have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (a := -Real.pi) (b := Real.pi) (μ := volume)
    (F := onsInner0) (F' := onsInner1) (bound := fun _ => B)
    hU ?_ ?_ ?_ ?_ intervalIntegrable_const ?_
  · exact h.2
  · filter_upwards [hU] with s hs
    exact (continuous_onsInner0 (by linarith [hs.1])).aestronglyMeasurable
  · exact (continuous_onsInner0 hs0).intervalIntegrable _ _
  · exact (continuous_onsInner1 hs0).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun k1 _ s hs => norm_onsInner1_le hs.1 hs.2 hs0 k1
  · exact Filter.Eventually.of_forall fun k1 _ s hs => hasDerivAt_onsInner0 (by linarith [hs.1]) k1

/-- Second derivative of `onsPhi` for `s > 1`. -/
lemma hasDerivAt_onsPhi1 {s0 : ℝ} (hs0 : 1 < s0) :
    HasDerivAt onsPhi1 (onsPhi2 s0) s0 := by
  let U : Set ℝ := Set.Ioo ((s0 + 1) / 2) (s0 + 1)
  have hU : U ∈ 𝓝 s0 := Ioo_mem_nhds (by linarith) (by linarith)
  let B : ℝ := ((2 * s0 ^ 2 + 16 + 8 * (s0 + 1) + 16) / ((s0 - 1) / 2) ^ 4) * (2 * Real.pi)
  have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (a := -Real.pi) (b := Real.pi) (μ := volume)
    (F := onsInner1) (F' := onsInner2) (bound := fun _ => B)
    hU ?_ ?_ ?_ ?_ intervalIntegrable_const ?_
  · exact h.2
  · filter_upwards [hU] with s hs
    exact (continuous_onsInner1 (by linarith [hs.1])).aestronglyMeasurable
  · exact (continuous_onsInner1 hs0).intervalIntegrable _ _
  · exact (continuous_onsInner2 hs0).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun k1 _ s hs => norm_onsInner2_le hs.1 hs.2 hs0 k1
  · exact Filter.Eventually.of_forall fun k1 _ s hs => hasDerivAt_onsInner1 (by linarith [hs.1]) k1

lemma onsPhi1_nonneg {s : ℝ} (hs : 1 < s) : 0 ≤ onsPhi1 s := by
  unfold onsPhi1
  refine intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun k1 _ => ?_
  refine intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun k2 _ => ?_
  unfold onsF1
  exact div_nonneg (by linarith [onsU_nonneg k1 k2]) (onsDen_pos hs (onsU_nonneg k1 k2)).le

private lemma sinh_two_gt_one {β : ℝ} (hβ : ons_betaC < β) : 1 < Real.sinh (2 * β) := by
  rw [← ons_betaC_sinh]
  exact Real.sinh_strictMono (by linarith)

/-- Exact formula for the second derivative of Onsager's pressure for `β > ons_betaC`. -/
lemma deriv_deriv_ons_pressure_eq {β : ℝ} (hβ : ons_betaC < β) :
    deriv (deriv ons_pressure) β =
      (1 / (8 * Real.pi ^ 2)) *
        (onsPhi2 (Real.sinh (2 * β)) * (2 * Real.cosh (2 * β)) ^ 2 +
          onsPhi1 (Real.sinh (2 * β)) * (4 * Real.sinh (2 * β))) := by
  have hderiv1 :
      ∀ b, ons_betaC < b →
        HasDerivAt ons_pressure
          ((1 / (8 * Real.pi ^ 2)) *
            (onsPhi1 (Real.sinh (2 * b)) * (2 * Real.cosh (2 * b)))) b := by
    intro b hb
    have hfun : ons_pressure = fun x =>
        Real.log 2 + (1 / (8 * Real.pi ^ 2)) * onsPhi (Real.sinh (2 * x)) :=
      funext ons_pressure_eq_onsPhi
    rw [hfun]
    have hs : HasDerivAt (fun x : ℝ => Real.sinh (2 * x)) (2 * Real.cosh (2 * b)) b := by
      have h1 := (Real.hasDerivAt_sinh (2 * b)).comp b ((hasDerivAt_id b).const_mul 2)
      exact h1.congr_deriv (by ring)
    have hcomp := (hasDerivAt_onsPhi (sinh_two_gt_one hb)).comp b hs
    simpa only [Function.comp_def] using
      (hcomp.const_mul (1 / (8 * Real.pi ^ 2))).const_add (Real.log 2)
  have heq_nhds :
      deriv ons_pressure =ᶠ[𝓝 β]
        fun b => (1 / (8 * Real.pi ^ 2)) *
          (onsPhi1 (Real.sinh (2 * b)) * (2 * Real.cosh (2 * b))) := by
    filter_upwards [Ioi_mem_nhds hβ] with b hb
    exact (hderiv1 b hb).deriv
  have hs : HasDerivAt (fun x : ℝ => Real.sinh (2 * x)) (2 * Real.cosh (2 * β)) β := by
    have h1 := (Real.hasDerivAt_sinh (2 * β)).comp β ((hasDerivAt_id β).const_mul 2)
    exact h1.congr_deriv (by ring)
  have hc : HasDerivAt (fun x : ℝ => 2 * Real.cosh (2 * x)) (4 * Real.sinh (2 * β)) β := by
    have h1 := ((Real.hasDerivAt_cosh (2 * β)).comp β ((hasDerivAt_id β).const_mul 2)).const_mul 2
    exact h1.congr_deriv (by ring)
  have hphi1 := (hasDerivAt_onsPhi1 (sinh_two_gt_one hβ)).comp β hs
  have hprod := (hphi1.mul hc).const_mul (1 / (8 * Real.pi ^ 2))
  have hfull :
      HasDerivAt (deriv ons_pressure)
        ((1 / (8 * Real.pi ^ 2)) *
          (onsPhi2 (Real.sinh (2 * β)) * (2 * Real.cosh (2 * β)) ^ 2 +
            onsPhi1 (Real.sinh (2 * β)) * (4 * Real.sinh (2 * β)))) β := by
    refine (hprod.congr_of_eventuallyEq heq_nhds).congr_deriv ?_
    simp only [Function.comp_apply]
    ring
  exact hfull.deriv

end OnsagerDerivatives

/-! ## D. Elementary trigonometric and dyadic-shell lower bounds -/

section DyadicLowerBound

private lemma one_sub_cos_le_half_sq (x : ℝ) : 1 - Real.cos x ≤ x ^ 2 / 2 := by
  have h1 : 1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by
    have h := Real.cos_two_mul (x / 2)
    have hsq := Real.sin_sq_add_cos_sq (x / 2)
    have hx : 2 * (x / 2) = x := by ring
    rw [hx] at h
    nlinarith
  rw [h1]
  have hsin : |Real.sin (x / 2)| ≤ |x / 2| := Real.abs_sin_le_abs
  have hsq : Real.sin (x / 2) ^ 2 ≤ (x / 2) ^ 2 := by
    have := sq_le_sq.mpr hsin
    simpa [sq_abs] using this
  linarith

private lemma one_sub_cos_ge_fifth_sq {x : ℝ} (hx : |x| ≤ Real.pi) :
    x ^ 2 / 5 ≤ 1 - Real.cos x := by
  have h1 : 1 - Real.cos x = 2 * Real.sin (|x| / 2) ^ 2 := by
    have h := Real.cos_two_mul (|x| / 2)
    have hsq := Real.sin_sq_add_cos_sq (|x| / 2)
    have hx' : 2 * (|x| / 2) = |x| := by ring
    rw [hx', Real.cos_abs] at h
    nlinarith
  rw [h1]
  have hhalf_nn : 0 ≤ |x| / 2 := by positivity
  have hhalf_le : |x| / 2 ≤ Real.pi / 2 := by linarith
  have hjordan : (2 / Real.pi) * (|x| / 2) ≤ Real.sin (|x| / 2) :=
    Real.mul_le_sin hhalf_nn hhalf_le
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi_sq : Real.pi ^ 2 < 10 := by nlinarith [Real.pi_pos]
  have hcoef : (1 : ℝ) / 5 ≤ 2 / Real.pi ^ 2 := by
    rw [div_le_div_iff₀ (by norm_num) (sq_pos_of_pos Real.pi_pos)]
    linarith
  have hsin_sq : ((2 / Real.pi) * (|x| / 2)) ^ 2 ≤ Real.sin (|x| / 2) ^ 2 := by
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 2 / Real.pi by positivity) hhalf_nn]
  have hsimp : 2 * ((2 / Real.pi) * (|x| / 2)) ^ 2 = (2 / Real.pi ^ 2) * x ^ 2 := by
    have hxa : |x| ^ 2 = x ^ 2 := sq_abs x
    calc 2 * ((2 / Real.pi) * (|x| / 2)) ^ 2
        = (2 / Real.pi ^ 2) * |x| ^ 2 := by field_simp [Real.pi_pos.ne']
      _ = (2 / Real.pi ^ 2) * x ^ 2 := by rw [hxa]
  calc x ^ 2 / 5 = (1 / 5) * x ^ 2 := by ring
    _ ≤ (2 / Real.pi ^ 2) * x ^ 2 := mul_le_mul_of_nonneg_right hcoef (sq_nonneg x)
    _ = 2 * ((2 / Real.pi) * (|x| / 2)) ^ 2 := hsimp.symm
    _ ≤ 2 * Real.sin (|x| / 2) ^ 2 := by linarith

private lemma onsU_ge_fifth_sum_sq {k1 k2 : ℝ} (hk1 : |k1| ≤ Real.pi) (hk2 : |k2| ≤ Real.pi) :
    (k1 ^ 2 + k2 ^ 2) / 5 ≤ onsU k1 k2 := by
  unfold onsU
  have h1 := one_sub_cos_ge_fifth_sq hk1
  have h2 := one_sub_cos_ge_fifth_sq hk2
  linarith

private lemma onsU_le_half_sum_sq (k1 k2 : ℝ) :
    onsU k1 k2 ≤ (k1 ^ 2 + k2 ^ 2) / 2 := by
  unfold onsU
  have h1 := one_sub_cos_le_half_sq k1
  have h2 := one_sub_cos_le_half_sq k2
  linarith

private lemma onsF2_ge_core {s u : ℝ} (hs1 : 1 < s) (hs2 : s ≤ 5 / 4)
    (hu_lo : 4 * (s - 1) ^ 2 ≤ u) (hu_hi : u ≤ 1 / 2) :
    2 / (9 * u) ≤ onsF2 s u := by
  have hε : 0 < s - 1 := by linarith
  have hu_pos : 0 < u := lt_of_lt_of_le (by positivity) hu_lo
  have hD_pos : 0 < onsDen s u := onsDen_pos hs1 hu_pos.le
  have hnum : u / 2 ≤ -2 * (s - 1) ^ 2 + (4 - 2 * s) * u - u ^ 2 := by nlinarith
  have hD_le : onsDen s u ≤ (3 / 2) * u := by
    unfold onsDen
    nlinarith
  have hD2_le : (onsDen s u) ^ 2 ≤ (9 / 4) * u ^ 2 := by nlinarith
  unfold onsF2
  rw [div_le_div_iff₀ (by positivity) (sq_pos_of_pos hD_pos)]
  calc 2 * (onsDen s u) ^ 2 ≤ 2 * ((9 / 4) * u ^ 2) := by linarith
    _ = (9 * u) * (u / 2) := by ring
    _ ≤ (9 * u) * (-2 * (s - 1) ^ 2 + (4 - 2 * s) * u - u ^ 2) := by
        exact mul_le_mul_of_nonneg_left hnum (by positivity)
    _ = (-2 * (s - 1) ^ 2 + (4 - 2 * s) * u - u ^ 2) * (9 * u) := by ring

private lemma onsF2_ge_neg68_of_large {s u : ℝ} (hs1 : 1 < s) (hs2 : s ≤ 5 / 4)
    (hu_lo : 1 / 2 ≤ u) (hu_hi : u ≤ 4) :
    -68 ≤ onsF2 s u := by
  have hD_ge : (1 / 2 : ℝ) ≤ onsDen s u := by
    unfold onsDen
    nlinarith [sq_nonneg (s - 1)]
  have hD2_ge : (1 / 4 : ℝ) ≤ (onsDen s u) ^ 2 := by nlinarith
  have hD2_pos : 0 < (onsDen s u) ^ 2 := by linarith
  have hnum : -17 ≤ -2 * (s - 1) ^ 2 + (4 - 2 * s) * u - u ^ 2 := by nlinarith
  unfold onsF2
  rw [le_div_iff₀ hD2_pos]
  nlinarith

private lemma onsF2_ge_neg68_of_ge_four_sq {s u : ℝ} (hs1 : 1 < s) (hs2 : s ≤ 5 / 4)
    (hu_lo : 4 * (s - 1) ^ 2 ≤ u) (hu_hi : u ≤ 4) :
    -68 ≤ onsF2 s u := by
  by_cases h : u ≤ 1 / 2
  · have hpos : 0 < u := lt_of_lt_of_le (by nlinarith) hu_lo
    have hc := onsF2_ge_core hs1 hs2 hu_lo h
    have : (0 : ℝ) ≤ 2 / (9 * u) := by positivity
    linarith
  · exact onsF2_ge_neg68_of_large hs1 hs2 (by linarith) hu_hi

private lemma onsF2_ge_neg_two_div_sq {s u : ℝ} (hs1 : 1 < s) (hs2 : s ≤ 5 / 4)
    (hu0 : 0 ≤ u) (hu_hi : u ≤ 4) :
    -2 / (s - 1) ^ 2 - 68 ≤ onsF2 s u := by
  by_cases h : 4 * (s - 1) ^ 2 ≤ u
  · have h1 := onsF2_ge_neg68_of_ge_four_sq hs1 hs2 h hu_hi
    have h2 : (0 : ℝ) ≤ 2 / (s - 1) ^ 2 := by positivity
    rw [neg_div]
    linarith
  · have hε : 0 < s - 1 := by linarith
    have hu_small : u ≤ 1 / 4 := by nlinarith
    have hnum : -2 * (s - 1) ^ 2 ≤ -2 * (s - 1) ^ 2 + (4 - 2 * s) * u - u ^ 2 := by nlinarith
    have hD_ge : (s - 1) ^ 2 ≤ onsDen s u := onsDen_ge_sq (by linarith) hu0
    have hD2_ge : (s - 1) ^ 4 ≤ (onsDen s u) ^ 2 := by nlinarith [sq_nonneg (s - 1)]
    have hD2_pos : 0 < (onsDen s u) ^ 2 := lt_of_lt_of_le (by positivity) hD2_ge
    have hmain : -2 / (s - 1) ^ 2 ≤ onsF2 s u := by
      unfold onsF2
      rw [div_le_div_iff₀ (sq_pos_of_pos hε) hD2_pos]
      have hstep : -2 * (onsDen s u) ^ 2 ≤ -2 * (s - 1) ^ 4 := by linarith
      have hstep2 : -2 * (s - 1) ^ 4 = (s - 1) ^ 2 * (-2 * (s - 1) ^ 2) := by ring
      nlinarith [sq_nonneg (s - 1)]
    linarith

private lemma intervalIntegral_sum_dyadic (f : ℝ → ℝ) (hf : Continuous f) (M : ℕ) (hM : 2 ≤ M) :
    ∫ x in ((2 : ℝ)⁻¹ ^ (M + 1))..((2 : ℝ)⁻¹ ^ 2), f x =
      ∑ m ∈ Finset.Icc 2 M, ∫ x in ((2 : ℝ)⁻¹ ^ (m + 1))..((2 : ℝ)⁻¹ ^ m), f x := by
  induction M, hM using Nat.le_induction with
  | base =>
    simp
  | succ k hk ih =>
    have hIcc : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : k + 1 ∉ Finset.Icc 2 k := by
      simp only [Finset.mem_Icc]
      omega
    rw [hIcc, Finset.sum_insert hnotmem, ← ih]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)).symm

private lemma onsPhi2_shell_lower {s : ℝ} (hs1 : 1 < s) (hs2 : s ≤ 5 / 4)
    (M : ℕ) (hM : 2 ≤ M) (hMs : 20 * (s - 1) * (2 : ℝ) ^ M ≤ 1) :
    ((M - 1 : ℕ) : ℝ) / 18 - 200 - 272 * Real.pi ^ 2 ≤ onsPhi2 s := by
  set ε : ℝ := s - 1
  have hε : 0 < ε := by linarith
  have h5ε_le : 5 * ε ≤ (2 : ℝ)⁻¹ ^ (M + 1) := by
    have h2M : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
    have hinv : (2 : ℝ)⁻¹ ^ (M + 1) = 1 / (2 * (2 : ℝ) ^ M) := by
      rw [inv_pow, pow_succ, mul_comm ((2 : ℝ) ^ M) 2, one_div]
    rw [hinv, le_div_iff₀ (by positivity)]
    linarith
  have hpow_le : (2 : ℝ)⁻¹ ^ (M + 1) ≤ (2 : ℝ)⁻¹ ^ 2 := by
    exact pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
  have hquarter_le_pi : (2 : ℝ)⁻¹ ^ 2 ≤ Real.pi := by
    have := Real.pi_gt_three
    norm_num at *
    linarith
  have h5ε_le_pi : 5 * ε ≤ Real.pi := h5ε_le.trans (hpow_le.trans hquarter_le_pi)
  have hpi_nn : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  let g : ℝ → ℝ → ℝ := fun k1 k2 => onsF2 s (onsU k1 k2) + 68
  let G : ℝ → ℝ := fun k1 => ∫ k2 in (-Real.pi)..Real.pi, g k1 k2
  have hg_cont_k2 : ∀ k1, Continuous (g k1) := fun k1 =>
    (continuous_onsF2_k2 hs1 k1).add continuous_const
  have hG_eq : ∀ k1, G k1 = onsInner2 s k1 + 68 * (2 * Real.pi) := fun k1 => by
    unfold G g onsInner2
    rw [intervalIntegral.integral_add ((continuous_onsF2_k2 hs1 k1).intervalIntegrable _ _)
      intervalIntegrable_const, intervalIntegral.integral_const]
    simp only [smul_eq_mul, sub_neg_eq_add, two_mul]
    ring
  have hG_cont : Continuous G := by
    have hfun : G = fun k1 => onsInner2 s k1 + 68 * (2 * Real.pi) := funext hG_eq
    rw [hfun]
    exact (continuous_onsInner2 hs1).add continuous_const
  have hPhi2_G : ∫ k1 in (-Real.pi)..Real.pi, G k1 = onsPhi2 s + 272 * Real.pi ^ 2 := by
    have hfun : G = fun k1 => onsInner2 s k1 + 68 * (2 * Real.pi) := funext hG_eq
    rw [hfun, intervalIntegral.integral_add ((continuous_onsInner2 hs1).intervalIntegrable _ _)
      intervalIntegrable_const, intervalIntegral.integral_const]
    simp only [smul_eq_mul, sub_neg_eq_add, two_mul]
    unfold onsPhi2 onsInner2
    ring
  -- Pointwise nonnegativity of `g` outside `[-5ε, 5ε]²`
  have hg_nn_of_k1 : ∀ k1 k2, |k1| ≤ Real.pi → |k2| ≤ Real.pi → 5 * ε ≤ |k1| →
      0 ≤ g k1 k2 := by
    intro k1 k2 hk1 hk2 hbig
    have hu : 4 * ε ^ 2 ≤ onsU k1 k2 := by
      have h5 := onsU_ge_fifth_sum_sq hk1 hk2
      have hk1sq : 25 * ε ^ 2 ≤ k1 ^ 2 := by
        have hsq : (5 * ε) ^ 2 ≤ |k1| ^ 2 := by nlinarith
        rw [sq_abs] at hsq
        linarith
      nlinarith [sq_nonneg k2]
    have hf := onsF2_ge_neg68_of_ge_four_sq hs1 hs2 hu (onsU_le_four k1 k2)
    dsimp only [g]
    linarith
  have hg_nn_of_k2 : ∀ k1 k2, |k1| ≤ Real.pi → |k2| ≤ Real.pi → 5 * ε ≤ |k2| →
      0 ≤ g k1 k2 := by
    intro k1 k2 hk1 hk2 hbig
    have hu : 4 * ε ^ 2 ≤ onsU k1 k2 := by
      have h5 := onsU_ge_fifth_sum_sq hk1 hk2
      have hk2sq : 25 * ε ^ 2 ≤ k2 ^ 2 := by
        have hsq : (5 * ε) ^ 2 ≤ |k2| ^ 2 := by nlinarith
        rw [sq_abs] at hsq
        linarith
      nlinarith [sq_nonneg k1]
    have hf := onsF2_ge_neg68_of_ge_four_sq hs1 hs2 hu (onsU_le_four k1 k2)
    dsimp only [g]
    linarith
  -- Split `∫_{-π}^π G` into `[-π, -5ε]`, `[-5ε, 5ε]`, `[5ε, π]`
  have hsplit :
      ∫ k1 in (-Real.pi)..Real.pi, G k1 =
        (∫ k1 in (-Real.pi)..(-(5 * ε)), G k1) +
        (∫ k1 in (-(5 * ε))..(5 * ε), G k1) +
        (∫ k1 in (5 * ε)..Real.pi, G k1) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hG_cont.intervalIntegrable (μ := volume) (-Real.pi) (-(5 * ε)))
      (hG_cont.intervalIntegrable (μ := volume) (-(5 * ε)) (5 * ε))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hG_cont.intervalIntegrable (μ := volume) (-Real.pi) (5 * ε))
      (hG_cont.intervalIntegrable (μ := volume) (5 * ε) Real.pi)
    rw [h1, h2]
  -- Left piece `[-π, -5ε]` is nonnegative
  have hleft_nn : 0 ≤ ∫ k1 in (-Real.pi)..(-(5 * ε)), G k1 := by
    refine intervalIntegral.integral_nonneg (by linarith) fun k1 hk1 => ?_
    refine intervalIntegral.integral_nonneg hpi_nn fun k2 hk2 => ?_
    refine hg_nn_of_k1 k1 k2 (abs_le.mpr ⟨hk1.1, by linarith [hk1.2]⟩)
      (abs_le.mpr hk2) ?_
    rw [abs_of_nonpos (by linarith [hk1.2])]
    linarith [hk1.2]
  -- Middle piece `[-5ε, 5ε]` is at least `-200`
  have hmid_ge : -200 ≤ ∫ k1 in (-(5 * ε))..(5 * ε), G k1 := by
    have hG_mid : ∀ k1 ∈ Set.Icc (-(5 * ε)) (5 * ε), -20 / ε ≤ G k1 := by
      intro k1 hk1
      have hk1_abs : |k1| ≤ Real.pi := abs_le.mpr ⟨by linarith [hk1.1], by linarith [hk1.2]⟩
      have hksplit :
          G k1 =
            (∫ k2 in (-Real.pi)..(-(5 * ε)), g k1 k2) +
            (∫ k2 in (-(5 * ε))..(5 * ε), g k1 k2) +
            (∫ k2 in (5 * ε)..Real.pi, g k1 k2) := by
        unfold G
        have h1 := intervalIntegral.integral_add_adjacent_intervals
          ((hg_cont_k2 k1).intervalIntegrable (μ := volume) (-Real.pi) (-(5 * ε)))
          ((hg_cont_k2 k1).intervalIntegrable (μ := volume) (-(5 * ε)) (5 * ε))
        have h2 := intervalIntegral.integral_add_adjacent_intervals
          ((hg_cont_k2 k1).intervalIntegrable (μ := volume) (-Real.pi) (5 * ε))
          ((hg_cont_k2 k1).intervalIntegrable (μ := volume) (5 * ε) Real.pi)
        rw [h1, h2]
      have ha : 0 ≤ ∫ k2 in (-Real.pi)..(-(5 * ε)), g k1 k2 := by
        refine intervalIntegral.integral_nonneg (by linarith) fun k2 hk2 => ?_
        refine hg_nn_of_k2 k1 k2 hk1_abs (abs_le.mpr ⟨hk2.1, by linarith [hk2.2]⟩) ?_
        rw [abs_of_nonpos (by linarith [hk2.2])]; linarith [hk2.2]
      have hc : 0 ≤ ∫ k2 in (5 * ε)..Real.pi, g k1 k2 := by
        refine intervalIntegral.integral_nonneg h5ε_le_pi fun k2 hk2 => ?_
        refine hg_nn_of_k2 k1 k2 hk1_abs (abs_le.mpr ⟨by linarith [hk2.1], hk2.2⟩) ?_
        rw [abs_of_nonneg (by linarith [hk2.1])]; exact hk2.1
      have hb : -20 / ε ≤ ∫ k2 in (-(5 * ε))..(5 * ε), g k1 k2 := by
        have hmono := intervalIntegral.integral_mono_on (μ := volume)
          (a := -(5 * ε)) (b := 5 * ε) (by linarith)
          (intervalIntegrable_const (c := -2 / ε ^ 2))
          ((hg_cont_k2 k1).intervalIntegrable (μ := volume) _ _) (fun k2 _ => by
            have h := onsF2_ge_neg_two_div_sq hs1 hs2 (onsU_nonneg k1 k2) (onsU_le_four k1 k2)
            dsimp only [g]
            linarith)
        rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
        have hval : (5 * ε - -(5 * ε)) * (-2 / ε ^ 2) = -20 / ε := by
          field_simp [hε.ne']
          ring
        linarith
      linarith
    have hmono := intervalIntegral.integral_mono_on (μ := volume)
      (a := -(5 * ε)) (b := 5 * ε) (by linarith)
      (intervalIntegrable_const (c := -20 / ε))
      (hG_cont.intervalIntegrable (μ := volume) _ _) hG_mid
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hval : (5 * ε - -(5 * ε)) * (-20 / ε) = -200 := by
      field_simp [hε.ne']
      ring
    linarith
  -- Right piece `[5ε, π]` contains the disjoint dyadic squares `Q_m` for `2 ≤ m ≤ M`
  have hright_ge : ((M - 1 : ℕ) : ℝ) / 18 ≤ ∫ k1 in (5 * ε)..Real.pi, G k1 := by
    have hG_nn_right : ∀ k1 ∈ Set.Icc (5 * ε) Real.pi, 0 ≤ G k1 := by
      intro k1 hk1
      refine intervalIntegral.integral_nonneg hpi_nn fun k2 hk2 => ?_
      refine hg_nn_of_k1 k1 k2 (abs_le.mpr ⟨by linarith [hk1.1], hk1.2⟩) (abs_le.mpr hk2) ?_
      rw [abs_of_nonneg (by linarith [hk1.1])]; exact hk1.1
    have hsub1 :
        ∫ k1 in ((2 : ℝ)⁻¹ ^ (M + 1))..((2 : ℝ)⁻¹ ^ 2), G k1 ≤
          ∫ k1 in (5 * ε)..Real.pi, G k1 := by
      have ha : 0 ≤ ∫ k1 in (5 * ε)..((2 : ℝ)⁻¹ ^ (M + 1)), G k1 :=
        intervalIntegral.integral_nonneg h5ε_le fun k1 hk1 =>
          hG_nn_right k1 ⟨hk1.1, hk1.2.trans (hpow_le.trans hquarter_le_pi)⟩
      have hc : 0 ≤ ∫ k1 in ((2 : ℝ)⁻¹ ^ 2)..Real.pi, G k1 :=
        intervalIntegral.integral_nonneg hquarter_le_pi fun k1 hk1 =>
          hG_nn_right k1 ⟨h5ε_le.trans (hpow_le.trans hk1.1), hk1.2⟩
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (hG_cont.intervalIntegrable (μ := volume) (5 * ε) ((2 : ℝ)⁻¹ ^ (M + 1)))
        (hG_cont.intervalIntegrable (μ := volume) ((2 : ℝ)⁻¹ ^ (M + 1)) ((2 : ℝ)⁻¹ ^ 2))
      have h2 := intervalIntegral.integral_add_adjacent_intervals
        (hG_cont.intervalIntegrable (μ := volume) (5 * ε) ((2 : ℝ)⁻¹ ^ 2))
        (hG_cont.intervalIntegrable (μ := volume) ((2 : ℝ)⁻¹ ^ 2) Real.pi)
      linarith
    rw [intervalIntegral_sum_dyadic G hG_cont M hM] at hsub1
    have hshell : ∀ m ∈ Finset.Icc 2 M,
        (1 / 18 : ℝ) ≤ ∫ k1 in ((2 : ℝ)⁻¹ ^ (m + 1))..((2 : ℝ)⁻¹ ^ m), G k1 := by
      intro m hm
      rw [Finset.mem_Icc] at hm
      set a : ℝ := (2 : ℝ)⁻¹ ^ (m + 1)
      set b : ℝ := (2 : ℝ)⁻¹ ^ m
      have hab : a ≤ b := pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
      have ha_ge : 5 * ε ≤ a :=
        h5ε_le.trans (pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega))
      have hb_le_q : b ≤ (2 : ℝ)⁻¹ ^ 2 :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) hm.1
      have hb_le_pi : b ≤ Real.pi := hb_le_q.trans hquarter_le_pi
      have ha_nn : 0 ≤ a := by positivity
      have hb_sub_a : b - a = a := by
        dsimp only [a, b]
        rw [pow_succ]
        ring
      have hG_shell : ∀ k1 ∈ Set.Icc a b, (2 / 9 : ℝ) * (2 : ℝ) ^ (2 * m) * a ≤ G k1 := by
        intro k1 hk1
        have hk1_abs : |k1| ≤ Real.pi :=
          abs_le.mpr ⟨by linarith [hk1.1, Real.pi_pos], hk1.2.trans hb_le_pi⟩
        have hk1_big : 5 * ε ≤ |k1| := by
          rw [abs_of_nonneg (ha_nn.trans hk1.1)]
          exact ha_ge.trans hk1.1
        have hg_nn_all : ∀ k2 ∈ Set.Icc (-Real.pi) Real.pi, 0 ≤ g k1 k2 :=
          fun k2 hk2 => hg_nn_of_k1 k1 k2 hk1_abs (abs_le.mpr hk2) hk1_big
        have hinner_sub :
            ∫ k2 in a..b, g k1 k2 ≤ G k1 := by
          unfold G
          have h1 := intervalIntegral.integral_add_adjacent_intervals
            ((hg_cont_k2 k1).intervalIntegrable (μ := volume) (-Real.pi) a)
            ((hg_cont_k2 k1).intervalIntegrable (μ := volume) a b)
          have h2 := intervalIntegral.integral_add_adjacent_intervals
            ((hg_cont_k2 k1).intervalIntegrable (μ := volume) (-Real.pi) b)
            ((hg_cont_k2 k1).intervalIntegrable (μ := volume) b Real.pi)
          have hl : 0 ≤ ∫ k2 in (-Real.pi)..a, g k1 k2 :=
            intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun k2 hk2 =>
              hg_nn_all k2 ⟨hk2.1, hk2.2.trans (hab.trans hb_le_pi)⟩
          have hr : 0 ≤ ∫ k2 in b..Real.pi, g k1 k2 :=
            intervalIntegral.integral_nonneg hb_le_pi fun k2 hk2 =>
              hg_nn_all k2 ⟨by linarith [hk2.1, Real.pi_pos], hk2.2⟩
          linarith
        have hinner_ge : (2 / 9 : ℝ) * (2 : ℝ) ^ (2 * m) * a ≤ ∫ k2 in a..b, g k1 k2 := by
          have hmono := intervalIntegral.integral_mono_on (μ := volume) hab
            (intervalIntegrable_const (c := (2 / 9 : ℝ) * (2 : ℝ) ^ (2 * m)))
            ((hg_cont_k2 k1).intervalIntegrable (μ := volume) a b) (fun k2 hk2 => by
              have hu_lo : 4 * ε ^ 2 ≤ onsU k1 k2 := by
                have hk2_abs : |k2| ≤ Real.pi :=
                  abs_le.mpr ⟨by linarith [hk2.1, Real.pi_pos], hk2.2.trans hb_le_pi⟩
                have h5 := onsU_ge_fifth_sum_sq hk1_abs hk2_abs
                have h1 : 5 * ε ≤ k1 := ha_ge.trans hk1.1
                nlinarith [sq_nonneg k2]
              have hu_hi_b : onsU k1 k2 ≤ b ^ 2 := by
                have hup := onsU_le_half_sum_sq k1 k2
                have h1 : k1 ^ 2 ≤ b ^ 2 := by nlinarith [ha_nn.trans hk1.1, hk1.2]
                have h2 : k2 ^ 2 ≤ b ^ 2 := by nlinarith [ha_nn.trans hk2.1, hk2.2]
                linarith
              have hb2_le : b ^ 2 ≤ 1 / 2 := by
                have hb14 : b ≤ 1 / 4 := by
                  have := hb_le_q
                  norm_num at this
                  exact this
                nlinarith
              have hcore := onsF2_ge_core hs1 hs2 hu_lo (hu_hi_b.trans hb2_le)
              have hu_pos : 0 < onsU k1 k2 := lt_of_lt_of_le (by positivity) hu_lo
              have hinv : (2 / 9 : ℝ) * (2 : ℝ) ^ (2 * m) ≤ 2 / (9 * onsU k1 k2) := by
                have hb2_eq : b ^ 2 = ((2 : ℝ) ^ (2 * m))⁻¹ := by
                  dsimp only [b]
                  rw [inv_pow, inv_pow, ← pow_mul, mul_comm m 2]
                have h1 : 2 / (9 * b ^ 2) ≤ 2 / (9 * onsU k1 k2) := by
                  gcongr
                have h2 : (2 / 9 : ℝ) * (2 : ℝ) ^ (2 * m) = 2 / (9 * b ^ 2) := by
                  rw [hb2_eq]
                  field_simp
                linarith
              dsimp only [g]
              linarith)
          rw [intervalIntegral.integral_const, smul_eq_mul, hb_sub_a] at hmono
          linarith
        exact hinner_ge.trans hinner_sub
      have houter := intervalIntegral.integral_mono_on (μ := volume) hab
        (intervalIntegrable_const (c := (2 / 9 : ℝ) * (2 : ℝ) ^ (2 * m) * a))
        (hG_cont.intervalIntegrable (μ := volume) a b) hG_shell
      rw [intervalIntegral.integral_const, smul_eq_mul, hb_sub_a] at houter
      have harea : a * ((2 / 9 : ℝ) * (2 : ℝ) ^ (2 * m) * a) = 1 / 18 := by
        have ha2 : a * a = (1 / 4 : ℝ) * ((2 : ℝ) ^ (2 * m))⁻¹ := by
          dsimp only [a]
          rw [inv_pow, ← mul_inv, ← pow_add,
            show (m + 1) + (m + 1) = 2 * m + 2 by omega, pow_add, mul_inv]
          norm_num
          ring
        calc a * ((2 / 9 : ℝ) * (2 : ℝ) ^ (2 * m) * a)
            = (2 / 9 : ℝ) * (2 : ℝ) ^ (2 * m) * (a * a) := by ring
          _ = (2 / 9 : ℝ) * (2 : ℝ) ^ (2 * m) * ((1 / 4 : ℝ) * ((2 : ℝ) ^ (2 * m))⁻¹) := by
              rw [ha2]
          _ = 1 / 18 := by
              have hpos : (2 : ℝ) ^ (2 * m) ≠ 0 := by positivity
              field_simp [hpos]
              ring
      linarith
    have hsum_ge :
        ((M - 1 : ℕ) : ℝ) / 18 ≤
          ∑ m ∈ Finset.Icc 2 M, ∫ k1 in ((2 : ℝ)⁻¹ ^ (m + 1))..((2 : ℝ)⁻¹ ^ m), G k1 := by
      calc ((M - 1 : ℕ) : ℝ) / 18
          = ∑ _m ∈ Finset.Icc 2 M, (1 / 18 : ℝ) := by
              rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
                show M + 1 - 2 = M - 1 by omega]
              ring
        _ ≤ ∑ m ∈ Finset.Icc 2 M, ∫ k1 in ((2 : ℝ)⁻¹ ^ (m + 1))..((2 : ℝ)⁻¹ ^ m), G k1 :=
              Finset.sum_le_sum hshell
    exact hsum_ge.trans hsub1
  linarith

/-- Quantitative logarithmic lower bound on `Φ''(s)` as `s → 1⁺`. -/
lemma onsPhi2_log_lower_bound {s : ℝ} (hs1 : 1 < s) (hs2 : s ≤ 1 + 1 / 80) :
    (1 / (18 * Real.log 2)) * Real.log (1 / (s - 1)) -
        (Real.log 20 / (18 * Real.log 2) + 1 / 9 + 200 + 272 * Real.pi ^ 2) ≤
      onsPhi2 s := by
  set ε : ℝ := s - 1
  have hε_pos : 0 < ε := by linarith
  have hε_le : ε ≤ 1 / 80 := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have harg_ge4 : (4 : ℝ) ≤ 1 / (20 * ε) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hlog_ge2 : (2 : ℝ) ≤ Real.log (1 / (20 * ε)) / Real.log 2 := by
    rw [le_div_iff₀ hlog2_pos]
    have h4 : Real.log 4 ≤ Real.log (1 / (20 * ε)) := Real.log_le_log (by norm_num) harg_ge4
    have h4eq : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
      norm_num
    linarith
  let M : ℕ := Nat.floor (Real.log (1 / (20 * ε)) / Real.log 2)
  have hM_ge2 : 2 ≤ M := Nat.le_floor hlog_ge2
  have hM_le : (M : ℝ) ≤ Real.log (1 / (20 * ε)) / Real.log 2 :=
    Nat.floor_le (by linarith)
  have hM_gt : Real.log (1 / (20 * ε)) / Real.log 2 - 1 < (M : ℝ) :=
    Nat.sub_one_lt_floor _
  have hMs : 20 * ε * (2 : ℝ) ^ M ≤ 1 := by
    have hlogM : Real.log ((2 : ℝ) ^ M) ≤ Real.log (1 / (20 * ε)) := by
      rw [Real.log_pow]
      exact (le_div_iff₀ hlog2_pos).mp hM_le
    have h2M : (2 : ℝ) ^ M ≤ 1 / (20 * ε) :=
      (Real.log_le_log_iff (by positivity) (by positivity)).mp hlogM
    rw [le_div_iff₀ (by positivity)] at h2M
    linarith
  have hshell := onsPhi2_shell_lower hs1 (by linarith) M hM_ge2 hMs
  have hMsub : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  have hlog_split : Real.log (1 / (20 * ε)) = Real.log (1 / ε) - Real.log 20 := by
    have hdiv : 1 / (20 * ε) = (1 / ε) / 20 := by rw [div_div, mul_comm]
    rw [hdiv, Real.log_div (by positivity) (by norm_num)]
  rw [hMsub] at hshell
  have hstep :
      (1 / (18 * Real.log 2)) * Real.log (1 / ε) - (Real.log 20 / (18 * Real.log 2) + 1 / 9) ≤
        ((M : ℝ) - 1) / 18 := by
    have h1 : Real.log (1 / (20 * ε)) / Real.log 2 - 2 ≤ (M : ℝ) - 1 := by linarith
    have h2 : (Real.log (1 / (20 * ε)) / Real.log 2 - 2) / 18 ≤ ((M : ℝ) - 1) / 18 := by
      linarith
    rw [hlog_split] at h2
    have halg :
        (1 / (18 * Real.log 2)) * Real.log (1 / ε) - (Real.log 20 / (18 * Real.log 2) + 1 / 9) =
          ((Real.log (1 / ε) - Real.log 20) / Real.log 2 - 2) / 18 := by
      field_simp [hlog2_pos.ne']
      ring
    linarith
  linarith

end DyadicLowerBound

/-! ## E. Logarithmic specific-heat divergence and non-analyticity at `β_c` -/

section SpecificHeatAndNonAnalyticity

private lemma sinh_two_sub_one_le {β : ℝ} (hβ1 : ons_betaC < β) (hβ2 : β ≤ ons_betaC + 1 / 560) :
    Real.sinh (2 * β) - 1 ≤ 7 * (β - ons_betaC) := by
  set h : ℝ := β - ons_betaC
  set x : ℝ := 2 * h
  have hx0 : 0 < x := by linarith
  have hx_small : x ≤ 1 / 2 := by linarith
  have hexp_neg : 1 - x ≤ Real.exp (-x) := by
    linarith [Real.add_one_le_exp (-x)]
  have hexp_pos : Real.exp x ≤ 1 + 2 * x := by
    have hinv : 1 - x ≤ (Real.exp x)⁻¹ := by
      rw [← Real.exp_neg]
      exact hexp_neg
    have h1mx : 0 < 1 - x := by linarith
    have h1 : Real.exp x ≤ (1 - x)⁻¹ := by
      rw [le_inv_comm₀ (Real.exp_pos x) h1mx]
      exact hinv
    have h2 : (1 - x)⁻¹ ≤ 1 + 2 * x := by
      rw [inv_le_comm₀ h1mx (by positivity)]
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      nlinarith
    exact h1.trans h2
  have hexp_neg_le1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hcosh_x : Real.cosh x ≤ 1 + x := by
    rw [Real.cosh_eq]
    linarith
  have hsinh_x : Real.sinh x ≤ (3 / 2) * x := by
    rw [Real.sinh_eq]
    linarith
  have hcosh_bc : Real.cosh (2 * ons_betaC) ≤ 3 / 2 := by
    have hsq := Real.cosh_sq_sub_sinh_sq (2 * ons_betaC)
    rw [ons_betaC_sinh] at hsq
    have hnn := (Real.cosh_pos (2 * ons_betaC)).le
    nlinarith
  have hsinh_add :
      Real.sinh (2 * β) =
        Real.cosh x + Real.cosh (2 * ons_betaC) * Real.sinh x := by
    rw [show 2 * β = 2 * ons_betaC + x by dsimp only [x, h]; ring,
      Real.sinh_add, ons_betaC_sinh, one_mul]
  have hsinh_nn : 0 ≤ Real.sinh x := Real.sinh_nonneg_iff.mpr hx0.le
  rw [hsinh_add]
  nlinarith

/-- **2D Ising logarithmic specific-heat divergence (`α = 0`):** there exist explicit constants
`c > 0` and `C ≥ 0` such that on `(ons_betaC, ons_betaC + 1 / 560]`,
`deriv (deriv ons_pressure) β ≥ c * log (1 / (β - ons_betaC)) - C`. -/
theorem onsager_specific_heat_log_lower_bound :
    ∃ (c C : ℝ), 0 < c ∧ 0 ≤ C ∧
      ∀ β : ℝ, ons_betaC < β → β ≤ ons_betaC + 1 / 560 →
        c * Real.log (1 / (β - ons_betaC)) - C ≤ deriv (deriv ons_pressure) β := by
  let c0 : ℝ := 1 / (18 * Real.log 2)
  let C0 : ℝ := Real.log 20 / (18 * Real.log 2) + 1 / 9 + 200 + 272 * Real.pi ^ 2
  let c : ℝ := (1 / (2 * Real.pi ^ 2)) * c0
  let C : ℝ := (1 / (2 * Real.pi ^ 2)) * (c0 * Real.log 7) + (11 / (8 * Real.pi ^ 2)) * C0
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc0_pos : 0 < c0 := by dsimp only [c0]; positivity
  have hC0_nn : 0 ≤ C0 := by
    dsimp only [C0]
    have hlog20 : 0 ≤ Real.log 20 := Real.log_nonneg (by norm_num)
    positivity
  have hlog7_nn : 0 ≤ Real.log 7 := Real.log_nonneg (by norm_num)
  refine ⟨c, C, by dsimp only [c]; positivity, by dsimp only [C]; positivity, ?_⟩
  intro β hβ1 hβ2
  set s : ℝ := Real.sinh (2 * β)
  have hs1 : 1 < s := sinh_two_gt_one hβ1
  have hs_sub : s - 1 ≤ 7 * (β - ons_betaC) := sinh_two_sub_one_le hβ1 hβ2
  have hs_le : s ≤ 1 + 1 / 80 := by linarith
  have hphi2 := onsPhi2_log_lower_bound hs1 hs_le
  have hlog_ge : Real.log (1 / (β - ons_betaC)) - Real.log 7 ≤ Real.log (1 / (s - 1)) := by
    have h1 : 1 / (7 * (β - ons_betaC)) ≤ 1 / (s - 1) := by
      gcongr
    have h2 : Real.log (1 / (7 * (β - ons_betaC))) ≤ Real.log (1 / (s - 1)) :=
      Real.log_le_log (by positivity) h1
    have h3 : Real.log (1 / (7 * (β - ons_betaC))) =
        Real.log (1 / (β - ons_betaC)) - Real.log 7 := by
      have hdiv : 1 / (7 * (β - ons_betaC)) = (1 / (β - ons_betaC)) / 7 := by
        rw [div_div, mul_comm]
      rw [hdiv, Real.log_div (by positivity) (by norm_num)]
    linarith
  have hphi2_β :
      c0 * Real.log (1 / (β - ons_betaC)) - (c0 * Real.log 7 + C0) ≤ onsPhi2 s := by
    dsimp only [c0, C0] at hphi2 ⊢
    nlinarith
  have hlogβ_nn : 0 ≤ Real.log (1 / (β - ons_betaC)) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hcosh_ge : (4 : ℝ) ≤ (2 * Real.cosh (2 * β)) ^ 2 := by
    have h1 := Real.one_le_cosh (2 * β)
    nlinarith
  have hcosh_le : (2 * Real.cosh (2 * β)) ^ 2 ≤ 11 := by
    have hsq := Real.cosh_sq_sub_sinh_sq (2 * β)
    change Real.cosh (2 * β) ^ 2 - s ^ 2 = 1 at hsq
    nlinarith
  have hterm1 :
      4 * (c0 * Real.log (1 / (β - ons_betaC))) - 4 * (c0 * Real.log 7) - 11 * C0 ≤
        onsPhi2 s * (2 * Real.cosh (2 * β)) ^ 2 := by
    have hA : 0 ≤ c0 * Real.log (1 / (β - ons_betaC)) - c0 * Real.log 7 := by
      have h7 : (7 : ℝ) ≤ 1 / (β - ons_betaC) := by
        rw [le_div_iff₀ (by linarith)]
        linarith
      have hlog7le := Real.log_le_log (by norm_num) h7
      nlinarith
    have hmul :
        (2 * Real.cosh (2 * β)) ^ 2 *
            (c0 * Real.log (1 / (β - ons_betaC)) - c0 * Real.log 7 - C0) ≤
          (2 * Real.cosh (2 * β)) ^ 2 * onsPhi2 s :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith
  have hterm2 : 0 ≤ onsPhi1 s * (4 * s) :=
    mul_nonneg (onsPhi1_nonneg hs1) (by linarith)
  rw [deriv_deriv_ons_pressure_eq hβ1]
  have hscale : (0 : ℝ) < 1 / (8 * Real.pi ^ 2) := by positivity
  have hcomb :
      (1 / (8 * Real.pi ^ 2)) *
          (4 * (c0 * Real.log (1 / (β - ons_betaC))) - 4 * (c0 * Real.log 7) - 11 * C0) ≤
        (1 / (8 * Real.pi ^ 2)) *
          (onsPhi2 s * (2 * Real.cosh (2 * β)) ^ 2 + onsPhi1 s * (4 * s)) :=
    mul_le_mul_of_nonneg_left (by linarith) hscale.le
  have halg :
      c * Real.log (1 / (β - ons_betaC)) - C =
        (1 / (8 * Real.pi ^ 2)) *
          (4 * (c0 * Real.log (1 / (β - ons_betaC))) - 4 * (c0 * Real.log 7) - 11 * C0) := by
    dsimp only [c, C]
    ring
  linarith

/-- The second derivative of Onsager's pressure diverges to `+∞` as `β → ons_betaC⁺`. -/
theorem onsager_second_deriv_tendsto_atTop :
    Tendsto (fun β : ℝ => deriv (deriv ons_pressure) β) (𝓝[>] ons_betaC) atTop := by
  obtain ⟨c, C, hc, _, hbound⟩ := onsager_specific_heat_log_lower_bound
  have hsub : Tendsto (fun β : ℝ => β - ons_betaC) (𝓝[>] ons_betaC) (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc1 : ContinuousAt (fun β : ℝ => β - ons_betaC) ons_betaC := by fun_prop
      simpa using hc1.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with β hβ
      exact sub_pos.mpr hβ
  have hinv : Tendsto (fun β : ℝ => 1 / (β - ons_betaC)) (𝓝[>] ons_betaC) atTop := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_nhdsGT_zero.comp hsub
  have hlog : Tendsto (fun β : ℝ => Real.log (1 / (β - ons_betaC))) (𝓝[>] ons_betaC) atTop :=
    Real.tendsto_log_atTop.comp hinv
  have hlb :
      Tendsto (fun β : ℝ => c * Real.log (1 / (β - ons_betaC)) - C) (𝓝[>] ons_betaC) atTop := by
    simpa [sub_eq_add_neg] using
      (Filter.Tendsto.const_mul_atTop hc hlog).atTop_add tendsto_const_nhds
  refine tendsto_atTop_mono' _ ?_ hlb
  have hmem : Set.Ioc ons_betaC (ons_betaC + 1 / 560) ∈ 𝓝[>] ons_betaC :=
    Ioc_mem_nhdsGT (by linarith)
  filter_upwards [hmem] with β hβ
  exact hbound β hβ.1 hβ.2

/-- **Non-analyticity of Onsager's free energy at `β_c`:** `β ↦ ons_pressure |β|` is not real
analytic at `ons_betaC = ½ log (1 + √2)`. -/
theorem onsager_free_energy_not_analyticAt_betaC :
    ¬ AnalyticAt ℝ (fun β : ℝ => ons_pressure |β|) ons_betaC := by
  intro han
  have heq : (fun β : ℝ => ons_pressure |β|) =ᶠ[𝓝 ons_betaC] ons_pressure := by
    filter_upwards [Ioi_mem_nhds ons_betaC_pos] with β hβ
    simp [abs_of_pos hβ]
  have hanP : AnalyticAt ℝ ons_pressure ons_betaC := han.congr heq
  have hcont2 : ContinuousAt (deriv (deriv ons_pressure)) ons_betaC :=
    hanP.deriv.deriv.continuousAt
  have hlim :
      Tendsto (fun β : ℝ => deriv (deriv ons_pressure) β) (𝓝[>] ons_betaC)
        (𝓝 (deriv (deriv ons_pressure) ons_betaC)) :=
    hcont2.tendsto.mono_left nhdsWithin_le_nhds
  exact not_tendsto_nhds_of_tendsto_atTop onsager_second_deriv_tendsto_atTop _ hlim

end SpecificHeatAndNonAnalyticity

/-! ## F. Unconditional 2D Onsager phase-transition capstone -/

section Capstone

/-- **Onsager's 2D Ising phase transition (Onsager 1944).** For the zero-field ferromagnetic Ising
model with unit coupling on the periodic `L × L` square lattice, the thermodynamic-limit free
energy `F(β) = ons_pressure |β|` exists for every `β : ℝ` and is not real analytic at the positive
critical inverse temperature `β_c = ½ log (1 + √2)`. -/
theorem onsager_2d_phase_transition :
    ∃ (F : ℝ → ℝ) (βc : ℝ),
      0 < βc ∧
        (∀ β : ℝ,
          Tendsto (fun n : ℕ => torusFreeEnergySeq n β) atTop (𝓝 (F β))) ∧
        ¬ AnalyticAt ℝ F βc :=
  ⟨fun β => ons_pressure |β|, ons_betaC, ons_betaC_pos,
    onsager_free_energy_all_beta, onsager_free_energy_not_analyticAt_betaC⟩

end Capstone

end StatMech.Onsager
