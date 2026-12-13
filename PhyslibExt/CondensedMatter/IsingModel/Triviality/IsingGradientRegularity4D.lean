/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.IsingTorusGradientRegularity
public import PhyslibExt.CondensedMatter.IsingModel.Triviality.Ising4DPointwiseIR

/-!
# Infinite-Volume Gradient Regularity of the Critical 4D Ising Two-Point Function

## i. Overview

The torus gradient bound `isingTorusTwoPoint_gradient_le` (transfer matrix, reflection
positivity) is carried to the infinite-volume free-boundary two-point function
`G_β = freePhysTwoPoint d β` on `ℤ^d`, and combined with the unconditional 4D pointwise
infrared bound `ising4d_critical_pointwise_le` to give
`|G(k e + x') - G((k+1) e + x')| ≤ C / k³` at `β_c(4)` (ADC §5.5).

The tree has no torus-to-`ℤ^d` convergence theorem for the two-point function: only the
one-sided comparison `freeCorr_le_isingTorusTwoPoint` (box `≤` torus). The gradient bound is a
two-sided statement, so it needs the limit itself. That limit is isolated as the named Prop
`IsingTorusTwoPointLimit d β` and is used **only strictly below the critical point**:
`G_{β_c}` is reached through the left-continuity of the free state in `β`
(`freeTwoPoint_tendsto_fromBelow`), so the critical point itself never enters a torus limit.

For `β < β_c(d)` the Prop is the classical statement that every torus limit point is a
translation-invariant Gibbs state and the Gibbs state is unique when `m*(β) = 0`
(Lebowitz–Martin-Löf); it is not proved here.

## ii. Main results

* `isingSiteToDyadicTorus_axis_add`: the embedding `ℤ^d → (ℤ/L)^d` sends `r e_i + y` to
  `isingTorusCoordinateShift i r + ι(y)`.
* `freePhysTwoPoint_gradient_le_of_torusLimit`: under `IsingTorusTwoPointLimit d β`,
  `|G(r e + y) - G((r+1) e + y)| ≤ (2/r) G(⌊r/2⌋ e)` for `2 ≤ r`, `y_i = 0`.
* `freePhysTwoPoint_tendsto_fromBelow`: `G_{β₀ - 1/(n+1)}(x) → G_{β₀}(x)`.
* `freePhysTwoPoint_gradient_le_of_torusLimitBelow`: the same gradient bound at any `β₀ > 0`
  from the torus limit on `[0, β₀)` only.
* `ising4d_critical_gradient_le`: at `β_c(4)`, from the torus limit on `[0, β_c(4))`,
  `∃ C > 0, |G(r e + y) - G((r+1) e + y)| ≤ C / r³` for every `r ≥ 2` and transverse `y`.

## iii. References

- M. Aizenman, H. Duminil-Copin, *Marginal triviality of the scaling limits of critical 4D Ising
  and φ⁴₄ models*, Ann. of Math. 194 (2021), 163–235, §5.5.
- J. L. Lebowitz, A. Martin-Löf, *On the uniqueness of the equilibrium state for Ising spin
  systems*, Comm. Math. Phys. 25 (1972), 276–282.
-/

@[expose] public section

open Filter Finset
open scoped BigOperators Topology

namespace StatMech
namespace Ising
namespace Triviality

open StatMech.Lattice StatMech.Percolation StatMech.Sharpness
open StatMech.Ising StatMech.Ising.Infrared

variable {d : ℕ}

/-! ## A. Axis points and the torus embedding -/

/-- The lattice point `r e_i ∈ ℤ^d`. -/
def axisPoint (i : Fin d) (r : ℕ) : Site d := Pi.single i (r : ℤ)

theorem isingSiteToDyadicTorus_axis_add (K : ℕ) (i : Fin d) (r : ℕ) (y : Site d) :
    isingSiteToDyadicTorus K (axisPoint i r + y) =
      isingTorusCoordinateShift i r + isingSiteToDyadicTorus K y := by
  funext j
  by_cases hj : j = i
  · subst hj
    change (((axisPoint j r) j + y j : ℤ) : ZMod (2 ^ (K + 2))) =
      isingTorusCoordinateShift (k := K) j r j + ((y j : ℤ) : ZMod (2 ^ (K + 2)))
    rw [Int.cast_add]
    simp [axisPoint]
  · simp [isingSiteToDyadicTorus, isingTorusCoordinateShift, axisPoint, hj]

theorem isingSiteToDyadicTorus_zero (K : ℕ) :
    isingSiteToDyadicTorus K (0 : Site d) = 0 := by
  funext j
  change ((0 : ℤ) : ZMod (2 ^ (K + 2))) = 0
  exact Int.cast_zero

theorem isingSiteToDyadicTorus_axis (K : ℕ) (i : Fin d) (r : ℕ) :
    isingSiteToDyadicTorus K (axisPoint i r) = isingTorusCoordinateShift i r := by
  have h := isingSiteToDyadicTorus_axis_add K i r 0
  rwa [add_zero, isingSiteToDyadicTorus_zero, add_zero] at h

theorem isingSiteToDyadicTorus_apply_eq_zero (K : ℕ) {i : Fin d} {y : Site d} (hy : y i = 0) :
    isingSiteToDyadicTorus K y i = 0 := by
  change ((y i : ℤ) : ZMod (2 ^ (K + 2))) = 0
  rw [hy]
  exact Int.cast_zero

/-! ## B. The torus limit and the gradient bound at a fixed `β` -/

/-- **Named Prop (torus → `ℤ^d` limit):** the dyadic-torus two-point function converges to the
infinite-volume free-boundary two-point function at every site. Classical for `β < β_c(d)`
(uniqueness of the Gibbs state); used below only on `[0, β₀)`. -/
def IsingTorusTwoPointLimit (d : ℕ) (β : ℝ) : Prop :=
  ∀ x : Site d, Tendsto
    (fun K : ℕ => isingTorusTwoPoint (d := d) (k := K) β 0 (isingSiteToDyadicTorus K x))
    atTop (𝓝 (freePhysTwoPoint d β x))

/-- The torus limit on the whole half-open interval `[0, β₀)`. -/
def IsingTorusTwoPointLimitBelow (d : ℕ) (β₀ : ℝ) : Prop :=
  ∀ β : ℝ, 0 ≤ β → β < β₀ → IsingTorusTwoPointLimit d β

theorem eventually_two_mul_add_one_le_side (r : ℕ) :
    ∀ᶠ K : ℕ in atTop, 2 * r + 1 ≤ 2 ^ (K + 2) := by
  filter_upwards [eventually_ge_atTop (2 * r + 1)] with K hK
  calc 2 * r + 1 ≤ K := hK
    _ ≤ 2 ^ K := (Nat.lt_two_pow_self).le
    _ ≤ 2 ^ (K + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- **Infinite-volume gradient bound from the torus limit at `β`.** -/
theorem freePhysTwoPoint_gradient_le_of_torusLimit {β : ℝ} (hβ : 0 ≤ β)
    (hlim : IsingTorusTwoPointLimit d β) (i : Fin d) (y : Site d) (hy : y i = 0)
    {r : ℕ} (hr : 2 ≤ r) :
    |freePhysTwoPoint d β (axisPoint i r + y) - freePhysTwoPoint d β (axisPoint i (r + 1) + y)| ≤
      (2 / (r : ℝ)) * freePhysTwoPoint d β (axisPoint i (r / 2)) := by
  have h1 := hlim (axisPoint i r + y)
  have h2 := hlim (axisPoint i (r + 1) + y)
  have h3 := hlim (axisPoint i (r / 2))
  have hL : Tendsto (fun K : ℕ =>
      |isingTorusTwoPoint (d := d) (k := K) β 0 (isingSiteToDyadicTorus K (axisPoint i r + y)) -
        isingTorusTwoPoint (d := d) (k := K) β 0
          (isingSiteToDyadicTorus K (axisPoint i (r + 1) + y))|) atTop
      (𝓝 |freePhysTwoPoint d β (axisPoint i r + y) -
        freePhysTwoPoint d β (axisPoint i (r + 1) + y)|) := (h1.sub h2).abs
  have hR : Tendsto (fun K : ℕ => (2 / (r : ℝ)) *
      isingTorusTwoPoint (d := d) (k := K) β 0 (isingSiteToDyadicTorus K (axisPoint i (r / 2))))
      atTop (𝓝 ((2 / (r : ℝ)) * freePhysTwoPoint d β (axisPoint i (r / 2)))) :=
    h3.const_mul _
  refine le_of_tendsto_of_tendsto hL hR ?_
  filter_upwards [eventually_two_mul_add_one_le_side r] with K hK
  rw [isingSiteToDyadicTorus_axis_add, isingSiteToDyadicTorus_axis_add,
    isingSiteToDyadicTorus_axis]
  exact isingTorusTwoPoint_gradient_le hβ i (isingSiteToDyadicTorus K y)
    (isingSiteToDyadicTorus_apply_eq_zero K hy) hr hK

/-! ## C. Left-continuity: reaching `β₀` from below -/

theorem freePhysTwoPoint_tendsto_fromBelow {β₀ : ℝ} (hβ₀ : 0 < β₀) (x : Site d) :
    Tendsto (fun n : ℕ => freePhysTwoPoint d (β₀ - 1 / (n + 1 : ℝ)) x) atTop
      (𝓝 (freePhysTwoPoint d β₀ x)) := by
  by_cases hx : x = Percolation.origin d
  · simp [freePhysTwoPoint, hx]
  · simpa [freePhysTwoPoint, hx] using freeTwoPoint_tendsto_fromBelow (d := d) β₀ hβ₀
      (Percolation.origin d) x

theorem eventually_sub_inv_nonneg {β₀ : ℝ} (hβ₀ : 0 < β₀) :
    ∀ᶠ n : ℕ in atTop, 0 ≤ β₀ - 1 / (n + 1 : ℝ) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / β₀)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hn' : (1 / β₀) < (n + 1 : ℝ) := by
    have : (N : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hpos : (0 : ℝ) < n + 1 := by positivity
  rw [sub_nonneg, div_le_iff₀ hpos]
  rw [div_lt_iff₀ hβ₀] at hn'
  linarith

theorem sub_inv_lt (β₀ : ℝ) (n : ℕ) : β₀ - 1 / (n + 1 : ℝ) < β₀ := by
  have : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
  linarith

/-- **Gradient bound at `β₀ > 0` from the torus limit strictly below `β₀`.** No torus limit at
`β₀` itself is used: the free state is reached by left-continuity in `β`. -/
theorem freePhysTwoPoint_gradient_le_of_torusLimitBelow {β₀ : ℝ} (hβ₀ : 0 < β₀)
    (hlim : IsingTorusTwoPointLimitBelow d β₀) (i : Fin d) (y : Site d) (hy : y i = 0)
    {r : ℕ} (hr : 2 ≤ r) :
    |freePhysTwoPoint d β₀ (axisPoint i r + y) -
        freePhysTwoPoint d β₀ (axisPoint i (r + 1) + y)| ≤
      (2 / (r : ℝ)) * freePhysTwoPoint d β₀ (axisPoint i (r / 2)) := by
  have h1 := freePhysTwoPoint_tendsto_fromBelow (d := d) hβ₀ (axisPoint i r + y)
  have h2 := freePhysTwoPoint_tendsto_fromBelow (d := d) hβ₀ (axisPoint i (r + 1) + y)
  have h3 := freePhysTwoPoint_tendsto_fromBelow (d := d) hβ₀ (axisPoint i (r / 2))
  refine le_of_tendsto_of_tendsto (h1.sub h2).abs (h3.const_mul _) ?_
  filter_upwards [eventually_sub_inv_nonneg hβ₀] with n hn
  exact freePhysTwoPoint_gradient_le_of_torusLimit hn (hlim _ hn (sub_inv_lt β₀ n)) i y hy hr

/-! ## D. The `C / r³` gradient bound at `β_c(4)` -/

theorem supNorm_axisPoint (i : Fin d) (m : ℕ) :
    (Finset.univ.sup fun j => ((axisPoint i m) j).natAbs) = m := by
  apply le_antisymm
  · apply Finset.sup_le
    intro j _
    by_cases hj : j = i
    · subst hj; simp [axisPoint]
    · simp [axisPoint, hj]
  · have := Finset.le_sup (f := fun j => ((axisPoint i m) j).natAbs) (Finset.mem_univ i)
    simpa [axisPoint] using this

theorem axisPoint_ne_origin (i : Fin d) {m : ℕ} (hm : m ≠ 0) :
    axisPoint i m ≠ Percolation.origin d := by
  intro h
  have h1 : (axisPoint i m) i = (m : ℤ) := by simp [axisPoint]
  have h0 : (Percolation.origin d) i = 0 := rfl
  have : (m : ℤ) = 0 := h1.symm.trans ((congrFun h i).trans h0)
  exact hm (by exact_mod_cast this)

/-- `2 / r · 1 / ⌊r/2⌋² ≤ 32 / r³` for `r ≥ 2`. -/
theorem two_div_mul_inv_half_sq_le {r : ℕ} (hr : 2 ≤ r) :
    (2 / (r : ℝ)) * (1 / ((r / 2 : ℕ) : ℝ) ^ 2) ≤ 32 / (r : ℝ) ^ 3 := by
  have hh : (r : ℝ) ≤ 4 * ((r / 2 : ℕ) : ℝ) := by
    have : r ≤ 4 * (r / 2) := by omega
    exact_mod_cast this
  have hrpos : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hmpos : (0 : ℝ) < ((r / 2 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < r / 2 by omega)
  rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
  have hsq : (r : ℝ) ^ 2 ≤ 16 * ((r / 2 : ℕ) : ℝ) ^ 2 := by nlinarith
  nlinarith [hsq, hrpos]

/-- **ADC §5.5 gradient regularity at `β_c(4)`:** given the torus limit strictly below `β_c(4)`,
`|G(r e_i + y) - G((r+1) e_i + y)| ≤ C / r³` for all `r ≥ 2` and `y_i = 0`, with `C` independent
of `r`, `i` and `y`. -/
theorem ising4d_critical_gradient_le (hlim : IsingTorusTwoPointLimitBelow 4 (Ising.betaC 4)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (i : Fin 4) (y : Site 4), y i = 0 → ∀ r : ℕ, 2 ≤ r →
      |freePhysTwoPoint 4 (Ising.betaC 4) (axisPoint i r + y) -
          freePhysTwoPoint 4 (Ising.betaC 4) (axisPoint i (r + 1) + y)| ≤ C / (r : ℝ) ^ 3 := by
  obtain ⟨C, hC, hIR⟩ := ising4d_critical_pointwise_le
  refine ⟨32 * C, by positivity, fun i y hy r hr => ?_⟩
  have hgrad := freePhysTwoPoint_gradient_le_of_torusLimitBelow betaC_four_pos hlim i y hy hr
  have hm : r / 2 ≠ 0 := by omega
  have hG := hIR (axisPoint i (r / 2)) (axisPoint_ne_origin i hm)
  rw [supNorm_axisPoint] at hG
  have hr0 : (0 : ℝ) ≤ 2 / (r : ℝ) := by positivity
  calc _ ≤ (2 / (r : ℝ)) * freePhysTwoPoint 4 (Ising.betaC 4) (axisPoint i (r / 2)) := hgrad
    _ ≤ (2 / (r : ℝ)) * (C / ((r / 2 : ℕ) : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hG hr0
    _ = C * ((2 / (r : ℝ)) * (1 / ((r / 2 : ℕ) : ℝ) ^ 2)) := by ring
    _ ≤ C * (32 / (r : ℝ) ^ 3) := mul_le_mul_of_nonneg_left (two_div_mul_inv_half_sq_le hr) hC.le
    _ = 32 * C / (r : ℝ) ^ 3 := by ring

end Triviality
end Ising
end StatMech
