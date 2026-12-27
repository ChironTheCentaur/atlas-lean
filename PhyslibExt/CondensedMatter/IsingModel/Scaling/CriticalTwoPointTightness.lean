/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.PosDefBlockBound
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.FreeFKMixingAndNoPercolation
public import PhyslibExt.CondensedMatter.IsingModel.Triviality.IsingCriticalAxisLower
public import PhyslibExt.CondensedMatter.IsingModel.Triviality.Ising3DIRBounds

/-!
# Tightness Input for the Critical Two-Point Scaling Measures on `ℤ^d`

Let `G = freePhysTwoPoint d β_c(d)` be the critical free-boundary two-point function of the
nearest-neighbour Ising model on `ℤ^d`, `d ≥ 3`, and `χ_R = ∑_{‖x‖_∞ ≤ R} G x`. Qiu's scaling
measures are `μ_R = χ_R⁻¹ ∑_x G x δ_{x / R}`. This file proves, with no hypothesis:

* `criticalTwoPoint_eq_integral`: `G (x - y) = ⟨σ_x σ_y⟩_{β_c}` for all sites (translation
  invariance of the critical free state).
* `criticalTwoPoint_isPosDefKernel`, `criticalTwoPoint_even`: `G` is an even positive-definite
  kernel, since `∑ c_x c_y G (x - y) = ⟨(∑ c_x σ_x)²⟩ ≥ 0`.
* `critical_block_sum_le`: the block bound `∑_{‖x - b‖_∞ ≤ k} G x ≤ 2^d χ_{2k}`.
* `critical_boxMass_le`: the uniform local mass bound `μ_R([-L, L]^d) = χ_{L R} / χ_R ≤ (4 L + 2)^d`
  for all `R ≥ 2` and `L`.
* `critical_boxSum_ge`: `χ_R ≥ (R + 1) / (2 d tanh β_c)`, so `χ_R → ∞`
  (`critical_boxSum_tendsto_atTop`) and the atom of `μ_R` at the lattice origin,
  `μ_R({0}) = 1 / χ_R`, tends to `0` (`critical_originMass_tendsto_zero`).

The first two bullets after the block bound are the tightness input of Qiu's Proposition 3.1:
every sequence of scales has a vaguely convergent subsequence of `μ_R`. Vague compactness
itself, and the rotational invariance of the limits, are not proved here.

## References

- Z. Qiu, *Universal rotational invariance of two-point functions in cubic lattice models:
  Ising, Potts and O(N)*, arXiv:2611.35889 (2026), Lemma 2.5 and Proposition 3.1.
-/

@[expose] public section

namespace StatMech.Ising.Scaling

open Finset MeasureTheory Filter Topology
open StatMech.Lattice StatMech.Percolation StatMech.Ising StatMech.Ising.Infrared
open StatMech.Ising.Triviality StatMech.Ising.Criticality

variable {d : ℕ}

/-- The critical two-point kernel `G(x) = ⟨σ_0 σ_x⟩_{β_c(d)}` (with `G(0) = 1`). -/
noncomputable abbrev critG (d : ℕ) : (Fin d → ℤ) → ℝ := freePhysTwoPoint d (Ising.betaC d)

lemma symBox_eq_boxFinset (d n : ℕ) : symBox d n = boxFinset d n := by
  ext x
  rw [mem_symBox, mem_boxFinset, mem_box]
  refine forall_congr' fun i => ?_
  rw [Int.abs_eq_natAbs]
  exact_mod_cast Iff.rfl

lemma spin_mul_self (ω : ConfigSpace (Site d)) (x : Site d) : spin ω x * spin ω x = 1 := by
  unfold spin; split_ifs <;> norm_num

/-- `G (x - y) = ⟨σ_x σ_y⟩_{β_c}`, by translation invariance of the critical free state. -/
theorem criticalTwoPoint_eq_integral (hd : 2 < d) (x y : Site d) :
    critG d (x - y) = ∫ ω, spin ω x * spin ω y
      ∂(freeState d (Ising.betaC d) 0 : Measure (ConfigSpace (Site d))) := by
  classical
  by_cases hxy : x = y
  · subst hxy
    simp only [spin_mul_self, integral_const, smul_eq_mul, mul_one, probReal_univ]
    change freePhysTwoPoint d (Ising.betaC d) (x - x) = 1
    rw [sub_self]
    unfold freePhysTwoPoint
    rw [ite_eq_left_iff]
    exact fun h => absurd rfl h
  · have hne : x - y ≠ Percolation.origin d := by
      intro h; apply hxy
      have : x - y = 0 := h
      exact sub_eq_zero.mp this
    simp only [critG, freePhysTwoPoint, hne, ite_false, freeTwoPoint]
    set g : Multiplicative (Site d) := Multiplicative.ofAdd y with hg
    have hsh := freeState_spinProd_shift_eq_at_betaC hd g {y, x}
    have hpt : ∀ ω : ConfigSpace (Site d),
        spinProd ({y, x} : Finset (Site d)) (StatMech.ConfigSpace.shift g ω) =
          spinProd ({Percolation.origin d, x - y} : Finset (Site d)) ω := by
      intro ω
      have hyx : y ≠ x := Ne.symm hxy
      have h0 : Percolation.origin d ≠ x - y := Ne.symm hne
      rw [spinProd, spinProd, prod_pair hyx, prod_pair h0]
      change spin ω (g⁻¹ • y) * spin ω (g⁻¹ • x) = _
      have e1 : g⁻¹ • y = Percolation.origin d := by
        change -y + y = Percolation.origin d
        rw [neg_add_cancel]; rfl
      have e2 : g⁻¹ • x = x - y := by
        change -y + x = x - y
        abel
      rw [e1, e2]
    simp_rw [hpt] at hsh
    rw [hsh]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [spinProd]
    rw [prod_pair (Ne.symm hxy), mul_comm]

/-- The critical two-point kernel is even. -/
theorem criticalTwoPoint_even (hd : 2 < d) (x : Site d) : critG d (-x) = critG d x := by
  have h1 := criticalTwoPoint_eq_integral hd 0 x
  have h2 := criticalTwoPoint_eq_integral hd x 0
  rw [zero_sub] at h1
  rw [sub_zero] at h2
  rw [h1, h2]
  simp only [mul_comm]

/-- The critical two-point kernel is positive definite: `∑ c_x c_y G(x - y) = ⟨(∑ c_x σ_x)²⟩`. -/
theorem criticalTwoPoint_isPosDefKernel (hd : 2 < d) : IsPosDefKernel (critG d) := by
  intro s c
  set μ := (freeState d (Ising.betaC d) 0 : Measure (ConfigSpace (Site d))) with hμ
  have hint : ∀ x y : Site d, Integrable (fun ω => c x * c y * (spin ω x * spin ω y)) μ := by
    intro x y
    refine Integrable.const_mul ?_ _
    refine Integrable.mono' (g := fun _ => (1 : ℝ)) (integrable_const 1)
      ((measurable_spin x).mul (measurable_spin y)).aestronglyMeasurable ?_
    filter_upwards with ω
    rw [norm_mul]
    have hx1 : ‖spin ω x‖ ≤ 1 := by simpa using abs_spin_le_one ω x
    have hy1 : ‖spin ω y‖ ≤ 1 := by simpa using abs_spin_le_one ω y
    calc ‖spin ω x‖ * ‖spin ω y‖ ≤ 1 * 1 := mul_le_mul hx1 hy1 (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hrw : ∑ x ∈ s, ∑ y ∈ s, c x * c y * critG d (x - y) =
      ∫ ω, (∑ x ∈ s, c x * spin ω x) ^ 2 ∂μ := by
    simp_rw [criticalTwoPoint_eq_integral hd, ← integral_const_mul]
    rw [← hμ]
    have hin : ∀ x, ∑ y ∈ s, ∫ ω, c x * c y * (spin ω x * spin ω y) ∂μ =
        ∫ ω, ∑ y ∈ s, c x * c y * (spin ω x * spin ω y) ∂μ :=
      fun x => (integral_finsetSum _ fun y _ => hint x y).symm
    simp_rw [hin]
    rw [← integral_finsetSum _ (fun x _ => integrable_finsetSum _ fun y _ => hint x y)]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [sq, sum_mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  rw [hrw]
  exact integral_nonneg fun ω => sq_nonneg _

lemma critG_nonneg (hd : 2 ≤ d) (x : Site d) : 0 ≤ critG d x :=
  freePhysTwoPoint_nonneg (ising_betaC_pos hd).le x

/-- **Block bound at criticality.** `∑_{‖x - b‖_∞ ≤ k} G x ≤ 2^d χ_{2k}` for every `b`, `k ≥ 1`. -/
theorem critical_block_sum_le (hd : 2 < d) {k : ℕ} (hk : 1 ≤ k) (b : Site d) :
    ∑ z ∈ symBox d k, critG d (b + z) ≤ 2 ^ d * boxSum (critG d) (2 * k) :=
  block_sum_le (critG_nonneg (by omega)) (criticalTwoPoint_even hd)
    (criticalTwoPoint_isPosDefKernel hd) hk b

/-- Each `ℓ∞`-shell carries critical two-point mass at least `1 / (2 d tanh β_c)`. -/
lemma critical_shell_sum_ge (hd : 2 ≤ d) (r : ℕ) :
    1 / ((2 * d : ℝ) * Real.tanh (Ising.betaC d)) ≤ ∑ x ∈ boxShell d r, critG d x :=
  (critical_ising_shell_sum_ge hd r).trans (sum_le_sum fun x _ =>
    corrOriginInner_boxFinset_le_freePhysTwoPoint (ising_betaC_pos hd).le r x)

/-- **Linear growth of the critical box sum.** `χ_R ≥ (R + 1) / (2 d tanh β_c)`. -/
theorem critical_boxSum_ge (hd : 2 ≤ d) (R : ℕ) :
    ((R : ℝ) + 1) * (1 / ((2 * d : ℝ) * Real.tanh (Ising.betaC d))) ≤ boxSum (critG d) R := by
  classical
  have hdisj : Set.PairwiseDisjoint (↑(range (R + 1)) : Set ℕ) (boxShell d) :=
    fun r₁ _ r₂ _ hne => boxShell_disjoint hne
  have hsub : (range (R + 1)).biUnion (boxShell d) ⊆ symBox d R := by
    intro x hx
    obtain ⟨r, hr, hxr⟩ := mem_biUnion.mp hx
    rw [symBox_eq_boxFinset]
    exact boxFinset_mono (by simpa [Nat.lt_succ_iff] using hr) (boxShell_subset_boxFinset d r hxr)
  calc ((R : ℝ) + 1) * (1 / ((2 * d : ℝ) * Real.tanh (Ising.betaC d)))
      = ∑ _r ∈ range (R + 1), 1 / ((2 * d : ℝ) * Real.tanh (Ising.betaC d)) := by
        rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
    _ ≤ ∑ r ∈ range (R + 1), ∑ x ∈ boxShell d r, critG d x :=
        sum_le_sum fun r _ => critical_shell_sum_ge hd r
    _ = ∑ x ∈ (range (R + 1)).biUnion (boxShell d), critG d x := (sum_biUnion hdisj).symm
    _ ≤ boxSum (critG d) R :=
        sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => critG_nonneg hd x

lemma critical_shell_const_pos (hd : 2 ≤ d) :
    0 < 1 / ((2 * d : ℝ) * Real.tanh (Ising.betaC d)) := by
  have : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have := tanh_ising_betaC_pos hd
  positivity

/-- `χ_R → ∞` at criticality. -/
theorem critical_boxSum_tendsto_atTop (hd : 2 ≤ d) :
    Tendsto (fun R : ℕ => boxSum (critG d) R) atTop atTop := by
  have hc := critical_shell_const_pos hd
  refine tendsto_atTop_mono (critical_boxSum_ge hd) ?_
  refine Tendsto.atTop_mul_const hc ?_
  exact tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop

lemma critical_boxSum_pos (hd : 2 ≤ d) (R : ℕ) : 0 < boxSum (critG d) R := by
  have hc := critical_shell_const_pos hd
  exact lt_of_lt_of_le (by positivity) (critical_boxSum_ge hd R)

/-- **Uniform local mass bound at criticality.** For the critical scaling measures
`μ_R = χ_R⁻¹ ∑_x G x δ_{x/R}`, the box `[-L, L]^d` has mass `χ_{L R} / χ_R ≤ (4 L + 2)^d`,
for every `R ≥ 2` and every `L`. -/
theorem critical_boxMass_le (hd : 2 < d) {R : ℕ} (hR : 2 ≤ R) (L : ℕ) :
    boxSum (critG d) (L * R) / boxSum (critG d) R ≤ ((4 * L + 2 : ℕ) : ℝ) ^ d :=
  boxMass_le (critG_nonneg (by omega)) (criticalTwoPoint_even hd)
    (criticalTwoPoint_isPosDefKernel hd) hR (critical_boxSum_pos (by omega) R) L

/-- The mass of `μ_R` at the lattice origin, `G 0 / χ_R = 1 / χ_R`, tends to `0`. -/
theorem critical_originMass_tendsto_zero (hd : 2 ≤ d) :
    Tendsto (fun R : ℕ => critG d 0 / boxSum (critG d) R) atTop (𝓝 0) := by
  have h0 : critG d 0 = 1 := by
    unfold critG freePhysTwoPoint
    rw [ite_eq_left_iff]
    exact fun h => absurd rfl h
  simp only [h0, one_div]
  exact (critical_boxSum_tendsto_atTop hd).inv_tendsto_atTop

end StatMech.Ising.Scaling
