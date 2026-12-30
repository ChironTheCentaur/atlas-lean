/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.ContinuumTransferExtract

/-!
# Scales with Mass away from the Origin for the Critical Ising Field

A scale `n` is *spread* if `χ_{4n} ≥ 2 χ_n` for the critical box sums `χ_n = ∑_{‖x‖_∞ ≤ n} G x`:
the annulus `n < ‖x‖_∞ ≤ 4n` then carries at least the mass of the box of radius `n`. This is a
form of the regular scales of Aizenman and Duminil-Copin (Ann. of Math. 194 (2021), Section 5).

* `exists_spreadScale`: spread scales are unbounded, since `χ_R` grows at least linearly
  (`critical_boxSum_ge`), while `χ_{4n} < 2 χ_n` at all large `n` would give `χ_R = O(√R)`.
* `exists_subseq_ising_moments_tendsto_comp`: the moment extraction of rung T2 can be run inside any
  strictly increasing sequence of scales.
* `exists_subseq_ising_moments_tendsto_spread`: the moment extraction of rung T2 can be run inside
  the spread scales. The limit moments along such a subsequence do not vanish on tests with
  separated supports (`Scaling.SeparatedMoment`).

It is not shown here that every large scale is spread.
-/

@[expose] public section

namespace StatMech.Ising.Scaling.Transfer

open MeasureTheory Filter Topology Finset
open StatMech.Lattice StatMech.Ising StatMech.Ising.Triviality StatMech.Ising.Criticality
open StatMech.Ising.Scaling StatMech.Ising.Scaling.LatticeReflection

variable {d : ℕ}

/-- The scale `n` is spread: `2 χ_n ≤ χ_{4n}` for the critical box sums. -/
def SpreadScale (d n : ℕ) : Prop := 2 * boxSum (critG d) n ≤ boxSum (critG d) (4 * n)

/-- **Spread scales are unbounded.** -/
theorem exists_spreadScale (hd : 2 ≤ d) (N : ℕ) : ∃ n, N < n ∧ SpreadScale d n := by
  by_contra! hcon
  set c : ℝ := 1 / ((2 * d : ℝ) * Real.tanh (Ising.betaC d))
  have hc : 0 < c := critical_shell_const_pos hd
  have hup : ∀ k : ℕ, boxSum (critG d) (4 ^ k * (N + 1)) ≤ 2 ^ k * boxSum (critG d) (N + 1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hlt : N < 4 ^ k * (N + 1) :=
        lt_of_lt_of_le (Nat.lt_succ_self N) (Nat.le_mul_of_pos_left _ (by positivity))
      have h := hcon _ hlt
      unfold SpreadScale at h
      rw [not_le, ← mul_assoc, ← pow_succ'] at h
      rw [pow_succ' (2 : ℝ)]
      linarith
  have hlow : ∀ k : ℕ, (2 : ℝ) ^ k * c ≤ boxSum (critG d) (N + 1) := by
    intro k
    have h1 := (critical_boxSum_ge hd (4 ^ k * (N + 1))).trans (hup k)
    have h2 : (4 : ℝ) ^ k * c ≤ 2 ^ k * boxSum (critG d) (N + 1) := by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ hc.le) h1
      push_cast
      have : (0 : ℝ) < 4 ^ k := by positivity
      nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    have e : (4 : ℝ) ^ k = 2 ^ k * 2 ^ k := by rw [← mul_pow]; norm_num
    rw [e, mul_assoc] at h2
    exact le_of_mul_le_mul_left h2 (by positivity)
  obtain ⟨k, hk⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ))).atTop_mul_const
    hc).eventually_gt_atTop (boxSum (critG d) (N + 1)) |>.exists
  exact absurd (hlow k) (not_le.mpr hk)

/-- **Moment limits inside any sequence of scales.** As `exists_subseq_ising_moments_tendsto`, run
inside a given strictly increasing sequence `ψ`. -/
theorem exists_subseq_ising_moments_tendsto_comp (hd : 2 < d) {ψ : ℕ → ℕ} (hψ : StrictMono ψ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k (A : Fin k → ℕ) (f : Fin k → (Fin d → ℝ) → ℝ),
      (∀ i, Continuous (f i)) → (∀ i, 1 ≤ A i) →
      ∃ L, Tendsto (fun n => ∫ ω, ∏ i, latticeField d (A i) (ψ (φ n)) (f i) ω ∂(critFree d))
        atTop (𝓝 L) := by
  have h2 : ∀ n, ψ (n + 2) - 2 + 2 = ψ (n + 2) := fun n =>
    Nat.sub_add_cancel ((Nat.le_add_left 2 n).trans (hψ.id_le (n + 2)))
  have hY : GoodFamily (fun n T ω => testField d (ψ (n + 2) - 2 + 2) T ω) (critFree d) :=
    { meas := fun n x => (goodFamily_testField hd).meas (ψ (n + 2) - 2) x
      bdd := fun n x => (goodFamily_testField hd).bdd (ψ (n + 2) - 2) x
      mom := fun m x => by
        obtain ⟨B, hB⟩ := (goodFamily_testField hd).mom m x
        exact ⟨B, hB.mono fun _ h n => h (ψ (n + 2) - 2)⟩
      cont := fun m hm x ε hε =>
        ((goodFamily_testField hd).cont m hm x ε hε).mono fun _ h n => h (ψ (n + 2) - 2) }
  obtain ⟨φ, hφ, hconv⟩ := exists_subseq_mixedMoment_tendsto hY
  refine ⟨fun n => φ n + 2, fun a b hab => by simpa using hφ hab, fun k A f hf hA => ?_⟩
  obtain ⟨L, hL⟩ := hconv k fun i => (A i, restrictTest (A i) (hf i))
  refine ⟨L, hL.congr fun n => ?_⟩
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← h2 (φ n)]
  exact testField_restrictTest (A i) (ψ (φ n + 2) - 2 + 2) (hA i) (by omega) (hf i) ω

/-- **Moment limits along spread scales.** As `exists_subseq_ising_moments_tendsto`, with every
scale of the subsequence spread. -/
theorem exists_subseq_ising_moments_tendsto_spread (hd : 2 < d) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ n, SpreadScale d (φ n)) ∧
      ∀ k (A : Fin k → ℕ) (f : Fin k → (Fin d → ℝ) → ℝ),
      (∀ i, Continuous (f i)) → (∀ i, 1 ≤ A i) →
      ∃ L, Tendsto (fun n => ∫ ω, ∏ i, latticeField d (A i) (φ n) (f i) ω ∂(critFree d))
        atTop (𝓝 L) := by
  obtain ⟨ψ, hψ, hs⟩ := Filter.extraction_of_frequently_atTop
    (Filter.frequently_atTop'.mpr fun N => exists_spreadScale (d := d) (by omega) N)
  obtain ⟨φ, hφ, hconv⟩ := exists_subseq_ising_moments_tendsto_comp hd hψ
  exact ⟨fun n => ψ (φ n), hψ.comp hφ, fun n => hs (φ n), hconv⟩

end StatMech.Ising.Scaling.Transfer
