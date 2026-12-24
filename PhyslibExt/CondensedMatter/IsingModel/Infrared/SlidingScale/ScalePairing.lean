/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import PhyslibExt.CondensedMatter.IsingModel.Infrared.SlidingScale.Plancherel
import PhyslibExt.CondensedMatter.IsingModel.Triviality.Ising4DInfiniteBubbleLog

/-!
# A pairing bound summed over all scales

Let `G` be the free Ising two-point function on `ℤ^d`, `d ≥ 3`, summable, with box sums `χ_n`. Let
`b` have finite support, and let `v_s`, `s ≤ R`, be functions with the same pairing `∑ b v_s = P`
and `∑ (v_s - s² Δ v_s)² ≤ K (s + 1)`. Then (`exists_pairing_sq_mul_sum_le`)

`P² ∑_{s ≤ R} (χ_s - χ_{s-1}) / (s + 1) ≤ C K ∑ b x b y G (y - x)`,   `C = C(d)`.

This is `pairing_sq_le` at each scale, multiplied by the increment of `χ`, summed with
`exists_sum_scales_le`, and turned back into the quadratic form of `G` by `quadForm_eq_integral`.
-/

@[expose] public section

namespace StatMech.Ising.Infrared.SlidingScale

open Finset MeasureTheory Filter
open StatMech.Lattice StatMech.Ising.Triviality StatMech.Ising.Scaling

variable {d D : ℕ} {β : ℝ}

lemma increment_boxSum_nonneg (hβ : 0 ≤ β) (s : ℕ) :
    0 ≤ increment (boxSum (freePhysTwoPoint d β)) s := by
  have h0 : ∀ x, 0 ≤ freePhysTwoPoint d β x := fun x => i4b_freePhys_nonneg hβ x
  cases s with
  | zero => exact boxSum_nonneg h0 0
  | succ s => exact sub_nonneg.mpr (boxSum_mono h0 (Nat.le_succ s))

/-- **The pairing bound, summed over scales**. -/
theorem exists_pairing_sq_mul_sum_le (hD : 2 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ β, 0 ≤ β → Summable (freePhysTwoPoint (D + 1) β) → ∀ (R : ℕ)
      (S : Finset (Fin (D + 1) → ℤ)) (b : (Fin (D + 1) → ℤ) → ℝ) (v : ℕ → (Fin (D + 1) → ℤ) → ℝ)
      (P K : ℝ), 0 ≤ K → (∀ x ∉ S, b x = 0) → (∀ s ≤ R, ∀ x ∉ S, v s x = 0) →
        (∀ s ≤ R, ∀ x ∉ S, scaleOp s (v s) x = 0) → (∀ s ≤ R, ∑ x ∈ S, b x * v s x = P) →
        (∀ s ≤ R, ∑ x ∈ S, scaleOp s (v s) x ^ 2 ≤ K * ((s : ℝ) + 1)) →
        P ^ 2 * ∑ s ∈ range (R + 1),
            increment (boxSum (freePhysTwoPoint (D + 1) β)) s / ((s : ℝ) + 1) ≤
          C * K * ∑ x ∈ S, ∑ y ∈ S, b x * b y * freePhysTwoPoint (D + 1) β (y - x) := by
  obtain ⟨C, hC, h⟩ := exists_sum_scales_le hD
  refine ⟨C, hC, fun β hβ hS R S b v P K hK hb hv hu hP hKs => ?_⟩
  set w := increment (boxSum (freePhysTwoPoint (D + 1) β)) with hw
  have hw0 : ∀ s, 0 ≤ w s := increment_boxSum_nonneg hβ
  have hpos : (0 : ℝ) < (2 * Real.pi) ^ (D + 1) := by positivity
  have hcb := (continuous_trig hb).norm
  have hI : ∀ s, Integrable (fun q => ‖trig b q‖ ^ 2 * scaleMult s q ^ 2) (momCube (D + 1)) :=
    fun s => integrable_of_continuous ((hcb.pow 2).mul ((continuous_scaleMult s).pow 2))
  have h1 : ∀ s ∈ range (R + 1), (2 * Real.pi) ^ (D + 1) * (P ^ 2 * (w s / ((s : ℝ) + 1))) ≤
      K * (w s * ∫ q, ‖trig b q‖ ^ 2 * scaleMult s q ^ 2 ∂(momCube (D + 1))) := fun s hs => by
    have hsR : s ≤ R := Nat.lt_succ_iff.mp (mem_range.mp hs)
    have h2 := pairing_sq_le s hb (hv s hsR) (hu s hsR)
    rw [hP s hsR] at h2
    have hJ : 0 ≤ ∫ q, ‖trig b q‖ ^ 2 * scaleMult s q ^ 2 ∂(momCube (D + 1)) :=
      integral_nonneg fun q => by positivity
    have h3 := h2.trans (mul_le_mul_of_nonneg_left (hKs s hsR) hJ)
    have hs1 : (0 : ℝ) < (s : ℝ) + 1 := by positivity
    have h4 := mul_le_mul_of_nonneg_left h3 (div_nonneg (hw0 s) hs1.le)
    calc _ = w s / ((s : ℝ) + 1) * ((2 * Real.pi) ^ (D + 1) * P ^ 2) := by ring
      _ ≤ _ := h4
      _ = _ := by field_simp
  have h2 : ∑ s ∈ range (R + 1), w s * ∫ q, ‖trig b q‖ ^ 2 * scaleMult s q ^ 2 ∂(momCube (D + 1))
      ≤ C * ∫ q, ‖trig b q‖ ^ 2 * shat (D + 1) β q ∂(momCube (D + 1)) := by
    simp_rw [← integral_const_mul]
    rw [← integral_finsetSum _ fun s _ => (hI s).const_mul (w s)]
    refine integral_mono_ae (integrable_finsetSum _ fun s _ => (hI s).const_mul (w s))
      ((integrable_of_continuous ((hcb.pow 2).mul (continuous_shat hS))).const_mul C) ?_
    filter_upwards [ae_momCube] with q hq
    have h3 := h β hβ hS R q (fun i => (hq i).1) ⟨0, (hq 0).2⟩
    calc _ = ‖trig b q‖ ^ 2 * ∑ s ∈ range (R + 1), w s * scaleMult s q ^ 2 := by
          rw [mul_sum]; exact sum_congr rfl fun s _ => by ring
      _ ≤ ‖trig b q‖ ^ 2 * (C * shat (D + 1) β q) := by gcongr
      _ = _ := by ring
  rw [← quadForm_eq_integral hβ hS hb] at h2
  refine le_of_mul_le_mul_left ?_ hpos
  rw [mul_sum, mul_sum]
  refine (sum_le_sum h1).trans ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left h2 hK).trans_eq (by ring)

end StatMech.Ising.Infrared.SlidingScale
