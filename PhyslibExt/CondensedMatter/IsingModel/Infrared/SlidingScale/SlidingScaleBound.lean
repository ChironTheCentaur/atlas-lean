/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Infrared.SlidingScale.FourierMonotone
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.CriticalTwoPointTightness
import PhyslibExt.CondensedMatter.IsingModel.Triviality.Ising3DPointwiseIR
import PhyslibExt.CondensedMatter.IsingModel.Triviality.Ising4DInfiniteBubbleLog
import PhyslibExt.CondensedMatter.IsingModel.Triviality.IsingCriticalAxisLower
import PhyslibExt.CondensedMatter.IsingModel.Triviality.IsingGradientRegularity4D

/-!
# The sliding-scale infrared bound for the Ising model

Let `d ≥ 3`, `0 ≤ β ≤ β_c(d)`, and let `χ_n(β) = ∑_{‖x‖_∞ ≤ n} ⟨σ_0 σ_x⟩_β` for the
nearest-neighbour Ising model on `ℤ^d` with the free state. There is `C = C(d)` with

`χ_L(β) / L² ≤ C χ_ℓ(β) / ℓ²` for all `1 ≤ ℓ ≤ L`   (`sliding_scale_infrared_bound`).

This is Theorem 5.6 of M. Aizenman and H. Duminil-Copin, *Marginal triviality of the scaling limits
of critical 4D Ising and φ⁴₄ models* (arXiv:1912.07973), for the Ising single-spin measure (they
treat a larger class). Their constant has the form `C / β`; that form is
`sliding_scale_infrared_bound_div`, and it follows because `β ≤ β_c(d)`.

## Proof

By left-continuity in `β` it is enough to take `β < β_c`, where `G` is summable. Let
`Ĝ = shat d β`. For `ℓ ≥ 2 ^ (d-1)`:

1. Fejér means at scale `ℓ` give `Ĝ((1/ℓ)(1, …, 1)) ≤ (8π)^d χ_ℓ` (`shat_diag_le`).
2. `shat_axis_le` moves this to `Ĝ(a e_i) ≤ 2^(d-1) (8π)^d χ_ℓ` with `a = 2^(d-1) / ℓ`.
3. Monotonicity of `Ĝ` and of `(1 - cos (q i)) Ĝ` gives
   `Ĝ(q) ≤ C χ_ℓ (1 + 1 / (ℓ² ‖q‖_∞²))` (`shat_le`).
4. Integrating against the Fejér kernel at scale `2 L` gives `χ_L ≤ C χ_ℓ (1 + L² / ℓ²)`. The
   singularity is integrable because `‖q‖_∞^{-2} ≤ ∏ |q k|^{-2/d}` and `2 / d < 1`.

The remaining `ℓ < 2 ^ (d-1)` are finitely many and use `χ_ℓ ≥ 1`.
-/

@[expose] public section

namespace StatMech.Ising.Infrared.SlidingScale

open Finset MeasureTheory Filter Topology
open StatMech.Lattice StatMech.Ising.Triviality StatMech.Ising.Scaling

variable {d D : ℕ} {β : ℝ}

/-! ### Fejér means and box sums -/

lemma continuous_shat (hS : Summable (freePhysTwoPoint d β)) : Continuous (shat d β) := by
  refine continuous_tsum (u := fun x => |freePhysTwoPoint d β x|) (fun x => ?_) hS.abs
    fun x q => ?_
  · exact continuous_const.mul (Real.continuous_cos.comp (continuous_dotZ x))
  · rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)

lemma integrable_fejer_shat (hS : Summable (freePhysTwoPoint d β)) (M : ℕ) :
    Integrable (fun q => (∏ i, fejer M (q i)) * shat d β q) (momCube d) := by
  refine Integrable.of_bound (C := (M : ℝ) ^ d * ∑' x, |freePhysTwoPoint d β x|)
    ((continuous_prod_fejer M).mul (continuous_shat hS)).aestronglyMeasurable
    (Eventually.of_forall fun q => ?_)
  rw [norm_mul, Real.norm_of_nonneg (prod_fejer_nonneg M q)]
  refine mul_le_mul (prod_fejer_le M q) ?_ (norm_nonneg _) (by positivity)
  refine tsum_of_norm_bounded hS.abs.hasSum fun x => ?_
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)

/-- The Fejér mean at scale `ℓ` is at most the box sum `χ_ℓ`. -/
lemma tsum_tent_le (hβ : 0 ≤ β) (ℓ : ℕ) :
    ∑' x, freePhysTwoPoint d β x * ∏ i, tent ℓ (x i) ≤ boxSum (freePhysTwoPoint d β) ℓ := by
  rw [tsum_eq_sum (s := symBox d ℓ) fun x hx => ?_]
  · refine sum_le_sum fun x _ => mul_le_of_le_one_right (i4b_freePhys_nonneg hβ x) ?_
    exact prod_le_one₀ (fun i _ => tent_nonneg _ _) fun i _ => tent_le_one _ _
  · rw [mem_symBox, not_forall] at hx
    obtain ⟨i, hi⟩ := hx
    rw [prod_eq_zero (mem_univ i) (tent_eq_zero (le_of_lt (not_le.mp hi))), mul_zero]

/-- The box sum `χ_L` is at most `2 ^ d` times the Fejér mean at scale `2 L`. -/
lemma boxSum_le_tsum_tent (hβ : 0 ≤ β) (hS : Summable (freePhysTwoPoint d β)) {L : ℕ}
    (hL : 0 < L) : boxSum (freePhysTwoPoint d β) L ≤
      2 ^ d * ∑' x, freePhysTwoPoint d β x * ∏ i, tent (2 * L) (x i) := by
  have hnn : ∀ x : Fin d → ℤ, 0 ≤ freePhysTwoPoint d β x * ∏ i, tent (2 * L) (x i) := fun x =>
    mul_nonneg (i4b_freePhys_nonneg hβ x) (prod_nonneg fun i _ => tent_nonneg _ _)
  have hs : Summable fun x : Fin d → ℤ => freePhysTwoPoint d β x * ∏ i, tent (2 * L) (x i) :=
    Summable.of_nonneg_of_le hnn (fun x => mul_le_of_le_one_right (i4b_freePhys_nonneg hβ x)
      (prod_le_one₀ (fun i _ => tent_nonneg _ _) fun i _ => tent_le_one _ _)) hS
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hs.sum_le_tsum (symBox d L) fun x _ => hnn x)
    (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun x hx => ?_
  have h1 : (1 / 2 : ℝ) ^ d ≤ ∏ i, tent (2 * L) (x i) := by
    have := prod_le_prod₀ (s := (univ : Finset (Fin d))) (f := fun _ => (1 / 2 : ℝ))
      (g := fun i => tent (2 * L) (x i)) (fun _ _ => by norm_num)
      fun i _ => half_le_tent hL (mem_symBox.mp hx i)
    simpa using this
  have h2 : (2 : ℝ) ^ d * (1 / 2) ^ d = 1 := by rw [← mul_pow]; norm_num
  have h3 := i4b_freePhys_nonneg hβ x
  calc freePhysTwoPoint d β x = 2 ^ d * (freePhysTwoPoint d β x * (1 / 2) ^ d) := by
        linear_combination (-freePhysTwoPoint d β x) * h2
    _ ≤ _ := by gcongr

/-- **Step 1**: `Ĝ((1/ℓ)(1, …, 1)) ≤ (8π)^d χ_ℓ`. -/
theorem shat_diag_le (hβ : 0 ≤ β) (hd : 0 < d) (hS : Summable (freePhysTwoPoint d β)) {ℓ : ℕ}
    (hℓ : 0 < ℓ) :
    shat d β (fun _ => 1 / (ℓ : ℝ)) ≤ (8 * Real.pi) ^ d * boxSum (freePhysTwoPoint d β) ℓ := by
  have hℓ' : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hℓ1 : (1 : ℝ) / ℓ ≤ 1 := by
    rw [div_le_one hℓ']; exact_mod_cast hℓ
  have hpi := Real.pi_gt_three
  set S := shat d β (fun _ => 1 / (ℓ : ℝ)) with hSdef
  let E : Set (Fin d → ℝ) := Set.univ.pi fun _ => Set.Icc 0 (1 / (ℓ : ℝ))
  have hE : MeasurableSet E := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hμ : (momCube d).real E = (1 / (ℓ : ℝ)) ^ d := by
    have h1 : momMeasure (Set.Icc 0 (1 / (ℓ : ℝ))) = ENNReal.ofReal (1 / ℓ) := by
      unfold momMeasure
      rw [Measure.restrict_eq_self, Real.volume_Icc, sub_zero]
      exact fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [measureReal_def, momCube, Measure.pi_pi]
    simp only [h1, prod_const, card_univ, Fintype.card_fin, ENNReal.toReal_pow]
    rw [ENNReal.toReal_ofReal (by positivity)]
  have hlow : (1 / (ℓ : ℝ)) ^ d * ((ℓ / 4 : ℝ) ^ d * S) ≤
      ∫ q, (∏ i, fejer ℓ (q i)) * shat d β q ∂(momCube d) := by
    rw [← hμ, ← smul_eq_mul, ← integral_indicator_const _ hE]
    refine integral_mono ((integrable_const _).indicator hE) (integrable_fejer_shat hS ℓ)
      fun q => ?_
    by_cases hq : q ∈ E
    · simp only [Set.indicator_of_mem hq]
      have hq' : ∀ i, 0 ≤ q i ∧ q i ≤ 1 / ℓ := fun i => hq i (Set.mem_univ i)
      refine mul_le_mul ?_ ?_ (shat_nonneg hβ hd hS _) (prod_fejer_nonneg _ _)
      · have := prod_le_prod₀ (s := (univ : Finset (Fin d))) (f := fun _ => (ℓ / 4 : ℝ))
          (g := fun i => fejer ℓ (q i)) (fun _ _ => by positivity)
          fun i _ => fejer_ge hℓ (by rw [abs_of_nonneg (hq' i).1]; exact (hq' i).2)
        rwa [prod_const, card_univ, Fintype.card_fin] at this
      · exact shat_mono hβ hS fun i =>
          Real.cos_le_cos_of_nonneg_of_le_pi (hq' i).1 (by linarith) (hq' i).2
    · simp only [Set.indicator_of_notMem hq]
      exact mul_nonneg (prod_fejer_nonneg _ _) (shat_nonneg hβ hd hS _)
  have h2 := integral_fejer_mul_fourierCos hS ℓ
  have h3 := mul_le_mul_of_nonneg_left (tsum_tent_le (d := d) hβ ℓ)
    (by positivity : 0 ≤ (2 * Real.pi) ^ d)
  have h4 : (1 / (ℓ : ℝ)) ^ d * ((ℓ / 4 : ℝ) ^ d * S) = S / 4 ^ d := by
    rw [← mul_assoc, ← mul_pow, show 1 / (ℓ : ℝ) * (ℓ / 4) = 1 / 4 by field_simp, one_div,
      inv_pow, inv_mul_eq_div]
  rw [h4] at hlow
  have h5 : S / 4 ^ d ≤ (2 * Real.pi) ^ d * boxSum (freePhysTwoPoint d β) ℓ :=
    hlow.trans (h2.le.trans h3)
  rw [div_le_iff₀ (by positivity)] at h5
  refine h5.trans_eq ?_
  rw [show (8 : ℝ) * Real.pi = 2 * Real.pi * 4 by ring, mul_pow _ (4 : ℝ)]
  ring

/-! ### The Fourier bound at scale `ℓ` -/

/-- The largest coordinate is controlled by the geometric mean. -/
lemma exists_rpow_le_prod {q : Fin (D + 1) → ℝ} (h0 : ∀ i, q i ≠ 0) :
    ∃ i, (|q i| ^ 2)⁻¹ ≤ ∏ k, |q k| ^ (-(2 / ((D + 1 : ℕ) : ℝ))) := by
  obtain ⟨i, -, hi⟩ := exists_max_image univ (fun i => |q i|) univ_nonempty
  refine ⟨i, ?_⟩
  have hpos : ∀ k, 0 < |q k| := fun k => abs_pos.mpr (h0 k)
  have hD : ((D + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h1 : (|q i| ^ 2)⁻¹ = ∏ _k : Fin (D + 1), |q i| ^ (-(2 / ((D + 1 : ℕ) : ℝ))) := by
    rw [prod_const, card_univ, Fintype.card_fin, ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul
      (abs_nonneg _), neg_mul, div_mul_cancel₀ _ hD, Real.rpow_neg (abs_nonneg _), Real.rpow_two]
  rw [h1]
  refine prod_le_prod₀ (fun _ _ => (Real.rpow_pos_of_pos (hpos i) _).le) fun k _ => ?_
  exact Real.rpow_le_rpow_of_nonpos (hpos k) (hi k (mem_univ k))
    (by rw [neg_nonpos]; positivity)

/-- **Steps 2 and 3**: `Ĝ(q) ≤ C χ_ℓ (1 + C' ℓ⁻² ∏ |q k| ^ (-2/d))`. -/
theorem shat_le (hβ : 0 ≤ β) (hS : Summable (freePhysTwoPoint (D + 1) β)) {ℓ : ℕ}
    (hℓ : 2 ^ D ≤ ℓ) {q : Fin (D + 1) → ℝ} (hq : ∀ i, |q i| ≤ Real.pi) (h0 : ∀ i, q i ≠ 0) :
    shat (D + 1) β q ≤
      2 ^ D * ((8 * Real.pi) ^ (D + 1) * boxSum (freePhysTwoPoint (D + 1) β) ℓ) *
        (1 + Real.pi ^ 2 * (2 ^ D / ℓ) ^ 2 * ∏ k, |q k| ^ (-(2 / ((D + 1 : ℕ) : ℝ)))) := by
  have h2D : (0 : ℝ) < 2 ^ D := by positivity
  have hℓ' : (2 : ℝ) ^ D ≤ ℓ := by exact_mod_cast hℓ
  have hℓ0 : (0 : ℝ) < ℓ := h2D.trans_le hℓ'
  have hpi := Real.pi_gt_three
  set a : ℝ := 2 ^ D / ℓ with ha
  have ha0 : 0 < a := by positivity
  have ha1 : a ≤ 1 := (div_le_one hℓ0).mpr hℓ'
  set K := 2 ^ D * ((8 * Real.pi) ^ (D + 1) * boxSum (freePhysTwoPoint (D + 1) β) ℓ) with hK
  have hax : ∀ i, shat (D + 1) β (Pi.single i a) ≤ K := fun i => by
    refine (shat_axis_le hβ hS ha0.le (by linarith) i).trans ?_
    have : a / 2 ^ D = 1 / ℓ := by rw [ha]; field_simp
    rw [this, hK]
    exact mul_le_mul_of_nonneg_left
      (shat_diag_le hβ (Nat.succ_pos D) hS ((by positivity : 0 < 2 ^ D).trans_le hℓ)) h2D.le
  have hK0 : 0 ≤ K := (shat_nonneg hβ (Nat.succ_pos D) hS _).trans (hax 0)
  obtain ⟨i, hi⟩ := exists_rpow_le_prod h0
  set P := ∏ k, |q k| ^ (-(2 / ((D + 1 : ℕ) : ℝ))) with hP
  have hqi : 0 < |q i| := abs_pos.mpr (h0 i)
  have hP0 : 0 ≤ P := (by positivity : 0 ≤ (|q i| ^ 2)⁻¹).trans hi
  have hsingle : ∀ t : ℝ, (Pi.single i t : Fin (D + 1) → ℝ) =
      Function.update (0 : Fin (D + 1) → ℝ) i t :=
    fun t => rfl
  have h1 : shat (D + 1) β q ≤ shat (D + 1) β (Pi.single i |q i|) := by
    refine shat_mono hβ hS fun k => ?_
    by_cases hk : k = i
    · subst hk; simp
    · simp [hk, Real.cos_le_one]
  refine h1.trans ?_
  rcases le_or_gt a |q i| with hle | hlt
  · have h2 : shat (D + 1) β (Pi.single i |q i|) ≤ shat (D + 1) β (Pi.single i a) := by
      rw [hsingle, hsingle]
      exact shat_update_mono hβ hS _ i (Real.cos_le_cos_of_nonneg_of_le_pi ha0.le (hq i) hle)
    refine (h2.trans (hax i)).trans (le_mul_of_one_le_right hK0 ?_)
    have : 0 ≤ Real.pi ^ 2 * a ^ 2 * P := by positivity
    linarith
  · have h2 := shat_mul_mono hβ hS (0 : Fin (D + 1) → ℝ) i
      (Real.cos_le_cos_of_nonneg_of_le_pi hqi.le (by linarith) hlt.le)
    rw [← hsingle, ← hsingle] at h2
    have h3 : 2 / Real.pi ^ 2 * |q i| ^ 2 ≤ 1 - Real.cos |q i| := by
      have := Real.cos_le_one_sub_mul_cos_sq (x := |q i|) (by rw [abs_abs]; exact hq i)
      linarith
    have h4 : 1 - Real.cos a ≤ a ^ 2 / 2 := by
      linarith [Real.one_sub_sq_div_two_le_cos (x := a)]
    set X := shat (D + 1) β (Pi.single i |q i|) with hX
    have hX0 : 0 ≤ X := shat_nonneg hβ (Nat.succ_pos D) hS _
    have h5 : 2 / Real.pi ^ 2 * |q i| ^ 2 * X ≤ a ^ 2 / 2 * K :=
      (mul_le_mul_of_nonneg_right h3 hX0).trans (h2.trans
        (mul_le_mul h4 (hax i) (shat_nonneg hβ (Nat.succ_pos D) hS _) (by positivity)))
    have h6 : X ≤ Real.pi ^ 2 / 4 * a ^ 2 * K * (|q i| ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      have : X * |q i| ^ 2 = Real.pi ^ 2 / 2 * (2 / Real.pi ^ 2 * |q i| ^ 2 * X) := by
        field_simp
      rw [this]
      refine (mul_le_mul_of_nonneg_left h5 (by positivity)).trans_eq ?_
      ring
    have h7 : Real.pi ^ 2 / 4 * a ^ 2 * K * (|q i| ^ 2)⁻¹ ≤ Real.pi ^ 2 / 4 * a ^ 2 * K * P :=
      mul_le_mul_of_nonneg_left hi (by positivity)
    have h8 : 0 ≤ Real.pi ^ 2 * a ^ 2 * K * P := by positivity
    nlinarith

/-! ### The bound below `β_c` -/

lemma ae_momCube : ∀ᵐ q ∂(momCube d), ∀ i, |q i| ≤ Real.pi ∧ q i ≠ 0 := by
  have h : ∀ᵐ t ∂momMeasure, |t| ≤ Real.pi ∧ t ≠ 0 :=
    ae_momMeasure.and (ae_restrict_of_ae (Measure.ae_ne volume 0))
  unfold momCube
  exact eventually_all.2 fun i =>
    (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin d => momMeasure) (i := i)).eventually h

/-- **Step 4**: the bound for `ℓ ≥ 2 ^ (d-1)` whenever `G` is summable. -/
theorem exists_boxSum_le_of_summable (hD : 2 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ β, 0 ≤ β → Summable (freePhysTwoPoint (D + 1) β) →
      ∀ ℓ L : ℕ, 2 ^ D ≤ ℓ → ℓ ≤ L →
        boxSum (freePhysTwoPoint (D + 1) β) L ≤
          C * (L / ℓ : ℝ) ^ 2 * boxSum (freePhysTwoPoint (D + 1) β) ℓ := by
  set s : ℝ := 2 / ((D + 1 : ℕ) : ℝ) with hs
  have hD1 : (0 : ℝ) < ((D + 1 : ℕ) : ℝ) := by positivity
  have hs0 : 0 ≤ s := by positivity
  have hs1 : s < 1 := by
    rw [hs, div_lt_one hD1]
    exact_mod_cast (by omega : 2 < D + 1)
  obtain ⟨C0, hC0, hF0⟩ := exists_integral_fejer_rpow_le le_rfl one_pos
  obtain ⟨C1, hC1, hF1⟩ := exists_integral_fejer_rpow_le hs0 hs1
  set A : ℝ := 2 ^ (D + 1) * ((2 * Real.pi) ^ (D + 1))⁻¹ *
    (2 ^ D * (8 * Real.pi) ^ (D + 1)) with hA
  have hA0 : 0 < A := by positivity
  refine ⟨A * (C0 ^ (D + 1) + Real.pi ^ 2 * (2 ^ D) ^ 2 * (C1 ^ (D + 1) * 4)), by positivity,
    fun β hβ hS ℓ L hℓ hL => ?_⟩
  have hℓ0 : 0 < ℓ := (by positivity : 0 < 2 ^ D).trans_le hℓ
  have hL0 : 0 < L := hℓ0.trans_le hL
  have hℓ' : (0 : ℝ) < ℓ := by exact_mod_cast hℓ0
  have hL' : (ℓ : ℝ) ≤ L := by exact_mod_cast hL
  have hM : 0 < 2 * L := by omega
  set χ := boxSum (freePhysTwoPoint (D + 1) β) ℓ with hχ
  have hχ0 : 0 ≤ χ := boxSum_nonneg (fun x => i4b_freePhys_nonneg hβ x) ℓ
  set K := 2 ^ D * ((8 * Real.pi) ^ (D + 1) * χ) with hK
  have hK0 : 0 ≤ K := by positivity
  set c := Real.pi ^ 2 * (2 ^ D / (ℓ : ℝ)) ^ 2 with hc
  have hc0 : 0 ≤ c := by positivity
  -- the two Fejér integrals
  have hI0i : Integrable (fun q : Fin (D + 1) → ℝ => ∏ k, fejer (2 * L) (q k)) (momCube _) :=
    Integrable.of_bound (C := ((2 * L : ℕ) : ℝ) ^ (D + 1))
      (continuous_prod_fejer _).aestronglyMeasurable (Eventually.of_forall fun q => by
        rw [Real.norm_of_nonneg (prod_fejer_nonneg _ q)]; exact prod_fejer_le _ q)
  have hI1i : Integrable (fun q : Fin (D + 1) → ℝ =>
      ∏ k, (fejer (2 * L) (q k) * |q k| ^ (-s))) (momCube _) :=
    Integrable.fintype_prod (f := fun _ t => fejer (2 * L) t * |t| ^ (-s))
      fun _ => integrable_fejer_rpow hM hs0 hs1
  have hI0 : ∫ q : Fin (D + 1) → ℝ, ∏ k, fejer (2 * L) (q k) ∂(momCube _) ≤ C0 ^ (D + 1) := by
    rw [momCube, integral_fintype_prod_eq_prod (fun _ t => fejer (2 * L) t), prod_const,
      card_univ, Fintype.card_fin]
    refine pow_le_pow_left₀ (integral_nonneg fun t => fejer_nonneg _ _) ?_ _
    simpa using hF0 (2 * L) hM
  have hI1 : ∫ q : Fin (D + 1) → ℝ, ∏ k, (fejer (2 * L) (q k) * |q k| ^ (-s)) ∂(momCube _) ≤
      C1 ^ (D + 1) * (4 * (L : ℝ) ^ 2) := by
    rw [momCube, integral_fintype_prod_eq_prod (fun _ t => fejer (2 * L) t * |t| ^ (-s)),
      prod_const, card_univ, Fintype.card_fin]
    refine (pow_le_pow_left₀ (integral_nonneg fun t => mul_nonneg (fejer_nonneg _ _)
      (by positivity)) (hF1 (2 * L) hM) _).trans_eq ?_
    rw [mul_pow, ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (by positivity), hs,
      div_mul_cancel₀ _ hD1.ne', Real.rpow_two]
    push_cast
    ring
  -- the integral against `Ĝ`
  have hint : ∫ q, (∏ k, fejer (2 * L) (q k)) * shat (D + 1) β q ∂(momCube _) ≤
      K * (C0 ^ (D + 1) + c * (C1 ^ (D + 1) * (4 * (L : ℝ) ^ 2))) := by
    calc ∫ q, (∏ k, fejer (2 * L) (q k)) * shat (D + 1) β q ∂(momCube _)
        ≤ ∫ q : Fin (D + 1) → ℝ, K * ((∏ k, fejer (2 * L) (q k)) +
            c * ∏ k, (fejer (2 * L) (q k) * |q k| ^ (-s))) ∂(momCube _) := by
          refine integral_mono_ae (integrable_fejer_shat hS _)
            ((hI0i.add (hI1i.const_mul c)).const_mul K) ?_
          filter_upwards [ae_momCube] with q hq
          have h := mul_le_mul_of_nonneg_left
            (shat_le hβ hS hℓ (fun i => (hq i).1) fun i => (hq i).2)
            (prod_fejer_nonneg (2 * L) q)
          refine h.trans_eq ?_
          rw [prod_mul_distrib]
          ring
      _ = K * (∫ q : Fin (D + 1) → ℝ, ∏ k, fejer (2 * L) (q k) ∂(momCube _) +
            c * ∫ q : Fin (D + 1) → ℝ, ∏ k, (fejer (2 * L) (q k) * |q k| ^ (-s))
              ∂(momCube _)) := by
          rw [integral_const_mul, integral_add hI0i (hI1i.const_mul c), integral_const_mul]
      _ ≤ _ := by gcongr
  have hfej := integral_fejer_mul_fourierCos hS (2 * L)
  have h2π : (0 : ℝ) < (2 * Real.pi) ^ (D + 1) := by positivity
  have hT : ∑' x, freePhysTwoPoint (D + 1) β x * ∏ i, tent (2 * L) (x i) ≤
      ((2 * Real.pi) ^ (D + 1))⁻¹ *
        (K * (C0 ^ (D + 1) + c * (C1 ^ (D + 1) * (4 * (L : ℝ) ^ 2)))) := by
    rw [le_inv_mul_iff₀ h2π, ← hfej]
    exact hint
  have hratio : 1 ≤ (L / ℓ : ℝ) ^ 2 := one_le_pow₀ ((one_le_div hℓ').mpr hL')
  refine (boxSum_le_tsum_tent hβ hS hL0).trans
    ((mul_le_mul_of_nonneg_left hT (by positivity)).trans ?_)
  have hc' : c * (C1 ^ (D + 1) * (4 * (L : ℝ) ^ 2)) =
      Real.pi ^ 2 * (2 ^ D) ^ 2 * (C1 ^ (D + 1) * 4) * (L / ℓ : ℝ) ^ 2 := by
    rw [hc]; field_simp
  have hC0' : C0 ^ (D + 1) ≤ C0 ^ (D + 1) * (L / ℓ : ℝ) ^ 2 :=
    le_mul_of_one_le_right (by positivity) hratio
  calc 2 ^ (D + 1) * (((2 * Real.pi) ^ (D + 1))⁻¹ *
        (K * (C0 ^ (D + 1) + c * (C1 ^ (D + 1) * (4 * (L : ℝ) ^ 2)))))
      = A * χ * (C0 ^ (D + 1) + c * (C1 ^ (D + 1) * (4 * (L : ℝ) ^ 2))) := by
        rw [hK, hA]; ring
    _ ≤ A * χ * (C0 ^ (D + 1) * (L / ℓ : ℝ) ^ 2 +
          Real.pi ^ 2 * (2 ^ D) ^ 2 * (C1 ^ (D + 1) * 4) * (L / ℓ : ℝ) ^ 2) := by
        rw [hc']; gcongr
    _ = _ := by ring

lemma one_le_boxSum (hβ : 0 ≤ β) (n : ℕ) : 1 ≤ boxSum (freePhysTwoPoint d β) n := by
  have h0 : (0 : Fin d → ℤ) ∈ symBox d n := by simp [mem_symBox]
  have h1 : freePhysTwoPoint d β 0 = 1 := by
    have : (0 : Fin d → ℤ) = Percolation.origin d := rfl
    simp [freePhysTwoPoint, this]
  rw [← h1]
  exact single_le_sum (f := freePhysTwoPoint d β) (fun x _ => i4b_freePhys_nonneg hβ x) h0

lemma boxSum_le_card (hβ : 0 ≤ β) (n : ℕ) :
    boxSum (freePhysTwoPoint d β) n ≤ (symBox d n).card := by
  refine (sum_le_sum fun x _ => freePhysTwoPoint_le_one hβ x).trans_eq ?_
  rw [sum_const, nsmul_eq_mul, mul_one]

/-- The bound for every `ℓ ≥ 1` whenever `G` is summable. -/
theorem exists_boxSum_le_of_summable' (hD : 2 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ β, 0 ≤ β → Summable (freePhysTwoPoint (D + 1) β) →
      ∀ ℓ L : ℕ, 1 ≤ ℓ → ℓ ≤ L →
        boxSum (freePhysTwoPoint (D + 1) β) L ≤
          C * (L / ℓ : ℝ) ^ 2 * boxSum (freePhysTwoPoint (D + 1) β) ℓ := by
  obtain ⟨C, hC, h⟩ := exists_boxSum_le_of_summable hD
  set B : ℝ := ((symBox (D + 1) (2 ^ D)).card : ℝ) with hB
  have hB0 : 0 ≤ B := by positivity
  refine ⟨C + C * B + B, by positivity, fun β hβ hS ℓ L hℓ hL => ?_⟩
  have hℓ' : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hL' : (ℓ : ℝ) ≤ L := by exact_mod_cast hL
  have hratio : 1 ≤ (L / ℓ : ℝ) ^ 2 :=
    one_le_pow₀ ((one_le_div (by linarith)).mpr hL')
  set χ := boxSum (freePhysTwoPoint (D + 1) β) ℓ with hχ
  have hχ1 : 1 ≤ χ := one_le_boxSum hβ ℓ
  set r : ℝ := (L / ℓ : ℝ) ^ 2 with hr
  have hCB : 0 ≤ C * B := by positivity
  have hrχ : 1 ≤ r * χ := one_le_mul_of_one_le_of_one_le hratio hχ1
  have hcard := boxSum_le_card (d := D + 1) hβ (2 ^ D)
  rcases le_or_gt (2 ^ D) ℓ with hl | hl
  · refine (h β hβ hS ℓ L hl hL).trans ?_
    nlinarith
  · rcases le_or_gt (2 ^ D) L with hl2 | hl2
    · have h1 := h β hβ hS (2 ^ D) L le_rfl hl2
      have h2 : (L / ((2 ^ D : ℕ) : ℝ)) ^ 2 ≤ r := by
        refine pow_le_pow_left₀ (by positivity) ?_ 2
        exact div_le_div_of_nonneg_left (by linarith) (by linarith) (by exact_mod_cast hl.le)
      have h3 : C * (L / ((2 ^ D : ℕ) : ℝ)) ^ 2 * boxSum (freePhysTwoPoint (D + 1) β) (2 ^ D) ≤
          C * r * B :=
        mul_le_mul (mul_le_mul_of_nonneg_left h2 hC.le) hcard
          (zero_le_one.trans (one_le_boxSum hβ _)) (by positivity)
      have h4 : C * r * B ≤ C * B * (r * χ) := by
        have : 0 ≤ C * B * r := by positivity
        nlinarith
      nlinarith
    · have h1 := boxSum_mono (fun x => i4b_freePhys_nonneg (d := D + 1) hβ x) hl2.le
      nlinarith

/-! ### The theorem -/

/-- **Sliding-scale infrared bound** (Aizenman–Duminil-Copin, Theorem 5.6, Ising case). For `d ≥ 3`
there is `C = C(d)` such that for every `0 ≤ β ≤ β_c(d)` and all `1 ≤ ℓ ≤ L`,
`χ_L(β) / L² ≤ C χ_ℓ(β) / ℓ²`, where `χ_n(β) = ∑_{‖x‖_∞ ≤ n} ⟨σ_0 σ_x⟩_β`. -/
theorem sliding_scale_infrared_bound (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ β, 0 ≤ β → β ≤ Ising.betaC d → ∀ ℓ L : ℕ, 1 ≤ ℓ → ℓ ≤ L →
      boxSum (freePhysTwoPoint d β) L / (L : ℝ) ^ 2 ≤
        C * (boxSum (freePhysTwoPoint d β) ℓ / (ℓ : ℝ) ^ 2) := by
  obtain ⟨D, rfl⟩ : ∃ D, d = D + 1 := ⟨d - 1, by omega⟩
  obtain ⟨C, hC, h⟩ := exists_boxSum_le_of_summable' (D := D) (by omega)
  refine ⟨C, hC, fun β hβ hβc ℓ L hℓ hL => ?_⟩
  have hℓ' : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hL' : (0 : ℝ) < L := by exact_mod_cast (hℓ.trans hL)
  have key : boxSum (freePhysTwoPoint (D + 1) β) L ≤
      C * (L / ℓ : ℝ) ^ 2 * boxSum (freePhysTwoPoint (D + 1) β) ℓ := by
    rcases hβc.lt_or_eq with hlt | rfl
    · exact h β hβ (isingSusc_summable_subcritical (by omega) hβ hlt).1 ℓ L hℓ hL
    · have hpos : 0 < Ising.betaC (D + 1) := ising_betaC_pos (by omega)
      have hlim : ∀ n, Tendsto (fun m : ℕ => boxSum (freePhysTwoPoint (D + 1)
          (Ising.betaC (D + 1) - 1 / (m + 1 : ℝ))) n) atTop
          (𝓝 (boxSum (freePhysTwoPoint (D + 1) (Ising.betaC (D + 1))) n)) := fun n =>
        tendsto_finsetSum _ fun x _ => freePhysTwoPoint_tendsto_fromBelow hpos x
      refine le_of_tendsto_of_tendsto (hlim L) ((hlim ℓ).const_mul _) ?_
      filter_upwards [eventually_sub_inv_nonneg hpos] with m hm
      exact h _ hm (isingSusc_summable_subcritical (by omega) hm (sub_inv_lt _ m)).1 ℓ L hℓ hL
  rw [div_le_iff₀ (by positivity)]
  refine key.trans_eq ?_
  field_simp

/-- The bound in the form stated by Aizenman and Duminil-Copin, with constant `C / β`. -/
theorem sliding_scale_infrared_bound_div (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ β, 0 < β → β ≤ Ising.betaC d → ∀ ℓ L : ℕ, 1 ≤ ℓ → ℓ ≤ L →
      boxSum (freePhysTwoPoint d β) L / (L : ℝ) ^ 2 ≤
        C / β * (boxSum (freePhysTwoPoint d β) ℓ / (ℓ : ℝ) ^ 2) := by
  obtain ⟨C, hC, h⟩ := sliding_scale_infrared_bound hd
  have hpos : 0 < Ising.betaC d := ising_betaC_pos (by omega)
  refine ⟨C * Ising.betaC d, by positivity, fun β hβ hβc ℓ L hℓ hL => ?_⟩
  refine (h β hβ.le hβc ℓ L hℓ hL).trans (mul_le_mul_of_nonneg_right ?_ ?_)
  · rw [mul_div_assoc]
    exact le_mul_of_one_le_right hC.le ((one_le_div hβ).mpr hβc)
  · exact div_nonneg (boxSum_nonneg (fun x => i4b_freePhys_nonneg hβ.le x) ℓ) (by positivity)

/-- The bound at the critical point. -/
theorem sliding_scale_infrared_bound_critical (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ ℓ L : ℕ, 1 ≤ ℓ → ℓ ≤ L →
      boxSum (critG d) L / (L : ℝ) ^ 2 ≤ C * (boxSum (critG d) ℓ / (ℓ : ℝ) ^ 2) := by
  obtain ⟨C, hC, h⟩ := sliding_scale_infrared_bound hd
  exact ⟨C, hC, h _ (ising_betaC_pos (by omega)).le le_rfl⟩

end StatMech.Ising.Infrared.SlidingScale
