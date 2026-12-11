/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib
public import MathlibExt.GameTheory.MFGUniqueness.Semigroup
public import MathlibExt.GameTheory.MFGUniqueness.ParamIntegral

/-!
# The backward Duhamel term: spatial `C²` regularity (rung V2b)

For a source `h(y, s)` that is continuous in `y`, jointly measurable, bounded by `M` and
`L`-Lipschitz in `y` (`DuhamelSource h M L`), the backward Duhamel term
`duhamel h T x t = ∫_{(t, T]} P_{s-t} h(·, s)(x) ds` (`Pᵣ = initTerm · · r`) satisfies:

* `abs_initTerm_le`: `|Pᵣ f| ≤ M` for `|f| ≤ M`;
* `integrableOn_inv_sqrt_sub`: `1/√(2(s - t))` is integrable on `(t, T]`;
* `DuhamelSource.aestronglyMeasurable_integrand`: the integrand is measurable in `s` (product
  form of `Pᵣ` + `StronglyMeasurable.integral_prod_right`);
* `DuhamelSource.duhamel_contDiff_two`: **`x ↦ duhamel h T x t` is `C²`**, first and second
  partials under the integral (domination `M`, `M/√(2(s-t))`, `L/√(2(s-t))` from
  `Semigroup.lean`, then `contDiff_two_integral_param`);
* `DuhamelSource.duhamel_laplacian`: `Δ duhamel = ∫ Δ P_{s-t} h(s) ds`;
* `DuhamelSource.abs_duhamel_le`: `|duhamel| ≤ M (T - t)`.

Still open for rung V2 (next session): the time derivative
`∂ₜ duhamel = -h(·, t) - Δ duhamel` and joint continuity up to `t = T`.
-/

@[expose] public section

open Real Set Filter Topology Metric MeasureTheory
open scoped ContDiff
open MathlibExt.Probability.FokkerPlanck

namespace MathlibExt.GameTheory.MFGUniqueness


variable {d : ℕ}

/-- Sup bound for the heat semigroup: `|Pₜ f| ≤ M` for measurable `|f| ≤ M`. -/
theorem abs_initTerm_le {f : (Fin d → ℝ) → ℝ} (hf : AEStronglyMeasurable f) {M : ℝ}
    (hM : ∀ y, |f y| ≤ M) {t : ℝ} (ht : 0 < t) (x : Fin d → ℝ) : |initTerm f x t| ≤ M := by
  rw [initTerm_eq_integral_heatD _ ht]
  calc |∫ y, f y * heatD (x - y) t| ≤ ∫ y, |f y * heatD (x - y) t| := abs_integral_le_integral_abs
    _ ≤ ∫ y, M * heatD (x - y) t := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
          ((integrable_heatD ht x).const_mul M) (ae_of_all _ fun y => ?_)
        simp only
        rw [abs_mul, abs_of_nonneg (heatD_nonneg' ht _)]
        exact mul_le_mul_of_nonneg_right (hM y) (heatD_nonneg' ht _)
    _ = M := by
        rw [integral_const_mul]
        have := integral_sub_left_eq_self (fun v : Fin d → ℝ => heatD v t)
          (volume : Measure (Fin d → ℝ)) x
        rw [this, integral_heatD ht, mul_one]

/-- `s ↦ 1/√(2(s - t))` is integrable on `(t, T]`. -/
theorem integrableOn_inv_sqrt_sub (t T : ℝ) :
    IntegrableOn (fun s => 1 / √(2 * (s - t))) (Ioc t T) := by
  rcases le_or_gt t T with htT | htT
  · have h1 : IntervalIntegrable (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) volume 0 (T - t) :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have h2 := h1.comp_sub_right t
    simp only [zero_add, sub_add_cancel] at h2
    have h3 := ((intervalIntegrable_iff_integrableOn_Ioc_of_le htT).1 h2).const_mul (√2)⁻¹
    refine IntegrableOn.congr_fun h3 (fun s hs => ?_) measurableSet_Ioc
    have hst : 0 < s - t := sub_pos.2 hs.1
    rw [Real.sqrt_mul (by norm_num), Real.rpow_neg hst.le, ← Real.sqrt_eq_rpow, one_div,
      mul_inv]
  · simp [Ioc_eq_empty_of_le htT.le]

/-- Hypotheses on a Duhamel source `h(y, s)`: continuous in `y`, jointly measurable, bounded by
`M`, `L`-Lipschitz in `y` (sup norm), for every `s`. -/
structure DuhamelSource (h : (Fin d → ℝ) → ℝ → ℝ) (M L : ℝ) : Prop where
  cont : ∀ s, Continuous fun y => h y s
  meas : Measurable fun q : (Fin d → ℝ) × ℝ => h q.1 q.2
  bdd : ∀ y s, |h y s| ≤ M
  lip_nonneg : 0 ≤ L
  lip : ∀ y y' s, |h y s - h y' s| ≤ L * ‖y - y'‖

/-- The backward Duhamel term `∫_{(t, T]} P_{s-t} h(·, s)(x) ds`. -/
noncomputable def duhamel (h : (Fin d → ℝ) → ℝ → ℝ) (T : ℝ) (x : Fin d → ℝ) (t : ℝ) : ℝ :=
  ∫ s in Ioc t T, initTerm (fun y => h y s) x (s - t)

namespace DuhamelSource

variable {h : (Fin d → ℝ) → ℝ → ℝ} {M L : ℝ} (H : DuhamelSource h M L)
include H

theorem M_nonneg : 0 ≤ M := (abs_nonneg _).trans (H.bdd 0 0)

/-- The integrand of the Duhamel term is measurable in the time variable. -/
theorem aestronglyMeasurable_integrand (T t : ℝ) (x : Fin d → ℝ) :
    AEStronglyMeasurable (fun s => initTerm (fun y => h y s) x (s - t))
      (volume.restrict (Ioc t T)) := by
  have hj : StronglyMeasurable (Function.uncurry fun (s : ℝ) (w : Fin d → ℝ) =>
      h w s * heatD (x - w) (s - t)) := by
    refine Measurable.stronglyMeasurable ?_
    have h1 : Measurable fun p : ℝ × (Fin d → ℝ) => h p.2 p.1 :=
      H.meas.comp (measurable_snd.prodMk measurable_fst)
    have h2 : Measurable fun p : ℝ × (Fin d → ℝ) => heatD (x - p.2) (p.1 - t) := by
      unfold heatD heat1; fun_prop
    exact h1.mul h2
  refine (hj.integral_prod_right (ν := (volume : Measure (Fin d → ℝ)))).aestronglyMeasurable.congr
    ?_
  refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun s hs => ?_)
  exact (initTerm_eq_integral_heatD _ (sub_pos.2 hs.1) x).symm

/-- **Spatial regularity of the Duhamel term**: `x ↦ duhamel h T x t` is `C²`, with first and
second partials obtained by differentiating under the integral. -/
theorem duhamel_contDiff_two (T t : ℝ) :
    ContDiff ℝ 2 (fun x => duhamel h T x t) ∧
      (∀ x k, pderiv k (fun x => duhamel h T x t) x =
        ∫ s in Ioc t T, pderiv k (fun y => initTerm (fun w => h w s) y (s - t)) x) ∧
      (∀ x k l, pderiv l (pderiv k (fun x => duhamel h T x t)) x =
        ∫ s in Ioc t T, pderiv l (pderiv k (fun y => initTerm (fun w => h w s) y (s - t))) x) := by
  have hpos : ∀ᵐ s ∂(volume.restrict (Ioc t T)), 0 < s - t :=
    (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun s hs => sub_pos.2 hs.1)
  have hfin : IsFiniteMeasure (volume.restrict (Ioc t T)) := by
    rw [isFiniteMeasure_restrict]; exact measure_Ioc_lt_top.ne
  have hb : Integrable (fun s => 1 / √(2 * (s - t))) (volume.restrict (Ioc t T)) :=
    integrableOn_inv_sqrt_sub t T
  exact contDiff_two_integral_param (μ := volume.restrict (Ioc t T))
    (G := fun s y => initTerm (fun w => h w s) y (s - t))
    (hpos.mono fun s hs => (initTerm_contDiff_space (H.cont s) (H.bdd · s) hs).of_le
      (by simp))
    (fun x => H.aestronglyMeasurable_integrand T t x)
    (b₀ := fun _ => M) (b₁ := fun s => M / √(2 * (s - t)))
    (b₂ := fun s => L / √(2 * (s - t)))
    (integrable_const _) ((hb.const_mul M).congr (ae_of_all _ fun s => mul_one_div _ _))
    ((hb.const_mul L).congr (ae_of_all _ fun s => mul_one_div _ _))
    (hpos.mono fun s hs y => abs_initTerm_le (H.cont s).aestronglyMeasurable (H.bdd · s) hs y)
    (hpos.mono fun s hs y k => by
      exact abs_pderiv_initTerm_le (H.cont s) (H.bdd · s) hs y k)
    (hpos.mono fun s hs y k l => by
      exact abs_pderiv_pderiv_initTerm_le (H.cont s) (H.bdd · s)
        H.lip_nonneg (fun y y' => H.lip y y' s) hs y k l)

/-- The integrand's second partials are integrable in time. -/
theorem integrable_pderiv_pderiv_integrand (T t : ℝ) (x : Fin d → ℝ) (k l : Fin d) :
    Integrable (fun s => pderiv l (pderiv k (fun y => initTerm (fun w => h w s) y (s - t))) x)
      (volume.restrict (Ioc t T)) := by
  have hpos : ∀ᵐ s ∂(volume.restrict (Ioc t T)), 0 < s - t :=
    (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun s hs => sub_pos.2 hs.1)
  have hC : ∀ᵐ s ∂(volume.restrict (Ioc t T)),
      ContDiff ℝ ∞ (fun y => initTerm (fun w => h w s) y (s - t)) :=
    hpos.mono fun s hs => initTerm_contDiff_space (H.cont s) (H.bdd · s) hs
  have hm1 : ∀ y, AEStronglyMeasurable
      (fun s => pderiv k (fun y => initTerm (fun w => h w s) y (s - t)) y)
      (volume.restrict (Ioc t T)) := fun y =>
    aestronglyMeasurable_pderiv_param k y (fun y' => H.aestronglyMeasurable_integrand T t y')
      (hC.mono fun s hs => hs.differentiable (by simp) y)
  have hm2 := aestronglyMeasurable_pderiv_param
    (g := fun s => pderiv k (fun y => initTerm (fun w => h w s) y (s - t))) l x hm1
    (hC.mono fun s hs => ((contDiff_pderiv (n := 1) k (hs.of_le (by simp))).differentiable
      one_ne_zero) x)
  have hb : Integrable (fun s => 1 / √(2 * (s - t))) (volume.restrict (Ioc t T)) :=
    integrableOn_inv_sqrt_sub t T
  refine ((hb.const_mul L).congr (ae_of_all _ fun s => mul_one_div _ _)).mono' hm2 ?_
  filter_upwards [hpos] with s hs
  rw [Real.norm_eq_abs]
  exact abs_pderiv_pderiv_initTerm_le (H.cont s) (H.bdd · s) H.lip_nonneg
    (fun y y' => H.lip y y' s) hs x k l

/-- The Laplacian of the Duhamel term is the time integral of the Laplacians. -/
theorem duhamel_laplacian (T t : ℝ) (x : Fin d → ℝ) :
    divergence (grad fun y => duhamel h T y t) x =
      ∫ s in Ioc t T, divergence (grad fun y => initTerm (fun w => h w s) y (s - t)) x := by
  unfold divergence grad
  rw [integral_finsetSum _ fun k _ => H.integrable_pderiv_pderiv_integrand T t x k k]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact (H.duhamel_contDiff_two T t).2.2 x k k

/-- `|duhamel h T x t| ≤ M (T - t)` for `t ≤ T`. -/
theorem abs_duhamel_le {T t : ℝ} (htT : t ≤ T) (x : Fin d → ℝ) :
    |duhamel h T x t| ≤ M * (T - t) := by
  unfold duhamel
  rw [← Real.norm_eq_abs]
  have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioc t T)
    (f := fun s => initTerm (fun y => h y s) x (s - t)) (C := M) measure_Ioc_lt_top
    (fun s hs => by
      rw [Real.norm_eq_abs]
      exact abs_initTerm_le (H.cont s).aestronglyMeasurable (H.bdd · s) (sub_pos.2 hs.1) x)
  rw [Real.volume_real_Ioc_of_le htT] at this
  linarith

end DuhamelSource

end MathlibExt.GameTheory.MFGUniqueness
