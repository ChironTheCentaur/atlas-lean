/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ScatKornPolarFeed3D
public import MathlibExt.Analysis.Scattering.PolarChartFrameFacts3D
public import MathlibExt.Analysis.Scattering.PotentialsDensity3D
public import MathlibExt.Analysis.Scattering.CollarKornClosure3D

/-!
# Korn's inequality on a polar cap, in `L²(μ_r)` difference form (end theorem, fromCap)

`CollarKornClosure3D.korn_closure` takes Korn's inequality as a hypothesis `hK`, in the form
`‖frameD v‖_{L²(μ_r)} ≤ C (‖dsF v‖_{L²(μ_r)} + ‖v‖_{L²(μ_r)})`. This file derives that form on
#1686's polar cap chart from `ScatKornPolarFeed3D.polar_korn_partition` (box scale `R = 1`),
for every `C²` field with compact support in the region. The only condition is that the whole
region lies in Korn's collar: `136 (r + η₂ + d r − s₀) ≤ 1`, that is `136 (η + η₂) ≤ 1`, since
`x < r + η₂ + d r − s₀` on the region (`xc_le_of_mem_region`).

Main results:
* `eLpNorm_measureF_sq`: `‖f‖²_{L²(μ_r)} = ∫ x^{2r-4} ‖f‖²` for `f` vanishing off the region.
* `norm_sq_le_frob`: the sup norm of a `3 × 3` array is at most its Frobenius norm.
* `polar_korn_L2`: the `L²(μ_q)` Korn inequality on the polar cap chart.

No mathematical novelty is claimed: this is bookkeeping around SUV Lemma 4.5 (Stefanov, Uhlmann
and Vasy, J. Anal. Math. 136 (2018)).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Real
open scoped ENNReal NNReal
open MathlibExt.Analysis.Scattering.ScatTensorDefs3D
open MathlibExt.Analysis.Scattering.ScatKorn3D
open MathlibExt.Analysis.Scattering.ScatKornGlobal3D
open MathlibExt.Analysis.Scattering.ScatKornPolarFeed3D
open MathlibExt.Analysis.Scattering.PolarCapScatChart3D (xc s₀ polarCapChart Form3D)

namespace MathlibExt.Analysis.Scattering.CapKornFeed3D

section Chart

variable (ch : ScatChart)

/-- `‖f‖²_{L²(μ_r)} = ∫ x^{2r-4} ‖f‖²` for a field vanishing off the region. -/
theorem eLpNorm_measureF_sq {V : Type*} [NormedAddCommGroup V] (r : ℝ) {f : E3 → V}
    (hfm : AEStronglyMeasurable f volume) (hf0 : ∀ z ∉ ch.region, f z = 0)
    (hi : Integrable fun z => ch.weight r z * ‖f z‖ ^ 2) :
    eLpNorm f 2 (ch.measureF r) ^ 2 = ENNReal.ofReal (∫ z, ch.weight r z * ‖f z‖ ^ 2) := by
  have hw : ∀ z, 0 ≤ ch.weight r z * ‖f z‖ ^ 2 := fun z => by
    by_cases hz : z ∈ ch.region
    · exact mul_nonneg (Real.rpow_nonneg (ch.x_pos z hz).le _) (by positivity)
    · simp [hf0 z hz]
  rw [ScatChart.measureF, ← CollarKornClosure3D.lintegral_sq_eq
      (hfm.mono_ac (withDensity_absolutelyContinuous _ _)),
    ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hw),
    lintegral_withDensity_eq_lintegral_mul_non_measurable _
      (f := fun z => (ch.dens r z : ℝ≥0∞))
      (measurable_coe_nnreal_ennreal.comp (ch.measurable_dens r))
      (Eventually.of_forall fun _ => ENNReal.coe_lt_top)]
  refine lintegral_congr fun z => ?_
  by_cases hz : z ∈ ch.region
  · have hw0 : 0 ≤ ch.weight r z := Real.rpow_nonneg (ch.x_pos z hz).le _
    simp only [ScatChart.dens]
    rw [ENNReal.ofReal_mul hw0, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, Pi.mul_apply,
      indicator_of_mem hz]
    rfl
  · simp [hf0 z hz]

end Chart

/-- The sup norm of a `3 × 3` array is at most its Frobenius norm. -/
theorem norm_sq_le_frob (T : Fin 3 → Fin 3 → ℂ) : ‖T‖ ^ 2 ≤ frob T := by
  have h : ‖T‖ ≤ √(frob T) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i =>
      (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun j => ?_
    refine Real.le_sqrt_of_sq_le ?_
    calc ‖T i j‖ ^ 2 ≤ ∑ j', ‖T i j'‖ ^ 2 :=
          Finset.single_le_sum (f := fun j' => ‖T i j'‖ ^ 2) (fun _ _ => by positivity)
            (Finset.mem_univ j)
      _ ≤ frob T := Finset.single_le_sum (f := fun i' => ∑ j', ‖T i' j'‖ ^ 2)
            (fun _ _ => by positivity) (Finset.mem_univ i)
  calc ‖T‖ ^ 2 ≤ √(frob T) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = frob T := Real.sq_sqrt (frob_nonneg T)

variable {O : E3 ≃ₗᵢ[ℝ] E3} {rr d η η₂ : ℝ} {Gm : Form3D} {hs : 0 < s₀ rr d η}
  {hGm : ThinCapDefs3D.SmoothMetric Gm}

/-- **Korn on the polar cap in `L²(μ_q)` form.** If the region lies in Korn's collar,
`136 (r + η₂ + d r − s₀) ≤ 1`, there is a finite `C` with
`‖frameD v‖_{L²(μ_q)} ≤ C (‖dsF v‖_{L²(μ_q)} + ‖v‖_{L²(μ_q)})` for every `C²` field with compact
support in the region. This is `korn_closure`'s `hK` once applied to `v n − v m`. -/
theorem polar_korn_L2 (hd : 0 < d) (hr : 0 < rr) (hη₂ : 0 ≤ η₂)
    (hc : (rr + η₂) ^ 2 < s₀ rr d η ^ 2 + d ^ 2 * rr ^ 2)
    (hcol : 136 * (rr + η₂ + d * rr - s₀ rr d η) ≤ 1) (F q : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ v : E3 → Vec3C, ContDiff ℝ 2 v → HasCompactSupport v →
      tsupport v ⊆ (polarCapChart O rr d η η₂ Gm hs hGm).region →
      eLpNorm ((polarCapChart O rr d η η₂ Gm hs hGm).frameD v) 2
          ((polarCapChart O rr d η η₂ Gm hs hGm).measureF q) ≤
        C * (eLpNorm ((polarCapChart O rr d η η₂ Gm hs hGm).dsF F v) 2
            ((polarCapChart O rr d η η₂ Gm hs hGm).measureF q) +
          eLpNorm v 2 ((polarCapChart O rr d η η₂ Gm hs hGm).measureF q)) := by
  set P := polarCapChart O rr d η η₂ Gm hs hGm
  obtain ⟨Gb, Bc, -, hK⟩ := polar_korn_partition (O := O) (Gm := Gm) (hGm := hGm) hs hd hr hη₂
    hc F q 1 le_rfl
  set A : ℝ := 4 * (36 * polarΛ q)
  set B : ℝ := 2 * (36 * polarΛ q) * (9 * (|F| + 3 * Gb) ^ 2 + 6 * 63 * (Bc / 1) ^ 2) +
    6 * 63 * (Bc / 1) ^ 2
  have hΛ := polarΛ_nonneg q
  have hA : 0 ≤ A := by positivity
  have hB : 0 ≤ B := by positivity
  refine ⟨ENNReal.ofReal (√(A + B)), ENNReal.ofReal_ne_top, fun v hv hvc hvr => ?_⟩
  have hv1 : ContDiff ℝ 1 v := hv.of_le (by norm_num)
  have hξ : ∀ z ∈ tsupport v, xc rr d η z ≤ rr + η₂ + d * rr - s₀ rr d η := fun z hz =>
    (PolarChartFrameFacts3D.xc_le_of_mem_region hs hd.le hr.le (hvr hz)).le
  have hKv := hK _ (by simpa [mul_one] using hcol) v hv hvc hvr hξ
  -- the three squared norms as weighted integrals
  have h0 : ∀ z ∉ P.region, z ∉ tsupport v := fun z hz h => hz (hvr h)
  have hDc : Continuous (P.frameD v) :=
    continuous_pi fun i => continuous_pi fun j => continuous_frameD P hv1 i j
  have hDi : Integrable fun z => P.weight q z * ‖P.frameD v z‖ ^ 2 :=
    integrable_of_continuousOn P hvc hvr
      ((P.contDiffOn_weight q).continuousOn.mul (hDc.norm.pow 2).continuousOn)
      fun z hz => by simp [frameD_eq_zero P hz]
  have hsc := PotentialsDensity3D.continuous_dsF P F hv1 hvc hvr
  have hD2 := eLpNorm_measureF_sq P q hDc.aestronglyMeasurable
    (fun z hz => frameD_eq_zero P (h0 z hz)) hDi
  have hs2 := eLpNorm_measureF_sq P q hsc.aestronglyMeasurable
    (fun z hz => P.dsF_eq_zero_of_notMem F (h0 z hz)) (integrable_dsF P F q hv1 hvc hvr)
  have hv2 := eLpNorm_measureF_sq P q hv.continuous.aestronglyMeasurable
    (fun z hz => image_eq_zero_of_notMem_tsupport (h0 z hz)) (integrable_norm P q hv.continuous
      hvc hvr)
  -- the real inequality
  have hfrob : ∫ z, P.weight q z * ‖P.frameD v z‖ ^ 2 ≤ ∫ z, P.weight q z * frob (P.frameD v z) :=
    integral_mono hDi (integrable_frameD P q hv1 hvc hvr) fun z => by
      by_cases hz : z ∈ P.region
      · exact mul_le_mul_of_nonneg_left (norm_sq_le_frob _)
          (Real.rpow_nonneg (P.x_pos z hz).le _)
      · simp [frameD_eq_zero P (h0 z hz), frob]
  set Is := ∫ z, P.weight q z * ‖P.dsF F v z‖ ^ 2
  set Iv := ∫ z, P.weight q z * ‖v z‖ ^ 2
  have hIs : 0 ≤ Is := integral_nonneg fun z => by
    by_cases hz : z ∈ P.region
    · exact mul_nonneg (Real.rpow_nonneg (P.x_pos z hz).le _) (by positivity)
    · simp [P.dsF_eq_zero_of_notMem F (h0 z hz)]
  have hIv : 0 ≤ Iv := integral_nonneg fun z => by
    by_cases hz : z ∈ P.region
    · exact mul_nonneg (Real.rpow_nonneg (P.x_pos z hz).le _) (by positivity)
    · simp [image_eq_zero_of_notMem_tsupport (h0 z hz)]
  have hreal : ∫ z, P.weight q z * ‖P.frameD v z‖ ^ 2 ≤ (A + B) * (Is + Iv) := by
    have := hfrob.trans hKv
    nlinarith
  -- back to `eLpNorm`
  set eD := eLpNorm (P.frameD v) 2 (P.measureF q)
  set es := eLpNorm (P.dsF F v) 2 (P.measureF q)
  set ev := eLpNorm v 2 (P.measureF q)
  have hsq : eD ^ 2 ≤ (ENNReal.ofReal (√(A + B)) * (es + ev)) ^ 2 := by
    rw [hD2, mul_pow, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
    calc ENNReal.ofReal (∫ z, P.weight q z * ‖P.frameD v z‖ ^ 2)
        ≤ ENNReal.ofReal ((A + B) * (Is + Iv)) := ENNReal.ofReal_le_ofReal hreal
      _ = ENNReal.ofReal (A + B) * (es ^ 2 + ev ^ 2) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add hIs hIv, hs2, hv2]
      _ ≤ ENNReal.ofReal (A + B) * (es + ev) ^ 2 := by
          gcongr
          rw [add_sq]
          exact add_le_add_left le_self_add _
  exact (ENNReal.pow_le_pow_left_iff two_ne_zero).1 hsq

end MathlibExt.Analysis.Scattering.CapKornFeed3D
