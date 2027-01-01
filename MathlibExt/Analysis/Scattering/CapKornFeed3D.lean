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

section Closure

open MathlibExt.Analysis.Scattering.KillingWeakRegularity3D
open MathlibExt.Analysis.Scattering.KillingWeakScatBridge3D
open MathlibExt.Analysis.Scattering.KillingScatFrameBridge3D
open MathlibExt.Analysis.Scattering.ScatCollarPoincare3D
open MathlibExt.Analysis.Scattering.CollarPoincareDensity3D
open MathlibExt.Analysis.Scattering.CollarKornClosure3D

variable {ch : ScatChart} {r : ℝ}

/-- **`CollarKornClosure3D.korn_closure`, exporting the gradient.** The same proof; the conclusion
also gives the frame-gradient limit `G ∈ L²(μ_r|_S)` and `Dv₀ = Σᵢ θⁱ ⊗ G_{i·}`, which is what the
boundary class's `L²_loc` gradient needs. -/
theorem korn_closure_L2 {S U : Set E3} (hU : IsOpen U) (hUS : U ⊆ S) (hUr : U ⊆ ch.region) (F : ℝ)
    {θ : E3 → Fin 3 → (E3 →L[ℝ] ℝ)} (hθ : IsCoframe ch θ U)
    (hθc : ∀ i, ContinuousOn (fun z => θ z i) U)
    {v : ℕ → E3 → Vec3C} (hv : ∀ n, ContDiff ℝ 1 (v n)) {v₀ : E3 → Vec3C}
    (hv₀m : AEStronglyMeasurable v₀ volume) {g : E3 → Sym6} (hgm : AEStronglyMeasurable g volume)
    {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hmD : ∀ n, MemLp (ch.frameD (v n)) 2 ((ch.measureF r).restrict S))
    (hK : ∀ n m, eLpNorm (ch.frameD (v n) - ch.frameD (v m)) 2 ((ch.measureF r).restrict S) ≤
      C * (eLpNorm (ch.dsF F (v n) - ch.dsF F (v m)) 2 ((ch.measureF r).restrict S) +
        eLpNorm (v n - v m) 2 ((ch.measureF r).restrict S)))
    (htv : Tendsto (fun n => eLpNorm (v n - v₀) 2 ((ch.measureF r).restrict S)) atTop (𝓝 0))
    (htg : Tendsto (fun n => eLpNorm (ch.dsF F (v n) - g) 2 ((ch.measureF r).restrict S)) atTop
      (𝓝 0)) :
    ∃ Dv₀ : Fin 3 → E3 → E3 →L[ℝ] ℂ, ∃ G : E3 → Fin 3 → Fin 3 → ℂ,
      MemLp G 2 ((ch.measureF r).restrict S) ∧
      (∀ j z, Dv₀ j z = ∑ i, (θ z i).smulRight (G z i j)) ∧
      (∀ j, HasWeakGradOn (fun z => v₀ z j) (Dv₀ j) U) ∧
      ∀ᵐ z ∂volume.restrict U, wdsF ch F v₀ Dv₀ z = g z := by
  set μ := (ch.measureF r).restrict S
  have hac : μ ≪ volume :=
    ((withDensity_absolutelyContinuous _ _).restrict S).trans
      Measure.restrict_le_self.absolutelyContinuous
  have hUm := hU.measurableSet
  have hacr : μ ≪ volume.restrict ch.region :=
    ((measureF_ac_region r).restrict S).trans Measure.restrict_le_self.absolutelyContinuous
  -- the frame-gradient limit, made strongly measurable
  obtain ⟨G₁, hG₁⟩ := exists_frameD_limit hC hmD hK htv htg
  have hG₁a : AEStronglyMeasurable G₁ μ := hG₁.1.aestronglyMeasurable
  have htG₁ := hG₁.2
  set G := hG₁a.mk G₁
  have hGs : StronglyMeasurable G := hG₁a.stronglyMeasurable_mk
  have htG : Tendsto (fun n => eLpNorm (ch.frameD (v n) - G) 2 μ) atTop (𝓝 0) := by
    refine htG₁.congr fun n => eLpNorm_congr_ae ?_
    exact (EventuallyEq.refl _ _).sub hG₁a.ae_eq_mk
  set Dv₀ : Fin 3 → E3 → E3 →L[ℝ] ℂ := fun j z => ∑ i, (θ z i).smulRight (G z i j)
  -- `L²(μ_r|_S)` convergence gives `L¹_loc(U)` convergence
  have hvc : ∀ n, AEStronglyMeasurable (v n) (volume.restrict U) := fun n =>
    (hv n).continuous.aestronglyMeasurable
  have hL1v : L1locTendsto v v₀ U :=
    L1locTendsto_of_measureF hUS hUr hvc hv₀m.restrict
      (tendsto_lintegral_sq (fun n => (hv n).continuous.aestronglyMeasurable.sub
        (hv₀m.mono_ac hac)) htv)
  have hL1D : L1locTendsto (fun n => ch.frameD (v n)) G U :=
    L1locTendsto_of_measureF hUS hUr (fun n => (continuous_frameD (hv n)).aestronglyMeasurable)
      hGs.aestronglyMeasurable
      (tendsto_lintegral_sq (fun n => (continuous_frameD (hv n)).aestronglyMeasurable.sub
        hGs.aestronglyMeasurable) htG)
  have hL1g : L1locTendsto (fun n => ch.dsF F (v n)) g U :=
    L1locTendsto_of_measureF hUS hUr
      (fun n => ((continuousOn_dsF ch F (hv n)).mono hUr).aestronglyMeasurable hUm) hgm.restrict
      (tendsto_lintegral_sq (fun n => (((continuousOn_dsF ch F (hv n)).aestronglyMeasurable
        ch.isOpen_region.measurableSet).mono_ac hacr).sub (hgm.mono_ac hac)) htg)
  have htD : ∀ j, L1locTendsto (fun n z => fderiv ℝ (fun y => v n y j) z) (Dv₀ j) U :=
    L1locTendsto_fderiv hθ hθc hv hGs hL1D
  -- measurability and local integrability of the limits
  have hc : ∀ n j, ContDiff ℝ 1 fun y => v n y j := fun n j =>
    ((EuclideanSpace.proj (𝕜 := ℂ) j).restrictScalars ℝ).contDiff.comp (hv n)
  have hDm : ∀ j, AEStronglyMeasurable (Dv₀ j) (volume.restrict U) := fun j => by
    refine Finset.aestronglyMeasurable_fun_sum _ fun i _ => ?_
    exact (ContinuousLinearMap.smulRightL ℝ E3 ℂ).aestronglyMeasurable_comp₂
      ((hθc i).aestronglyMeasurable hUm)
      ((continuous_apply j).comp_stronglyMeasurable
        ((continuous_apply i).comp_stronglyMeasurable hGs)).aestronglyMeasurable
  have hv₀j : ∀ j, LocallyIntegrableOn (fun z => v₀ z j) U := fun j =>
    locallyIntegrableOn_of_L1locTendsto hU
      (fun n => (hc n j).continuous.locallyIntegrable.locallyIntegrableOn U)
      ((EuclideanSpace.proj (𝕜 := ℂ) j).continuous.comp_aestronglyMeasurable hv₀m.restrict)
      (L1locTendsto_coord hL1v j)
  have hDv₀ : ∀ j, LocallyIntegrableOn (Dv₀ j) U := fun j =>
    locallyIntegrableOn_of_L1locTendsto hU
      (fun n => ((hc n j).continuous_fderiv one_ne_zero).locallyIntegrable.locallyIntegrableOn U)
      (hDm j) (htD j)
  obtain ⟨h1, h2⟩ := closure_weak hU hUr F hv hv₀j hDv₀ hv₀m.restrict hDm hL1v htD
  exact ⟨Dv₀, G, hG₁.1.ae_eq hG₁a.ae_eq_mk, fun _ _ => rfl, h1, h2 g hgm hL1g⟩

end Closure

end MathlibExt.Analysis.Scattering.CapKornFeed3D
