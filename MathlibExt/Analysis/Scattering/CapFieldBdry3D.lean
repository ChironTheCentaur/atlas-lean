/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.GlobalTensorRigidity3D
public import MathlibExt.Analysis.Scattering.CapKornFeed3D
public import MathlibExt.Analysis.Scattering.CapToEuclid3D
public import MathlibExt.Analysis.Scattering.CollarAssembly3D

/-!
# A cap's potential as a field of the shell's boundary class (end theorem, `fromCap`)

Bookkeeping for `CapSplit.fromCap`: the `L²_loc` parts of `shellBdry` for the Euclidean field of
a cap potential.

* `L2Loc.of_memLp_measureF`: an `L²(μ_r)` field is `L²_loc` on the chart's region (the density
  is continuous and positive there).
* `L2Loc.of_sq`, `L2Loc.sq`: `L²_loc(U) = L¹_loc(U)` with `‖f‖² ∈ L¹_loc(U)`, on open `U`.
* `L2Loc.comp_inv`: `L²_loc` under a `C¹` change of variables with continuous inverse.

No mathematical novelty is claimed.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal
open MathlibExt.Analysis.Scattering.ScatTensorDefs3D (E3 ScatChart)
open MathlibExt.Analysis.Scattering.GlobalTensorRigidity3D (L2Loc)
open MathlibExt.Analysis.Scattering.ScatTensorDefs3D (Vec3C Sym6)
open MathlibExt.Analysis.Scattering.PolarCapScatChart3D (s₀ polarCapChart Form3D)
open MathlibExt.Analysis.Scattering.KillingWeakRegularity3D (HasWeakGradOn)

namespace MathlibExt.Analysis.Scattering.CapFieldBdry3D

variable {W : Type*} [NormedAddCommGroup W]

/-- **An `L²(μ_r)` field is `L²_loc` on the region.** -/
theorem L2Loc.of_memLp_measureF (ch : ScatChart) (r : ℝ) {f : E3 → W}
    (hf : MemLp f 2 (ch.measureF r)) : L2Loc ch.region f := by
  intro K hK hKr
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp
  have hwc : ContinuousOn (ch.weight r) K := (ch.contDiffOn_weight r).continuousOn.mono hKr
  obtain ⟨z₀, hz₀, hmin⟩ := hK.exists_isMinOn hne hwc
  have hc : 0 < ch.weight r z₀ := Real.rpow_pos_of_pos (ch.x_pos z₀ (hKr hz₀)) _
  set c := ch.weight r z₀
  refine hf.of_measure_le_smul (c := ENNReal.ofReal c⁻¹) ENNReal.ofReal_ne_top ?_
  refine Measure.le_iff.2 fun s hs => ?_
  rw [Measure.restrict_apply hs, smul_apply, ScatChart.measureF, withDensity_apply _ hs,
    smul_eq_mul]
  have hKm := hK.measurableSet
  calc volume (s ∩ K) = ENNReal.ofReal c⁻¹ * (ENNReal.ofReal c * volume (s ∩ K)) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hc.le), inv_mul_cancel₀ hc.ne',
          ENNReal.ofReal_one, one_mul]
    _ = ENNReal.ofReal c⁻¹ * ∫⁻ _ in s ∩ K, ENNReal.ofReal c := by
        rw [setLIntegral_const, mul_comm (ENNReal.ofReal c)]
    _ ≤ ENNReal.ofReal c⁻¹ * ∫⁻ z in s ∩ K, (ch.dens r z : ℝ≥0∞) := by
        gcongr 1
        refine setLIntegral_mono' (hs.inter hKm) fun z hz => ?_
        simp only [ScatChart.dens, indicator_of_mem (hKr hz.2)]
        exact ENNReal.ofReal_le_ofReal (hmin hz.2)
    _ ≤ ENNReal.ofReal c⁻¹ * ∫⁻ z in s, (ch.dens r z : ℝ≥0∞) := by
        gcongr
        exact inter_subset_left

/-- `L²_loc(U)` from `L¹_loc(U)` and `‖f‖² ∈ L¹_loc(U)`. -/
theorem L2Loc.of_sq {U : Set E3} {f : E3 → W} (hf : LocallyIntegrableOn f U)
    (hf2 : LocallyIntegrableOn (fun z => ‖f z‖ ^ 2) U) : L2Loc U f := fun _ hK hKU =>
  (memLp_two_iff_integrable_sq_norm (hf.integrableOn_compact_subset hKU hK).aestronglyMeasurable).2
    (hf2.integrableOn_compact_subset hKU hK)

/-- `‖f‖² ∈ L¹_loc(U)` for `f ∈ L²_loc(U)`, `U` open. -/
theorem L2Loc.sq {U : Set E3} (hU : IsOpen U) {f : E3 → W} (hf : L2Loc U f) :
    LocallyIntegrableOn (fun z => ‖f z‖ ^ 2) U := by
  rw [locallyIntegrableOn_iff hU.isLocallyClosed]
  intro K hKU hK
  exact (hf K hK hKU).integrable_norm_pow two_ne_zero

/-- `L²_loc(U)` gives `L¹_loc(U)`, `U` open. -/
theorem L2Loc.locallyIntegrableOn {U : Set E3} (hU : IsOpen U) {f : E3 → W} (hf : L2Loc U f) :
    LocallyIntegrableOn f U := by
  rw [locallyIntegrableOn_iff hU.isLocallyClosed]
  intro K hKU hK
  have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  exact (hf K hK hKU).integrable one_le_two

/-- **`L²_loc` under a change of variables.** -/
theorem L2Loc.comp_inv [NormedSpace ℝ W] {U : Set E3} {Ψ Φ : E3 → E3} (hU : IsOpen U)
    (hΨ : ContDiffOn ℝ 1 Ψ U) (hΦΨ : ∀ w ∈ U, Φ (Ψ w) = w) (hΦc : ContinuousOn Φ (Ψ '' U))
    (hUo : IsOpen (Ψ '' U)) {f : E3 → W} (hf : L2Loc U f) :
    L2Loc (Ψ '' U) (fun z => f (Φ z)) :=
  L2Loc.of_sq
    (CapToEuclid3D.locallyIntegrableOn_comp_inv hU hΨ hΦΨ hΦc hUo (L2Loc.locallyIntegrableOn hU hf))
    (CapToEuclid3D.locallyIntegrableOn_comp_inv (f := fun z => ‖f z‖ ^ 2) hU hΨ hΦΨ hΦc hUo
      (L2Loc.sq hU hf))

section Cap

variable {O : E3 ≃ₗᵢ[ℝ] E3} {rr d η η₂ : ℝ} {Gm : Form3D} {hs : 0 < s₀ rr d η}
  {hGm : ThinCapDefs3D.SmoothMetric Gm}

/-- A test field is `L²(μ_q)`, and so is its `dsF`. -/
theorem memLp_testField (ch : ScatChart) (q : ℝ) {w : E3 → Vec3C} (hw : ch.IsTestField w) :
    MemLp w 2 (ch.measureF q) := by
  have hi := ScatKornGlobal3D.integrable_norm ch q hw.1.continuous hw.2.1 hw.2.2
  have h2 := CapKornFeed3D.eLpNorm_measureF_sq ch q hw.1.continuous.aestronglyMeasurable
    (fun z hz => image_eq_zero_of_notMem_tsupport fun h => hz (hw.2.2 h)) hi
  have hlt : eLpNorm w 2 (ch.measureF q) ^ 2 < ∞ := h2 ▸ ENNReal.ofReal_lt_top
  exact (ENNReal.pow_lt_top_iff.1 hlt).resolve_right two_ne_zero

theorem memLp_dsF_testField (ch : ScatChart) (F q : ℝ) {w : E3 → Vec3C}
    (hw : ch.IsTestField w) : MemLp (ch.dsF F w) 2 (ch.measureF q) := by
  have hw1 : ContDiff ℝ 1 w := hw.1.of_le (by norm_num)
  have hi := ScatKornGlobal3D.integrable_dsF ch F q hw1 hw.2.1 hw.2.2
  have h2 := CapKornFeed3D.eLpNorm_measureF_sq ch q
    (PotentialsDensity3D.continuous_dsF ch F hw1 hw.2.1 hw.2.2).aestronglyMeasurable
    (fun z hz => ch.dsF_eq_zero_of_notMem F fun h => hz (hw.2.2 h)) hi
  have hlt : eLpNorm (ch.dsF F w) 2 (ch.measureF q) ^ 2 < ∞ := h2 ▸ ENNReal.ofReal_lt_top
  exact (ENNReal.pow_lt_top_iff.1 hlt).resolve_right two_ne_zero

/-- A field with an `L²` distance `< ∞` to a test field is `L²(μ)`. -/
theorem memLp_of_tendsto (ch : ScatChart) (q : ℝ) {w : ℕ → E3 → Vec3C} {v : E3 → Vec3C}
    (hw : ∀ n, ch.IsTestField (w n))
    (ht : Tendsto (fun n => eLpNorm (w n - v) 2 (ch.measureF q)) atTop (𝓝 0)) :
    MemLp v 2 (ch.measureF q) := by
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds zero_lt_one)).exists
  have hwn : MemLp (w n) 2 (ch.measureF q) := memLp_testField ch q (hw n)
  have e : v = w n - (w n - v) := by abel
  rw [memLp_iff, e]
  exact (eLpNorm_sub_le (by norm_num)).trans_lt
    (ENNReal.add_lt_top.2 ⟨hwn, hn.trans ENNReal.one_lt_top⟩)

open PolarChartFrameFacts3D (polarCoframe) in
/-- **The cap potential is weakly differentiable with an `L²_loc` gradient** (fromCap step 2).
On #1686's polar cap chart, inside Korn's collar (`136 (r + η₂ + d r − s₀) ≤ 1`): if test fields
`w n → v₂` and `dsF (w n) → p` in `L²(μ_q)`, then `v₂` has a weak gradient `Dv` on the region, `v₂`
and `Dv` are `L²_loc` there, and `wdsF v₂ Dv = p` a.e. on the region. -/
theorem capPot_weak (hd : 0 < d) (hr : 0 < rr) (hη₂ : 0 ≤ η₂)
    (hc : (rr + η₂) ^ 2 < s₀ rr d η ^ 2 + d ^ 2 * rr ^ 2)
    (hcol : 136 * (rr + η₂ + d * rr - s₀ rr d η) ≤ 1) (F q : ℝ) {w : ℕ → E3 → Vec3C}
    {v₂ : E3 → Vec3C} {p : E3 → Sym6}
    (hw : ∀ n, (polarCapChart O rr d η η₂ Gm hs hGm).IsTestField (w n))
    (hvm : AEStronglyMeasurable v₂ volume) (hpm : AEStronglyMeasurable p volume)
    (htv : Tendsto (fun n => eLpNorm (w n - v₂) 2
      ((polarCapChart O rr d η η₂ Gm hs hGm).measureF q)) atTop (𝓝 0))
    (htp : Tendsto (fun n => eLpNorm ((polarCapChart O rr d η η₂ Gm hs hGm).dsF F (w n) - p) 2
      ((polarCapChart O rr d η η₂ Gm hs hGm).measureF q)) atTop (𝓝 0)) :
    ∃ Dv : Fin 3 → E3 → E3 →L[ℝ] ℂ,
      (∀ j, HasWeakGradOn (fun z => v₂ z j) (Dv j) (polarCapChart O rr d η η₂ Gm hs hGm).region) ∧
      (∀ j, L2Loc (polarCapChart O rr d η η₂ Gm hs hGm).region (Dv j)) ∧
      L2Loc (polarCapChart O rr d η η₂ Gm hs hGm).region v₂ ∧
      ∀ᵐ z ∂volume.restrict (polarCapChart O rr d η η₂ Gm hs hGm).region,
        KillingWeakScatBridge3D.wdsF (polarCapChart O rr d η η₂ Gm hs hGm) F v₂ Dv z = p z := by
  set P := polarCapChart O rr d η η₂ Gm hs hGm
  obtain ⟨C, hC, hK⟩ := CapKornFeed3D.polar_korn_L2 (O := O) (Gm := Gm) (hs := hs) (hGm := hGm)
    hd hr hη₂ hc hcol F q
  have hw2 : ∀ n, ContDiff ℝ 2 (w n) := fun n => (hw n).1.of_le (by norm_num)
  have hw1 : ∀ n, ContDiff ℝ 1 (w n) := fun n => (hw n).1.of_le (by norm_num)
  have hθ := PolarChartFrameFacts3D.isCoframe_polarCapChart (O := O) (r := rr) (d := d) (η := η)
    (η₂ := η₂) (G := Gm) (hs := hs) (hG := hGm)
  have hθc : ∀ i, ContinuousOn (fun z => polarCoframe rr d η z i) P.region := fun i =>
    (PolarChartFrameFacts3D.contDiffOn_polarCoframe (n := 1) i).continuousOn
  have hsub : ∀ n m, P.frameD (w n) - P.frameD (w m) = P.frameD (w n - w m) := fun n m =>
    funext fun z => (CollarAssembly3D.frameD_sub (hw1 n) (hw1 m) z).symm
  have hmD : ∀ n, MemLp (P.frameD (w n)) 2 ((P.measureF q).restrict univ) := fun n => by
    rw [Measure.restrict_univ, memLp_iff]
    exact (hK (w n) (hw2 n) (hw n).2.1 (hw n).2.2).trans_lt (ENNReal.mul_lt_top hC.lt_top
      (ENNReal.add_lt_top.2 ⟨memLp_dsF_testField P F q (hw n), memLp_testField P q (hw n)⟩))
  have hKd : ∀ n m, eLpNorm (P.frameD (w n) - P.frameD (w m)) 2 ((P.measureF q).restrict univ) ≤
      C * (eLpNorm (P.dsF F (w n) - P.dsF F (w m)) 2 ((P.measureF q).restrict univ) +
        eLpNorm (w n - w m) 2 ((P.measureF q).restrict univ)) := fun n m => by
    rw [Measure.restrict_univ, hsub, ← CollarAssembly3D.dsF_sub F (hw1 n) (hw1 m) (hw n).2.2
      (hw m).2.2]
    exact hK _ ((hw2 n).sub (hw2 m)) ((hw n).2.1.sub (hw m).2.1)
      ((tsupport_sub _ _).trans (union_subset (hw n).2.2 (hw m).2.2))
  obtain ⟨Dv, G, hG, hDv, hwg, hds⟩ := CapKornFeed3D.korn_closure_L2 (S := univ) (U := P.region)
    P.isOpen_region (subset_univ _) subset_rfl F hθ hθc hw1 hvm hpm hC hmD hKd
    (by simpa using htv) (by simpa using htp)
  rw [Measure.restrict_univ] at hG
  have hGl := L2Loc.of_memLp_measureF P q hG
  refine ⟨Dv, hwg, fun j => ?_, L2Loc.of_memLp_measureF P q (memLp_of_tendsto P q hw htv), hds⟩
  have hGij : ∀ i, L2Loc P.region (fun z => G z i j) := fun i => by
    set L : (Fin 3 → Fin 3 → ℂ) →L[ℝ] ℂ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℂ) j).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => Fin 3 → ℂ) i)
    have h := GlobalTensorRigidity3D.L2Loc.clm (M := fun _ => L) continuousOn_const hGl
    exact h
  have hterm : ∀ i, L2Loc P.region (fun z => (polarCoframe rr d η z i).smulRight (G z i j)) :=
    fun i => GlobalTensorRigidity3D.L2Loc.clm
      (M := fun z => ContinuousLinearMap.smulRightL ℝ E3 ℂ (polarCoframe rr d η z i))
      ((ContinuousLinearMap.smulRightL ℝ E3 ℂ).continuous.comp_continuousOn (hθc i)) (hGij i)
  have e : Dv j = fun z => (polarCoframe rr d η z 0).smulRight (G z 0 j) +
      (polarCoframe rr d η z 1).smulRight (G z 1 j) +
      (polarCoframe rr d η z 2).smulRight (G z 2 j) := funext fun z => by
    rw [hDv j z, Fin.sum_univ_three]
  rw [e]
  exact ((hterm 0).add (hterm 1)).add (hterm 2)

end Cap

end MathlibExt.Analysis.Scattering.CapFieldBdry3D
