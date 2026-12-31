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
    (hf2 : LocallyIntegrableOn (fun z => ‖f z‖ ^ 2) U) : L2Loc U f := fun K hK hKU =>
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

/-- A field with an `L²` distance `< ∞` to a test field is `L²(μ)`. -/
theorem memLp_of_tendsto (ch : ScatChart) (q : ℝ) {w : ℕ → E3 → Vec3C} {v : E3 → Vec3C}
    (hw : ∀ n, ch.IsTestField (w n))
    (ht : Tendsto (fun n => eLpNorm (w n - v) 2 (ch.measureF q)) atTop (𝓝 0)) :
    MemLp v 2 (ch.measureF q) := by
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds zero_lt_one)).exists
  have hwn : MemLp (w n) 2 (ch.measureF q) := by
    have hi := ScatKornGlobal3D.integrable_norm ch q (hw n).1.continuous (hw n).2.1 (hw n).2.2
    have h2 := CapKornFeed3D.eLpNorm_measureF_sq ch q (hw n).1.continuous.aestronglyMeasurable
      (fun z hz => image_eq_zero_of_notMem_tsupport fun h => hz ((hw n).2.2 h)) hi
    have hlt : eLpNorm (w n) 2 (ch.measureF q) ^ 2 < ∞ := h2 ▸ ENNReal.ofReal_lt_top
    have hlt' : eLpNorm (w n) 2 (ch.measureF q) < ∞ :=
      (ENNReal.pow_lt_top_iff.1 hlt).resolve_right two_ne_zero
    exact hlt'
  have e : v = w n - (w n - v) := by abel
  rw [memLp_iff, e]
  exact (eLpNorm_sub_le (by norm_num)).trans_lt
    (ENNReal.add_lt_top.2 ⟨hwn, hn.trans ENNReal.one_lt_top⟩)

end Cap

end MathlibExt.Analysis.Scattering.CapFieldBdry3D
