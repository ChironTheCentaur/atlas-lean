/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CapA10Window3D
public import MathlibExt.Analysis.Scattering.CurveTransformL2F3D
public import Mathlib.MeasureTheory.Function.Jacobian

/-!
# The launch pushforward of a flow family is absolutely continuous (A10 per cap, repair (A))

RULING_EXIT_FRAME addendum 2: the layer step's support condition `g = 0` holds only almost
everywhere, while the ray transform reads `g` pointwise along curves (null sets). The repair runs
A10 at the level of `N`, which needs: for almost every launch, a curve meets a null set of points
in a null set of times. For a flow family this is Liouville's theorem plus Fubini.

* `ae_curve_null_of_qi`: the local form, for any flow `Φ` whose time-`t` maps send the launch
  measure `ν` (e.g. Lebesgue measure on `S = supp χ × region`) to a measure `≪` Lebesgue.
* `ae_curve_null`: for `N` null in the chart's `E3`, `μ`-a.e. launch `m` of a flow family has
  `{t | γ_m t ∈ N}` null (`μ` the invariant measure).
* `ae_curve_null_comp`: the same through any read map `P` that pulls null sets back to null sets.
* `preimage_null_of_isInvPair`: a `C²` map with a `C²` inverse on an open set (the cap map `Ψ`,
  `CapToEuclid3D.isInvPair_cap`) pulls null sets back to null sets.
* `volume_le_μ`, `curveMeasure_le_volume`: the launch measures `curveMeasure ≪ volume ≪ μ`.
* `GeoLaunchFamily.ae_null`, `GeoLaunchFamily.ae_integral_congr`: the same for the launch families
  of the layer data (`ChordNull`), from their bounded launch-time density.
* `ae_integral_congr`: for `g =ᵐ g'`, every integral of `g` along `P ∘ γ` equals that of `g'`,
  for `curveMeasure`-a.e. launch.

No mathematical novelty is claimed (Liouville invariance and Tonelli).
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open MathlibExt.Analysis.Scattering.ScatTensorDefs3D (E3 Sym6)

namespace MathlibExt.Analysis.Scattering.CapLaunchAC3D

open MathlibExt.Analysis.Scattering.TrueKernelFlow3D

variable {ch : ScatTensorDefs3D.ScatChart}

/-- **Fubini for a quasi-invariant flow** (the local form, for a family that is a flow only on a
launch set `S`, e.g. `S = supp χ × region`: take `ν = volume.restrict S`). If every time-`t` map
`Φ t` sends `ν` to a measure absolutely continuous w.r.t. Lebesgue measure on launches, and the
base point of `Φ t m` is `γ_m t`, then `ν`-a.e. launch spends a null set of times in a null set. -/
theorem ae_curve_null_of_qi {γ : E3 × ℝ × ℝ → ℝ → E3} {Φ : ℝ → E3 × ℝ × ℝ → E3 × ℝ × ℝ}
    {ν : Measure (E3 × ℝ × ℝ)} [SFinite ν]
    (hΦ : Measurable fun p : ℝ × (E3 × ℝ × ℝ) => Φ p.1 p.2)
    (hfst : ∀ t m, (Φ t m).1 = γ m t) (hqi : ∀ t, ν.map (Φ t) ≪ volume)
    {N : Set E3} (hN : volume N = 0) :
    ∀ᵐ m ∂ν, volume {t : ℝ | γ m t ∈ N} = 0 := by
  set N' := toMeasurable volume N
  have hN'm : MeasurableSet N' := measurableSet_toMeasurable _ _
  have hN'0 : volume N' = 0 := by rw [measure_toMeasurable]; exact hN
  set A : Set (E3 × ℝ × ℝ) := N' ×ˢ (univ : Set (ℝ × ℝ))
  have hAm : MeasurableSet A := hN'm.prod MeasurableSet.univ
  have hv : (volume : Measure (E3 × ℝ × ℝ)) A = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, hN'0, zero_mul]
  set S : Set ((E3 × ℝ × ℝ) × ℝ) := {p | Φ p.2 p.1 ∈ A}
  have hSm : MeasurableSet S := by
    have : Measurable fun p : (E3 × ℝ × ℝ) × ℝ => Φ p.2 p.1 :=
      hΦ.comp (measurable_snd.prodMk measurable_fst)
    exact this hAm
  have hS0 : (ν.prod (volume : Measure ℝ)) S = 0 := by
    rw [Measure.prod_apply_symm hSm]
    have : ∀ t : ℝ, ν ((fun m => (m, t)) ⁻¹' S) = 0 := by
      intro t
      change ν (Φ t ⁻¹' A) = 0
      have hm : Measurable (Φ t) := hΦ.comp (measurable_const.prodMk measurable_id)
      rw [← Measure.map_apply hm hAm]
      exact hqi t hv
    simp [this]
  rw [Measure.measure_prod_null hSm] at hS0
  filter_upwards [hS0] with m hm
  refine measure_mono_null (fun t ht => ?_) hm
  change Φ t m ∈ A
  refine ⟨?_, mem_univ _⟩
  rw [hfst]
  exact subset_toMeasurable _ _ ht

/-- **Liouville + Fubini.** For a null set `N` of the chart, almost every launch (for the invariant
measure) spends a null set of times in `N`. -/
theorem ae_curve_null (fam : FlowCurveFamily ch) {N : Set E3} (hN : volume N = 0) :
    ∀ᵐ m ∂fam.μ, volume {t : ℝ | fam.γ m.1 m.2.1 m.2.2 t ∈ N} = 0 := by
  refine ae_curve_null_of_qi (γ := fun m t => fam.γ m.1 m.2.1 m.2.2 t) fam.measurable_Φ
    (fun t m => fam.fst_Φ t m) (fun t => ?_) hN
  rw [(fam.liouville t).map_eq]
  exact withDensity_absolutelyContinuous _ _

/-- `ae_curve_null` read through a map `P` that pulls null sets back to null sets. -/
theorem ae_curve_null_comp (fam : FlowCurveFamily ch) {P : E3 → E3}
    (hP : ∀ N : Set E3, volume N = 0 → volume (P ⁻¹' N) = 0) {N : Set E3} (hN : volume N = 0) :
    ∀ᵐ m ∂fam.μ, volume {t : ℝ | P (fam.γ m.1 m.2.1 m.2.2 t) ∈ N} = 0 :=
  ae_curve_null fam (hP N hN)

/-- A `C²` map with a `C²` inverse on an open set pulls null sets back to null sets. -/
theorem preimage_null_of_isInvPair {Ψ Φ : E3 → E3} {H : Set E3}
    (h : CapToEuclid3D.IsInvPair Ψ Φ H) {N : Set E3} (hN : volume N = 0) :
    volume (Ψ ⁻¹' N) = 0 := by
  have hsub : Ψ ⁻¹' N ⊆ Φ '' (N ∩ H) := fun w hw => ⟨Ψ w, ⟨hw, h.mapsTo w⟩, h.left w⟩
  refine measure_mono_null hsub ?_
  refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume ?_
    (measure_mono_null inter_subset_left hN)
  exact (h.smooth_inv.differentiableOn (by norm_num)).mono inter_subset_right

/-- Lebesgue measure on launches is absolutely continuous w.r.t. the invariant measure
(the density is positive). -/
theorem volume_le_μ (fam : FlowCurveFamily ch) :
    (volume : Measure (E3 × ℝ × ℝ)) ≪ fam.μ :=
  withDensity_absolutelyContinuous' fam.measurable_ρ.aemeasurable
    (Eventually.of_forall fun m => (fam.ρ_pos m).ne')

/-- The normal-form measure on launches is absolutely continuous w.r.t. Lebesgue measure. -/
theorem curveMeasure_le_volume (fam : ScatTensorDefs3D.CurveFamily ch) (r : ℝ) :
    CurveTransformL2F3D.curveMeasure fam r ≪ (volume : Measure (E3 × ℝ × ℝ)) :=
  withDensity_absolutelyContinuous _ _

/-- The normal-form measure is absolutely continuous w.r.t. the invariant measure. -/
theorem curveMeasure_le_μ (fam : FlowCurveFamily ch) (r : ℝ) :
    CurveTransformL2F3D.curveMeasure fam.toCurveFamily r ≪ fam.μ :=
  (curveMeasure_le_volume fam.toCurveFamily r).trans (volume_le_μ fam)

/-- **Repair (A), the a.e. step.** If `g =ᵐ g'` on `E3`, then for almost every launch (for the
invariant measure) every integral of `g` along `P ∘ γ` equals the same integral of `g'`. -/
theorem ae_integral_congr {W : Type*} (fam : FlowCurveFamily ch) {P : E3 → E3}
    (hP : ∀ N : Set E3, volume N = 0 → volume (P ⁻¹' N) = 0) {g g' : E3 → W}
    (hgg : g =ᵐ[volume] g') (K : E3 × ℝ × ℝ → ℝ → W → ℂ) :
    ∀ᵐ m ∂fam.μ, ∫ t, K m t (g (P (fam.γ m.1 m.2.1 m.2.2 t))) =
      ∫ t, K m t (g' (P (fam.γ m.1 m.2.1 m.2.2 t))) := by
  have hN : volume {z : E3 | g z ≠ g' z} = 0 := by
    rw [← ae_iff]; exact hgg
  filter_upwards [ae_curve_null_comp fam hP hN] with m hm
  refine integral_congr_ae ?_
  rw [EventuallyEq, ae_iff]
  refine measure_mono_null (fun t ht => ?_) hm
  intro heq
  exact ht (by rw [heq])

/-- **The a.e. step for a launch family of bounded density** (`GeoLaunchFamily`): for a null set
`N`, `ν`-a.e. launch spends a null set of times in `N`. Tonelli, with the time-`t` pushforward
bounded by `C • volume`. -/
theorem GeoLaunchFamily.ae_null {Λ : Type*} [MeasurableSpace Λ]
    (fl : GlobalTensorRigidity3D.GeoLaunchFamily Λ) {N : Set E3}
    (hN : volume N = 0) : ∀ᵐ m ∂fl.ν, volume {t : ℝ | fl.γ m t ∈ N} = 0 := by
  have := fl.sFinite
  set N' := toMeasurable volume N
  have hN'm : MeasurableSet N' := measurableSet_toMeasurable _ _
  have hN'0 : volume N' = 0 := by rw [measure_toMeasurable]; exact hN
  set S : Set (Λ × ℝ) := {p | fl.γ p.1 p.2 ∈ N'}
  have hSm : MeasurableSet S := fl.measurable_γ hN'm
  have hS0 : (fl.ν.prod (volume : Measure ℝ)) S = 0 := by
    rw [Measure.prod_apply_symm hSm]
    have : ∀ t : ℝ, fl.ν ((fun m => (m, t)) ⁻¹' S) = 0 := by
      intro t
      obtain ⟨C, -, hC⟩ := fl.density |t|
      have hm : Measurable fun m => fl.γ m t :=
        fl.measurable_γ.comp (measurable_id.prodMk measurable_const)
      change fl.ν ((fun m => fl.γ m t) ⁻¹' N') = 0
      rw [← Measure.map_apply hm hN'm]
      refine le_antisymm ?_ bot_le
      calc fl.ν.map (fun m => fl.γ m t) N' ≤ (C • volume) N' := hC t le_rfl N'
        _ = 0 := by rw [FunLike.coe_smul, Pi.smul_apply, hN'0, smul_zero]
    simp [this]
  rw [Measure.measure_prod_null hSm] at hS0
  filter_upwards [hS0] with m hm
  have hsub : {t : ℝ | fl.γ m t ∈ N} ⊆ Prod.mk m ⁻¹' S := fun t ht => subset_toMeasurable _ _ ht
  exact measure_mono_null hsub hm

/-- For `g =ᵐ g'`, a.e. launch of a bounded-density family reads the same integrals of `g` and `g'`
along its curve. -/
theorem GeoLaunchFamily.ae_integral_congr {W : Type*} {Λ : Type*} [MeasurableSpace Λ]
    (fl : GlobalTensorRigidity3D.GeoLaunchFamily Λ)
    {g g' : E3 → W} (hgg : g =ᵐ[volume] g') (K : Λ → ℝ → W → ℂ) :
    ∀ᵐ m ∂fl.ν, ∀ s : Set ℝ, ∫ t in s, K m t (g (fl.γ m t)) = ∫ t in s, K m t (g' (fl.γ m t)) := by
  have hN : volume {z : E3 | g z ≠ g' z} = 0 := by rw [← ae_iff]; exact hgg
  filter_upwards [GeoLaunchFamily.ae_null fl hN] with m hm s
  refine integral_congr_ae ?_
  rw [EventuallyEq, ae_iff]
  refine measure_mono_null (fun t ht => ?_)
    (Measure.absolutelyContinuous_of_le Measure.restrict_le_self hm)
  intro heq
  exact ht (by rw [heq])

end MathlibExt.Analysis.Scattering.CapLaunchAC3D
