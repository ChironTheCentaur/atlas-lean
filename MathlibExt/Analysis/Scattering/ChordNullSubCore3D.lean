/-
Copyright (c) 2027 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ChordSymPair3D
public import MathlibExt.Analysis.Scattering.ChordNullWeak3D

/-!
# `nullSub` for the shell, in mathlib terms (C1)

The field `dsF Γ u z = toSym6 (dsMat Γ (u z) z)` is `GlobalTensorRigidity3D.dsE G u` for
`Γ = chrBil G`, with `edsE` unfolded. For a weak potential `u` (zero a.e. off a closed ball
`‖z‖ ≤ R₀` inside `‖z‖ < R`, locally integrable on the ball with a weak gradient there):

* `aestronglyMeasurable_dsF`, `memLp_dsF`: `dsF Γ u` is measurable, and `L²` on every compact
  set where `u` is (the `ShellReg` clause);
* `ae_chord_sub`: on almost every launch of a bounded-density family, along every `Γ`-chord with
  both ends outside the ball, the ray integral of `g - dsF Γ u` is that of `g`, for EVERY `g`
  (the chord clause; Bochner reading included: the `dsF` part is integrable, so a non-integrable
  `g` part stays non-integrable).

The translation to `GlobalTensorRigidity3D` names (`dsE`, `IgRay`, `IsChord`, `shellBdry`) is a
separate thin file.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.ChordNullSubCore3D

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal InnerProductSpace
open MathlibExt.Analysis.Scattering.ChordFTCWeak3D (EField pair chordFn IsGeodOn
  instNormedAddCommGroupEField instContinuousSubEField)
open MathlibExt.Analysis.Scattering.ChordSymPair3D
open MathlibExt.Analysis.Scattering.ScatTensorDefs3D (toSym6 symPair Sym6 E3)
open MathlibExt.Analysis.Scattering.ChordNullWeak3D (instNormedAddCommGroupCLM2)

/-- The weak `d^s` of a field in `Sym6` (`GlobalTensorRigidity3D.dsE` with `edsE` unfolded). -/
def dsF (Γ : E3 → E3 →L[ℝ] E3 →L[ℝ] E3) (u : E3 → EField) : E3 → Sym6 := fun z =>
  toSym6 (dsMat Γ (u z) z)

/-- The entries of `dsMat`, as a continuous function of `(z, u z)`. -/
theorem continuous_dsMat_entry {Γ : E3 → E3 →L[ℝ] E3 →L[ℝ] E3} (hΓ : Continuous Γ)
    (i j : Fin 3) :
    Continuous fun p : E3 × EField => dsMat Γ p.2 p.1 i j := by
  have h2 : Continuous fun p : E3 × EField => p.2.2 := continuous_snd.snd
  have h1 : Continuous fun p : E3 × EField => p.2.1 := continuous_snd.fst
  have hA : Continuous fun p : E3 × EField => Γ p.1 (eb i) (eb j) :=
    ((hΓ.comp continuous_fst).clm_apply continuous_const).clm_apply continuous_const
  refine Continuous.div_const (Continuous.sub (Continuous.add ?_ ?_) (continuous_const.mul ?_)) _
  · exact (h2.clm_apply continuous_const).clm_apply continuous_const
  · exact (h2.clm_apply continuous_const).clm_apply continuous_const
  · exact h1.clm_apply hA

/-- `toSym6` is continuous. -/
theorem continuous_toSym6 : Continuous toSym6 := by
  unfold toSym6
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)
  exact continuous_const.mul ((continuous_apply _).comp (continuous_apply _))

/-- **`dsF Γ u` is a.e. strongly measurable** when `Γ` is continuous and `u` is. -/
theorem aestronglyMeasurable_dsF {Γ : E3 → E3 →L[ℝ] E3 →L[ℝ] E3} (hΓ : Continuous Γ)
    {u : E3 → EField} {μ : Measure E3} (hu : AEStronglyMeasurable u μ) :
    AEStronglyMeasurable (dsF Γ u) μ := by
  have hc : Continuous fun p : E3 × EField => toSym6 (dsMat Γ p.2 p.1) :=
    continuous_toSym6.comp (continuous_pi fun i => continuous_pi fun j =>
      continuous_dsMat_entry hΓ i j)
  have hp : AEStronglyMeasurable (fun z => (z, u z)) μ :=
    aestronglyMeasurable_id.prodMk hu
  have h := hc.comp_aestronglyMeasurable hp
  exact h

/-- A field `w` vanishing a.e. off a closed ball inside `U = ball 0 R`, locally integrable on `U`,
is a.e. strongly measurable on all of `E3`. -/
theorem aestronglyMeasurable_of_locInt {W : Type*} [NormedAddCommGroup W] {R₀ R : ℝ}
    (hR : R₀ < R) {w : E3 → W} (h0 : ∀ᵐ z ∂volume, z ∉ closedBall (0 : E3) R₀ → w z = 0)
    (hl : LocallyIntegrableOn w (ball (0 : E3) R)) : AEStronglyMeasurable w volume := by
  have hb : AEStronglyMeasurable w (volume.restrict (ball (0 : E3) R)) :=
    hl.aestronglyMeasurable
  have hc : AEStronglyMeasurable w (volume.restrict (ball (0 : E3) R)ᶜ) := by
    refine (aestronglyMeasurable_const (b := (0 : W))).congr ?_
    have hsub : (ball (0 : E3) R)ᶜ ⊆ (closedBall (0 : E3) R₀)ᶜ :=
      compl_subset_compl.2 (closedBall_subset_ball hR)
    filter_upwards [ae_restrict_of_ae h0, ae_restrict_mem measurableSet_ball.compl] with z hz hzc
    exact (hz (hsub hzc)).symm
  have h := (aestronglyMeasurable_union_iff (μ := volume)).2 ⟨hb, hc⟩
  rwa [union_compl_self, Measure.restrict_univ] at h

/-- **`dsF Γ u` is `L²` on a compact `K`** where both components of `u` are. -/
theorem memLp_dsF {Γ : E3 → E3 →L[ℝ] E3 →L[ℝ] E3} (hΓ : Continuous Γ) {u : E3 → EField}
    {K : Set E3} (hK : IsCompact K)
    (h1 : MemLp (fun z => (u z).1) 2 (volume.restrict K))
    (h2 : MemLp (fun z => (u z).2) 2 (volume.restrict K)) :
    MemLp (dsF Γ u) 2 (volume.restrict K) := by
  refine memLp_piLp_iff.2 fun k => ?_
  simp only [dsF, toSym6, dsMat]
  refine MemLp.const_mul ?_ _
  set i := (ScatTensorDefs3D.symIdx k).1
  set j := (ScatTensorDefs3D.symIdx k).2
  have hy : ∀ a b : Fin 3, MemLp (fun z => (u z).2 (eb a) (eb b)) 2 (volume.restrict K) :=
    fun a b => by
    have hc : Continuous fun y : E3 →L[ℝ] E3 →L[ℝ] ℂ => y (eb a) (eb b) :=
      (continuous_id.clm_apply continuous_const).clm_apply continuous_const
    refine h2.of_le_mul (c := ‖eb a‖ * ‖eb b‖) (hc.comp_aestronglyMeasurable
      h2.aestronglyMeasurable) (Filter.Eventually.of_forall fun z => ?_)
    calc ‖(u z).2 (eb a) (eb b)‖ ≤ ‖(u z).2‖ * ‖eb a‖ * ‖eb b‖ := (u z).2.le_opNorm₂ _ _
      _ = ‖eb a‖ * ‖eb b‖ * ‖(u z).2‖ := by ring
  have hG : MemLp (fun z => (u z).1 (Γ z (eb i) (eb j))) 2 (volume.restrict K) := by
    have hc : Continuous fun z => Γ z (eb i) (eb j) :=
      (hΓ.clm_apply continuous_const).clm_apply continuous_const
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
    refine h1.of_le_mul (c := C) ?_ ?_
    · exact (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
        (h1.aestronglyMeasurable.prodMk hc.aestronglyMeasurable)
    · filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
      calc ‖(u z).1 (Γ z (eb i) (eb j))‖ ≤ ‖(u z).1‖ * ‖Γ z (eb i) (eb j)‖ :=
            (u z).1.le_opNorm _
        _ ≤ ‖(u z).1‖ * C := by gcongr; exact hC z hz
        _ = C * ‖(u z).1‖ := mul_comm _ _
  have h3 := (((hy i j).add (hy j i)).sub (hG.const_mul 2)).const_mul (1 / 2 : ℂ)
  refine MemLp.ae_eq (Filter.Eventually.of_forall fun z => ?_) h3
  simp only [Pi.add_apply, Pi.sub_apply]
  ring

/-- **The chord clause for `g - dsF Γ u`** (C1 of `nullSub`). On almost every launch, along every
`Γ`-geodesic segment with both ends outside `‖z‖ ≤ R`, the ray integral of `g - dsF Γ u` equals
that of `g`, for every `g` (both read as Bochner integrals). -/
theorem ae_chord_sub {Λ : Type*} [MeasurableSpace Λ] (ν : Measure Λ) [SFinite ν]
    (γ v : Λ → ℝ → E3) (hγ : Measurable fun p : Λ × ℝ => γ p.1 p.2)
    (hv : Measurable fun p : Λ × ℝ => v p.1 p.2)
    (hdens : ∀ T : ℝ, ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ t, |t| ≤ T → ν.map (fun m => γ m t) ≤ C • volume)
    {Γ : E3 → E3 →L[ℝ] E3 →L[ℝ] E3} (hΓ : Continuous Γ)
    (hsym : ∀ z a b, Γ z a b = Γ z b a) {R₀ R : ℝ} (hR : R₀ < R)
    {u : E3 → EField}
    (h0 : ∀ᵐ z ∂volume, z ∉ closedBall (0 : E3) R₀ → u z = 0)
    (hi1 : IntegrableOn (fun z => (u z).1) (closedBall 0 R₀))
    (hi2 : IntegrableOn (fun z => (u z).2) (closedBall 0 R₀))
    (hweak : WeakMollifier3D.WeakGradOn (fun z => (u z).1) (fun z => (u z).2) (ball 0 R)) :
    ∀ᵐ m ∂ν, ∀ a b, a ≤ b → IsGeodOn Γ (γ m) (v m) a b → R < ‖γ m a‖ → R < ‖γ m b‖ →
      ∀ g : E3 → Sym6,
        ∫ t in Icc a b, (ball (0 : E3) R).indicator (fun _ => (1 : ℂ)) (γ m t) *
            ⟪symPair (v m t), (g - dsF Γ u) (γ m t)⟫_ℂ =
          ∫ t in Icc a b, (ball (0 : E3) R).indicator (fun _ => (1 : ℂ)) (γ m t) *
            ⟪symPair (v m t), g (γ m t)⟫_ℂ := by
  filter_upwards [ChordNullWeak3D.ae_chord_weak ν γ v hγ hv hdens hΓ hR h0 hi1 hi2 hweak]
    with m hm a b hab hg ha hb g
  have hout : ∀ {x : E3}, R < ‖x‖ → x ∉ ball (0 : E3) R := fun hx h => by
    rw [mem_ball_zero_iff] at h; linarith
  obtain ⟨hI, h0'⟩ := hm a b hab hg (hout ha) (hout hb)
  set F : ℝ → ℂ := fun t => (ball (0 : E3) R).indicator (fun _ => (1 : ℂ)) (γ m t) *
    ⟪symPair (v m t), g (γ m t)⟫_ℂ
  have hpt : ∀ t, (ball (0 : E3) R).indicator (fun _ => (1 : ℂ)) (γ m t) *
      ⟪symPair (v m t), (g - dsF Γ u) (γ m t)⟫_ℂ = F t - chordFn R Γ u (γ m) (v m) t := by
    intro t
    simp only [F, chordFn, Pi.sub_apply, inner_sub_right, dsF,
      inner_symPair_dsMat (hsym (γ m t)), mul_sub]
  simp_rw [hpt]
  by_cases hF : IntegrableOn F (Icc a b)
  · rw [integral_sub hF hI, h0', sub_zero]
  · have hF' : ¬ IntegrableOn (fun t => F t - chordFn R Γ u (γ m) (v m) t) (Icc a b) :=
      fun h => hF ((h.add hI).congr_fun (fun t _ => by simp) measurableSet_Icc)
    rw [integral_undef hF', integral_undef hF]

end MathlibExt.Analysis.Scattering.ChordNullSubCore3D
