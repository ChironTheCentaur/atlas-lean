/-
Copyright (c) 2027 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.GlobalTensorRigidity3D
public import MathlibExt.Analysis.Scattering.ChordNullSubCore3D

/-!
# C1 of `nullSub` for the shell: `d^s u` of a boundary-class field is in the null subspace

`ShellData.nullSub_nullS`: for a smooth metric `G`, a field `u` of the shell's boundary class
(`shellBdry M (ball 0 R)`) and `f` with the layer data and the support condition (`D.nullS f σ`),
`f - dsE G u` has them too. This is `TensorRigidityInputs.nullSub` for `nullF := D.nullS`.

All analysis is in `ChordNullSubCore3D` (mathlib-level, gated). This file only translates:
`dsE G = dsF (chrBil G)` (`rfl`), `IsGGeodesicOn G → IsGeodOn (chrBil G)` (`chrBil_apply`),
`shellBdry` to the core's hypotheses (`L2Loc` on the compact `‖z‖ ≤ R₀`, `AdmE`'s weak gradient).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.ChordNullSubShell3D

open MeasureTheory Set Filter Metric
open MathlibExt.Analysis.Scattering
open MathlibExt.Analysis.Scattering.ScatTensorDefs3D (E3 Sym6)
open MathlibExt.Analysis.Scattering.GlobalTensorRigidity3D

/-- The geodesic equation in coordinates is `v̇ = -Γ(v, v)` for a bilinear `Γ` with those
coordinates. -/
theorem toLp_neg_eq_neg_bil (B : E3 →L[ℝ] E3 →L[ℝ] E3) (c : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (hB : ∀ u w : E3, B u w = ∑ k, ∑ i, ∑ j, (c k i j * u i * w j) • ChordSymPair3D.eb k)
    (v : E3) :
    WithLp.toLp 2 (fun k => -∑ i, ∑ j, c k i j * v i * v j) = -B v v := by
  rw [hB]
  ext l
  simp [ChordSymPair3D.eb, Pi.single_apply]

/-- A `G`-geodesic in coordinates is a `chrBil G`-geodesic. -/
theorem isGeodOn_of_isGGeodesicOn {G : PolarCapScatChart3D.Form3D} {γ v : ℝ → E3} {a b : ℝ}
    (h : ShellGlobalChart3D.IsGGeodesicOn G γ v a b) :
    ChordFTCWeak3D.IsGeodOn (ShellGlobalChart3D.chrBil G) γ v a b := fun t ht => by
  refine ⟨(h t ht).1, ?_⟩
  have e := toLp_neg_eq_neg_bil (ShellGlobalChart3D.chrBil G (γ t))
    (PolarCapScatChart3D.chr G (γ t)) (ShellGlobalChart3D.chrBil_apply G (γ t)) (v t)
  rw [← e]
  exact (h t ht).2

/-- `dsE G` is the core's `dsF (chrBil G)`. -/
theorem dsE_eq_dsF (G : PolarCapScatChart3D.Form3D) (u : E3 → UCOnTau3D.EField) :
    dsE G u = ChordNullSubCore3D.dsF (ShellGlobalChart3D.chrBil G) u := by
  funext z
  rfl

/-- **C1: `nullSub` for the shell's layer data with support.** -/
theorem ShellData.nullSub_nullS {R : ℝ} {G : PolarCapScatChart3D.Form3D} (D : ShellData R G)
    (hG : ThinCapDefs3D.SmoothMetric G) {f : E3 → Sym6} (u : E3 → UCOnTau3D.EField) (σ : ℝ)
    (hu : D.bdry u) (hf : D.nullS f σ) : D.nullS (f - D.ds u) σ := by
  obtain ⟨⟨⟨hfm, hfL⟩, hfs, hfc⟩, hfs'⟩ := hf
  have hΓ : Continuous (ShellGlobalChart3D.chrBil G) :=
    (ShellGlobalChart3D.contDiff_chrBil hG).continuous
  have hR : D.R₀ < R := D.R₀_lt
  have hKc : IsCompact (closedBall (0 : E3) D.R₀) := isCompact_closedBall _ _
  have hKs : closedBall (0 : E3) D.R₀ ⊆ ball 0 R := closedBall_subset_ball hR
  have h0 : ∀ᵐ z ∂volume, z ∉ closedBall (0 : E3) D.R₀ → u z = 0 := by
    filter_upwards [hu.1] with z hz hzK
    exact hz fun hM => hzK (D.Mset_sub hM)
  have h01 : ∀ᵐ z ∂volume, z ∉ closedBall (0 : E3) D.R₀ → (u z).1 = 0 := by
    filter_upwards [h0] with z hz hzK
    simp [hz hzK]
  have h02 : ∀ᵐ z ∂volume, z ∉ closedBall (0 : E3) D.R₀ → (u z).2 = 0 := by
    filter_upwards [h0] with z hz hzK
    simp [hz hzK]
  have hm : AEStronglyMeasurable u volume :=
    (ChordNullSubCore3D.aestronglyMeasurable_of_locInt hR h01 hu.2.1.1).prodMk
      (ChordNullSubCore3D.aestronglyMeasurable_of_locInt hR h02 hu.2.1.2.1)
  have hds : D.ds u = ChordNullSubCore3D.dsF (ShellGlobalChart3D.chrBil G) u := dsE_eq_dsF G u
  have hsupp : ∀ᵐ z ∂volume, z ∉ D.Mset → (f - D.ds u) z = 0 := by
    filter_upwards [hfs, D.ds_eq_zero_off hu] with z h1 h2 hz
    rw [Pi.sub_apply, h1 hz, h2 hz, sub_zero]
  refine ⟨⟨⟨?_, ?_⟩, hsupp, ?_⟩, hsupp⟩
  · rw [hds]
    exact hfm.sub (ChordNullSubCore3D.aestronglyMeasurable_dsF hΓ hm)
  · rw [hds]
    exact hfL.sub ((ChordNullSubCore3D.memLp_dsF hΓ hKc (hu.2.2.1 _ hKc hKs)
      (hu.2.2.2 _ hKc hKs)).mono_measure (Measure.restrict_mono D.Mset_sub le_rfl))
  · intro Λ _ fl
    haveI := fl.sFinite
    filter_upwards [hfc Λ fl, ChordNullSubCore3D.ae_chord_sub fl.ν fl.γ fl.vel fl.measurable_γ
      fl.measurable_vel fl.density hΓ (chrBil_symm hG) hR h0
      (hu.2.1.1.integrableOn_compact_subset hKs hKc)
      (hu.2.1.2.1.integrableOn_compact_subset hKs hKc) hu.2.1.2.2] with m hm1 hm2 a b hch
    have h1 := hm1 a b hch
    have h2 := hm2 a b hch.1 (isGeodOn_of_isGGeodesicOn hch.2.1) hch.2.2.1 hch.2.2.2 f
    rw [hds]
    exact h2.trans h1

end MathlibExt.Analysis.Scattering.ChordNullSubShell3D
