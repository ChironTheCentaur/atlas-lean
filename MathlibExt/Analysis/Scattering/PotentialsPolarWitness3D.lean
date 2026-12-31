/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib
public import MathlibExt.Analysis.Scattering.PotentialsPolarCutoff3D

/-!
# A field meeting the hypotheses of `polar_dsF_mem_potSpace` (rung 3e-density)

`wfield ε w = β(x/ε) · gap w · e₀` is `C¹`, is zero where `x ≤ ε`, and satisfies
`‖v‖ ≤ gap` on the region. `x ‖v‖` and `dsF v` lie in `L²_F` because they vanish where `x < ε`
and are bounded on the compact set `{x ≥ ε, ‖Ψ w‖ ≤ r + η₂}`, which has finite measure
(`polar_witness`). On #1686's witness chart the field is nonzero at a point of the region
(`witness_field_ne_zero`), so the hypotheses of `polar_dsF_mem_potSpace` are met by a field that
is not zero (`witness_dsF_mem_potSpace`).

No mathematical novelty is claimed. The method follows P. Stefanov, G. Uhlmann, A. Vasy
(J. Anal. Math. 136 (2018), arXiv:1410.5145) and G. Uhlmann, A. Vasy (Invent. Math. 205 (2016))
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Real Metric
open scoped ContDiff ENNReal
open MathlibExt.Analysis.Scattering.ScatTensorDefs3D
open MathlibExt.Analysis.Scattering.PotentialsDensity3D
open MathlibExt.Analysis.Scattering.PotentialsCutoff3D
open MathlibExt.Analysis.Scattering.PotentialsPolarCutoff3D
open MathlibExt.Analysis.Scattering.PolarCapScatChart3D (xc s₀ polarCapChart Form3D Ψ
  contDiff_xc contDiff_Ψ)

namespace MathlibExt.Analysis.Scattering.PotentialsPolarWitness3D

variable {O : E3 ≃ₗᵢ[ℝ] E3} {rr d η η₂ : ℝ} {G : Form3D} {hs : 0 < s₀ rr d η}
  {hG : ThinCapDefs3D.SmoothMetric G}

/-- The field `β(x/ε) · gap · e₀`. -/
def wfield (O : E3 ≃ₗᵢ[ℝ] E3) (rr d η η₂ ε : ℝ) (w : E3) : Vec3C :=
  ((β (xc rr d η w / ε) * gap O rr d η η₂ w : ℝ) : ℂ) • EuclideanSpace.single 0 1

theorem contDiff_wfield (ε : ℝ) : ContDiff ℝ 1 (wfield O rr d η η₂ ε) :=
  (Complex.ofRealCLM.contDiff.comp ((contDiff_β.comp (contDiff_xc.div_const ε)).mul
    contDiff_gap)).smul contDiff_const

theorem norm_wfield (ε : ℝ) (w : E3) :
    ‖wfield O rr d η η₂ ε w‖ = |β (xc rr d η w / ε)| * |gap O rr d η η₂ w| := by
  simp [wfield, norm_smul]

theorem wfield_eq_zero {ε : ℝ} (hε : 0 < ε) {w : E3} (hw : xc rr d η w ≤ ε) :
    wfield O rr d η η₂ ε w = 0 := by
  simp [wfield, β_eq_zero ((div_le_one hε).2 hw)]

theorem tsupport_wfield_subset {ε : ℝ} (hε : 0 < ε) :
    tsupport (wfield O rr d η η₂ ε) ⊆ {w | ε ≤ xc rr d η w} :=
  closure_minimal (fun _ hw => not_lt.1 fun h => hw (wfield_eq_zero hε h.le))
    (isClosed_le continuous_const (contDiff_xc (n := 0)).continuous)

/-- **The field meets every hypothesis of `polar_dsF_mem_potSpace`, with `L = 1`.** -/
theorem polar_witness (hd : 0 < d) (hr : 0 < rr) (hη₂ : 0 ≤ η₂)
    (hc : (rr + η₂) ^ 2 < s₀ rr d η ^ 2 + d ^ 2 * rr ^ 2) (F q : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (∀ w ∈ (polarCapChart O rr d η η₂ G hs hG).region,
      ‖wfield O rr d η η₂ ε w‖ ≤ 1 * gap O rr d η η₂ w) ∧
    MemLp (fun w => xc rr d η w * ‖wfield O rr d η η₂ ε w‖) 2
      ((polarCapChart O rr d η η₂ G hs hG).measureF q) ∧
    MemLp ((polarCapChart O rr d η η₂ G hs hG).dsF F (wfield O rr d η η₂ ε)) 2
      ((polarCapChart O rr d η η₂ G hs hG).measureF q) := by
  set ch := polarCapChart O rr d η η₂ G hs hG with hch
  set ch' := polarCapChart O rr d η (η₂ + 1) G hs hG
  set v := wfield O rr d η η₂ ε
  have hv := contDiff_wfield (O := O) (rr := rr) (d := d) (η := η) (η₂ := η₂) ε
  obtain ⟨M, hM⟩ := exists_bound_closed (O := O) hs hd hr hη₂ hc
  set K : Set E3 := {w | ε ≤ xc rr d η w ∧ ‖Ψ O rr d η w‖ ≤ rr + η₂}
  have hKc : IsClosed K := (isClosed_le continuous_const (contDiff_xc (n := 0)).continuous).inter
    (isClosed_le (contDiff_Ψ (n := 0)).continuous.norm continuous_const)
  have hKk : IsCompact K := Metric.isCompact_of_isClosed_isBounded hKc
    ((isBounded_closedBall (x := (0 : E3)) (r := M)).subset fun w hw =>
      mem_closedBall_zero_iff.2 (hM w (hε.trans_le hw.1) hw.2))
  have hμ : ch.measureF q K < ⊤ := measureF_lt_top_of_xc q hKk fun w hw => hε.trans_le hw.1
  have hK' : K ⊆ ch'.region := fun w hw => ⟨hε.trans_le hw.1, by linarith [hw.2]⟩
  -- a function vanishing on the region where `x < ε` and bounded on `K` is in `L²`
  have key : ∀ {E : Type} [NormedAddCommGroup E] {f : E3 → E},
      AEStronglyMeasurable f (ch.measureF q) → ContinuousOn f K →
      (∀ w ∈ ch.region, xc rr d η w < ε → f w = 0) → MemLp f 2 (ch.measureF q) := by
    intro E _ f hfm hfc hf0
    obtain ⟨C, hC⟩ := hKk.exists_bound_of_continuousOn hfc
    refine MemLp.of_le (memLp_indicator_const 2 hKc.measurableSet.nullMeasurableSet C
      (Or.inr hμ.ne)) hfm ?_
    filter_upwards [ae_mem_region ch q] with w hw
    by_cases hx : xc rr d η w < ε
    · rw [hf0 w hw hx, norm_zero]; exact norm_nonneg _
    · have hwK : w ∈ K := ⟨not_lt.1 hx, hw.2.le⟩
      rw [indicator_of_mem hwK]
      exact (hC w hwK).trans (le_abs_self C |>.trans (Real.norm_eq_abs C).symm.le)
  refine ⟨fun w hw => ?_, ?_, ?_⟩
  · rw [norm_wfield, one_mul, abs_of_pos (gap_pos (hs := hs) (hG := hG) hw)]
    exact mul_le_of_le_one_left (gap_pos (hs := hs) (hG := hG) hw).le (abs_β_le _)
  · have hcont : Continuous fun w => xc rr d η w * ‖v w‖ :=
      (contDiff_xc (n := 0)).continuous.mul hv.continuous.norm
    exact key hcont.aestronglyMeasurable hcont.continuousOn fun w _ hx => by
      simp [v, wfield_eq_zero hε hx.le]
  · have hd' : ContinuousOn (ch.dsF F v) ch'.region := continuousOn_dsF ch' F hv
    exact key (aestronglyMeasurable_of_continuousOn ch q (continuousOn_dsF ch F hv))
      (hd'.mono hK') fun w _ hx => ch.dsF_eq_zero_of_notMem F fun h =>
        (not_le.2 hx) (tsupport_wfield_subset hε h)

/-- On the witness chart the field with `ε = 1/20` is nonzero at a point of the region. -/
theorem witness_field_ne_zero :
    (!₂[Real.log (20 / 19), 0, 0] : E3) ∈ PolarCapScatChart3D.witnessChart.region ∧
      wfield (LinearIsometryEquiv.refl ℝ E3) 1 1 (1 / 10) (1 / 10) (1 / 20)
        (!₂[Real.log (20 / 19), 0, 0] : E3) ≠ 0 := by
  have hmem := PolarCapScatChart3D.witness_mem_region
  refine ⟨hmem, fun h0 => ?_⟩
  have hx : xc 1 1 (1 / 10) (!₂[Real.log (20 / 19), 0, 0] : E3) = 1 / 10 := by
    have hexp : rexp ((!₂[Real.log (20 / 19), 0, 0] : E3) 0) = 20 / 19 := by
      simp [Real.exp_log (by norm_num : (0 : ℝ) < 20 / 19)]
    simp only [xc, hexp, s₀]; norm_num
  have hg := gap_pos (O := LinearIsometryEquiv.refl ℝ E3) (rr := 1) (d := 1) (η := 1 / 10)
    (η₂ := 1 / 10) (hs := PolarCapScatChart3D.s₀_witness)
    (hG := PolarCapScatChart3D.smoothMetric_euclid) hmem
  have hn := congrArg norm h0
  rw [norm_wfield, norm_zero, hx, β_eq_one (by norm_num), abs_one, one_mul,
    abs_of_pos hg] at hn
  exact hg.ne' hn

/-- **The headline applied to a nonzero field.** On the witness chart, the class of `dsF` of the
field (`ε = 1/20`) lies in `potSpace F q`. -/
theorem witness_dsF_mem_potSpace (F q : ℝ) :
    (polar_witness (O := LinearIsometryEquiv.refl ℝ E3) (hs := PolarCapScatChart3D.s₀_witness)
      (hG := PolarCapScatChart3D.smoothMetric_euclid) one_pos one_pos (by norm_num)
      ScatKornPolarFeed3D.witness_hc F q (ε := 1 / 20) (by norm_num)).2.2.toLp _ ∈
      PolarCapScatChart3D.witnessChart.potSpace F q :=
  polar_dsF_mem_potSpace one_pos one_pos (by norm_num) ScatKornPolarFeed3D.witness_hc F q
    (contDiff_wfield _) _ (polar_witness one_pos one_pos (by norm_num)
      ScatKornPolarFeed3D.witness_hc F q (by norm_num)).2.1
    (polar_witness one_pos one_pos (by norm_num) ScatKornPolarFeed3D.witness_hc F q
      (by norm_num)).1

end MathlibExt.Analysis.Scattering.PotentialsPolarWitness3D
