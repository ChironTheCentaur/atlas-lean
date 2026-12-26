/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticQBlockR3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticPhiSup3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticQPhaseAvgL23D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticQPhaseData3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticPhaseFrame3D

/-!
# The phase sizes of the q step in the `L²` size of the potential difference

Row q3 (e) of Haberman's Theorem A (ms9/QPHASE_AVG.md). The q block
`UnboundedMagneticQRateSplit3D.habStep6Bound_rate_split` takes three phase sizes of
`qGsA2 P₁ P₂ ψ N U = ψ · ∑ⱼ (U(e₁+ie₂))ⱼ · Re P_{≤N}(Aⱼ)` (difference of the pair):
the sup `Sφ` (from `UnboundedMagneticPhaseGs3D.norm_cauchyPhase_gs_le`), the `L¹` size `Lφ`
and the frame average `mφ` of the phase energy `qWphi`. Here, with `Hⱼ = potDiff P₁ P₂ j`:

* `qGsA2_eq_trm`: `qGsA2 P₁ P₂ ψ N U = ∑ⱼ (U(e₁+ie₂))ⱼ · trm ψ lpKerS N Hⱼ` (a low pass of a real
  function is real, and the low pass is linear);
* `integral_norm_qGsA2_le`: `∫ |qGsA2 U| ≤ 2 |B̄₁|^{1/2} ‖κ‖₁ ∑ⱼ ‖Hⱼ‖₂` on every frame;
* `measurable_qWphi`: the phase energy is measurable in the frame;
* `lintegral_qWphi_le`: `∫_U qWphi U ≤ Cφ (h1Bound N + 1) ∑ⱼ ‖Hⱼ‖₂²` for `N ≥ 1`
  (Lemma h1 at `Λ = N` with the `L²` sizes of `QPhaseData3D`);
* `norm_cauchyPhase_qGsA2_le`: `Sφ` in the `qGsA2` notation.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticQPhaseRate3D

open MeasureTheory Filter Metric Set
open scoped ENNReal SchwartzMap LineDeriv
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPhase3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanDyadicSlob3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticFrameAvg3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQPhaseAvg3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQPhaseAvgL23D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQPhaseData3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticPhiSup3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJIdentity3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQBlockR3D
open MathlibExt.Analysis.Scattering.HabermanLemmaH1
open MathlibExt.Analysis.Scattering.UnboundedMagneticEskinRalston3D

/-- The phase datum of component `j`: `ψ · P_{≤N} Hⱼ`. -/
def qG (P₁ P₂ : MagPot) (ψ : R3 → ℂ) (N : ℝ) (j : Fin 3) : R3 → ℂ :=
  trm ψ lpKerS N (potDiff P₁ P₂ j)

theorem integrable_potDiff {P₁ P₂ : MagPot} (hA₁ : ∀ j, Integrable (fun y => (P₁.A j y : ℂ)))
    (hA₂ : ∀ j, Integrable (fun y => (P₂.A j y : ℂ))) (j : Fin 3) :
    Integrable (potDiff P₁ P₂ j) :=
  (hA₁ j).sub (hA₂ j)

/-- **The phase datum is a frame sum of `ψ · P_{≤N} Hⱼ`.** -/
theorem qGsA2_eq_trm {P₁ P₂ : MagPot} (hA₁ : ∀ j, Integrable (fun y => (P₁.A j y : ℂ)))
    (hA₂ : ∀ j, Integrable (fun y => (P₂.A j y : ℂ))) (ψ : R3 → ℂ) {N : ℝ} (hN : 0 < N)
    (U : Rot) : qGsA2 P₁ P₂ ψ N U = fun x => ∑ j, rotFrameZ U j * qG P₁ P₂ ψ N j x := by
  funext x
  simp only [qGsA2, qG, trm, ofReal_re_lpLow]
  rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [lpLow_eq_convK hN (hA₁ j), lpLow_eq_convK hN (hA₂ j)]
  have e : convK (dil N lpKerS) (fun y => (P₁.A j y : ℂ)) x -
      convK (dil N lpKerS) (fun y => (P₂.A j y : ℂ)) x = convK (dil N lpKerS) (potDiff P₁ P₂ j) x := by
    unfold convK potDiff
    rw [← integral_sub (integrable_dil_mul lpKerS hN (hA₁ j) x)
      (integrable_dil_mul lpKerS hN (hA₂ j) x)]
    congr 1; funext z; ring
  rw [← mul_sub, e]; ring

theorem contDiff_qG {P₁ P₂ : MagPot} (hA₁ : ∀ j, Integrable (fun y => (P₁.A j y : ℂ)))
    (hA₂ : ∀ j, Integrable (fun y => (P₂.A j y : ℂ))) {ψ : R3 → ℂ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) {N : ℝ} (hN : 0 < N) (j : Fin 3) :
    ContDiff ℝ (⊤ : ℕ∞) (qG P₁ P₂ ψ N j) :=
  hψ.mul (contDiff_convK_dil hN (integrable_potDiff hA₁ hA₂ j) lpKerS)

theorem qG_eq_zero {P₁ P₂ : MagPot} {ψ : R3 → ℂ} (hψs : ∀ x, 1 < ‖x‖ → ψ x = 0) (N : ℝ)
    (j : Fin 3) (z : R3) (hz : 1 < ‖z‖) : qG P₁ P₂ ψ N j z = 0 := by
  simp [qG, trm, hψs z hz]


theorem continuous_qG {P₁ P₂ : MagPot} (hA₁ : ∀ j, Integrable (fun y => (P₁.A j y : ℂ)))
    (hA₂ : ∀ j, Integrable (fun y => (P₂.A j y : ℂ))) {ψ : R3 → ℂ} (hψc : Continuous ψ)
    {N : ℝ} (hN : 0 < N) (j : Fin 3) : Continuous (qG P₁ P₂ ψ N j) :=
  hψc.mul (continuous_convK_dil lpKerS hN (integrable_potDiff hA₁ hA₂ j))

theorem integrable_qG {P₁ P₂ : MagPot} (hA₁ : ∀ j, Integrable (fun y => (P₁.A j y : ℂ)))
    (hA₂ : ∀ j, Integrable (fun y => (P₂.A j y : ℂ))) {ψ : R3 → ℂ} (hψc : Continuous ψ)
    (hψs : ∀ x, 1 < ‖x‖ → ψ x = 0) {N : ℝ} (hN : 0 < N) (j : Fin 3) :
    Integrable (qG P₁ P₂ ψ N j) :=
  (continuous_qG hA₁ hA₂ hψc hN j).integrable_of_hasCompactSupport
    (hasCompactSupport_of_radius (qG_eq_zero hψs N j))

/-- The `L²` size of `ψ · P_{≤N} Hⱼ`. -/
theorem eLpNorm_qG_le {P₁ P₂ : MagPot} (hA₁ : ∀ j, Integrable (fun y => (P₁.A j y : ℂ)))
    (hA₂ : ∀ j, Integrable (fun y => (P₂.A j y : ℂ))) {ψ : R3 → ℂ} (hψc : Continuous ψ)
    (hψ1 : ∀ x, ‖ψ x‖ ≤ 1) {N : ℝ} (hN : 0 < N) (j : Fin 3) :
    eLpNorm (qG P₁ P₂ ψ N j) 2 volume ≤
      ENNReal.ofReal (∫ z, ‖lpKerS z‖) * eLpNorm (potDiff P₁ P₂ j) 2 volume := by
  have h := eLpNorm_trm_two_le hψc hψ1 lpKerS hN (integrable_potDiff hA₁ hA₂ j)
  rw [ENNReal.ofReal_one, one_mul] at h
  exact h

/-- **The `L¹` size of a phase datum** from the `L²` size of `Hⱼ` (support in `B̄₁`). -/
theorem integral_norm_qG_le {P₁ P₂ : MagPot} (hA₁ : ∀ j, Integrable (fun y => (P₁.A j y : ℂ)))
    (hA₂ : ∀ j, Integrable (fun y => (P₂.A j y : ℂ))) {ψ : R3 → ℂ} (hψc : Continuous ψ)
    (hψ1 : ∀ x, ‖ψ x‖ ≤ 1) (hψs : ∀ x, 1 < ‖x‖ → ψ x = 0) {N : ℝ} (hN : 0 < N) (j : Fin 3)
    (hH : eLpNorm (potDiff P₁ P₂ j) 2 volume ≠ ⊤) :
    ∫ z, ‖qG P₁ P₂ ψ N j z‖ ≤
      (volume (closedBall (0 : R3) 1)).toReal ^ (1 / 2 : ℝ) * (∫ z, ‖lpKerS z‖) *
        (eLpNorm (potDiff P₁ P₂ j) 2 volume).toReal := by
  set f := qG P₁ P₂ ψ N j with hf_def
  have hfc : Continuous f := continuous_qG hA₁ hA₂ hψc hN j
  set μ1 : Measure R3 := volume.restrict (closedBall (0 : R3) 1) with hμ1
  have hvol : volume (closedBall (0 : R3) 1) ≠ ⊤ := measure_closedBall_lt_top.ne
  have : IsFiniteMeasure μ1 := isFiniteMeasure_restrict.2 hvol
  have e1 : ∫ z, ‖f z‖ = ∫ z in closedBall (0 : R3) 1, ‖f z‖ := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_).symm
    have hz' : 1 < ‖z‖ := by simpa [mem_closedBall_zero_iff, not_le] using hz
    simp [hf_def, qG_eq_zero hψs N j z hz']
  have e2 : ∫ z in closedBall (0 : R3) 1, ‖f z‖ = (eLpNorm f 1 μ1).toReal := by
    rw [eLpNorm_one_eq_lintegral_eNorm, integral_norm_eq_lintegral_eNorm (μ := μ1) hfc.aestronglyMeasurable]
    exact hfc.aestronglyMeasurable
  have h12 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μ1) (p := 1) (q := 2)
    (by norm_num) hfc.aestronglyMeasurable
  rw [show ((1 : ℝ≥0∞)).toReal = 1 from rfl, show ((2 : ℝ≥0∞)).toReal = 2 from rfl,
    show (1 / (1 : ℝ) - 1 / 2 : ℝ) = 1 / 2 by norm_num, Measure.restrict_apply_univ] at h12
  have h2 : eLpNorm f 2 μ1 ≤ eLpNorm f 2 volume :=
    eLpNorm_mono_measure _ Measure.restrict_le_self
  have hfin : eLpNorm (potDiff P₁ P₂ j) 2 volume =
      ENNReal.ofReal (eLpNorm (potDiff P₁ P₂ j) 2 volume).toReal := (ENNReal.ofReal_toReal hH).symm
  have hv : volume (closedBall (0 : R3) 1) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal ((volume (closedBall (0 : R3) 1)).toReal ^ (1 / 2 : ℝ)) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num),
      ENNReal.ofReal_toReal hvol]
  have hk0 : 0 ≤ ∫ z, ‖lpKerS z‖ := integral_nonneg fun _ => norm_nonneg _
  have hall : eLpNorm f 1 μ1 ≤ ENNReal.ofReal ((volume (closedBall (0 : R3) 1)).toReal ^ (1 / 2 : ℝ) *
      (∫ z, ‖lpKerS z‖) * (eLpNorm (potDiff P₁ P₂ j) 2 volume).toReal) := by
    refine h12.trans ?_
    rw [hv, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ← hfin, mul_comm,
      mul_assoc]
    gcongr
    exact h2.trans (eLpNorm_qG_le hA₁ hA₂ hψc hψ1 hN j)
  rw [e1, e2]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hall

/-- The constant of the `L¹` size of the phase. -/
def qLphiC : ℝ := 2 * ((volume (closedBall (0 : R3) 1)).toReal ^ (1 / 2 : ℝ) * (∫ z, ‖lpKerS z‖))

theorem qLphiC_nonneg : 0 ≤ qLphiC := by
  unfold qLphiC
  have : 0 ≤ ∫ z, ‖lpKerS z‖ := integral_nonneg fun _ => norm_nonneg _
  positivity

/-- **`Lφ`: `∫ |qGsA2 U| ≤ qLphiC ∑ⱼ ‖Hⱼ‖₂` on every frame.** -/
theorem integral_norm_qGsA2_le {P₁ P₂ : MagPot} (hA₁ : ∀ j, Integrable (fun y => (P₁.A j y : ℂ)))
    (hA₂ : ∀ j, Integrable (fun y => (P₂.A j y : ℂ))) {ψ : R3 → ℂ} (hψc : Continuous ψ)
    (hψ1 : ∀ x, ‖ψ x‖ ≤ 1) (hψs : ∀ x, 1 < ‖x‖ → ψ x = 0) {N : ℝ} (hN : 0 < N)
    (hH : ∀ j, eLpNorm (potDiff P₁ P₂ j) 2 volume ≠ ⊤) (U : Rot) :
    ∫ z, ‖qGsA2 P₁ P₂ ψ N U z‖ ≤
      qLphiC * ∑ j, (eLpNorm (potDiff P₁ P₂ j) 2 volume).toReal := by
  rw [qGsA2_eq_trm hA₁ hA₂ ψ hN U]
  have hint := integrable_qG hA₁ hA₂ hψc hψs hN
  calc ∫ z, ‖∑ j, rotFrameZ U j * qG P₁ P₂ ψ N j z‖
      ≤ ∫ z, ∑ j, 2 * ‖qG P₁ P₂ ψ N j z‖ := by
        refine integral_mono ((integrable_finsetSum _ fun j _ =>
          (hint j).const_mul (rotFrameZ U j)).norm)
          (integrable_finsetSum _ fun j _ => (hint j).norm.const_mul 2) fun z => ?_
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (rotFrameZ_norm_le U j) (norm_nonneg _)
    _ = ∑ j, 2 * ∫ z, ‖qG P₁ P₂ ψ N j z‖ := by
        rw [integral_finsetSum _ fun j _ => (hint j).norm.const_mul 2]
        simp only [integral_const_mul]
    _ ≤ ∑ j, 2 * ((volume (closedBall (0 : R3) 1)).toReal ^ (1 / 2 : ℝ) * (∫ z, ‖lpKerS z‖) *
          (eLpNorm (potDiff P₁ P₂ j) 2 volume).toReal) := by
        gcongr with j
        exact integral_norm_qG_le hA₁ hA₂ hψc hψ1 hψs hN j (hH j)
    _ = qLphiC * ∑ j, (eLpNorm (potDiff P₁ P₂ j) 2 volume).toReal := by
        rw [qLphiC, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring

theorem continuous_rotFrameZ' (j : Fin 3) : Continuous fun U : Rot => rotFrameZ U j := by
  unfold rotFrameZ
  exact (Complex.continuous_ofReal.comp
      ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp (continuous_rotU_apply (bv 0)))).add
    (continuous_const.mul (Complex.continuous_ofReal.comp
      ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp (continuous_rotU_apply (bv 1)))))

/-- The integrand of `qWphi` as a frame sum of the `G j` phases. -/
theorem pd_cauchyPhase_qGsA2 {P₁ P₂ : MagPot} (hA₁ : ∀ j, Integrable (fun y => (P₁.A j y : ℂ)))
    (hA₂ : ∀ j, Integrable (fun y => (P₂.A j y : ℂ))) {ψ : R3 → ℂ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψs : ∀ x, 1 < ‖x‖ → ψ x = 0) {N : ℝ} (hN : 0 < N)
    (U : Rot) (i : Fin 3) (x : R3) :
    pd i (cauchyPhase (rotFrameZ U) (qGsA2 P₁ P₂ ψ N U)) x =
      ∑ j, rotFrameZ U j * cauchyPhase (rotFrameZ U) (pd i (qG P₁ P₂ ψ N j)) x := by
  rw [qGsA2_eq_trm hA₁ hA₂ ψ hN U,
    pd_cauchyPhase_frameSum (contDiff_qG hA₁ hA₂ hψ hN) (fun j => qG_eq_zero hψs N j) U i x]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pd_cauchyPhase (isUnitCR_rotFrameZ U) (contDiff_qG hA₁ hA₂ hψ hN j)
    (hasCompactSupport_of_radius (qG_eq_zero hψs N j)) i]

theorem measurable_qWphi_i {P₁ P₂ : MagPot} (hA₁ : ∀ j, Integrable (fun y => (P₁.A j y : ℂ)))
    (hA₂ : ∀ j, Integrable (fun y => (P₂.A j y : ℂ))) {ψ : R3 → ℂ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψs : ∀ x, 1 < ‖x‖ → ψ x = 0) {N : ℝ} (hN : 0 < N)
    (i : Fin 3) :
    Measurable fun U : Rot => ∫⁻ x in closedBall (0 : R3) 1,
      ‖pd i (cauchyPhase (rotFrameZ U) (qGsA2 P₁ P₂ ψ N U)) x‖ₑ ^ 2 := by
  simp only [pd_cauchyPhase_qGsA2 hA₁ hA₂ hψ hψs hN]
  have hc : Continuous fun p : Rot × R3 =>
      ∑ j, rotFrameZ p.1 j * cauchyPhase (rotFrameZ p.1) (pd i (qG P₁ P₂ ψ N j)) p.2 :=
    continuous_finsetSum _ fun j _ => ((continuous_rotFrameZ' j).comp continuous_fst).mul
      (continuous_cauchyPhase_rot (UnboundedMagneticQPhaseAvg3D.continuous_pd (contDiff_qG hA₁ hA₂ hψ hN j) i)
        (pd_eq_zero_of_radius (qG_eq_zero hψs N j) i))
  exact (hc.measurable.eNorm.pow_const 2).lintegral_prod_right'

/-- **The phase energy is measurable in the frame.** -/
theorem measurable_qWphi {P₁ P₂ : MagPot} (hA₁ : ∀ j, Integrable (fun y => (P₁.A j y : ℂ)))
    (hA₂ : ∀ j, Integrable (fun y => (P₂.A j y : ℂ))) {ψ : R3 → ℂ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψs : ∀ x, 1 < ‖x‖ → ψ x = 0) {N : ℝ} (hN : 0 < N) :
    Measurable (qWphi P₁ P₂ ψ N) := by
  unfold qWphi
  exact Finset.measurable_sum _ fun i _ => measurable_qWphi_i hA₁ hA₂ hψ hψs hN i


theorem eLpNorm_two_sq_eq' {f : R3 → ℂ} (hf : AEStronglyMeasurable f volume) :
    eLpNorm f 2 volume ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : NNReal)) two_ne_zero hf
  have e : ((2 : NNReal) : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
  simp only [e, ENNReal.rpow_natCast] at h
  exact h

theorem h1Bound_nonneg' (r : ℝ) : 0 ≤ h1Bound r := by
  rw [h1Bound_eq]
  have hK := h1K_pos
  have hl : 0 ≤ Real.log (1 + r ^ 2 * kapK0 ^ 2 / kapK1 ^ 2) :=
    Real.log_nonneg (by have : 0 ≤ r ^ 2 * kapK0 ^ 2 / kapK1 ^ 2 := by positivity
                        linarith)
  positivity

/-- The `L¹` norm of the low-pass kernel. -/
def kq0 : ℝ := ∫ z, ‖lpKerS z‖

/-- The `L¹` norm of a derivative of the low-pass kernel. -/
def kqd (k : Fin 3) : ℝ := ∫ z, ‖(∂_{ev k} lpKerS : 𝓢(R3, ℂ)) z‖

theorem kq0_nonneg : 0 ≤ kq0 := integral_nonneg fun _ => norm_nonneg _

theorem kqd_nonneg (k : Fin 3) : 0 ≤ kqd k := integral_nonneg fun _ => norm_nonneg _

/-- The constant of the frame-averaged phase energy. -/
def qPhiC (Bd : ℝ) : ℝ :=
  36 * (kq0 ^ 2 + h1K * (4 * Real.pi ^ 2)⁻¹ * ∑ k : Fin 3, (2 * Bd ^ 2 * kq0 ^ 2 + 2 * kqd k ^ 2))

theorem qPhiC_nonneg (Bd : ℝ) : 0 ≤ qPhiC Bd := by
  unfold qPhiC
  have := h1K_pos
  have : 0 ≤ ∑ k : Fin 3, (2 * Bd ^ 2 * kq0 ^ 2 + 2 * kqd k ^ 2) :=
    Finset.sum_nonneg fun k _ => by positivity
  positivity

/-- One derivative term: `(h1K/N²)(Bd k₀ x + N k_k x)² ≤ h1K (2Bd²k₀² + 2k_k²) x²` for `N ≥ 1`. -/
theorem pd_term_le {N Bd a b x : ℝ} (hN : 1 ≤ N) :
    h1K / N ^ 2 * (Bd * (a * x) + N * (b * x)) ^ 2 ≤
      h1K * (2 * Bd ^ 2 * a ^ 2 + 2 * b ^ 2) * x ^ 2 := by
  have hK := h1K_pos
  have hN2 : 1 ≤ N ^ 2 := by nlinarith
  have hN2p : 0 < N ^ 2 := by linarith
  have h1 : (Bd * (a * x) + N * (b * x)) ^ 2 ≤ 2 * (Bd * a * x) ^ 2 + 2 * N ^ 2 * (b * x) ^ 2 := by
    nlinarith [sq_nonneg (Bd * (a * x) - N * (b * x))]
  have h2 : 2 * (Bd * a * x) ^ 2 + 2 * N ^ 2 * (b * x) ^ 2 ≤
      N ^ 2 * ((2 * Bd ^ 2 * a ^ 2 + 2 * b ^ 2) * x ^ 2) := by
    have : 0 ≤ (Bd * a * x) ^ 2 := sq_nonneg _
    nlinarith
  rw [div_mul_eq_mul_div, div_le_iff₀ hN2p]
  calc h1K * (Bd * (a * x) + N * (b * x)) ^ 2
      ≤ h1K * (N ^ 2 * ((2 * Bd ^ 2 * a ^ 2 + 2 * b ^ 2) * x ^ 2)) :=
        mul_le_mul_of_nonneg_left (h1.trans h2) hK.le
    _ = h1K * (2 * Bd ^ 2 * a ^ 2 + 2 * b ^ 2) * x ^ 2 * N ^ 2 := by ring

/-- **`mφ`: the frame average of the phase energy** in the `L²` sizes of the `Hⱼ`:
`∫_U qWphi U ≤ qPhiC Bd · (h1Bound N + 1) · ∑ⱼ ‖Hⱼ‖₂²`, for `N ≥ 1` and `|∂ᵢψ| ≤ Bd`. -/
theorem lintegral_qWphi_le {P₁ P₂ : MagPot} (hA₁ : ∀ j, Integrable (fun y => (P₁.A j y : ℂ)))
    (hA₂ : ∀ j, Integrable (fun y => (P₂.A j y : ℂ))) {ψ : R3 → ℂ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψ1 : ∀ x, ‖ψ x‖ ≤ 1) {Bd : ℝ}
    (hψd : ∀ i x, ‖pd i ψ x‖ ≤ Bd) (hψs : ∀ x, 1 < ‖x‖ → ψ x = 0) {N : ℝ} (hN : 1 ≤ N)
    (hH : ∀ j, eLpNorm (potDiff P₁ P₂ j) 2 volume ≠ ⊤) :
    ∫⁻ U, qWphi P₁ P₂ ψ N U ∂rotRho ≤
      ENNReal.ofReal (qPhiC Bd * (h1Bound N + 1) *
        ∑ j, (eLpNorm (potDiff P₁ P₂ j) 2 volume).toReal ^ 2) := by
  have hN0 : 0 < N := by linarith
  have hBd : 0 ≤ Bd := (norm_nonneg _).trans (hψd 0 0)
  set x : Fin 3 → ℝ := fun j => (eLpNorm (potDiff P₁ P₂ j) 2 volume).toReal with hx_def
  have hx0 : ∀ j, 0 ≤ x j := fun j => ENNReal.toReal_nonneg
  have he : ∀ j, eLpNorm (potDiff P₁ P₂ j) 2 volume = ENNReal.ofReal (x j) := fun j =>
    (ENNReal.ofReal_toReal (hH j)).symm
  have hk0 := kq0_nonneg
  have hG2 : ∀ j, ∫⁻ y, ‖qG P₁ P₂ ψ N j y‖ₑ ^ 2 ≤ ENNReal.ofReal ((kq0 * x j) ^ 2) := fun j => by
    rw [← eLpNorm_two_sq_eq' (continuous_qG hA₁ hA₂ hψ.continuous hN0 j).aestronglyMeasurable,
      ENNReal.ofReal_pow (by positivity)]
    have h := eLpNorm_qG_le hA₁ hA₂ hψ.continuous hψ1 hN0 j
    rw [show (∫ z, ‖lpKerS z‖) = kq0 from rfl, he j, ← ENNReal.ofReal_mul hk0] at h
    exact pow_le_pow_left₀ (by positivity) h 2
  have hP2 : ∀ j k, ∫⁻ y, ‖pd k (qG P₁ P₂ ψ N j) y‖ₑ ^ 2 ≤
      ENNReal.ofReal ((Bd * (kq0 * x j) + N * (kqd k * x j)) ^ 2) := fun j k => by
    have hd : AEStronglyMeasurable (pd k (qG P₁ P₂ ψ N j)) volume :=
      (UnboundedMagneticQPhaseAvg3D.continuous_pd (contDiff_qG hA₁ hA₂ hψ hN0 j) k).aestronglyMeasurable
    rw [← eLpNorm_two_sq_eq' hd, ENNReal.ofReal_pow (by have := kqd_nonneg k; positivity)]
    have h := eLpNorm_pd_trm_two_le hψ hψ1 (hψd k) lpKerS hN0 (integrable_potDiff hA₁ hA₂ j)
    rw [show (∫ z, ‖lpKerS z‖) = kq0 from rfl,
      show (∫ z, ‖(∂_{ev k} lpKerS : 𝓢(R3, ℂ)) z‖) = kqd k from rfl,
      he j, ENNReal.ofReal_one, one_mul, ← ENNReal.ofReal_mul hk0,
      ← ENNReal.ofReal_mul (kqd_nonneg k), ← ENNReal.ofReal_mul hBd, ← ENNReal.ofReal_mul hN0.le,
      ← ENNReal.ofReal_add (by positivity) (by have := kqd_nonneg k; positivity)] at h
    exact pow_le_pow_left₀ (by positivity) h 2
  have hc : (1 * N ^ (2 * (1 : ℝ))) = N ^ 2 := by
    rw [one_mul, mul_one, Real.rpow_two]
  set r : Fin 3 → ℝ := fun j => h1Bound N * (kq0 * x j) ^ 2 + h1K / N ^ 2 *
    ((4 * Real.pi ^ 2)⁻¹ * ∑ k, (Bd * (kq0 * x j) + N * (kqd k * x j)) ^ 2) with hr_def
  have hh1 := h1Bound_nonneg' N
  have hK := h1K_pos
  have hr0 : ∀ j, 0 ≤ r j := fun j => by
    have : 0 ≤ ∑ k, (Bd * (kq0 * x j) + N * (kqd k * x j)) ^ 2 :=
      Finset.sum_nonneg fun k _ => sq_nonneg _
    have : 0 ≤ h1K / N ^ 2 := by positivity
    simp only [hr_def]
    exact add_nonneg (mul_nonneg hh1 (sq_nonneg _)) (by positivity)
  have hi : ∀ i : Fin 3, ∫⁻ U, (∫⁻ y in closedBall (0 : R3) 1,
      ‖pd i (cauchyPhase (rotFrameZ U) (qGsA2 P₁ P₂ ψ N U)) y‖ₑ ^ 2) ∂rotRho ≤
      ENNReal.ofReal (12 * ∑ j, r j) := fun i => by
    simp only [qGsA2_eq_trm hA₁ hA₂ ψ hN0]
    refine (lintegral_pd_frameSum_le_L2 (contDiff_qG hA₁ hA₂ hψ hN0)
      (fun j => qG_eq_zero hψs N j) i hN0).trans ?_
    rw [hc]
    calc 12 * ∑ j, (ENNReal.ofReal (h1Bound N) * (∫⁻ y, ‖qG P₁ P₂ ψ N j y‖ₑ ^ 2) +
          ENNReal.ofReal (h1K / N ^ 2) * (ENNReal.ofReal ((4 * Real.pi ^ 2)⁻¹) *
            ∑ k, ∫⁻ y, ‖pd k (qG P₁ P₂ ψ N j) y‖ₑ ^ 2))
        ≤ 12 * ∑ j, (ENNReal.ofReal (h1Bound N) * ENNReal.ofReal ((kq0 * x j) ^ 2) +
          ENNReal.ofReal (h1K / N ^ 2) * (ENNReal.ofReal ((4 * Real.pi ^ 2)⁻¹) *
            ∑ k, ENNReal.ofReal ((Bd * (kq0 * x j) + N * (kqd k * x j)) ^ 2))) := by
          gcongr with j _ k
          · exact hG2 j
          · exact hP2 j k
      _ = ENNReal.ofReal (12 * ∑ j, r j) := by
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,
            ENNReal.ofReal_sum_of_nonneg fun j _ => hr0 j]
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          have hs0 : 0 ≤ ∑ k, (Bd * (kq0 * x j) + N * (kqd k * x j)) ^ 2 :=
            Finset.sum_nonneg fun k _ => sq_nonneg _
          simp only [hr_def]
          rw [ENNReal.ofReal_add (mul_nonneg hh1 (sq_nonneg _)) (by positivity),
            ENNReal.ofReal_mul hh1, ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_sum_of_nonneg fun k _ => sq_nonneg _]
  have hm := measurable_qWphi_i hA₁ hA₂ hψ hψs hN0
  calc ∫⁻ U, qWphi P₁ P₂ ψ N U ∂rotRho
      = ∑ i, ∫⁻ U, (∫⁻ y in closedBall (0 : R3) 1,
          ‖pd i (cauchyPhase (rotFrameZ U) (qGsA2 P₁ P₂ ψ N U)) y‖ₑ ^ 2) ∂rotRho := by
        unfold qWphi
        exact lintegral_finsetSum _ fun i _ => hm i
    _ ≤ ∑ _i : Fin 3, ENNReal.ofReal (12 * ∑ j, r j) := Finset.sum_le_sum fun i _ => hi i
    _ = ENNReal.ofReal (3 * (12 * ∑ j, r j)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
        norm_num
    _ ≤ ENNReal.ofReal (qPhiC Bd * (h1Bound N + 1) * ∑ j, x j ^ 2) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hj : ∀ j, r j ≤ (kq0 ^ 2 + h1K * (4 * Real.pi ^ 2)⁻¹ *
            ∑ k : Fin 3, (2 * Bd ^ 2 * kq0 ^ 2 + 2 * kqd k ^ 2)) * (h1Bound N + 1) * x j ^ 2 :=
          fun j => by
          have hk : ∀ k, h1K / N ^ 2 * (Bd * (kq0 * x j) + N * (kqd k * x j)) ^ 2 ≤
              h1K * (2 * Bd ^ 2 * kq0 ^ 2 + 2 * kqd k ^ 2) * x j ^ 2 := fun k => pd_term_le hN
          have hsum : h1K / N ^ 2 * ((4 * Real.pi ^ 2)⁻¹ *
              ∑ k, (Bd * (kq0 * x j) + N * (kqd k * x j)) ^ 2) ≤
              h1K * (4 * Real.pi ^ 2)⁻¹ *
                ∑ k : Fin 3, (2 * Bd ^ 2 * kq0 ^ 2 + 2 * kqd k ^ 2) * x j ^ 2 := by
            have hp : 0 ≤ (4 * Real.pi ^ 2)⁻¹ := by positivity
            calc h1K / N ^ 2 * ((4 * Real.pi ^ 2)⁻¹ *
                  ∑ k, (Bd * (kq0 * x j) + N * (kqd k * x j)) ^ 2)
                = (4 * Real.pi ^ 2)⁻¹ *
                    ∑ k, h1K / N ^ 2 * (Bd * (kq0 * x j) + N * (kqd k * x j)) ^ 2 := by
                  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun k _ => ?_; ring
              _ ≤ (4 * Real.pi ^ 2)⁻¹ *
                    ∑ k, h1K * (2 * Bd ^ 2 * kq0 ^ 2 + 2 * kqd k ^ 2) * x j ^ 2 := by
                  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hk k) hp
              _ = h1K * (4 * Real.pi ^ 2)⁻¹ *
                    ∑ k : Fin 3, (2 * Bd ^ 2 * kq0 ^ 2 + 2 * kqd k ^ 2) * x j ^ 2 := by
                  rw [Finset.mul_sum, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun k _ => ?_; ring
          have hb : 0 ≤ h1K * (4 * Real.pi ^ 2)⁻¹ *
              ∑ k : Fin 3, (2 * Bd ^ 2 * kq0 ^ 2 + 2 * kqd k ^ 2) := by
            have : 0 ≤ ∑ k : Fin 3, (2 * Bd ^ 2 * kq0 ^ 2 + 2 * kqd k ^ 2) :=
              Finset.sum_nonneg fun k _ => by positivity
            positivity
          have hxx : 0 ≤ x j ^ 2 := sq_nonneg _
          simp only [hr_def]
          rw [← Finset.sum_mul] at hsum
          have e1 : h1Bound N * (kq0 * x j) ^ 2 = h1Bound N * (kq0 ^ 2 * x j ^ 2) := by ring
          rw [e1]
          nlinarith [mul_nonneg hh1 (mul_nonneg hb hxx), mul_nonneg (sq_nonneg kq0) hxx]
        calc 3 * (12 * ∑ j, r j) = 36 * ∑ j, r j := by ring
          _ ≤ 36 * ∑ j, (kq0 ^ 2 + h1K * (4 * Real.pi ^ 2)⁻¹ *
              ∑ k : Fin 3, (2 * Bd ^ 2 * kq0 ^ 2 + 2 * kqd k ^ 2)) * (h1Bound N + 1) * x j ^ 2 := by
              gcongr with j; exact hj j
          _ = qPhiC Bd * (h1Bound N + 1) * ∑ j, x j ^ 2 := by
              set c := kq0 ^ 2 + h1K * (4 * Real.pi ^ 2)⁻¹ *
                ∑ k : Fin 3, (2 * Bd ^ 2 * kq0 ^ 2 + 2 * kqd k ^ 2) with hc'
              have hq : qPhiC Bd = 36 * c := rfl
              rw [hq, Finset.mul_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ => by ring


/-- **`Sφ`: the sup of the frame phase** (`norm_cauchyPhase_gs_le` in the `qGsA2` notation). -/
theorem norm_cauchyPhase_qGsA2_le {s : ℝ} (hs : 1 / 3 < s) (hs1 : s < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ψ : R3 → ℂ), Measurable ψ → (∀ x, ‖ψ x‖ ≤ 1) →
      (∀ x, 1 < ‖x‖ → ψ x = 0) → ∀ (U : Rot) (N : ℝ), 1 ≤ N → ∀ (P₁ P₂ : MagPot),
      (∀ j, Integrable (fun y => (P₁.A j y : ℂ))) → (∀ j, Integrable (fun y => (P₂.A j y : ℂ))) →
      (∀ j, Measurable (P₁.A j)) → (∀ j, Measurable (P₂.A j)) →
      (∀ j, slobNorm s (fun y => (P₁.A j y : ℂ)) ≠ ⊤) →
      (∀ j, slobNorm s (fun y => (P₂.A j y : ℂ)) ≠ ⊤) → ∀ x,
        ‖cauchyPhase (rotFrameZ U) (qGsA2 P₁ P₂ ψ N U) x‖ ≤
        C * ∑ j, ((slobNorm s (fun y => (P₁.A j y : ℂ))).toReal +
          (slobNorm s (fun y => (P₂.A j y : ℂ))).toReal) :=
  UnboundedMagneticPhaseGs3D.norm_cauchyPhase_gs_le hs hs1

end MathlibExt.Analysis.Scattering.UnboundedMagneticQPhaseRate3D
