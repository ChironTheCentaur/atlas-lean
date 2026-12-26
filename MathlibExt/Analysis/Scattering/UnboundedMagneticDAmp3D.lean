/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticDFrame3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticPhaseHolderPlane3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaNsAvg3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaFrameBoundC3D

/-!
# Piece (d5c-1): the phase factor `e^{−iΦ_U}` is bounded and `1/3`-Hölder along the plane

`ampE ψ N U P = e^{−iΦ_U}` with `Φ_U = cauchyPhase (rotFrameZ U) (gsOne ψ N U P)`.

* `planeV_habV`: the plane of `habV U` is the plane of `rotFrameZ U`, `planeV (habV U) w = P_U (conj w)`.
* `slice_gsOne_le`: `‖gsOne(x − P_U ·)‖_{L³(ℂ)} ≤ C Σⱼ slobNorm s Aⱼ`.
* `ampE_bounds`: `|ampE| ≤ e^{C S}` and `|ampE(x + planeV (habV U) w) − ampE x| ≤ H(S) |w|^{1/3}`
  for `|w| ≤ 1`, whenever `Σⱼ (slobNorm s Aⱼ).toReal ≤ S` (d3 = `cauchyPhase_holder_plane`).
-/

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticDAmp3D

open MeasureTheory Set Metric
open scoped ENNReal FourierTransform ContDiff
open UnboundedMagneticDPlaneGag3D UnboundedMagneticDFrame3D HabermanSliceSobolev3D
open UnboundedMagneticPhaseHolderPlane3D UnboundedMagneticPhaseGs3D UnboundedMagneticA2AmpNorms3D
open UnboundedMagneticLpchiaWeight3D UnboundedMagneticExpand3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPhase3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticFrameAvg3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticEskinRalston3D
open HabermanDyadicSlob3D
open HabermanMixedNorm3D (ev)

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- The phase factor of the amplitude (as in the freeze `FreezeD.ampE`). -/
def ampE (ψ : R3 → ℂ) (N : ℝ) (U : Rot) (P : MagPot) (x : R3) : ℂ :=
  Complex.exp (-Complex.I * cauchyPhase (rotFrameZ U) (gsOne ψ N U P) x)

theorem planeV_habV (U : Rot) (w : ℂ) :
    planeV (habV U) w = planeMap (rotFrameZ U) (starRingEnd ℂ w) := by
  have h0 : habV U (HabermanMixedNorm3D.ev 0) = rotU U (bv 0) := habV_ev0 U
  have h1 : habV U (HabermanMixedNorm3D.ev 1) = -rotU U (bv 1) := habV_ev1 U
  have hr : reVec (rotFrameZ U) = rotU U (bv 0) := by
    ext j; simp [reVec, rotFrameZ]
  have hi : imVec (rotFrameZ U) = rotU U (bv 1) := by
    ext j; simp [imVec, rotFrameZ]
  simp only [planeV, planeMap, planeL, h0, h1, add_apply,
    ContinuousLinearMap.smulRight_apply, Complex.reCLM_apply, Complex.imCLM_apply, hr, hi,
    Complex.conj_re, Complex.conj_im, smul_neg, neg_smul]

theorem norm_gsOne_le {ψ : R3 → ℂ} (hψ : ∀ x, ‖ψ x‖ ≤ 1) (U : Rot) (N : ℝ) (P : MagPot) (x : R3) :
    ‖gsOne ψ N U P x‖ ≤ ∑ j, 2 * ‖lpLow N (fun y => (P.A j y : ℂ)) x‖ := by
  rw [gsOne_apply, norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (hψ x)).trans ((norm_sum_le _ _).trans
    (Finset.sum_le_sum fun j _ => ?_))
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul (UnboundedMagneticQLeading3D.norm_rotFrameZ_le U j)
    (Complex.abs_re_le_norm _) (abs_nonneg _) (by norm_num)

/-- The `L³` slices of `gsOne` along the plane of `rotFrameZ U`. -/
theorem slice_gsOne_le {s : ℝ} (hs : 1 / 3 < s) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (ψ : R3 → ℂ), Measurable ψ → (∀ x, ‖ψ x‖ ≤ 1) → ∀ (U : Rot) (N : ℝ),
      0 < N → ∀ P : MagPot, (∀ j, Integrable (fun y => (P.A j y : ℂ))) →
      (∀ j, Measurable (P.A j)) → ∀ x,
        eLpNorm (fun w : ℂ => gsOne ψ N U P (x - planeMap (rotFrameZ U) w)) 3 volume ≤
          C * ∑ j, slobNorm s (fun y => (P.A j y : ℂ)) := by
  obtain ⟨C, hC, hb⟩ := slice_lpLow_le hs
  refine ⟨2 * C, ENNReal.mul_ne_top (by simp) hC, fun ψ hψm hψ U N hN0 P hi hm x => ?_⟩
  set Pi := planeIso (isUnitCR_rotFrameZ U)
  have hmA : ∀ j, Measurable (fun y => (P.A j y : ℂ)) := fun j =>
    Complex.measurable_ofReal.comp (hm j)
  have hcont : ∀ j, Continuous (lpLow N (fun y => (P.A j y : ℂ))) := fun j =>
    continuous_lpLow hN0 (hi j)
  have hgm : Measurable (gsOne ψ N U P) := by
    have : gsOne ψ N U P = fun x => ψ x * ∑ j, rotFrameZ U j *
        ((lpLow N (fun y => (P.A j y : ℂ)) x).re : ℂ) := funext (gsOne_apply ψ N U P)
    rw [this]
    refine hψm.mul (Finset.measurable_sum _ fun j _ => measurable_const.mul ?_)
    exact Complex.measurable_ofReal.comp (Complex.measurable_re.comp (hcont j).measurable)
  have hcP : Continuous fun w : ℂ => x - Pi w := continuous_const.sub Pi.continuous
  have hsm : ∀ j, AEStronglyMeasurable
      (fun w : ℂ => lpLow N (fun y => (P.A j y : ℂ)) (x - Pi w)) volume :=
    fun j => ((hcont j).comp hcP).aestronglyMeasurable
  have hnorm : ∀ j,
      eLpNorm (fun w : ℂ => 2 * ‖lpLow N (fun y => (P.A j y : ℂ)) (x - Pi w)‖) 3 volume =
        2 * eLpNorm (fun w : ℂ => lpLow N (fun y => (P.A j y : ℂ)) (x - Pi w)) 3 volume :=
    fun j => by
      rw [show (fun w : ℂ => 2 * ‖lpLow N (fun y => (P.A j y : ℂ)) (x - Pi w)‖) =
          (2 : ℝ) • fun w : ℂ => ‖lpLow N (fun y => (P.A j y : ℂ)) (x - Pi w)‖ from rfl,
        eLpNorm_const_smul, eLpNorm_congr_norm_ae (hsm j).norm (hsm j)
          (Filter.Eventually.of_forall fun _ => norm_norm _)]
      congr 1
      rw [← ofReal_norm]
      norm_num
  calc eLpNorm (fun w : ℂ => gsOne ψ N U P (x - planeMap (rotFrameZ U) w)) 3 volume
      = eLpNorm (fun w : ℂ => gsOne ψ N U P (x - Pi w)) 3 volume := rfl
    _ ≤ eLpNorm (fun w : ℂ => ∑ j, 2 * ‖lpLow N (fun y => (P.A j y : ℂ)) (x - Pi w)‖) 3 volume :=
        eLpNorm_mono_real (hgm.comp hcP.measurable).aestronglyMeasurable
          fun w => norm_gsOne_le hψ U N P _
    _ = eLpNorm (∑ j, fun w : ℂ => 2 * ‖lpLow N (fun y => (P.A j y : ℂ)) (x - Pi w)‖) 3 volume :=
        by congr 1
    _ ≤ ∑ j, eLpNorm (fun w : ℂ => 2 * ‖lpLow N (fun y => (P.A j y : ℂ)) (x - Pi w)‖) 3 volume :=
        eLpNorm_sum_le (by norm_num)
    _ ≤ ∑ j, 2 * (C * slobNorm s (fun y => (P.A j y : ℂ))) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [hnorm j]
        gcongr
        exact hb N hN0 _ (hi j) (hmA j) Pi x
    _ = _ := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring

theorem norm_exp_sub_one_le_two_mul (z : ℂ) :
    ‖Complex.exp z - 1‖ ≤ 2 * ‖z‖ * Real.exp ‖z‖ := by
  rcases le_or_gt ‖z‖ 1 with hz | hz
  · calc ‖Complex.exp z - 1‖ ≤ 2 * ‖z‖ := Complex.norm_exp_sub_one_le hz
      _ ≤ 2 * ‖z‖ * Real.exp ‖z‖ := le_mul_of_one_le_right (by positivity)
          (Real.one_le_exp (norm_nonneg _))
  · calc ‖Complex.exp z - 1‖ ≤ ‖Complex.exp z‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ ≤ Real.exp ‖z‖ + Real.exp ‖z‖ := by
          gcongr
          · exact Complex.norm_exp_le_exp_norm z
          · simp
      _ ≤ 2 * ‖z‖ * Real.exp ‖z‖ := by nlinarith [Real.exp_pos ‖z‖]

/-- **d5c-1.** `e^{−iΦ_U}` is bounded by `e^{C₁ S}` and `1/3`-Hölder along the plane of `habV U`
with constant `e^{C₁ S} · 2 D e^{D}`, `D = C₂ S`, whenever `Σⱼ (slobNorm s Aⱼ).toReal ≤ S`. -/
theorem ampE_bounds {s : ℝ} (hs : 1 / 3 < s) (hs1 : s < 1) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ (ψ : R3 → ℂ), ContDiff ℝ ∞ ψ → (∀ x, ‖ψ x‖ ≤ 1) →
      (∀ x, 1 < ‖x‖ → ψ x = 0) → ∀ (U : Rot) (N : ℝ), 1 ≤ N → ∀ (P : MagPot),
      (∀ j, Integrable (fun y => (P.A j y : ℂ))) → (∀ j, Measurable (P.A j)) →
      (∀ j, slobNorm s (fun y => (P.A j y : ℂ)) ≠ ⊤) → ∀ S : ℝ,
      ∑ j, (slobNorm s (fun y => (P.A j y : ℂ))).toReal ≤ S →
      (∀ x, ‖ampE ψ N U P x‖ ≤ Real.exp (C₁ * S)) ∧
      ∀ x (w : ℂ), ‖w‖ ≤ 1 → ‖ampE ψ N U P (x + planeV (habV U) w) - ampE ψ N U P x‖ ≤
        Real.exp (C₁ * S) * (2 * (C₂ * S) * Real.exp (C₂ * S)) * ‖w‖ ^ (1 / 3 : ℝ) := by
  obtain ⟨C₁, hC₁, hE⟩ := norm_exp_habPhase_le hs hs1
  obtain ⟨Cs, hCs, hsl⟩ := slice_gsOne_le hs
  obtain ⟨K, hK, hH⟩ := cauchyPhase_holder_plane
  refine ⟨C₁, K * Cs.toReal, hC₁, by positivity, fun ψ hψ hψ1 hψ0 U N hN P hi hm ht S hS => ?_⟩
  have hN0 : 0 < N := by linarith
  have hψm : Measurable ψ := hψ.continuous.measurable
  have hSum : ∑ j, slobNorm s (fun y => (P.A j y : ℂ)) ≠ ⊤ :=
    ENNReal.sum_ne_top.2 fun j _ => ht j
  have hS0 : 0 ≤ S := le_trans (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) hS
  have hEb : ∀ x, ‖ampE ψ N U P x‖ ≤ Real.exp (C₁ * S) := fun x =>
    (hE ψ hψm hψ1 hψ0 U N hN P hi hm ht x).trans (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_left hS hC₁))
  refine ⟨hEb, fun x w hw => ?_⟩
  set B : ℝ≥0∞ := Cs * ∑ j, slobNorm s (fun y => (P.A j y : ℂ))
  have hB : B ≠ ⊤ := ENNReal.mul_ne_top hCs hSum
  have hBr : B.toReal ≤ Cs.toReal * S := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_sum fun j _ => ht j]
    exact mul_le_mul_of_nonneg_left hS ENNReal.toReal_nonneg
  have hgc : Continuous (gsOne ψ N U P) := (contDiff_gsOne hψ hN0 U hi).continuous
  have hg0 : ∀ y, 1 < ‖y‖ → gsOne ψ N U P y = 0 := fun y hy => by
    rw [gsOne_apply, hψ0 y hy, zero_mul]
  have hd := hH (rotFrameZ U) (isUnitCR_rotFrameZ U) _ hgc hg0 B hB
    (hsl ψ hψm hψ1 U N hN0 P hi hm) x (starRingEnd ℂ w)
  rw [← planeV_habV, Complex.norm_conj] at hd
  set D := K * Cs.toReal * S
  have hw13 : ‖w‖ ^ (1 / 3 : ℝ) ≤ 1 := Real.rpow_le_one (norm_nonneg _) hw (by norm_num)
  have hd' : ‖cauchyPhase (rotFrameZ U) (gsOne ψ N U P) (x + planeV (habV U) w) -
      cauchyPhase (rotFrameZ U) (gsOne ψ N U P) x‖ ≤ D * ‖w‖ ^ (1 / 3 : ℝ) :=
    hd.trans (mul_le_mul_of_nonneg_right (by
      simp only [D, mul_assoc]; exact mul_le_mul_of_nonneg_left hBr hK) (by positivity))
  have hD0 : 0 ≤ D := by positivity
  set z := -Complex.I * cauchyPhase (rotFrameZ U) (gsOne ψ N U P) (x + planeV (habV U) w) -
    -Complex.I * cauchyPhase (rotFrameZ U) (gsOne ψ N U P) x
  have hz : ‖z‖ ≤ D * ‖w‖ ^ (1 / 3 : ℝ) := by
    simp only [z, ← mul_sub, norm_mul, norm_neg, Complex.norm_I, one_mul]; exact hd'
  have hzD : ‖z‖ ≤ D := hz.trans (mul_le_of_le_one_right hD0 hw13)
  have hsplit : ampE ψ N U P (x + planeV (habV U) w) - ampE ψ N U P x =
      ampE ψ N U P x * (Complex.exp z - 1) := by
    simp only [ampE, z, mul_sub, mul_one, ← Complex.exp_add]
    ring_nf
  rw [hsplit, norm_mul]
  calc ‖ampE ψ N U P x‖ * ‖Complex.exp z - 1‖
      ≤ Real.exp (C₁ * S) * (2 * ‖z‖ * Real.exp ‖z‖) :=
        mul_le_mul (hEb x) (norm_exp_sub_one_le_two_mul z) (norm_nonneg _) (Real.exp_pos _).le
    _ ≤ Real.exp (C₁ * S) * (2 * (D * ‖w‖ ^ (1 / 3 : ℝ)) * Real.exp D) := by
        gcongr
    _ = _ := by simp only [D]; ring

end MathlibExt.Analysis.Scattering.UnboundedMagneticDAmp3D
