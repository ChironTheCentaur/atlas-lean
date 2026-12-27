/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaFrameBoundC3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticSliceL2_3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticA2AmpNorms3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticA2Mult3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticSrcHighTail3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticSrcHighData3D

/-!
# The sup and slice inputs of Lemma lpchia for the CGO amplitude (rungs d5c-a, d5c-b)

Plan: `haberman-mag-stab-3d/a2/d5c/D5C_A24_PLAN.md`. Theorem A is **possibly new**; this file is one
step of Lemma lpchia (arXiv 1512.01580), not the theorem.

For `u = jKer · e^{−iΦ}`, `Φ = cauchyPhase (rotFrameZ U) gs`, `gs = gsOne ψ N U P`:
* `norm_chi_amp_le` (a): `|χ u| ≤ Bχ e^{C D}`, `D = ∑ⱼ ‖Aⱼ‖_{s,3}` (the `M0` of
  `lpchia_frame_le_c2`);
* `slice_amp_le` (b): every slice of `∂̄ᶜ(χu)` along the planes of `rotU U` has `L²` mass at most
  `2K²(Bd² |B_{2Rχ}| + Bχ² C D²)`, uniformly in `T`, `U`, the twist and the height (the `M`).
`sliceP_rotU_eq` turns a slice into a plane integral over `ℂ` (`planeU`), where the slice trace
`W^{s,3} → L³(plane)` (`lintegral_plane_sq_rpow_le_slobNorm`) applies to `gs`
(`slobNorm_gsOne_le`).
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Metric Set Real
open scoped ENNReal ContDiff ComplexConjugate
open MathlibExt.Analysis.Scattering
open MathlibExt.Analysis.Scattering.HabermanMixedNorm3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticFrameAvg3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaWeight3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticExpand3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA2AmpNorms3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticPhaseGs3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJIdentity3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPhase3D

open MathlibExt.Analysis.Scattering.HabermanDyadicSlob3D (lpLow)
open MathlibExt.Analysis.Scattering.UnboundedMagneticEskinRalston3D (isUnitCR_rotFrameZ)

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticD5cSlice3D

/-- the kernel constant of `lpLow` (`UnboundedMagneticPhaseGs3D.lpK`). -/
abbrev PhK : ℝ≥0∞ := UnboundedMagneticPhaseGs3D.lpK


/-- the plane of the frame `rotU U` as an isometry `ℂ → R3`. -/
def planeU (U : Rot) : ℂ →ₗᵢ[ℝ] R3 where
  toFun w := rotU U (pl (w.re, w.im))
  map_add' a b := by
    rw [← map_add]; congr 1; simp only [pl, Complex.add_re, Complex.add_im, add_smul]; abel
  map_smul' c a := by
    simp only [RingHom.id_apply, ← map_smul]; congr 1
    simp only [pl, Complex.smul_re, Complex.smul_im, smul_eq_mul, smul_add, smul_smul]
  norm_map' w := by
    change ‖rotU U (pl (w.re, w.im))‖ = ‖w‖
    rw [LinearIsometryEquiv.norm_map]
    rw [EuclideanSpace.norm_eq, Complex.norm_eq_sqrt_sq_add_sq]
    simp [pl, MathlibExt.Analysis.Scattering.HabermanMixedNorm3D.ev, EuclideanSpace.single,
      Fin.sum_univ_three]

theorem planeU_apply (U : Rot) (w : ℂ) : planeU U w = rotU U (pl (w.re, w.im)) := rfl

/-- a slice along `rotU U` is a plane integral over `ℂ`. -/
theorem sliceP_rotU_eq (U : Rot) (G : R3 → ℂ) (b : ℝ) :
    sliceP 2 (fun y => G (rotU U y)) (hgt b) =
      ∫⁻ w : ℂ, ‖G (rotU U (hgt b) - planeU U w)‖ₑ ^ (2 : ℝ) := by
  unfold sliceP
  rw [← (Complex.volume_preserving_equiv_real_prod).lintegral_comp_emb
    Complex.measurableEquivRealProd.measurableEmbedding]
  refine lintegral_congr fun w => ?_
  simp only [Complex.measurableEquivRealProd_apply, planeU_apply, map_sub]

/-- `|jKer| = 1`. -/
theorem norm_jKer (r : ℝ) (U : Rot) (x : R3) : ‖jKer r U x‖ = 1 := by
  rw [jKer, Complex.norm_exp]; simp

/-- **(a)** the sup bound `M0` of `χ u`, `u = jKer · e^{−iΦ}`: `|χ u| ≤ Bχ e^{C D}`. -/
theorem norm_chi_amp_le {s : ℝ} (hs : 1 / 3 < s) (hs1 : s < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ψ : R3 → ℂ), Measurable ψ → (∀ x, ‖ψ x‖ ≤ 1) →
      (∀ x, 1 < ‖x‖ → ψ x = 0) → ∀ (U : Rot) (N : ℝ), 1 ≤ N → ∀ (P : MagPot),
      (∀ j, Integrable (fun y => (P.A j y : ℂ))) → (∀ j, Measurable (P.A j)) →
      (∀ j, slobNorm s (fun y => (P.A j y : ℂ)) ≠ ⊤) → ∀ (χ : R3 → ℂ) (Bχ : ℝ),
      (∀ x, ‖χ x‖ ≤ Bχ) → ∀ (r : ℝ) (x : R3),
        ‖χ x * (jKer r U x * Complex.exp (-Complex.I * cauchyPhase (rotFrameZ U)
            (gsOne ψ N U P) x))‖ ≤
          Bχ * Real.exp (C * ∑ j, (slobNorm s (fun y => (P.A j y : ℂ))).toReal) := by
  obtain ⟨C, hC, h⟩ := norm_exp_habPhase_le hs hs1
  refine ⟨C, hC, fun ψ hψm hψ hψ0 U N hN P hi hm ht χ Bχ hχ r x => ?_⟩
  rw [norm_mul, norm_mul, norm_jKer, one_mul]
  exact mul_le_mul (hχ x) (h ψ hψm hψ hψ0 U N hN P hi hm ht x) (norm_nonneg _)
    ((norm_nonneg _).trans (hχ x))

/-- a real potential's low part is real. -/
theorem ofReal_re_lpLow (N : ℝ) (P : MagPot) (j : Fin 3) (x : R3) :
    ((lpLow N (fun y => (P.A j y : ℂ)) x).re : ℂ) = lpLow N (fun y => (P.A j y : ℂ)) x :=
  Complex.conj_eq_iff_re.mp
    (UnboundedMagneticSrcSplit3D.conj_lpLow N (fun _ => Complex.conj_ofReal _) x)

/-- the phase datum in `W^{σ,3}`: `‖gs‖_{σ,3} ≤ C ∑ⱼ ‖Aⱼ‖_{σ,3}`. -/
theorem slobNorm_gsOne_le {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) {L : ℝ} (hL : 0 ≤ L) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (ψ : R3 → ℂ), (∀ x, ‖ψ x‖ ≤ 1) →
      (∀ x y, ‖ψ x - ψ y‖ ≤ L * ‖x - y‖) → ∀ (U : Rot) (N : ℝ), 0 < N → ∀ (P : MagPot),
      (∀ j, Integrable (fun y => (P.A j y : ℂ))) → (∀ j, Measurable (P.A j)) →
        slobNorm σ (gsOne ψ N U P) ≤ C * ∑ j, slobNorm σ (fun y => (P.A j y : ℂ)) := by
  obtain ⟨Cm, hCm, hm⟩ := UnboundedMagneticA2Mult3D.slobNorm_mul_le hσ0 hσ1 zero_le_one hL
  refine ⟨Cm * (2 * PhK), ENNReal.mul_ne_top hCm
    (ENNReal.mul_ne_top (by norm_num) UnboundedMagneticPhaseGs3D.lpK_ne_top),
    fun ψ hψ hψL U N hN P hi hmA => ?_⟩
  have hlm : ∀ j, Measurable (lpLow N (fun y => (P.A j y : ℂ))) := fun j =>
    (UnboundedMagneticSrcSplit3D.continuous_lpLow hN (hi j)).measurable
  have e : gsOne ψ N U P =
      fun x => ψ x * ∑ j, rotFrameZ U j * lpLow N (fun y => (P.A j y : ℂ)) x := by
    funext x; rw [gsOne_apply]; simp only [ofReal_re_lpLow]
  rw [e]
  have hsum : slobNorm σ (fun x => ∑ j, rotFrameZ U j * lpLow N
      (fun y => (P.A j y : ℂ)) x) ≤
      2 * PhK * ∑ j, slobNorm σ (fun y => (P.A j y : ℂ)) := by
    refine (UnboundedMagneticSrcSplit3D.slobNorm_finsetSum_le Finset.univ
      (f := fun j a => rotFrameZ U j * lpLow N (fun y => (P.A j y : ℂ)) a)
      (fun j => (hlm j).const_mul _) σ).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [UnboundedMagneticSrcSplit3D.slobNorm_const_mul]
    have h2 : ‖rotFrameZ U j‖ₑ ≤ 2 := by
      rw [← ofReal_norm]; exact (ENNReal.ofReal_le_ofReal
        (UnboundedMagneticQLeading3D.norm_rotFrameZ_le U j)).trans (by norm_num)
    calc ‖rotFrameZ U j‖ₑ * slobNorm σ (lpLow N fun y => (P.A j y : ℂ))
        ≤ 2 * (PhK * slobNorm σ (fun y => (P.A j y : ℂ))) :=
          mul_le_mul' h2 (slobNorm_lpLow_le σ hN (hi j) (Complex.measurable_ofReal.comp (hmA j)))
      _ = _ := by ring
  calc _ ≤ Cm * slobNorm σ (fun x => ∑ j, rotFrameZ U j * lpLow N
        (fun y => (P.A j y : ℂ)) x) :=
        hm hψ hψL (Finset.measurable_sum _ fun j _ => (hlm j).const_mul _)
    _ ≤ Cm * (2 * PhK * ∑ j, slobNorm σ (fun y => (P.A j y : ℂ))) := by
        gcongr
    _ = _ := by ring

/-- a function vanishing off `closedBall 0 R` has zero derivatives off it. -/
theorem pd_eq_zero_of_far {χ : R3 → ℂ} {R : ℝ} (hχ : ∀ x, R < ‖x‖ → χ x = 0) (j : Fin 3)
    {x : R3} (hx : R < ‖x‖) : BoundedMagneticCalderonStatement3D.pd j χ x = 0 := by
  have hev : χ =ᶠ[nhds x] fun _ => 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
    exact hχ y hy
  simp [BoundedMagneticCalderonStatement3D.pd, hev.fderiv_eq]

theorem dbarEc_eq_zero_of_far (F : HabFrame) {χ : R3 → ℂ} {R : ℝ}
    (hχ : ∀ x, R < ‖x‖ → χ x = 0) {x : R3} (hx : R < ‖x‖) : dbarEc F χ x = 0 := by
  simp [dbarEc, pd_eq_zero_of_far hχ _ hx]

/-- the pointwise bound behind (b). -/
theorem enorm_sq_add_le (a u c g : ℂ) :
    ‖a * u + c * (-Complex.I * g * u)‖ₑ ^ (2 : ℝ) ≤
      2 * (‖a‖ₑ * ‖u‖ₑ) ^ (2 : ℝ) + 2 * (‖c‖ₑ * ‖g‖ₑ * ‖u‖ₑ) ^ (2 : ℝ) := by
  have h1 : ‖a * u + c * (-Complex.I * g * u)‖ₑ ≤ ‖a‖ₑ * ‖u‖ₑ + ‖c‖ₑ * ‖g‖ₑ * ‖u‖ₑ := by
    refine (eNorm_add_le _ _).trans (le_of_eq ?_)
    simp only [eNorm_mul, eNorm_neg, ← ofReal_norm Complex.I, Complex.norm_I, ENNReal.ofReal_one,
      one_mul, mul_assoc]
  refine (ENNReal.rpow_le_rpow h1 (by norm_num)).trans ?_
  refine (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ (by norm_num)).trans (le_of_eq ?_)
  norm_num [mul_add]

/-- plane `L²` of a bounded function supported in a ball. -/
theorem lintegral_plane_sq_le_of_bound (P : ℂ →ₗᵢ[ℝ] R3) (x : R3) {f : R3 → ℂ} {B R : ℝ}
    (hfB : ∀ y, ‖f y‖ ≤ B) (hfR : ∀ y, R < ‖y‖ → f y = 0) :
    ∫⁻ w : ℂ, ‖f (x - P w)‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal B ^ (2 : ℝ) * volume (closedBall (0 : ℂ) (2 * R)) := by
  by_cases hex : ∃ w0 : ℂ, ‖x - P w0‖ ≤ R
  · obtain ⟨w0, hw0⟩ := hex
    set Bl := closedBall w0 (2 * R)
    have hpt : ∀ w, ‖f (x - P w)‖ₑ ^ (2 : ℝ) ≤
        Bl.indicator (fun _ => ENNReal.ofReal B ^ (2 : ℝ)) w := by
      intro w
      by_cases hw : w ∈ Bl
      · rw [indicator_of_mem hw]
        refine ENNReal.rpow_le_rpow ?_ (by norm_num)
        rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hfB _)
      · rw [indicator_of_notMem hw]
        have hfar : R < ‖x - P w‖ := by
          by_contra hle; push Not at hle
          apply hw
          rw [mem_closedBall, dist_eq_norm, ← P.norm_map, map_sub]
          have : P w - P w0 = (x - P w0) - (x - P w) := by abel
          rw [this]; linarith [norm_sub_le (x - P w0) (x - P w)]
        rw [hfR _ hfar]; simp
    refine (lintegral_mono hpt).trans (le_of_eq ?_)
    rw [lintegral_indicator_const measurableSet_closedBall,
      Measure.addHaar_closedBall_center volume w0 (2 * R)]
  · push Not at hex
    have h0 : ∀ w, ‖f (x - P w)‖ₑ ^ (2 : ℝ) = 0 := fun w => by
      rw [hfR _ (hex w)]; simp
    simp [h0]

/-- **(b)** the slices of `∂̄ᶜ(χu)` along the frame planes, uniformly in `T`, `U`, the twist and
the height: `∂̄ᶜ(χu) = (∂̄ᶜχ)u − iχ gs u`, `|u| ≤ K`, and `gs` is in `L²` of every plane by the
slice trace `W^{s,3} → L³(plane)`. -/
theorem slice_amp_le {s : ℝ} (hs : 1 / 3 < s) (hs1 : s < 1) {L : ℝ} (hL : 0 ≤ L) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (ψ : R3 → ℂ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      (∀ x, ‖ψ x‖ ≤ 1) → (∀ x y, ‖ψ x - ψ y‖ ≤ L * ‖x - y‖) → (∀ x, 1 < ‖x‖ → ψ x = 0) →
      ∀ (U : Rot) (N : ℝ), 1 ≤ N → ∀ (P : MagPot), (∀ j, Integrable (fun y => (P.A j y : ℂ))) →
      (∀ j, Measurable (P.A j)) → ∀ (χ : R3 → ℂ), ContDiff ℝ ∞ χ → ∀ {Rχ Bχ Bd K : ℝ},
      (∀ x, Rχ < ‖x‖ → χ x = 0) → (∀ x, ‖χ x‖ ≤ Bχ) →
      (∀ x, ‖dbarEc (rotHabFrame U) χ x‖ ≤ Bd) →
      (∀ x, ‖Complex.exp (-Complex.I * cauchyPhase (rotFrameZ U) (gsOne ψ N U P) x)‖ ≤ K) →
      ∀ (r b : ℝ),
        sliceP 2 (fun y => dbarEc (rotHabFrame U) (fun x => χ x * (jKer r U x *
            Complex.exp (-Complex.I * cauchyPhase (rotFrameZ U) (gsOne ψ N U P) x))) (rotU U y))
            (hgt b) ≤
          2 * ENNReal.ofReal K ^ (2 : ℝ) * (ENNReal.ofReal Bd ^ (2 : ℝ) *
            volume (closedBall (0 : ℂ) (2 * Rχ)) + ENNReal.ofReal Bχ ^ (2 : ℝ) *
              (C * (∑ j, slobNorm s (fun y => (P.A j y : ℂ))) ^ (2 : ℝ))) := by
  obtain ⟨Cp, hCp, hp⟩ := lintegral_plane_sq_rpow_le_slobNorm hs 1
  obtain ⟨Cg, hCg, hg⟩ := slobNorm_gsOne_le (σ := s) (by linarith) hs1 hL
  refine ⟨Cp ^ (1 / 3 : ℝ) * Cg ^ (2 : ℝ), ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hCp)
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hCg),
    fun ψ hψ hψc hψ1 hψL hψ0 U N hN P hi hm χ hχ Rχ Bχ Bd K hχR hχB hdB hK r b => ?_⟩
  set F := rotHabFrame U
  set g := gsOne ψ N U P with hg_def
  set u : R3 → ℂ := fun x => jKer r U x *
    Complex.exp (-Complex.I * cauchyPhase (rotFrameZ U) g x) with hu_def
  have hN0 : 0 < N := by linarith
  have hgs : ContDiff ℝ ∞ g := contDiff_gsOne hψ hN0 U hi
  have hgsc : HasCompactSupport g := hasCompactSupport_gsOne hψc N U P
  have hud : Differentiable ℝ u :=
    ((contDiff_jKer r U).mul (Complex.contDiff_exp.comp (contDiff_const.mul
      (contDiff_cauchyPhase (isUnitCR_rotFrameZ U) hgs hgsc)))).differentiable
        (by simp)
  have huK : ∀ x, ‖u x‖ₑ ≤ ENNReal.ofReal K := fun x => by
    rw [← ofReal_norm]; refine ENNReal.ofReal_le_ofReal ?_
    simp only [u, norm_mul, norm_jKer, one_mul]; exact hK x
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  have hpt : ∀ y, ‖dbarEc F (fun x => χ x * u x) y‖ₑ ^ (2 : ℝ) ≤
      2 * ENNReal.ofReal K ^ (2 : ℝ) * ‖dbarEc F χ y‖ₑ ^ (2 : ℝ) +
        2 * ENNReal.ofReal K ^ (2 : ℝ) * (ENNReal.ofReal Bχ ^ (2 : ℝ) * ‖g y‖ₑ ^ (2 : ℝ)) := by
    intro y
    rw [dbarEc_mul F (hχ.differentiable (by simp)) hud y,
      show dbarEc F u y = -Complex.I * g y * u y from dbarEc_amp_transport r U hgs hgsc y]
    refine (enorm_sq_add_le _ _ _ _).trans ?_
    have hχe : ‖χ y‖ₑ ≤ ENNReal.ofReal Bχ := by
      rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hχB y)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    have hu2 := ENNReal.rpow_le_rpow (huK y) (show (0 : ℝ) ≤ 2 by norm_num)
    have hχ2 := ENNReal.rpow_le_rpow hχe (show (0 : ℝ) ≤ 2 by norm_num)
    calc 2 * (‖dbarEc F χ y‖ₑ ^ (2 : ℝ) * ‖u y‖ₑ ^ (2 : ℝ)) +
          2 * (‖χ y‖ₑ ^ (2 : ℝ) * ‖g y‖ₑ ^ (2 : ℝ) * ‖u y‖ₑ ^ (2 : ℝ))
        ≤ 2 * (‖dbarEc F χ y‖ₑ ^ (2 : ℝ) * ENNReal.ofReal K ^ (2 : ℝ)) +
          2 * (ENNReal.ofReal Bχ ^ (2 : ℝ) * ‖g y‖ₑ ^ (2 : ℝ) * ENNReal.ofReal K ^ (2 : ℝ)) := by
          gcongr
      _ = _ := by ring
  have hgm : Measurable g := hgs.continuous.measurable
  have hdm : Measurable (dbarEc F χ) :=
    (contDiff_dbarEc F hχ).continuous.measurable
  rw [sliceP_rotU_eq]
  set x0 := rotU U (hgt b)
  have hmeas : Measurable fun w : ℂ => 2 * ENNReal.ofReal K ^ (2 : ℝ) *
      ‖dbarEc F χ (x0 - planeU U w)‖ₑ ^ (2 : ℝ) :=
    ((hdm.comp (measurable_const.sub (planeU U).continuous.measurable)).eNorm.pow_const
      _).const_mul _
  calc (∫⁻ w : ℂ, ‖dbarEc F (fun x => χ x * u x) (x0 - planeU U w)‖ₑ ^ (2 : ℝ))
      ≤ ∫⁻ w : ℂ, (2 * ENNReal.ofReal K ^ (2 : ℝ) * ‖dbarEc F χ (x0 - planeU U w)‖ₑ ^ (2 : ℝ) +
          2 * ENNReal.ofReal K ^ (2 : ℝ) * (ENNReal.ofReal Bχ ^ (2 : ℝ) *
            ‖g (x0 - planeU U w)‖ₑ ^ (2 : ℝ))) := lintegral_mono fun w => hpt _
    _ = 2 * ENNReal.ofReal K ^ (2 : ℝ) * (∫⁻ w : ℂ, ‖dbarEc F χ (x0 - planeU U w)‖ₑ ^ (2 : ℝ)) +
          2 * ENNReal.ofReal K ^ (2 : ℝ) * (ENNReal.ofReal Bχ ^ (2 : ℝ) *
            ∫⁻ w : ℂ, ‖g (x0 - planeU U w)‖ₑ ^ (2 : ℝ)) := by
        rw [lintegral_add_left hmeas, lintegral_const_mul' _ _ (by finiteness),
          lintegral_const_mul' _ _ (by finiteness), lintegral_const_mul' _ _ (by finiteness)]
    _ ≤ 2 * ENNReal.ofReal K ^ (2 : ℝ) * (ENNReal.ofReal Bd ^ (2 : ℝ) *
            volume (closedBall (0 : ℂ) (2 * Rχ))) +
          2 * ENNReal.ofReal K ^ (2 : ℝ) * (ENNReal.ofReal Bχ ^ (2 : ℝ) *
            (Cp ^ (1 / 3 : ℝ) * Cg ^ (2 : ℝ) *
              (∑ j, slobNorm s (fun y => (P.A j y : ℂ))) ^ (2 : ℝ))) := by
        gcongr
        · exact lintegral_plane_sq_le_of_bound (planeU U) x0 hdB
            (fun y hy => dbarEc_eq_zero_of_far F hχR hy)
        · have hg1 : ∀ z, 1 < ‖z‖ → g z = 0 := fun z hz => by
            rw [hg_def, gsOne_apply, hψ0 z hz, zero_mul]
          have h3 := hp g hgs.continuous hg1 (planeU U) x0
          have hcube : ∫⁻ w : ℂ, ‖g (x0 - planeU U w)‖ₑ ^ (2 : ℝ) ≤
              (Cp * slobNorm s g ^ (6 : ℝ)) ^ (1 / 3 : ℝ) := by
            calc _ = ((∫⁻ w : ℂ, ‖g (x0 - planeU U w)‖ₑ ^ (2 : ℝ)) ^ (3 : ℝ)) ^ (1 / 3 : ℝ) := by
                  rw [← ENNReal.rpow_mul]; norm_num
              _ ≤ _ := ENNReal.rpow_le_rpow h3 (by norm_num)
          refine hcube.trans ?_
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
            show (6 : ℝ) * (1 / 3) = 2 by norm_num, mul_assoc,
            ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
          gcongr
          exact hg ψ hψ1 hψL U N hN0 P hi hm
    _ = _ := by ring

end MathlibExt.Analysis.Scattering.UnboundedMagneticD5cSlice3D
