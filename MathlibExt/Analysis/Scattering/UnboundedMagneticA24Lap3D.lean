/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticD5cSlice3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticA24Dual3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaFrameBoundC23D

/-!
# The `conj(Δa)` term of the A-part source, per frame (rung A2-4b)

Plan: `haberman-mag-stab-3d/a2/d5c/D5C_A24_PLAN.md`. Theorem A is **possibly new**; this file is one
step of its A-part source bound, not the theorem.

* `mixLinf_gsOne_le`: `‖gs ∘ habV U‖_{L^∞L²} ≤ C Σⱼ ‖Aⱼ‖_{s,3}`, uniformly in `T` and `U` (slice
  trace; `habV U` and `rotU U` have the same planes, `sliceP_habV_eq`);
* `enorm_integral_lapS_le`: `|∫ conj(Δa) θw| ≤ ‖Δa‖_{X^{-1/2}} (C X^{1/2}(w))^{1/2}`;
* `enorm_integral_lapS_amp_le`: for `a = habAmp χ ψ N U P r`, the right side through Lemma lpchia
  (`lpchia_frame_le_c2`) with pieces (a), (b) and the `mixLinf` bound filled in. What is left in it
  is frame-dependent: `‖∇(χu)‖²`, `‖∂((∂̄ᶜχ)u)‖²` (piece (c)), `N_σ(∂ₗ gs)` (piece (e)) and
  `wMassF σ' (∂ₗ(χu))` (piece (d)); the block step averages them over the frames.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Metric Set Real LineDeriv
open scoped ENNReal ContDiff ComplexConjugate FourierTransform SchwartzMap
open MathlibExt.Analysis.Scattering
open MathlibExt.Analysis.Scattering.HabermanMixedNorm3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticFrameAvg3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaWeight3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticExpand3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA2AmpNorms3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticPhaseGs3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaWeight3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticD5cSlice3D
open MathlibExt.Analysis.Scattering.HabermanSliceSobolev3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJIdentity3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPhase3D
open MathlibExt.Analysis.Scattering.HabermanDyadicSlob3D (lpLow)
open MathlibExt.Analysis.Scattering.UnboundedMagneticEskinRalston3D (isUnitCR_rotFrameZ)

local notation "R3" => EuclideanSpace ℝ (Fin 3)

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticA24Lap3D

theorem reflE2_ev2 : reflE2 (HabermanMixedNorm3D.ev 2) = HabermanMixedNorm3D.ev 2 := by
  refine Submodule.reflection_mem_subspace_eq_self ?_
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right, HabermanMixedNorm3D.ev,
    HabermanMixedNorm3D.ev, EuclideanSpace.inner_single_left]
  simp

theorem habV_sub (U : Rot) (h : ℝ) (y : ℝ × ℝ) :
    habV U (hgt h - pl y) = rotU U (hgt h - pl (y.1, -y.2)) := by
  simp only [habV, LinearIsometryEquiv.trans_apply, map_sub, hgt, pl, map_add, map_smul,
    reflE2_ev0, reflE2_ev1, reflE2_ev2, map_neg, smul_neg, neg_smul]

theorem sliceP_habV_eq (U : Rot) (G : R3 → ℂ) (h : ℝ) :
    sliceP 2 (G ∘ habV U) (hgt h) = sliceP 2 (G ∘ rotU U) (hgt h) := by
  unfold sliceP
  simp only [Function.comp_apply, habV_sub]
  have hmp : MeasurePreserving (fun y : ℝ × ℝ => (y.1, -y.2)) volume volume :=
    (MeasurePreserving.id volume).prod (Measure.measurePreserving_neg volume)
  exact hmp.lintegral_comp_emb (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
    (MeasurableEquiv.neg ℝ)).measurableEmbedding (fun y => ‖G (rotU U (hgt h - pl y))‖ₑ ^ (2:ℝ))

/-- The plane `L²` mass of `gs` along the planes of `rotU U`, uniformly in `T`, `U`, the plane. -/
theorem lintegral_plane_gsOne_le {s : ℝ} (hs : 1 / 3 < s) (hs1 : s < 1) {L : ℝ} (hL : 0 ≤ L) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (ψ : R3 → ℂ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      (∀ x, ‖ψ x‖ ≤ 1) → (∀ x y, ‖ψ x - ψ y‖ ≤ L * ‖x - y‖) → (∀ x, 1 < ‖x‖ → ψ x = 0) →
      ∀ (U : Rot) (N : ℝ), 1 ≤ N → ∀ (P : MagPot), (∀ j, Integrable (fun y => (P.A j y : ℂ))) →
      (∀ j, Measurable (P.A j)) → ∀ x0 : R3,
        ∫⁻ w : ℂ, ‖gsOne ψ N U P (x0 - planeU U w)‖ₑ ^ (2 : ℝ) ≤
          C * (∑ j, slobNorm s (fun y => (P.A j y : ℂ))) ^ (2 : ℝ) := by
  obtain ⟨Cp, hCp, hp⟩ := lintegral_plane_sq_rpow_le_slobNorm hs 1
  obtain ⟨Cg, hCg, hg⟩ := slobNorm_gsOne_le (σ := s) (by linarith) hs1 hL
  refine ⟨Cp ^ (1 / 3 : ℝ) * Cg ^ (2 : ℝ), ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hCp)
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hCg),
    fun ψ hψ hψc hψ1 hψL hψ0 U N hN P hi hm x0 => ?_⟩
  set g := gsOne ψ N U P with hg_def
  have hN0 : 0 < N := by linarith
  have hgs : ContDiff ℝ ∞ g := contDiff_gsOne hψ hN0 U hi
  have hg1 : ∀ z, 1 < ‖z‖ → g z = 0 := fun z hz => by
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

/-- **The `L^∞_{e₃}L²` norm of `gs` in the frame of `habV U`**, uniformly in `T` and `U`: the
`mixLinf` factor of `lpchia_frame_le_c2`. -/
theorem mixLinf_gsOne_le {s : ℝ} (hs : 1 / 3 < s) (hs1 : s < 1) {L : ℝ} (hL : 0 ≤ L) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (ψ : R3 → ℂ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      (∀ x, ‖ψ x‖ ≤ 1) → (∀ x y, ‖ψ x - ψ y‖ ≤ L * ‖x - y‖) → (∀ x, 1 < ‖x‖ → ψ x = 0) →
      ∀ (U : Rot) (N : ℝ), 1 ≤ N → ∀ (P : MagPot), (∀ j, Integrable (fun y => (P.A j y : ℂ))) →
      (∀ j, Measurable (P.A j)) →
        mixLinf 2 (gsOne ψ N U P ∘ habV U) ≤
          C * ∑ j, slobNorm s (fun y => (P.A j y : ℂ)) := by
  obtain ⟨C, hC, h⟩ := lintegral_plane_gsOne_le hs hs1 hL
  refine ⟨C ^ (1 / 2 : ℝ), ENNReal.rpow_ne_top_of_nonneg (by norm_num) hC,
    fun ψ hψ hψc hψ1 hψL hψ0 U N hN P hi hm => ?_⟩
  unfold mixLinf
  refine iSup_le fun b => ?_
  rw [sliceP_habV_eq, show gsOne ψ N U P ∘ ⇑(rotU U) = fun y => gsOne ψ N U P (rotU U y) from rfl,
    sliceP_rotU_eq]
  calc _ ≤ (C * (∑ j, slobNorm s (fun y => (P.A j y : ℂ))) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow (h ψ hψ hψc hψ1 hψL hψ0 U N hN P hi hm _) (by norm_num)
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]; norm_num

open MathlibExt.Analysis.Scattering.UnboundedMagneticSrcSplit3D in
/-- `lapS a` is the function `lapE a` of lpchia. -/
theorem lapE_eq_lapS (a : 𝓢(R3, ℂ)) : lapE (⇑a) = lapS a := by
  funext x
  have h1 : ∀ j, BoundedMagneticCalderonStatement3D.pd j (⇑a) =
      ⇑(∂_{HabermanCGOSobolev3D.unitE j} a : 𝓢(R3, ℂ)) := fun j => by
    funext y; exact UnboundedMagneticCGO3D.pd_schwartz a j y
  simp only [lapE, lapS, h1, UnboundedMagneticCGO3D.pd_schwartz]

open MathlibExt.Analysis.Scattering.UnboundedMagneticSrcSplit3D in
/-- **The `conj(Δa)` term of the source against the localized test function**:
`|∫ conj(Δa) θw| ≤ ‖Δa‖_{X^{-1/2}} (C ‖w‖²_{X^{1/2}})^{1/2}` (duality + Lemma 6.1). -/
theorem enorm_integral_lapS_le (θ : 𝓢(R3, ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ, 1 ≤ τ → ∀ (F : HabFrame) (a w : 𝓢(R3, ℂ)),
      ‖∫ x, conj (lapS a x) * HabermanLocalizedSmall3D.schwartzMul θ w x‖ₑ ≤
        habXHat τ F (-(1 / 2)) (𝓕 (lapE (⇑a))) ^ (1 / 2 : ℝ) *
          (ENNReal.ofReal C * habX τ F (1 / 2) w) ^ (1 / 2 : ℝ) := by
  obtain ⟨C, hC, h⟩ := UnboundedMagneticA24Dual3D.habX_schwartzMul_le θ
  refine ⟨C, hC, fun τ hτ F a w => ?_⟩
  set L : 𝓢(R3, ℂ) := ∑ m, (∂_{HabermanCGOSobolev3D.unitE m}
    (∂_{HabermanCGOSobolev3D.unitE m} a) : 𝓢(R3, ℂ)) with hL
  have hLa : ∀ x, lapS a x = L x := fun x => by
    simp only [lapS, hL, sum_apply]
  have hF : (𝓕 (lapE (⇑a))) = ⇑(𝓕 L : 𝓢(R3, ℂ)) := by
    rw [SchwartzMap.fourier_coe, lapE_eq_lapS]; congr 1
  simp only [hLa]
  refine (UnboundedMagneticA24Dual3D.enorm_integral_conj_mul_le (by linarith) F L _).trans ?_
  rw [hF]
  gcongr
  exact h τ hτ F w

open MathlibExt.Analysis.Scattering.UnboundedMagneticSrcSplit3D in
/-- **The `conj(Δa)` term per frame** for the CGO amplitude `a = habAmp χ ψ N U P r`: Lemma lpchia
(`lpchia_frame_le_c2`) with its sup input (a), slice input (b) and the `L^∞L²` norm of `gs`. The
three quantities left as they are, `84 ‖∇(χu)‖²`, `192 Σ ‖∂ₗ((∂̄ᶜχ)u)‖²` (piece (c)), `N_σ(∂ₗ gs)`
(piece (e)) and `wMassF σ' (∂ₗ(χu))` (piece (d)), are the frame-dependent ones. -/
theorem enorm_integral_lapS_amp_le {s σ σ' L : ℝ} (hs : 1 / 3 < s) (hs1 : s < 1) (hσ0 : 0 < σ)
    (hσσ' : σ < σ') (hσ1 : σ < 1) (hL : 0 ≤ L) (θ : 𝓢(R3, ℂ)) :
    ∃ C Cs Cm : ℝ≥0∞, C ≠ ⊤ ∧ Cs ≠ ⊤ ∧ Cm ≠ ⊤ ∧ ∃ Cθ Ce : ℝ, 0 ≤ Cθ ∧ 0 ≤ Ce ∧
      ∀ (χ ψ : 𝓢(R3, ℂ)), HasCompactSupport (χ : R3 → ℂ) → HasCompactSupport (ψ : R3 → ℂ) →
      (∀ x, ‖ψ x‖ ≤ 1) → (∀ x y, ‖ψ x - ψ y‖ ≤ L * ‖x - y‖) → (∀ x, 1 < ‖x‖ → ψ x = 0) →
      ∀ {Rχ Bχ Bd : ℝ}, (∀ x, Rχ < ‖x‖ → χ x = 0) → (∀ x, ‖χ x‖ ≤ Bχ) →
      ∀ (U : Rot), (∀ x, ‖dbarEc (rotHabFrame U) (⇑χ) x‖ ≤ Bd) →
      ∀ (N : ℝ), 1 ≤ N → ∀ (P : MagPot), (∀ j, Integrable (fun y => (P.A j y : ℂ))) →
      (∀ j, Measurable (P.A j)) → (∀ j, slobNorm s (fun y => (P.A j y : ℂ)) ≠ ⊤) →
      ∀ (τ : ℝ), 1 ≤ τ → ∀ (r : ℝ) (w : 𝓢(R3, ℂ)),
        ‖∫ x, conj (lapS (habAmp χ ψ N U P r) x) * HabermanLocalizedSmall3D.schwartzMul θ w x‖ₑ ≤
          (84 * (∫⁻ ξ, ENNReal.ofReal (‖freq ξ‖ ^ 2) * ‖𝓕 (fun x => χ x * (jKer r U x *
              Complex.exp (-Complex.I * cauchyPhase (rotFrameZ U) (gsOne ψ N U P) x))) ξ‖ₑ ^ 2) +
            192 * (∑ l, ∫⁻ ξ, ‖𝓕 (BoundedMagneticCalderonStatement3D.pd l fun y =>
              dbarEc (rotHabFrame U) (⇑χ) y * (jKer r U y *
                Complex.exp (-Complex.I * cauchyPhase (rotFrameZ U) (gsOne ψ N U P) y))) ξ‖ₑ ^ 2) +
            48 * ∑ l, (C * (ENNReal.ofReal (Bχ * Real.exp (Ce * ∑ j,
                (slobNorm s (fun y => (P.A j y : ℂ))).toReal)) ^ 2 +
                2 * ENNReal.ofReal (Real.exp (Ce * ∑ j,
                  (slobNorm s (fun y => (P.A j y : ℂ))).toReal)) ^ (2 : ℝ) *
                  (ENNReal.ofReal Bd ^ (2 : ℝ) * volume (closedBall (0 : ℂ) (2 * Rχ)) +
                    ENNReal.ofReal Bχ ^ (2 : ℝ) *
                      (Cs * (∑ j, slobNorm s (fun y => (P.A j y : ℂ))) ^ (2 : ℝ)))) *
                habNs (habV U) σ (BoundedMagneticCalderonStatement3D.pd l (gsOne ψ N U P)) +
              (C * (Cm * ∑ j, slobNorm s (fun y => (P.A j y : ℂ))) *
                wMassF (habV U) σ' (BoundedMagneticCalderonStatement3D.pd l fun x => χ x *
                  (jKer r U x * Complex.exp (-Complex.I * cauchyPhase (rotFrameZ U)
                    (gsOne ψ N U P) x)))) ^ 2)) ^ (1 / 2 : ℝ) *
          (ENNReal.ofReal Cθ * habX τ (rotHabFrame U) (1 / 2) w) ^ (1 / 2 : ℝ) := by
  obtain ⟨C, hC, H⟩ :=
    lpchia_frame_le_c2 hσ0 hσσ' hσ1
  obtain ⟨Cs, hCs, Hs⟩ := slice_amp_le hs hs1 hL
  obtain ⟨Cm, hCm, Hm⟩ := mixLinf_gsOne_le hs hs1 hL
  obtain ⟨Cθ, hCθ, Hθ⟩ := enorm_integral_lapS_le θ
  obtain ⟨Ce, hCe, He⟩ := norm_exp_habPhase_le hs hs1
  refine ⟨C, Cs, Cm, hC, hCs, hCm, Cθ, Ce, hCθ, hCe, ?_⟩
  intro χ ψ hχc hψc hψ1 hψL hψ0 Rχ Bχ Bd hχR hχB U hdB N hN P hi hm ht τ hτ r w
  have hN0 : 0 < N := by linarith
  set g := gsOne ψ N U P with hg_def
  set u : R3 → ℂ := fun x => jKer r U x *
    Complex.exp (-Complex.I * cauchyPhase (rotFrameZ U) g x) with hu_def
  have hψs : ContDiff ℝ ∞ (ψ : R3 → ℂ) := ψ.smooth ⊤
  have hχs : ContDiff ℝ ∞ (χ : R3 → ℂ) := χ.smooth ⊤
  have hgs : ContDiff ℝ ∞ g := contDiff_gsOne hψs hN0 U hi
  have hgsc : HasCompactSupport g := hasCompactSupport_gsOne hψc N U P
  have hus : ContDiff ℝ ∞ u := (contDiff_jKer r U).mul (Complex.contDiff_exp.comp
    (contDiff_const.mul (contDiff_cauchyPhase (isUnitCR_rotFrameZ U) hgs hgsc)))
  have hK : ∀ x, ‖Complex.exp (-Complex.I * cauchyPhase (rotFrameZ U) g x)‖ ≤
      Real.exp (Ce * ∑ j, (slobNorm s (fun y => (P.A j y : ℂ))).toReal) :=
    He ψ ψ.continuous.measurable hψ1 hψ0 U N hN P hi hm ht
  have hM0 : ∀ x, ‖χ x * u x‖ ≤
      Bχ * Real.exp (Ce * ∑ j, (slobNorm s (fun y => (P.A j y : ℂ))).toReal) := fun x => by
    simp only [u, norm_mul, UnboundedMagneticD5cSlice3D.norm_jKer, one_mul]
    exact mul_le_mul (hχB x) (hK x) (norm_nonneg _) ((norm_nonneg _).trans (hχB x))
  have hla : lapE (⇑(habAmp χ ψ N U P r)) = lapE fun x => χ x * u x := by
    congr 1; funext x; rw [habAmp_apply hχc hψc hN0 U hi r x]; simp only [u, g]; ring
  have h1 := H (by linarith : (0 : ℝ) < τ) U hχs hχc hus hgs hgsc
    (fun x => dbarEc_amp_transport r U hgs hgsc x) hM0
    (Hs ψ hψs hψc hψ1 hψL hψ0 U N hN P hi hm χ hχs hχR hχB hdB hK r)
  have h2 := Hm ψ hψs hψc hψ1 hψL hψ0 U N hN P hi hm
  refine (Hθ τ hτ (rotHabFrame U) _ w).trans ?_
  rw [hla]
  gcongr ?_ * _
  refine ENNReal.rpow_le_rpow (h1.trans ?_) (by norm_num)
  gcongr with l

end MathlibExt.Analysis.Scattering.UnboundedMagneticA24Lap3D
