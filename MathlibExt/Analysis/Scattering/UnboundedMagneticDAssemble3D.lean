/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticDAvg3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticDJoint3D

/-!
# Piece (d5c-4): the frame-averaged bound of `DAvgStmt`

`davg_core`: for `1/3 < s < 1`, `ψ` as in `habNs_avg_le_R`, `χ` Schwartz with compact support,
`0 < σ' < 1/3`, there is `C` with
`∫_U (wMassF (habV U) σ' (pd l (χ e^{−iΦ_U})) + wMassF (habV U) σ' (χ e^{−iΦ_U}))² ≤ C`
for every potential of the class and `N ≥ 1`, given joint continuity of `(U, x) ↦ pd l Φ_U x`
(frozen `DJointStmt`, proved separately).

Per frame: `pd l (χ E) = E (pd l χ − i χ F_U)` with `E = e^{−iΦ_U}`, `F_U = pd l Φ_U`, so d5b
(`wMassF_sq_le_frame`) applies with the constants of d5c-1 (`ampE_bounds`); the two `F` terms are
averaged by d5c-2 (`avg_pdPhase_sq_le`, `avg_delta_le`).
-/

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticDAssemble3D

open MeasureTheory Set Metric Real
open scoped ENNReal FourierTransform SchwartzMap ContDiff
open UnboundedMagneticLpchiaWeight3D UnboundedMagneticDKernel3D UnboundedMagneticDFourier3D
open UnboundedMagneticDH1Dep3D UnboundedMagneticDPlaneGag3D UnboundedMagneticDFrame3D
open UnboundedMagneticDAmp3D UnboundedMagneticDAvg3D UnboundedMagneticDJoint3D
open UnboundedMagneticStability3D HabermanAveragedBourgain3D UnboundedMagneticA2AmpNorms3D
open MathlibExt.Analysis.Scattering.HabermanSliceSobolev3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPhase3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticFrameAvg3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticEskinRalston3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

theorem pd_mul_exp {χ Φ : R3 → ℂ} (hχ : Differentiable ℝ χ) (hΦ : Differentiable ℝ Φ) (l : Fin 3)
    (x : R3) :
    pd l (fun x => χ x * Complex.exp (-Complex.I * Φ x)) x =
      Complex.exp (-Complex.I * Φ x) * (pd l χ x + (-Complex.I * χ x) * pd l Φ x) := by
  have h := (hχ x).hasFDerivAt.mul ((((hΦ x).hasFDerivAt.const_mul (-Complex.I))).cexp)
  simp only [pd]
  rw [show (fun x => χ x * Complex.exp (-Complex.I * Φ x)) =
    (χ * fun x => Complex.exp (-Complex.I * Φ x)) from rfl, h.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

theorem add_sq_le_two (a b : ℝ≥0∞) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  have h := ENNReal.rpow_add_le_mul_rpow_add_rpow a b (p := 2) (by norm_num)
  simp only [ENNReal.rpow_two] at h
  norm_num at h
  calc (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := h
    _ = _ := by ring

theorem bound_lip_of_smooth {f : R3 → ℂ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    ∃ B : ℝ, 0 ≤ B ∧ (∀ x, ‖f x‖ ≤ B) ∧ ∀ x y, ‖f x - f y‖ ≤ B * ‖x - y‖ := by
  obtain ⟨B₁, hB₁⟩ := hf.continuous.bounded_above_of_compact_support hfc
  obtain ⟨L, hL⟩ := hf.lipschitzWith_of_hasCompactSupport hfc (by simp)
  refine ⟨max B₁ 0 + L, by positivity, fun x => (hB₁ x).trans ?_, fun x y => ?_⟩
  · linarith [le_max_left B₁ 0, L.2]
  · have := hL.dist_le_mul x y
    rw [dist_eq_norm, dist_eq_norm] at this
    exact this.trans (mul_le_mul_of_nonneg_right (by linarith [le_max_right B₁ 0])
      (norm_nonneg _))

theorem contDiff_pd {f : R3 → ℂ} (hf : ContDiff ℝ ∞ f) (l : Fin 3) : ContDiff ℝ ∞ (pd l f) :=
  (contDiff_infty_iff_fderiv.1 hf).2.clm_apply contDiff_const

/-- **d5c-4.** The frame-averaged bound, for any potential with only the facts about `A`. -/
theorem davg_core (R ε₀ s : ℝ) (hs13 : 1 / 3 < s) (hs1 : s < 1) (ψ : 𝓢(R3, ℂ))
    (hψ1 : ∀ x, ‖ψ x‖ ≤ 1) (hψs : tsupport (ψ : R3 → ℂ) ⊆ closedBall 0 1) (χ : 𝓢(R3, ℂ))
    (hχ : HasCompactSupport (χ : R3 → ℂ)) (σ' : ℝ) (h0 : 0 < σ') (h13 : σ' < 1 / 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ P : MagPot, (∀ j, MemLp (P.A j) 3 volume) →
      (∀ j, Measurable (P.A j)) → (∀ j x, x ∉ closedBall (0 : R3) R → P.A j x = 0) →
      ∑ j, slobNorm s (fun x => (P.A j x : ℂ)) ≤ ENNReal.ofReal ε₀ →
      ∀ N : ℝ, 1 ≤ N → ∀ l : Fin 3,
        ∫⁻ U, (wMassF (habV U) σ' (pd l fun x => χ x * ampE ψ N U P x) +
          wMassF (habV U) σ' (fun x => χ x * ampE ψ N U P x)) ^ 2 ∂rotRho ≤ ENNReal.ofReal C := by
  have hs0 : 0 < s := by linarith
  have hψc : HasCompactSupport (ψ : R3 → ℂ) :=
    HasCompactSupport.intro' (isCompact_closedBall 0 1) isClosed_closedBall
      fun z hz => image_eq_zero_of_notMem_tsupport fun hm => hz (hψs hm)
  have hψ0 : ∀ z : R3, 1 < ‖z‖ → (ψ : R3 → ℂ) z = 0 := fun z hz =>
    image_eq_zero_of_notMem_tsupport fun hm => by
      have := hψs hm
      rw [mem_closedBall_zero_iff] at this
      linarith
  -- the cutoff
  obtain ⟨ρχ, hρχ⟩ := hχ.isCompact.isBounded.subset_closedBall (0 : R3)
  set ρ := max ρχ 1
  have hρ1 : 1 ≤ ρ := le_max_right _ _
  have hχ0 : ∀ x : R3, ρ < ‖x‖ → (χ : R3 → ℂ) x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun hm => by
      have := hρχ hm
      rw [mem_closedBall_zero_iff] at this
      linarith [le_max_left ρχ 1]
  have hχd : ContDiff ℝ ∞ (χ : R3 → ℂ) := χ.smooth ⊤
  have hpdc : ∀ l, HasCompactSupport (pd l (χ : R3 → ℂ)) := fun l =>
    HasCompactSupport.intro (isCompact_closedBall (0 : R3) ρ) fun x hx =>
      pd_eq_zero_of_far hχ0 l (by simpa [mem_closedBall_zero_iff] using hx)
  obtain ⟨B₀, hB₀, hB₀b, hB₀l⟩ := bound_lip_of_smooth hχd hχ
  have hBl : ∀ l : Fin 3, ∃ B : ℝ, 0 ≤ B ∧ (∀ x, ‖pd l (χ : R3 → ℂ) x‖ ≤ B) ∧
      ∀ x y, ‖pd l (χ : R3 → ℂ) x - pd l (χ : R3 → ℂ) y‖ ≤ B * ‖x - y‖ := fun l =>
    bound_lip_of_smooth (contDiff_pd hχd l) (hpdc l)
  choose Bl hBl0 hBlb hBll using hBl
  set B := B₀ + ∑ l, Bl l
  have hsumBl : ∀ l, Bl l ≤ ∑ l, Bl l := fun l =>
    Finset.single_le_sum (f := Bl) (fun i _ => hBl0 i) (Finset.mem_univ l)
  have hB0 : 0 ≤ B := add_nonneg hB₀ (Finset.sum_nonneg fun i _ => hBl0 i)
  have hB₀B : B₀ ≤ B := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hBl0 i)
  have hBlB : ∀ l, Bl l ≤ B := fun l => (hsumBl l).trans (le_add_of_nonneg_left hB₀)
  -- the amplitude constants
  obtain ⟨C₁, C₂, hC₁, hC₂, hamp⟩ := ampE_bounds hs13 hs1
  set S := max ε₀ 0
  have hS0 : 0 ≤ S := le_max_right _ _
  set K := Real.exp (C₁ * S)
  set Hh := Real.exp (C₁ * S) * (2 * (C₂ * S) * Real.exp (C₂ * S))
  obtain ⟨Cf, hCf, hfr⟩ := wMassF_sq_le_frame h0 h13 (ρ := ρ) (B := B) (L := B) (K := K)
    (Hh := Hh) (by linarith) hB0 hB0 (Real.exp_pos _).le (by positivity)
  obtain ⟨CA, hCA, hAv⟩ := avg_pdPhase_sq_le R ε₀ s hs0 hs1 ψ hψ1 hψs (Rb := ρ + 1)
    (by linarith)
  obtain ⟨CD, hCD, hDv⟩ := avg_delta_le R ε₀ s hs0 hs1 ψ hψ1 hψs h0 (by linarith)
    (Rb := ρ + 1) (by linarith)
  set T : ℝ≥0∞ := 4 * Cf * (1 + CA) + 4 * Cf * CD
  have hT : T ≠ ⊤ := ENNReal.add_ne_top.2
    ⟨ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) hCf)
      (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hCA⟩),
     ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) hCf) hCD⟩
  refine ⟨T.toReal, ENNReal.toReal_nonneg, fun P hL3 hm hv hsl N hN l => ?_⟩
  have hN0 : 0 < N := by linarith
  have hA := integrable_A_of_memLp hL3 hv
  have hslt : ∀ j, slobNorm s (fun y => (P.A j y : ℂ)) ≠ ⊤ := fun j =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      ((Finset.single_le_sum (f := fun j => slobNorm s (fun y => (P.A j y : ℂ)))
        (fun _ _ => zero_le) (Finset.mem_univ j)).trans hsl)
  have hSs : ∑ j, (slobNorm s (fun y => (P.A j y : ℂ))).toReal ≤ S := by
    rw [← ENNReal.toReal_sum fun j _ => hslt j]
    calc _ ≤ (ENNReal.ofReal ε₀).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsl
      _ = S := ENNReal.toReal_ofReal'
  have hjoint := (UnboundedMagneticDJoint3D.dJoint_holds ψ hψs N hN P hA l).2
  -- one frame
  obtain ⟨Fu, hFu⟩ : ∃ Fu : Rot → R3 → ℂ,
      ∀ U, Fu U = pd l (cauchyPhase (rotFrameZ U) (gsOne ψ N U P)) := ⟨_, fun _ => rfl⟩
  have hAv' := hAv P hL3 hsl hm hv N hN l
  have hDv' := hDv P hL3 hsl hm hv N hN l hjoint
  simp only [← hFu] at hjoint hAv' hDv'
  set AU : Rot → ℝ≥0∞ := fun U => ∫⁻ x in closedBall (0 : R3) (ρ + 1), ‖Fu U x‖ₑ ^ 2
  set DU : Rot → ℝ≥0∞ := fun U => ∫⁻ w in ball (0 : ℂ) 1,
    (∫⁻ x in closedBall (0 : R3) (ρ + 1), ‖Fu U (x + planeV (habV U) w) - Fu U x‖ₑ ^ 2) /
      ‖w‖ₑ ^ (2 + 2 * σ')
  have hframe : ∀ U : Rot,
      (wMassF (habV U) σ' (pd l fun x => χ x * ampE ψ N U P x) +
        wMassF (habV U) σ' (fun x => χ x * ampE ψ N U P x)) ^ 2 ≤
      4 * Cf * (1 + AU U) + 4 * Cf * DU U := by
    intro U
    obtain ⟨hEK, hEH⟩ := hamp ψ (ψ.smooth ⊤) hψ1 hψ0 U N hN P hA hm hslt S hSs
    have hΦd : Differentiable ℝ (cauchyPhase (rotFrameZ U) (gsOne ψ N U P)) :=
      (contDiff_habPhase (ψ.smooth ⊤) hψc hN0 U hA).differentiable (by simp)
    have hFc : Continuous (Fu U) := hjoint.comp (continuous_const.prodMk continuous_id)
    have hEc : Continuous (ampE ψ N U P) :=
      Complex.continuous_exp.comp (continuous_const.mul hΦd.continuous)
    have e1 : (pd l fun x => χ x * ampE ψ N U P x) =
        fun x => ampE ψ N U P x * (pd l (χ : R3 → ℂ) x + (-Complex.I * χ x) * Fu U x) :=
      funext fun x => by rw [hFu]; exact pd_mul_exp (hχd.differentiable (by simp)) hΦd l x
    have e0 : (fun x => χ x * ampE ψ N U P x) =
        fun x => ampE ψ N U P x * (χ x + (fun _ => (0 : ℂ)) x * Fu U x) := by
      funext x; simp only [zero_mul, add_zero]; ring
    have hm1 := hfr (habV U) (ampE ψ N U P) (pd l (χ : R3 → ℂ)) (fun x => -Complex.I * χ x) (Fu U)
      hEc (contDiff_pd hχd l).continuous (continuous_const.mul χ.continuous) hFc hEK hEH
      (fun x hx => pd_eq_zero_of_far hχ0 l hx) (fun x hx => by simp [hχ0 x hx])
      (fun x => (hBlb l x).trans (hBlB l)) (fun x => by simpa using (hB₀b x).trans hB₀B)
      (fun x y => (hBll l x y).trans (mul_le_mul_of_nonneg_right (hBlB l) (norm_nonneg _)))
      (fun x y => by
        rw [← mul_sub, norm_mul, norm_neg, Complex.norm_I, one_mul]
        exact (hB₀l x y).trans (mul_le_mul_of_nonneg_right hB₀B (norm_nonneg _)))
    have hm0 := hfr (habV U) (ampE ψ N U P) (χ : R3 → ℂ) (fun _ => (0 : ℂ)) (Fu U)
      hEc χ.continuous continuous_const hFc hEK hEH hχ0 (fun _ _ => rfl)
      (fun x => (hB₀b x).trans hB₀B) (fun _ => by simpa using hB0)
      (fun x y => (hB₀l x y).trans (mul_le_mul_of_nonneg_right hB₀B (norm_nonneg _)))
      (fun x y => by simpa using mul_nonneg hB0 (norm_nonneg (x - y)))
    rw [e1, e0]
    refine (add_sq_le_two _ _).trans ?_
    calc 2 * wMassF (habV U) σ' (fun x => ampE ψ N U P x *
            (pd l (χ : R3 → ℂ) x + (-Complex.I * χ x) * Fu U x)) ^ 2 +
          2 * wMassF (habV U) σ' (fun x => ampE ψ N U P x *
            (χ x + (fun _ => (0 : ℂ)) x * Fu U x)) ^ 2
        ≤ 2 * (Cf * (1 + AU U) + Cf * DU U) + 2 * (Cf * (1 + AU U) + Cf * DU U) := by
          gcongr
      _ = _ := by ring
  -- the average
  have hAm : Measurable AU := by
    have h := (hjoint.measurable.eNorm.pow_const 2).lintegral_prod_right'
      (ν := volume.restrict (closedBall (0 : R3) (ρ + 1)))
    exact h
  calc ∫⁻ U, (wMassF (habV U) σ' (pd l fun x => χ x * ampE ψ N U P x) +
          wMassF (habV U) σ' (fun x => χ x * ampE ψ N U P x)) ^ 2 ∂rotRho
      ≤ ∫⁻ U, (4 * Cf * (1 + AU U) + 4 * Cf * DU U) ∂rotRho := lintegral_mono hframe
    _ = 4 * Cf * (1 + ∫⁻ U, AU U ∂rotRho) + 4 * Cf * ∫⁻ U, DU U ∂rotRho := by
        have hc : 4 * Cf ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) hCf
        rw [lintegral_add_left ((hAm.const_add 1).const_mul _),
          lintegral_const_mul' _ _ hc, lintegral_const_mul' _ _ hc,
          lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    _ ≤ T := add_le_add (mul_le_mul_right (add_le_add le_rfl hAv') _) (mul_le_mul_right hDv' _)
    _ = ENNReal.ofReal T.toReal := (ENNReal.ofReal_toReal hT).symm

end MathlibExt.Analysis.Scattering.UnboundedMagneticDAssemble3D
