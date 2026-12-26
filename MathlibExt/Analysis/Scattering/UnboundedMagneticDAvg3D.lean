/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticDAmp3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticDH1Dep3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticDFourier3D

/-!
# Piece (d5c-2): frame averages of the two `F` terms, `F_U = pd l Φ_U`

* `lintegral_h1_weight_le`: `∫ h1Bound(R|ξ|) (1 + |ξ|^{2(σ'+ε)}) (Σⱼ 2|𝓕 nsHⱼ|)² ≤ C`, uniformly in
  the class and `N ≥ 1` (`h1Bound_mul_le` + d4, needs `σ' + 2ε < s`).
* `avg_pdPhase_sq_le`: `∫_U ∫_{B_R} |pd l Φ_U|² ≤ C` (d2 `lemma_h1_ball_dep`).
-/

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticDAvg3D

open MeasureTheory Set Metric Real
open scoped ENNReal FourierTransform SchwartzMap ContDiff
open UnboundedMagneticLpchiaWeight3D UnboundedMagneticDKernel3D UnboundedMagneticDFourier3D
open UnboundedMagneticDH1Dep3D UnboundedMagneticDPlaneGag3D UnboundedMagneticDFrame3D
open UnboundedMagneticLpchiaWeight3D
open UnboundedMagneticStability3D HabermanAveragedBourgain3D UnboundedMagneticA2AmpNorms3D
open MathlibExt.Analysis.Scattering.HabermanLemmaH1
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPhase3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticFrameAvg3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticEskinRalston3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

theorem sq_sum_two_le (a : Fin 3 → ℝ) : (∑ j, 2 * a j) ^ 2 ≤ 12 * ∑ j, a j ^ 2 := by
  have h2 := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j : Fin 3 => 2 * a j)
  simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat] at h2
  refine h2.trans (le_of_eq ?_)
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The frequency weight left by the frame-dependent Lemma h1. -/
theorem lintegral_h1_weight_le (R ε₀ s : ℝ) (hs : 0 < s) (hs1 : s < 1) (ψ : 𝓢(R3, ℂ))
    (hψ1 : ∀ x, ‖ψ x‖ ≤ 1) (hψs : tsupport (ψ : R3 → ℂ) ⊆ closedBall 0 1) {Rb σ' ε : ℝ}
    (hRb : 0 ≤ Rb) (hσ : 0 ≤ σ') (hε : 0 < ε) (hr : σ' + 2 * ε < s) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ P : MagPot,
      (∀ j, MemLp (P.A j) 3 volume) →
      ∑ j, slobNorm s (fun y => (P.A j y : ℂ)) ≤ ENNReal.ofReal ε₀ →
      (∀ j, Measurable (P.A j)) → (∀ j x, x ∉ closedBall (0 : R3) R → P.A j x = 0) →
      ∀ N : ℝ, 1 ≤ N →
        ∫⁻ ξ, ENNReal.ofReal (h1Bound (Rb * ‖ξ‖) * (1 + ‖ξ‖ ^ (2 * (σ' + ε))) *
          (∑ j, 2 * ‖𝓕 (nsH ψ N P j) ξ‖) ^ 2) ≤ C := by
  obtain ⟨Ch, hCh, hh⟩ := h1Bound_mul_le hRb hσ hε
  obtain ⟨C4, hC4, h4⟩ := nsH_fourier_le R ε₀ s hs hs1 ψ hψ1 hψs (r := σ' + 2 * ε)
    (by positivity) hr
  refine ⟨ENNReal.ofReal (12 * Ch) * (3 * C4), ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top (by norm_num) hC4), fun P hL3 hsl hm hv N hN => ?_⟩
  have hb := fun j => h4 P hL3 hsl hm hv N hN j
  have hHi : ∀ j, Integrable (nsH ψ N P j) := fun j =>
    (hb j).1.integrable_of_hasCompactSupport (hb j).2.1
  have hFc : ∀ j, Continuous (𝓕 (nsH ψ N P j)) := fun j =>
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (by exact continuous_inner) (hHi j)
  have hmj : ∀ j, Measurable fun ξ : R3 =>
      ENNReal.ofReal (‖ξ‖ ^ (2 * (σ' + 2 * ε)) + 1) * ‖𝓕 (nsH ψ N P j) ξ‖ₑ ^ 2 := fun j =>
    ((measurable_norm.pow_const _).add measurable_const).ennreal_ofReal.mul
      ((hFc j).measurable.eNorm.pow_const _)
  have hpt : ∀ ξ : R3, ENNReal.ofReal (h1Bound (Rb * ‖ξ‖) * (1 + ‖ξ‖ ^ (2 * (σ' + ε))) *
      (∑ j, 2 * ‖𝓕 (nsH ψ N P j) ξ‖) ^ 2) ≤ ENNReal.ofReal (12 * Ch) *
        ∑ j, ENNReal.ofReal (‖ξ‖ ^ (2 * (σ' + 2 * ε)) + 1) * ‖𝓕 (nsH ψ N P j) ξ‖ₑ ^ 2 := by
    intro ξ
    have e : ∀ j, ENNReal.ofReal (‖ξ‖ ^ (2 * (σ' + 2 * ε)) + 1) * ‖𝓕 (nsH ψ N P j) ξ‖ₑ ^ 2 =
        ENNReal.ofReal ((‖ξ‖ ^ (2 * (σ' + 2 * ε)) + 1) * ‖𝓕 (nsH ψ N P j) ξ‖ ^ 2) := fun j => by
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
        ← ENNReal.ofReal_mul (by positivity)]
    simp only [e]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := hh ‖ξ‖ (norm_nonneg _)
    have h2 := sq_sum_two_le fun j => ‖𝓕 (nsH ψ N P j) ξ‖
    have hh0 : 0 ≤ h1Bound (Rb * ‖ξ‖) * (1 + ‖ξ‖ ^ (2 * (σ' + ε))) :=
      mul_nonneg (UnboundedMagneticQPhaseRate3D.h1Bound_nonneg' _) (by positivity)
    calc h1Bound (Rb * ‖ξ‖) * (1 + ‖ξ‖ ^ (2 * (σ' + ε))) * (∑ j, 2 * ‖𝓕 (nsH ψ N P j) ξ‖) ^ 2
        ≤ (Ch * (‖ξ‖ ^ (2 * (σ' + 2 * ε)) + 1)) * (12 * ∑ j, ‖𝓕 (nsH ψ N P j) ξ‖ ^ 2) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = 12 * Ch * ∑ j, (‖ξ‖ ^ (2 * (σ' + 2 * ε)) + 1) * ‖𝓕 (nsH ψ N P j) ξ‖ ^ 2 := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
  calc _ ≤ ∫⁻ ξ, ENNReal.ofReal (12 * Ch) *
        ∑ j, ENNReal.ofReal (‖ξ‖ ^ (2 * (σ' + 2 * ε)) + 1) * ‖𝓕 (nsH ψ N P j) ξ‖ₑ ^ 2 :=
        lintegral_mono hpt
    _ = ENNReal.ofReal (12 * Ch) * ∑ j,
        ∫⁻ ξ, ENNReal.ofReal (‖ξ‖ ^ (2 * (σ' + 2 * ε)) + 1) * ‖𝓕 (nsH ψ N P j) ξ‖ₑ ^ 2 := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum _ fun j _ => hmj j]
    _ ≤ ENNReal.ofReal (12 * Ch) * ∑ _j : Fin 3, C4 := by
        gcongr with j
        have := (hb j).2.2.2
        simpa only [ENNReal.rpow_two] using this
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_ofNat]

/-- The Fourier majorant of `gsOne` in every frame. -/
theorem enorm_fourier_gsOne_le {ψ : R3 → ℂ} {N : ℝ} (hN : 0 < N) (U : Rot) {P : MagPot}
    (hA : ∀ j, Integrable (fun y => (P.A j y : ℂ))) (hHi : ∀ j, Integrable (nsH ψ N P j))
    (ξ : R3) :
    ‖𝓕 (gsOne ψ N U P) ξ‖ₑ ≤ ENNReal.ofReal (∑ j, 2 * ‖𝓕 (nsH ψ N P j) ξ‖) := by
  rw [gsOne_eq_sum hN _ U hA, fourier_sum_mul hHi, ← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_))
  rw [norm_mul]
  gcongr
  exact norm_le_two_of_isUnitCR (isUnitCR_rotFrameZ U) j

/-- **d5c-2a.** The frame average of `∫_{B_R} |pd l Φ_U|²`. -/
theorem avg_pdPhase_sq_le (R ε₀ s : ℝ) (hs : 0 < s) (hs1 : s < 1) (ψ : 𝓢(R3, ℂ))
    (hψ1 : ∀ x, ‖ψ x‖ ≤ 1) (hψs : tsupport (ψ : R3 → ℂ) ⊆ closedBall 0 1) {Rb : ℝ}
    (hRb : 1 ≤ Rb) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ P : MagPot,
      (∀ j, MemLp (P.A j) 3 volume) →
      ∑ j, slobNorm s (fun y => (P.A j y : ℂ)) ≤ ENNReal.ofReal ε₀ →
      (∀ j, Measurable (P.A j)) → (∀ j x, x ∉ closedBall (0 : R3) R → P.A j x = 0) →
      ∀ N : ℝ, 1 ≤ N → ∀ l : Fin 3,
        ∫⁻ U, (∫⁻ x in closedBall (0 : R3) Rb,
          ‖pd l (cauchyPhase (rotFrameZ U) (gsOne ψ N U P)) x‖ₑ ^ 2) ∂rotRho ≤ C := by
  obtain ⟨C, hC, hw⟩ := lintegral_h1_weight_le R ε₀ s hs hs1 ψ hψ1 hψs (Rb := Rb) (σ' := 0)
    (ε := s / 4) (by linarith) le_rfl (by positivity) (by linarith)
  obtain ⟨C4, hC4, h4⟩ := nsH_fourier_le R ε₀ s hs hs1 ψ hψ1 hψs (r := s / 2)
    (by positivity) (by linarith)
  refine ⟨C, hC, fun P hL3 hsl hm hv N hN l => ?_⟩
  have hN0 : 0 < N := by linarith
  have hA := integrable_A_of_memLp hL3 hv
  have hb := fun j => h4 P hL3 hsl hm hv N hN j
  have hHi : ∀ j, Integrable (nsH ψ N P j) := fun j =>
    (hb j).1.integrable_of_hasCompactSupport (hb j).2.1
  have hψc : HasCompactSupport (ψ : R3 → ℂ) :=
    HasCompactSupport.intro' (isCompact_closedBall 0 1) isClosed_closedBall
      fun z hz => image_eq_zero_of_notMem_tsupport fun hm => hz (hψs hm)
  have hψ0 : ∀ z : R3, 1 < ‖z‖ → (ψ : R3 → ℂ) z = 0 := fun z hz =>
    image_eq_zero_of_notMem_tsupport fun hm => by
      have := hψs hm
      rw [mem_closedBall_zero_iff] at this
      linarith
  have hWm : Measurable fun ξ : R3 => ENNReal.ofReal (∑ j, 2 * ‖𝓕 (nsH ψ N P j) ξ‖) := by
    refine (Finset.measurable_sum _ fun j _ => measurable_const.mul ?_).ennreal_ofReal
    exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (by exact continuous_inner) (hHi j)).measurable.norm
  have hH := lemma_h1_ball_dep (g := fun U => gsOne ψ N U P)
    (fun U => contDiff_gsOne (ψ.smooth ⊤) hN0 U hA) (fun U => hasCompactSupport_gsOne hψc N U P)
    (fun U y hy => by rw [gsOne_apply, hψ0 y hy, zero_mul]) l hWm
    (fun U ξ => enorm_fourier_gsOne_le hN0 U hA hHi ξ) hRb
  refine hH.trans ((lintegral_mono fun ξ => ?_).trans (hw P hL3 hsl hm hv N hN))
  rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul
    (UnboundedMagneticQPhaseRate3D.h1Bound_nonneg' _)]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (by positivity))
  exact le_mul_of_one_le_right (UnboundedMagneticQPhaseRate3D.h1Bound_nonneg' _)
    (le_add_of_nonneg_right (by positivity))

theorem fourier_translate_sub {g : R3 → ℂ} (hg : Continuous g) (hgc : HasCompactSupport g)
    (h ξ : R3) :
    𝓕 (fun x => g (x + h) - g x) ξ = ((𝐞 (inner ℝ h ξ) : ℂ) - 1) * 𝓕 g ξ := by
  have hgi : Integrable g := hg.integrable_of_hasCompactSupport hgc
  have hti : Integrable (fun x => g (x + h)) :=
    (hg.comp (continuous_id.add continuous_const)).integrable_of_hasCompactSupport
      (hasCompactSupport_translate hgc h)
  have : 𝓕 (fun x => g (x + h) - g x) ξ = 𝓕 (fun x => g (x + h)) ξ - 𝓕 g ξ := by
    rw [Real.fourier_eq, Real.fourier_eq, Real.fourier_eq, ← integral_sub
      ((Real.fourierIntegral_convergent_iff ξ).2 hti)
      ((Real.fourierIntegral_convergent_iff ξ).2 hgi)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    simp only [smul_sub]
  rw [this, fourier_comp_add]; ring

theorem cauchyPhase_comp_add (ζ0 : Fin 3 → ℂ) (g : R3 → ℂ) (v x : R3) :
    cauchyPhase ζ0 (fun y => g (y + v)) x = cauchyPhase ζ0 g (x + v) := by
  simp only [cauchyPhase, sub_add_eq_add_sub]

theorem pd_eq_zero_of_far {g : R3 → ℂ} {ρ : ℝ} (hg : ∀ z, ρ < ‖z‖ → g z = 0) (l : Fin 3)
    {z : R3} (hz : ρ < ‖z‖) : pd l g z = 0 := by
  have : g =ᶠ[nhds z] fun _ => 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with y hy
      using hg y hy
  simp [pd, this.fderiv_eq]

/-- `pd l Φ[g(· + v) − g] = (pd l Φ[g])(· + v) − pd l Φ[g]`. -/
theorem pd_phase_translate_sub {ζ0 : Fin 3 → ℂ} (hζ : IsUnitCR ζ0) {g : R3 → ℂ}
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ : ∀ z, ρ < ‖z‖ → g z = 0) (v : R3) (l : Fin 3) (x : R3) :
    pd l (cauchyPhase ζ0 (fun y => g (y + v) - g y)) x =
      pd l (cauchyPhase ζ0 g) (x + v) - pd l (cauchyPhase ζ0 g) x := by
  have hgt : ContDiff ℝ ∞ (fun y => g (y + v)) := hg.comp (contDiff_id.add contDiff_const)
  have hgv : ContDiff ℝ ∞ (fun y => g (y + v) - g y) := hgt.sub hg
  have hgvc : HasCompactSupport (fun y => g (y + v) - g y) :=
    (hasCompactSupport_translate hgc v).sub hgc
  have hd : (pd l fun y => g (y + v) - g y) = fun y => pd l g (y + v) - pd l g y := by
    funext y
    simp only [pd]
    have hD := ((hgt.differentiable (by simp)) y).hasFDerivAt.sub
      ((hg.differentiable (by simp)) y).hasFDerivAt
    rw [show (fun y => g (y + v) - g y) = (fun y => g (y + v)) - g from rfl, hD.fderiv,
      sub_apply, fderiv_comp_add_right]
  have hpdc : Continuous (pd l g) :=
    (hg.continuous_fderiv (by simp)).clm_apply continuous_const
  rw [pd_cauchyPhase hζ hgv hgvc l, hd, BoundedMagneticCalderonProp33Smooth3D.cauchyPhase_sub hζ
    (g₁ := fun y => pd l g (y + v)) (hpdc.comp (continuous_id.add continuous_const)) hpdc
    (ρ := ρ + ‖v‖)
    (fun z hz => pd_eq_zero_of_far hρ l (by
      have := norm_sub_norm_le z (-v)
      rw [sub_neg_eq_add, norm_neg] at this
      linarith))
    (fun z hz => pd_eq_zero_of_far hρ l (by linarith [norm_nonneg v])) x,
    cauchyPhase_comp_add, ← pd_cauchyPhase hζ hg hgc l]

theorem continuous_planeV_habV :
    Continuous fun q : Rot × ℂ => planeV (habV q.1) q.2 := by
  have hU : ∀ y : R3, Continuous fun q : Rot × ℂ => habV q.1 y := fun y =>
    (continuous_subtype_val.comp continuous_fst).clm_apply continuous_const
  simp only [planeV]
  exact ((Complex.continuous_re.comp continuous_snd).smul (hU _)).add
    ((Complex.continuous_im.comp continuous_snd).smul (hU _))

theorem norm_fourierChar_sub_one_le_rpow {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1) (θ : ℝ) :
    ‖(𝐞 θ : ℂ) - 1‖ ≤ 2 * (2 * π * |θ|) ^ β := by
  have h := sq_norm_fourierChar_sub_one_le h0 h1 θ
  have e : 4 * (2 * π * |θ|) ^ (2 * β) = (2 * (2 * π * |θ|) ^ β) ^ 2 := by
    rw [mul_pow, ← Real.rpow_natCast ((2 * π * |θ|) ^ β), ← Real.rpow_mul (by positivity)]
    norm_num; ring_nf
  rw [e] at h
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 h

/-- **d5c-2b.** The frame average of the plane-difference term of `F_U = pd l Φ_U`,
given joint continuity of `(U, x) ↦ pd l Φ_U x` (frozen `DJointStmt`). -/
theorem avg_delta_le (R ε₀ s : ℝ) (hs : 0 < s) (hs1 : s < 1) (ψ : 𝓢(R3, ℂ))
    (hψ1 : ∀ x, ‖ψ x‖ ≤ 1) (hψs : tsupport (ψ : R3 → ℂ) ⊆ closedBall 0 1) {σ' : ℝ}
    (h0 : 0 < σ') (hσs : σ' < s) {Rb : ℝ} (hRb : 2 ≤ Rb) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ P : MagPot,
      (∀ j, MemLp (P.A j) 3 volume) →
      ∑ j, slobNorm s (fun y => (P.A j y : ℂ)) ≤ ENNReal.ofReal ε₀ →
      (∀ j, Measurable (P.A j)) → (∀ j x, x ∉ closedBall (0 : R3) R → P.A j x = 0) →
      ∀ N : ℝ, 1 ≤ N → ∀ l : Fin 3,
      Continuous (fun p : Rot × R3 => pd l (cauchyPhase (rotFrameZ p.1) (gsOne ψ N p.1 P)) p.2) →
        ∫⁻ U, (∫⁻ w in ball (0 : ℂ) 1,
          (∫⁻ x in closedBall (0 : R3) Rb,
            ‖pd l (cauchyPhase (rotFrameZ U) (gsOne ψ N U P)) (x + planeV (habV U) w) -
              pd l (cauchyPhase (rotFrameZ U) (gsOne ψ N U P)) x‖ₑ ^ 2) /
            ‖w‖ₑ ^ (2 + 2 * σ')) ∂rotRho ≤ C := by
  set ε := (s - σ') / 4 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  set β := σ' + ε
  have hβ0 : 0 < β := by positivity
  have hβ1 : β ≤ 1 := by simp only [β, hε]; linarith
  set p : ℝ := 2 + 2 * σ'
  obtain ⟨Cw, hCw, hw⟩ := lintegral_h1_weight_le R ε₀ s hs hs1 ψ hψ1 hψs (Rb := Rb)
    (σ' := σ') (ε := ε) (by linarith) h0.le hε0 (by rw [hε]; linarith)
  set I := ∫⁻ w in ball (0 : ℂ) 1, ENNReal.ofReal (‖w‖ ^ (-(p - 2 * β)))
  have hI : I ≠ ⊤ := (UnboundedMagneticDKernel3D.lintegral_ball_rpow_lt_top (by simp only [p, β]; linarith)).ne
  set K : ℝ≥0∞ := ENNReal.ofReal (4 * ((2 * π) ^ β) ^ 2)
  obtain ⟨C4, hC4, h4⟩ := nsH_fourier_le R ε₀ s hs hs1 ψ hψ1 hψs (r := s / 2)
    (by positivity) (by linarith)
  refine ⟨K * Cw * I, ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hCw) hI,
    fun P hL3 hsl hm hv N hN l hjoint => ?_⟩
  have hN0 : 0 < N := by linarith
  have hA := integrable_A_of_memLp hL3 hv
  have hb := fun j => h4 P hL3 hsl hm hv N hN j
  have hHi : ∀ j, Integrable (nsH ψ N P j) := fun j =>
    (hb j).1.integrable_of_hasCompactSupport (hb j).2.1
  have hψc : HasCompactSupport (ψ : R3 → ℂ) :=
    HasCompactSupport.intro' (isCompact_closedBall 0 1) isClosed_closedBall
      fun z hz => image_eq_zero_of_notMem_tsupport fun hm => hz (hψs hm)
  have hψ0 : ∀ z : R3, 1 < ‖z‖ → (ψ : R3 → ℂ) z = 0 := fun z hz =>
    image_eq_zero_of_notMem_tsupport fun hm => by
      have := hψs hm
      rw [mem_closedBall_zero_iff] at this
      linarith
  obtain ⟨Fu, hFu⟩ : ∃ Fu : Rot → R3 → ℂ,
      ∀ U, Fu U = pd l (cauchyPhase (rotFrameZ U) (gsOne ψ N U P)) := ⟨_, fun _ => rfl⟩
  simp only [← hFu] at hjoint ⊢
  have hg : ∀ U, ContDiff ℝ ∞ (gsOne ψ N U P) := fun U => contDiff_gsOne (ψ.smooth ⊤) hN0 U hA
  have hgc : ∀ U, HasCompactSupport (gsOne ψ N U P) := fun U => hasCompactSupport_gsOne hψc N U P
  have hg0 : ∀ U y, 1 < ‖y‖ → gsOne ψ N U P y = 0 := fun U y hy => by
    rw [gsOne_apply, hψ0 y hy, zero_mul]
  -- the integrand, jointly measurable
  set H : (Rot × ℂ) × R3 → ℝ≥0∞ := fun q =>
    ‖Fu q.1.1 (q.2 + planeV (habV q.1.1) q.1.2) - Fu q.1.1 q.2‖ₑ ^ 2
  have hHm : Measurable H := by
    have hj : Continuous fun p : Rot × R3 => Fu p.1 p.2 := hjoint
    have hk1 : Continuous fun q : (Rot × ℂ) × R3 => (q.1.1, q.2 + planeV (habV q.1.1) q.1.2) :=
      continuous_fst.fst.prodMk (continuous_snd.add (continuous_planeV_habV.comp continuous_fst))
    have hk2 : Continuous fun q : (Rot × ℂ) × R3 => (q.1.1, q.2) :=
      continuous_fst.fst.prodMk continuous_snd
    have hc1 : Continuous fun q : (Rot × ℂ) × R3 => Fu q.1.1 (q.2 + planeV (habV q.1.1) q.1.2) :=
      hj.comp hk1
    have hc2 : Continuous fun q : (Rot × ℂ) × R3 => Fu q.1.1 q.2 := hj.comp hk2
    exact (hc1.sub hc2).measurable.eNorm.pow_const 2
  set G : Rot × ℂ → ℝ≥0∞ := fun q => ∫⁻ x in closedBall (0 : R3) Rb, H (q, x)
  have hGm : Measurable G := hHm.lintegral_prod_right'
  have hfm : Measurable fun q : Rot × ℂ => G q * (‖q.2‖ₑ ^ p)⁻¹ :=
    hGm.mul ((measurable_eNorm.comp measurable_snd).pow_const _).inv
  -- each `w` in the ball
  have hwb : ∀ w : ℂ, ‖w‖ < 1 → ∫⁻ U, G (U, w) ∂rotRho ≤
      K * ENNReal.ofReal (‖w‖ ^ (2 * β)) * Cw := by
    intro w hw1
    set gU : Rot → R3 → ℂ := fun U y => gsOne ψ N U P (y + planeV (habV U) w) - gsOne ψ N U P y
    have hvn : ∀ U, ‖planeV (habV U) w‖ = ‖w‖ := fun U => norm_planeV _ w
    have hgU : ∀ U, ContDiff ℝ ∞ (gU U) := fun U =>
      ((hg U).comp (contDiff_id.add contDiff_const)).sub (hg U)
    have hgUc : ∀ U, HasCompactSupport (gU U) := fun U =>
      (hasCompactSupport_translate (hgc U) _).sub (hgc U)
    have hgU0 : ∀ U y, 2 < ‖y‖ → gU U y = 0 := fun U y hy => by
      have h1 : 1 < ‖y + planeV (habV U) w‖ := by
        have := norm_sub_norm_le y (-planeV (habV U) w)
        rw [sub_neg_eq_add, norm_neg, hvn U] at this
        linarith
      simp only [gU, hg0 U _ h1, hg0 U y (by linarith), sub_zero]
    set W : R3 → ℝ≥0∞ := fun ξ =>
      ENNReal.ofReal (2 * (2 * π * (‖w‖ * ‖ξ‖)) ^ β * ∑ j, 2 * ‖𝓕 (nsH ψ N P j) ξ‖)
    have hWm : Measurable W := by
      refine Measurable.ennreal_ofReal (Measurable.mul (by fun_prop)
        (Finset.measurable_sum _ fun j _ => measurable_const.mul ?_))
      exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (by exact continuous_inner) (hHi j)).measurable.norm
    have hgW : ∀ U ξ, ‖𝓕 (gU U) ξ‖ₑ ≤ W ξ := fun U ξ => by
      rw [fourier_translate_sub (hg U).continuous (hgc U), eNorm_mul]
      have hθ : |inner ℝ (planeV (habV U) w) ξ| ≤ ‖w‖ * ‖ξ‖ := by
        have := abs_real_inner_le_norm (planeV (habV U) w) ξ
        rwa [hvn U] at this
      have he : ‖(𝐞 (inner ℝ (planeV (habV U) w) ξ) : ℂ) - 1‖ₑ ≤
          ENNReal.ofReal (2 * (2 * π * (‖w‖ * ‖ξ‖)) ^ β) := by
        rw [← ofReal_norm]
        refine ENNReal.ofReal_le_ofReal ((norm_fourierChar_sub_one_le_rpow hβ0.le hβ1 _).trans ?_)
        gcongr
      refine (mul_le_mul' he (enorm_fourier_gsOne_le hN0 U hA hHi ξ)).trans (le_of_eq ?_)
      rw [← ENNReal.ofReal_mul (by positivity)]
    have hH := lemma_h1_ball_dep_rad hgU hgUc (a := 2) (by norm_num) hgU0 l hWm hgW hRb
    have hid : ∀ U, ∫⁻ x in closedBall (0 : R3) Rb,
        ‖pd l (cauchyPhase (rotFrameZ U) (gU U)) x‖ₑ ^ 2 = G (U, w) := fun U => by
      refine setLIntegral_congr_fun measurableSet_closedBall fun x _ => ?_
      simp only [gU, H, hFu]
      rw [pd_phase_translate_sub (isUnitCR_rotFrameZ U) (hg U) (hgc U) zero_le_one (hg0 U)]
    simp only [hid] at hH
    refine hH.trans ?_
    -- the weight
    have hpt : ∀ ξ : R3, ENNReal.ofReal (h1Bound (Rb * ‖ξ‖)) * W ξ ^ 2 ≤
        K * ENNReal.ofReal (‖w‖ ^ (2 * β)) * ENNReal.ofReal (h1Bound (Rb * ‖ξ‖) *
          (1 + ‖ξ‖ ^ (2 * (σ' + ε))) * (∑ j, 2 * ‖𝓕 (nsH ψ N P j) ξ‖) ^ 2) := by
      intro ξ
      have hh0 := UnboundedMagneticQPhaseRate3D.h1Bound_nonneg' (Rb * ‖ξ‖)
      set S := ∑ j, 2 * ‖𝓕 (nsH ψ N P j) ξ‖
      have hS : 0 ≤ S := by positivity
      simp only [W, K]
      rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul hh0,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hsq : ∀ x : ℝ, 0 ≤ x → (x ^ β) ^ 2 = x ^ (2 * β) := fun x hx => by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num; ring_nf
      have e : (2 * (2 * π * (‖w‖ * ‖ξ‖)) ^ β * S) ^ 2 =
          4 * ((2 * π) ^ β) ^ 2 * ‖w‖ ^ (2 * β) * ‖ξ‖ ^ (2 * β) * S ^ 2 := by
        rw [Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
        rw [show (2 * ((2 * π) ^ β * (‖w‖ ^ β * ‖ξ‖ ^ β)) * S) ^ 2 =
          4 * ((2 * π) ^ β) ^ 2 * (‖w‖ ^ β) ^ 2 * (‖ξ‖ ^ β) ^ 2 * S ^ 2 by ring,
          hsq _ (norm_nonneg _), hsq _ (norm_nonneg _)]
      rw [e]
      have : ‖ξ‖ ^ (2 * β) ≤ 1 + ‖ξ‖ ^ (2 * (σ' + ε)) := by simp only [β]; linarith
      have hw0 : 0 ≤ ‖w‖ ^ (2 * β) := by positivity
      calc h1Bound (Rb * ‖ξ‖) * (4 * ((2 * π) ^ β) ^ 2 * ‖w‖ ^ (2 * β) * ‖ξ‖ ^ (2 * β) * S ^ 2)
          = 4 * ((2 * π) ^ β) ^ 2 * ‖w‖ ^ (2 * β) * (h1Bound (Rb * ‖ξ‖) * ‖ξ‖ ^ (2 * β) * S ^ 2) :=
            by ring
        _ ≤ 4 * ((2 * π) ^ β) ^ 2 * ‖w‖ ^ (2 * β) *
            (h1Bound (Rb * ‖ξ‖) * (1 + ‖ξ‖ ^ (2 * (σ' + ε))) * S ^ 2) := by gcongr
    have hmeasW : Measurable fun ξ : R3 => ENNReal.ofReal (h1Bound (Rb * ‖ξ‖) *
        (1 + ‖ξ‖ ^ (2 * (σ' + ε))) * (∑ j, 2 * ‖𝓕 (nsH ψ N P j) ξ‖) ^ 2) := by
      refine Measurable.ennreal_ofReal (Measurable.mul (Measurable.mul ?_ ?_) ?_)
      · have hmh : Measurable h1Bound := by unfold h1Bound; fun_prop
        exact hmh.comp (measurable_const.mul measurable_norm)
      · exact measurable_const.add (measurable_norm.pow_const _)
      · exact (Finset.measurable_sum _ fun j _ => measurable_const.mul
          (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
            (by exact continuous_inner) (hHi j)).measurable.norm).pow_const 2
    calc ∫⁻ ξ, ENNReal.ofReal (h1Bound (Rb * ‖ξ‖)) * W ξ ^ 2
        ≤ ∫⁻ ξ, K * ENNReal.ofReal (‖w‖ ^ (2 * β)) * ENNReal.ofReal (h1Bound (Rb * ‖ξ‖) *
          (1 + ‖ξ‖ ^ (2 * (σ' + ε))) * (∑ j, 2 * ‖𝓕 (nsH ψ N P j) ξ‖) ^ 2) := lintegral_mono hpt
      _ = K * ENNReal.ofReal (‖w‖ ^ (2 * β)) * ∫⁻ ξ, ENNReal.ofReal (h1Bound (Rb * ‖ξ‖) *
          (1 + ‖ξ‖ ^ (2 * (σ' + ε))) * (∑ j, 2 * ‖𝓕 (nsH ψ N P j) ξ‖) ^ 2) :=
          lintegral_const_mul _ hmeasW
      _ ≤ _ := by gcongr; exact hw P hL3 hsl hm hv N hN
  -- Tonelli and the `w` integral
  calc ∫⁻ U, (∫⁻ w in ball (0 : ℂ) 1, (∫⁻ x in closedBall (0 : R3) Rb,
          ‖Fu U (x + planeV (habV U) w) - Fu U x‖ₑ ^ 2) / ‖w‖ₑ ^ p) ∂rotRho
      = ∫⁻ U, (∫⁻ w in ball (0 : ℂ) 1, G (U, w) * (‖w‖ₑ ^ p)⁻¹) ∂rotRho := by
        simp only [div_eq_mul_inv]; rfl
    _ = ∫⁻ w in ball (0 : ℂ) 1, (∫⁻ U, G (U, w) * (‖w‖ₑ ^ p)⁻¹ ∂rotRho) :=
        lintegral_lintegral_swap hfm.aemeasurable
    _ = ∫⁻ w in ball (0 : ℂ) 1, (∫⁻ U, G (U, w) ∂rotRho) * (‖w‖ₑ ^ p)⁻¹ := by
        refine lintegral_congr fun w => ?_
        exact lintegral_mul_const _ (hGm.comp (measurable_id.prodMk measurable_const))
    _ ≤ ∫⁻ w in ball (0 : ℂ) 1, K * Cw * ENNReal.ofReal (‖w‖ ^ (-(p - 2 * β))) := by
        refine setLIntegral_mono' measurableSet_ball fun w hw => ?_
        rw [mem_ball_zero_iff] at hw
        calc (∫⁻ U, G (U, w) ∂rotRho) * (‖w‖ₑ ^ p)⁻¹
            ≤ K * ENNReal.ofReal (‖w‖ ^ (2 * β)) * Cw * (‖w‖ₑ ^ p)⁻¹ := by gcongr; exact hwb w hw
          _ = K * Cw * (ENNReal.ofReal (‖w‖ ^ (2 * β)) / ‖w‖ₑ ^ p) := by
              rw [div_eq_mul_inv]; ring
          _ ≤ _ := by
              gcongr
              exact div_rpow_le_ofReal (by positivity)
    _ = K * Cw * I := lintegral_const_mul _ (measurable_norm.pow_const _).ennreal_ofReal

end MathlibExt.Analysis.Scattering.UnboundedMagneticDAvg3D
