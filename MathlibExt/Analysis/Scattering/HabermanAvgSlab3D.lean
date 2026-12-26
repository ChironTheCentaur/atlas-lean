/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HabermanAvgInterp3D
public import MathlibExt.Analysis.Scattering.HabermanLemma52Sphere3D

/-!
# The sphere-averaged slab projection gains `ν/λ` in `L³` (MS4 kill test K0, instance)

For `ω ∈ S²` let `P^ω_{≤ν}` be the multiplier `Ψ(ν⁻¹⟨ω, ξ⟩)` (a fixed 1D bump `Ψ`) and `P_λ` the
annulus multiplier `dBumpF(λ⁻¹ ξ)` (support `λ/2 < |ξ| < 2λ`). Then

`∫_{S²} ∫ |P^ω_{≤ν} P_λ f|³ ≤ C · (ν/λ) · ∫ |f|³`   (`avg_lineProj_three_le`),

with `C` independent of `ν, λ, f`: Haberman's (pavg) at `p = 3` with the full gain `(ν/λ)^{1/3}` in
`L³` norm. Inputs: the band area `σ{ω : |⟨ω, u⟩| ≤ h} ≤ 24 h` (polar formula + a box), and the
`L^∞` bound obtained by factoring the multiplier into a 1D convolution along `ω` and a 3D one.
-/

@[expose] public noncomputable section

open MeasureTheory Set FourierTransform
open scoped ENNReal SchwartzMap ComplexConjugate Pointwise

namespace MathlibExt.Analysis.Scattering.HabermanAvgInterp3D

open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanDyadicSlob3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! ### Band area on the sphere -/

theorem exists_basis_first {u : R3} (hu : ‖u‖ = 1) :
    ∃ b : OrthonormalBasis (Fin 3) ℝ R3, b 0 = u := by
  set v : Fin 3 → R3 := ![u, u, u]
  have hv : Orthonormal ℝ (({0} : Set (Fin 3)).domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    simp only [Set.mem_singleton_iff] at hi hj
    subst hi; subst hj
    simp [Set.domRestrict, v, hu]
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  exact ⟨b, hb 0 (by simp)⟩

theorem volume_slab_ball_le {u : R3} (hu : ‖u‖ = 1) {h : ℝ} (hh : 0 ≤ h) :
    volume {x : R3 | |inner ℝ x u| ≤ h ∧ ‖x‖ < 1} ≤ ENNReal.ofReal (8 * h) := by
  obtain ⟨b, hb⟩ := exists_basis_first hu
  set w : Fin 3 → ℝ := ![h, 1, 1]
  set T : Set (Fin 3 → ℝ) := Set.pi univ fun i => Icc (-w i) (w i)
  have hT : MeasurableSet T := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hsub : {x : R3 | |inner ℝ x u| ≤ h ∧ ‖x‖ < 1} ⊆ coordEquiv b ⁻¹' T := by
    rintro x ⟨hx1, hx2⟩
    simp only [mem_preimage, T, mem_pi, mem_univ, true_implies, mem_Icc, ← abs_le]
    intro i
    fin_cases i
    · simpa [w, coordEquiv_apply, hb, real_inner_comm] using hx1
    · exact (abs_coord_le b x 1).trans (by simpa [w] using hx2.le)
    · exact (abs_coord_le b x 2).trans (by simpa [w] using hx2.le)
  calc volume {x : R3 | |inner ℝ x u| ≤ h ∧ ‖x‖ < 1}
      ≤ volume (coordEquiv b ⁻¹' T) := measure_mono hsub
    _ = volume T := (measurePreserving_coordEquiv b).measure_preimage hT.nullMeasurableSet
    _ = ENNReal.ofReal (8 * h) := by
        rw [volume_pi_pi, Fin.prod_univ_three]
        simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, Real.volume_Icc]
        rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by nlinarith)]
        congr 1; ring

theorem measurableSet_band (u : R3) (h : ℝ) :
    MeasurableSet {ω : Metric.sphere (0 : R3) 1 | |inner ℝ (ω : R3) u| ≤ h} :=
  measurableSet_le ((continuous_subtype_val.inner continuous_const).abs).measurable
    measurable_const

/-- **Band area**: `σ{ω ∈ S² : |⟨ω, u⟩| ≤ h} ≤ 24 h`. -/
theorem sph_band_le {u : R3} (hu : ‖u‖ = 1) {h : ℝ} (hh : 0 ≤ h) :
    sph {ω : Metric.sphere (0 : R3) 1 | |inner ℝ (ω : R3) u| ≤ h} ≤ ENNReal.ofReal (24 * h) := by
  set B := {ω : Metric.sphere (0 : R3) 1 | |inner ℝ (ω : R3) u| ≤ h} with hB
  rw [sph, Measure.toSphere_apply' _ (measurableSet_band u h), finrank_euclideanSpace_fin]
  have hsub : Ioo (0 : ℝ) 1 • ((↑) '' B) ⊆ {x : R3 | |inner ℝ x u| ≤ h ∧ ‖x‖ < 1} := by
    rintro x ⟨r, hr, y, ⟨ω, hω, rfl⟩, rfl⟩
    simp only [hB, mem_ofPred_eq] at hω
    have hn : ‖(ω : R3)‖ = 1 := by simp
    refine ⟨?_, ?_⟩
    · rw [real_inner_smul_left, abs_mul, abs_of_pos hr.1]
      calc r * |inner ℝ (ω : R3) u| ≤ 1 * h :=
            mul_le_mul hr.2.le hω (abs_nonneg _) zero_le_one
        _ = h := one_mul h
    · rw [norm_smul, hn, mul_one, Real.norm_of_nonneg hr.1.le]; exact hr.2
  calc ((3 : ℕ) : ℝ≥0∞) * volume (Ioo (0 : ℝ) 1 • (Subtype.val '' B : Set R3))
      ≤ 3 * ENNReal.ofReal (8 * h) := by
        push_cast; gcongr; exact (measure_mono hsub).trans (volume_slab_ball_le hu hh)
    _ = ENNReal.ofReal (24 * h) := by
        rw [← ENNReal.ofReal_ofNat 3, ← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring

/-! ### The 1D bump `Ψ` and its kernel `κ = 𝓕⁻ Ψ` -/

/-- The 1D bump: `1` on `|y| ≤ 1`, `0` on `|y| ≥ 2`. -/
def bump1R : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩

/-- `Ψ` as a complex function. -/
def psi1 (y : ℝ) : ℂ := ((bump1R y : ℝ) : ℂ)

open scoped ContDiff in
theorem contDiff_psi1 : ContDiff ℝ ∞ psi1 :=
  Complex.ofRealCLM.contDiff.comp bump1R.contDiff

theorem hasCompactSupport_psi1 : HasCompactSupport psi1 :=
  bump1R.hasCompactSupport.comp_left Complex.ofReal_zero

theorem psi1_eq_zero {y : ℝ} (h : 2 ≤ |y|) : psi1 y = 0 := by
  rw [psi1, bump1R.zero_of_le_dist (by simpa [bump1R, dist_zero_right, Real.norm_eq_abs] using h),
    Complex.ofReal_zero]

theorem norm_psi1_le (y : ℝ) : ‖psi1 y‖ ≤ 1 := by
  rw [psi1, Complex.norm_real, Real.norm_of_nonneg bump1R.nonneg]; exact bump1R.le_one

/-- `Ψ` as a Schwartz function. -/
def psiS : 𝓢(ℝ, ℂ) := hasCompactSupport_psi1.toSchwartzMap contDiff_psi1

/-- The 1D kernel `κ = 𝓕⁻ Ψ`. -/
def kap : ℝ → ℂ := ((𝓕⁻ psiS : 𝓢(ℝ, ℂ)) : ℝ → ℂ)

theorem integrable_kap : Integrable kap := (𝓕⁻ psiS : 𝓢(ℝ, ℂ)).integrable

theorem continuous_kap : Continuous kap := (𝓕⁻ psiS : 𝓢(ℝ, ℂ)).continuous

theorem fourier_kap_apply (w : ℝ) : ∫ v, phase (-(v * w)) * kap v = psi1 w := by
  have h0 : (𝓕 (𝓕⁻ psiS : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ)) = psiS :=
    FourierTransform.fourier_fourierInv_eq psiS
  have h : (𝓕 (𝓕⁻ psiS : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ)) w = psi1 w := by rw [h0]; rfl
  rw [← h, SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  simp only [phase, smul_eq_mul, kap]
  congr 2; push_cast; ring

/-- `∫ ν κ(ν s) e(-s y) ds = Ψ(y/ν)`. -/
theorem integral_kapDil_phase {ν : ℝ} (hν : 0 < ν) (y : ℝ) :
    ∫ s : ℝ, ((ν : ℂ) * kap (ν * s)) * phase (-(s * y)) = psi1 (ν⁻¹ * y) := by
  set g : ℝ → ℂ := fun u => phase (-(u * (ν⁻¹ * y))) * kap u with hg_def
  have hg : ∀ s : ℝ, ((ν : ℂ) * kap (ν * s)) * phase (-(s * y)) = (ν : ℂ) * g (ν * s) := by
    intro s
    simp only [hg_def]
    rw [show ν * s * (ν⁻¹ * y) = s * y by field_simp]
    ring
  simp_rw [hg]
  rw [integral_const_mul, Measure.integral_comp_mul_left g ν, abs_of_pos (inv_pos.2 hν),
    Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hν.ne',
    Complex.ofReal_one, one_mul]
  exact fourier_kap_apply _

theorem integral_norm_kapDil {ν : ℝ} (hν : 0 < ν) :
    ∫ s : ℝ, ‖(ν : ℂ) * kap (ν * s)‖ = ∫ s, ‖kap s‖ := by
  have hn : ∀ s : ℝ, ‖(ν : ℂ) * kap (ν * s)‖ = ν * ‖kap (ν * s)‖ := fun s => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hν.le]
  simp_rw [hn]
  rw [integral_const_mul, Measure.integral_comp_mul_left (fun s => ‖kap s‖) ν,
    abs_of_pos (inv_pos.2 hν), smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hν.ne', one_mul]

/-- `‖κ‖₁`. -/
def kapB : ℝ := ∫ s, ‖kap s‖

theorem kapB_nonneg : 0 ≤ kapB := integral_nonneg fun _ => norm_nonneg _

/-! ### The annulus operator `P_λ` -/

/-- `P_λ h = 𝓕⁻ (d(λ⁻¹ξ) 𝓕 h)`. -/
def annOp (lam : ℝ) (h : R3 → ℂ) : R3 → ℂ := 𝓕⁻ (fun ξ => dBumpF (lam⁻¹ • ξ) * 𝓕 h ξ)

theorem lintegral_kerDil_eq {N : ℝ} (hN : 0 < N) (k : R3 → ℂ) :
    ∫⁻ z, ‖kerDil N k z‖ₑ = ∫⁻ z, ‖k z‖ₑ := by
  have hl : ‖((N ^ 3 : ℝ) : ℂ)‖ₑ = ENNReal.ofReal (N ^ 3) := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  simp only [kerDil, eNorm_mul, hl]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_comp_smul_pos hN
    (fun z => ‖k z‖ₑ), ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul]

theorem lintegral_fourierInv_dBump_lt_top : ∫⁻ z, ‖𝓕⁻ (dBump : R3 → ℂ) z‖ₑ < ⊤ := by
  rw [← SchwartzMap.fourierInv_coe]; exact (𝓕⁻ dBump : 𝓢(R3, ℂ)).integrable.2

/-- `‖𝓕⁻ d‖₁`. -/
def annB : ℝ := (∫⁻ z, ‖𝓕⁻ (dBump : R3 → ℂ) z‖ₑ).toReal

theorem annB_nonneg : 0 ≤ annB := ENNReal.toReal_nonneg

theorem norm_annOp_le {lam : ℝ} (hlam : 0 < lam) {h : R3 → ℂ} (hh : Integrable h) {c : ℝ}
    (hc : ∀ x, ‖h x‖ ≤ c) (x : R3) : ‖annOp lam h x‖ ≤ annB * c := by
  have hc0 : 0 ≤ c := (norm_nonneg _).trans (hc 0)
  have hconv : annOp lam h x = ∫ y, kerDil lam (𝓕⁻ (dBump : R3 → ℂ)) y * h (x - y) :=
    fourierInv_mul_fourier_eq_conv hlam dBump.integrable hh x
  have he : ‖annOp lam h x‖ₑ ≤ ENNReal.ofReal annB * ENNReal.ofReal c := by
    rw [hconv]
    calc ‖∫ y, kerDil lam (𝓕⁻ (dBump : R3 → ℂ)) y * h (x - y)‖ₑ
        ≤ ∫⁻ y, ‖kerDil lam (𝓕⁻ (dBump : R3 → ℂ)) y * h (x - y)‖ₑ :=
          eNorm_integral_le_lintegral_eNorm _
      _ ≤ ∫⁻ y, ‖kerDil lam (𝓕⁻ (dBump : R3 → ℂ)) y‖ₑ * ENNReal.ofReal c := by
          refine lintegral_mono fun y => ?_
          rw [eNorm_mul]
          gcongr
          rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hc _)
      _ = (∫⁻ y, ‖kerDil lam (𝓕⁻ (dBump : R3 → ℂ)) y‖ₑ) * ENNReal.ofReal c :=
          lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
      _ = _ := by
          rw [lintegral_kerDil_eq hlam, annB,
            ENNReal.ofReal_toReal lintegral_fourierInv_dBump_lt_top.ne]
  rw [← ENNReal.ofReal_mul annB_nonneg, ← ofReal_norm] at he
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg annB_nonneg hc0)).1 he

/-! ### The slab multiplier and its factorisation -/

/-- `m_ω(ξ) = Ψ(ν⁻¹⟨ω, ξ⟩) d(λ⁻¹ξ)`: the multiplier of `P^ω_{≤ν} P_λ`. -/
def slabM (ν lam : ℝ) (ω : Metric.sphere (0 : R3) 1) (ξ : R3) : ℂ :=
  psi1 (ν⁻¹ * inner ℝ (ω : R3) ξ) * dBumpF (lam⁻¹ • ξ)

/-- `P^ω_{≤ν} P_λ h (x) = ∫ ν κ(ν s) P_λ h (x - s ω) ds`. -/
theorem avgOp_slabM_eq {ν lam : ℝ} (hν : 0 < ν) (hlam : 0 < lam) (ω : Metric.sphere (0 : R3) 1)
    {h : R3 → ℂ} (hh : Integrable h) (x : R3) :
    avgOp (slabM ν lam) ω h x =
      ∫ s : ℝ, ((ν : ℂ) * kap (ν * s)) * annOp lam h (x - s • (ω : R3)) := by
  set G : R3 → ℂ := fun ξ => dBumpF (lam⁻¹ • ξ) * 𝓕 h ξ with hG_def
  have hG : Integrable G := integrable_piece hlam dBump hh
  have hk : Integrable (fun s : ℝ => (ν : ℂ) * kap (ν * s)) :=
    (integrable_kap.comp_mul_left' hν.ne').const_mul _
  set F : ℝ → R3 → ℂ := fun s ξ =>
    ((ν : ℂ) * kap (ν * s)) * (phase (inner ℝ ξ (x - s • (ω : R3))) * G ξ) with hF_def
  have hF : Integrable (Function.uncurry F) (volume.prod volume) := by
    refine (hk.norm.mul_prod hG.norm).mono' ?_ (Filter.Eventually.of_forall fun p => ?_)
    · exact hk.aestronglyMeasurable.comp_fst.mul
        (((continuous_phase.comp (by fun_prop)).aestronglyMeasurable).mul
          hG.aestronglyMeasurable.comp_snd)
    · simp only [Function.uncurry, F, norm_mul, norm_phase, one_mul]
      exact le_rfl
  symm
  calc ∫ s : ℝ, ((ν : ℂ) * kap (ν * s)) * annOp lam h (x - s • (ω : R3))
      = ∫ s, ∫ ξ, F s ξ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
        simp only [annOp, fourierInv_eq_phase]
        rw [← integral_const_mul]
    _ = ∫ ξ, ∫ s, F s ξ := integral_integral_swap hF
    _ = avgOp (slabM ν lam) ω h x := by
        rw [avgOp, fourierInv_eq_phase]
        refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
        have hs : ∀ s : ℝ, F s ξ = (phase (inner ℝ ξ x) * G ξ) *
            (((ν : ℂ) * kap (ν * s)) * phase (-(s * inner ℝ (ω : R3) ξ))) := by
          intro s
          simp only [hF_def, inner_sub_right, inner_smul_right, real_inner_comm (ω : R3) ξ]
          rw [sub_eq_add_neg, phase_add]
          ring
        change ∫ s, F s ξ = phase (inner ℝ ξ x) * (slabM ν lam ω ξ * 𝓕 h ξ)
        simp_rw [hs]
        rw [integral_const_mul, integral_kapDil_phase hν]
        simp only [hG_def, slabM]
        ring

theorem norm_avgOp_slabM_le {ν lam : ℝ} (hν : 0 < ν) (hlam : 0 < lam)
    (ω : Metric.sphere (0 : R3) 1) {h : R3 → ℂ} (hh : Integrable h) {c : ℝ}
    (hc : ∀ x, ‖h x‖ ≤ c) (x : R3) : ‖avgOp (slabM ν lam) ω h x‖ ≤ kapB * annB * c := by
  rw [avgOp_slabM_eq hν hlam ω hh x]
  have hk : Integrable (fun s : ℝ => (ν : ℂ) * kap (ν * s)) :=
    (integrable_kap.comp_mul_left' hν.ne').const_mul _
  calc ‖∫ s : ℝ, ((ν : ℂ) * kap (ν * s)) * annOp lam h (x - s • (ω : R3))‖
      ≤ ∫ s : ℝ, ‖(ν : ℂ) * kap (ν * s)‖ * (annB * c) := by
        refine norm_integral_le_of_norm_le (hk.norm.mul_const _)
          (Filter.Eventually.of_forall fun s => ?_)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (norm_annOp_le hlam hh hc _) (norm_nonneg _)
    _ = kapB * annB * c := by
        rw [integral_mul_const, integral_norm_kapDil hν, kapB]; ring

theorem norm_dBumpF_le (ξ : R3) : ‖dBumpF ξ‖ ≤ 1 := by
  rw [dBumpF, bumpF, bumpF, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    abs_sub_le_iff]
  constructor <;> linarith [lpBumpR.nonneg (x := ξ), lpBumpR.le_one (x := ξ),
    lpBumpR.nonneg (x := (2 : ℝ) • ξ), lpBumpR.le_one (x := (2 : ℝ) • ξ)]

theorem dBumpF_eq_zero_of_le {ξ : R3} (h : ‖ξ‖ ≤ 1 / 2) : dBumpF ξ = 0 := by
  have h2 : ‖(2 : ℝ) • ξ‖ ≤ 1 := by rw [norm_smul, Real.norm_two]; linarith
  rw [dBumpF, bumpF_eq_one (by linarith), bumpF_eq_one h2, sub_self]

theorem norm_slabM_le (ν lam : ℝ) (ω : Metric.sphere (0 : R3) 1) (ξ : R3) :
    ‖slabM ν lam ω ξ‖ ≤ 1 := by
  rw [slabM, norm_mul]
  calc ‖psi1 _‖ * ‖dBumpF _‖ ≤ 1 * 1 :=
        mul_le_mul (norm_psi1_le _) (norm_dBumpF_le _) (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- Slab bound: `∫_{S²} |m_ω(ξ)|² dσ(ω) ≤ 96 ν/λ`. -/
theorem lintegral_slabM_sq_le {ν lam : ℝ} (hν : 0 < ν) (hlam : 0 < lam) (ξ : R3) :
    ∫⁻ ω, ‖slabM ν lam ω ξ‖ₑ ^ 2 ∂sph ≤ ENNReal.ofReal (96 * ν / lam) := by
  by_cases hd : ‖lam⁻¹ • ξ‖ ≤ 1 / 2
  · simp only [slabM, dBumpF_eq_zero_of_le hd, mul_zero, eNorm_zero]
    simp
  push Not at hd
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hlam.le)] at hd
  have hξ : lam / 2 < ‖ξ‖ := by
    rw [inv_mul_eq_div, lt_div_iff₀ hlam] at hd; linarith
  have hξ0 : 0 < ‖ξ‖ := lt_trans (by positivity) hξ
  set u : R3 := ‖ξ‖⁻¹ • ξ
  have hu : ‖u‖ = 1 := by
    simp only [u, norm_smul, norm_inv, norm_norm]; exact inv_mul_cancel₀ hξ0.ne'
  set hgt : ℝ := 4 * ν / lam
  have hpt : ∀ ω : Metric.sphere (0 : R3) 1, ‖slabM ν lam ω ξ‖ₑ ^ 2 ≤
      {ω : Metric.sphere (0 : R3) 1 | |inner ℝ (ω : R3) u| ≤ hgt}.indicator 1 ω := by
    intro ω
    by_cases hω : |inner ℝ (ω : R3) u| ≤ hgt
    · rw [indicator_of_mem (show ω ∈ {ω : Metric.sphere (0 : R3) 1 |
          |inner ℝ (ω : R3) u| ≤ hgt} from hω), Pi.one_apply]
      calc ‖slabM ν lam ω ξ‖ₑ ^ 2 ≤ 1 ^ 2 := by
            gcongr
            rw [← ofReal_norm, ← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal (norm_slabM_le _ _ _ _)
        _ = 1 := one_pow 2
    · rw [indicator_of_notMem (show ω ∉ {ω : Metric.sphere (0 : R3) 1 |
          |inner ℝ (ω : R3) u| ≤ hgt} from hω)]
      push Not at hω
      have hin : inner ℝ (ω : R3) u = ‖ξ‖⁻¹ * inner ℝ (ω : R3) ξ := by
        simp only [u, real_inner_smul_right]
      rw [hin, abs_mul, abs_of_pos (inv_pos.2 hξ0), inv_mul_eq_div, lt_div_iff₀ hξ0] at hω
      have h2 : 2 ≤ |ν⁻¹ * inner ℝ (ω : R3) ξ| := by
        rw [abs_mul, abs_of_pos (inv_pos.2 hν), inv_mul_eq_div, le_div_iff₀ hν]
        have : hgt * ‖ξ‖ ≥ 2 * ν := by
          simp only [hgt]
          rw [div_mul_eq_mul_div, ge_iff_le, le_div_iff₀ hlam]
          nlinarith
        linarith
      simp [slabM, psi1_eq_zero h2]
  calc ∫⁻ ω, ‖slabM ν lam ω ξ‖ₑ ^ 2 ∂sph
      ≤ ∫⁻ ω, {ω : Metric.sphere (0 : R3) 1 | |inner ℝ (ω : R3) u| ≤ hgt}.indicator 1 ω ∂sph :=
        lintegral_mono hpt
    _ = sph {ω : Metric.sphere (0 : R3) 1 | |inner ℝ (ω : R3) u| ≤ hgt} :=
        lintegral_indicator_one (measurableSet_band u hgt)
    _ ≤ ENNReal.ofReal (24 * hgt) := sph_band_le hu (by positivity)
    _ = ENNReal.ofReal (96 * ν / lam) := by congr 1; simp only [hgt]; ring

theorem measurable_slabM (ν lam : ℝ) : Measurable (Function.uncurry (slabM ν lam)) := by
  have hc : Continuous (Function.uncurry (slabM ν lam)) := by
    refine (contDiff_psi1.continuous.comp (continuous_const.mul
      ((continuous_subtype_val.comp continuous_fst).inner continuous_snd))).mul
      (contDiff_dBumpF.continuous.comp ((continuous_const_smul _).comp continuous_snd))
  exact hc.measurable

/-- The slab family satisfies the K0 hypotheses on `(S², σ)`. -/
theorem avgMult_slabM {ν lam : ℝ} (hν : 0 < ν) (hlam : 0 < lam) :
    AvgMult sph (slabM ν lam) (2 * lam) (96 * ν / lam) (kapB * annB + 1) where
  meas := measurable_slabM ν lam
  bdd := norm_slabM_le ν lam
  supp ω ξ hξ := by
    have h2 : 2 ≤ ‖lam⁻¹ • ξ‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hlam.le), inv_mul_eq_div, le_div_iff₀ hlam]
      linarith
    simp [slabM, dBumpF_eq_zero h2]
  sup ω f hf c hc x := by
    have hc0 : 0 ≤ c := (norm_nonneg _).trans (hc 0)
    rw [← ENNReal.ofReal_mul (by linarith [mul_nonneg kapB_nonneg annB_nonneg]), ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ((norm_avgOp_slabM_le hν hlam ω hf hc x).trans ?_)
    nlinarith
  slab ξ := lintegral_slabM_sq_le hν hlam ξ

/-- **K0 PASSED** (kill test for MS4): Haberman's (pavg) at `p = 3`,
`∫_{S²} ‖P^ω_{≤ν} P_λ f‖₃³ dσ(ω) ≤ C (ν/λ) ‖f‖₃³` with `C = 24 · 96 · (‖κ‖₁ ‖𝓕⁻ d‖₁ + 1)`,
uniform in `ν, λ > 0`. -/
theorem avg_lineProj_three_le {ν lam : ℝ} (hν : 0 < ν) (hlam : 0 < lam) {f : R3 → ℂ}
    (hfm : Measurable f) (hf : Integrable f) (hf2 : MemLp f 2) :
    ∫⁻ p, ‖avgOp (slabM ν lam) p.1 f p.2‖ₑ ^ (3 : ℝ) ∂(sph.prod volume) ≤
      24 * ENNReal.ofReal (96 * ν / lam) * ENNReal.ofReal (kapB * annB + 1) *
        ∫⁻ x, ‖f x‖ₑ ^ (3 : ℝ) := by
  exact (avgMult_slabM hν hlam).lintegral_avgOp_three_le
    (by linarith [mul_nonneg kapB_nonneg annB_nonneg]) hfm hf hf2

end MathlibExt.Analysis.Scattering.HabermanAvgInterp3D
