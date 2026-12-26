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

end MathlibExt.Analysis.Scattering.HabermanAvgInterp3D
