/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HabermanAvgPair3D

/-!
# MS4 Q2a: decay of the averaged pair-sum weight in the dyadic scale

`zSum` (K1) uses `avgOp (slabM ν λ) ω A`, whose multiplier already carries `dBumpF (λ⁻¹ ξ)`. So `A`
may be replaced by the fattened piece `fatLow λ A = A_{≤2λ} − A_{≤λ/4}`, which is the sum of three
dyadic pieces and so has `‖·‖₃ ≲ λ^{-s} D_s(A)^{1/3}`. Its `L²` membership comes from Plancherel on
a bounded integrable multiplier, so `A` needs only `L¹` (and `D_s(A)` for the decay).
-/

@[expose] public noncomputable section

open MeasureTheory Set FourierTransform
open scoped ENNReal SchwartzMap ComplexConjugate

namespace MathlibExt.Analysis.Scattering.HabermanAvgInterp3D

open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanDyadicSlob3D
open MathlibExt.Analysis.Scattering.HabermanSectorFourier3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticUniformA3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- The fattened multiplier `b(ξ/2λ) − b(4ξ/λ)`, equal to `1` on the support of `dBumpF (λ⁻¹ ξ)`. -/
def fatM (lam : ℝ) (ξ : R3) : ℂ := bumpF ((2 * lam)⁻¹ • ξ) - bumpF ((lam / 4)⁻¹ • ξ)

/-- The fattened piece `A_{≤2λ} − A_{≤λ/4}`. -/
def fatLow (lam : ℝ) (A : R3 → ℂ) : R3 → ℂ := fun x => lpLow (2 * lam) A x - lpLow (lam / 4) A x

theorem norm_fatM_le (lam : ℝ) (ξ : R3) : ‖fatM lam ξ‖ ≤ 2 := by
  have h1 := norm_bumpF_le ((2 * lam)⁻¹ • ξ)
  have h2 := norm_bumpF_le ((lam / 4)⁻¹ • ξ)
  exact (norm_sub_le _ _).trans (by linarith)

theorem dBumpF_ne_zero_bounds {y : R3} (h : dBumpF y ≠ 0) : 1 / 2 < ‖y‖ ∧ ‖y‖ < 2 := by
  refine ⟨?_, ?_⟩
  · by_contra hy
    push Not at hy
    apply h
    have h2 : ‖(2 : ℝ) • y‖ ≤ 1 := by rw [norm_smul, Real.norm_two]; linarith
    rw [dBumpF, bumpF_eq_one (by linarith), bumpF_eq_one h2, sub_self]
  · by_contra hy
    push Not at hy
    exact h (dBumpF_eq_zero hy)

theorem slabM_mul_fatM {ν lam : ℝ} (hlam : 0 < lam) (ω : Metric.sphere (0 : R3) 1) (ξ : R3) :
    slabM ν lam ω ξ * fatM lam ξ = slabM ν lam ω ξ := by
  by_cases hd : dBumpF (lam⁻¹ • ξ) = 0
  · simp [slabM, hd]
  obtain ⟨h1, h2⟩ := dBumpF_ne_zero_bounds hd
  have hn : ‖lam⁻¹ • ξ‖ = lam⁻¹ * ‖ξ‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hlam.le)]
  rw [hn] at h1 h2
  have hb1 : bumpF ((2 * lam)⁻¹ • ξ) = 1 := by
    apply bumpF_eq_one
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_inv, mul_assoc]
    nlinarith
  have hb0 : bumpF ((lam / 4)⁻¹ • ξ) = 0 := by
    apply bumpF_eq_zero
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_div, div_eq_mul_inv, mul_comm 4,
      mul_assoc]
    nlinarith
  rw [fatM, hb1, hb0, sub_zero, mul_one]

theorem fourier_sub_fun {f g : R3 → ℂ} (hf : Integrable f) (hg : Integrable g) :
    𝓕 (fun x => f x - g x) = fun ξ => 𝓕 f ξ - 𝓕 g ξ := by
  funext ξ
  simp only [Real.fourier_eq, smul_sub]
  exact integral_sub ((Real.fourierIntegral_convergent_iff ξ).2 hf)
    ((Real.fourierIntegral_convergent_iff ξ).2 hg)

theorem integrable_fatLow {lam : ℝ} (hlam : 0 < lam) {A : R3 → ℂ} (hA : Integrable A) :
    Integrable (fatLow lam A) :=
  (integrable_lpLow (by positivity) hA).sub (integrable_lpLow (by positivity) hA)

theorem continuous_fatLow {lam : ℝ} (hlam : 0 < lam) {A : R3 → ℂ} (hA : Integrable A) :
    Continuous (fatLow lam A) :=
  (continuous_lpLow (by positivity) hA).sub (continuous_lpLow (by positivity) hA)

theorem fourier_fatLow {lam : ℝ} (hlam : 0 < lam) {A : R3 → ℂ} (hA : Integrable A) :
    𝓕 (fatLow lam A) = fun ξ => fatM lam ξ * 𝓕 A ξ := by
  unfold fatLow
  rw [fourier_sub_fun (integrable_lpLow (by positivity) hA) (integrable_lpLow (by positivity) hA),
    fourier_lpLow (by positivity) hA, fourier_lpLow (by positivity) hA]
  funext ξ
  simp only [fatM]
  ring

/-- `A` may be replaced by its fattened piece inside the slab average. -/
theorem avgOp_slabM_fatLow {ν lam : ℝ} (hlam : 0 < lam) {A : R3 → ℂ} (hA : Integrable A)
    (ω : Metric.sphere (0 : R3) 1) :
    avgOp (slabM ν lam) ω A = avgOp (slabM ν lam) ω (fatLow lam A) := by
  unfold avgOp
  rw [fourier_fatLow hlam hA]
  congr 1
  funext ξ
  rw [← mul_assoc, slabM_mul_fatM hlam]

theorem integrable_fatM_mul {lam : ℝ} (hlam : 0 < lam) {A : R3 → ℂ} (hA : Integrable A) :
    Integrable (fun ξ => fatM lam ξ * 𝓕 A ξ) := by
  have h1 := integrable_piece (by positivity : (0 : ℝ) < 2 * lam) lpBump hA
  have h2 := integrable_piece (by positivity : (0 : ℝ) < lam / 4) lpBump hA
  refine (h1.sub h2).congr (Filter.Eventually.of_forall fun ξ => ?_)
  simp only [Pi.sub_apply, lpBump_apply, fatM]
  ring

theorem memLp_two_of_bdd {G : R3 → ℂ} (hG : Integrable G) {c : ℝ} (hc : ∀ ξ, ‖G ξ‖ ≤ c) :
    MemLp G 2 := by
  refine (memLp_two_iff_integrable_sq_norm hG.1).2 ?_
  refine (hG.norm.const_mul c).mono' (hG.1.norm.pow 2) (Filter.Eventually.of_forall fun ξ => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), sq]
  exact mul_le_mul_of_nonneg_right (hc ξ) (norm_nonneg _)

theorem fatLow_eq_fourierInv {lam : ℝ} (hlam : 0 < lam) {A : R3 → ℂ} (hA : Integrable A) :
    fatLow lam A = 𝓕⁻ (fun ξ => fatM lam ξ * 𝓕 A ξ) := by
  have h1 := integrable_piece (by positivity : (0 : ℝ) < 2 * lam) lpBump hA
  have h2 := integrable_piece (by positivity : (0 : ℝ) < lam / 4) lpBump hA
  funext x
  simp only [fatLow, lpLow, fourierInv_eq_phase, fatM, sub_mul, mul_sub]
  exact (integral_sub (integrable_phase_mul h1 x) (integrable_phase_mul h2 x)).symm

theorem memLp_fatLow_two {lam : ℝ} (hlam : 0 < lam) {A : R3 → ℂ} (hA : Integrable A) :
    MemLp (fatLow lam A) 2 := by
  rw [fatLow_eq_fourierInv hlam hA]
  refine memLp_fourierInv_two (integrable_fatM_mul hlam hA)
    (memLp_two_of_bdd (integrable_fatM_mul hlam hA) (c := 2 * ∫ v, ‖A v‖) fun ξ => ?_)
  rw [norm_mul]
  exact mul_le_mul (norm_fatM_le lam ξ) (Real.norm_fourier_le_integral_norm A ξ) (norm_nonneg _)
    (by norm_num)

/-- The fattened multiplier is the sum of three dyadic multipliers. -/
theorem fatM_eq_pieces {lam : ℝ} (hlam : 0 < lam) (ξ : R3) :
    fatM lam ξ = dBumpF ((lam / 2)⁻¹ • ξ) + dBumpF (lam⁻¹ • ξ) + dBumpF ((2 * lam)⁻¹ • ξ) := by
  simp only [fatM, dBumpF, smul_smul]
  have e1 : (2 : ℝ) * (lam / 2)⁻¹ = (lam / 4)⁻¹ := by field_simp; norm_num
  have e2 : (2 : ℝ) * lam⁻¹ = (lam / 2)⁻¹ := by field_simp
  have e3 : (2 : ℝ) * (2 * lam)⁻¹ = lam⁻¹ := by field_simp
  rw [e1, e2, e3]
  ring

theorem fatLow_eq_pieces {lam : ℝ} (hlam : 0 < lam) {A : R3 → ℂ} (hA : Integrable A) :
    fatLow lam A = fun x => lpPiece (lam / 2) A x + lpPiece lam A x + lpPiece (2 * lam) A x := by
  have p1 := integrable_piece (by positivity : (0 : ℝ) < lam / 2) dBump hA
  have p2 := integrable_piece hlam dBump hA
  have p3 := integrable_piece (by positivity : (0 : ℝ) < 2 * lam) dBump hA
  simp only [dBump_apply] at p1 p2 p3
  rw [fatLow_eq_fourierInv hlam hA]
  funext x
  simp only [lpPiece, fourierInv_eq_phase]
  rw [← integral_add (integrable_phase_mul p1 x) (integrable_phase_mul p2 x),
    ← integral_add (by exact (integrable_phase_mul p1 x).add (integrable_phase_mul p2 x))
      (integrable_phase_mul p3 x)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  simp only [fatM_eq_pieces hlam]
  ring

theorem continuous_lpPiece {N : ℝ} (hN : 0 < N) {A : R3 → ℂ} (hA : Integrable A) :
    Continuous (lpPiece N A) :=
  continuous_fourierInv_of_integrable (integrable_piece hN dBump hA)

/-- **Decay of the fattened piece**: `‖A_{≤2λ} − A_{≤λ/4}‖₃ ≤ 3 W (λ/2)^{-s} D_s(A)^{1/3}`,
`s ≥ 0`. -/
theorem eLpNorm_fatLow_le {s lam : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hlam : 0 < lam)
    {A : R3 → ℂ} (hA : Integrable A) :
    eLpNorm (fatLow lam A) 3 volume ≤
      3 * (kerW s (𝓕⁻ (dBump : R3 → ℂ)) ^ (2 / 3 : ℝ) * ENNReal.ofReal ((lam / 2) ^ (-s)) *
        slobD s A ^ (1 / 3 : ℝ)) := by
  set W := kerW s (𝓕⁻ (dBump : R3 → ℂ)) ^ (2 / 3 : ℝ)
  set D := slobD s A ^ (1 / 3 : ℝ)
  have hl2 : 0 < lam / 2 := by positivity
  have hpw : ∀ N : ℝ, lam / 2 ≤ N →
      eLpNorm (lpPiece N A) 3 volume ≤ W * ENNReal.ofReal ((lam / 2) ^ (-s)) * D := by
    intro N hN
    refine (eLpNorm_lpPiece_le (by linarith) hs1 (hl2.trans_le hN) hA).trans ?_
    exact mul_le_mul' (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow_of_nonpos hl2 hN (by linarith : -s ≤ 0)))) le_rfl
  rw [fatLow_eq_pieces hlam hA]
  calc eLpNorm (fun x => lpPiece (lam / 2) A x + lpPiece lam A x + lpPiece (2 * lam) A x) 3 volume
      ≤ eLpNorm (lpPiece (lam / 2) A) 3 volume + eLpNorm (lpPiece lam A) 3 volume +
          eLpNorm (lpPiece (2 * lam) A) 3 volume := by
        refine (eLpNorm_add_le (f := lpPiece (lam / 2) A + lpPiece lam A)
          (g := lpPiece (2 * lam) A) (by norm_num)).trans ?_
        exact add_le_add (eLpNorm_add_le (by norm_num)) le_rfl
    _ ≤ W * ENNReal.ofReal ((lam / 2) ^ (-s)) * D + W * ENNReal.ofReal ((lam / 2) ^ (-s)) * D +
          W * ENNReal.ofReal ((lam / 2) ^ (-s)) * D := by
        gcongr
        · exact hpw (lam / 2) le_rfl
        · exact hpw lam (by linarith)
        · exact hpw (2 * lam) (by linarith)
    _ = _ := by ring

theorem zSum_fatLow {a K6 Cs τ lam : ℝ} (hlam : 0 < lam) (J0 : ℕ) {A : R3 → ℂ}
    (hA : Integrable A) (ω : Metric.sphere (0 : R3) 1) :
    zSum a K6 Cs τ lam J0 A ω = zSum a K6 Cs τ lam J0 (fatLow lam A) ω := by
  unfold zSum
  simp_rw [avgOp_slabM_fatLow hlam hA ω]

/-- **Q2a**: the sphere average of the pair-sum weight decays like `λ^{-3s}` (times the K1 loss
`max(1,λ)^{2-6a}` in `zConst`); `A` needs only `L¹` and `D_s(A)`. -/
theorem lintegral_zSum_le_slob {a K6 Cs τ lam s : ℝ} (ha3 : a ≤ 1 / 3) (hK6 : 0 ≤ K6)
    (hCs : 0 ≤ Cs) (hτ : 0 < τ) (hlam : 0 < lam) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {J0 : ℕ}
    (hJ1 : 1 ≤ habLev τ J0) {A : R3 → ℂ} (hA : Integrable A) :
    ∫⁻ ω, zSum a K6 Cs τ lam J0 A ω ∂sph ≤
      (J0 + 1 : ℕ) * ENNReal.ofReal (zConst a K6 Cs lam) *
        (3 * (kerW s (𝓕⁻ (dBump : R3 → ℂ)) ^ (2 / 3 : ℝ) * ENNReal.ofReal ((lam / 2) ^ (-s)) *
          slobD s A ^ (1 / 3 : ℝ))) ^ (3 : ℝ) := by
  simp_rw [zSum_fatLow hlam J0 hA]
  have hm := continuous_fatLow hlam hA
  refine (lintegral_zSum_le ha3 hK6 hCs hτ hlam hJ1 hm.measurable (integrable_fatLow hlam hA)
    (memLp_fatLow_two hlam hA)).trans ?_
  gcongr
  rw [← eLpNorm_three_rpow hm.aestronglyMeasurable]
  exact ENNReal.rpow_le_rpow (eLpNorm_fatLow_le hs0 hs1 hlam hA) (by norm_num)

end MathlibExt.Analysis.Scattering.HabermanAvgInterp3D
