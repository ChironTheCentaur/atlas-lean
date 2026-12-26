/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HabermanAvgDyadic3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticUniformQ3D

/-!
# MS4 Q2b: the derivative pairing with a frame-dependent, sphere-averaged constant

The frame-uniform route (`habDPair_decay`, t > 1/3) bounds each low dyadic piece by U1(i) with the
sector loss `N^{1/3}`. Here the low–low part of each piece is bounded instead by K1c
(`habU1i_slab`), whose weight `zSum` depends on the frame only through `e₁` and has a small average over `S²`
(K1d, Q2a). The derivative symbol factors as `dBumpDer e = dBumpF · fatDer e`, so the slab-projected
piece is `avgOp (slabM ν N) e₁ (mcut (fatDer e) N A)`, a band-limited function with `L³` norm
`≲ N^{-t} D_t(A)^{1/3}`.
-/

@[expose] public noncomputable section

open MeasureTheory Set FourierTransform
open scoped ENNReal SchwartzMap ComplexConjugate

namespace MathlibExt.Analysis.Scattering.HabermanAvgInterp3D

open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanDyadicSlob3D
open MathlibExt.Analysis.Scattering.HabermanSectorFourier3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticUniformA3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticUniformQ3D
open Real

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! ### The fattened derivative symbol -/

/-- `b(η/2) − b(4η)`, equal to `1` on the support of `dBumpF`. -/
def fatHat (η : R3) : ℂ := bumpF ((2 : ℝ)⁻¹ • η) - bumpF ((4 : ℝ) • η)

theorem dBumpF_mul_fatHat (η : R3) : dBumpF η * fatHat η = dBumpF η := by
  by_cases hd : dBumpF η = 0
  · simp [hd]
  obtain ⟨h1, h2⟩ := dBumpF_ne_zero_bounds hd
  have hb1 : bumpF ((2 : ℝ)⁻¹ • η) = 1 := by
    apply bumpF_eq_one
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith
  have hb0 : bumpF ((4 : ℝ) • η) = 0 := by
    apply bumpF_eq_zero
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith
  rw [fatHat, hb1, hb0, sub_zero, mul_one]

/-- The fattened derivative symbol `2πi⟨η, e⟩ (b(η/2) − b(4η))`. -/
def fatDerHat (e : R3) (η : R3) : ℂ := (2 * π * Complex.I) * (inner ℝ η e : ℝ) * fatHat η

open scoped ContDiff in
theorem contDiff_fatDerHat (e : R3) : ContDiff ℝ ∞ (fatDerHat e) := by
  unfold fatDerHat fatHat
  refine (contDiff_const.mul ?_).mul ((contDiff_bumpF.comp (contDiff_const_smul _)).sub
    (contDiff_bumpF.comp (contDiff_const_smul _)))
  exact Complex.ofRealCLM.contDiff.comp ((contDiff_id.inner ℝ contDiff_const))

theorem hasCompactSupport_fatDerHat (e : R3) : HasCompactSupport (fatDerHat e) := by
  change HasCompactSupport (fun η => ((2 * π * Complex.I) * (inner ℝ η e : ℝ)) * fatHat η)
  refine HasCompactSupport.mul_left ?_
  exact (hasCompactSupport_bumpF.comp_smul (by norm_num)).sub
    (hasCompactSupport_bumpF.comp_smul (by norm_num))

def fatDer (e : R3) : 𝓢(R3, ℂ) :=
  (hasCompactSupport_fatDerHat e).toSchwartzMap (contDiff_fatDerHat e)

theorem fatDer_apply (e η : R3) : fatDer e η = fatDerHat e η := rfl

theorem fatDer_zero (e : R3) : fatDer e 0 = 0 := by simp [fatDer_apply, fatDerHat]

theorem dBumpDer_eq_mul (e η : R3) : dBumpDer e η = dBumpF η * fatDer e η := by
  rw [dBumpDer_apply, fatDer_apply, dBumpDerHat, fatDerHat]
  calc 2 * π * Complex.I * (inner ℝ η e : ℝ) * dBumpF η
      = 2 * π * Complex.I * (inner ℝ η e : ℝ) * (dBumpF η * fatHat η) := by
        rw [dBumpF_mul_fatHat]
    _ = _ := by ring

/-! ### The slab-projected piece is a K0 average -/

theorem fourierInv_slabH_mcut (F : HabFrame) (ν : ℝ) {N : ℝ} (hN : 0 < N) {m m' : 𝓢(R3, ℂ)}
    (hmm : ∀ η, m η = dBumpF η * m' η) {A : R3 → ℂ} (hA : Integrable A) :
    𝓕⁻ (slabH F ν (fun ξ => m (N⁻¹ • ξ) * 𝓕 A ξ)) =
      avgOp (slabM ν N) (frameDir F) (mcut m' N A) := by
  unfold avgOp
  rw [fourier_mcut hN m' hA]
  congr 1
  funext ξ
  simp only [slabH, slabM, frameDir, hmm]
  ring

theorem continuous_mcut {N : ℝ} (hN : 0 < N) (m : 𝓢(R3, ℂ)) {A : R3 → ℂ} (hA : Integrable A) :
    Continuous (mcut m N A) :=
  continuous_fourierInv_of_integrable (integrable_piece hN m hA)

theorem memLp_mcut_two {N : ℝ} (hN : 0 < N) (m : 𝓢(R3, ℂ)) {A : R3 → ℂ} (hA : Integrable A) :
    MemLp (mcut m N A) 2 := by
  refine memLp_fourierInv_two (integrable_piece hN m hA) (memLp_two_of_bdd
    (integrable_piece hN m hA) (c := SchwartzMap.seminorm ℝ 0 0 m * ∫ v, ‖A v‖) fun ξ => ?_)
  rw [norm_mul]
  exact mul_le_mul (SchwartzMap.norm_le_seminorm ℝ m _) (Real.norm_fourier_le_integral_norm A ξ)
    (norm_nonneg _) (by positivity)

/-- The sphere average of the weight of a mean-zero cut:
`∫_{S²} zSum ≤ (J₀+1) zConst (W N^{-t} D)³`. -/
theorem lintegral_zSum_mcut_le {a K6 Cs τ N t : ℝ} (ha3 : a ≤ 1 / 3) (hK6 : 0 ≤ K6)
    (hCs : 0 ≤ Cs) (hτ : 0 < τ) (hN : 0 < N) (ht0 : -1 < t) (ht1 : t ≤ 1) {J0 : ℕ}
    (hJ1 : 1 ≤ habLev τ J0) (m : 𝓢(R3, ℂ)) (hm0 : m 0 = 0) {A : R3 → ℂ} (hA : Integrable A) :
    ∫⁻ w, zSum a K6 Cs τ N J0 (mcut m N A) w ∂sph ≤
      (J0 + 1 : ℕ) * ENNReal.ofReal (zConst a K6 Cs N) *
        (kerW t (𝓕⁻ (m : R3 → ℂ)) ^ (2 / 3 : ℝ) * ENNReal.ofReal (N ^ (-t)) *
          slobD t A ^ (1 / 3 : ℝ)) ^ (3 : ℝ) := by
  have hc := continuous_mcut hN m hA
  refine (lintegral_zSum_le ha3 hK6 hCs hτ hN hJ1 hc.measurable (integrable_mcut hN m hA)
    (memLp_mcut_two hN m hA)).trans ?_
  gcongr
  rw [← eLpNorm_three_rpow hc.aestronglyMeasurable]
  exact ENNReal.rpow_le_rpow (eLpNorm_mcut_le ht0 ht1 hN m hm0 hA) (by norm_num)

/-! ### One band-limited cut, per frame -/

/-- **Averaged band bound**: for `m = dBumpF · m'`, on every frame,
`τ |∫ mcut m N A · u · conj v| ≤ (C₀ ‖mcut m N A‖₃ + 2(1-r)⁻¹ zSum(mcut m' N A)(e₁)^{1/3}) XX`. -/
theorem habZero_band_avg {a : ℝ} (ha14 : 1 / 4 < a) (ha3 : a < 1 / 3) :
    ∃ C0 : ℝ≥0∞, C0 ≠ ⊤ ∧ ∀ {τ : ℝ}, 8 ≤ τ → ∀ {J0 : ℕ}, 1 ≤ habLev τ J0 →
      habLev τ J0 ≤ 2 → ∀ (F : HabFrame) {N : ℝ}, 0 < N → ∀ {m m' : 𝓢(R3, ℂ)},
      (∀ η, m η = dBumpF η * m' η) → ∀ {A : R3 → ℂ}, Integrable A →
      eLpNorm (mcut m N A) 3 volume ≠ ⊤ → ∀ (u v : 𝓢(R3, ℂ)),
      ENNReal.ofReal τ * ‖∫ x, mcut m N A x * u x * conj (v x)‖ₑ ≤
        (C0 * eLpNorm (mcut m N A) 3 volume + 2 * ENNReal.ofReal (1 - pairRatio a)⁻¹ *
          zSum a (pieceK6 a (10 ^ 5 / (2 - 6 * a))) sectorConst τ N J0 (mcut m' N A)
            (frameDir F) ^ (1 / 3 : ℝ)) *
        (habX τ F (1 / 2) u ^ (1 / 2 : ℝ) * habX τ F (1 / 2) v ^ (1 / 2 : ℝ)) := by
  obtain ⟨C0, hC0, h0⟩ := habZero_split
  refine ⟨C0, hC0, ?_⟩
  intro τ hτ8 J0 hJ1 hJ2 F N hN m m' hmm A hA hD3 u v
  set H : R3 → ℂ := fun ξ => m (N⁻¹ • ξ) * 𝓕 A ξ
  have hH : Integrable H := integrable_piece hN m hA
  have hHs : ∀ ξ, 2 * N < ‖ξ‖ → H ξ = 0 := by
    intro ξ hξ
    have : 2 ≤ ‖N⁻¹ • ξ‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hN.le)]
      rw [le_inv_mul_iff₀ hN]; linarith
    simp only [H, hmm, dBumpF_eq_zero this, zero_mul]
  have hDm : AEStronglyMeasurable (mcut m N A) volume :=
    (continuous_fourierInv_of_integrable hH).aestronglyMeasurable
  have hb := h0 hτ8 F hDm hD3 u v
  have hU := habU1i_slab (habShellGain_of_lt_third (by linarith) ha3) ha14 (by linarith)
    (div_nonneg (by norm_num) (by linarith)) habSectorPair sectorConst_nonneg hτ8 hN F hH hHs
    hJ1 hJ2 u v
  have hll : lowLow τ F (mcut m N A) u v = ∫ x, 𝓕⁻ H x *
      habLowPart τ F (𝓕 u : 𝓢(R3, ℂ)) x * conj (habLowPart τ F (𝓕 v : 𝓢(R3, ℂ)) x) := rfl
  have hrw : ∀ ν, 𝓕⁻ (slabH F ν H) = avgOp (slabM ν N) (frameDir F) (mcut m' N A) :=
    fun ν => fourierInv_slabH_mcut F ν hN hmm hA
  simp_rw [hrw] at hU
  rw [add_mul]
  refine hb.trans (add_le_add le_rfl ?_)
  rw [hll]
  refine hU.trans (le_of_eq ?_)
  simp only [zSum]

end MathlibExt.Analysis.Scattering.HabermanAvgInterp3D
