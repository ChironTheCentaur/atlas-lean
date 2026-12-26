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
(`habU1i_slab`), whose weight `zSum` depends on the frame only through `e₁` and has a small
average over `S²` (K1d, Q2a). The derivative symbol factors as
`dBumpDer e = dBumpF · fatDer e`, so the slab-projected
piece is `avgOp (slabM ν N) e₁ (mcut (fatDer e) N A)`, a band-limited function with
`L³` norm `≲ N^{-t} D_t(A)^{1/3}`.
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

/-! ### One dyadic piece of the derivative pairing -/

/-- The frame-dependent part of one piece: `2(1-r)⁻¹ zSum(mcut (fatDer e) N A)(e₁)^{1/3}`. -/
def zPiece (a τ : ℝ) (J0 : ℕ) (e : R3) (N : ℝ) (A : R3 → ℂ) (F : HabFrame) : ℝ≥0∞ :=
  2 * ENNReal.ofReal (1 - pairRatio a)⁻¹ *
    zSum a (pieceK6 a (10 ^ 5 / (2 - 6 * a))) sectorConst τ N J0 (mcut (fatDer e) N A)
      (frameDir F) ^ (1 / 3 : ℝ)

/-- **One piece, averaged form**:
`τ |dPair (P_N A)| ≤ N (C N^{-t} D_t(A)^{1/3} + zPiece) XX` on every frame. -/
theorem dPair_piece_avg {a t : ℝ} (ha14 : 1 / 4 < a) (ha3 : a < 1 / 3) (ht0 : -1 < t)
    (ht1 : t ≤ 1) (e : R3) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {τ : ℝ}, 8 ≤ τ → ∀ {J0 : ℕ}, 1 ≤ habLev τ J0 →
      habLev τ J0 ≤ 2 → ∀ (F : HabFrame) {N : ℝ}, 0 < N → ∀ {A : R3 → ℂ}, Integrable A →
      slobD t A ≠ ⊤ → ∀ (u v : 𝓢(R3, ℂ)),
      ENNReal.ofReal τ * ‖dPair e (lpPiece N A) u v‖ₑ ≤
        ENNReal.ofReal N * (C * ENNReal.ofReal (N ^ (-t)) * slobD t A ^ (1 / 3 : ℝ) +
          zPiece a τ J0 e N A F) *
          (habX τ F (1 / 2) u ^ (1 / 2 : ℝ) * habX τ F (1 / 2) v ^ (1 / 2 : ℝ)) := by
  obtain ⟨C0, hC0, hb⟩ := habZero_band_avg ha14 ha3
  set W := kerW t (𝓕⁻ (dBumpDer e : R3 → ℂ)) ^ (2 / 3 : ℝ)
  have hW : W ≠ ⊤ := by
    have : kerW t (𝓕⁻ (dBumpDer e : R3 → ℂ)) < ⊤ := by
      rw [← SchwartzMap.fourierInv_coe]; exact kerW_lt_top ht0.le ht1 _
    exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) this.ne
  refine ⟨C0 * W, ENNReal.mul_ne_top hC0 hW, ?_⟩
  intro τ hτ8 J0 hJ1 hJ2 F N hN A hA hD u v
  set M := mcut (dBumpDer e) N A
  have hM3 : eLpNorm M 3 volume ≤ W * ENNReal.ofReal (N ^ (-t)) * slobD t A ^ (1 / 3 : ℝ) :=
    eLpNorm_mcut_le ht0 ht1 hN _ (dBumpDer_zero e) hA
  have hM3f : eLpNorm M 3 volume ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.mul_ne_top
    (ENNReal.mul_ne_top hW ENNReal.ofReal_ne_top)
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hD)) hM3
  have hid := integral_deriv_pair e (integrable_lpPiece hN hA) (integrable_dPiece e hN hA)
    (fourier_dPiece e hN hA) u v
  have hdp : dPair e (lpPiece N A) u v = -((N : ℂ) * ∫ x, M x * u x * conj (v x)) := by
    rw [dPair, hid, ← integral_const_mul]
    congr 2; funext x; simp only [dPiece, M]; ring
  have hband := hb hτ8 hJ1 hJ2 F hN (dBumpDer_eq_mul e) hA hM3f u v
  have hn : ‖(N : ℂ)‖ₑ = ENNReal.ofReal N := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hN.le]
  set X := habX τ F (1 / 2) u ^ (1 / 2 : ℝ) * habX τ F (1 / 2) v ^ (1 / 2 : ℝ)
  rw [hdp, eNorm_neg, eNorm_mul, hn]
  calc ENNReal.ofReal τ * (ENNReal.ofReal N * ‖∫ x, M x * u x * conj (v x)‖ₑ)
      = ENNReal.ofReal N * (ENNReal.ofReal τ * ‖∫ x, M x * u x * conj (v x)‖ₑ) := by ring
    _ ≤ ENNReal.ofReal N * ((C0 * eLpNorm M 3 volume + zPiece a τ J0 e N A F) * X) := by
        exact mul_le_mul' le_rfl (by simpa only [zPiece] using hband)
    _ ≤ ENNReal.ofReal N * ((C0 * (W * ENNReal.ofReal (N ^ (-t)) * slobD t A ^ (1 / 3 : ℝ)) +
          zPiece a τ J0 e N A F) * X) := by gcongr
    _ = _ := by ring

theorem le_ofReal_inv_mul {τ : ℝ} (hτ : 0 < τ) {x Y : ℝ≥0∞} (h : ENNReal.ofReal τ * x ≤ Y) :
    x ≤ ENNReal.ofReal τ⁻¹ * Y := by
  calc x = ENNReal.ofReal τ⁻¹ * (ENNReal.ofReal τ * x) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hτ.le), inv_mul_cancel₀ hτ.ne',
          ENNReal.ofReal_one, one_mul]
    _ ≤ _ := mul_le_mul' le_rfl h

/-- `Σ_{k<K} N_k^{1-t} ≤ C τ^{1-t}` when `2^K ≤ 2τ`, `t < 1` (`N_k = 2^{k+1}`). -/
theorem sum_pow_one_sub_le {t τ : ℝ} (ht1 : t < 1) (hτ : 0 < τ) {K : ℕ}
    (hK : (2 : ℝ) ^ K ≤ 2 * τ) :
    ∑ k ∈ Finset.range K, ((2 : ℝ) ^ (k + 1)) ^ (1 - t) ≤
      4 ^ (1 - t) / (2 ^ (1 - t) - 1) * τ ^ (1 - t) := by
  set β := 1 - t
  have hβ : 0 < β := by simp only [β]; linarith
  set r : ℝ := 2 ^ β
  have hr1 : 1 < r := Real.one_lt_rpow (by norm_num) hβ
  have hpow : ∀ n : ℕ, ((2 : ℝ) ^ n) ^ β = r ^ n := fun n => by
    simp only [r]; rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_mul (by norm_num), mul_comm]
  have hgeom0 : ∀ n : ℕ, (∑ k ∈ Finset.range n, r ^ (k + 1)) * (r - 1) ≤ r ^ (n + 1) := by
    intro n
    induction n with
    | zero => simp; linarith
    | succ n ih =>
      rw [Finset.sum_range_succ, add_mul]
      have e1 : r ^ (n + 1 + 1) = r ^ (n + 1) * r := pow_succ r (n + 1)
      nlinarith
  have hrK : r ^ (K + 1) ≤ 4 ^ β * τ ^ β := by
    rw [← hpow, ← Real.mul_rpow (by norm_num) hτ.le]
    exact Real.rpow_le_rpow (by positivity) (by rw [pow_succ]; linarith) hβ.le
  simp_rw [hpow]
  calc ∑ k ∈ Finset.range K, r ^ (k + 1) ≤ r ^ (K + 1) / (r - 1) :=
        (le_div_iff₀ (by linarith)).2 (hgeom0 K)
    _ ≤ 4 ^ β * τ ^ β / (r - 1) := by gcongr
    _ = _ := by ring

/-- The frame-dependent part of the derivative pairing: `Σ_{k<K} N_k · zPiece_k`. -/
def zDer (a τ : ℝ) (J0 K : ℕ) (e : R3) (A : R3 → ℂ) (F : HabFrame) : ℝ≥0∞ :=
  ∑ k ∈ Finset.range K, ENNReal.ofReal ((2 : ℝ) ^ (k + 1)) * zPiece a τ J0 e (2 ^ (k + 1)) A F

/-- **Q2b, derivative pairing on every frame, with a frame-dependent part**: for `0 < t < 1`,
`|dPair e A u v| ≤ (C τ^{-t} D_t(A)^{1/3} + τ⁻¹ zDer(F)) XX`, where `zDer` depends on the frame only
through `e₁` (`zSum` at `frameDir F`). -/
theorem habDPair_avg {a t : ℝ} (ha14 : 1 / 4 < a) (ha3 : a < 1 / 3) (ht0 : 0 < t) (ht1 : t < 1)
    (e : R3) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {τ : ℝ}, 8 ≤ τ → ∀ {J0 : ℕ}, 1 ≤ habLev τ J0 →
      habLev τ J0 ≤ 2 → ∀ {K : ℕ}, τ ≤ (2 : ℝ) ^ K → (2 : ℝ) ^ K ≤ 2 * τ →
      ∀ (F : HabFrame) {A : R3 → ℂ}, Integrable A → MemLp A 3 → slobD t A ≠ ⊤ →
      ∀ (u v : 𝓢(R3, ℂ)),
      ‖dPair e A u v‖ₑ ≤ (C * ENNReal.ofReal (τ ^ (-t)) * slobD t A ^ (1 / 3 : ℝ) +
          ENNReal.ofReal τ⁻¹ * zDer a τ J0 K e A F) *
        (habX τ F (1 / 2) u ^ (1 / 2 : ℝ) * habX τ F (1 / 2) v ^ (1 / 2 : ℝ)) := by
  obtain ⟨Ch, hCh, hh⟩ := dPair_high_le e
  obtain ⟨Cl, hCl, hl⟩ := dPair_low_le ha14 ha3 (by linarith) ht1.le e
  obtain ⟨Cp, hCp, hp⟩ := dPair_piece_avg ha14 ha3 (by linarith) ht1.le e
  set Wb := kerW t (𝓕⁻ (lpBump : R3 → ℂ)) ^ (2 / 3 : ℝ)
  have hWb : Wb ≠ ⊤ := by
    have : kerW t (𝓕⁻ (lpBump : R3 → ℂ)) < ⊤ := by
      rw [← SchwartzMap.fourierInv_coe]; exact kerW_lt_top (by linarith) ht1.le _
    exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) this.ne
  set CS : ℝ := 4 ^ (1 - t) / (2 ^ (1 - t) - 1)
  have hCS : 0 ≤ CS := by
    have : 1 < (2 : ℝ) ^ (1 - t) := Real.one_lt_rpow (by norm_num) (by linarith)
    have : 0 < (4 : ℝ) ^ (1 - t) := by positivity
    simp only [CS]; positivity
  refine ⟨Ch * Wb + (Cl + Cp * ENNReal.ofReal CS), ENNReal.add_ne_top.2
    ⟨ENNReal.mul_ne_top hCh hWb, ENNReal.add_ne_top.2 ⟨hCl,
      ENNReal.mul_ne_top hCp ENNReal.ofReal_ne_top⟩⟩, ?_⟩
  intro τ hτ8 J0 hJ1 hJ2 K hK1 hK2 F A hA hA3 hD u v
  have hτ : 0 < τ := by linarith
  set N : ℝ := 2 ^ K
  have hN : 0 < N := by positivity
  set X := habX τ F (1 / 2) u ^ (1 / 2 : ℝ) * habX τ F (1 / 2) v ^ (1 / 2 : ℝ)
  set D3 := slobD t A ^ (1 / 3 : ℝ)
  set Z := zDer a τ J0 K e A F
  have hD3f : D3 ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hD
  have hB3 : eLpNorm (lpLow N A) 3 volume ≠ ⊤ :=
    ((eLpNorm_lpLow_le hN hA).trans_lt
      (ENNReal.mul_lt_top lintegral_fourierInv_lpBump_lt_top hA3.eLpNorm_lt_top)).ne
  have hBm : AEStronglyMeasurable (lpLow N A) volume :=
    (continuous_lpLow hN hA).aestronglyMeasurable
  have hGm : AEStronglyMeasurable (A - lpLow N A) volume := hA.1.sub hBm
  have hG3 : eLpNorm (A - lpLow N A) 3 volume ≠ ⊤ :=
    ((eLpNorm_sub_le (by norm_num)).trans_lt
      (ENNReal.add_lt_top.2 ⟨hA3.eLpNorm_lt_top, hB3.lt_top⟩)).ne
  have hsplit : dPair e A u v = dPair e (lpLow N A) u v + dPair e (A - lpLow N A) u v := by
    rw [← dPair_add hBm hB3 hGm hG3]; congr 1; abel
  have hpc : ∀ k : ℕ, 𝓕⁻ (UnboundedMagneticUniformA3D.pieceH A k) = lpPiece (2 ^ (k + 1)) A :=
    fun k => rfl
  have hlow : 𝓕⁻ (UnboundedMagneticUniformA3D.lowH A) = lpLow 1 A := rfl
  have hdec := lpLow_eq_pieces A hA K
  rw [hlow] at hdec
  simp only [hpc] at hdec
  have hPm : ∀ k : ℕ, AEStronglyMeasurable (lpPiece (2 ^ (k + 1)) A) volume := fun k =>
    (continuous_fourierInv_of_integrable
      (integrable_piece (by positivity) dBump hA)).aestronglyMeasurable
  have hP3 : ∀ k : ℕ, eLpNorm (lpPiece (2 ^ (k + 1)) A) 3 volume ≠ ⊤ := fun k =>
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (by
        rw [← SchwartzMap.fourierInv_coe]; exact (kerW_lt_top (by linarith) ht1.le _).ne))
      ENNReal.ofReal_ne_top) hD3f) (eLpNorm_lpPiece_le (by linarith) ht1.le (by positivity) hA)
  have hL1m : AEStronglyMeasurable (lpLow 1 A) volume :=
    (continuous_lpLow one_pos hA).aestronglyMeasurable
  have hL13 : eLpNorm (lpLow 1 A) 3 volume ≠ ⊤ :=
    ((eLpNorm_lpLow_le one_pos hA).trans_lt
      (ENNReal.mul_lt_top lintegral_fourierInv_lpBump_lt_top hA3.eLpNorm_lt_top)).ne
  have hSm : AEStronglyMeasurable (∑ k ∈ Finset.range K, lpPiece (2 ^ (k + 1)) A) volume :=
    Finset.aestronglyMeasurable_sum _ fun k _ => hPm k
  have hS3 : eLpNorm (∑ k ∈ Finset.range K, lpPiece (2 ^ (k + 1)) A) 3 volume ≠ ⊤ :=
    (memLp_finsetSum' (Finset.range K) fun k _ =>
      (memLp_iff.2 (hP3 k).lt_top : MemLp (lpPiece (2 ^ (k + 1)) A) 3)).eLpNorm_ne_top
  have hlowdec : dPair e (lpLow N A) u v = dPair e (lpLow 1 A) u v +
      ∑ k ∈ Finset.range K, dPair e (lpPiece (2 ^ (k + 1)) A) u v := by
    rw [show lpLow N A = lpLow 1 A + ∑ k ∈ Finset.range K, lpPiece (2 ^ (k + 1)) A from hdec,
      dPair_add hL1m hL13 hSm hS3, dPair_sum _ (fun k _ => hPm k) (fun k _ => hP3 k)]
  -- the pieces
  set wt : ℕ → ℝ := fun k => ((2 : ℝ) ^ (k + 1)) ^ (1 - t)
  have hwt0 : ∀ k, 0 ≤ wt k := fun k => by simp only [wt]; positivity
  have hsum := sum_pow_one_sub_le ht1 hτ hK2
  have hpiece : ∀ k : ℕ, ENNReal.ofReal τ * ‖dPair e (lpPiece (2 ^ (k + 1)) A) u v‖ₑ ≤
      Cp * ENNReal.ofReal (wt k) * D3 * X +
        ENNReal.ofReal ((2 : ℝ) ^ (k + 1)) * zPiece a τ J0 e (2 ^ (k + 1)) A F * X := by
    intro k
    have h := hp hτ8 hJ1 hJ2 F (by positivity : (0 : ℝ) < 2 ^ (k + 1)) hA hD u v
    refine h.trans (le_of_eq ?_)
    have hw : ENNReal.ofReal ((2 : ℝ) ^ (k + 1)) * ENNReal.ofReal (((2 : ℝ) ^ (k + 1)) ^ (-t)) =
        ENNReal.ofReal (wt k) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      simp only [wt]
      rw [sub_eq_add_neg, Real.rpow_add (by positivity), Real.rpow_one]
    rw [← hw]
    ring
  have hLow : ENNReal.ofReal τ * ‖dPair e (lpLow N A) u v‖ₑ ≤
      Cl * D3 * X + Cp * ENNReal.ofReal (CS * τ ^ (1 - t)) * D3 * X + Z * X := by
    rw [hlowdec]
    calc ENNReal.ofReal τ * ‖dPair e (lpLow 1 A) u v +
          ∑ k ∈ Finset.range K, dPair e (lpPiece (2 ^ (k + 1)) A) u v‖ₑ
        ≤ ENNReal.ofReal τ * ‖dPair e (lpLow 1 A) u v‖ₑ +
          ∑ k ∈ Finset.range K, ENNReal.ofReal τ * ‖dPair e (lpPiece (2 ^ (k + 1)) A) u v‖ₑ := by
          rw [← Finset.mul_sum, ← mul_add]; gcongr
          exact (eNorm_add_le _ _).trans (add_le_add le_rfl (eNorm_sum_le _ _))
      _ ≤ Cl * D3 * X + ∑ k ∈ Finset.range K, (Cp * ENNReal.ofReal (wt k) * D3 * X +
            ENNReal.ofReal ((2 : ℝ) ^ (k + 1)) * zPiece a τ J0 e (2 ^ (k + 1)) A F * X) :=
          add_le_add (hl hτ8 F hA hD u v) (Finset.sum_le_sum fun k _ => hpiece k)
      _ = Cl * D3 * X + Cp * ENNReal.ofReal (∑ k ∈ Finset.range K, wt k) * D3 * X + Z * X := by
          rw [Finset.sum_add_distrib, ENNReal.ofReal_sum_of_nonneg fun k _ => hwt0 k,
            Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
          simp only [Z, zDer, Finset.sum_mul]
          ring
      _ ≤ _ := by gcongr
  have hLow' := le_ofReal_inv_mul hτ hLow
  have hτinv : ENNReal.ofReal τ⁻¹ ≤ ENNReal.ofReal (τ ^ (-t)) := by
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hτpow : ENNReal.ofReal τ⁻¹ * ENNReal.ofReal (CS * τ ^ (1 - t)) =
      ENNReal.ofReal CS * ENNReal.ofReal (τ ^ (-t)) := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 hτ.le), ← ENNReal.ofReal_mul hCS]
    congr 1
    rw [show -t = (1 - t) + (-1) by ring, Real.rpow_add hτ, Real.rpow_neg_one]
    ring
  have hHigh : ‖dPair e (A - lpLow N A) u v‖ₑ ≤ Ch * Wb * ENNReal.ofReal (τ ^ (-t)) * D3 * X := by
    calc ‖dPair e (A - lpLow N A) u v‖ₑ ≤ Ch * eLpNorm (A - lpLow N A) 3 volume * X :=
          hh hτ8 F hK1 hA hA3 u v
      _ ≤ Ch * (Wb * ENNReal.ofReal (N ^ (-t)) * D3) * X := by
          gcongr; exact eLpNorm_sub_lpLow_le (by linarith) ht1.le hN hA
      _ ≤ Ch * (Wb * ENNReal.ofReal (τ ^ (-t)) * D3) * X := by
          exact mul_le_mul' (mul_le_mul' le_rfl (mul_le_mul' (mul_le_mul' le_rfl
            (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hτ hK1
              (by linarith : -t ≤ 0)))) le_rfl)) le_rfl
      _ = _ := by ring
  rw [hsplit]
  calc ‖dPair e (lpLow N A) u v + dPair e (A - lpLow N A) u v‖ₑ
      ≤ ‖dPair e (lpLow N A) u v‖ₑ + ‖dPair e (A - lpLow N A) u v‖ₑ := eNorm_add_le _ _
    _ ≤ ENNReal.ofReal τ⁻¹ * (Cl * D3 * X + Cp * ENNReal.ofReal (CS * τ ^ (1 - t)) * D3 * X +
          Z * X) + Ch * Wb * ENNReal.ofReal (τ ^ (-t)) * D3 * X := add_le_add hLow' hHigh
    _ = ENNReal.ofReal τ⁻¹ * Cl * D3 * X +
          Cp * (ENNReal.ofReal τ⁻¹ * ENNReal.ofReal (CS * τ ^ (1 - t))) * D3 * X +
          ENNReal.ofReal τ⁻¹ * Z * X + Ch * Wb * ENNReal.ofReal (τ ^ (-t)) * D3 * X := by ring
    _ ≤ ENNReal.ofReal (τ ^ (-t)) * Cl * D3 * X +
          Cp * (ENNReal.ofReal CS * ENNReal.ofReal (τ ^ (-t))) * D3 * X +
          ENNReal.ofReal τ⁻¹ * Z * X + Ch * Wb * ENNReal.ofReal (τ ^ (-t)) * D3 * X := by
        rw [hτpow]; gcongr
    _ = _ := by ring

/-! ### Q2c: the sphere average of the frame-dependent part -/

/-- `zDer` as a function of the direction `w = e₁`. -/
def zDerS (a τ : ℝ) (J0 K : ℕ) (e : R3) (A : R3 → ℂ) (w : Metric.sphere (0 : R3) 1) : ℝ≥0∞ :=
  ∑ k ∈ Finset.range K, ENNReal.ofReal ((2 : ℝ) ^ (k + 1)) *
    (2 * ENNReal.ofReal (1 - pairRatio a)⁻¹ *
      zSum a (pieceK6 a (10 ^ 5 / (2 - 6 * a))) sectorConst τ (2 ^ (k + 1)) J0
        (mcut (fatDer e) (2 ^ (k + 1)) A) w ^ (1 / 3 : ℝ))

theorem zDer_eq_zDerS (a τ : ℝ) (J0 K : ℕ) (e : R3) (A : R3 → ℂ) (F : HabFrame) :
    zDer a τ J0 K e A F = zDerS a τ J0 K e A (frameDir F) := rfl

theorem measurable_zSum {a K6 Cs τ lam : ℝ} (hτ : 0 < τ) (hlam : 0 < lam) (J0 : ℕ)
    {f : R3 → ℂ} (hf : Integrable f) :
    Measurable (zSum a K6 Cs τ lam J0 f) := by
  unfold zSum
  refine Finset.measurable_sum _ fun j _ => ?_
  exact ((measurable_eLpNorm_avgOp_slabM (habLev_pos hτ j) hlam hf).const_mul _).pow_const _

/-- Hölder on a finite measure: `∫ f^{1/3} ≤ (∫ f)^{1/3} μ(univ)^{2/3}`. -/
theorem lintegral_rpow_third_le {α : Type*} [MeasurableSpace α] (μ : Measure α) {f : α → ℝ≥0∞}
    (hf : AEMeasurable f μ) :
    ∫⁻ x, f x ^ (1 / 3 : ℝ) ∂μ ≤ (∫⁻ x, f x ∂μ) ^ (1 / 3 : ℝ) * μ univ ^ (2 / 3 : ℝ) := by
  have hpq : (3 : ℝ).HolderConjugate (3 / 2) :=
    (Real.holderConjugate_iff_eq_conjExponent (by norm_num)).2 (by norm_num)
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq (hf.pow_const (1 / 3 : ℝ))
    (aemeasurable_const (b := (1 : ℝ≥0∞)))
  have e1 : ∀ x, (f x ^ (1 / 3 : ℝ)) ^ (3 : ℝ) = f x := fun x => by
    rw [← ENNReal.rpow_mul]; norm_num
  simp only [Pi.mul_apply, mul_one, e1, ENNReal.one_rpow, lintegral_const, one_mul] at h
  refine h.trans (le_of_eq ?_)
  norm_num

/-- **Q2c (raw)**:
`∫_{S²} zDerS ≤ Σ_k N_k · 2(1-r)⁻¹ · σ(S²)^{2/3} ((J₀+1) zConst_k (W N_k^{-t} D)³)^{1/3}`. -/
theorem lintegral_zDerS_le {a t τ : ℝ} (ha14 : 1 / 4 < a) (ha3 : a < 1 / 3) (ht0 : -1 < t)
    (ht1 : t ≤ 1) (hτ : 0 < τ) {J0 : ℕ} (hJ1 : 1 ≤ habLev τ J0) (K : ℕ) (e : R3) {A : R3 → ℂ}
    (hA : Integrable A) :
    ∫⁻ w, zDerS a τ J0 K e A w ∂sph ≤
      ∑ k ∈ Finset.range K, ENNReal.ofReal ((2 : ℝ) ^ (k + 1)) *
        (2 * ENNReal.ofReal (1 - pairRatio a)⁻¹ *
          (((J0 + 1 : ℕ) * ENNReal.ofReal (zConst a (pieceK6 a (10 ^ 5 / (2 - 6 * a)))
            sectorConst (2 ^ (k + 1))) *
            (kerW t (𝓕⁻ (fatDer e : R3 → ℂ)) ^ (2 / 3 : ℝ) *
              ENNReal.ofReal (((2 : ℝ) ^ (k + 1)) ^ (-t)) * slobD t A ^ (1 / 3 : ℝ)) ^ (3 : ℝ)) ^
            (1 / 3 : ℝ) * sph univ ^ (2 / 3 : ℝ))) := by
  have hK6 : 0 ≤ pieceK6 a (10 ^ 5 / (2 - 6 * a)) := by
    have hC : 0 ≤ (10 : ℝ) ^ 5 / (2 - 6 * a) := div_nonneg (by norm_num) (by linarith)
    have hC6 : 0 ≤ ((10 : ℝ) ^ 5 / (2 - 6 * a)) ^ (1 / 6 : ℝ) := Real.rpow_nonneg hC _
    have hr1 : (1 / 2 : ℝ) ^ a < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith)
    exact add_nonneg hC6 (add_nonneg (mul_nonneg hC6 (inv_nonneg.2 (by linarith)))
      (by positivity))
  have hmeas : ∀ k : ℕ, Measurable (zSum a (pieceK6 a (10 ^ 5 / (2 - 6 * a))) sectorConst τ
      (2 ^ (k + 1)) J0 (mcut (fatDer e) (2 ^ (k + 1)) A)) := fun k =>
    measurable_zSum hτ (by positivity) J0 (integrable_mcut (by positivity) _ hA)
  unfold zDerS
  rw [lintegral_finsetSum' _ fun k _ => ((((hmeas k).pow_const _).const_mul _).const_mul
    _).aemeasurable]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top)]
  gcongr
  refine (lintegral_rpow_third_le sph (hmeas k).aemeasurable).trans ?_
  gcongr
  exact lintegral_zSum_mcut_le ha3.le hK6 sectorConst_nonneg hτ (by positivity) ht0 ht1 hJ1 _
    (fatDer_zero e) hA

theorem zConst_le {a K6 Cs N : ℝ} (ha3 : a ≤ 1 / 3) (hK6 : 0 ≤ K6) (hCs : 0 ≤ Cs) (hN : 1 ≤ N) :
    zConst a K6 Cs N ≤
      2 * (24 * 96 * (kapB * annB + 1) * (4 * pairConst K6 Cs ^ 3)) * N ^ (2 - 6 * a) := by
  have hk : 0 ≤ kapB * annB + 1 := by linarith [mul_nonneg kapB_nonneg annB_nonneg]
  have hpc : 0 ≤ pairConst K6 Cs := by
    unfold pairConst; exact add_nonneg (mul_nonneg (by positivity) hK6) (by linarith)
  have h1 : 1 ≤ N ^ (2 - 6 * a) := Real.one_le_rpow hN (by linarith)
  unfold zConst
  rw [max_eq_right hN]
  have : 0 ≤ 24 * 96 * (kapB * annB + 1) * (4 * pairConst K6 Cs ^ 3) := by positivity
  nlinarith

/-- **Q2c (rate)**: with `t' = t − (2 − 6a)/3 > 0`,
`τ⁻¹ ∫_{S²} zDerS ≤ C (J₀+1)^{1/3} τ^{-t'} D_t(A)^{1/3}`; `J₀ ≤ log₂ τ`. -/
theorem lintegral_zDerS_rate {a t : ℝ} (ha14 : 1 / 4 < a) (ha3 : a < 1 / 3)
    (hat : 0 < t - (2 - 6 * a) / 3) (ht1 : t ≤ 1) (e : R3) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {τ : ℝ}, 8 ≤ τ → ∀ {J0 : ℕ}, 1 ≤ habLev τ J0 → ∀ {K : ℕ},
      (2 : ℝ) ^ K ≤ 2 * τ → ∀ {A : R3 → ℂ}, Integrable A →
      ENNReal.ofReal τ⁻¹ * ∫⁻ w, zDerS a τ J0 K e A w ∂sph ≤
        C * ENNReal.ofReal (((J0 : ℝ) + 1) ^ (1 / 3 : ℝ)) *
          ENNReal.ofReal (τ ^ (-(t - (2 - 6 * a) / 3))) * slobD t A ^ (1 / 3 : ℝ) := by
  set p := (2 - 6 * a) / 3
  set t' := t - p
  have hp : 0 < p := by simp only [p]; linarith
  have ht'1 : t' < 1 := by simp only [t']; linarith
  set K6 := pieceK6 a (10 ^ 5 / (2 - 6 * a))
  have hK6 : 0 ≤ K6 := by
    have hC : 0 ≤ (10 : ℝ) ^ 5 / (2 - 6 * a) := div_nonneg (by norm_num) (by linarith)
    have hC6 : 0 ≤ ((10 : ℝ) ^ 5 / (2 - 6 * a)) ^ (1 / 6 : ℝ) := Real.rpow_nonneg hC _
    have hr1 : (1 / 2 : ℝ) ^ a < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith)
    exact add_nonneg hC6 (add_nonneg (mul_nonneg hC6 (inv_nonneg.2 (by linarith)))
      (by positivity))
  set Cz : ℝ := 2 * (24 * 96 * (kapB * annB + 1) * (4 * pairConst K6 sectorConst ^ 3))
  have hCz : 0 ≤ Cz := by
    have hk : 0 ≤ kapB * annB + 1 := by linarith [mul_nonneg kapB_nonneg annB_nonneg]
    have hpc : 0 ≤ pairConst K6 sectorConst := by
      unfold pairConst
      exact add_nonneg (mul_nonneg (by positivity) hK6) (by linarith [sectorConst_nonneg])
    simp only [Cz]; positivity
  set W := kerW t (𝓕⁻ (fatDer e : R3 → ℂ)) ^ (2 / 3 : ℝ)
  have hW : W ≠ ⊤ := by
    have : kerW t (𝓕⁻ (fatDer e : R3 → ℂ)) < ⊤ := by
      rw [← SchwartzMap.fourierInv_coe]; exact kerW_lt_top (by linarith) ht1 _
    exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) this.ne
  set CS : ℝ := 4 ^ (1 - t') / (2 ^ (1 - t') - 1)
  have hCS : 0 ≤ CS := by
    have : 1 < (2 : ℝ) ^ (1 - t') := Real.one_lt_rpow (by norm_num) (by linarith)
    have : 0 < (4 : ℝ) ^ (1 - t') := by positivity
    simp only [CS]; positivity
  set c0 := 2 * ENNReal.ofReal (1 - pairRatio a)⁻¹ * sph univ ^ (2 / 3 : ℝ) * W *
    ENNReal.ofReal (Cz ^ (1 / 3 : ℝ))
  have hc0 : c0 ≠ ⊤ := by
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top
      (by norm_num) ENNReal.ofReal_ne_top) ?_) hW) ENNReal.ofReal_ne_top
    exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _)
  refine ⟨c0 * ENNReal.ofReal CS, ENNReal.mul_ne_top hc0 ENNReal.ofReal_ne_top, ?_⟩
  intro τ hτ8 J0 hJ1 K hK2 A hA
  have hτ : 0 < τ := by linarith
  set D := slobD t A ^ (1 / 3 : ℝ)
  set J := ENNReal.ofReal (((J0 : ℝ) + 1) ^ (1 / 3 : ℝ))
  have hraw := lintegral_zDerS_le ha14 ha3 (by linarith) ht1 hτ hJ1 K e hA
  have hterm : ∀ k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (k + 1)) *
      (2 * ENNReal.ofReal (1 - pairRatio a)⁻¹ *
        (((J0 + 1 : ℕ) * ENNReal.ofReal (zConst a K6 sectorConst (2 ^ (k + 1))) *
          (W * ENNReal.ofReal (((2 : ℝ) ^ (k + 1)) ^ (-t)) * D) ^ (3 : ℝ)) ^ (1 / 3 : ℝ) *
          sph univ ^ (2 / 3 : ℝ))) ≤
      c0 * J * D * ENNReal.ofReal (((2 : ℝ) ^ (k + 1)) ^ (1 - t')) := by
    intro k
    set N : ℝ := (2 : ℝ) ^ (k + 1)
    have hN1 : 1 ≤ N := one_le_pow₀ (by norm_num)
    have hN0 : 0 < N := by linarith
    have hJ : ((J0 + 1 : ℕ) : ℝ≥0∞) ^ (1 / 3 : ℝ) = J := by
      rw [show ((J0 + 1 : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((J0 : ℝ) + 1) by
        rw [← ENNReal.ofReal_natCast]; push_cast; rfl,
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
    have hZ : ENNReal.ofReal (zConst a K6 sectorConst N) ^ (1 / 3 : ℝ) ≤
        ENNReal.ofReal (Cz ^ (1 / 3 : ℝ) * N ^ p) := by
      rw [ENNReal.ofReal_rpow_of_nonneg (by
        unfold zConst
        have hk : 0 ≤ kapB * annB + 1 := by linarith [mul_nonneg kapB_nonneg annB_nonneg]
        have hpc : 0 ≤ pairConst K6 sectorConst := by
          unfold pairConst
          exact add_nonneg (mul_nonneg (by positivity) hK6) (by linarith [sectorConst_nonneg])
        have := Real.rpow_nonneg (le_max_left 1 N |>.trans' zero_le_one) (2 - 6 * a)
        positivity) (by norm_num)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc zConst a K6 sectorConst N ^ (1 / 3 : ℝ) ≤ (Cz * N ^ (2 - 6 * a)) ^ (1 / 3 : ℝ) := by
            refine Real.rpow_le_rpow ?_ (zConst_le ha3.le hK6 sectorConst_nonneg hN1) (by norm_num)
            unfold zConst
            have hk : 0 ≤ kapB * annB + 1 := by linarith [mul_nonneg kapB_nonneg annB_nonneg]
            have hpc : 0 ≤ pairConst K6 sectorConst := by
              unfold pairConst
              exact add_nonneg (mul_nonneg (by positivity) hK6) (by linarith [sectorConst_nonneg])
            have := Real.rpow_nonneg (le_max_left 1 N |>.trans' zero_le_one) (2 - 6 * a)
            positivity
        _ = Cz ^ (1 / 3 : ℝ) * N ^ p := by
            rw [Real.mul_rpow hCz (Real.rpow_nonneg hN0.le _), ← Real.rpow_mul hN0.le]
            congr 2; simp only [p]; ring
    have hcube : ((W * ENNReal.ofReal (N ^ (-t)) * D) ^ (3 : ℝ)) ^ (1 / 3 : ℝ) =
        W * ENNReal.ofReal (N ^ (-t)) * D := by
      rw [← ENNReal.rpow_mul]; norm_num
    have hpow : ENNReal.ofReal N * ENNReal.ofReal (Cz ^ (1 / 3 : ℝ) * N ^ p) *
        ENNReal.ofReal (N ^ (-t)) =
        ENNReal.ofReal (Cz ^ (1 / 3 : ℝ)) * ENNReal.ofReal (N ^ (1 - t')) := by
      rw [← ENNReal.ofReal_mul hN0.le, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hCz _)]
      congr 1
      have : N ^ (1 - t') = N * N ^ p * N ^ (-t) := by
        rw [show 1 - t' = 1 + p + (-t) by simp only [t']; ring, Real.rpow_add hN0,
          Real.rpow_add hN0, Real.rpow_one]
      rw [this]; ring
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      hJ, hcube]
    calc ENNReal.ofReal N * (2 * ENNReal.ofReal (1 - pairRatio a)⁻¹ *
          (J * ENNReal.ofReal (zConst a K6 sectorConst N) ^ (1 / 3 : ℝ) *
            (W * ENNReal.ofReal (N ^ (-t)) * D) * sph univ ^ (2 / 3 : ℝ)))
        ≤ ENNReal.ofReal N * (2 * ENNReal.ofReal (1 - pairRatio a)⁻¹ *
          (J * ENNReal.ofReal (Cz ^ (1 / 3 : ℝ) * N ^ p) *
            (W * ENNReal.ofReal (N ^ (-t)) * D) * sph univ ^ (2 / 3 : ℝ))) := by gcongr
      _ = 2 * ENNReal.ofReal (1 - pairRatio a)⁻¹ * sph univ ^ (2 / 3 : ℝ) * W * J * D *
          (ENNReal.ofReal N * ENNReal.ofReal (Cz ^ (1 / 3 : ℝ) * N ^ p) *
            ENNReal.ofReal (N ^ (-t))) := by ring
      _ = _ := by rw [hpow]; simp only [c0]; ring
  have hsum := sum_pow_one_sub_le ht'1 hτ hK2
  have hsum' : ∑ k ∈ Finset.range K, ENNReal.ofReal (((2 : ℝ) ^ (k + 1)) ^ (1 - t')) ≤
      ENNReal.ofReal (CS * τ ^ (1 - t')) := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => by positivity]
    exact ENNReal.ofReal_le_ofReal hsum
  have hτpow : ENNReal.ofReal τ⁻¹ * ENNReal.ofReal (CS * τ ^ (1 - t')) =
      ENNReal.ofReal CS * ENNReal.ofReal (τ ^ (-t')) := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 hτ.le), ← ENNReal.ofReal_mul hCS]
    congr 1
    rw [show -t' = (1 - t') + (-1) by ring, Real.rpow_add hτ, Real.rpow_neg_one]
    ring
  calc ENNReal.ofReal τ⁻¹ * ∫⁻ w, zDerS a τ J0 K e A w ∂sph
      ≤ ENNReal.ofReal τ⁻¹ * ∑ k ∈ Finset.range K,
          c0 * J * D * ENNReal.ofReal (((2 : ℝ) ^ (k + 1)) ^ (1 - t')) :=
        mul_le_mul' le_rfl (hraw.trans (Finset.sum_le_sum fun k _ => hterm k))
    _ = c0 * J * D * (ENNReal.ofReal τ⁻¹ * ∑ k ∈ Finset.range K,
          ENNReal.ofReal (((2 : ℝ) ^ (k + 1)) ^ (1 - t'))) := by rw [← Finset.mul_sum]; ring
    _ ≤ c0 * J * D * (ENNReal.ofReal τ⁻¹ * ENNReal.ofReal (CS * τ ^ (1 - t'))) := by gcongr
    _ = _ := by rw [hτpow]; ring

/-! ### The `g₀` term for every `t ≥ 0`, frame-uniform -/

/-- **`g₀` term, any `t ≥ 0`**: on every frame, `|∫ A u v̄| ≤ C τ^{-2a} (‖A‖₃ + D_t(A)^{1/3}) XX`.
The growing piece sum `Σ_{N ≤ 2τ} N^{1-2a} ≲ τ^{1-2a}` costs less than the `τ⁻¹` of the pairing. -/
theorem habZero_any {a t : ℝ} (ha14 : 1 / 4 < a) (ha3 : a < 1 / 3) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {τ : ℝ}, 8 ≤ τ → ∀ (F : HabFrame) {A : R3 → ℂ}, Integrable A →
      MemLp A 3 → slobD t A ≠ ⊤ → ∀ (u v : 𝓢(R3, ℂ)),
      ‖∫ x, A x * u x * conj (v x)‖ₑ ≤ C * ENNReal.ofReal (τ ^ (-(2 * a))) *
        (eLpNorm A 3 volume + slobD t A ^ (1 / 3 : ℝ)) *
        (habX τ F (1 / 2) u ^ (1 / 2 : ℝ) * habX τ F (1 / 2) v ^ (1 / 2 : ℝ)) := by
  obtain ⟨Cb, hCb, hb⟩ := habZero_band ha14 ha3
  obtain ⟨CH, hCH, hH⟩ := habZero_of_lowLow
  set Wb := kerW t (𝓕⁻ (lpBump : R3 → ℂ)) ^ (2 / 3 : ℝ)
  have hWb : Wb ≠ ⊤ := by
    have : kerW t (𝓕⁻ (lpBump : R3 → ℂ)) < ⊤ := by
      rw [← SchwartzMap.fourierInv_coe]; exact kerW_lt_top (by linarith) ht1 _
    exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) this.ne
  set Wd := kerW t (𝓕⁻ (dBump : R3 → ℂ)) ^ (2 / 3 : ℝ)
  have hWd : Wd ≠ ⊤ := by
    have : kerW t (𝓕⁻ (dBump : R3 → ℂ)) < ⊤ := by
      rw [← SchwartzMap.fourierInv_coe]; exact kerW_lt_top (by linarith) ht1 _
    exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) this.ne
  set Lb := ∫⁻ z, ‖𝓕⁻ (lpBump : R3 → ℂ) z‖ₑ
  have hLb : Lb ≠ ⊤ := lintegral_fourierInv_lpBump_lt_top.ne
  set CS : ℝ := 4 ^ (1 - 2 * a) / (2 ^ (1 - 2 * a) - 1)
  have hCS : 0 ≤ CS := by
    have : 1 < (2 : ℝ) ^ (1 - 2 * a) := Real.one_lt_rpow (by norm_num) (by linarith)
    have : 0 < (4 : ℝ) ^ (1 - 2 * a) := by positivity
    simp only [CS]; positivity
  set C := Cb * 3 * Lb + Cb * Wd * ENNReal.ofReal (3 * CS) + CH * Wb
  have hC : C ≠ ⊤ := by
    refine ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (ENNReal.mul_ne_top hCb
      (by norm_num)) hLb, ENNReal.mul_ne_top (ENNReal.mul_ne_top hCb hWd) ENNReal.ofReal_ne_top⟩,
      ENNReal.mul_ne_top hCH hWb⟩
  refine ⟨C, hC, ?_⟩
  intro τ hτ8 F A hA hA3 hD u v
  have hτ : 0 < τ := by linarith
  obtain ⟨K, hK1, hK2⟩ := exists_dyadic_between (by linarith : (1 : ℝ) ≤ τ)
  set N : ℝ := 2 ^ K
  have hN : 0 < N := by positivity
  set X := habX τ F (1 / 2) u ^ (1 / 2 : ℝ) * habX τ F (1 / 2) v ^ (1 / 2 : ℝ)
  set D3 := slobD t A ^ (1 / 3 : ℝ)
  set S := eLpNorm A 3 volume + D3
  have hD3f : D3 ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hD
  have hu := u.continuous.aestronglyMeasurable (μ := volume)
  have hv := v.continuous.aestronglyMeasurable (μ := volume)
  have hu6 := (u.memLp 6).eLpNorm_ne_top
  have hv2 := (v.memLp 2).eLpNorm_ne_top
  have hB3 : eLpNorm (lpLow N A) 3 volume ≠ ⊤ :=
    ((eLpNorm_lpLow_le hN hA).trans_lt
      (ENNReal.mul_lt_top lintegral_fourierInv_lpBump_lt_top hA3.eLpNorm_lt_top)).ne
  have hBm : AEStronglyMeasurable (lpLow N A) volume :=
    (continuous_lpLow hN hA).aestronglyMeasurable
  have hGm : AEStronglyMeasurable (A - lpLow N A) volume := hA.1.sub hBm
  have hG3 : eLpNorm (A - lpLow N A) 3 volume ≠ ⊤ :=
    ((eLpNorm_sub_le (by norm_num)).trans_lt
      (ENNReal.add_lt_top.2 ⟨hA3.eLpNorm_lt_top, hB3.lt_top⟩)).ne
  have I1 := integrable_mul_conj_of hBm hB3 hu hu6 hv hv2
  have I2 := integrable_mul_conj_of hGm hG3 hu hu6 hv hv2
  have hsplit : ∫ x, A x * u x * conj (v x) = (∫ x, lpLow N A x * u x * conj (v x)) +
      ∫ x, (A - lpLow N A) x * u x * conj (v x) := by
    rw [← integral_add I1 I2]; congr 1; funext x; simp only [Pi.sub_apply]; ring
  -- the high part
  have hhi := hH hτ8 F hGm hG3 u v (lowLow_sub_lpLow_eq_zero hτ hK1 F hA hA3 u v)
  have hG : eLpNorm (A - lpLow N A) 3 volume ≤ Wb * D3 := by
    calc _ ≤ Wb * ENNReal.ofReal (N ^ (-t)) * D3 :=
          eLpNorm_sub_lpLow_le (by linarith) ht1 hN hA
      _ ≤ Wb * 1 * D3 := by
          gcongr
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (Real.rpow_le_one_of_one_le_of_nonpos
            (one_le_pow₀ (by norm_num)) (by linarith))
      _ = Wb * D3 := by rw [mul_one]
  -- the low part, as pieces
  have hpc : ∀ k : ℕ, 𝓕⁻ (UnboundedMagneticUniformA3D.pieceH A k) = lpPiece (2 ^ (k + 1)) A :=
    fun k => rfl
  have hlow : 𝓕⁻ (UnboundedMagneticUniformA3D.lowH A) = lpLow 1 A := rfl
  have hdec := lpLow_eq_pieces A hA K
  rw [hlow] at hdec
  simp only [hpc] at hdec
  have hPm : ∀ k : ℕ, AEStronglyMeasurable (lpPiece (2 ^ (k + 1)) A) volume := fun k =>
    (continuous_fourierInv_of_integrable
      (integrable_piece (by positivity) dBump hA)).aestronglyMeasurable
  have hPle : ∀ k : ℕ, eLpNorm (lpPiece (2 ^ (k + 1)) A) 3 volume ≤ Wd * D3 := fun k => by
    calc _ ≤ Wd * ENNReal.ofReal (((2 : ℝ) ^ (k + 1)) ^ (-t)) * D3 :=
          eLpNorm_lpPiece_le (by linarith) ht1 (by positivity) hA
      _ ≤ Wd * 1 * D3 := by
          gcongr
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (Real.rpow_le_one_of_one_le_of_nonpos
            (one_le_pow₀ (by norm_num)) (by linarith))
      _ = Wd * D3 := by rw [mul_one]
  have hP3 : ∀ k : ℕ, eLpNorm (lpPiece (2 ^ (k + 1)) A) 3 volume ≠ ⊤ := fun k =>
    ne_top_of_le_ne_top (ENNReal.mul_ne_top hWd hD3f) (hPle k)
  have hL1m : AEStronglyMeasurable (lpLow 1 A) volume :=
    (continuous_lpLow one_pos hA).aestronglyMeasurable
  have hL13 : eLpNorm (lpLow 1 A) 3 volume ≠ ⊤ :=
    ((eLpNorm_lpLow_le one_pos hA).trans_lt
      (ENNReal.mul_lt_top lintegral_fourierInv_lpBump_lt_top hA3.eLpNorm_lt_top)).ne
  have IP : ∀ k : ℕ, Integrable (fun x => lpPiece (2 ^ (k + 1)) A x * u x * conj (v x)) :=
    fun k => integrable_mul_conj_of (hPm k) (hP3 k) hu hu6 hv hv2
  have IL := integrable_mul_conj_of hL1m hL13 hu hu6 hv hv2
  have hlowdec : ∫ x, lpLow N A x * u x * conj (v x) = (∫ x, lpLow 1 A x * u x * conj (v x)) +
      ∑ k ∈ Finset.range K, ∫ x, lpPiece (2 ^ (k + 1)) A x * u x * conj (v x) := by
    rw [← integral_finsetSum _ fun k _ => IP k, ← integral_add IL (integrable_finsetSum _
      fun k _ => IP k)]
    congr 1; funext x
    rw [show lpLow N A = lpLow 1 A + ∑ k ∈ Finset.range K, lpPiece (2 ^ (k + 1)) A from hdec]
    simp only [Pi.add_apply, Finset.sum_apply, add_mul, Finset.sum_mul]
  have hband1 := hb hτ8 F one_pos lpBump (fun η h => bumpF_eq_zero h) hA hL13 u v
  rw [Real.one_rpow, Real.one_rpow, show (1 : ℝ) + 1 + 1 = 3 by norm_num] at hband1
  have hbandk : ∀ k : ℕ, ENNReal.ofReal τ *
      ‖∫ x, lpPiece (2 ^ (k + 1)) A x * u x * conj (v x)‖ₑ ≤
      Cb * Wd * ENNReal.ofReal (3 * ((2 : ℝ) ^ (k + 1)) ^ (1 - 2 * a)) * D3 * X := by
    intro k
    set M : ℝ := (2 : ℝ) ^ (k + 1)
    have hM1 : 1 ≤ M := one_le_pow₀ (by norm_num)
    have h := hb hτ8 F (by positivity : (0 : ℝ) < M) dBump (fun η h => dBumpF_eq_zero h) hA
      (hP3 k) u v
    refine h.trans ?_
    have hw : 1 + M ^ (1 - 2 * a) + M ^ (1 / 3 : ℝ) ≤ 3 * M ^ (1 - 2 * a) := by
      have h1 : 1 ≤ M ^ (1 - 2 * a) := Real.one_le_rpow hM1 (by linarith)
      have h2 : M ^ (1 / 3 : ℝ) ≤ M ^ (1 - 2 * a) :=
        Real.rpow_le_rpow_of_exponent_le hM1 (by linarith)
      linarith
    calc Cb * ENNReal.ofReal (1 + M ^ (1 - 2 * a) + M ^ (1 / 3 : ℝ)) *
          eLpNorm (mcut dBump M A) 3 volume * X
        ≤ Cb * ENNReal.ofReal (3 * M ^ (1 - 2 * a)) * (Wd * D3) * X := by
          gcongr
          exact hPle k
      _ = _ := by ring
  have hsum := sum_pow_one_sub_le (t := 2 * a) (by linarith) hτ hK2
  have hτβ : 1 ≤ τ ^ (1 - 2 * a) := Real.one_le_rpow (by linarith) (by linarith)
  have hlo : ENNReal.ofReal τ * ‖∫ x, lpLow N A x * u x * conj (v x)‖ₑ ≤
      (Cb * 3 * Lb * eLpNorm A 3 volume + Cb * Wd * ENNReal.ofReal (3 * CS) *
        ENNReal.ofReal (τ ^ (1 - 2 * a)) * D3) * X := by
    rw [hlowdec]
    calc ENNReal.ofReal τ * ‖(∫ x, lpLow 1 A x * u x * conj (v x)) +
          ∑ k ∈ Finset.range K, ∫ x, lpPiece (2 ^ (k + 1)) A x * u x * conj (v x)‖ₑ
        ≤ ENNReal.ofReal τ * ‖∫ x, lpLow 1 A x * u x * conj (v x)‖ₑ +
          ∑ k ∈ Finset.range K, ENNReal.ofReal τ *
            ‖∫ x, lpPiece (2 ^ (k + 1)) A x * u x * conj (v x)‖ₑ := by
          rw [← Finset.mul_sum, ← mul_add]; gcongr
          exact (eNorm_add_le _ _).trans (add_le_add le_rfl (eNorm_sum_le _ _))
      _ ≤ Cb * ENNReal.ofReal 3 * eLpNorm (lpLow 1 A) 3 volume * X + ∑ k ∈ Finset.range K,
            Cb * Wd * ENNReal.ofReal (3 * ((2 : ℝ) ^ (k + 1)) ^ (1 - 2 * a)) * D3 * X :=
          add_le_add hband1 (Finset.sum_le_sum fun k _ => hbandk k)
      _ ≤ Cb * ENNReal.ofReal 3 * (Lb * eLpNorm A 3 volume) * X +
            Cb * Wd * ENNReal.ofReal (3 * (CS * τ ^ (1 - 2 * a))) * D3 * X := by
          gcongr
          · exact eLpNorm_lpLow_le one_pos hA
          · rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum,
              ← ENNReal.ofReal_sum_of_nonneg fun k _ => by positivity]
            gcongr
            rw [← Finset.mul_sum]
            gcongr
      _ = _ := by
          rw [show (3 : ℝ) * (CS * τ ^ (1 - 2 * a)) = 3 * CS * τ ^ (1 - 2 * a) by ring,
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_ofNat]
          ring
  have hτb : ENNReal.ofReal τ * ‖∫ x, A x * u x * conj (v x)‖ₑ ≤
      C * S * X * ENNReal.ofReal (τ ^ (1 - 2 * a)) := by
    have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (τ ^ (1 - 2 * a)) := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hτβ
    have hA_le : eLpNorm A 3 volume ≤ S := le_self_add
    have hD_le : D3 ≤ S := le_add_self
    rw [hsplit]
    calc ENNReal.ofReal τ * ‖(∫ x, lpLow N A x * u x * conj (v x)) +
          ∫ x, (A - lpLow N A) x * u x * conj (v x)‖ₑ
        ≤ ENNReal.ofReal τ * ‖∫ x, lpLow N A x * u x * conj (v x)‖ₑ +
          ENNReal.ofReal τ * ‖∫ x, (A - lpLow N A) x * u x * conj (v x)‖ₑ := by
          rw [← mul_add]; gcongr; exact eNorm_add_le _ _
      _ ≤ (Cb * 3 * Lb * eLpNorm A 3 volume + Cb * Wd * ENNReal.ofReal (3 * CS) *
            ENNReal.ofReal (τ ^ (1 - 2 * a)) * D3) * X + CH * (Wb * D3) * X :=
          add_le_add hlo (hhi.trans (by gcongr))
      _ ≤ (Cb * 3 * Lb * (S * ENNReal.ofReal (τ ^ (1 - 2 * a))) + Cb * Wd *
            ENNReal.ofReal (3 * CS) * ENNReal.ofReal (τ ^ (1 - 2 * a)) * S) * X +
            CH * (Wb * (S * ENNReal.ofReal (τ ^ (1 - 2 * a)))) * X := by
          gcongr
          · exact hA_le.trans (le_mul_of_one_le_right' h1)
          · exact hD_le.trans (le_mul_of_one_le_right' h1)
      _ = _ := by simp only [C]; ring
  have := ofReal_div_tau hτ hτb
  rw [show 1 - 2 * a - 1 = -(2 * a) by ring] at this
  calc _ ≤ _ := this
    _ = _ := by ring

/-! ### Q2: the electric potential `q = g₀ + Σⱼ ∂ⱼ gⱼ`, any `0 < t < 1` -/

/-- The exponent used for `0 < t < 1`: the midpoint of `(max(1/4, 1/3 − t/2), 1/3)`. -/
def avgA (t : ℝ) : ℝ := (1 / 3 + max (1 / 4) (1 / 3 - t / 2)) / 2

/-- The decay rate `min(2a, t − (2 − 6a)/3)` at `a = avgA t`. -/
def avgRate (t : ℝ) : ℝ := min (2 * avgA t) (t - (2 - 6 * avgA t) / 3)

theorem avgA_bounds {t : ℝ} (ht0 : 0 < t) :
    1 / 4 < avgA t ∧ avgA t < 1 / 3 ∧ 0 < t - (2 - 6 * avgA t) / 3 := by
  have hm1 : 1 / 4 ≤ max (1 / 4) (1 / 3 - t / 2) := le_max_left _ _
  have hm2 : 1 / 3 - t / 2 ≤ max (1 / 4) (1 / 3 - t / 2) := le_max_right _ _
  have hm3 : max (1 / 4) (1 / 3 - t / 2) < 1 / 3 := max_lt (by norm_num) (by linarith)
  refine ⟨?_, ?_, ?_⟩ <;> simp only [avgA] <;> linarith

theorem avgRate_pos {t : ℝ} (ht0 : 0 < t) : 0 < avgRate t := by
  obtain ⟨h1, -, h3⟩ := avgA_bounds ht0
  exact lt_min (by linarith) h3

theorem measurable_zDerS {a τ : ℝ} (hτ : 0 < τ) (J0 K : ℕ) (e : R3) {A : R3 → ℂ}
    (hA : Integrable A) : Measurable (zDerS a τ J0 K e A) := by
  unfold zDerS
  refine Finset.measurable_sum _ fun k _ => ?_
  exact (((measurable_zSum hτ (by positivity) J0 (integrable_mcut (by positivity) _ hA)).pow_const
    _).const_mul _).const_mul _

/-- **Q2, Lemma U2(a) for `q` with a sphere-averaged constant** (any `0 < t < 1`): with
`a = avgA t`, `c = avgRate t > 0`, for every `τ ≥ 8` (and `J₀`, `K` its cut levels):
(i) on every frame, `|qPair g₀ g u v| ≤ (C τ^{-c} M + τ⁻¹ Σⱼ zDer_j(F)) X(u)^½ X(v)^½`,
where `zDer_j` depends on the frame only through `e₁`;
(ii) `τ⁻¹ ∫_{S²} Σⱼ zDerS_j ≤ C' (J₀+1)^{1/3} τ^{-c} M`.
Here `M = ‖g₀‖_{W^{t,3}} + Σⱼ ‖gⱼ‖_{W^{t,3}}` (MS0's `slobNorm`). -/
theorem habU2a_avg {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∃ C' : ℝ≥0∞, C' ≠ ⊤ ∧ ∀ {τ : ℝ}, 8 ≤ τ → ∀ {J0 : ℕ},
      1 ≤ habLev τ J0 → habLev τ J0 ≤ 2 → ∀ {K : ℕ}, τ ≤ (2 : ℝ) ^ K →
      (2 : ℝ) ^ K ≤ 2 * τ → ∀ {g0 : R3 → ℂ} {g : Fin 3 → R3 → ℂ}, Integrable g0 →
      (∀ j, Integrable (g j)) → UnboundedMagneticStability3D.slobNorm t g0 ≠ ⊤ →
      (∀ j, UnboundedMagneticStability3D.slobNorm t (g j) ≠ ⊤) →
      (∀ (F : HabFrame) (u v : 𝓢(R3, ℂ)),
        ‖qPair g0 g u v‖ₑ ≤ (C * ENNReal.ofReal (τ ^ (-avgRate t)) *
          (UnboundedMagneticStability3D.slobNorm t g0 +
            ∑ j, UnboundedMagneticStability3D.slobNorm t (g j)) +
          ENNReal.ofReal τ⁻¹ * ∑ j, zDer (avgA t) τ J0 K (habE j) (g j) F) *
          (habX τ F (1 / 2) u ^ (1 / 2 : ℝ) * habX τ F (1 / 2) v ^ (1 / 2 : ℝ))) ∧
      ENNReal.ofReal τ⁻¹ * ∫⁻ w, ∑ j, zDerS (avgA t) τ J0 K (habE j) (g j) w ∂sph ≤
        C' * ENNReal.ofReal (((J0 : ℝ) + 1) ^ (1 / 3 : ℝ)) *
          ENNReal.ofReal (τ ^ (-avgRate t)) *
          (UnboundedMagneticStability3D.slobNorm t g0 +
            ∑ j, UnboundedMagneticStability3D.slobNorm t (g j)) := by
  obtain ⟨ha14, ha3, hat⟩ := avgA_bounds ht0
  set a := avgA t
  set c := avgRate t
  have hc2a : c ≤ 2 * a := min_le_left _ _
  have hct' : c ≤ t - (2 - 6 * a) / 3 := min_le_right _ _
  have hct : c ≤ t := hct'.trans (by linarith)
  obtain ⟨C0, hC0, h0⟩ := habZero_any ha14 ha3 ht0.le ht1.le
  choose Cj hCj hj using fun j : Fin 3 => habDPair_avg ha14 ha3 ht0 ht1 (habE j)
  choose Rj hRj hr using fun j : Fin 3 => lintegral_zDerS_rate ha14 ha3 hat ht1.le (habE j)
  refine ⟨C0 + ∑ j, Cj j, ENNReal.add_ne_top.2 ⟨hC0, ENNReal.sum_ne_top.2 fun j _ => hCj j⟩,
    ∑ j, Rj j, ENNReal.sum_ne_top.2 fun j _ => hRj j, ?_⟩
  intro τ hτ8 J0 hJ1 hJ2 K hK1 hK2 g0 g hg0 hg hS0 hSj
  have hτ : 0 < τ := by linarith
  obtain ⟨h03, hD0⟩ := memLp_slobD_of_slobNorm hS0
  have hj3 := fun j => memLp_slobD_of_slobNorm (hSj j)
  have hgm : ∀ j, AEStronglyMeasurable (g j) volume := fun j => (hg j).1
  have hg3 : ∀ j, eLpNorm (g j) 3 volume ≠ ⊤ := fun j => (hj3 j).1.eLpNorm_ne_top
  set M := UnboundedMagneticStability3D.slobNorm t g0 +
    ∑ j, UnboundedMagneticStability3D.slobNorm t (g j)
  set E := ENNReal.ofReal (τ ^ (-c))
  have hE2a : ENNReal.ofReal (τ ^ (-(2 * a))) ≤ E :=
    ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
  have hEt : ENNReal.ofReal (τ ^ (-t)) ≤ E :=
    ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
  have hEt' : ENNReal.ofReal (τ ^ (-(t - (2 - 6 * a) / 3))) ≤ E :=
    ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
  have hS0le : UnboundedMagneticStability3D.slobNorm t g0 ≤ M := le_self_add
  have hSjle : ∀ j, UnboundedMagneticStability3D.slobNorm t (g j) ≤ M := fun j =>
    (Finset.single_le_sum (f := fun j => UnboundedMagneticStability3D.slobNorm t (g j))
      (fun _ _ => zero_le) (Finset.mem_univ j)).trans le_add_self
  have hDj : ∀ j, slobD t (g j) ^ (1 / 3 : ℝ) ≤ M := fun j => le_add_self.trans (hSjle j)
  refine ⟨fun F u v => ?_, ?_⟩
  · set X := habX τ F (1 / 2) u ^ (1 / 2 : ℝ) * habX τ F (1 / 2) v ^ (1 / 2 : ℝ)
    rw [qPair_schwartz g0 hgm hg3 u v]
    calc ‖(∫ x, g0 x * u x * conj (v x)) - ∑ j, dPair (habE j) (g j) u v‖ₑ
        ≤ ‖∫ x, g0 x * u x * conj (v x)‖ₑ + ∑ j, ‖dPair (habE j) (g j) u v‖ₑ :=
          eNorm_sub_le.trans (add_le_add le_rfl (eNorm_sum_le _ _))
      _ ≤ C0 * E * M * X + ∑ j, (Cj j * E * M +
            ENNReal.ofReal τ⁻¹ * zDer a τ J0 K (habE j) (g j) F) * X := by
          refine add_le_add ?_ (Finset.sum_le_sum fun j _ => ?_)
          · calc _ ≤ C0 * ENNReal.ofReal (τ ^ (-(2 * a))) *
                  (eLpNorm g0 3 volume + slobD t g0 ^ (1 / 3 : ℝ)) * X :=
                  h0 hτ8 F hg0 h03 hD0 u v
              _ ≤ C0 * E * M * X := by gcongr; exact hS0le
          · calc _ ≤ (Cj j * ENNReal.ofReal (τ ^ (-t)) * slobD t (g j) ^ (1 / 3 : ℝ) +
                  ENNReal.ofReal τ⁻¹ * zDer a τ J0 K (habE j) (g j) F) * X :=
                  hj j hτ8 hJ1 hJ2 hK1 hK2 F (hg j) (hj3 j).1 (hj3 j).2 u v
              _ ≤ _ := by gcongr; exact hDj j
      _ = _ := by
          simp only [add_mul, Finset.sum_mul, Finset.mul_sum, Finset.sum_add_distrib]
          ring
  · rw [lintegral_finsetSum' _ fun j _ =>
      (measurable_zDerS hτ J0 K (habE j) (hg j)).aemeasurable, Finset.mul_sum, Finset.sum_mul,
      Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    calc ENNReal.ofReal τ⁻¹ * ∫⁻ w, zDerS a τ J0 K (habE j) (g j) w ∂sph
        ≤ Rj j * ENNReal.ofReal (((J0 : ℝ) + 1) ^ (1 / 3 : ℝ)) *
            ENNReal.ofReal (τ ^ (-(t - (2 - 6 * a) / 3))) * slobD t (g j) ^ (1 / 3 : ℝ) :=
          hr j hτ8 hJ1 hK2 (hg j)
      _ ≤ _ := by gcongr; exact hDj j

end MathlibExt.Analysis.Scattering.HabermanAvgInterp3D
