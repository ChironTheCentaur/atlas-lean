/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.KerrKBand3D
public import MathlibExt.Analysis.Scattering.KerrKStatement3D

/-!
# Kerr Maxwell, increasing stability in `k`: the assembly (rung R4 of `kerr-k`)

Outside the band, Lemma S's complex waves are charged by their imaginary parts only (R2):
`Im ζ = (|ξ| + 1) e₁` in the frame, so the size is `e^{√3π(|ξ|+1)}(1 + 3(|ξ| + 1 + k))⁴`
(`lemmaS_im`, `norm_cf_diff_le_im`). With `ε = e^{−8πT}` the low-frequency part is `≤ T⁻⁸` for
`T ≥ T₀` (`numericKk`), with `T₀` independent of `k`.

The main theorem `kerrStabThmKk : KerrStabThmKk` splits on `log(1/δ) ≤ 4κk` (`κ = 40π`):
* `caseA`: the real waves of the band `|ξ| ≤ 4k` only (R3), `ε = δ^{1/5}`, which gives the
  Hölder term `√(gA E) (1+k)²⁶ δ^{2/5}` and the tail `(4k)⁻⁴`;
* `caseB`: Lemma S's complex waves up to `T = log(1/δ)/κ`, `ε = e^{−8πT}`; for `T ≥ T₀` the
  low-frequency part is absorbed into the tail `T⁻⁴`.
Both tails are `≤ (2κ)⁴ (k + log(1/δ))⁻⁴`. The constants are `C₁ = √(gA E) + 1` and
`C₂ = √(1+36M²)(80π)⁴`, with `E` from Lemma P_K (`a, M` only); `T₀` goes into `c₀`.

Limit: the gain in `k` is asymptotic only. At fixed `δ` the bound is smallest near
`k ≍ δ^{-1/75}`, and with these constants it beats the `k = 1` bound only for very small `δ`
(from about `δ = 10⁻³⁰⁰`). The real-wave band is the design of Lu–Salo–Xu (arXiv 2111.13446) for
a scalar power nonlinearity.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Real

namespace MathlibExt.Analysis.Scattering.KerrMaxwellStability3D

open MathlibExt.Analysis.Scattering.QuadGradStability3D
open MathlibExt.Analysis.Scattering.QuadGradForward3D
open MathlibExt.Analysis.Scattering.KerrMaxwellForward3D

/-! ### Imaginary parts in a real frame -/

lemma im_toStd {e : Fin 3 → Fin 3 → ℝ} (z : Fin 3 → ℂ) (i : Fin 3) :
    (toStd e z i).im = ∑ a, (z a).im * e a i := by
  simp [toStd, Fin.sum_univ_three, Complex.mul_im]

lemma sum_im_sq_toStd {e : Fin 3 → Fin 3 → ℝ} (he : IsFrame e) (z : Fin 3 → ℂ) :
    ∑ i, (toStd e z i).im ^ 2 = ∑ a, (z a).im ^ 2 := by
  have h := sum_sq_toStd he (fun a => (((z a).im : ℝ) : ℂ))
  have e1 : ∀ i, toStd e (fun a => (((z a).im : ℝ) : ℂ)) i = (((toStd e z i).im : ℝ) : ℂ) :=
    fun i => by rw [im_toStd]; simp [toStd]
  simp only [e1] at h
  exact_mod_cast h

lemma zIm_le_of_sum_im_sq {ζ : Fin 3 → ℂ} {t : ℝ} (ht : 0 ≤ t)
    (h : ∑ i, (ζ i).im ^ 2 = t ^ 2) : zIm ζ ≤ √3 * t := by
  have h1 := zIm_sq_le ζ
  rw [h] at h1
  have h0 := zIm_nonneg ζ
  have h3 : (√3 * t) ^ 2 = 3 * t ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
  have : 0 ≤ √3 * t := by positivity
  nlinarith

lemma sum_im_sq_zA (r t k : ℝ) : ∑ a, (zA r t k a).im ^ 2 = t ^ 2 := by
  simp [Fin.sum_univ_three, zA]

lemma sum_im_sq_zC (r t k : ℝ) : ∑ a, (zC r t k a).im ^ 2 = t ^ 2 := by
  simp [Fin.sum_univ_three, zC]

lemma im_zB (k : ℝ) (a : Fin 3) : (zB k a).im = 0 := by fin_cases a <;> simp [zB]

/-! ### Lemma S with imaginary parts -/

/-- **Lemma S, with the imaginary parts.** The waves of `lemmaS`: the two complex ones have
`Σ (Im ζᵢ)² = (|ξ| + 1)²`, the two real ones are real. -/
theorem lemmaS_im (k : ℝ) (ξ : R3) : ∃ ζa ζb ζc ζ0 pa pb pc p0 : Fin 3 → ℂ,
    IsMaxData k (planeWave ζa pa) ∧ IsMaxData k (planeWave ζb pb) ∧
    IsMaxData k (planeWave ζc pc) ∧ IsMaxData k (planeWave ζ0 p0) ∧
    nsq pa = 1 ∧ nsq pb = 1 ∧ nsq pc = 1 ∧ nsq p0 = 1 ∧
    nsq ζa = 2 * (QuadGradForward3D.eNorm ξ + 1) ^ 2 + k ^ 2 ∧ nsq ζb = k ^ 2 ∧
    nsq ζc = 2 * (QuadGradForward3D.eNorm ξ + 1) ^ 2 + k ^ 2 ∧ nsq ζ0 = k ^ 2 ∧
    ∑ i, (ζa i).im ^ 2 = (QuadGradForward3D.eNorm ξ + 1) ^ 2 ∧
    ∑ i, (ζc i).im ^ 2 = (QuadGradForward3D.eNorm ξ + 1) ^ 2 ∧
    (∀ i, (ζb i).im = 0) ∧ (∀ i, (ζ0 i).im = 0) ∧
    ∀ q : R3 → ℝ,
      ‖∫ x in cubeQ, (q x : ℂ) * Complex.exp (-(Complex.I * ∑ i, (ξ i : ℂ) * (x i : ℂ)))‖ ≤
      7 / 6 * ‖IK q (planeWave ζa pa) (planeWave ζb pb) (planeWave ζc pc) (planeWave ζ0 p0)‖ := by
  obtain ⟨e, he, hξ⟩ := exists_frame' ξ
  set r := QuadGradForward3D.eNorm ξ
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  set t := r + 1
  have hrt : r ≤ t := by simp [t]
  have ht : 0 < t := by positivity
  have hS : symK (toStd e (pA r t k)) (toStd e pB) (toStd e (pA r t k)) (toStd e pB) =
      ((2 * bK r t k ^ 2 / (bK r t k ^ 2 + t ^ 2) : ℝ) : ℂ) := by
    rw [symK_toStd he, symK_design hr hrt ht]
  have hS67 :
      6 / 7 ≤ ‖symK (toStd e (pA r t k)) (toStd e pB) (toStd e (pA r t k)) (toStd e pB)‖ := by
    rw [hS, Complex.norm_real, Real.norm_eq_abs]
    exact (six_sevenths_le hr hrt ht).trans (le_abs_self _)
  have hf : ∀ i, freqK (toStd e (zA r t k)) (toStd e (zB k)) (toStd e (zC r t k)) (toStd e (zB k)) i
      = ((-ξ i : ℝ) : ℂ) := fun i => by
    rw [freqK_toStd, freqK_design, hξ i]
    simp [toStd, Fin.sum_univ_three]
  refine ⟨toStd e (zA r t k), toStd e (zB k), toStd e (zC r t k), toStd e (zB k),
    toStd e (pA r t k), toStd e pB, toStd e (pA r t k), toStd e pB,
    isMaxData_planeWave (by rw [sum_sq_toStd he, zA_sq hr hrt]) (by rw [sum_mul_toStd he, pA_zA]),
    isMaxData_planeWave (by rw [sum_sq_toStd he, zB_sq]) (by rw [sum_mul_toStd he, pB_zB]),
    isMaxData_planeWave (by rw [sum_sq_toStd he, zC_sq hr hrt]) (by rw [sum_mul_toStd he, pA_zC]),
    isMaxData_planeWave (by rw [sum_sq_toStd he, zB_sq]) (by rw [sum_mul_toStd he, pB_zB]),
    by rw [nsq_toStd he, nsq_pA hr hrt ht], by rw [nsq_toStd he, nsq_pB],
    by rw [nsq_toStd he, nsq_pA hr hrt ht], by rw [nsq_toStd he, nsq_pB],
    by rw [nsq_toStd he, nsq_zA hr hrt], by rw [nsq_toStd he, nsq_zB],
    by rw [nsq_toStd he, nsq_zC hr hrt], by rw [nsq_toStd he, nsq_zB],
    by rw [sum_im_sq_toStd he, sum_im_sq_zA], by rw [sum_im_sq_toStd he, sum_im_sq_zC],
    im_toStd_of_im (im_zB k), im_toStd_of_im (im_zB k), fun q => ?_⟩
  rw [IK_planeWave_real q hf, norm_mul]
  have hpos : 0 < ‖symK (toStd e (pA r t k)) (toStd e pB) (toStd e (pA r t k)) (toStd e pB)‖ :=
    lt_of_lt_of_le (by norm_num) hS67
  set F := ‖∫ x in cubeQ, (q x : ℂ) * Complex.exp (-(Complex.I * ∑ i, (ξ i : ℂ) * (x i : ℂ)))‖
  have hF : 0 ≤ F := norm_nonneg _
  nlinarith

/-! ### One Fourier coefficient outside the band -/

/-- Size of a complex wave of Lemma S, charged by `Im ζ` only. -/
lemma c4LeV_planeWave_imS {ζ p : Fin 3 → ℂ} {t k : ℝ} (ht : 0 ≤ t) (hk : 0 ≤ k)
    (hp : nsq p = 1) (hζ : nsq ζ = 2 * t ^ 2 + k ^ 2) (hi : ∑ i, (ζ i).im ^ 2 = t ^ 2) :
    C4LeV (planeWave ζ p) (Real.exp (π * (√3 * t)) * (1 + 3 * (t + k)) ^ 4) := by
  refine c4LeV_mono (c4LeV_planeWave_im ζ p) ?_
  have hz := zN_le_of_nsq ht hk hζ.le
  have hz0 := zN_nonneg ζ
  have hI := zIm_le_of_sum_im_sq ht hi
  unfold sizeKI
  calc ‖p‖ * Real.exp (π * zIm ζ) * (1 + zN ζ) ^ 4
      ≤ 1 * Real.exp (π * (√3 * t)) * (1 + 3 * (t + k)) ^ 4 := by
        gcongr
        exact norm_le_one_of_nsq hp
    _ = _ := by ring

/-- **One Fourier coefficient of `d = q − q′` below `T`**, through Lemma S with sizes charged by
`Im ζ` only: the complex waves have size `≤ m` once `e^{√3π(T+1)}(1 + 3(T + 1 + k))⁴ ≤ m`, the
real ones `≤ B` once `(1 + 2k)⁴ ≤ B`. -/
lemma norm_cf_diff_le_im {a k T m B W : ℝ} (ha : 0 < a) (hk0 : 0 ≤ k)
    {q q' : R3 → ℝ} (hq : Continuous q) (hq' : Continuous q')
    (hds : tsupport (fun x => q x - q' x) ⊆ cubeK a)
    (hm : Real.exp (π * (√3 * (T + 1))) * (1 + 3 * ((T + 1) + k)) ^ 4 ≤ m)
    (hB : (1 + 2 * k) ^ 4 ≤ B) (hBm : B ≤ m)
    (hI : ∀ Ea Eb Ec E0 : VF, IsMaxData k Ea → IsMaxData k Eb → IsMaxData k Ec →
      IsMaxData k E0 → C4LeV Ea m → C4LeV Eb m → C4LeV Ec m → C4LeV E0 B →
      ‖IK q Ea Eb Ec E0 - IK q' Ea Eb Ec E0‖ ≤ W)
    (kk : Z3) (hkk : kn kk < T) :
    ‖cf (fun x => q x - q' x) kk‖ ≤ ((2 * π) ^ 3)⁻¹ * (7 / 6) * W := by
  obtain ⟨ζa, ζb, ζc, ζ0, pa, pb, pc, p0, hEa, hEb, hEc, hE0, hpa, hpb, hpc, hp0, hza,
    hzb, hzc, hz0, hia, hic, hib, hi0, hS⟩ := lemmaS_im k (zR kk)
  have hr0 : 0 ≤ QuadGradForward3D.eNorm (zR kk) := Real.sqrt_nonneg _
  have hr : QuadGradForward3D.eNorm (zR kk) ≤ T := by rw [eNorm_zR]; exact hkk.le
  set t := QuadGradForward3D.eNorm (zR kk) + 1 with htdef
  have ht0 : 0 ≤ t := by linarith
  have htT : t ≤ T + 1 := by linarith
  have hgrow : Real.exp (π * (√3 * t)) * (1 + 3 * (t + k)) ^ 4 ≤ m := by
    refine le_trans ?_ hm
    have h3 : 0 ≤ √3 := Real.sqrt_nonneg _
    gcongr
  have ca : C4LeV (planeWave ζa pa) m := c4LeV_mono (c4LeV_planeWave_imS ht0 hk0 hpa hza hia) hgrow
  have cc : C4LeV (planeWave ζc pc) m := c4LeV_mono (c4LeV_planeWave_imS ht0 hk0 hpc hzc hic) hgrow
  have cb : C4LeV (planeWave ζb pb) m := c4LeV_mono (c4LeV_planeWave_real hk0 hib
    (norm_le_one_of_nsq hpb) hzb.le) (hB.trans hBm)
  have c0 : C4LeV (planeWave ζ0 p0) B := c4LeV_mono (c4LeV_planeWave_real hk0 hi0
    (norm_le_one_of_nsq hp0) hz0.le) hB
  have hW := hI _ _ _ _ hEa hEb hEc hE0 ca cb cc c0
  have hlin := IK_sub hq hq' hEa.1.continuous hEb.1.continuous hEc.1.continuous
    hE0.1.continuous
  have h76 := hS (fun x => q x - q' x)
  rw [hlin] at h76
  have hn : ‖(1 / (2 * π) ^ 3 : ℂ)‖ = ((2 * π) ^ 3)⁻¹ := by
    rw [norm_div, norm_one, norm_pow, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, one_div]
  rw [cf_eq_int ha hds, norm_mul, hn, mul_assoc]
  gcongr
  exact h76.trans (by gcongr)

/-! ### Numerics outside the band (`κ = 40π`, `ε = e^{−8πT}`) -/

/-- **Numerics, `k`-free.** With `ε = e^{−8πT}`, `m = A(1+T)⁴e^{√3πT}` and `B = (1+T)⁴`: for `T`
large the low-frequency part is `≤ T⁻⁸` and `3εm ≤ ρ`. `T₀` depends on `E, A, ρ` only. -/
lemma numericKk {E A ρ : ℝ} (hE : 0 ≤ E) (hA : 0 ≤ A) (hρ : 0 < ρ) :
    ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ T, T₀ ≤ T →
      (2 * π) ^ 3 * (2 * T + 3) ^ 3 * (((2 * π) ^ 3)⁻¹ * (7 / 6) *
        (Real.exp (-(8 * π * T)) ^ 2 * E *
          (1 + (3 * (A * (1 + T) ^ 4 * Real.exp (√3 * π * T))) ^ 5) * (1 + T) ^ 4)) ^ 2
          ≤ 1 / T ^ 8 ∧
      3 * Real.exp (-(8 * π * T)) * (A * (1 + T) ^ 4 * Real.exp (√3 * π * T)) ≤ ρ := by
  set K := 1 + (3 * A) ^ 5 with hK
  have hK0 : 0 ≤ K := by positivity
  set c := ((2 * π) ^ 3)⁻¹ * (7 / 6) * E * K with hc
  have hc0 : 0 ≤ c := by positivity
  obtain ⟨T₁, hT₁, h₁⟩ := exists_T0 ((2 * π) ^ 3 * c ^ 2 * 27) 59
  obtain ⟨T₂, -, h₂⟩ := exists_T0 (3 * A / ρ) 4
  refine ⟨max T₁ T₂, hT₁.trans (le_max_left _ _), fun T hT => ?_⟩
  have hT0 : 1 ≤ T := hT₁.trans ((le_max_left _ _).trans hT)
  have hTpos : 0 < T := by linarith
  have hpi := Real.pi_gt_three
  have hs3 : √3 ≤ 2 := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hs30 : 0 ≤ √3 := Real.sqrt_nonneg _
  set P := 1 + T with hP
  have hP1 : 1 ≤ P := by linarith
  set X := Real.exp (√3 * π * T) with hX
  set ε := Real.exp (-(8 * π * T)) with hε
  have hX1 : 1 ≤ X := Real.one_le_exp (by positivity)
  have hε0 : 0 ≤ ε := (Real.exp_pos _).le
  have h3T : √3 * π * T ≤ 2 * π * T := by
    have := mul_nonneg Real.pi_pos.le hTpos.le
    nlinarith
  have h6T : T ≤ 6 * π * T := by nlinarith
  have hεX : ε * X ≤ Real.exp (-T) := by
    rw [hε, hX, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  constructor
  · have hm5 : 1 + (3 * (A * P ^ 4 * X)) ^ 5 ≤ K * (P ^ 20 * X ^ 5) := by
      have h1 : 1 ≤ P ^ 20 * X ^ 5 :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ hP1) (one_le_pow₀ hX1)
      have e : (3 * (A * P ^ 4 * X)) ^ 5 = (3 * A) ^ 5 * (P ^ 20 * X ^ 5) := by ring
      have h3 : 0 ≤ (3 * A) ^ 5 := by positivity
      rw [e, hK]; nlinarith
    have hεX5 : ε ^ 2 * X ^ 5 ≤ Real.exp (-T) := by
      have : ε ^ 2 * X ^ 5 = Real.exp (-(16 * π * T) + 5 * (√3 * π * T)) := by
        rw [hε, hX, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
        congr 1; push_cast; ring
      rw [this]; exact Real.exp_le_exp.mpr (by linarith)
    have hin0 : 0 ≤ ((2 * π) ^ 3)⁻¹ * (7 / 6) *
        (ε ^ 2 * E * (1 + (3 * (A * P ^ 4 * X)) ^ 5) * P ^ 4) := by positivity
    have hin : ((2 * π) ^ 3)⁻¹ * (7 / 6) * (ε ^ 2 * E * (1 + (3 * (A * P ^ 4 * X)) ^ 5) * P ^ 4)
        ≤ c * P ^ 24 * Real.exp (-T) := by
      calc _ ≤ ((2 * π) ^ 3)⁻¹ * (7 / 6) * (ε ^ 2 * E * (K * (P ^ 20 * X ^ 5)) * P ^ 4) := by
            gcongr
        _ = c * P ^ 24 * (ε ^ 2 * X ^ 5) := by rw [hc]; ring
        _ ≤ c * P ^ 24 * Real.exp (-T) := by gcongr
    have hsq := pow_le_pow_left₀ hin0 hin 2
    have hpoly : (2 * T + 3) ^ 3 * T ^ 8 ≤ 27 * P ^ 11 := by
      have h1 : 2 * T + 3 ≤ 3 * P := by linarith
      have h2 : T ≤ P := by linarith
      calc (2 * T + 3) ^ 3 * T ^ 8 ≤ (3 * P) ^ 3 * P ^ 8 := by gcongr
        _ = 27 * P ^ 11 := by ring
    have hee : Real.exp (-T) ^ 2 ≤ Real.exp (-T) := by
      rw [sq]
      exact mul_le_of_le_one_left (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by linarith))
    have hmain := h₁ T ((le_max_left _ _).trans hT)
    rw [le_div_iff₀ (by positivity)]
    calc (2 * π) ^ 3 * (2 * T + 3) ^ 3 * (((2 * π) ^ 3)⁻¹ * (7 / 6) *
          (ε ^ 2 * E * (1 + (3 * (A * P ^ 4 * X)) ^ 5) * P ^ 4)) ^ 2 * T ^ 8
        ≤ (2 * π) ^ 3 * (2 * T + 3) ^ 3 * (c * P ^ 24 * Real.exp (-T)) ^ 2 * T ^ 8 := by
          gcongr
      _ = (2 * π) ^ 3 * c ^ 2 * ((2 * T + 3) ^ 3 * T ^ 8) * P ^ 48 * Real.exp (-T) ^ 2 := by
          ring
      _ ≤ (2 * π) ^ 3 * c ^ 2 * (27 * P ^ 11) * P ^ 48 * Real.exp (-T) := by gcongr
      _ = (2 * π) ^ 3 * c ^ 2 * 27 * P ^ 59 * Real.exp (-T) := by ring
      _ ≤ 1 := hmain
  · have hmain := h₂ T ((le_max_right _ _).trans hT)
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_one hρ] at hmain
    calc 3 * ε * (A * P ^ 4 * X) = 3 * A * P ^ 4 * (ε * X) := by ring
      _ ≤ 3 * A * P ^ 4 * Real.exp (-T) := by gcongr
      _ ≤ ρ := hmain

/-! ### The Parseval step, shared by both cases -/

/-- From a bound `Bc` on every Fourier coefficient below `T`:
`∫_Q d² ≤ (2π)³(2T + 3)³ Bc² + 36M²/T⁸`. -/
lemma int_sq_le_of_cf {a M T Bc : ℝ} (ha : 0 < a) {q q' : R3 → ℝ} (hq : KClass a M q)
    (hq' : KClass a M q') (hT0 : 0 < T)
    (hcf : ∀ kk : Z3, kn kk < T → ‖cf (fun x => q x - q' x) kk‖ ≤ Bc) :
    ∫ x in cubeQ, (q x - q' x) ^ 2 ≤
      (2 * π) ^ 3 * (2 * T + 3) ^ 3 * Bc ^ 2 + 36 * M ^ 2 / T ^ 8 := by
  obtain ⟨hd4, hds, hd36⟩ := kClass_diff ha hq hq'
  have hP8 := parseval_split8 ha hd4 hds hT0 hcf
  simp only [← Finset.mul_sum] at hP8
  have hπ3 : 0 < (2 * π) ^ 3 := by have := Real.pi_pos; positivity
  have hceil : (2 * (⌈T⌉₊ : ℝ) + 1) ^ 3 ≤ (2 * T + 3) ^ 3 := by
    have := Nat.ceil_lt_add_one hT0.le
    exact pow_le_pow_left₀ (by positivity) (by linarith only [this]) 3
  have hT8 : 0 < T ^ 8 := by positivity
  have hP2 : ((2 * π) ^ 3)⁻¹ * ∫ x, (q x - q' x) ^ 2 ≤
      (2 * T + 3) ^ 3 * Bc ^ 2 + (T ^ 8)⁻¹ * (((2 * π) ^ 3)⁻¹ * (36 * M ^ 2)) := by
    refine hP8.trans (add_le_add (by gcongr) ?_)
    gcongr
  have hmul := mul_le_mul_of_nonneg_left hP2 hπ3.le
  rw [← mul_assoc, mul_inv_cancel₀ hπ3.ne', one_mul] at hmul
  have hQ : ∫ x in cubeQ, (q x - q' x) ^ 2 = ∫ x, (q x - q' x) ^ 2 := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    have : (fun x => q x - q' x) x = 0 :=
      image_eq_zero_of_notMem_tsupport (f := fun x => q x - q' x)
        fun h => hx (cubeK_subset_cubeQ ha (hds h))
    simp only at this
    rw [this]; ring
  rw [hQ]
  calc ∫ x, (q x - q' x) ^ 2 ≤ (2 * π) ^ 3 * ((2 * T + 3) ^ 3 * Bc ^ 2 +
        (T ^ 8)⁻¹ * (((2 * π) ^ 3)⁻¹ * (36 * M ^ 2))) := hmul
    _ = (2 * π) ^ 3 * (2 * T + 3) ^ 3 * Bc ^ 2 + 36 * M ^ 2 / T ^ 8 := by field_simp

/-- `δ^{1/5}` to the fifth is `δ`. -/
lemma rpow_fifth_pow {δ : ℝ} (hδ : 0 ≤ δ) : (δ ^ (1 / 5 : ℝ)) ^ 5 = δ := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hδ]; norm_num

lemma rpow_fifth_sq {δ : ℝ} (hδ : 0 ≤ δ) : (δ ^ (1 / 5 : ℝ)) ^ 2 = δ ^ (2 / 5 : ℝ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hδ]; norm_num

lemma rpow_neg_four {x : ℝ} (hx : 0 < x) : x ^ (-4 : ℝ) = 1 / x ^ 4 := by
  rw [Real.rpow_neg hx.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    inv_eq_one_div]

/-! ### Case A: `log(1/δ) ≤ 4κk`, real waves only, `T = 4k` -/

/-- The polynomial bound of the band: `(2π)³(8k+3)³((2π)⁻³·½·ε²E(1+(3m)⁵)m)² ≤ G (1+k)⁵² ε⁴` for
`m = (1+2k)⁴`, with `G = gA E` depending on `E` only. -/
def gA (E : ℝ) : ℝ := (2 * π) ^ 3 * 512 * (((2 * π) ^ 3)⁻¹ * (1 / 2) * E * 244 * 2 ^ 24) ^ 2

lemma gA_nonneg (E : ℝ) : 0 ≤ gA E := by unfold gA; have := Real.pi_pos; positivity

lemma caseA_poly {E k ε : ℝ} (hE : 0 ≤ E) (hk : 0 ≤ k) :
    (2 * π) ^ 3 * (2 * (4 * k) + 3) ^ 3 *
        (((2 * π) ^ 3)⁻¹ * (1 / 2) * (ε ^ 2 * E * (1 + (3 * (1 + 2 * k) ^ 4) ^ 5) *
          (1 + 2 * k) ^ 4)) ^ 2 ≤ gA E * ((1 + k) ^ 26 * ε ^ 2) ^ 2 := by
  have hpi := Real.pi_pos
  set m := (1 + 2 * k) ^ 4 with hm
  have hm1 : 1 ≤ m := one_le_pow₀ (by linarith)
  have h5 : 1 + (3 * m) ^ 5 ≤ 244 * m ^ 5 := by
    have : 1 ≤ m ^ 5 := one_le_pow₀ hm1
    nlinarith
  have hm6 : m ^ 6 ≤ 2 ^ 24 * (1 + k) ^ 24 := by
    rw [hm, ← pow_mul]
    calc (1 + 2 * k) ^ (4 * 6) ≤ (2 * (1 + k)) ^ 24 := by gcongr; linarith
      _ = 2 ^ 24 * (1 + k) ^ 24 := by ring
  have hW : ε ^ 2 * E * (1 + (3 * m) ^ 5) * m ≤ ε ^ 2 * E * 244 * 2 ^ 24 * (1 + k) ^ 24 := by
    calc ε ^ 2 * E * (1 + (3 * m) ^ 5) * m ≤ ε ^ 2 * E * (244 * m ^ 5) * m := by gcongr
      _ = ε ^ 2 * E * 244 * m ^ 6 := by ring
      _ ≤ ε ^ 2 * E * 244 * (2 ^ 24 * (1 + k) ^ 24) := by gcongr
      _ = _ := by ring
  have h8 : 2 * (4 * k) + 3 ≤ 8 * (1 + k) := by linarith
  have hk1 : 1 ≤ 1 + k := by linarith
  have hk51 : (1 + k) ^ 3 * ((1 + k) ^ 24) ^ 2 ≤ ((1 + k) ^ 26) ^ 2 := by
    rw [← pow_mul, ← pow_add, ← pow_mul]; exact pow_le_pow_right₀ hk1 (by norm_num)
  have hW0 : 0 ≤ ε ^ 2 * E * (1 + (3 * m) ^ 5) * m := by positivity
  unfold gA
  calc (2 * π) ^ 3 * (2 * (4 * k) + 3) ^ 3 *
        (((2 * π) ^ 3)⁻¹ * (1 / 2) * (ε ^ 2 * E * (1 + (3 * m) ^ 5) * m)) ^ 2
      ≤ (2 * π) ^ 3 * (8 * (1 + k)) ^ 3 *
        (((2 * π) ^ 3)⁻¹ * (1 / 2) * (ε ^ 2 * E * 244 * 2 ^ 24 * (1 + k) ^ 24)) ^ 2 := by
        gcongr
    _ = ((2 * π) ^ 3 * 512 * (((2 * π) ^ 3)⁻¹ * (1 / 2) * E * 244 * 2 ^ 24) ^ 2) *
        ((1 + k) ^ 3 * ((1 + k) ^ 24) ^ 2) * (ε ^ 2) ^ 2 := by ring
    _ ≤ ((2 * π) ^ 3 * 512 * (((2 * π) ^ 3)⁻¹ * (1 / 2) * E * 244 * 2 ^ 24) ^ 2) *
        ((1 + k) ^ 26) ^ 2 * (ε ^ 2) ^ 2 := by gcongr
    _ = _ := by ring

/-- `√I ≤ X + Y` from `I ≤ X² + Y²`. -/
lemma sqrt_le_add_of_le {I X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (h : I ≤ X ^ 2 + Y ^ 2) :
    √I ≤ X + Y := by
  have : X ^ 2 + Y ^ 2 ≤ (X + Y) ^ 2 := by nlinarith [mul_nonneg hX hY]
  calc √I ≤ √((X + Y) ^ 2) := Real.sqrt_le_sqrt (h.trans this)
    _ = X + Y := Real.sqrt_sq (by positivity)

/-- `1/T⁴ ≤ (2κ)⁴ (k+L)⁻⁴` from `k + L ≤ 2κT`. -/
lemma inv_pow_four_le {T κ s : ℝ} (hT : 0 < T) (hκ : 0 < κ) (hs : 0 < s) (h : s ≤ 2 * κ * T)
    (c : ℝ) (hc : 0 ≤ c) : c / T ^ 4 ≤ c * (2 * κ) ^ 4 * s ^ (-4 : ℝ) := by
  rw [rpow_neg_four hs]
  have h2 : s ^ 4 ≤ (2 * κ) ^ 4 * T ^ 4 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hs.le h 4
  rw [div_le_iff₀ (by positivity)]
  calc c = c * (2 * κ) ^ 4 * (1 / s ^ 4) * (s ^ 4 / (2 * κ) ^ 4) := by field_simp
    _ ≤ c * (2 * κ) ^ 4 * (1 / s ^ 4) * T ^ 4 := by
      gcongr; rw [div_le_iff₀ (by positivity)]; linarith

/-- Lemma P_K at one `(k, q, q′, δ)`, the form both cases consume. -/
def PKAt (k ρ₀ ρ₁ E δ : ℝ) (q q' : R3 → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ^ 5 = δ →
    ∀ Ea Eb Ec E0 : VF, IsMaxData k Ea → IsMaxData k Eb → IsMaxData k Ec → IsMaxData k E0 →
    ∀ m B : ℝ, C4LeV Ea m → C4LeV Eb m → C4LeV Ec m → C4LeV E0 B →
      3 * ε * m ≤ ρ₀ → 3 * ε * m ≤ ρ₁ →
      ‖IK q Ea Eb Ec E0 - IK q' Ea Eb Ec E0‖ ≤ ε ^ 2 * E * (1 + (3 * m) ^ 5) * B

/-- **Case A** (`log(1/δ) ≤ 4κk`): real waves only, `T = 4k`, `ε = δ^{1/5}`. -/
lemma caseA {a M k ρ₀ ρ₁ E δ κ : ℝ} (ha : 0 < a) {q q' : R3 → ℝ} (hq : KClass a M q)
    (hq' : KClass a M q') (hk : 0 < k) (hE : 0 ≤ E) (hκ : 1 ≤ κ) (hPK : PKAt k ρ₀ ρ₁ E δ q q')
    (hδ : 0 < δ) (hamp : δ * (1 + k) ^ 20 ≤ (min ρ₀ ρ₁ / 48) ^ 5)
    (hL : 0 < Real.log (1 / δ)) (hcase : Real.log (1 / δ) ≤ 4 * κ * k) :
    √(∫ x in cubeQ, (q x - q' x) ^ 2) ≤ √(gA E) * (1 + k) ^ 26 * δ ^ (2 / 5 : ℝ) +
      √(1 + 36 * M ^ 2) * (2 * κ) ^ 4 * (k + Real.log (1 / δ)) ^ (-4 : ℝ) := by
  have hk0 := hk.le
  have hpi := Real.pi_pos
  set ε := δ ^ (1 / 5 : ℝ) with hεdef
  have hε0 : 0 < ε := Real.rpow_pos_of_pos hδ _
  have hε5 : ε ^ 5 = δ := rpow_fifth_pow hδ.le
  set m := (1 + 2 * k) ^ 4 with hmdef
  have hρs : 0 < min ρ₀ ρ₁ ∨ min ρ₀ ρ₁ ≤ 0 := lt_or_ge 0 _
  have hamp' : 3 * ε * m ≤ min ρ₀ ρ₁ := by
    have h1 : (ε * (1 + k) ^ 4) ^ 5 ≤ (min ρ₀ ρ₁ / 48) ^ 5 := by
      calc (ε * (1 + k) ^ 4) ^ 5 = ε ^ 5 * (1 + k) ^ 20 := by ring
        _ = δ * (1 + k) ^ 20 := by rw [hε5]
        _ ≤ _ := hamp
    have h48 : 0 ≤ min ρ₀ ρ₁ / 48 := by
      rcases hρs with h | h
      · positivity
      · exfalso
        have : 0 < (ε * (1 + k) ^ 4) ^ 5 := by positivity
        have h0 : (min ρ₀ ρ₁ / 48) ^ 5 ≤ 0 := by
          have : min ρ₀ ρ₁ / 48 ≤ 0 := by linarith
          exact Odd.pow_nonpos (by decide) this
        linarith
    have h2 : ε * (1 + k) ^ 4 ≤ min ρ₀ ρ₁ / 48 :=
      (pow_le_pow_iff_left₀ (by positivity) h48 (by norm_num)).mp h1
    have h3 : m ≤ 16 * (1 + k) ^ 4 := by
      rw [hmdef]
      calc (1 + 2 * k) ^ 4 ≤ (2 * (1 + k)) ^ 4 := by gcongr; linarith
        _ = 16 * (1 + k) ^ 4 := by ring
    calc 3 * ε * m ≤ 3 * ε * (16 * (1 + k) ^ 4) := by gcongr
      _ = 48 * (ε * (1 + k) ^ 4) := by ring
      _ ≤ 48 * (min ρ₀ ρ₁ / 48) := by gcongr
      _ = min ρ₀ ρ₁ := by ring
  have hT0 : 0 < 4 * k := by positivity
  have hcf : ∀ kk : Z3, kn kk < 4 * k → ‖cf (fun x => q x - q' x) kk‖ ≤
      ((2 * π) ^ 3)⁻¹ * (1 / 2) * (ε ^ 2 * E * (1 + (3 * m) ^ 5) * m) := fun kk hkk =>
    norm_cf_diff_le_band ha hk0 hq.1.continuous hq'.1.continuous (kClass_diff ha hq hq').2.1
      (fun Ea Eb Ec E0 hEa hEb hEc hE0 ca cb cc c0 =>
        hPK ε hε0 hε5 Ea Eb Ec E0 hEa hEb hEc hE0 m m ca cb cc c0
          (hamp'.trans (min_le_left _ _)) (hamp'.trans (min_le_right _ _))) kk hkk.le
  have hI := int_sq_le_of_cf ha hq hq' hT0 hcf
  have hpoly : (2 * π) ^ 3 * (2 * (4 * k) + 3) ^ 3 *
      (((2 * π) ^ 3)⁻¹ * (1 / 2) * (ε ^ 2 * E * (1 + (3 * m) ^ 5) * m)) ^ 2 ≤
      gA E * ((1 + k) ^ 26 * ε ^ 2) ^ 2 := caseA_poly hE hk0
  have hG0 := gA_nonneg E
  have hX0 : 0 ≤ √(gA E) * ((1 + k) ^ 26 * ε ^ 2) := by positivity
  have hY0 : 0 ≤ √(1 + 36 * M ^ 2) / (4 * k) ^ 4 := by positivity
  have hX2 : (√(gA E) * ((1 + k) ^ 26 * ε ^ 2)) ^ 2 = gA E * ((1 + k) ^ 26 * ε ^ 2) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hG0]
  have hY2 : 36 * M ^ 2 / (4 * k) ^ 8 ≤ (√(1 + 36 * M ^ 2) / (4 * k) ^ 4) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by positivity), ← pow_mul]
    gcongr; linarith
  have hsum : ∫ x in cubeQ, (q x - q' x) ^ 2 ≤
      (√(gA E) * ((1 + k) ^ 26 * ε ^ 2)) ^ 2 + (√(1 + 36 * M ^ 2) / (4 * k) ^ 4) ^ 2 := by
    rw [hX2]; exact hI.trans (add_le_add hpoly hY2)
  refine (sqrt_le_add_of_le hX0 hY0 hsum).trans (add_le_add (le_of_eq ?_) ?_)
  · rw [hεdef, rpow_fifth_sq hδ.le]; ring
  · refine inv_pow_four_le hT0 (by linarith) (by linarith) ?_ _ (Real.sqrt_nonneg _)
    have h1 : k ≤ 4 * κ * k := by
      have := mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ 4 * κ) hk0
      linarith
    linarith

/-! ### Case B: `log(1/δ) > 4κk`, Lemma S, `T = log(1/δ)/κ` with `κ = 40π` -/

/-- The size constant of Case B, `A = 4⁴ e^{√3π}`: absolute. -/
def aB : ℝ := (4 : ℝ) ^ 4 * Real.exp (√3 * π)

lemma one_le_aB : 1 ≤ aB := by
  unfold aB
  have : 1 ≤ Real.exp (√3 * π) := Real.one_le_exp (by have := Real.pi_pos; positivity)
  nlinarith

/-- **Case B** (`log(1/δ) > 4κk`, `κ = 40π`): the complex waves of Lemma S, `T = log(1/δ)/κ`,
`ε = e^{−8πT}`; everything is absorbed into the log term once `T ≥ T₀`. -/
lemma caseB {a M k ρ₀ ρ₁ E δ T₀ : ℝ} (ha : 0 < a) {q q' : R3 → ℝ} (hq : KClass a M q)
    (hq' : KClass a M q') (hk : 0 < k) (hPK : PKAt k ρ₀ ρ₁ E δ q q') (hδ : 0 < δ)
    (hT₀1 : 1 ≤ T₀)
    (hT₀ : ∀ T, T₀ ≤ T →
      (2 * π) ^ 3 * (2 * T + 3) ^ 3 * (((2 * π) ^ 3)⁻¹ * (7 / 6) *
        (Real.exp (-(8 * π * T)) ^ 2 * E *
          (1 + (3 * (aB * (1 + T) ^ 4 * Real.exp (√3 * π * T))) ^ 5) * (1 + T) ^ 4)) ^ 2
          ≤ 1 / T ^ 8 ∧
      3 * Real.exp (-(8 * π * T)) * (aB * (1 + T) ^ 4 * Real.exp (√3 * π * T)) ≤ min ρ₀ ρ₁)
    (hδT : δ ≤ Real.exp (-(40 * π * T₀)))
    (hcase : 4 * (40 * π) * k < Real.log (1 / δ)) :
    √(∫ x in cubeQ, (q x - q' x) ^ 2) ≤
      √(1 + 36 * M ^ 2) * (2 * (40 * π)) ^ 4 * (k + Real.log (1 / δ)) ^ (-4 : ℝ) := by
  have hk0 := hk.le
  have hpi := Real.pi_pos
  have hκ0 : 0 < 40 * π := by positivity
  set L := Real.log (1 / δ) with hL
  set T := L / (40 * π) with hTdef
  have hκT : 40 * π * T = L := by rw [hTdef]; field_simp
  have hT4k : 4 * k < T := by rw [hTdef, lt_div_iff₀ hκ0]; linarith
  have hlog : 40 * π * T₀ ≤ L := by
    rw [hL, one_div, Real.log_inv, le_neg]
    calc Real.log δ ≤ Real.log (Real.exp (-(40 * π * T₀))) := Real.log_le_log hδ hδT
      _ = -(40 * π * T₀) := Real.log_exp _
  have hTT₀ : T₀ ≤ T := by rw [hTdef, le_div_iff₀ hκ0]; linarith
  have hT1 : 1 ≤ T := hT₀1.trans hTT₀
  have hT0 : 0 < T := by linarith
  obtain ⟨hnum, hsm⟩ := hT₀ T hTT₀
  set ε := Real.exp (-(8 * π * T)) with hεdef
  have hε0 : 0 < ε := Real.exp_pos _
  have hε5 : ε ^ 5 = δ := by
    rw [hεdef, ← Real.exp_nat_mul]
    have : ((5 : ℕ) : ℝ) * -(8 * π * T) = -L := by rw [← hκT]; push_cast; ring
    rw [this, hL, Real.exp_neg, Real.exp_log (by positivity)]; simp
  set m := aB * (1 + T) ^ 4 * Real.exp (√3 * π * T) with hmdef
  have hm : Real.exp (π * (√3 * (T + 1))) * (1 + 3 * ((T + 1) + k)) ^ 4 ≤ m := by
    have e : Real.exp (π * (√3 * (T + 1))) = Real.exp (√3 * π) * Real.exp (√3 * π * T) := by
      rw [← Real.exp_add]; congr 1; ring
    have h1 : 1 + 3 * ((T + 1) + k) ≤ 4 * (1 + T) := by linarith
    rw [e, hmdef, aB]
    calc Real.exp (√3 * π) * Real.exp (√3 * π * T) * (1 + 3 * ((T + 1) + k)) ^ 4
        ≤ Real.exp (√3 * π) * Real.exp (√3 * π * T) * (4 * (1 + T)) ^ 4 := by gcongr
      _ = _ := by ring
  have hB : (1 + 2 * k) ^ 4 ≤ (1 + T) ^ 4 := by gcongr; linarith
  have hBm : (1 + T) ^ 4 ≤ m := by
    have h1 : 1 ≤ Real.exp (√3 * π * T) := Real.one_le_exp (by positivity)
    have hB0 : 0 ≤ (1 + T) ^ 4 := by positivity
    have hA := one_le_aB
    rw [hmdef]
    calc (1 + T) ^ 4 = 1 * (1 + T) ^ 4 * 1 := by ring
      _ ≤ aB * (1 + T) ^ 4 * Real.exp (√3 * π * T) := by gcongr
  have hcf : ∀ kk : Z3, kn kk < T → ‖cf (fun x => q x - q' x) kk‖ ≤
      ((2 * π) ^ 3)⁻¹ * (7 / 6) * (ε ^ 2 * E * (1 + (3 * m) ^ 5) * (1 + T) ^ 4) :=
    fun kk hkk =>
      norm_cf_diff_le_im ha hk0 hq.1.continuous hq'.1.continuous (kClass_diff ha hq hq').2.1
        hm hB hBm (fun Ea Eb Ec E0 hEa hEb hEc hE0 ca cb cc c0 =>
          hPK ε hε0 hε5 Ea Eb Ec E0 hEa hEb hEc hE0 m ((1 + T) ^ 4) ca cb cc c0
            (hsm.trans (min_le_left _ _)) (hsm.trans (min_le_right _ _))) kk hkk
  have hI := int_sq_le_of_cf ha hq hq' hT0 hcf
  have hfull : ∫ x in cubeQ, (q x - q' x) ^ 2 ≤ (√(1 + 36 * M ^ 2) / T ^ 4) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by positivity), ← pow_mul]
    calc _ ≤ _ := hI
      _ ≤ 1 / T ^ 8 + 36 * M ^ 2 / T ^ 8 := by gcongr
      _ = (1 + 36 * M ^ 2) / T ^ 8 := by ring
  have hY : √(∫ x in cubeQ, (q x - q' x) ^ 2) ≤ √(1 + 36 * M ^ 2) / T ^ 4 := by
    calc _ ≤ √((√(1 + 36 * M ^ 2) / T ^ 4) ^ 2) := Real.sqrt_le_sqrt hfull
      _ = _ := Real.sqrt_sq (by positivity)
  have hkL : k ≤ L := by
    have h1 : (1 : ℝ) ≤ 4 * (40 * π) := by linarith [Real.pi_gt_three]
    have h2 := mul_le_mul_of_nonneg_right h1 hk0
    rw [one_mul] at h2
    exact h2.trans hcase.le
  have hLp : 0 < L := by rw [← hκT]; positivity
  refine hY.trans (inv_pow_four_le hT0 hκ0 (by linarith) ?_ _ (Real.sqrt_nonneg _))
  have h2L : 2 * (40 * π) * T = 2 * L := by rw [← hκT]; ring
  rw [h2L]; linarith

/-! ### Theorem K_k -/

/-- **Theorem K_k** (`KerrStabThmKk`): increasing stability in `k` of the Kerr coefficient, with
`C₁ = √(gA E) + 1` (`E` from Lemma P_K, depending on `a, M` only) and `C₂ = √(1 + 36M²)(80π)⁴`. -/
theorem kerrStabThmKk : KerrStabThmKk := by
  intro a ha ha2 M hM
  obtain ⟨r₁, hr₁, ρ₁, hρ₁, E, hE, hP⟩ := lemmaPK_unif ha ha2 M
  have hpi := Real.pi_pos
  have hκ1 : (1 : ℝ) ≤ 40 * π := by nlinarith [Real.pi_gt_three]
  refine ⟨√(gA E) + 1, by positivity, √(1 + 36 * M ^ 2) * (2 * (40 * π)) ^ 4, by positivity,
    r₁, hr₁, ?_⟩
  intro ρ₀ r₀ hρ₀ hr₀ hρ₀1 hr₀1
  have hρs0 : 0 < min ρ₀ ρ₁ := lt_min hρ₀ hρ₁
  obtain ⟨T₀, hT₀1, hT₀⟩ := numericKk hE (by linarith [one_le_aB] : (0 : ℝ) ≤ aB) hρs0
  refine ⟨min (min ((min ρ₀ ρ₁ / 48) ^ 5) (Real.exp (-(40 * π * T₀)))) (1 / 2),
    lt_min (lt_min (by positivity) (Real.exp_pos _)) (by norm_num),
    (min_le_right _ _).trans_lt (by norm_num), ?_⟩
  intro k hk hk2 q q' hq hq' δ hδ hδc hD
  have hpk : 1 ≤ (1 + k) ^ 20 := one_le_pow₀ (by linarith)
  have hδc' := le_trans (le_mul_of_one_le_right hδ.le hpk) hδc
  have hδ1 : δ < 1 := hδc'.trans_lt ((min_le_right _ _).trans_lt (by norm_num))
  have hL0 : 0 < Real.log (1 / δ) := by
    rw [one_div, Real.log_inv, neg_pos]; exact Real.log_neg hδ hδ1
  have hPK : PKAt k ρ₀ ρ₁ E δ q q' := fun ε hε hε5 =>
    hP k hk hk2 ρ₀ r₀ hρ₀ hr₀ hρ₀1 hr₀1 q q' hq hq' δ hδ hD ε hε hε5
  have hR0 : 0 ≤ (√(gA E) + 1) * (1 + k) ^ 26 * δ ^ (2 / 5 : ℝ) := by
    have := Real.rpow_nonneg hδ.le (2 / 5 : ℝ); positivity
  have hL0' : 0 ≤ √(1 + 36 * M ^ 2) * (2 * (40 * π)) ^ 4 *
      (k + Real.log (1 / δ)) ^ (-4 : ℝ) := by
    have := Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ k + Real.log (1 / δ)) (-4 : ℝ)
    positivity
  rcases le_or_gt (Real.log (1 / δ)) (4 * (40 * π) * k) with hcase | hcase
  · have h := caseA ha hq hq' hk hE hκ1 hPK hδ (hδc.trans ((min_le_left _ _).trans
      (min_le_left _ _))) hL0 hcase
    refine h.trans (add_le_add ?_ le_rfl)
    have : 0 ≤ (1 + k) ^ 26 * δ ^ (2 / 5 : ℝ) := by
      have := Real.rpow_nonneg hδ.le (2 / 5 : ℝ); positivity
    nlinarith
  · have h := caseB ha hq hq' hk hPK hδ hT₀1 hT₀
      (hδc'.trans ((min_le_left _ _).trans (min_le_right _ _))) hcase
    linarith

end MathlibExt.Analysis.Scattering.KerrMaxwellStability3D
