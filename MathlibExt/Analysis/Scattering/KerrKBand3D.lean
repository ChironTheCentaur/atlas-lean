/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.KerrKSize3D

/-!
# Kerr Maxwell, increasing stability in `k`: real-wave design inside the band `|ξ| ≤ 4k`

Rung R3 of `kerr-k` (`diffraction-tomography/kerr-k/PLAN.md` §5). Lemma S (`lemmaS`) uses complex
waves with `Im ζ = |ξ| + 1` at every frequency, so its `C⁴` sizes grow like `e^{√3π(|ξ|+1)}`. For
`r = |ξ| ≤ 4k` four **real** waves suffice: in a frame with `ξ = r e₀`, with `s = √(k² − r²/16)`,
`ζa = ζ0 = (−r/4, s, 0)`, `ζb = (r/4, s, 0)`, `ζc = (−r/4, −s, 0)` and polarization `e₂ = (0, 0, 1)`
for all four. Then `ζ·ζ = k²`, `p·ζ = 0`, `ζa − ζ̄b + ζc + ζ0 = −ξ`, the symbol is `S = 2`, and
each wave has `C⁴(Q̄)` size at most `(1 + 2k)⁴` (`c4LeV_planeWave_real`): polynomial in `k`.

`lemmaR` is the band counterpart of `lemmaS`. Theorem K's files are not changed.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Real

namespace MathlibExt.Analysis.Scattering.KerrMaxwellStability3D

open MathlibExt.Analysis.Scattering.QuadGradStability3D
open MathlibExt.Analysis.Scattering.QuadGradForward3D

/-- `s = √(k² − r²/16)`. -/
def sR (r k : ℝ) : ℝ := √(k ^ 2 - r ^ 2 / 16)

/-- `ζa = ζ0 = (−r/4, s, 0)` (frame coordinates). -/
def zRa (r k : ℝ) : Fin 3 → ℂ := ![((-(r / 4) : ℝ) : ℂ), (sR r k : ℂ), 0]

/-- `ζb = (r/4, s, 0)`. -/
def zRb (r k : ℝ) : Fin 3 → ℂ := ![((r / 4 : ℝ) : ℂ), (sR r k : ℂ), 0]

/-- `ζc = (−r/4, −s, 0)`. -/
def zRc (r k : ℝ) : Fin 3 → ℂ := ![((-(r / 4) : ℝ) : ℂ), -(sR r k : ℂ), 0]

/-- `e₂`, the polarization of all four waves. -/
def pR : Fin 3 → ℂ := ![0, 0, 1]

section band

variable {r k : ℝ}

lemma sR_sq (hr : 0 ≤ r) (hrk : r ≤ 4 * k) : sR r k ^ 2 = k ^ 2 - r ^ 2 / 16 :=
  Real.sq_sqrt (by nlinarith)

lemma zRa_sq (hr : 0 ≤ r) (hrk : r ≤ 4 * k) : ∑ a, zRa r k a ^ 2 = ((k ^ 2 : ℝ) : ℂ) := by
  have h := sR_sq hr hrk
  simp only [Fin.sum_univ_three, zRa]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  have : ((sR r k : ℂ)) ^ 2 = ((k ^ 2 - r ^ 2 / 16 : ℝ) : ℂ) := by rw [← h]; push_cast; ring
  rw [this]; push_cast; ring

lemma zRb_sq (hr : 0 ≤ r) (hrk : r ≤ 4 * k) : ∑ a, zRb r k a ^ 2 = ((k ^ 2 : ℝ) : ℂ) := by
  have h := sR_sq hr hrk
  simp only [Fin.sum_univ_three, zRb]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  have : ((sR r k : ℂ)) ^ 2 = ((k ^ 2 - r ^ 2 / 16 : ℝ) : ℂ) := by rw [← h]; push_cast; ring
  rw [this]; push_cast; ring

lemma zRc_sq (hr : 0 ≤ r) (hrk : r ≤ 4 * k) : ∑ a, zRc r k a ^ 2 = ((k ^ 2 : ℝ) : ℂ) := by
  have h := sR_sq hr hrk
  simp only [Fin.sum_univ_three, zRc]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  have : ((sR r k : ℂ)) ^ 2 = ((k ^ 2 - r ^ 2 / 16 : ℝ) : ℂ) := by rw [← h]; push_cast; ring
  rw [neg_sq, this]; push_cast; ring

lemma pR_zRa : ∑ a, pR a * zRa r k a = 0 := by simp [Fin.sum_univ_three, pR, zRa]
lemma pR_zRb : ∑ a, pR a * zRb r k a = 0 := by simp [Fin.sum_univ_three, pR, zRb]
lemma pR_zRc : ∑ a, pR a * zRc r k a = 0 := by simp [Fin.sum_univ_three, pR, zRc]

lemma freqK_band : freqK (zRa r k) (zRb r k) (zRc r k) (zRa r k) = ![((-r : ℝ) : ℂ), 0, 0] := by
  funext i
  fin_cases i <;> first | (simp [freqK, zRa, zRb, zRc]; done) | (simp [freqK, zRa, zRb, zRc]; ring)

lemma nsq_pR : nsq pR = 1 := by simp [nsq, Fin.sum_univ_three, pR]

/-- The symbol of the band design is `2`. -/
lemma symK_band_frame :
    (∑ i, pR i * star (pR i)) * (∑ i, pR i * pR i) +
      (∑ i, pR i * star (pR i)) * (∑ i, pR i * pR i) = 2 := by
  simp [Fin.sum_univ_three, pR]; norm_num

lemma nsq_real3 (x y : ℝ) : nsq (![(x : ℂ), (y : ℂ), 0] : Fin 3 → ℂ) = x ^ 2 + y ^ 2 := by
  simp [nsq, Fin.sum_univ_three, Complex.norm_real, sq_abs]

lemma nsq_zRa (hr : 0 ≤ r) (hrk : r ≤ 4 * k) : nsq (zRa r k) = k ^ 2 := by
  have h := sR_sq hr hrk
  have e : zRa r k = ![((-(r / 4) : ℝ) : ℂ), ((sR r k : ℝ) : ℂ), 0] := rfl
  rw [e, nsq_real3]; linear_combination h

lemma nsq_zRb (hr : 0 ≤ r) (hrk : r ≤ 4 * k) : nsq (zRb r k) = k ^ 2 := by
  have h := sR_sq hr hrk
  have e : zRb r k = ![((r / 4 : ℝ) : ℂ), ((sR r k : ℝ) : ℂ), 0] := rfl
  rw [e, nsq_real3]; linear_combination h

lemma nsq_zRc (hr : 0 ≤ r) (hrk : r ≤ 4 * k) : nsq (zRc r k) = k ^ 2 := by
  have h := sR_sq hr hrk
  have e : zRc r k = ![((-(r / 4) : ℝ) : ℂ), ((-sR r k : ℝ) : ℂ), 0] := by
    funext i; fin_cases i <;> simp [zRc]
  rw [e, nsq_real3]; linear_combination h

end band

/-- A real frame maps real frame coordinates to a real vector. -/
lemma im_toStd_of_im {e : Fin 3 → Fin 3 → ℝ} {z : Fin 3 → ℂ} (hz : ∀ a, (z a).im = 0) (i : Fin 3) :
    (toStd e z i).im = 0 := by
  simp [toStd, Fin.sum_univ_three, Complex.mul_im, hz]

lemma im_zRa (r k : ℝ) (a : Fin 3) : (zRa r k a).im = 0 := by fin_cases a <;> simp [zRa]
lemma im_zRb (r k : ℝ) (a : Fin 3) : (zRb r k a).im = 0 := by fin_cases a <;> simp [zRb]
lemma im_zRc (r k : ℝ) (a : Fin 3) : (zRc r k a).im = 0 := by fin_cases a <;> simp [zRc]

/-- **Lemma R (band design).** For `0 ≤ k` and `|ξ| ≤ 4k` there are four real Maxwell plane waves
at wave number `k`, with frequency `ζa − ζ̄b + ζc + ζ0 = −ξ`, unit polarizations, `C⁴(Q̄)` sizes at
most `(1 + 2k)⁴`, symbol `S = 2`, and `|∫_Q q e^{−iξ·x}| ≤ ½ |I_K(q; …)|`. -/
theorem lemmaR {k : ℝ} (hk : 0 ≤ k) (ξ : R3) (hξ : QuadGradForward3D.eNorm ξ ≤ 4 * k) :
    ∃ ζa ζb ζc ζ0 pa pb pc p0 : Fin 3 → ℂ,
    IsMaxData k (planeWave ζa pa) ∧ IsMaxData k (planeWave ζb pb) ∧
    IsMaxData k (planeWave ζc pc) ∧ IsMaxData k (planeWave ζ0 p0) ∧
    (∀ i, freqK ζa ζb ζc ζ0 i = ((-ξ i : ℝ) : ℂ)) ∧
    nsq pa = 1 ∧ nsq pb = 1 ∧ nsq pc = 1 ∧ nsq p0 = 1 ∧
    C4LeV (planeWave ζa pa) ((1 + 2 * k) ^ 4) ∧ C4LeV (planeWave ζb pb) ((1 + 2 * k) ^ 4) ∧
    C4LeV (planeWave ζc pc) ((1 + 2 * k) ^ 4) ∧ C4LeV (planeWave ζ0 p0) ((1 + 2 * k) ^ 4) ∧
    symK pa pb pc p0 = 2 ∧
    ∀ q : R3 → ℝ,
      ‖∫ x in cubeQ, (q x : ℂ) * Complex.exp (-(Complex.I * ∑ i, (ξ i : ℂ) * (x i : ℂ)))‖ ≤
      1 / 2 * ‖IK q (planeWave ζa pa) (planeWave ζb pb) (planeWave ζc pc) (planeWave ζ0 p0)‖ := by
  obtain ⟨e, he, hξe⟩ := exists_frame' ξ
  set r := QuadGradForward3D.eNorm ξ
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hS : symK (toStd e pR) (toStd e pR) (toStd e pR) (toStd e pR) = 2 := by
    rw [symK_toStd he, symK_band_frame]
  have hf : ∀ i, freqK (toStd e (zRa r k)) (toStd e (zRb r k)) (toStd e (zRc r k))
      (toStd e (zRa r k)) i = ((-ξ i : ℝ) : ℂ) := fun i => by
    rw [freqK_toStd, freqK_band, hξe i]
    simp [toStd, Fin.sum_univ_three]
  have hp1 : nsq (toStd e pR) = 1 := by rw [nsq_toStd he, nsq_pR]
  have hpn : ‖toStd e pR‖ ≤ 1 := norm_le_one_of_nsq hp1
  have sz : ∀ z : Fin 3 → ℂ, (∀ a, (z a).im = 0) → nsq z = k ^ 2 →
      C4LeV (planeWave (toStd e z) (toStd e pR)) ((1 + 2 * k) ^ 4) := fun z hz hn =>
    c4LeV_planeWave_real hk (im_toStd_of_im hz) hpn (by rw [nsq_toStd he, hn])
  refine ⟨toStd e (zRa r k), toStd e (zRb r k), toStd e (zRc r k), toStd e (zRa r k),
    toStd e pR, toStd e pR, toStd e pR, toStd e pR,
    isMaxData_planeWave (by rw [sum_sq_toStd he, zRa_sq hr hξ]) (by rw [sum_mul_toStd he, pR_zRa]),
    isMaxData_planeWave (by rw [sum_sq_toStd he, zRb_sq hr hξ]) (by rw [sum_mul_toStd he, pR_zRb]),
    isMaxData_planeWave (by rw [sum_sq_toStd he, zRc_sq hr hξ]) (by rw [sum_mul_toStd he, pR_zRc]),
    isMaxData_planeWave (by rw [sum_sq_toStd he, zRa_sq hr hξ]) (by rw [sum_mul_toStd he, pR_zRa]),
    hf, hp1, hp1, hp1, hp1,
    sz _ (im_zRa r k) (nsq_zRa hr hξ), sz _ (im_zRb r k) (nsq_zRb hr hξ),
    sz _ (im_zRc r k) (nsq_zRc hr hξ), sz _ (im_zRa r k) (nsq_zRa hr hξ), hS, fun q => ?_⟩
  rw [IK_planeWave_real q hf, norm_mul, hS]
  norm_num
  linarith

/-- **One Fourier coefficient in the band**, through Lemma R: for `|n| ≤ 4k`,
`|d̂(n)| ≤ (2π)⁻³ · ½ · W` whenever `|I_q − I_{q′}| ≤ W` for Maxwell data of `C⁴` size `(1 + 2k)⁴`.
The band counterpart of `norm_cf_diff_le`; no exponential in `k`. -/
lemma norm_cf_diff_le_band {a k W : ℝ} (ha : 0 < a) (hk0 : 0 ≤ k)
    {q q' : R3 → ℝ} (hq : Continuous q) (hq' : Continuous q')
    (hds : tsupport (fun x => q x - q' x) ⊆ cubeK a)
    (hI : ∀ Ea Eb Ec E0 : VF, IsMaxData k Ea → IsMaxData k Eb → IsMaxData k Ec →
      IsMaxData k E0 → C4LeV Ea ((1 + 2 * k) ^ 4) → C4LeV Eb ((1 + 2 * k) ^ 4) →
      C4LeV Ec ((1 + 2 * k) ^ 4) → C4LeV E0 ((1 + 2 * k) ^ 4) →
      ‖IK q Ea Eb Ec E0 - IK q' Ea Eb Ec E0‖ ≤ W)
    (kk : Z3) (hkk : kn kk ≤ 4 * k) :
    ‖cf (fun x => q x - q' x) kk‖ ≤ ((2 * π) ^ 3)⁻¹ * (1 / 2) * W := by
  have hr : QuadGradForward3D.eNorm (zR kk) ≤ 4 * k := by rw [eNorm_zR]; exact hkk
  obtain ⟨ζa, ζb, ζc, ζ0, pa, pb, pc, p0, hEa, hEb, hEc, hE0, -, -, -, -, -, ca, cb, cc, c0, -,
    hS⟩ := lemmaR hk0 (zR kk) hr
  have hW := hI _ _ _ _ hEa hEb hEc hE0 ca cb cc c0
  have hlin := IK_sub hq hq' hEa.1.continuous hEb.1.continuous hEc.1.continuous
    hE0.1.continuous
  have h12 := hS (fun x => q x - q' x)
  rw [hlin] at h12
  have hn : ‖(1 / (2 * π) ^ 3 : ℂ)‖ = ((2 * π) ^ 3)⁻¹ := by
    rw [norm_div, norm_one, norm_pow, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, one_div]
  rw [cf_eq_int ha hds, norm_mul, hn, mul_assoc]
  gcongr
  exact h12.trans (by gcongr)

end MathlibExt.Analysis.Scattering.KerrMaxwellStability3D
