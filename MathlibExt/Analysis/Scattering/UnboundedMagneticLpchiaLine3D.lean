/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HabermanMixedNorm3D
public import MathlibExt.Analysis.Scattering.FourierPlancherelL1L2

/-!
# Line mixed norms and Bernstein bounds for Haberman's Lemma lpchia, term d4

Haberman, arXiv 1512.01580, proof of Lemma lpchia, the `a ∇A` term (`a2/LPCHIA_D4.md`, tools
D1, B2, D12):

* `lintegral_line_planeConv_scaleK_le` (B2): Bernstein in `x₂` for a box-kernel convolution along
  the line `s ↦ (s, a, b)`: `‖K ⋆ H‖²_{L²_{x₁}} ≤ l ‖k₂‖₂² ‖k₁‖₁² ‖H‖²_{L²(plane at height b)}`.
* `lintegral_slab_le` (D1): `∫_{|ξ₁| ≤ μ} |𝓕 F|² ≤ C μ ‖F‖²_{L²_{x₂,x₃} L¹_{x₁}}`.
* `lintegral_box_le_L1` (D12): `∫_{|ξ₁| ≤ μ, |ξ₂| ≤ l} |𝓕 F|² ≤ C μ l ‖F‖²_{L²_{x₃} L¹_{x₁,x₂}}`.

D1 and D12 use a Gaussian window `k` with `|𝓕 k| ≥ 1` on `[-1, 1]`, Plancherel for `L¹ ∩ L²`
functions (`FourierPlancherelL1L2.eLpNorm_two_fourier`), and a weighted Cauchy–Schwarz along the
line or plane.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaWeight3D

open MathlibExt.Analysis.Scattering.HabermanMixedNorm3D

/-- point with line coordinate `s` along `ev 0` and transverse coordinates `(a, b)` along `ev 1`,
`ev 2`. -/
def lpt (s a b : ℝ) : R3 := s • ev 0 + a • ev 1 + b • ev 2

/-- `‖F‖²_{L²_{x₂,x₃} L¹_{x₁}}` -/
def mixL2L1Line (F : R3 → ℂ) : ℝ≥0∞ := ∫⁻ p : ℝ × ℝ, (∫⁻ s, ‖F (lpt s p.1 p.2)‖ₑ) ^ 2
/-- `‖F‖²_{L²_{x₃} L¹_{x₁,x₂}}` -/
def mixL2L1Plane (F : R3 → ℂ) : ℝ≥0∞ := ∫⁻ b, (∫⁻ p : ℝ × ℝ, ‖F (lpt p.1 p.2 b)‖ₑ) ^ 2

/-! ## Coordinates -/

theorem continuous_lpt3 : Continuous fun q : ℝ × ℝ × ℝ => lpt q.1 q.2.1 q.2.2 := by
  unfold lpt; fun_prop

theorem continuous_lpt_line (a b : ℝ) : Continuous fun s => lpt s a b := by
  unfold lpt; fun_prop

theorem continuous_lpt_plane (b : ℝ) : Continuous fun p : ℝ × ℝ => lpt p.1 p.2 b := by
  unfold lpt; fun_prop

theorem continuous_lpt_uncurry (b : ℝ) : Continuous fun q : ℝ × ℝ => lpt q.1 q.2 b :=
  continuous_lpt_plane b

theorem lpt_sub_pl (s a b : ℝ) (y : ℝ × ℝ) : lpt s a b - pl y = lpt (s - y.1) (a - y.2) b := by
  simp only [lpt, pl, sub_smul]; abel

theorem hgt_sub_pl_eq (b : ℝ) (y : ℝ × ℝ) : hgt b - pl y = lpt (-y.1) (-y.2) b := by
  simp only [lpt, pl, hgt, neg_smul]; abel

theorem lpt_sub_smul (s a b t : ℝ) : lpt s a b - t • ev 0 = lpt (s - t) a b := by
  simp only [lpt, sub_smul]; abel

/-! ## Cauchy–Schwarz in `ℝ≥0∞` -/

section CS
variable {α : Type*} [MeasurableSpace α] {m : Measure α}

/-- plain Cauchy–Schwarz: `(∫ f g)² ≤ ∫ f² · ∫ g²`. -/
theorem sq_lintegral_mul_le {f g : α → ℝ≥0∞} (hf : AEMeasurable f m) (hg : AEMeasurable g m) :
    (∫⁻ y, f y * g y ∂m) ^ 2 ≤ (∫⁻ y, f y ^ 2 ∂m) * ∫⁻ y, g y ^ 2 ∂m := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq m Real.HolderConjugate.two_two hf hg
  simp only [Pi.mul_apply] at h
  calc (∫⁻ y, f y * g y ∂m) ^ 2
      ≤ ((∫⁻ y, f y ^ (2 : ℝ) ∂m) ^ (1 / 2 : ℝ) * (∫⁻ y, g y ^ (2 : ℝ) ∂m) ^ (1 / 2 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ bot_le h 2
    _ = _ := by
        rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast (_ ^ (1 / 2 : ℝ)),
          ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
        norm_num

/-- weighted Cauchy–Schwarz: `(∫ k u)² ≤ ∫ k · ∫ k u²`. -/
theorem sq_lintegral_mul_le_weighted {k u : α → ℝ≥0∞} (hk : AEMeasurable k m)
    (hu : AEMeasurable u m) :
    (∫⁻ y, k y * u y ∂m) ^ 2 ≤ (∫⁻ y, k y ∂m) * ∫⁻ y, k y * u y ^ 2 ∂m := by
  have hs : ∀ y, k y * u y = k y ^ (1 / 2 : ℝ) * (k y ^ (1 / 2 : ℝ) * u y) := by
    intro y
    rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
    norm_num
  simp_rw [hs]
  refine (sq_lintegral_mul_le (hk.pow_const _) ((hk.pow_const _).mul hu)).trans (le_of_eq ?_)
  congr 1
  · congr 1; funext y; rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  · congr 1; funext y
    simp only [Pi.mul_apply]
    rw [mul_pow, ← ENNReal.rpow_natCast (k y ^ (1 / 2 : ℝ)), ← ENNReal.rpow_mul]; norm_num

end CS


/-! ## The Gaussian window -/

section Window
open Real FourierTransform

/-- Gaussian window, `𝓕 win ≥ 1` on `[-1, 1]`. -/
def win (x : ℝ) : ℂ := (Real.exp π : ℂ) * Complex.exp (-π * x ^ 2)

theorem fourier_win (t : ℝ) : 𝓕 win t = (Real.exp π : ℂ) * Complex.exp (-π * t ^ 2) := by
  have h := congrFun (fourier_gaussian_pi (b := 1) (by simp)) t
  rw [Real.fourier_real_eq] at h ⊢
  unfold win
  simp_rw [Circle.smul_def, smul_eq_mul] at h ⊢
  rw [show (fun v : ℝ => (𝐞 (-(v * t)) : ℂ) * ((Real.exp π : ℂ) * Complex.exp (-π * v ^ 2))) =
      fun v => (Real.exp π : ℂ) * ((𝐞 (-(v * t)) : ℂ) * Complex.exp (-π * 1 * v ^ 2)) from by
        funext v; ring_nf, integral_const_mul, h]
  simp

theorem norm_win_le (x : ℝ) : ‖win x‖ ≤ Real.exp π := by
  unfold win
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    show -(π : ℂ) * (x : ℂ) ^ 2 = ((-π * x ^ 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_exp_ofReal]
  have : Real.exp (-π * x ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos, sq_nonneg x])
  nlinarith [Real.exp_pos π]

theorem one_le_norm_fourier_win {t : ℝ} (ht : |t| ≤ 1) : 1 ≤ ‖𝓕 win t‖ := by
  rw [fourier_win, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    show -(π : ℂ) * (t : ℂ) ^ 2 = ((-π * t ^ 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_exp_ofReal,
    ← Real.exp_add]
  apply Real.one_le_exp
  have : t ^ 2 ≤ 1 := by nlinarith [abs_nonneg t, sq_abs t]
  nlinarith [Real.pi_pos]

theorem continuous_win : Continuous win := by unfold win; fun_prop

theorem integrable_win : Integrable win := by
  unfold win
  exact (integrable_cexp_neg_mul_sq (b := (π : ℂ)) (by simpa using Real.pi_pos)).const_mul _

theorem lintegral_win_ne_top : ∫⁻ x, ‖win x‖ₑ ≠ ⊤ := integrable_win.hasFiniteIntegral.ne

theorem lintegral_win_sq_ne_top : ∫⁻ x, ‖win x‖ₑ ^ 2 ≠ ⊤ := by
  refine ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := Real.exp π)) lintegral_win_ne_top)
    ((lintegral_mono fun x => ?_).trans (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).le)
  rw [pow_two]
  gcongr
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (norm_win_le x)

end Window

/-! ## Plancherel, integrability and the plane-convolution `L²` bound -/

section Plane
open FourierTransform

/-- Plancherel for `L¹ ∩ L²`, `lintegral` form. -/
theorem lintegral_fourier_sq_eq {f : R3 → ℂ} (hf1 : Integrable f) (hf2 : MemLp f 2) :
    ∫⁻ ξ, ‖𝓕 f ξ‖ₑ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 := by
  have h := FourierPlancherelL1L2.eLpNorm_two_fourier hf1 hf2
  have e : ∀ g : R3 → ℂ, AEStronglyMeasurable g → eLpNorm g 2 volume ^ (2 : ℝ) = ∫⁻ z, ‖g z‖ₑ ^ 2 :=
    fun g hg => by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hg,
        ← ENNReal.rpow_mul]
      norm_num
  rw [← e f hf1.aestronglyMeasurable,
    ← e _ (FourierPlancherelL1L2.memLp_two_fourier hf1 hf2).aestronglyMeasurable, h]

theorem memLp_two_of_lintegral {G : R3 → ℂ} (hG : Measurable G) (h : ∫⁻ x, ‖G x‖ₑ ^ 2 ≠ ⊤) :
    MemLp G 2 := by
  rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top]
  · simpa [ENNReal.rpow_two] using h.lt_top
  · exact hG.aestronglyMeasurable

theorem lintegral_planeConv_enorm_le {K : ℝ × ℝ → ℂ} {F : R3 → ℂ} (hK : Measurable K)
    (hF : Measurable F) :
    ∫⁻ x, ‖planeConv K F x‖ₑ ≤ (∫⁻ y, ‖K y‖ₑ) * ∫⁻ x, ‖F x‖ₑ := by
  have hm : Measurable (Function.uncurry fun (x : R3) (y : ℝ × ℝ) => ‖K y‖ₑ * ‖F (x - pl y)‖ₑ) :=
    (hK.eNorm.comp measurable_snd).mul
      (hF.eNorm.comp (measurable_fst.sub (measurable_pl.comp measurable_snd)))
  calc ∫⁻ x, ‖planeConv K F x‖ₑ ≤ ∫⁻ x, ∫⁻ y, ‖K y‖ₑ * ‖F (x - pl y)‖ₑ := by
        refine lintegral_mono fun x => (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq ?_)
        simp_rw [eNorm_mul]
    _ = ∫⁻ y, ∫⁻ x, ‖K y‖ₑ * ‖F (x - pl y)‖ₑ := lintegral_lintegral_swap hm.aemeasurable
    _ = ∫⁻ y, ‖K y‖ₑ * ∫⁻ x, ‖F x‖ₑ := by
        congr 1; funext y
        have hm' : Measurable fun x => ‖F (x - pl y)‖ₑ :=
          hF.eNorm.comp (measurable_id.sub measurable_const)
        rw [lintegral_const_mul _ hm',
          lintegral_sub_right_eq_self (fun x => ‖F x‖ₑ) (pl y)]
    _ = _ := lintegral_mul_const _ hK.eNorm

theorem integrable_planeConv {K : ℝ × ℝ → ℂ} {F : R3 → ℂ} (hK : Integrable K) (hKm : Measurable K)
    (hF : Integrable F) (hFm : Measurable F) : Integrable (planeConv K F) :=
  ⟨(measurable_planeConv hKm hFm).aestronglyMeasurable,
    (lintegral_planeConv_enorm_le hKm hFm).trans_lt
      (ENNReal.mul_lt_top hK.hasFiniteIntegral hF.hasFiniteIntegral)⟩

theorem sliceP_one_hgt (F : R3 → ℂ) (b : ℝ) :
    sliceP 1 F (hgt b) = ∫⁻ p : ℝ × ℝ, ‖F (lpt p.1 p.2 b)‖ₑ := by
  unfold sliceP
  simp_rw [hgt_sub_pl_eq, ENNReal.rpow_one]
  have hn := lintegral_neg_eq_self (fun y : ℝ × ℝ => ‖F (lpt y.1 y.2 b)‖ₑ) (μ := volume)
  simp only [Prod.fst_neg, Prod.snd_neg] at hn
  exact hn

/-- `‖K ⋆ F‖²₂ ≤ ‖K‖²₂ ‖F‖²_{L²_{x₃} L¹_{x₁,x₂}}`. -/
theorem lintegral_planeConv_sq_le {K : ℝ × ℝ → ℂ} {F : R3 → ℂ} (hK : Measurable K)
    (hF : Measurable F) :
    ∫⁻ x, ‖planeConv K F x‖ₑ ^ 2 ≤ (∫⁻ y, ‖K y‖ₑ ^ 2) * mixL2L1Plane F := by
  obtain ⟨S, hS⟩ : ∃ S : R3 → ℝ≥0∞, S = fun x => ∫⁻ y, ‖F (x - pl y)‖ₑ := ⟨_, rfl⟩
  have hSs : ∀ x, S x = sliceP 1 F x := fun x => by simp [hS, sliceP]
  have hP : ∀ x, ‖planeConv K F x‖ₑ ^ 2 ≤ S x * ∫⁻ y, ‖F (x - pl y)‖ₑ * ‖K y‖ₑ ^ 2 := by
    intro x
    have hFx : Measurable fun y => ‖F (x - pl y)‖ₑ :=
      hF.eNorm.comp (measurable_const.sub measurable_pl)
    calc ‖planeConv K F x‖ₑ ^ 2 ≤ (∫⁻ y, ‖F (x - pl y)‖ₑ * ‖K y‖ₑ) ^ 2 := by
          refine pow_le_pow_left₀ bot_le ((eNorm_integral_le_lintegral_eNorm _).trans
            (le_of_eq ?_)) 2
          simp_rw [eNorm_mul, mul_comm]
      _ ≤ _ := by
          rw [hS]; exact sq_lintegral_mul_le_weighted hFx.aemeasurable hK.eNorm.aemeasurable
  have hGm : Measurable fun x => ‖planeConv K F x‖ₑ ^ 2 :=
    (measurable_planeConv hK hF).eNorm.pow_const 2
  rw [lintegral_eq_slices hGm]
  have hb : ∀ b, ∫⁻ y, ‖planeConv K F (hgt b - pl y)‖ₑ ^ 2 ≤
      (∫⁻ y, ‖K y‖ₑ ^ 2) * sliceP 1 F (hgt b) ^ 2 := by
    intro b
    have hm : Measurable (Function.uncurry fun (y y' : ℝ × ℝ) =>
        ‖F (hgt b - pl y - pl y')‖ₑ * ‖K y'‖ₑ ^ 2) :=
      (hF.eNorm.comp ((measurable_const.sub (measurable_pl.comp measurable_fst)).sub
        (measurable_pl.comp measurable_snd))).mul ((hK.eNorm.pow_const 2).comp measurable_snd)
    calc ∫⁻ y, ‖planeConv K F (hgt b - pl y)‖ₑ ^ 2
        ≤ ∫⁻ y, S (hgt b) * ∫⁻ y', ‖F (hgt b - pl y - pl y')‖ₑ * ‖K y'‖ₑ ^ 2 := by
          refine lintegral_mono fun y => (hP _).trans (le_of_eq ?_)
          rw [hSs, hSs, sliceP_sub_pl]
      _ = S (hgt b) * ∫⁻ y', ∫⁻ y, ‖F (hgt b - pl y - pl y')‖ₑ * ‖K y'‖ₑ ^ 2 := by
          have hm5 : Measurable fun y => ∫⁻ y', ‖F (hgt b - pl y - pl y')‖ₑ * ‖K y'‖ₑ ^ 2 :=
            hm.lintegral_prod_right'
          rw [lintegral_const_mul _ hm5, lintegral_lintegral_swap hm.aemeasurable]
      _ = S (hgt b) * ∫⁻ y', S (hgt b) * ‖K y'‖ₑ ^ 2 := by
          congr 1; congr 1; funext y'
          have hm' : Measurable fun y => ‖F (hgt b - pl y - pl y')‖ₑ :=
            hF.eNorm.comp ((measurable_const.sub measurable_pl).sub measurable_const)
          rw [lintegral_mul_const _ hm']
          congr 1
          rw [hS]
          have : ∀ y, hgt b - pl y - pl y' = hgt b - pl (y + y') := fun y => by rw [pl_add]; abel
          simp_rw [this]
          exact lintegral_add_right_eq_self (fun y => ‖F (hgt b - pl y)‖ₑ) y'
      _ = _ := by
          rw [lintegral_const_mul _ (hK.eNorm.pow_const 2), hSs]; ring
  calc ∫⁻ b, ∫⁻ y, ‖planeConv K F (hgt b - pl y)‖ₑ ^ 2
      ≤ ∫⁻ b, (∫⁻ y, ‖K y‖ₑ ^ 2) * sliceP 1 F (hgt b) ^ 2 := lintegral_mono hb
    _ = _ := by
        rw [lintegral_const_mul _ ((measurable_sliceP_hgt hF.eNorm).pow_const 2)]
        unfold mixL2L1Plane; simp_rw [sliceP_one_hgt F]

end Plane

/-! ## D12: two-direction Bernstein on a box -/

section Box
open FourierTransform

theorem measurableSet_box (μ l : ℝ) :
    MeasurableSet {ξ : R3 | |inner ℝ (ev 0) ξ| ≤ μ ∧ |inner ℝ (ev 1) ξ| ≤ l} := by
  have h0 : Measurable fun ξ : R3 => |inner ℝ (ev 0) ξ| :=
    (continuous_abs.comp (continuous_const.inner continuous_id)).measurable
  have h1 : Measurable fun ξ : R3 => |inner ℝ (ev 1) ξ| :=
    (continuous_abs.comp (continuous_const.inner continuous_id)).measurable
  exact (measurableSet_le h0 measurable_const).inter (measurableSet_le h1 measurable_const)

theorem enorm_sq_le_of_norm_le {z w : ℂ} (h : ‖z‖ ≤ ‖w‖) : ‖z‖ₑ ^ 2 ≤ ‖w‖ₑ ^ 2 := by
  rw [← ofReal_norm, ← ofReal_norm]
  exact pow_le_pow_left₀ bot_le (ENNReal.ofReal_le_ofReal h) 2

theorem toReal_sq_mul_ofReal {I : ℝ≥0∞} (hI : I ≠ ⊤) {μ l : ℝ} (hμ : 0 < μ) (hl : 0 < l) :
    ENNReal.ofReal (μ * l) * (I * I) = ENNReal.ofReal (I.toReal ^ 2 * μ * l) := by
  rw [show I.toReal ^ 2 * μ * l = (μ * l) * (I.toReal * I.toReal) by ring,
    ENNReal.ofReal_mul (p := μ * l) (by positivity), ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hI]

/-- (D12) two-direction Bernstein on the box `|⟨e₁,ξ⟩| ≤ μ, |⟨e₂,ξ⟩| ≤ l`. -/
theorem lintegral_box_le_L1 : ∃ C : ℝ, 0 ≤ C ∧ ∀ {μ l : ℝ}, 0 < μ → 0 < l → ∀ {F : R3 → ℂ},
    Integrable F → Measurable F →
    ∫⁻ ξ in {ξ : R3 | |inner ℝ (ev 0) ξ| ≤ μ ∧ |inner ℝ (ev 1) ξ| ≤ l}, ‖𝓕 F ξ‖ₑ ^ 2 ≤
      ENNReal.ofReal (C * μ * l) * mixL2L1Plane F := by
  set I := ∫⁻ x, ‖win x‖ₑ ^ 2 with hI
  refine ⟨I.toReal ^ 2 + 1, by positivity, ?_⟩
  intro μ l hμ hl F hF hFm
  have hC : ENNReal.ofReal ((I.toReal ^ 2 + 1) * μ * l) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
  by_cases hmix : mixL2L1Plane F = ⊤
  · rw [hmix, ENNReal.mul_top hC]; exact le_top
  have hwm : Measurable win := continuous_win.measurable
  set K := scaleK μ l win win with hKdef
  have hKm : Measurable K := measurable_scaleK hwm hwm
  have hKK : ∫⁻ y, ‖K y‖ₑ ^ 2 = ENNReal.ofReal (μ * l) * (I * I) := by
    have := lintegral_scaleK_rpow hμ hl zero_le_two hwm hwm
    rw [show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.rpow_one] at this
    simpa only [ENNReal.rpow_two] using this
  have hG2 : ∫⁻ x, ‖planeConv K F x‖ₑ ^ 2 ≤ ENNReal.ofReal (μ * l) * (I * I) * mixL2L1Plane F :=
    hKK ▸ lintegral_planeConv_sq_le hKm hFm
  have hGfin : ∫⁻ x, ‖planeConv K F x‖ₑ ^ 2 ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top lintegral_win_sq_ne_top lintegral_win_sq_ne_top)) hmix) hG2
  have hKi : Integrable K := by
    have hs : Integrable fun s : ℝ => (μ : ℂ) * win (μ * s) :=
      (integrable_win.comp_mul_left' hμ.ne').const_mul _
    have ht : Integrable fun s : ℝ => (l : ℂ) * win (l * s) :=
      (integrable_win.comp_mul_left' hl.ne').const_mul _
    exact hs.mul_prod ht
  have hG1 : Integrable (planeConv K F) := integrable_planeConv hKi hKm hF hFm
  have hGL2 : MemLp (planeConv K F) 2 := memLp_two_of_lintegral (measurable_planeConv hKm hFm) hGfin
  calc ∫⁻ ξ in {ξ : R3 | |inner ℝ (ev 0) ξ| ≤ μ ∧ |inner ℝ (ev 1) ξ| ≤ l}, ‖𝓕 F ξ‖ₑ ^ 2
      ≤ ∫⁻ ξ in {ξ : R3 | |inner ℝ (ev 0) ξ| ≤ μ ∧ |inner ℝ (ev 1) ξ| ≤ l},
          ‖𝓕 (planeConv K F) ξ‖ₑ ^ 2 := by
        refine setLIntegral_mono' (measurableSet_box μ l) fun ξ hξ => enorm_sq_le_of_norm_le ?_
        rw [hKdef, fourier_planeConv_scaleK hμ hl integrable_win integrable_win hwm hwm hF hFm,
          norm_mul, norm_mul]
        have h1 : 1 ≤ ‖𝓕 win (inner ℝ (ev 0) ξ / μ)‖ :=
          one_le_norm_fourier_win (by rw [abs_div, abs_of_pos hμ, div_le_one hμ]; exact hξ.1)
        have h2 : 1 ≤ ‖𝓕 win (inner ℝ (ev 1) ξ / l)‖ :=
          one_le_norm_fourier_win (by rw [abs_div, abs_of_pos hl, div_le_one hl]; exact hξ.2)
        have h12 : 1 ≤ ‖𝓕 win (inner ℝ (ev 0) ξ / μ)‖ * ‖𝓕 win (inner ℝ (ev 1) ξ / l)‖ :=
          one_le_mul_of_one_le_of_one_le h1 h2
        nlinarith [norm_nonneg (𝓕 F ξ)]
    _ ≤ ∫⁻ ξ, ‖𝓕 (planeConv K F) ξ‖ₑ ^ 2 := setLIntegral_le_lintegral _ _
    _ = ∫⁻ x, ‖planeConv K F x‖ₑ ^ 2 := lintegral_fourier_sq_eq hG1 hGL2
    _ ≤ ENNReal.ofReal (μ * l) * (I * I) * mixL2L1Plane F := hG2
    _ ≤ _ := by
        rw [toReal_sq_mul_ofReal lintegral_win_sq_ne_top hμ hl]
        gcongr
        linarith

end Box

/-! ## D1: one-direction Bernstein on a slab -/

section Slab
open Real FourierTransform

/-- convolution along the line direction `ev 0`. -/
def lineConv (K : ℝ → ℂ) (F : R3 → ℂ) (x : R3) : ℂ := ∫ t, K t * F (x - t • ev 0)

theorem measurable_smul_ev0 : Measurable fun t : ℝ => t • ev 0 := measurable_id.smul_const _

theorem measurable_lineConv {K : ℝ → ℂ} {F : R3 → ℂ} (hK : Measurable K) (hF : Measurable F) :
    Measurable (lineConv K F) := by
  have : Measurable fun q : R3 × ℝ => K q.2 * F (q.1 - q.2 • ev 0) :=
    (hK.comp measurable_snd).mul (hF.comp (measurable_fst.sub (measurable_smul_ev0.comp
      measurable_snd)))
  exact (this.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

/-- `x ↦ ((x₁, x₂), x₀)`. -/
def phiL (x : R3) : (ℝ × ℝ) × ℝ := ((x 1, x 2), x 0)

theorem measurePreserving_phiL : MeasurePreserving phiL := by
  have h1 := (PiLp.volume_preserving_ofLp (ι := Fin 3))
  have h2 := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have h3 := (MeasurePreserving.id (volume : Measure ℝ)).prod (volume_preserving_finTwoArrow ℝ)
  have h4 := Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
    (ν := (volume : Measure (ℝ × ℝ)))
  have := h4.comp (h3.comp (h2.comp h1))
  convert this using 1
  funext x
  simp only [phiL, MeasurableEquiv.finTwoArrow_apply, Fin.isValue, Nat.reduceAdd,
    MeasurableEquiv.piFinSuccAbove_apply, Function.comp_apply, Fin.insertNthEquiv_symm_apply,
    Prod.map_apply, id_eq, Prod.swap_prod_mk]
  rfl

theorem lpt_phiL (x : R3) : lpt (phiL x).2 (phiL x).1.1 (phiL x).1.2 = x := by
  ext i; fin_cases i <;> simp [lpt, ev, phiL]

/-- **Fubini along lines**: `∫ f = ∫_{(a,b)} ∫_s f(s, a, b)`. -/
theorem lintegral_eq_lines {f : R3 → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x = ∫⁻ p : ℝ × ℝ, ∫⁻ s, f (lpt s p.1 p.2) := by
  have hΨ : Measurable fun q : (ℝ × ℝ) × ℝ => lpt q.2 q.1.1 q.1.2 := by
    unfold lpt; fun_prop
  calc ∫⁻ x, f x = ∫⁻ x, (f ∘ fun q : (ℝ × ℝ) × ℝ => lpt q.2 q.1.1 q.1.2) (phiL x) := by
        simp only [Function.comp_apply, lpt_phiL]
    _ = ∫⁻ q, (f ∘ fun q : (ℝ × ℝ) × ℝ => lpt q.2 q.1.1 q.1.2) q
          ∂((volume : Measure (ℝ × ℝ)).prod (volume : Measure ℝ)) :=
        measurePreserving_phiL.lintegral_comp (hf.comp hΨ)
    _ = _ := lintegral_prod _ (hf.comp hΨ).aemeasurable

/-- `𝓕(K ⋆₁ F)(ξ) = (∫ e(−t⟨e₁, ξ⟩) K t dt) · 𝓕 F ξ`. -/
theorem fourier_lineConv {K : ℝ → ℂ} (hK : Integrable K) (hKm : Measurable K)
    {f : R3 → ℂ} (hf : Integrable f) (hfm : Measurable f) (ξ : R3) :
    𝓕 (lineConv K f) ξ = (∫ t, (𝐞 (-(t * inner ℝ (ev 0) ξ)) : ℂ) * K t) * 𝓕 f ξ := by
  have hm : Measurable (fun p : R3 × ℝ => K p.2 * f (p.1 - p.2 • ev 0)) :=
    (hKm.comp measurable_snd).mul
      (hfm.comp (measurable_fst.sub (measurable_smul_ev0.comp measurable_snd)))
  have hint : Integrable (fun p : R3 × ℝ => K p.2 * f (p.1 - p.2 • ev 0))
      (volume.prod volume) := by
    refine (integrable_prod_iff' hm.aestronglyMeasurable).2
      ⟨Filter.Eventually.of_forall fun t => ?_, ?_⟩
    · exact (hf.comp_sub_right (t • ev 0)).const_mul (K t)
    · simp_rw [norm_mul]
      have : ∀ t : ℝ, ∫ x, ‖K t‖ * ‖f (x - t • ev 0)‖ = ‖K t‖ * ∫ x, ‖f x‖ := fun t => by
        rw [integral_const_mul, integral_sub_right_eq_self (fun x => ‖f x‖)]
      simp_rw [this]
      exact hK.norm.mul_const _
  have hint' : Integrable (fun p : R3 × ℝ =>
      (𝐞 (-inner ℝ p.1 ξ) : ℂ) • (K p.2 * f (p.1 - p.2 • ev 0))) (volume.prod volume) := by
    refine hint.mono ?_ (Filter.Eventually.of_forall fun p => by simp)
    have hc : Measurable (fun p : R3 × ℝ => (𝐞 (-inner ℝ p.1 ξ) : ℂ)) := by
      have := Real.continuous_fourierChar
      exact (by fun_prop : Continuous (fun p : R3 × ℝ => (𝐞 (-inner ℝ p.1 ξ) : ℂ))).measurable
    exact (hc.smul hm).aestronglyMeasurable
  calc 𝓕 (lineConv K f) ξ
      = ∫ x, ∫ t, (𝐞 (-inner ℝ x ξ) : ℂ) • (K t * f (x - t • ev 0)) := by
        rw [Real.fourier_eq]
        congr 1; ext x
        simp_rw [lineConv, Circle.smul_def, integral_smul]
    _ = ∫ t, ∫ x, (𝐞 (-inner ℝ x ξ) : ℂ) • (K t * f (x - t • ev 0)) :=
        integral_integral_swap
          (f := fun x t => (𝐞 (-inner ℝ x ξ) : ℂ) • (K t * f (x - t • ev 0))) hint'
    _ = ∫ t, (𝐞 (-(t * inner ℝ (ev 0) ξ)) : ℂ) * K t * 𝓕 f ξ := by
        congr 1; ext t
        have := integral_add_right_eq_self
          (fun x => (𝐞 (-inner ℝ x ξ) : ℂ) • (K t * f (x - t • ev 0))) (t • ev 0) (μ := volume)
        rw [← this, Real.fourier_eq, ← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        simp only [add_sub_cancel_right, inner_add_left, inner_smul_left, neg_add,
          AddChar.map_add_eq_mul, Circle.smul_def, smul_eq_mul, Circle.coe_mul,
          RCLike.conj_to_real]
        ring
    _ = _ := by rw [integral_mul_const]

theorem lintegral_lineConv_enorm_le {K : ℝ → ℂ} {F : R3 → ℂ} (hK : Measurable K)
    (hF : Measurable F) :
    ∫⁻ x, ‖lineConv K F x‖ₑ ≤ (∫⁻ t, ‖K t‖ₑ) * ∫⁻ x, ‖F x‖ₑ := by
  have hm : Measurable (Function.uncurry fun (x : R3) (t : ℝ) => ‖K t‖ₑ * ‖F (x - t • ev 0)‖ₑ) :=
    (hK.eNorm.comp measurable_snd).mul
      (hF.eNorm.comp (measurable_fst.sub (measurable_smul_ev0.comp measurable_snd)))
  calc ∫⁻ x, ‖lineConv K F x‖ₑ ≤ ∫⁻ x, ∫⁻ t, ‖K t‖ₑ * ‖F (x - t • ev 0)‖ₑ := by
        refine lintegral_mono fun x => (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq ?_)
        simp_rw [eNorm_mul]
    _ = ∫⁻ t, ∫⁻ x, ‖K t‖ₑ * ‖F (x - t • ev 0)‖ₑ := lintegral_lintegral_swap hm.aemeasurable
    _ = ∫⁻ t, ‖K t‖ₑ * ∫⁻ x, ‖F x‖ₑ := by
        congr 1; funext t
        have hm' : Measurable fun x => ‖F (x - t • ev 0)‖ₑ :=
          hF.eNorm.comp (measurable_id.sub measurable_const)
        rw [lintegral_const_mul _ hm', lintegral_sub_right_eq_self (fun x => ‖F x‖ₑ) (t • ev 0)]
    _ = _ := lintegral_mul_const _ hK.eNorm

theorem integrable_lineConv {K : ℝ → ℂ} {F : R3 → ℂ} (hK : Integrable K) (hKm : Measurable K)
    (hF : Integrable F) (hFm : Measurable F) : Integrable (lineConv K F) :=
  ⟨(measurable_lineConv hKm hFm).aestronglyMeasurable,
    (lintegral_lineConv_enorm_le hKm hFm).trans_lt
      (ENNReal.mul_lt_top hK.hasFiniteIntegral hF.hasFiniteIntegral)⟩

/-- `‖K ⋆₁ F‖²₂ ≤ ‖K‖²₂ ‖F‖²_{L²_{x₂,x₃} L¹_{x₁}}`. -/
theorem lintegral_lineConv_sq_le {K : ℝ → ℂ} {F : R3 → ℂ} (hK : Measurable K)
    (hF : Measurable F) :
    ∫⁻ x, ‖lineConv K F x‖ₑ ^ 2 ≤ (∫⁻ t, ‖K t‖ₑ ^ 2) * mixL2L1Line F := by
  have hGm : Measurable fun x => ‖lineConv K F x‖ₑ ^ 2 :=
    (measurable_lineConv hK hF).eNorm.pow_const 2
  rw [lintegral_eq_lines hGm]
  have hFl : Measurable fun q : ℝ × ℝ × ℝ => ‖F (lpt q.1 q.2.1 q.2.2)‖ₑ :=
    hF.eNorm.comp continuous_lpt3.measurable
  have hp : ∀ p : ℝ × ℝ, ∫⁻ s, ‖lineConv K F (lpt s p.1 p.2)‖ₑ ^ 2 ≤
      (∫⁻ t, ‖K t‖ₑ ^ 2) * (∫⁻ s, ‖F (lpt s p.1 p.2)‖ₑ) ^ 2 := by
    rintro ⟨a, b⟩
    obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ≥0∞, g = fun u => ‖F (lpt u a b)‖ₑ := ⟨_, rfl⟩
    have hgm : Measurable g := by
      rw [hg]; exact hF.eNorm.comp (continuous_lpt_line a b).measurable
    obtain ⟨L, hL⟩ : ∃ L, L = ∫⁻ u, g u := ⟨_, rfl⟩
    have hgs : ∀ s, ∫⁻ t, g (s - t) = L := fun s => by
      rw [hL]; exact lintegral_sub_left_eq_self g s
    have hP : ∀ s, ‖lineConv K F (lpt s a b)‖ₑ ^ 2 ≤ L * ∫⁻ t, g (s - t) * ‖K t‖ₑ ^ 2 := by
      intro s
      have hgt' : Measurable fun t => g (s - t) := hgm.comp (measurable_const.sub measurable_id)
      calc ‖lineConv K F (lpt s a b)‖ₑ ^ 2 ≤ (∫⁻ t, g (s - t) * ‖K t‖ₑ) ^ 2 := by
            refine pow_le_pow_left₀ bot_le ((eNorm_integral_le_lintegral_eNorm _).trans
              (le_of_eq ?_)) 2
            simp_rw [eNorm_mul, lpt_sub_smul, hg, mul_comm]
        _ ≤ (∫⁻ t, g (s - t)) * ∫⁻ t, g (s - t) * ‖K t‖ₑ ^ 2 :=
            sq_lintegral_mul_le_weighted hgt'.aemeasurable hK.eNorm.aemeasurable
        _ = _ := by rw [hgs]
    have hm : Measurable (Function.uncurry fun (s t : ℝ) => g (s - t) * ‖K t‖ₑ ^ 2) :=
      (hgm.comp (measurable_fst.sub measurable_snd)).mul
        ((hK.eNorm.pow_const 2).comp measurable_snd)
    have hm5 : Measurable fun s => ∫⁻ t, g (s - t) * ‖K t‖ₑ ^ 2 := hm.lintegral_prod_right'
    calc ∫⁻ s, ‖lineConv K F (lpt s (a, b).1 (a, b).2)‖ₑ ^ 2
        ≤ ∫⁻ s, L * ∫⁻ t, g (s - t) * ‖K t‖ₑ ^ 2 := lintegral_mono hP
      _ = L * ∫⁻ t, ∫⁻ s, g (s - t) * ‖K t‖ₑ ^ 2 := by
          rw [lintegral_const_mul _ hm5, lintegral_lintegral_swap hm.aemeasurable]
      _ = L * ∫⁻ t, L * ‖K t‖ₑ ^ 2 := by
          congr 1; congr 1; funext t
          have hm6 : Measurable fun s => g (s - t) := hgm.comp (measurable_id.sub measurable_const)
          rw [lintegral_mul_const _ hm6, lintegral_sub_right_eq_self g t, hL]
      _ = _ := by
          rw [lintegral_const_mul _ (hK.eNorm.pow_const 2), hL, hg]; ring
  have hLm : Measurable fun p : ℝ × ℝ => (∫⁻ s, ‖F (lpt s p.1 p.2)‖ₑ) ^ 2 := by
    have : Measurable (Function.uncurry fun (p : ℝ × ℝ) (s : ℝ) => ‖F (lpt s p.1 p.2)‖ₑ) :=
      hF.eNorm.comp (by unfold lpt; fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ =>
        lpt q.2 q.1.1 q.1.2).measurable
    exact this.lintegral_prod_right'.pow_const 2
  calc ∫⁻ p : ℝ × ℝ, ∫⁻ s, ‖lineConv K F (lpt s p.1 p.2)‖ₑ ^ 2
      ≤ ∫⁻ p : ℝ × ℝ, (∫⁻ t, ‖K t‖ₑ ^ 2) * (∫⁻ s, ‖F (lpt s p.1 p.2)‖ₑ) ^ 2 := lintegral_mono hp
    _ = _ := by rw [lintegral_const_mul _ hLm]; rfl

theorem measurableSet_slab (μ : ℝ) : MeasurableSet {ξ : R3 | |inner ℝ (ev 0) ξ| ≤ μ} :=
  measurableSet_le (continuous_abs.comp (continuous_const.inner continuous_id)).measurable
    measurable_const

/-- (D1) one-direction Bernstein: restriction of `𝓕F` to the slab `|⟨e₁,ξ⟩| ≤ μ`. -/
theorem lintegral_slab_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ {μ : ℝ}, 0 < μ → ∀ {F : R3 → ℂ}, Integrable F →
    Measurable F →
    ∫⁻ ξ in {ξ : R3 | |inner ℝ (ev 0) ξ| ≤ μ}, ‖𝓕 F ξ‖ₑ ^ 2 ≤
      ENNReal.ofReal (C * μ) * mixL2L1Line F := by
  set I := ∫⁻ x, ‖win x‖ₑ ^ 2 with hI
  refine ⟨I.toReal + 1, by positivity, ?_⟩
  intro μ hμ F hF hFm
  have hC : ENNReal.ofReal ((I.toReal + 1) * μ) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
  by_cases hmix : mixL2L1Line F = ⊤
  · rw [hmix, ENNReal.mul_top hC]; exact le_top
  have hwm : Measurable win := continuous_win.measurable
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ → ℂ, K = fun s => (μ : ℂ) * win (μ * s) := ⟨_, rfl⟩
  have hKm : Measurable K := by
    rw [hKdef]; exact measurable_const.mul (hwm.comp (measurable_const_mul μ))
  have hKi : Integrable K := by
    rw [hKdef]; exact (integrable_win.comp_mul_left' hμ.ne').const_mul _
  have hKK : ∫⁻ t, ‖K t‖ₑ ^ 2 = ENNReal.ofReal μ * I := by
    have := lintegral_scale1 hμ zero_le_two hwm
    rw [show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.rpow_one] at this
    rw [hKdef]; simpa only [ENNReal.rpow_two] using this
  have hG2 : ∫⁻ x, ‖lineConv K F x‖ₑ ^ 2 ≤ ENNReal.ofReal μ * I * mixL2L1Line F :=
    hKK ▸ lintegral_lineConv_sq_le hKm hFm
  have hGfin : ∫⁻ x, ‖lineConv K F x‖ₑ ^ 2 ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      lintegral_win_sq_ne_top) hmix) hG2
  have hG1 : Integrable (lineConv K F) := integrable_lineConv hKi hKm hF hFm
  have hGL2 : MemLp (lineConv K F) 2 := memLp_two_of_lintegral (measurable_lineConv hKm hFm) hGfin
  calc ∫⁻ ξ in {ξ : R3 | |inner ℝ (ev 0) ξ| ≤ μ}, ‖𝓕 F ξ‖ₑ ^ 2
      ≤ ∫⁻ ξ in {ξ : R3 | |inner ℝ (ev 0) ξ| ≤ μ}, ‖𝓕 (lineConv K F) ξ‖ₑ ^ 2 := by
        refine setLIntegral_mono' (measurableSet_slab μ) fun ξ hξ => enorm_sq_le_of_norm_le ?_
        rw [fourier_lineConv hKi hKm hF hFm, hKdef, integral_fourierChar_scale hμ, norm_mul]
        have h1 : 1 ≤ ‖𝓕 win (inner ℝ (ev 0) ξ / μ)‖ :=
          one_le_norm_fourier_win (by rw [abs_div, abs_of_pos hμ, div_le_one hμ]; exact hξ)
        nlinarith [norm_nonneg (𝓕 F ξ)]
    _ ≤ ∫⁻ ξ, ‖𝓕 (lineConv K F) ξ‖ₑ ^ 2 := setLIntegral_le_lintegral _ _
    _ = ∫⁻ x, ‖lineConv K F x‖ₑ ^ 2 := lintegral_fourier_sq_eq hG1 hGL2
    _ ≤ ENNReal.ofReal μ * I * mixL2L1Line F := hG2
    _ ≤ _ := by
        have hIt : I = ENNReal.ofReal I.toReal :=
          (ENNReal.ofReal_toReal lintegral_win_sq_ne_top).symm
        rw [hIt, ← ENNReal.ofReal_mul hμ.le, ENNReal.toReal_ofReal ENNReal.toReal_nonneg,
          mul_comm μ]
        gcongr
        linarith

end Slab

/-! ## B2: Bernstein in `x₂` along a line -/

/-- (B2) Bernstein in `x₂` for a box-kernel convolution, sup over the line `x₁ ↦ (x₁, a, b)`:
`‖K ∗ H‖²_{L²_{x₁}}(a,b) ≤ l ‖k₂‖₂² ‖k₁‖₁² ‖H‖²_{L²(plane at height b)}`. -/
theorem lintegral_line_planeConv_scaleK_le {μ l : ℝ} (hμ : 0 < μ) (hl : 0 < l) {k1 k2 : ℝ → ℂ}
    (_hk1 : Integrable k1) (_hk2 : MemLp k2 2) (hk1m : Measurable k1) (hk2m : Measurable k2)
    {H : R3 → ℂ} (hH : Measurable H) (a b : ℝ) :
    ∫⁻ s, ‖planeConv (scaleK μ l k1 k2) H (lpt s a b)‖ₑ ^ 2 ≤
      ENNReal.ofReal l * (∫⁻ t, ‖k2 t‖ₑ ^ 2) * (∫⁻ t, ‖k1 t‖ₑ) ^ 2 * sliceP 2 H (hgt b) := by
  obtain ⟨w1, hw1⟩ : ∃ w1 : ℝ → ℝ≥0∞, w1 = fun s => ‖(μ : ℂ) * k1 (μ * s)‖ₑ := ⟨_, rfl⟩
  obtain ⟨w2, hw2⟩ : ∃ w2 : ℝ → ℝ≥0∞, w2 = fun t => ‖(l : ℂ) * k2 (l * t)‖ₑ := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : ℝ → ℝ → ℝ≥0∞, h = fun u t => ‖H (lpt u t b)‖ₑ := ⟨_, rfl⟩
  have hw1m : Measurable w1 := by
    rw [hw1]; exact (measurable_const.mul (hk1m.comp (measurable_const_mul μ))).eNorm
  have hw2m : Measurable w2 := by
    rw [hw2]; exact (measurable_const.mul (hk2m.comp (measurable_const_mul l))).eNorm
  have hhm : Measurable (Function.uncurry h) := by
    rw [hh]; exact hH.eNorm.comp (continuous_lpt_uncurry b).measurable
  have hh2 : ∀ u v, Measurable fun t => h u (v - t) := fun u v =>
    hhm.comp (measurable_const.prodMk (measurable_const.sub measurable_id))
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ → ℝ≥0∞, Q = fun u => ∫⁻ t, h u t ^ 2 := ⟨_, rfl⟩
  have hQm : Measurable Q := by rw [hQ]; exact (hhm.pow_const 2).lintegral_prod_right'
  obtain ⟨W1, hW1d⟩ : ∃ W1, W1 = ∫⁻ t, w1 t := ⟨_, rfl⟩
  obtain ⟨W2, hW2d⟩ : ∃ W2, W2 = ∫⁻ t, w2 t ^ 2 := ⟨_, rfl⟩
  -- pointwise bound by the iterated kernel integral
  have hA : ∀ s, ‖planeConv (scaleK μ l k1 k2) H (lpt s a b)‖ₑ ≤
      ∫⁻ y1, w1 y1 * ∫⁻ y2, w2 y2 * h (s - y1) (a - y2) := by
    intro s
    refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq ?_)
    have hm : Measurable fun y : ℝ × ℝ => ‖scaleK μ l k1 k2 y * H (lpt s a b - pl y)‖ₑ :=
      ((measurable_scaleK hk1m hk2m).mul (hH.comp (measurable_const.sub measurable_pl))).eNorm
    rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
      lintegral_prod _ hm.aemeasurable]
    congr 1; funext y1
    have hm2 : Measurable fun y2 => w2 y2 * h (s - y1) (a - y2) := hw2m.mul (hh2 _ _)
    rw [← lintegral_const_mul _ hm2]
    congr 1; funext y2
    simp only [scaleK, lpt_sub_pl, eNorm_mul, hw1, hw2, hh]
    ring
  have hX : ∀ s y1, (∫⁻ y2, w2 y2 * h (s - y1) (a - y2)) ^ 2 ≤ W2 * Q (s - y1) := by
    intro s y1
    refine (sq_lintegral_mul_le hw2m.aemeasurable (hh2 _ _).aemeasurable).trans (le_of_eq ?_)
    rw [hW2d, hQ]
    congr 1
    exact lintegral_sub_left_eq_self (fun t => h (s - y1) t ^ 2) a
  have hXm : ∀ s, Measurable fun y1 => ∫⁻ y2, w2 y2 * h (s - y1) (a - y2) := by
    intro s
    exact ((hw2m.comp measurable_snd).mul (hhm.comp ((measurable_const.sub measurable_fst).prodMk
      (measurable_const.sub measurable_snd)))).lintegral_prod_right'
  have hPm : Measurable (Function.uncurry fun s y1 : ℝ => w1 y1 * Q (s - y1)) :=
    (hw1m.comp measurable_snd).mul (hQm.comp (measurable_fst.sub measurable_snd))
  have hC : ∀ s, ‖planeConv (scaleK μ l k1 k2) H (lpt s a b)‖ₑ ^ 2 ≤
      W1 * (W2 * ∫⁻ y1, w1 y1 * Q (s - y1)) := by
    intro s
    calc ‖planeConv (scaleK μ l k1 k2) H (lpt s a b)‖ₑ ^ 2
        ≤ (∫⁻ y1, w1 y1 * ∫⁻ y2, w2 y2 * h (s - y1) (a - y2)) ^ 2 :=
          pow_le_pow_left₀ bot_le (hA s) 2
      _ ≤ W1 * ∫⁻ y1, w1 y1 * (∫⁻ y2, w2 y2 * h (s - y1) (a - y2)) ^ 2 := by
          rw [hW1d]; exact sq_lintegral_mul_le_weighted hw1m.aemeasurable (hXm s).aemeasurable
      _ ≤ W1 * ∫⁻ y1, w1 y1 * (W2 * Q (s - y1)) := by
          gcongr with y1; exact hX s y1
      _ = W1 * (W2 * ∫⁻ y1, w1 y1 * Q (s - y1)) := by
          have hm3 : Measurable fun y1 => w1 y1 * Q (s - y1) :=
            hw1m.mul (hQm.comp (measurable_const.sub measurable_id))
          rw [← lintegral_const_mul _ hm3]
          congr 2; funext y1; ring
  have hW1 : W1 = ∫⁻ t, ‖k1 t‖ₑ := by
    rw [hW1d, hw1]
    have := lintegral_scale1 hμ zero_le_one hk1m
    simp only [ENNReal.rpow_one, sub_self, ENNReal.rpow_zero, one_mul] at this
    exact this
  have hW2 : W2 = ENNReal.ofReal l * ∫⁻ t, ‖k2 t‖ₑ ^ 2 := by
    rw [hW2d, hw2]
    have := lintegral_scale1 hl zero_le_two hk2m
    rw [show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.rpow_one] at this
    simp only [ENNReal.rpow_two] at this
    exact this
  have hS : ∫⁻ u, Q u = sliceP 2 H (hgt b) := by
    rw [hQ, hh]
    unfold sliceP
    simp_rw [hgt_sub_pl_eq, ENNReal.rpow_two]
    have hg : Measurable fun y : ℝ × ℝ => ‖H (lpt y.1 y.2 b)‖ₑ ^ 2 :=
      (hH.eNorm.comp (continuous_lpt_uncurry b).measurable).pow_const 2
    have hn := lintegral_neg_eq_self (fun y : ℝ × ℝ => ‖H (lpt y.1 y.2 b)‖ₑ ^ 2) (μ := volume)
    simp only [Prod.fst_neg, Prod.snd_neg] at hn
    rw [hn, show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
      lintegral_prod _ hg.aemeasurable]
  calc ∫⁻ s, ‖planeConv (scaleK μ l k1 k2) H (lpt s a b)‖ₑ ^ 2
      ≤ ∫⁻ s, W1 * (W2 * ∫⁻ y1, w1 y1 * Q (s - y1)) := lintegral_mono hC
    _ = W1 * (W2 * ∫⁻ s, ∫⁻ y1, w1 y1 * Q (s - y1)) := by
        have hm5 : Measurable fun s => ∫⁻ y1, w1 y1 * Q (s - y1) := hPm.lintegral_prod_right'
        rw [lintegral_const_mul _ (hm5.const_mul _), lintegral_const_mul _ hm5]
    _ = W1 * (W2 * ∫⁻ y1, ∫⁻ s, w1 y1 * Q (s - y1)) := by
        rw [lintegral_lintegral_swap hPm.aemeasurable]
    _ = W1 * (W2 * ∫⁻ y1, w1 y1 * ∫⁻ s, Q s) := by
        congr 2; congr 1; funext y1
        have hm4 : Measurable fun s => Q (s - y1) := hQm.comp (measurable_id.sub measurable_const)
        rw [lintegral_const_mul _ hm4,
          lintegral_sub_right_eq_self Q y1]
    _ = _ := by
        rw [lintegral_mul_const _ hw1m, hS, hW2, ← hW1d, hW1]
        ring

end MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaWeight3D
