/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticPhaseGs3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticAmpProd3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroAmp3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticAqPieces3D
public import MathlibExt.Analysis.Scattering.HabermanAvgAqGood3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticGaugeCurl3D
public import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars

/-!
# Unbounded magnetic stability: the A2-4 amplitude norms

The frozen statement `a2/A2_4_NORMS_FREEZE.md`: for the amplitude
`a = e^{−2πi⟨x, rUe₃⟩} χ e^{−iΦ}`, `Φ = cauchyPhase (U(e₁+ie₂)) (ψ ∑ⱼ ζⱼ Re P_{≤N}Aⱼ)`,
the `L²`, `L⁶`, `Ḣ¹` and `M(a)` bounds, the cut `b = ψ' a` as a Lemma aq amplitude, and its
`ampNorm`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticA2AmpNorms3D

open MeasureTheory Metric
open scoped ENNReal FourierTransform ContDiff SchwartzMap
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPhase3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanDyadicSlob3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticFrameAvg3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticEskinRalston3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticPhaseGs3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJIdentity3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroAmp3D
open MathlibExt.Analysis.Scattering.HabermanAvgAqGood3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticAqPieces3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! ### Smoothness -/

/-- `P_{≤N}A` is smooth (its Fourier transform has compact support). -/
theorem contDiff_lpLow {N : ℝ} (hN : 0 < N) {A : R3 → ℂ} (hA : Integrable A) :
    ContDiff ℝ ∞ (lpLow N A) := by
  set F : R3 → ℂ := fun ξ => bumpF (N⁻¹ • ξ) * 𝓕 A ξ with hF
  have hFc : Continuous F := (contDiff_bumpF.continuous.comp (continuous_const_smul _)).mul
    (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (by exact continuous_inner) hA)
  have hFs : HasCompactSupport F :=
    (hasCompactSupport_bumpF.comp_smul (inv_ne_zero hN.ne')).mul_right
  have : lpLow N A = fun x => 𝓕 F (-x) := funext fun x => Real.fourierInv_eq_fourier_neg _ x
  rw [this]
  refine (Real.contDiff_fourier fun n _ => ?_).comp contDiff_neg
  exact ((continuous_norm.pow n).mul hFc.norm).integrable_of_hasCompactSupport
    (hFs.norm.mul_left)

/-- The smoothed frame datum `gs = ψ ∑ⱼ ζⱼ Re P_{≤N}Aⱼ` (`= gsOf ψ U N P`). -/
def gsOne (ψ : R3 → ℂ) (N : ℝ) (U : Rot) (P : MagPot) : R3 → ℂ := gsOf ψ U N P

theorem gsOne_apply (ψ : R3 → ℂ) (N : ℝ) (U : Rot) (P : MagPot) (x : R3) :
    gsOne ψ N U P x = ψ x * ∑ j, rotFrameZ U j * ((lpLow N (fun y => (P.A j y : ℂ)) x).re : ℂ) :=
  rfl

theorem contDiff_gsOne {ψ : R3 → ℂ} (hψ : ContDiff ℝ ∞ ψ) {N : ℝ} (hN : 0 < N) (U : Rot)
    {P : MagPot} (hA : ∀ j, Integrable (fun y => (P.A j y : ℂ))) :
    ContDiff ℝ ∞ (gsOne ψ N U P) := by
  have : gsOne ψ N U P = fun x => ψ x * ∑ j, rotFrameZ U j *
      ((lpLow N (fun y => (P.A j y : ℂ)) x).re : ℂ) := rfl
  rw [this]
  refine hψ.mul (ContDiff.sum fun j _ => contDiff_const.mul ?_)
  exact Complex.ofRealCLM.contDiff.comp (Complex.reCLM.contDiff.comp (contDiff_lpLow hN (hA j)))

theorem hasCompactSupport_gsOne {ψ : R3 → ℂ} (hψ : HasCompactSupport ψ) (N : ℝ) (U : Rot)
    (P : MagPot) : HasCompactSupport (gsOne ψ N U P) :=
  hψ.mul_right

/-- The phase `Φ = cauchyPhase ζ gs`. -/
def habPhase (ψ : R3 → ℂ) (N : ℝ) (U : Rot) (P : MagPot) : R3 → ℂ :=
  cauchyPhase (rotFrameZ U) (gsOne ψ N U P)

theorem contDiff_habPhase {ψ : R3 → ℂ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    {N : ℝ} (hN : 0 < N) (U : Rot) {P : MagPot} (hA : ∀ j, Integrable (fun y => (P.A j y : ℂ))) :
    ContDiff ℝ ∞ (habPhase ψ N U P) :=
  contDiff_cauchyPhase (isUnitCR_rotFrameZ U) (contDiff_gsOne hψ hN U hA)
    (hasCompactSupport_gsOne hψc N U P)

theorem contDiff_jKer (r : ℝ) (U : Rot) : ContDiff ℝ ∞ (jKer r U) := by
  unfold jKer
  refine Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp ?_).mul contDiff_const)
  exact contDiff_const.mul (contDiff_id.inner ℝ contDiff_const)

/-- The amplitude as a function. -/
def habAmpF (χ ψ : R3 → ℂ) (N : ℝ) (U : Rot) (P : MagPot) (r : ℝ) (x : R3) : ℂ :=
  jKer r U x * (χ x * Complex.exp (-Complex.I * habPhase ψ N U P x))

theorem contDiff_habAmpF {χ ψ : R3 → ℂ} (hχ : ContDiff ℝ ∞ χ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) {N : ℝ} (hN : 0 < N) (U : Rot) {P : MagPot}
    (hA : ∀ j, Integrable (fun y => (P.A j y : ℂ))) (r : ℝ) :
    ContDiff ℝ ∞ (habAmpF χ ψ N U P r) :=
  (contDiff_jKer r U).mul (hχ.mul (Complex.contDiff_exp.comp
    (contDiff_const.mul (contDiff_habPhase hψ hψc hN U hA))))

theorem hasCompactSupport_habAmpF {χ : R3 → ℂ} (hχc : HasCompactSupport χ) (ψ : R3 → ℂ) (N : ℝ)
    (U : Rot) (P : MagPot) (r : ℝ) : HasCompactSupport (habAmpF χ ψ N U P r) :=
  (hχc.mul_right (f' := fun x => Complex.exp (-Complex.I * habPhase ψ N U P x))).mul_left
    (f := jKer r U)

open Classical in
/-- The amplitude `a₁ = e^{−2πi⟨x, rUe₃⟩} χ e^{−iΦ}` as a Schwartz map (`0` off the
hypotheses). -/
def habAmp (χ ψ : 𝓢(R3, ℂ)) (N : ℝ) (U : Rot) (P : MagPot) (r : ℝ) : 𝓢(R3, ℂ) :=
  if h : HasCompactSupport (χ : R3 → ℂ) ∧ HasCompactSupport (ψ : R3 → ℂ) ∧ 0 < N ∧
      ∀ j, Integrable (fun y => (P.A j y : ℂ)) then
    (hasCompactSupport_habAmpF h.1 ψ N U P r).toSchwartzMap
      (contDiff_habAmpF (χ.smooth ⊤) (ψ.smooth ⊤) h.2.1 h.2.2.1 U h.2.2.2 r)
  else 0

theorem habAmp_apply {χ ψ : 𝓢(R3, ℂ)} (hχc : HasCompactSupport (χ : R3 → ℂ))
    (hψc : HasCompactSupport (ψ : R3 → ℂ)) {N : ℝ} (hN : 0 < N) (U : Rot) {P : MagPot}
    (hA : ∀ j, Integrable (fun y => (P.A j y : ℂ))) (r : ℝ) (x : R3) :
    habAmp χ ψ N U P r x =
      jKer r U x * (χ x * Complex.exp (-Complex.I * cauchyPhase (rotFrameZ U)
        (gsOne ψ N U P) x)) := by
  unfold habAmp
  split_ifs with h
  · rfl
  · exact absurd ⟨hχc, hψc, hN, hA⟩ h

theorem coe_habAmp {χ ψ : 𝓢(R3, ℂ)} (hχc : HasCompactSupport (χ : R3 → ℂ))
    (hψc : HasCompactSupport (ψ : R3 → ℂ)) {N : ℝ} (hN : 0 < N) (U : Rot) {P : MagPot}
    (hA : ∀ j, Integrable (fun y => (P.A j y : ℂ))) (r : ℝ) :
    (habAmp χ ψ N U P r : R3 → ℂ) = habAmpF χ ψ N U P r :=
  funext (habAmp_apply hχc hψc hN U hA r)

/-! ### Pointwise derivative bounds -/

theorem norm_iteratedFDeriv_cexp (i : ℕ) (z : ℂ) :
    ‖iteratedFDeriv ℝ i Complex.exp z‖ = ‖Complex.exp z‖ := by
  have h := ContDiffAt.restrictScalars_iteratedFDeriv (𝕜 := ℝ)
    ((Complex.contDiff_exp (𝕜 := ℂ) (n := (i : WithTop ℕ∞))).contDiffAt (x := z))
  rw [← h, Function.comp_apply, ContinuousMultilinearMap.norm_restrictScalars,
    norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, Complex.iter_deriv_exp]

theorem norm_iteratedFDeriv_one_clm (T : R3 →L[ℝ] ℂ) (x : R3) :
    ‖iteratedFDeriv ℝ 1 T x‖ = ‖T‖ := by
  rw [norm_iteratedFDeriv_one, T.fderiv]

theorem norm_iteratedFDeriv_two_clm (T : R3 →L[ℝ] ℂ) (x : R3) :
    ‖iteratedFDeriv ℝ 2 T x‖ = 0 := by
  rw [← norm_iteratedFDeriv_fderiv (n := 1)]
  have : fderiv ℝ T = fun _ => T := funext fun _ => T.fderiv
  rw [this, iteratedFDeriv_const_of_ne one_ne_zero]
  simp

/-- Leibniz with geometric bounds: if `‖Dⁱf‖ ≤ M_f Lⁱ` and `‖Dⁱg‖ ≤ M_g Lⁱ` for `i ≤ n`, then
`‖Dⁱ(fg)‖ ≤ 2ⁿ M_f M_g Lⁱ`. -/
theorem norm_iteratedFDeriv_mul_le_geom {f g : R3 → ℂ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (x : R3) {Mf Mg L : ℝ} (hL : 0 ≤ L) {n : ℕ}
    (hfx : ∀ i ≤ n, ‖iteratedFDeriv ℝ i f x‖ ≤ Mf * L ^ i)
    (hgx : ∀ i ≤ n, ‖iteratedFDeriv ℝ i g x‖ ≤ Mg * L ^ i) :
    ∀ i ≤ n, ‖iteratedFDeriv ℝ i (fun y => f y * g y) x‖ ≤ 2 ^ n * (Mf * Mg) * L ^ i := by
  intro i hi
  have hMf : 0 ≤ Mf := by
    have := (norm_nonneg _).trans (hfx 0 (Nat.zero_le _)); simpa using this
  have hMg : 0 ≤ Mg := by
    have := (norm_nonneg _).trans (hgx 0 (Nat.zero_le _)); simpa using this
  refine (norm_iteratedFDeriv_mul_le hf hg x (mod_cast le_top)).trans ?_
  calc ∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ) * ‖iteratedFDeriv ℝ k f x‖ *
        ‖iteratedFDeriv ℝ (i - k) g x‖
      ≤ ∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ) * (Mf * L ^ k) * (Mg * L ^ (i - k)) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk' : k ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
        have h1 := hfx k (hk'.trans hi)
        have h2 := hgx (i - k) ((Nat.sub_le _ _).trans hi)
        gcongr
    _ = (∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ)) * (Mf * Mg) * L ^ i := by
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk' : k ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
        have : L ^ i = L ^ k * L ^ (i - k) := by rw [← pow_add, Nat.add_sub_cancel' hk']
        rw [this]; ring
    _ = 2 ^ i * (Mf * Mg) * L ^ i := by
        rw [← Nat.cast_sum, Nat.sum_range_choose]; push_cast; ring
    _ ≤ 2 ^ n * (Mf * Mg) * L ^ i := by
        gcongr
        norm_num

/-- Faà di Bruno for `e^G`: `‖Dⁿ e^G‖ ≤ n! |e^G| Dⁿ` when `‖DⁱG‖ ≤ Dⁱ`, `1 ≤ i ≤ n`. -/
theorem norm_iteratedFDeriv_cexp_comp_le {G : R3 → ℂ} (hG : ContDiff ℝ ∞ G) (x : R3) {n : ℕ}
    {D : ℝ} (hD : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i G x‖ ≤ D ^ i) :
    ‖iteratedFDeriv ℝ n (fun y => Complex.exp (G y)) x‖ ≤
      n.factorial * ‖Complex.exp (G x)‖ * D ^ n :=
  norm_iteratedFDeriv_comp_le (g := Complex.exp) Complex.contDiff_exp hG (mod_cast le_top) x
    (fun i _ => (norm_iteratedFDeriv_cexp i _).le) hD

/-- The phase of `jKer` as a real-linear map. -/
def jLin (r : ℝ) (U : Rot) : R3 →L[ℝ] ℂ :=
  (-(2 * Real.pi)) • (Complex.I • (Complex.ofRealCLM.comp (innerSL ℝ (r • rotU U (bv 2)))))

theorem jKer_eq_exp_jLin (r : ℝ) (U : Rot) :
    jKer r U = fun y => Complex.exp (jLin r U y) := by
  funext y
  simp only [jKer, jLin, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, Complex.ofRealCLM_apply, real_inner_comm y]
  congr 1
  simp only [smul_eq_mul, Complex.real_smul]
  push_cast; ring

theorem norm_jLin_le (r : ℝ) (U : Rot) : ‖jLin r U‖ ≤ 2 * Real.pi * |r| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
  simp only [jLin, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, Complex.ofRealCLM_apply]
  rw [norm_smul, norm_smul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
  have h1 : ‖r • rotU U (bv 2)‖ = |r| := by
    rw [norm_smul, LinearIsometryEquiv.norm_map, norm_bv, mul_one, Real.norm_eq_abs]
  have := abs_real_inner_le_norm (r • rotU U (bv 2)) y
  rw [h1] at this
  calc 2 * Real.pi * |inner ℝ (r • rotU U (bv 2)) y| ≤ 2 * Real.pi * (|r| * ‖y‖) := by gcongr
    _ = _ := by ring

/-- **The pointwise bound**: for `n ≤ 2`, if `‖DⁱΦ(x)‖ ≤ D_Φⁱ` (`1 ≤ i ≤ n`), `|e^{−iΦ(x)}| ≤ e`,
`‖Dⁱχ(x)‖ ≤ S_χ` (`i ≤ n`) and `|r| ≤ ρ`, then `‖Dⁿa(x)‖ ≤ 64 S_χ e ((1+2πρ)(1+D_Φ))ⁿ`. -/
theorem norm_iteratedFDeriv_habAmpF_le {χ ψ : R3 → ℂ} (hχ : ContDiff ℝ ∞ χ)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) {N : ℝ} (hN : 0 < N) (U : Rot)
    {P : MagPot} (hA : ∀ j, Integrable (fun y => (P.A j y : ℂ))) {r ρ : ℝ} (hr : |r| ≤ ρ)
    (x : R3) {n : ℕ} (hn : n ≤ 2) {e Dφ Sχ : ℝ} (hDφ : 0 ≤ Dφ)
    (he : ‖Complex.exp (-Complex.I * habPhase ψ N U P x)‖ ≤ e)
    (hΦ : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i (habPhase ψ N U P) x‖ ≤ Dφ ^ i)
    (hSχ : ∀ i ≤ n, ‖iteratedFDeriv ℝ i χ x‖ ≤ Sχ) :
    ‖iteratedFDeriv ℝ n (habAmpF χ ψ N U P r) x‖ ≤
      64 * Sχ * e * ((1 + 2 * Real.pi * ρ) * (1 + Dφ)) ^ n := by
  have hρ : 0 ≤ ρ := (abs_nonneg r).trans hr
  set L := (1 + 2 * Real.pi * ρ) * (1 + Dφ) with hLdef
  have hL1 : 1 ≤ L := one_le_mul_of_one_le_of_one_le (by nlinarith [Real.pi_pos]) (by linarith)
  have hL0 : 0 ≤ L := zero_le_one.trans hL1
  have hLi : ∀ i : ℕ, 1 ≤ L ^ i := fun i => one_le_pow₀ hL1
  have he0 : 0 ≤ e := (norm_nonneg _).trans he
  have hS0 : 0 ≤ Sχ := by
    have := (norm_nonneg _).trans (hSχ 0 (Nat.zero_le _)); simpa using this
  have hpρ : 0 ≤ 2 * Real.pi * ρ := by positivity
  have hDL : Dφ ≤ L := by rw [hLdef]; nlinarith [mul_nonneg hpρ hDφ]
  have hρL : 2 * Real.pi * ρ ≤ L := by rw [hLdef]; nlinarith [mul_nonneg hpρ hDφ]
  have hfac : ∀ i ≤ n, (i.factorial : ℝ) ≤ 2 := fun i hi => by
    interval_cases n <;> interval_cases i <;> norm_num [Nat.factorial]
  have hΦc := contDiff_habPhase hψ hψc hN U hA
  -- the plane wave
  have hJ : ∀ i ≤ n, ‖iteratedFDeriv ℝ i (jKer r U) x‖ ≤ 2 * L ^ i := by
    intro i hi
    have hT : ContDiff ℝ ∞ (jLin r U) := (jLin r U).contDiff
    rw [jKer_eq_exp_jLin]
    have hb := norm_iteratedFDeriv_cexp_comp_le (G := jLin r U) hT x (n := i)
      (D := 2 * Real.pi * ρ) fun k hk1 hki => by
        have hk2 : k ≤ 2 := hki.trans (hi.trans hn)
        interval_cases k
        · rw [norm_iteratedFDeriv_one_clm, pow_one]
          exact (norm_jLin_le r U).trans (by gcongr)
        · rw [norm_iteratedFDeriv_two_clm]; positivity
    have h1 : ‖Complex.exp (jLin r U x)‖ = 1 := by
      rw [← norm_jKer r U x, jKer_eq_exp_jLin]
    rw [h1, mul_one] at hb
    exact hb.trans (mul_le_mul (hfac i hi) (pow_le_pow_left₀ hpρ hρL i)
      (by positivity) (by norm_num))
  -- the cut-off
  have hX : ∀ i ≤ n, ‖iteratedFDeriv ℝ i χ x‖ ≤ Sχ * L ^ i := fun i hi =>
    (hSχ i hi).trans (le_mul_of_one_le_right hS0 (hLi i))
  -- the phase factor
  have hGc : ContDiff ℝ ∞ (fun y => -Complex.I * habPhase ψ N U P y) := contDiff_const.mul hΦc
  have hE : ∀ i ≤ n, ‖iteratedFDeriv ℝ i
      (fun y => Complex.exp (-Complex.I * habPhase ψ N U P y)) x‖ ≤ (2 * e) * L ^ i := by
    intro i hi
    have hb := norm_iteratedFDeriv_cexp_comp_le hGc x (n := i) (D := Dφ) fun k hk1 hki => by
      have : iteratedFDeriv ℝ k (fun y => -Complex.I * habPhase ψ N U P y) x =
          (-Complex.I) • iteratedFDeriv ℝ k (habPhase ψ N U P) x := by
        rw [show (fun y => -Complex.I * habPhase ψ N U P y) =
          fun y => (-Complex.I) • habPhase ψ N U P y from rfl]
        exact iteratedFDeriv_const_smul_apply' (hΦc.contDiffAt.of_le (mod_cast le_top))
      rw [this, norm_smul, norm_neg, Complex.norm_I, one_mul]
      exact hΦ k hk1 (hki.trans hi)
    exact hb.trans (mul_le_mul (mul_le_mul (hfac i hi) he (norm_nonneg _) (by norm_num))
      (pow_le_pow_left₀ hDφ hDL i) (by positivity) (by positivity))
  have hXE := norm_iteratedFDeriv_mul_le_geom hχ (Complex.contDiff_exp.comp hGc) x hL0 hX hE
  have hA' := norm_iteratedFDeriv_mul_le_geom (contDiff_jKer r U)
    (hχ.mul (Complex.contDiff_exp.comp hGc)) x hL0 hJ hXE n le_rfl
  have h2n : (2 : ℝ) ^ n ≤ 4 := by interval_cases n <;> norm_num
  calc ‖iteratedFDeriv ℝ n (habAmpF χ ψ N U P r) x‖
      ≤ 2 ^ n * (2 * (2 ^ n * (Sχ * (2 * e)))) * L ^ n := hA'
    _ ≤ 4 * (2 * (4 * (Sχ * (2 * e)))) * L ^ n := by gcongr
    _ = 64 * Sχ * e * L ^ n := by ring

/-! ### The phase factor for one potential -/

/-- The zero potential. -/
def zeroPot : MagPot := ⟨fun _ _ => 0, 0, 0⟩

theorem lpLow_zeroPot {N : ℝ} (hN : 0 < N) (j : Fin 3) (x : R3) :
    lpLow N (fun y => (zeroPot.A j y : ℂ)) x = 0 := by
  have h0 : (fun y => (zeroPot.A j y : ℂ)) = fun _ => (0 : ℂ) := by
    funext y; simp [zeroPot]
  rw [h0, lpLow_eq_conv hN (A := fun _ => (0 : ℂ)) (integrable_zero R3 ℂ volume)]
  simp

theorem slobNorm_zeroPot (s : ℝ) (j : Fin 3) : slobNorm s (fun y => (zeroPot.A j y : ℂ)) = 0 := by
  have h0 : (fun y => (zeroPot.A j y : ℂ)) = fun _ => (0 : ℂ) := by
    funext y; simp [zeroPot]
  rw [h0, slobNorm]
  simp

/-- `|e^{−iΦ}| ≤ e^{C D}`, `D = ∑ⱼ ‖Aⱼ‖_{s,3}`, for one potential. -/
theorem norm_exp_habPhase_le {s : ℝ} (hs : 1 / 3 < s) (hs1 : s < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ψ : R3 → ℂ), Measurable ψ → (∀ x, ‖ψ x‖ ≤ 1) →
      (∀ x, 1 < ‖x‖ → ψ x = 0) → ∀ (U : Rot) (N : ℝ), 1 ≤ N → ∀ (P : MagPot),
      (∀ j, Integrable (fun y => (P.A j y : ℂ))) → (∀ j, Measurable (P.A j)) →
      (∀ j, slobNorm s (fun y => (P.A j y : ℂ)) ≠ ⊤) → ∀ x,
        ‖Complex.exp (-Complex.I * habPhase ψ N U P x)‖ ≤
          Real.exp (C * ∑ j, (slobNorm s (fun y => (P.A j y : ℂ))).toReal) := by
  obtain ⟨C, hC, h⟩ := norm_exp_cauchyPhase_gs_le hs hs1
  refine ⟨C, hC, fun ψ hψm hψ hψ0 U N hN P hi hm ht x => ?_⟩
  have hN0 : 0 < N := by linarith
  have hi0 : ∀ j, Integrable (fun y => (zeroPot.A j y : ℂ)) := fun j => by
    have h0 : (fun y => (zeroPot.A j y : ℂ)) = fun _ => (0 : ℂ) := by funext y; simp [zeroPot]
    rw [h0]; exact integrable_zero _ _ _
  have hm0 : ∀ j, Measurable (zeroPot.A j) := fun j => measurable_const
  have ht0 : ∀ j, slobNorm s (fun y => (zeroPot.A j y : ℂ)) ≠ ⊤ := fun j => by
    rw [slobNorm_zeroPot]; exact ENNReal.zero_ne_top
  have H := h ψ hψm hψ hψ0 U N hN P zeroPot hi hi0 hm hm0 ht ht0 x
  have hg : (fun x => ψ x * ∑ j, rotFrameZ U j * ((lpLow N (fun y => (P.A j y : ℂ)) x).re : ℂ) -
      ψ x * ∑ j, rotFrameZ U j * ((lpLow N (fun y => (zeroPot.A j y : ℂ)) x).re : ℂ)) =
      gsOne ψ N U P := by
    funext y; simp [gsOne_apply, lpLow_zeroPot hN0]
  simp only [hg, slobNorm_zeroPot, ENNReal.toReal_zero, add_zero] at H
  rw [neg_mul]; exact H

/-- `χ = 1` on `closedBall 0 2` and `tsupport χ ⊆ closedBall 0 Rχ` force `2 ≤ Rχ`. -/
theorem two_le_of_cut {χ : R3 → ℂ} {Rχ : ℝ} (hχ1 : ∀ x ∈ closedBall (0 : R3) 2, χ x = 1)
    (hχs : tsupport χ ⊆ closedBall 0 Rχ) : 2 ≤ Rχ := by
  set x : R3 := (2 : ℝ) • bv 0
  have hx : ‖x‖ = 2 := by simp [x, norm_smul, norm_bv]
  have h1 : χ x = 1 := hχ1 x (by simp [hx])
  have h2 : x ∈ tsupport χ := subset_tsupport _ (by simp [Function.mem_support, h1])
  have := hχs h2
  rw [mem_closedBall, dist_zero_right, hx] at this
  exact this

/-- `‖f‖_{L^p(μ)} ≤ μ(univ)^{1/p} K` for `|f| ≤ K`, in real numbers. -/
theorem toReal_eLpNorm_le_of_bound {μ : Measure R3} [IsFiniteMeasure μ] {f : R3 → ℂ}
    (hf : AEStronglyMeasurable f μ) (p : ℝ≥0∞) {K : ℝ} (hK : 0 ≤ K) (h : ∀ x, ‖f x‖ ≤ K) :
    (eLpNorm f p μ).toReal ≤ (μ Set.univ ^ p.toReal⁻¹).toReal * K := by
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  refine (eLpNorm_le_of_ae_bound hf (Filter.Eventually.of_forall h)).trans ?_
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal]
  exact ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top _ _)

/-- `‖f‖_{L²(ν)} ≤ K (ν(univ)^{1/2} + ‖g‖_{L²(ν)})` when `|f| ≤ K (1 + g)`. -/
theorem eLpNorm_two_le_affine {ν : Measure R3} [IsFiniteMeasure ν] {E : Type*}
    [NormedAddCommGroup E] {f : R3 → E}
    (hf : AEStronglyMeasurable f ν) {g : R3 → ℝ} (hg0 : ∀ x, 0 ≤ g x)
    (hgm : AEStronglyMeasurable g ν) (hgt : eLpNorm g 2 ν ≠ ⊤) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ x, ‖f x‖ ≤ K * (1 + g x)) :
    eLpNorm f 2 ν ≤ ENNReal.ofReal (K * ((ν Set.univ ^ (2 : ℝ≥0∞).toReal⁻¹).toReal +
      (eLpNorm g 2 ν).toReal)) := by
  have hc : (ν Set.univ ^ (2 : ℝ≥0∞).toReal⁻¹) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top _ _)
  calc eLpNorm f 2 ν ≤ eLpNorm (fun x => K + K * g x) 2 ν :=
        eLpNorm_mono_real hf fun x => by have := h x; linarith
    _ ≤ eLpNorm (fun _ => K) 2 ν + eLpNorm (fun x => K * g x) 2 ν :=
        eLpNorm_add_le (f := fun _ => K) (g := fun x => K * g x) (by norm_num)
    _ ≤ ν Set.univ ^ (2 : ℝ≥0∞).toReal⁻¹ * ENNReal.ofReal K +
          ENNReal.ofReal K * eLpNorm g 2 ν := by
        gcongr
        · exact eLpNorm_le_of_ae_bound aestronglyMeasurable_const
            (Filter.Eventually.of_forall fun _ => by rw [Real.norm_of_nonneg hK])
        · rw [show (fun x => K * g x) = K • g from rfl, eLpNorm_const_smul,
            ← ofReal_norm, Real.norm_of_nonneg hK]
    _ = _ := by
        rw [ENNReal.ofReal_mul hK, ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal hc, ENNReal.ofReal_toReal hgt]
        ring

/-- `M(a) ≤ 2‖a‖₂² + 2∑ⱼ‖∂ⱼa‖₂²` for compactly supported Schwartz `a` (Plancherel). -/
theorem ampM_le {a : 𝓢(R3, ℂ)} (hac : HasCompactSupport (a : R3 → ℂ)) :
    ampM a ≤ 2 * eLpNorm (a : R3 → ℂ) 2 volume ^ 2 +
      ∑ j, 2 * eLpNorm (pd j a) 2 volume ^ 2 := by
  have hsm : ContDiff ℝ ∞ (a : R3 → ℂ) := a.smooth ⊤
  have hpdc : ∀ j, Continuous (pd j a) := fun j =>
    (hsm.continuous_fderiv (by simp)).clm_apply continuous_const
  have hpds : ∀ j, HasCompactSupport (pd j a) := fun j =>
    hac.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single j 1)
  have hpdi : ∀ j, Integrable (pd j a) := fun j =>
    (hpdc j).integrable_of_hasCompactSupport (hpds j)
  have hpd2 : ∀ j, MemLp (pd j a) 2 := fun j => (hpdc j).memLp_of_hasCompactSupport (hpds j)
  have hFa : Continuous (𝓕 (a : R3 → ℂ)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (by exact continuous_inner) a.integrable
  have hFj : ∀ j, Continuous (𝓕 (pd j a)) := fun j =>
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (by exact continuous_inner) (hpdi j)
  -- pointwise
  have hpt : ∀ ξ, ENNReal.ofReal ((1 + ‖freq ξ‖) ^ 2) * ‖(𝓕 a : 𝓢(R3, ℂ)) ξ‖ₑ ^ 2 ≤
      2 * ‖𝓕 (a : R3 → ℂ) ξ‖ₑ ^ 2 + ∑ j, 2 * ‖𝓕 (pd j a) ξ‖ₑ ^ 2 := by
    intro ξ
    have hj : ∀ j, ‖𝓕 (pd j a) ξ‖ = 2 * Real.pi * |ξ j| * ‖𝓕 (a : R3 → ℂ) ξ‖ := fun j => by
      rw [UnboundedMagneticStability3D.fourier_pd hsm hac j ξ]
      simp only [norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_ofNat,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_one]
    have hfq : ‖freq ξ‖ ^ 2 = ∑ j, (2 * Real.pi) ^ 2 * (ξ j) ^ 2 := by
      rw [freq, norm_smul, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum,
        Real.norm_of_nonneg (by positivity)]
      simp [Real.norm_eq_abs, sq_abs]
    set F := ‖𝓕 (a : R3 → ℂ) ξ‖
    have hreal : (1 + ‖freq ξ‖) ^ 2 * F ^ 2 ≤
        2 * F ^ 2 + ∑ j, 2 * ‖𝓕 (pd j a) ξ‖ ^ 2 := by
      have h1 : (1 + ‖freq ξ‖) ^ 2 ≤ 2 + 2 * ‖freq ξ‖ ^ 2 := by
        nlinarith [sq_nonneg (1 - ‖freq ξ‖)]
      have h2 : ∑ j, 2 * ‖𝓕 (pd j a) ξ‖ ^ 2 = 2 * ‖freq ξ‖ ^ 2 * F ^ 2 := by
        rw [hfq, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hj j, mul_pow, mul_pow, sq_abs]; ring
      rw [h2]
      nlinarith [sq_nonneg F]
    have hL : ENNReal.ofReal ((1 + ‖freq ξ‖) ^ 2) * ‖(𝓕 a : 𝓢(R3, ℂ)) ξ‖ₑ ^ 2 =
        ENNReal.ofReal ((1 + ‖freq ξ‖) ^ 2 * F ^ 2) := by
      rw [ENNReal.ofReal_mul (by positivity), ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
      rfl
    have hR : 2 * ‖𝓕 (a : R3 → ℂ) ξ‖ₑ ^ 2 + ∑ j, 2 * ‖𝓕 (pd j a) ξ‖ₑ ^ 2 =
        ENNReal.ofReal (2 * F ^ 2 + ∑ j, 2 * ‖𝓕 (pd j a) ξ‖ ^ 2) := by
      rw [ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
      congr 1
      · rw [ENNReal.ofReal_mul (by norm_num), ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
        simp
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [ENNReal.ofReal_mul (by norm_num), ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
        simp
    rw [hL, hR]
    exact ENNReal.ofReal_le_ofReal hreal
  -- integrate
  have h0 : ∫⁻ ξ, 2 * ‖𝓕 (a : R3 → ℂ) ξ‖ₑ ^ 2 = 2 * eLpNorm (a : R3 → ℂ) 2 volume ^ 2 := by
    rw [lintegral_const_mul _ (hFa.measurable.enorm.pow_const 2),
      ← HabermanAveragedBourgain3D.eLpNorm_two_pow_gen hFa.aestronglyMeasurable,
      HabermanAveragedBourgain3D.eLpNorm_fourier_two_eq a.integrable (a.memLp 2)]
  have hjj : ∀ j, ∫⁻ ξ, 2 * ‖𝓕 (pd j a) ξ‖ₑ ^ 2 = 2 * eLpNorm (pd j a) 2 volume ^ 2 := by
    intro j
    rw [lintegral_const_mul _ ((hFj j).measurable.enorm.pow_const 2),
      ← HabermanAveragedBourgain3D.eLpNorm_two_pow_gen (hFj j).aestronglyMeasurable,
      HabermanAveragedBourgain3D.eLpNorm_fourier_two_eq (hpdi j) (hpd2 j)]
  calc ampM a ≤ ∫⁻ ξ, (2 * ‖𝓕 (a : R3 → ℂ) ξ‖ₑ ^ 2 + ∑ j, 2 * ‖𝓕 (pd j a) ξ‖ₑ ^ 2) :=
        lintegral_mono hpt
    _ = _ := by
        rw [lintegral_add_left ((hFa.measurable.enorm.pow_const 2).const_mul 2),
          lintegral_finsetSum _ fun j _ => ((hFj j).measurable.enorm.pow_const 2).const_mul 2,
          h0]
        simp only [hjj]

/-! ### The frozen bounds (i)-(iv) -/

/-- `Z(U) = ‖∇Φ‖_{L²(B_{Rχ})}`. -/
def habZ (ψ : R3 → ℂ) (N : ℝ) (U : Rot) (P : MagPot) (Rχ : ℝ) : ℝ :=
  (eLpNorm (fun x => ‖fderiv ℝ (cauchyPhase (rotFrameZ U) (gsOne ψ N U P)) x‖) 2
    (volume.restrict (closedBall 0 Rχ))).toReal

theorem support_habAmpF_subset (χ ψ : R3 → ℂ) (N : ℝ) (U : Rot) (P : MagPot) (r : ℝ) :
    Function.support (habAmpF χ ψ N U P r) ⊆ Function.support χ :=
  (Function.support_mul_subset_right _ _).trans (Function.support_mul_subset_left _ _)

/-- **A2-4 (i)-(iv)** (`a2/A2_4_NORMS_FREEZE.md`): one `C` for every potential with
`∑ⱼ ‖Aⱼ‖_{s,3} ≤ D₀`, every frame `U`, every `N ≥ 1` and every `|r| ≤ ρ`. -/
theorem habAmp_norms {s : ℝ} (hs : 1 / 3 < s) (hs1 : s < 1) (D₀ : ℝ) {χ ψ ψ' : 𝓢(R3, ℂ)}
    (hχc : HasCompactSupport (χ : R3 → ℂ)) (hψc : HasCompactSupport (ψ : R3 → ℂ))
    (hψ'c : HasCompactSupport (ψ' : R3 → ℂ)) {Rχ Rb : ℝ}
    (hχ1 : ∀ x ∈ closedBall (0 : R3) 2, χ x = 1) (hχs : tsupport (χ : R3 → ℂ) ⊆ closedBall 0 Rχ)
    (hψ1 : ∀ x, ‖ψ x‖ ≤ 1) (hψs : tsupport (ψ : R3 → ℂ) ⊆ closedBall 0 (4 / 5))
    (hψ'1 : ∀ x ∈ ball (0 : R3) Rb, ψ' x = 1)
    (hψ's : tsupport (ψ' : R3 → ℂ) ⊆ closedBall 0 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : MagPot), (∀ j, Integrable (fun y => (P.A j y : ℂ))) →
      (∀ j, Measurable (P.A j)) → (∀ j, slobNorm s (fun y => (P.A j y : ℂ)) ≠ ⊤) →
      ∑ j, (slobNorm s (fun y => (P.A j y : ℂ))).toReal ≤ D₀ →
      ∀ (U : Rot) (N : ℝ), 1 ≤ N → ∀ (ρ r : ℝ), |r| ≤ ρ →
        (eLpNorm (habAmp χ ψ N U P r : R3 → ℂ) 2 μB).toReal ≤ C ∧
        (eLpNorm (habAmp χ ψ N U P r : R3 → ℂ) 6 μB).toReal ≤ C ∧
        (∀ j, (eLpNorm (fun x => pd j (habAmp χ ψ N U P r) x) 2 μB).toReal ≤
          C * (1 + ρ) * (1 + habZ ψ N U P Rχ)) ∧
        (ampM (habAmp χ ψ N U P r)).toReal ≤ (C * (1 + ρ) ^ 2 * (1 + habZ ψ N U P Rχ)) ^ 2 ∧
        HabAqAmp 1 (fun x => ψ' x * habAmp χ ψ N U P r x) ∧
        ∀ x ∈ ball (0 : R3) Rb, habAmp χ ψ N U P r x = ψ' x * habAmp χ ψ N U P r x := by
  obtain ⟨Cg, hCg, hex⟩ := norm_exp_habPhase_le hs hs1
  set e := Real.exp (Cg * D₀) with he_def
  set Sχ := ∑ i ∈ Finset.range 3, SchwartzMap.seminorm ℝ 0 i χ with hSχ_def
  have hSχ : ∀ i ≤ 2, ∀ x, ‖iteratedFDeriv ℝ i χ x‖ ≤ Sχ := fun i hi x =>
    (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ χ i x).trans
      (Finset.single_le_sum (f := fun k => SchwartzMap.seminorm ℝ 0 k χ)
        (fun k _ => apply_nonneg _ _) (Finset.mem_range.2 (by omega)))
  have hS0 : 0 ≤ Sχ := Finset.sum_nonneg fun k _ => apply_nonneg _ _
  have hRχ : 2 ≤ Rχ := two_le_of_cut hχ1 hχs
  set ν : Measure R3 := volume.restrict (closedBall (0 : R3) Rχ) with hν_def
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
  set cμ2 := (μB Set.univ ^ (2 : ℝ≥0∞).toReal⁻¹).toReal
  set cμ6 := (μB Set.univ ^ (6 : ℝ≥0∞).toReal⁻¹).toReal
  set cν := (ν Set.univ ^ (2 : ℝ≥0∞).toReal⁻¹).toReal
  have hcν : 0 ≤ cν := ENNReal.toReal_nonneg
  set K0 := 64 * Sχ * e with hK0_def
  have hK0 : 0 ≤ K0 := by positivity
  set A := 7 * K0 * (cν + 1) with hA_def
  have hA0 : 0 ≤ A := by positivity
  refine ⟨3 * A + K0 * (cμ2 + cμ6), by positivity, fun P hA hm ht hD U N hN ρ r hr => ?_⟩
  have hN0 : 0 < N := by linarith
  have hρ : 0 ≤ ρ := (abs_nonneg r).trans hr
  have ha := coe_habAmp hχc hψc hN0 U hA r
  have hΦc := contDiff_habPhase (ψ.smooth ⊤) hψc hN0 U hA
  have hFc := contDiff_habAmpF (χ.smooth ⊤) (ψ.smooth ⊤) hψc hN0 U hA r
  have hψ0 : ∀ x, 1 < ‖x‖ → ψ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport fun h => by
    have := hψs h; rw [mem_closedBall, dist_zero_right] at this; linarith
  have he : ∀ x, ‖Complex.exp (-Complex.I * habPhase ψ N U P x)‖ ≤ e := fun x =>
    (hex ψ ψ.continuous.measurable hψ1 hψ0 U N hN P hA hm ht x).trans
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hD hCg))
  -- pointwise bounds
  have hpt0 : ∀ x, ‖habAmpF χ ψ N U P r x‖ ≤ K0 := fun x => by
    have := norm_iteratedFDeriv_habAmpF_le (χ.smooth ⊤) (ψ.smooth ⊤) hψc hN0 U hA hr x
      (n := 0) (by norm_num) le_rfl (he x) (fun i h1 h2 => by omega)
      (fun i hi => hSχ i (by omega) x)
    rwa [norm_iteratedFDeriv_zero, pow_zero, mul_one] at this
  set K1 := K0 * (1 + 2 * Real.pi * ρ) with hK1_def
  have hK1 : 0 ≤ K1 := by positivity
  have hpt1 : ∀ x, ‖fderiv ℝ (habAmpF χ ψ N U P r) x‖ ≤
      K1 * (1 + ‖fderiv ℝ (habPhase ψ N U P) x‖) := fun x => by
    have := norm_iteratedFDeriv_habAmpF_le (χ.smooth ⊤) (ψ.smooth ⊤) hψc hN0 U hA hr x
      (n := 1) (by norm_num) (norm_nonneg (fderiv ℝ (habPhase ψ N U P) x)) (he x)
      (fun i h1 h2 => by
        obtain rfl : i = 1 := by omega
        rw [norm_iteratedFDeriv_one, pow_one])
      (fun i hi => hSχ i (by omega) x)
    rw [norm_iteratedFDeriv_one, pow_one] at this
    calc _ ≤ _ := this
      _ = _ := by rw [hK1_def, hK0_def]; ring
  have hpd : ∀ j x, ‖pd j (habAmpF χ ψ N U P r) x‖ ≤
      K1 * (1 + ‖fderiv ℝ (habPhase ψ N U P) x‖) := fun j x => by
    refine ((fderiv ℝ (habAmpF χ ψ N U P r) x).le_opNorm _).trans ?_
    rw [show ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 by simp, mul_one]
    exact hpt1 x
  -- measurability and finiteness
  have hpdc : ∀ j, Continuous (pd j (habAmpF χ ψ N U P r)) := fun j =>
    (hFc.continuous_fderiv (by simp)).clm_apply continuous_const
  have hgc : Continuous (fun x => ‖fderiv ℝ (habPhase ψ N U P) x‖) :=
    (hΦc.continuous_fderiv (by simp)).norm
  have hZt : eLpNorm (fun x => ‖fderiv ℝ (habPhase ψ N U P) x‖) 2 ν ≠ ⊤ := by
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : R3) Rχ).exists_bound_of_continuousOn
      hgc.continuousOn
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg
      (by positivity) (measure_ne_top ν _)) ENNReal.ofReal_ne_top)
      (eLpNorm_le_of_ae_bound (C := M) hgc.aestronglyMeasurable ?_)
    exact ae_restrict_of_forall_mem measurableSet_closedBall hM
  set Z := habZ ψ N U P Rχ with hZ_def
  have hZ0 : 0 ≤ Z := ENNReal.toReal_nonneg
  have hZeq : (eLpNorm (fun x => ‖fderiv ℝ (habPhase ψ N U P) x‖) 2 ν).toReal = Z := rfl
  have hμν : μB ≤ ν := Measure.restrict_mono (ball_subset_closedBall.trans
    (closedBall_subset_closedBall (by linarith))) le_rfl
  -- L² bounds on ν
  have hpdν : ∀ j, eLpNorm (pd j (habAmpF χ ψ N U P r)) 2 ν ≤ ENNReal.ofReal (K1 * (cν + Z)) :=
    fun j => by
      have := eLpNorm_two_le_affine (hpdc j).aestronglyMeasurable (fun x => norm_nonneg _)
        hgc.aestronglyMeasurable hZt hK1 (hpd j)
      rwa [hZeq] at this
  have hFν : eLpNorm (habAmpF χ ψ N U P r) 2 ν ≤ ENNReal.ofReal (K0 * cν) := by
    have := eLpNorm_two_le_affine (ν := ν) (g := fun _ => (0 : ℝ)) hFc.continuous.aestronglyMeasurable
      (fun _ => le_rfl) aestronglyMeasurable_const (by simp) hK0
      (fun x => by rw [add_zero, mul_one]; exact hpt0 x)
    have h0 : eLpNorm (fun _ : R3 => (0 : ℝ)) 2 ν = 0 := by simp
    rw [h0, ENNReal.toReal_zero, add_zero] at this
    exact this
  -- support on ν
  have hsF : Function.support (habAmpF χ ψ N U P r) ⊆ closedBall 0 Rχ :=
    (support_habAmpF_subset χ ψ N U P r).trans ((subset_tsupport _).trans hχs)
  have htF : tsupport (habAmpF χ ψ N U P r) ⊆ closedBall 0 Rχ :=
    closure_minimal hsF isClosed_closedBall
  have hspd : ∀ j, Function.support (pd j (habAmpF χ ψ N U P r)) ⊆ closedBall 0 Rχ := fun j x hx =>
    htF (support_fderiv_subset (𝕜 := ℝ) fun h => hx (by simp [pd, h]))
  have hK1A : K1 * (cν + Z) ≤ A * (1 + ρ) * (1 + Z) := by
    have h2π : 2 * Real.pi ≤ 7 := by linarith [Real.pi_lt_d2]
    have h1 : 1 + 2 * Real.pi * ρ ≤ 7 * (1 + ρ) := by nlinarith
    have h2 : cν + Z ≤ (cν + 1) * (1 + Z) := by nlinarith
    calc K1 * (cν + Z) = K0 * (1 + 2 * Real.pi * ρ) * (cν + Z) := rfl
      _ ≤ K0 * (7 * (1 + ρ)) * ((cν + 1) * (1 + Z)) := by gcongr
      _ = A * (1 + ρ) * (1 + Z) := by rw [hA_def]; ring
  rw [ha]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (toReal_eLpNorm_le_of_bound hFc.continuous.aestronglyMeasurable 2 hK0 hpt0).trans
      (by rw [mul_comm]; nlinarith [ENNReal.toReal_nonneg (a := μB Set.univ ^
        (6 : ℝ≥0∞).toReal⁻¹)])
  · exact (toReal_eLpNorm_le_of_bound hFc.continuous.aestronglyMeasurable 6 hK0 hpt0).trans
      (by rw [mul_comm]; nlinarith [ENNReal.toReal_nonneg (a := μB Set.univ ^
        (2 : ℝ≥0∞).toReal⁻¹)])
  · intro j
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (((eLpNorm_mono_measure _ hμν).trans
      (hpdν j)).trans (ENNReal.ofReal_le_ofReal (hK1A.trans ?_)))
    have : A ≤ 3 * A + K0 * (cμ2 + cμ6) := by
      have : 0 ≤ K0 * (cμ2 + cμ6) := by positivity
      linarith
    gcongr
  · have hac : HasCompactSupport (habAmp χ ψ N U P r : R3 → ℂ) := by
      rw [ha]; exact hasCompactSupport_habAmpF hχc ψ N U P r
    have hM := ampM_le hac
    rw [ha] at hM
    rw [← eLpNorm_restrict_eq_of_support_subset hFc.continuous.aestronglyMeasurable hsF] at hM
    have hpdeq : ∀ j, eLpNorm (pd j (habAmpF χ ψ N U P r)) 2 volume =
        eLpNorm (pd j (habAmpF χ ψ N U P r)) 2 ν := fun j =>
      (eLpNorm_restrict_eq_of_support_subset (hpdc j).aestronglyMeasurable (hspd j)).symm
    simp only [hpdeq] at hM
    set X := K0 * cν
    set Y := K1 * (cν + Z)
    have hX0 : 0 ≤ X := by positivity
    have hY0 : 0 ≤ Y := by positivity
    have hM' : ampM (habAmp χ ψ N U P r) ≤ ENNReal.ofReal (2 * X ^ 2 + 3 * (2 * Y ^ 2)) := by
      refine hM.trans ?_
      rw [ENNReal.ofReal_add (by positivity) (by positivity)]
      gcongr
      · rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow hX0, ENNReal.ofReal_ofNat]
        gcongr
      · rw [show (3 : ℝ) * (2 * Y ^ 2) = ∑ _j : Fin 3, 2 * Y ^ 2 by simp,
          ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
        refine Finset.sum_le_sum fun j _ => ?_
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow hY0, ENNReal.ofReal_ofNat]
        gcongr
        exact hpdν j
    refine (ENNReal.toReal_le_of_le_ofReal (by positivity) hM').trans ?_
    have hXA : X ≤ A := by
      rw [hA_def]
      have : cν ≤ 7 * (cν + 1) := by linarith
      calc X = K0 * cν := rfl
        _ ≤ K0 * (7 * (cν + 1)) := by gcongr
        _ = 7 * K0 * (cν + 1) := by ring
    set W := A ^ 2 * ((1 + ρ) ^ 4 * (1 + Z) ^ 2)
    have h1W : 1 ≤ (1 + ρ) ^ 4 * (1 + Z) ^ 2 :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (one_le_pow₀ (by linarith))
    have hW1 : X ^ 2 ≤ W := (pow_le_pow_left₀ hX0 hXA 2).trans
      (le_mul_of_one_le_right (by positivity) h1W)
    have hW2 : Y ^ 2 ≤ W := by
      calc Y ^ 2 ≤ (A * (1 + ρ) * (1 + Z)) ^ 2 := pow_le_pow_left₀ hY0 hK1A 2
        _ = A ^ 2 * ((1 + ρ) ^ 2 * (1 + Z) ^ 2) := by ring
        _ ≤ W := by
            have h4 : (1 + ρ) ^ 2 ≤ (1 + ρ) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 (by positivity))
              (by positivity)
    have hC3 : 3 * A ≤ 3 * A + K0 * (cμ2 + cμ6) := by
      have : 0 ≤ K0 * (cμ2 + cμ6) := by positivity
      linarith
    have hW0 : 0 ≤ W := by positivity
    calc 2 * X ^ 2 + 3 * (2 * Y ^ 2) ≤ 9 * W := by linarith
      _ = (3 * A * (1 + ρ) ^ 2 * (1 + Z)) ^ 2 := by ring
      _ ≤ ((3 * A + K0 * (cμ2 + cμ6)) * (1 + ρ) ^ 2 * (1 + Z)) ^ 2 := by gcongr
  · have hb : ContDiff ℝ ∞ (fun x => ψ' x * habAmpF χ ψ N U P r x) := (ψ'.smooth ⊤).mul hFc
    have hbc : HasCompactSupport (fun x => ψ' x * habAmpF χ ψ N U P r x) := hψ'c.mul_right
    have hbd : Continuous (fderiv ℝ (fun x => ψ' x * habAmpF χ ψ N U P r x)) :=
      hb.continuous_fderiv (by simp)
    refine ⟨hb.continuous.integrable_of_hasCompactSupport hbc, hb.differentiable (by simp),
      hbd.integrable_of_hasCompactSupport (hbc.fderiv (𝕜 := ℝ)),
      hbd.memLp_of_hasCompactSupport (hbc.fderiv (𝕜 := ℝ)), ?_,
      hb.continuous.bounded_above_of_compact_support hbc,
      hbd.bounded_above_of_compact_support (hbc.fderiv (𝕜 := ℝ))⟩
    exact (Function.support_mul_subset_left _ _).trans ((subset_tsupport _).trans hψ's)
  · intro x hx
    rw [hψ'1 x hx, one_mul]

/-! ### (v): `ampNorm`, from the named sup bound on `∇Φ`, `∇²Φ` -/

/-- **Named open input** (A2-4 (v)): `‖∇ᵏΦ‖_{L^∞(B₁)} ≤ K N^{k−s}`, `k = 1, 2`, for every frame
and every `N ≥ 1` (Bernstein on `P_{≤N}` plus the Cauchy kernel; not proved here). -/
def HabPhiSup (ψ : R3 → ℂ) (P : MagPot) (s K : ℝ) : Prop :=
  ∀ (U : Rot) (N : ℝ), 1 ≤ N → ∀ x ∈ closedBall (0 : R3) 1,
    ‖iteratedFDeriv ℝ 1 (habPhase ψ N U P) x‖ ≤ K * N ^ (1 - s) ∧
    ‖iteratedFDeriv ℝ 2 (habPhase ψ N U P) x‖ ≤ K * N ^ (2 - s)

theorem eLpNorm_top_iteratedFDeriv_two_le {b : R3 → ℂ} (hb : ContDiff ℝ ∞ b) {B : ℝ}
    (h : ∀ x, ‖iteratedFDeriv ℝ 2 b x‖ ≤ B) :
    eLpNorm (iteratedFDeriv ℝ 2 b) ⊤ volume ≤ ENNReal.ofReal B := by
  have hc2 : Continuous (iteratedFDeriv ℝ 2 b) := hb.continuous_iteratedFDeriv (by simp)
  rw [eLpNorm_exponent_top hc2.aestronglyMeasurable]
  exact eLpNormEssSup_le_of_ae_bound (Filter.Eventually.of_forall h)

theorem ampNorm_le_of_bounds {τ : ℝ} (hτ : 0 < τ) {b : R3 → ℂ} {B0 B1 B2 B3 : ℝ}
    (hB0 : 0 ≤ B0) (hB1 : 0 ≤ B1) (hB2 : 0 ≤ B2) (hB3 : 0 ≤ B3)
    (h0 : eLpNorm b ⊤ volume ≤ ENNReal.ofReal B0)
    (h1 : eLpNorm (fderiv ℝ b) ⊤ volume ≤ ENNReal.ofReal B1)
    (h2 : eLpNorm (iteratedFDeriv ℝ 2 b) ⊤ volume ≤ ENNReal.ofReal B2)
    (h3 : eLpNorm (fderiv ℝ b) 2 volume ≤ ENNReal.ofReal B3) :
    ampNorm τ b ≤ ENNReal.ofReal (B0 + τ⁻¹ * B1 + (τ ^ 2)⁻¹ * B2 + B3) := by
  have hτ1 : 0 ≤ τ⁻¹ := inv_nonneg.2 hτ.le
  have hτ2 : 0 ≤ (τ ^ 2)⁻¹ := by positivity
  calc ampNorm τ b ≤ ENNReal.ofReal B0 + ENNReal.ofReal τ⁻¹ * ENNReal.ofReal B1 +
        ENNReal.ofReal (τ ^ 2)⁻¹ * ENNReal.ofReal B2 + ENNReal.ofReal B3 := by
        unfold ampNorm; gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_mul hτ1, ← ENNReal.ofReal_mul hτ2,
          ← ENNReal.ofReal_add hB0 (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) hB3]

theorem ampNorm_real_le {M Q Sψ A K1 cν Z ρ t L : ℝ} (hM0 : 0 ≤ M) (hQ0 : 0 ≤ Q)
    (hSψ0 : 0 ≤ Sψ) (hA0 : 0 ≤ A) (hρ : 0 ≤ ρ) (hZ0 : 0 ≤ Z) (htL0 : 0 ≤ t * L)
    (htL : t * L ≤ 7 * (1 + ρ) * Q) (hK1A : K1 * (cν + Z) ≤ A * (1 + ρ) * (1 + Z)) :
    M + t * (M * L) + t ^ 2 * (M * L ^ 2) + 2 * Sψ * K1 * (cν + Z) ≤
      (M * (1 + 7 * Q + 49 * Q ^ 2) + 2 * Sψ * A) * (1 + ρ) ^ 2 * (1 + Z) := by
  have hR : 1 ≤ 1 + ρ := by linarith
  have hZp : 1 ≤ 1 + Z := by linarith
  have hR2 : 1 + ρ ≤ (1 + ρ) ^ 2 := by nlinarith
  have hW1 : 1 ≤ (1 + ρ) ^ 2 * (1 + Z) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hR) hZp
  have hRZ : 1 + ρ ≤ (1 + ρ) ^ 2 * (1 + Z) := by nlinarith
  have e1 : M ≤ M * ((1 + ρ) ^ 2 * (1 + Z)) := le_mul_of_one_le_right hM0 hW1
  have e2 : t * (M * L) ≤ 7 * Q * M * ((1 + ρ) ^ 2 * (1 + Z)) := by
    calc t * (M * L) = M * (t * L) := by ring
      _ ≤ M * (7 * (1 + ρ) * Q) := by gcongr
      _ ≤ M * (7 * ((1 + ρ) ^ 2 * (1 + Z)) * Q) := by gcongr
      _ = _ := by ring
  have e3 : t ^ 2 * (M * L ^ 2) ≤ 49 * Q ^ 2 * M * ((1 + ρ) ^ 2 * (1 + Z)) := by
    calc t ^ 2 * (M * L ^ 2) = M * (t * L) ^ 2 := by ring
      _ ≤ M * (7 * (1 + ρ) * Q) ^ 2 := by gcongr
      _ = 49 * Q ^ 2 * M * ((1 + ρ) ^ 2 * 1) := by ring
      _ ≤ _ := by gcongr
  have e4 : 2 * Sψ * K1 * (cν + Z) ≤ 2 * Sψ * A * ((1 + ρ) ^ 2 * (1 + Z)) := by
    calc 2 * Sψ * K1 * (cν + Z) = 2 * Sψ * (K1 * (cν + Z)) := by ring
      _ ≤ 2 * Sψ * (A * (1 + ρ) * (1 + Z)) := by gcongr
      _ ≤ 2 * Sψ * (A * (1 + ρ) ^ 2 * (1 + Z)) := by gcongr
      _ = _ := by ring
  calc _ ≤ M * ((1 + ρ) ^ 2 * (1 + Z)) + 7 * Q * M * ((1 + ρ) ^ 2 * (1 + Z)) +
        49 * Q ^ 2 * M * ((1 + ρ) ^ 2 * (1 + Z)) + 2 * Sψ * A * ((1 + ρ) ^ 2 * (1 + Z)) := by
        linarith
    _ = _ := by ring

/-- **A2-4 (v)**: `ampNorm τ (ψ' a) ≤ C (1+ρ)² (1 + Z(U))` for `τ ≥ N/200`, given the named
input `HabPhiSup` at any exponent `s' ≥ 0` (only `‖DᵏΦ‖ ≲ Nᵏ` is used; `s' = 0` suffices). -/
theorem habAmp_ampNorm {s : ℝ} (hs : 1 / 3 < s) (hs1 : s < 1) {s' : ℝ} (hs' : 0 ≤ s')
    (D₀ K : ℝ) (hK : 0 ≤ K)
    {χ ψ ψ' : 𝓢(R3, ℂ)}
    (hχc : HasCompactSupport (χ : R3 → ℂ)) (hψc : HasCompactSupport (ψ : R3 → ℂ))
    (hψ'c : HasCompactSupport (ψ' : R3 → ℂ)) {Rχ : ℝ}
    (hχ1 : ∀ x ∈ closedBall (0 : R3) 2, χ x = 1) (hχs : tsupport (χ : R3 → ℂ) ⊆ closedBall 0 Rχ)
    (hψ1 : ∀ x, ‖ψ x‖ ≤ 1) (hψs : tsupport (ψ : R3 → ℂ) ⊆ closedBall 0 (4 / 5))
    (hψ's : tsupport (ψ' : R3 → ℂ) ⊆ closedBall 0 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : MagPot), (∀ j, Integrable (fun y => (P.A j y : ℂ))) →
      (∀ j, Measurable (P.A j)) → (∀ j, slobNorm s (fun y => (P.A j y : ℂ)) ≠ ⊤) →
      ∑ j, (slobNorm s (fun y => (P.A j y : ℂ))).toReal ≤ D₀ → HabPhiSup ψ P s' K →
      ∀ (U : Rot) (N : ℝ), 1 ≤ N → ∀ τ : ℝ, N / 200 ≤ τ → ∀ (ρ r : ℝ), |r| ≤ ρ →
        ampNorm τ (fun x => ψ' x * habAmp χ ψ N U P r x) ≤
          ENNReal.ofReal (C * (1 + ρ) ^ 2 * (1 + habZ ψ N U P Rχ)) := by
  obtain ⟨Cg, hCg, hex⟩ := norm_exp_habPhase_le hs hs1
  set e := Real.exp (Cg * D₀) with he_def
  have hsem : ∀ (f : 𝓢(R3, ℂ)), ∀ i ≤ 2, ∀ x, ‖iteratedFDeriv ℝ i f x‖ ≤
      ∑ k ∈ Finset.range 3, SchwartzMap.seminorm ℝ 0 k f := fun f i hi x =>
    (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ f i x).trans
      (Finset.single_le_sum (f := fun k => SchwartzMap.seminorm ℝ 0 k f)
        (fun k _ => apply_nonneg _ _) (Finset.mem_range.2 (by omega)))
  set Sχ := ∑ k ∈ Finset.range 3, SchwartzMap.seminorm ℝ 0 k χ
  set Sψ := ∑ k ∈ Finset.range 3, SchwartzMap.seminorm ℝ 0 k ψ'
  have hS0 : 0 ≤ Sχ := Finset.sum_nonneg fun k _ => apply_nonneg _ _
  have hSψ0 : 0 ≤ Sψ := Finset.sum_nonneg fun k _ => apply_nonneg _ _
  have hRχ : 2 ≤ Rχ := two_le_of_cut hχ1 hχs
  set ν : Measure R3 := volume.restrict (closedBall (0 : R3) Rχ) with hν_def
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
  set cν := (ν Set.univ ^ (2 : ℝ≥0∞).toReal⁻¹).toReal
  have hcν : 0 ≤ cν := ENNReal.toReal_nonneg
  set K0 := 64 * Sχ * e with hK0_def
  have hK0 : 0 ≤ K0 := by positivity
  set A := 7 * K0 * (cν + 1) with hA_def
  have hA0 : 0 ≤ A := by positivity
  set M := 4 * (Sψ * K0) with hM_def
  have hM0 : 0 ≤ M := by positivity
  set Q := 200 * (K + 2) with hQ_def
  have hQ0 : 0 ≤ Q := by positivity
  refine ⟨M * (1 + 7 * Q + 49 * Q ^ 2) + 2 * Sψ * A, by positivity,
    fun P hA hm ht hD hsup U N hN τ hτ ρ r hr => ?_⟩
  have hN0 : 0 < N := by linarith only [hN]
  have hτ0 : 0 < τ := by linarith only [hτ, hN]
  have hρ : 0 ≤ ρ := (abs_nonneg r).trans hr
  have ha := coe_habAmp hχc hψc hN0 U hA r
  have hΦc := contDiff_habPhase (ψ.smooth ⊤) hψc hN0 U hA
  have hFc := contDiff_habAmpF (χ.smooth ⊤) (ψ.smooth ⊤) hψc hN0 U hA r
  have hψ0 : ∀ x, 1 < ‖x‖ → ψ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport fun h => by
    have := hψs h; rw [mem_closedBall, dist_zero_right] at this; linarith only [this, hx]
  have he : ∀ x, ‖Complex.exp (-Complex.I * habPhase ψ N U P x)‖ ≤ e := fun x =>
    (hex ψ ψ.continuous.measurable hψ1 hψ0 U N hN P hA hm ht x).trans
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hD hCg))
  set b : R3 → ℂ := fun x => ψ' x * habAmpF χ ψ N U P r x with hb_def
  have hb : ContDiff ℝ ∞ b := (ψ'.smooth ⊤).mul hFc
  have htb : tsupport b ⊆ closedBall 0 1 := tsupport_mul_subset_left.trans hψ's
  -- sup bounds, from the named input
  set L := (1 + 2 * Real.pi * ρ) * (1 + (K + 1) * N) with hL_def
  have hL1 : 1 ≤ L := one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (by positivity))
    (le_add_of_nonneg_right (by positivity))
  have hL0 : 0 ≤ L := zero_le_one.trans hL1
  have hbsup : ∀ n ≤ 2, ∀ x, ‖iteratedFDeriv ℝ n b x‖ ≤ M * L ^ n := by
    intro n hn x
    by_cases hx : x ∈ closedBall (0 : R3) 1
    · obtain ⟨h1, h2⟩ := hsup U N hN x hx
      have hDφ : 0 ≤ (K + 1) * N := by positivity
      have hΦ : ∀ i, 1 ≤ i → i ≤ 2 → ‖iteratedFDeriv ℝ i (habPhase ψ N U P) x‖ ≤
          ((K + 1) * N) ^ i := fun i hi1 hi2 => by
        interval_cases i
        · refine h1.trans ?_
          have : N ^ (1 - s') ≤ N := by
            calc N ^ (1 - s') ≤ N ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN (by linarith only [hs'])
              _ = N := Real.rpow_one N
          calc K * N ^ (1 - s') ≤ K * N := by gcongr
            _ ≤ ((K + 1) * N) ^ 1 := by rw [pow_one, add_mul, one_mul]; linarith only [hN0]
        · refine h2.trans ?_
          have : N ^ (2 - s') ≤ N ^ 2 := by
            calc N ^ (2 - s') ≤ N ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN (by linarith only [hs'])
              _ = N ^ 2 := Real.rpow_natCast N 2
          calc K * N ^ (2 - s') ≤ K * N ^ 2 := by gcongr
            _ ≤ ((K + 1) * N) ^ 2 := by
                rw [mul_pow]; gcongr; nlinarith only [sq_nonneg K, hK]
      have hF : ∀ i ≤ n, ‖iteratedFDeriv ℝ i (habAmpF χ ψ N U P r) x‖ ≤ K0 * L ^ i :=
        fun i hi => norm_iteratedFDeriv_habAmpF_le (χ.smooth ⊤) (ψ.smooth ⊤) hψc hN0 U hA hr x
          (n := i) (hi.trans hn) hDφ (he x) (fun k hk1 hk2 => hΦ k hk1 (hk2.trans (hi.trans hn)))
          (fun k hk => hsem χ k (by omega) x)
      have hP : ∀ i ≤ n, ‖iteratedFDeriv ℝ i ψ' x‖ ≤ Sψ * L ^ i := fun i hi =>
        (hsem ψ' i (by omega) x).trans (le_mul_of_one_le_right hSψ0 (one_le_pow₀ hL1))
      have := norm_iteratedFDeriv_mul_le_geom (ψ'.smooth ⊤) hFc x hL0 hP hF n le_rfl
      have h2n : (2 : ℝ) ^ n ≤ 4 := by interval_cases n <;> norm_num
      calc ‖iteratedFDeriv ℝ n b x‖ ≤ 2 ^ n * (Sψ * K0) * L ^ n := this
        _ ≤ 4 * (Sψ * K0) * L ^ n := by gcongr
    · have hxb : x ∉ tsupport b := fun h => hx (htb h)
      have : iteratedFDeriv ℝ n b x = 0 := by
        by_contra h
        exact hxb (support_iteratedFDeriv_subset n h)
      rw [this, norm_zero]; positivity
  -- the `L²` part, without the named input
  set K1 := K0 * (1 + 2 * Real.pi * ρ) with hK1_def
  have hK1 : 0 ≤ K1 := by positivity
  have hpt1 : ∀ x, ‖fderiv ℝ b x‖ ≤ (2 * Sψ * K1) * (1 + ‖fderiv ℝ (habPhase ψ N U P) x‖) := by
    intro x
    set L1 := (1 + 2 * Real.pi * ρ) * (1 + ‖fderiv ℝ (habPhase ψ N U P) x‖)
    have hL11 : 1 ≤ L1 := one_le_mul_of_one_le_of_one_le
      (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (norm_nonneg _))
    have hF : ∀ i ≤ 1, ‖iteratedFDeriv ℝ i (habAmpF χ ψ N U P r) x‖ ≤ K0 * L1 ^ i :=
      fun i hi => norm_iteratedFDeriv_habAmpF_le (χ.smooth ⊤) (ψ.smooth ⊤) hψc hN0 U hA hr x
        (n := i) (by omega) (norm_nonneg (fderiv ℝ (habPhase ψ N U P) x)) (he x)
        (fun k hk1 hk2 => by
          obtain rfl : k = 1 := by omega
          rw [norm_iteratedFDeriv_one, pow_one])
        (fun k hk => hsem χ k (by omega) x)
    have hP : ∀ i ≤ 1, ‖iteratedFDeriv ℝ i ψ' x‖ ≤ Sψ * L1 ^ i := fun i hi =>
      (hsem ψ' i (by omega) x).trans (le_mul_of_one_le_right hSψ0 (one_le_pow₀ hL11))
    have := norm_iteratedFDeriv_mul_le_geom (ψ'.smooth ⊤) hFc x (zero_le_one.trans hL11) hP hF
      1 le_rfl
    rw [norm_iteratedFDeriv_one, pow_one, pow_one] at this
    calc _ ≤ _ := this
      _ = _ := by rw [hK1_def]; ring
  have hgc : Continuous (fun x => ‖fderiv ℝ (habPhase ψ N U P) x‖) :=
    (hΦc.continuous_fderiv (by simp)).norm
  have hZt : eLpNorm (fun x => ‖fderiv ℝ (habPhase ψ N U P) x‖) 2 ν ≠ ⊤ := by
    obtain ⟨M', hM'⟩ := (isCompact_closedBall (0 : R3) Rχ).exists_bound_of_continuousOn
      hgc.continuousOn
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg
      (by positivity) (measure_ne_top ν _)) ENNReal.ofReal_ne_top)
      (eLpNorm_le_of_ae_bound (C := M') hgc.aestronglyMeasurable ?_)
    exact ae_restrict_of_forall_mem measurableSet_closedBall hM'
  set Z := habZ ψ N U P Rχ with hZ_def
  have hZ0 : 0 ≤ Z := ENNReal.toReal_nonneg
  have hZeq : (eLpNorm (fun x => ‖fderiv ℝ (habPhase ψ N U P) x‖) 2 ν).toReal = Z := rfl
  have hbd : Continuous (fderiv ℝ b) := hb.continuous_fderiv (by simp)
  have hsbd : Function.support (fderiv ℝ b) ⊆ closedBall 0 Rχ :=
    (support_fderiv_subset (𝕜 := ℝ)).trans (htb.trans (closedBall_subset_closedBall
      (by linarith only [hRχ])))
  have hT3 : eLpNorm (fderiv ℝ b) 2 volume ≤ ENNReal.ofReal (2 * Sψ * K1 * (cν + Z)) := by
    rw [← eLpNorm_restrict_eq_of_support_subset hbd.aestronglyMeasurable hsbd]
    have := eLpNorm_two_le_affine (ν := ν) (K := 2 * Sψ * K1) hbd.aestronglyMeasurable
      (fun x => norm_nonneg _) hgc.aestronglyMeasurable hZt (by positivity) hpt1
    rwa [hZeq] at this
  have hK1A : K1 * (cν + Z) ≤ A * (1 + ρ) * (1 + Z) := by
    have h2π : 2 * Real.pi ≤ 7 := by have := Real.pi_lt_d2; linarith only [this]
    have h1 : 1 + 2 * Real.pi * ρ ≤ 7 * (1 + ρ) := by
      nlinarith only [mul_nonneg (sub_nonneg.2 h2π) hρ]
    have h2 : cν + Z ≤ (cν + 1) * (1 + Z) := by nlinarith only [mul_nonneg hcν hZ0]
    calc K1 * (cν + Z) = K0 * (1 + 2 * Real.pi * ρ) * (cν + Z) := rfl
      _ ≤ K0 * (7 * (1 + ρ)) * ((cν + 1) * (1 + Z)) := by gcongr
      _ = A * (1 + ρ) * (1 + Z) := by rw [hA_def]; ring
  -- the sup parts
  have hT0 : eLpNorm b ⊤ volume ≤ ENNReal.ofReal M := by
    rw [eLpNorm_exponent_top hb.continuous.aestronglyMeasurable]
    refine eLpNormEssSup_le_of_ae_bound (Filter.Eventually.of_forall fun x => ?_)
    have := hbsup 0 (by norm_num) x
    rwa [norm_iteratedFDeriv_zero, pow_zero, mul_one] at this
  have hT1 : eLpNorm (fderiv ℝ b) ⊤ volume ≤ ENNReal.ofReal (M * L) := by
    rw [eLpNorm_exponent_top hbd.aestronglyMeasurable]
    refine eLpNormEssSup_le_of_ae_bound (Filter.Eventually.of_forall fun x => ?_)
    have := hbsup 1 (by norm_num) x
    rwa [norm_iteratedFDeriv_one, pow_one] at this
  have hT2 : eLpNorm (iteratedFDeriv ℝ 2 b) ⊤ volume ≤ ENNReal.ofReal (M * L ^ 2) :=
    eLpNorm_top_iteratedFDeriv_two_le hb fun x => hbsup 2 le_rfl x
  -- `τ⁻¹ L ≤ 7 (1+ρ) Q`
  have hτinv : τ⁻¹ ≤ 200 := by
    rw [inv_le_comm₀ hτ0 (by norm_num)]; linarith only [hτ, hN]
  have hNτ : N * τ⁻¹ ≤ 200 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hτ0]; linarith only [hτ]
  have hτL : τ⁻¹ * L ≤ 7 * (1 + ρ) * Q := by
    have h2π : 2 * Real.pi ≤ 7 := by have := Real.pi_lt_d2; linarith only [this]
    have h1 : 1 + 2 * Real.pi * ρ ≤ 7 * (1 + ρ) := by
      nlinarith only [mul_nonneg (sub_nonneg.2 h2π) hρ]
    have h2 : τ⁻¹ * (1 + (K + 1) * N) ≤ Q := by
      calc τ⁻¹ * (1 + (K + 1) * N) = τ⁻¹ + (K + 1) * (N * τ⁻¹) := by ring
        _ ≤ 200 + (K + 1) * 200 := by gcongr
        _ = Q := by rw [hQ_def]; ring
    calc τ⁻¹ * L = (1 + 2 * Real.pi * ρ) * (τ⁻¹ * (1 + (K + 1) * N)) := by rw [hL_def]; ring
      _ ≤ 7 * (1 + ρ) * Q := by gcongr
  have hτL0 : 0 ≤ τ⁻¹ * L := by positivity
  -- assemble
  have hfin := ampNorm_le_of_bounds hτ0 hM0 (by positivity) (by positivity) (by positivity)
    hT0 hT1 hT2 hT3
  have hreal := ampNorm_real_le hM0 hQ0 hSψ0 hA0 hρ hZ0 hτL0 hτL hK1A
  rw [ha]
  refine hfin.trans (ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) hreal))
  rw [inv_pow]

end MathlibExt.Analysis.Scattering.UnboundedMagneticA2AmpNorms3D
