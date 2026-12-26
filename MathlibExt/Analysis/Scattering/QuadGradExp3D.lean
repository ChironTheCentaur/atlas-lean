/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.QuadGradPolar3D

/-!
# Harmonic exponentials and the exact trilinear identity

Rung R5 of `quadgrad-stab-3d` (`PAPER_STEP.md` §4 "Exponentials", §5). For `ζ ∈ ℂ³` with
`ζ · ζ = 0`, the real and imaginary parts of `e^{ζ·x}` are entire harmonic, and for
`ζ₀ + ζ₁ + ζ₂ = −iξ` the trilinear form of three exponentials is `∫_Q (ζ₁ᵀAζ₂ + q) e^{−iξ·x}`
exactly (no remainder term).
-/

@[expose] public section

noncomputable section

open Set Real

namespace MathlibExt.Analysis.Scattering.QuadGradForward3D

open MathlibExt.Analysis.Scattering.QuadGradStability3D

/-- The linear form `x ↦ ζ · x` (bilinear dot product, `ζ ∈ ℂ³`). -/
def Lz (ζ : Fin 3 → ℂ) : R3 →L[ℝ] ℂ :=
  ∑ j, ζ j • (Complex.ofRealCLM.comp (ContinuousLinearMap.proj j))

lemma Lz_apply (ζ : Fin 3 → ℂ) (x : R3) : Lz ζ x = ∑ j, ζ j * (x j : ℂ) := by
  simp [Lz]

lemma Lz_single (ζ : Fin 3 → ℂ) (i : Fin 3) : Lz ζ (Pi.single i 1) = ζ i := by
  rw [Lz_apply]
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
  simp

/-- `e_ζ(x) = e^{ζ·x}`. -/
def eZ (ζ : Fin 3 → ℂ) (x : R3) : ℂ := Complex.exp (Lz ζ x)

/-- `Re(c · e^{ζ·x})`; `gE 1 ζ = Re e_ζ`, `gE (−i) ζ = Im e_ζ`. -/
def gE (c : ℂ) (ζ : Fin 3 → ℂ) (x : R3) : ℝ := (c * eZ ζ x).re

/-- `ζ · ζ = 0`. -/
def IsNull (ζ : Fin 3 → ℂ) : Prop := ∑ i, ζ i ^ 2 = 0

lemma hasFDerivAt_gE (c : ℂ) (ζ : Fin 3 → ℂ) (x : R3) :
    HasFDerivAt (gE c ζ) (Complex.reCLM.comp (c • (eZ ζ x • Lz ζ))) x := by
  have h1 : HasFDerivAt (fun y => Lz ζ y) (Lz ζ) x := (Lz ζ).hasFDerivAt
  have h2 := h1.cexp
  have h3 := h2.const_smul c
  exact Complex.reCLM.hasFDerivAt.comp x h3

lemma pd_gE (c : ℂ) (ζ : Fin 3 → ℂ) (i : Fin 3) : pd i (gE c ζ) = gE (c * ζ i) ζ := by
  funext x
  rw [pd, (hasFDerivAt_gE c ζ x).fderiv]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, _root_.smul_apply,
    Lz_single, Complex.reCLM_apply, smul_eq_mul, gE]
  ring_nf

lemma contDiff_gE (c : ℂ) (ζ : Fin 3 → ℂ) {n : WithTop ℕ∞} : ContDiff ℝ n (gE c ζ) := by
  have h : ContDiff ℝ n (fun x => c * eZ ζ x) :=
    contDiff_const.mul (Complex.contDiff_exp.comp (Lz ζ).contDiff)
  exact Complex.reCLM.contDiff.comp h

lemma lap_gE (c : ℂ) {ζ : Fin 3 → ℂ} (hζ : IsNull ζ) (x : R3) : lap (gE c ζ) x = 0 := by
  simp only [lap, pd_gE, gE]
  rw [← Complex.re_sum]
  have : ∑ i, c * ζ i * ζ i * eZ ζ x = c * (∑ i, ζ i ^ 2) * eZ ζ x := by
    rw [Finset.mul_sum, Finset.sum_mul]; congr 1 with i; ring
  rw [this, hζ]; simp

lemma isEntireHarmonic_gE (c : ℂ) {ζ : Fin 3 → ℂ} (hζ : IsNull ζ) :
    IsEntireHarmonic (gE c ζ) :=
  ⟨contDiff_gE c ζ, lap_gE c hζ⟩


/-! ### The exact trilinear identity -/

/-- The symbol `ζ₁ᵀ A(x) ζ₂ + q(x)`. -/
def kerZ (P : QGCoeff) (ζ₁ ζ₂ : Fin 3 → ℂ) (x : R3) : ℂ :=
  (∑ i, ∑ j, (P.A i j x : ℂ) * ζ₁ i * ζ₂ j) + P.q x

lemma Lz_add (ζ ζ' : Fin 3 → ℂ) (x : R3) : Lz (ζ + ζ') x = Lz ζ x + Lz ζ' x := by
  simp only [Lz_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma eZ_mul3 (ζ₀ ζ₁ ζ₂ : Fin 3 → ℂ) (x : R3) :
    eZ ζ₀ x * eZ ζ₁ x * eZ ζ₂ x = eZ (ζ₀ + ζ₁ + ζ₂) x := by
  simp only [eZ, Lz_add, Complex.exp_add]

/-- Real part of the trilinear form of three exponentials, as four real trilinear forms. -/
def trilinRe (P : QGCoeff) (ζ₀ ζ₁ ζ₂ : Fin 3 → ℂ) : ℝ :=
  trilin P (gE 1 ζ₀) (gE 1 ζ₁) (gE 1 ζ₂) -
    trilin P (gE (-Complex.I) ζ₀) (gE 1 ζ₁) (gE (-Complex.I) ζ₂) -
    trilin P (gE (-Complex.I) ζ₀) (gE (-Complex.I) ζ₁) (gE 1 ζ₂) -
      trilin P (gE 1 ζ₀) (gE (-Complex.I) ζ₁) (gE (-Complex.I) ζ₂)

/-- Imaginary part, likewise. -/
def trilinIm (P : QGCoeff) (ζ₀ ζ₁ ζ₂ : Fin 3 → ℂ) : ℝ :=
  trilin P (gE (-Complex.I) ζ₀) (gE 1 ζ₁) (gE 1 ζ₂) +
    trilin P (gE 1 ζ₀) (gE 1 ζ₁) (gE (-Complex.I) ζ₂) +
    trilin P (gE 1 ζ₀) (gE (-Complex.I) ζ₁) (gE 1 ζ₂) -
      trilin P (gE (-Complex.I) ζ₀) (gE (-Complex.I) ζ₁) (gE (-Complex.I) ζ₂)

lemma pointwise_re (P : QGCoeff) (ζ₀ ζ₁ ζ₂ : Fin 3 → ℂ) (x : R3) :
    bBil P (gE 1 ζ₁) (gE 1 ζ₂) x * gE 1 ζ₀ x -
        bBil P (gE 1 ζ₁) (gE (-Complex.I) ζ₂) x * gE (-Complex.I) ζ₀ x -
        bBil P (gE (-Complex.I) ζ₁) (gE 1 ζ₂) x * gE (-Complex.I) ζ₀ x -
        bBil P (gE (-Complex.I) ζ₁) (gE (-Complex.I) ζ₂) x * gE 1 ζ₀ x =
      (kerZ P ζ₁ ζ₂ x * eZ (ζ₀ + ζ₁ + ζ₂) x).re := by
  rw [← eZ_mul3]
  simp only [bBil, pd_gE, gE, kerZ, Fin.sum_univ_three, Complex.mul_re, Complex.mul_im,
    Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re,
    Complex.neg_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im]
  ring

lemma pointwise_im (P : QGCoeff) (ζ₀ ζ₁ ζ₂ : Fin 3 → ℂ) (x : R3) :
    bBil P (gE 1 ζ₁) (gE 1 ζ₂) x * gE (-Complex.I) ζ₀ x +
        bBil P (gE 1 ζ₁) (gE (-Complex.I) ζ₂) x * gE 1 ζ₀ x +
        bBil P (gE (-Complex.I) ζ₁) (gE 1 ζ₂) x * gE 1 ζ₀ x -
        bBil P (gE (-Complex.I) ζ₁) (gE (-Complex.I) ζ₂) x * gE (-Complex.I) ζ₀ x =
      (kerZ P ζ₁ ζ₂ x * eZ (ζ₀ + ζ₁ + ζ₂) x).im := by
  rw [← eZ_mul3]
  simp only [bBil, pd_gE, gE, kerZ, Fin.sum_univ_three, Complex.mul_re, Complex.mul_im,
    Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re,
    Complex.neg_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im]
  ring


lemma continuous_eZ (ζ : Fin 3 → ℂ) : Continuous (eZ ζ) :=
  Complex.continuous_exp.comp (Lz ζ).continuous

lemma continuous_kerZ {P : QGCoeff} (hc : (∀ i j, Continuous (P.A i j)) ∧ Continuous P.q)
    (ζ₁ ζ₂ : Fin 3 → ℂ) : Continuous (kerZ P ζ₁ ζ₂) := by
  unfold kerZ
  exact (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    ((Complex.continuous_ofReal.comp (hc.1 i j)).mul continuous_const).mul continuous_const).add
    (Complex.continuous_ofReal.comp hc.2)

open MeasureTheory in
lemma integrableOn_trilin_gE {a M : ℝ} {P : QGCoeff} (hP : QGClass a M P) (c₀ c₁ c₂ : ℂ)
    (ζ₀ ζ₁ ζ₂ : Fin 3 → ℂ) :
    IntegrableOn (fun x => bBil P (gE c₁ ζ₁) (gE c₂ ζ₂) x * gE c₀ ζ₀ x) cubeQ :=
  integrableOn_cubeQ_of_continuousOn
    (((continuous_bBil hP (contDiff_gE c₁ ζ₁) (contDiff_gE c₂ ζ₂)).mul
      (contDiff_gE (n := 2) c₀ ζ₀).continuous).continuousOn)

open MeasureTheory in
lemma trilinRe_eq {a M : ℝ} {P : QGCoeff} (hP : QGClass a M P) (ζ₀ ζ₁ ζ₂ : Fin 3 → ℂ) :
    trilinRe P ζ₀ ζ₁ ζ₂ = ∫ x in cubeQ, (kerZ P ζ₁ ζ₂ x * eZ (ζ₀ + ζ₁ + ζ₂) x).re := by
  have i := integrableOn_trilin_gE hP
  rw [trilinRe, trilin, trilin, trilin, trilin, ← integral_sub (i _ _ _ _ _ _) (i _ _ _ _ _ _),
    ← integral_sub ((i _ _ _ _ _ _).fun_sub (i _ _ _ _ _ _)) (i _ _ _ _ _ _),
    ← integral_sub (((i _ _ _ _ _ _).fun_sub (i _ _ _ _ _ _)).fun_sub (i _ _ _ _ _ _))
      (i _ _ _ _ _ _)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => pointwise_re P ζ₀ ζ₁ ζ₂ x)

open MeasureTheory in
lemma trilinIm_eq {a M : ℝ} {P : QGCoeff} (hP : QGClass a M P) (ζ₀ ζ₁ ζ₂ : Fin 3 → ℂ) :
    trilinIm P ζ₀ ζ₁ ζ₂ = ∫ x in cubeQ, (kerZ P ζ₁ ζ₂ x * eZ (ζ₀ + ζ₁ + ζ₂) x).im := by
  have i := integrableOn_trilin_gE hP
  rw [trilinIm, trilin, trilin, trilin, trilin, ← integral_add (i _ _ _ _ _ _) (i _ _ _ _ _ _),
    ← integral_add ((i _ _ _ _ _ _).fun_add (i _ _ _ _ _ _)) (i _ _ _ _ _ _),
    ← integral_sub (((i _ _ _ _ _ _).fun_add (i _ _ _ _ _ _)).fun_add (i _ _ _ _ _ _))
      (i _ _ _ _ _ _)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => pointwise_im P ζ₀ ζ₁ ζ₂ x)

lemma integrableOn_cubeQ_of_continuousOnC {g : R3 → ℂ} (hg : ContinuousOn g cubeQc) :
    MeasureTheory.IntegrableOn g cubeQ :=
  (hg.integrableOn_compact isCompact_cubeQc).mono_set cubeQ_subset_cubeQc

/-- The complex trilinear form of three exponentials. -/
def trilinC (P : QGCoeff) (ζ₀ ζ₁ ζ₂ : Fin 3 → ℂ) : ℂ :=
  (trilinRe P ζ₀ ζ₁ ζ₂ : ℂ) + Complex.I * trilinIm P ζ₀ ζ₁ ζ₂

open MeasureTheory in
/-- **Exact identity** (no remainder):
`I_P(e_{ζ₀}, e_{ζ₁}, e_{ζ₂}) = ∫_Q (ζ₁ᵀAζ₂ + q) e_{ζ₀+ζ₁+ζ₂}`. -/
theorem trilinC_eq {a M : ℝ} {P : QGCoeff} (hP : QGClass a M P) (ζ₀ ζ₁ ζ₂ : Fin 3 → ℂ) :
    trilinC P ζ₀ ζ₁ ζ₂ = ∫ x in cubeQ, kerZ P ζ₁ ζ₂ x * eZ (ζ₀ + ζ₁ + ζ₂) x := by
  have hint : IntegrableOn (fun x => kerZ P ζ₁ ζ₂ x * eZ (ζ₀ + ζ₁ + ζ₂) x) cubeQ :=
    integrableOn_cubeQ_of_continuousOnC
      (((continuous_kerZ (continuous_entry hP) ζ₁ ζ₂).mul (continuous_eZ _)).continuousOn)
  apply Complex.ext
  · rw [trilinC, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, trilinRe_eq hP]
    have := integral_re (𝕜 := ℂ) hint
    simp only [RCLike.re_to_complex] at this
    rw [this]; ring
  · rw [trilinC, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, trilinIm_eq hP]
    have := integral_im (𝕜 := ℂ) hint
    simp only [RCLike.im_to_complex] at this
    rw [this]; ring


/-- `∫_Q f(x) e^{ζ·x} dx` (for `ζ = −iξ` this is the Fourier transform of `f` restricted to `Q`). -/
def FQz (f : R3 → ℝ) (ζ : Fin 3 → ℂ) : ℂ := ∫ x in cubeQ, (f x : ℂ) * eZ ζ x

open MeasureTheory in
/-- The symbol integrates to `ζ₁ᵀ Â ζ₂ + q̂`. -/
theorem integral_kerZ {a M : ℝ} {P : QGCoeff} (hP : QGClass a M P) (ζ₁ ζ₂ ζ : Fin 3 → ℂ) :
    ∫ x in cubeQ, kerZ P ζ₁ ζ₂ x * eZ ζ x =
      (∑ i, ∑ j, ζ₁ i * ζ₂ j * FQz (P.A i j) ζ) + FQz P.q ζ := by
  have hc := continuous_entry hP
  have hi : ∀ f : R3 → ℝ, Continuous f → IntegrableOn (fun x => (f x : ℂ) * eZ ζ x) cubeQ :=
    fun f hf => integrableOn_cubeQ_of_continuousOnC
      (((Complex.continuous_ofReal.comp hf).mul (continuous_eZ ζ)).continuousOn)
  have hij : ∀ i j, IntegrableOn (fun x => ζ₁ i * ζ₂ j * ((P.A i j x : ℂ) * eZ ζ x)) cubeQ :=
    fun i j => (hi _ (hc.1 i j)).const_mul _
  simp only [FQz, ← integral_const_mul]
  have h1 : ∀ i, ∑ j, ∫ x in cubeQ, ζ₁ i * ζ₂ j * ((P.A i j x : ℂ) * eZ ζ x) =
      ∫ x in cubeQ, ∑ j, ζ₁ i * ζ₂ j * ((P.A i j x : ℂ) * eZ ζ x) :=
    fun i => (integral_finsetSum _ fun j _ => hij i j).symm
  rw [Finset.sum_congr rfl fun i _ => h1 i,
    ← integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hij i j]
  rw [← integral_add (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hij i j)
    (hi _ hc.2)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [kerZ, add_mul, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

open MeasureTheory in
/-- **Lemma P, complex exponentials.** For null `ζ₀, ζ₁, ζ₂` whose real and imaginary parts have
`C³` size `≤ ρ` (`ζ₁, ζ₂`), and `|Re/Im e_{ζ₀}| ≤ S` on `Q`, `‖Re/Im e_{ζ₀}‖_{L²(∂Q)} ≤ F`:
`4ε²|ΔI(e_{ζ₀}, e_{ζ₁}, e_{ζ₂})| ≤ 8(2δF + 4E(2ερ)³S)`. -/
theorem lemmaPC {a : ℝ} (ha : 0 < a) (ha2 : a < π / 2) (M : ℝ) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ ∃ E : ℝ, 0 ≤ E ∧ ∀ P₁ P₂ : QGCoeff, QGClass a M P₁ → QGClass a M P₂ →
      ∀ ρ₀ δ : ℝ, 0 ≤ δ → QGDataClose ρ₀ r₀ δ P₁ P₂ →
      ∀ ζ₀ ζ₁ ζ₂ : Fin 3 → ℂ, IsNull ζ₀ → IsNull ζ₁ → IsNull ζ₂ →
      ∀ ρ ε S F : ℝ, 0 ≤ ρ → 0 < ε → 2 * ε * ρ ≤ ρ₁ → 2 * ε * ρ ≤ ρ₀ →
      (∀ c ∈ ({1, -Complex.I} : Set ℂ), C3Le (gE c ζ₁) ρ ∧ C3Le (gE c ζ₂) ρ ∧
        √(faceL2Sq (gE c ζ₀)) ≤ F ∧ ∀ x ∈ cubeQ, |gE c ζ₀ x| ≤ S) →
        4 * ε ^ 2 * ‖trilinC P₁ ζ₀ ζ₁ ζ₂ - trilinC P₂ ζ₀ ζ₁ ζ₂‖ ≤
          8 * (2 * δ * F + 4 * E * (2 * ε * ρ) ^ 3 * S) := by
  obtain ⟨ρ₁, hρ₁, E, hE, hP⟩ := lemmaP ha ha2 M hr₀
  refine ⟨ρ₁, hρ₁, E, hE, ?_⟩
  intro P₁ P₂ hP₁ hP₂ ρ₀ δ hδ hD ζ₀ ζ₁ ζ₂ h₀ h₁ h₂ ρ ε S F hρ hε hρ₁' hρ₀' hsz
  have one_mem : (1 : ℂ) ∈ ({1, -Complex.I} : Set ℂ) := by simp
  have I_mem : (-Complex.I) ∈ ({1, -Complex.I} : Set ℂ) := by simp
  -- each of the eight real pieces
  have piece : ∀ c₀ ∈ ({1, -Complex.I} : Set ℂ), ∀ c₁ ∈ ({1, -Complex.I} : Set ℂ),
      ∀ c₂ ∈ ({1, -Complex.I} : Set ℂ),
      4 * ε ^ 2 * |trilin P₁ (gE c₀ ζ₀) (gE c₁ ζ₁) (gE c₂ ζ₂) -
        trilin P₂ (gE c₀ ζ₀) (gE c₁ ζ₁) (gE c₂ ζ₂)| ≤ 2 * δ * F + 4 * E * (2 * ε * ρ) ^ 3 * S := by
    intro c₀ hc₀ c₁ hc₁ c₂ hc₂
    refine (hP P₁ P₂ hP₁ hP₂ ρ₀ δ hδ hD _ _ (isEntireHarmonic_gE c₁ h₁)
      (isEntireHarmonic_gE c₂ h₂) ρ ε hρ hε (hsz c₁ hc₁).1 (hsz c₂ hc₂).2.1 hρ₁' hρ₀' _ S
      (contDiff_gE c₀ ζ₀) (lap_gE c₀ h₀) (hsz c₀ hc₀).2.2.2).trans ?_
    have := (hsz c₀ hc₀).2.2.1
    have : 0 ≤ E * (2 * ε * ρ) ^ 3 * S := by
      have hS := (abs_nonneg _).trans ((hsz c₀ hc₀).2.2.2 (fun _ => π / 2) (by
        simp only [cubeQ, mem_pi, mem_univ, mem_Ioo, forall_const]
        exact ⟨by positivity, by linarith [Real.pi_pos]⟩))
      positivity
    gcongr
  have hnorm : ∀ x y : ℝ, ‖(x : ℂ) + Complex.I * y‖ ≤ |x| + |y| := fun x y => by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
  have e : trilinC P₁ ζ₀ ζ₁ ζ₂ - trilinC P₂ ζ₀ ζ₁ ζ₂ =
      ((trilinRe P₁ ζ₀ ζ₁ ζ₂ - trilinRe P₂ ζ₀ ζ₁ ζ₂ : ℝ) : ℂ) +
        Complex.I * ((trilinIm P₁ ζ₀ ζ₁ ζ₂ - trilinIm P₂ ζ₀ ζ₁ ζ₂ : ℝ) : ℂ) := by
    simp only [trilinC]; push_cast; ring
  rw [e]
  set d := fun (c₀ c₁ c₂ : ℂ) => trilin P₁ (gE c₀ ζ₀) (gE c₁ ζ₁) (gE c₂ ζ₂) -
    trilin P₂ (gE c₀ ζ₀) (gE c₁ ζ₁) (gE c₂ ζ₂) with hd
  have eRe : trilinRe P₁ ζ₀ ζ₁ ζ₂ - trilinRe P₂ ζ₀ ζ₁ ζ₂ =
      d 1 1 1 - d (-Complex.I) 1 (-Complex.I) - d (-Complex.I) (-Complex.I) 1 -
        d 1 (-Complex.I) (-Complex.I) := by simp only [hd, trilinRe]; ring
  have eIm : trilinIm P₁ ζ₀ ζ₁ ζ₂ - trilinIm P₂ ζ₀ ζ₁ ζ₂ =
      d (-Complex.I) 1 1 + d 1 1 (-Complex.I) + d 1 (-Complex.I) 1 -
        d (-Complex.I) (-Complex.I) (-Complex.I) := by simp only [hd, trilinIm]; ring
  have p1 := piece 1 one_mem 1 one_mem 1 one_mem
  have p2 := piece _ I_mem 1 one_mem _ I_mem
  have p3 := piece _ I_mem _ I_mem 1 one_mem
  have p4 := piece 1 one_mem _ I_mem _ I_mem
  have p5 := piece _ I_mem 1 one_mem 1 one_mem
  have p6 := piece 1 one_mem 1 one_mem _ I_mem
  have p7 := piece 1 one_mem _ I_mem 1 one_mem
  have p8 := piece _ I_mem _ I_mem _ I_mem
  have h4 : 0 ≤ 4 * ε ^ 2 := by positivity
  refine (mul_le_mul_of_nonneg_left (hnorm _ _) h4).trans ?_
  rw [eRe, eIm]
  have abs4 : ∀ w x y z : ℝ, |w - x - y - z| ≤ |w| + |x| + |y| + |z| := fun w x y z => by
    have := abs_sub (w - x - y) z; have := abs_sub (w - x) y; have := abs_sub w x; linarith
  have abs4' : ∀ w x y z : ℝ, |w + x + y - z| ≤ |w| + |x| + |y| + |z| := fun w x y z => by
    have := abs_sub (w + x + y) z; have := abs_add_le (w + x) y; have := abs_add_le w x
    linarith
  have r1 := abs4 (d 1 1 1) (d (-Complex.I) 1 (-Complex.I)) (d (-Complex.I) (-Complex.I) 1)
    (d 1 (-Complex.I) (-Complex.I))
  have r2 := abs4' (d (-Complex.I) 1 1) (d 1 1 (-Complex.I)) (d 1 (-Complex.I) 1)
    (d (-Complex.I) (-Complex.I) (-Complex.I))
  nlinarith

end MathlibExt.Analysis.Scattering.QuadGradForward3D
