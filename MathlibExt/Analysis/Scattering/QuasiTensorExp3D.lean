/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.QuasiTensorPolar3D
public import MathlibExt.Analysis.Scattering.QuadGradExp3D

/-!
# Harmonic exponentials and the exact trilinear identity (rung R4a)

For null `ζ₀, ζ₁, ζ₂` the trilinear form `I_P(v₀; v₁, v₂) = ∫_Q ∇v₀ᵀ A₁ ∇(v₁v₂)` of the
exponentials `e_ζ = e^{ζ·x}` is, with no remainder,
`∫_Q ζ₀ᵀ A₁(x) (ζ₁ + ζ₂) e^{(ζ₀+ζ₁+ζ₂)·x} dx` (`tTrilinC_eq`, `integral_kerT`); for
`ζ₀ + ζ₁ + ζ₂ = −iξ` this is `ζ₀ᵀ Â₁(ξ) (ζ₁ + ζ₂)` with `Â` the Fourier transform over `Q`.
`lemmaPCT` is Lemma P′ for complex exponentials, from eight real instances of `lemmaPT`.
The exponentials `eZ`, `gE` and `FQz` are #1419's.
-/

@[expose] public section

noncomputable section

open Set Real MeasureTheory

namespace MathlibExt.Analysis.Scattering.QuasiTensorForward3D

open MathlibExt.Analysis.Scattering.QuadGradForward3D
open MathlibExt.Analysis.Scattering.QuadGradStability3D
open MathlibExt.Analysis.Scattering.QuasiTensorStability3D

lemma isHarmData_gE (c : ℂ) {ζ : Fin 3 → ℂ} (hζ : IsNull ζ) : IsHarmData (gE c ζ) :=
  ⟨contDiff_gE c ζ, lap_gE c hζ⟩

/-- The integrand of `tTrilin` with free derivatives (equal to it inside `Q`). -/
def tIntg {N : ℕ} (P : TCoeff (N + 1)) (v₀ v₁ v₂ : R3 → ℝ) (x : R3) : ℝ :=
  ∑ i, (qFlux P v₁ v₂ i x + qFlux P v₂ v₁ i x) * pd i v₀ x

lemma tTrilin_eq_tIntg {N : ℕ} (P : TCoeff (N + 1)) (v₀ v₁ v₂ : R3 → ℝ) :
    tTrilin P v₀ v₁ v₂ = ∫ x in cubeQ, tIntg P v₀ v₁ v₂ x :=
  setIntegral_congr_fun isOpen_cubeQ.measurableSet fun x hx => by
    simp only [tIntg, pdW_eq_pd _ _ hx]

/-- The symbol `ζ₀ᵀ A₁(x) η`. -/
def kerT {N : ℕ} (P : TCoeff (N + 1)) (ζ₀ η : Fin 3 → ℂ) (x : R3) : ℂ :=
  ∑ i, ∑ j, ζ₀ i * (P 0 i j x : ℂ) * η j

/-- Real part of the trilinear form of three exponentials, as four real trilinear forms. -/
def tTrilinRe {N : ℕ} (P : TCoeff (N + 1)) (ζ₀ ζ₁ ζ₂ : Fin 3 → ℂ) : ℝ :=
  tTrilin P (gE 1 ζ₀) (gE 1 ζ₁) (gE 1 ζ₂) -
    tTrilin P (gE (-Complex.I) ζ₀) (gE 1 ζ₁) (gE (-Complex.I) ζ₂) -
    tTrilin P (gE (-Complex.I) ζ₀) (gE (-Complex.I) ζ₁) (gE 1 ζ₂) -
      tTrilin P (gE 1 ζ₀) (gE (-Complex.I) ζ₁) (gE (-Complex.I) ζ₂)

/-- Imaginary part, likewise. -/
def tTrilinIm {N : ℕ} (P : TCoeff (N + 1)) (ζ₀ ζ₁ ζ₂ : Fin 3 → ℂ) : ℝ :=
  tTrilin P (gE (-Complex.I) ζ₀) (gE 1 ζ₁) (gE 1 ζ₂) +
    tTrilin P (gE 1 ζ₀) (gE 1 ζ₁) (gE (-Complex.I) ζ₂) +
    tTrilin P (gE 1 ζ₀) (gE (-Complex.I) ζ₁) (gE 1 ζ₂) -
      tTrilin P (gE (-Complex.I) ζ₀) (gE (-Complex.I) ζ₁) (gE (-Complex.I) ζ₂)

lemma tPointwise_re {N : ℕ} (P : TCoeff (N + 1)) (ζ₀ ζ₁ ζ₂ : Fin 3 → ℂ) (x : R3) :
    tIntg P (gE 1 ζ₀) (gE 1 ζ₁) (gE 1 ζ₂) x -
        tIntg P (gE (-Complex.I) ζ₀) (gE 1 ζ₁) (gE (-Complex.I) ζ₂) x -
        tIntg P (gE (-Complex.I) ζ₀) (gE (-Complex.I) ζ₁) (gE 1 ζ₂) x -
        tIntg P (gE 1 ζ₀) (gE (-Complex.I) ζ₁) (gE (-Complex.I) ζ₂) x =
      (kerT P ζ₀ (ζ₁ + ζ₂) x * eZ (ζ₀ + ζ₁ + ζ₂) x).re := by
  rw [← eZ_mul3]
  simp only [tIntg, qFlux, pd_gE, gE, kerT, Fin.sum_univ_three, Pi.add_apply, Complex.mul_re,
    Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im]
  ring

lemma tPointwise_im {N : ℕ} (P : TCoeff (N + 1)) (ζ₀ ζ₁ ζ₂ : Fin 3 → ℂ) (x : R3) :
    tIntg P (gE (-Complex.I) ζ₀) (gE 1 ζ₁) (gE 1 ζ₂) x +
        tIntg P (gE 1 ζ₀) (gE 1 ζ₁) (gE (-Complex.I) ζ₂) x +
        tIntg P (gE 1 ζ₀) (gE (-Complex.I) ζ₁) (gE 1 ζ₂) x -
        tIntg P (gE (-Complex.I) ζ₀) (gE (-Complex.I) ζ₁) (gE (-Complex.I) ζ₂) x =
      (kerT P ζ₀ (ζ₁ + ζ₂) x * eZ (ζ₀ + ζ₁ + ζ₂) x).im := by
  rw [← eZ_mul3]
  simp only [tIntg, qFlux, pd_gE, gE, kerT, Fin.sum_univ_three, Pi.add_apply, Complex.mul_re,
    Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im]
  ring

lemma integrableOn_tIntg_gE {a M : ℝ} {N : ℕ} {P : TCoeff (N + 1)} (hP : TClass a M (N + 1) P)
    (c₀ c₁ c₂ : ℂ) (ζ₀ ζ₁ ζ₂ : Fin 3 → ℂ) :
    IntegrableOn (tIntg P (gE c₀ ζ₀) (gE c₁ ζ₁) (gE c₂ ζ₂)) cubeQ := by
  refine integrableOn_cubeQ_of_continuousOn (Continuous.continuousOn ?_)
  unfold tIntg
  refine continuous_finsetSum _ fun i _ => ?_
  refine ((continuous_qFlux hP (contDiff_gE (n := 0) c₁ ζ₁).continuous (contDiff_gE c₂ ζ₂) i).add
    (continuous_qFlux hP (contDiff_gE (n := 0) c₂ ζ₂).continuous (contDiff_gE c₁ ζ₁) i)).mul ?_
  rw [pd_gE]; exact (contDiff_gE (n := 0) _ ζ₀).continuous

lemma tTrilinRe_eq {a M : ℝ} {N : ℕ} {P : TCoeff (N + 1)} (hP : TClass a M (N + 1) P)
    (ζ₀ ζ₁ ζ₂ : Fin 3 → ℂ) :
    tTrilinRe P ζ₀ ζ₁ ζ₂ = ∫ x in cubeQ, (kerT P ζ₀ (ζ₁ + ζ₂) x * eZ (ζ₀ + ζ₁ + ζ₂) x).re := by
  have i := integrableOn_tIntg_gE hP
  rw [tTrilinRe, tTrilin_eq_tIntg, tTrilin_eq_tIntg, tTrilin_eq_tIntg, tTrilin_eq_tIntg,
    ← integral_sub (i _ _ _ _ _ _) (i _ _ _ _ _ _),
    ← integral_sub ((i _ _ _ _ _ _).fun_sub (i _ _ _ _ _ _)) (i _ _ _ _ _ _),
    ← integral_sub (((i _ _ _ _ _ _).fun_sub (i _ _ _ _ _ _)).fun_sub (i _ _ _ _ _ _))
      (i _ _ _ _ _ _)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => tPointwise_re P ζ₀ ζ₁ ζ₂ x)

lemma tTrilinIm_eq {a M : ℝ} {N : ℕ} {P : TCoeff (N + 1)} (hP : TClass a M (N + 1) P)
    (ζ₀ ζ₁ ζ₂ : Fin 3 → ℂ) :
    tTrilinIm P ζ₀ ζ₁ ζ₂ = ∫ x in cubeQ, (kerT P ζ₀ (ζ₁ + ζ₂) x * eZ (ζ₀ + ζ₁ + ζ₂) x).im := by
  have i := integrableOn_tIntg_gE hP
  rw [tTrilinIm, tTrilin_eq_tIntg, tTrilin_eq_tIntg, tTrilin_eq_tIntg, tTrilin_eq_tIntg,
    ← integral_add (i _ _ _ _ _ _) (i _ _ _ _ _ _),
    ← integral_add ((i _ _ _ _ _ _).fun_add (i _ _ _ _ _ _)) (i _ _ _ _ _ _),
    ← integral_sub (((i _ _ _ _ _ _).fun_add (i _ _ _ _ _ _)).fun_add (i _ _ _ _ _ _))
      (i _ _ _ _ _ _)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => tPointwise_im P ζ₀ ζ₁ ζ₂ x)

lemma continuous_kerT {a M : ℝ} {N : ℕ} {P : TCoeff (N + 1)} (hP : TClass a M (N + 1) P)
    (ζ₀ η : Fin 3 → ℂ) : Continuous (kerT P ζ₀ η) := by
  unfold kerT
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (continuous_const.mul (Complex.continuous_ofReal.comp (hP.2 0 i j).1.continuous)).mul
      continuous_const

/-- The complex trilinear form of three exponentials. -/
def tTrilinC {N : ℕ} (P : TCoeff (N + 1)) (ζ₀ ζ₁ ζ₂ : Fin 3 → ℂ) : ℂ :=
  (tTrilinRe P ζ₀ ζ₁ ζ₂ : ℂ) + Complex.I * tTrilinIm P ζ₀ ζ₁ ζ₂

/-- **Exact identity** (no remainder):
`I_P(e_{ζ₀}; e_{ζ₁}, e_{ζ₂}) = ∫_Q ζ₀ᵀ A₁ (ζ₁ + ζ₂) e_{ζ₀+ζ₁+ζ₂}`. -/
theorem tTrilinC_eq {a M : ℝ} {N : ℕ} {P : TCoeff (N + 1)} (hP : TClass a M (N + 1) P)
    (ζ₀ ζ₁ ζ₂ : Fin 3 → ℂ) :
    tTrilinC P ζ₀ ζ₁ ζ₂ = ∫ x in cubeQ, kerT P ζ₀ (ζ₁ + ζ₂) x * eZ (ζ₀ + ζ₁ + ζ₂) x := by
  have hint : IntegrableOn (fun x => kerT P ζ₀ (ζ₁ + ζ₂) x * eZ (ζ₀ + ζ₁ + ζ₂) x) cubeQ :=
    integrableOn_cubeQ_of_continuousOnC
      (((continuous_kerT hP ζ₀ _).mul (continuous_eZ _)).continuousOn)
  apply Complex.ext
  · rw [tTrilinC, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, tTrilinRe_eq hP]
    have := integral_re (𝕜 := ℂ) hint
    simp only [RCLike.re_to_complex] at this
    rw [this]; ring
  · rw [tTrilinC, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, tTrilinIm_eq hP]
    have := integral_im (𝕜 := ℂ) hint
    simp only [RCLike.im_to_complex] at this
    rw [this]; ring

/-- The symbol integrates to `ζ₀ᵀ Â₁ η` (`Â₁` = transform over `Q` at `ζ`). -/
theorem integral_kerT {a M : ℝ} {N : ℕ} {P : TCoeff (N + 1)} (hP : TClass a M (N + 1) P)
    (ζ₀ η ζ : Fin 3 → ℂ) :
    ∫ x in cubeQ, kerT P ζ₀ η x * eZ ζ x = ∑ i, ∑ j, ζ₀ i * η j * FQz (P 0 i j) ζ := by
  have hi : ∀ f : R3 → ℝ, Continuous f → IntegrableOn (fun x => (f x : ℂ) * eZ ζ x) cubeQ :=
    fun f hf => integrableOn_cubeQ_of_continuousOnC
      (((Complex.continuous_ofReal.comp hf).mul (continuous_eZ ζ)).continuousOn)
  have hij : ∀ i j, IntegrableOn (fun x => ζ₀ i * η j * ((P 0 i j x : ℂ) * eZ ζ x)) cubeQ :=
    fun i j => (hi _ (hP.2 0 i j).1.continuous).const_mul _
  simp only [FQz, ← integral_const_mul]
  have h1 : ∀ i, ∑ j, ∫ x in cubeQ, ζ₀ i * η j * ((P 0 i j x : ℂ) * eZ ζ x) =
      ∫ x in cubeQ, ∑ j, ζ₀ i * η j * ((P 0 i j x : ℂ) * eZ ζ x) :=
    fun i => (integral_finsetSum _ fun j _ => hij i j).symm
  rw [Finset.sum_congr rfl fun i _ => h1 i,
    ← integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hij i j]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [kerT, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **Lemma P′, complex exponentials.** For null `ζ₀, ζ₁, ζ₂` with `C⁴` sizes of the real and
imaginary parts of `e_{ζ₁}, e_{ζ₂}` at most `ρ`, `|∇ Re/Im e_{ζ₀}| ≤ S` on `Q` and
`‖Re/Im e_{ζ₀}‖_{L²(∂Q)} ≤ F`: `2ε² |ΔI(e_{ζ₀}; e_{ζ₁}, e_{ζ₂})| ≤ 8(2δF + 4E(2ερ)³S)`. -/
theorem lemmaPCT {a : ℝ} (ha : 0 < a) (ha2 : a < π / 2) (M : ℝ) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ ∃ E : ℝ, 0 ≤ E ∧ ∀ N : ℕ, ∀ P P' : TCoeff (N + 1),
      TClass a M (N + 1) P → TClass a M (N + 1) P' →
      ∀ ρ₀ δ : ℝ, 0 ≤ δ → TDataClose ρ₀ r₀ δ P P' →
      ∀ ζ₀ ζ₁ ζ₂ : Fin 3 → ℂ, IsNull ζ₀ → IsNull ζ₁ → IsNull ζ₂ →
      ∀ ρ ε S F : ℝ, 0 ≤ ρ → 0 < ε → 2 * ε * ρ ≤ ρ₁ → 2 * ε * ρ ≤ ρ₀ →
      (∀ c ∈ ({1, -Complex.I} : Set ℂ), C4Le (gE c ζ₁) ρ ∧ C4Le (gE c ζ₂) ρ ∧
        √(faceL2Sq (gE c ζ₀)) ≤ F ∧ ∀ x ∈ cubeQ, ∀ i, |pdW i (gE c ζ₀) x| ≤ S) →
        2 * ε ^ 2 * ‖tTrilinC P ζ₀ ζ₁ ζ₂ - tTrilinC P' ζ₀ ζ₁ ζ₂‖ ≤
          8 * (2 * δ * F + 4 * E * (2 * ε * ρ) ^ 3 * S) := by
  obtain ⟨ρ₁, hρ₁, E, hE, hPT⟩ := lemmaPT ha ha2 M hr₀
  refine ⟨ρ₁, hρ₁, E, hE, ?_⟩
  intro N P P' hP hP' ρ₀ δ hδ hD ζ₀ ζ₁ ζ₂ h₀ h₁ h₂ ρ ε S F hρ hε hρ₁' hρ₀' hsz
  have one_mem : (1 : ℂ) ∈ ({1, -Complex.I} : Set ℂ) := by simp
  have I_mem : (-Complex.I) ∈ ({1, -Complex.I} : Set ℂ) := by simp
  have hS0 : 0 ≤ S := (abs_nonneg _).trans ((hsz 1 one_mem).2.2.2 (fun _ => π / 2) (by
    simp only [cubeQ, mem_pi, mem_univ, mem_Ioo, forall_const]
    exact ⟨by positivity, by linarith [Real.pi_pos]⟩) 0)
  have piece : ∀ c₀ ∈ ({1, -Complex.I} : Set ℂ), ∀ c₁ ∈ ({1, -Complex.I} : Set ℂ),
      ∀ c₂ ∈ ({1, -Complex.I} : Set ℂ),
      2 * ε ^ 2 * |tTrilin P (gE c₀ ζ₀) (gE c₁ ζ₁) (gE c₂ ζ₂) -
        tTrilin P' (gE c₀ ζ₀) (gE c₁ ζ₁) (gE c₂ ζ₂)| ≤ 2 * δ * F + 4 * E * (2 * ε * ρ) ^ 3 * S := by
    intro c₀ hc₀ c₁ hc₁ c₂ hc₂
    refine (hPT N P P' hP hP' ρ₀ δ hδ hD _ _ (isHarmData_gE c₁ h₁) (isHarmData_gE c₂ h₂) ρ ε hρ
      hε (hsz c₁ hc₁).1 (hsz c₂ hc₂).2.1 hρ₁' hρ₀' _ S (contDiff_gE c₀ ζ₀) (lap_gE c₀ h₀)
      (hsz c₀ hc₀).2.2.2).trans ?_
    have := (hsz c₀ hc₀).2.2.1
    gcongr
  have hnorm : ∀ x y : ℝ, ‖(x : ℂ) + Complex.I * y‖ ≤ |x| + |y| := fun x y => by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
  have e : tTrilinC P ζ₀ ζ₁ ζ₂ - tTrilinC P' ζ₀ ζ₁ ζ₂ =
      ((tTrilinRe P ζ₀ ζ₁ ζ₂ - tTrilinRe P' ζ₀ ζ₁ ζ₂ : ℝ) : ℂ) +
        Complex.I * ((tTrilinIm P ζ₀ ζ₁ ζ₂ - tTrilinIm P' ζ₀ ζ₁ ζ₂ : ℝ) : ℂ) := by
    simp only [tTrilinC]; push_cast; ring
  rw [e]
  set d := fun (c₀ c₁ c₂ : ℂ) => tTrilin P (gE c₀ ζ₀) (gE c₁ ζ₁) (gE c₂ ζ₂) -
    tTrilin P' (gE c₀ ζ₀) (gE c₁ ζ₁) (gE c₂ ζ₂) with hd
  have eRe : tTrilinRe P ζ₀ ζ₁ ζ₂ - tTrilinRe P' ζ₀ ζ₁ ζ₂ =
      d 1 1 1 - d (-Complex.I) 1 (-Complex.I) - d (-Complex.I) (-Complex.I) 1 -
        d 1 (-Complex.I) (-Complex.I) := by simp only [hd, tTrilinRe]; ring
  have eIm : tTrilinIm P ζ₀ ζ₁ ζ₂ - tTrilinIm P' ζ₀ ζ₁ ζ₂ =
      d (-Complex.I) 1 1 + d 1 1 (-Complex.I) + d 1 (-Complex.I) 1 -
        d (-Complex.I) (-Complex.I) (-Complex.I) := by simp only [hd, tTrilinIm]; ring
  have p1 := piece 1 one_mem 1 one_mem 1 one_mem
  have p2 := piece _ I_mem 1 one_mem _ I_mem
  have p3 := piece _ I_mem _ I_mem 1 one_mem
  have p4 := piece 1 one_mem _ I_mem _ I_mem
  have p5 := piece _ I_mem 1 one_mem 1 one_mem
  have p6 := piece 1 one_mem 1 one_mem _ I_mem
  have p7 := piece 1 one_mem _ I_mem 1 one_mem
  have p8 := piece _ I_mem _ I_mem _ I_mem
  have h4 : 0 ≤ 2 * ε ^ 2 := by positivity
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

end MathlibExt.Analysis.Scattering.QuasiTensorForward3D
