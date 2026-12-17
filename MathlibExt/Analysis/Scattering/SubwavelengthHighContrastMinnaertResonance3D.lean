/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Subwavelength high-contrast Minnaert resonances: the capacitance-matrix model

Board rung **P5 `SubwavelengthHighContrastMinnaertResonance3D`**. Model statement, labelled as such:
the exact resonance asymptotics of `N` high-contrast bubbles `D_1, …, D_N ⊂ ℝ³` (Ammari–Davies–
Hiltunen–Yu) need layer-potential theory (single-layer operator `S_D`, Gohberg–Sigal pole
perturbation) that is not formalized here. This file proves the **capacitance-matrix model**
those asymptotics reduce to at leading order: the capacitance matrix `C` (symmetric positive
definite, an INPUT here), the volume matrix `V = diag |D_i|`, the generalized capacitance matrix
`V⁻¹ C`, and the model resonances `ωₙ = v_b √(δ λₙ(V⁻¹ C))`, `δ = ρ_b / ρ`.

## Main results

* `symCap_posDef`, `charpoly_genCap`, `charpoly_genCap_eq_prod`, `capEig_pos`: `V⁻¹ C` is
  similar to the SPD matrix `V^{-1/2} C V^{-1/2}`; its `N` eigenvalues are real and positive.
* `det_sub_smul_volMat`, `exists_genEig_iff`, `genEig_pos`, `genCap_mulVec_iff`:
  `det (C - μ V) = ∏|D_i| ∏ₙ (λₙ - μ)`; `C x = μ V x` has a nonzero solution iff `μ = λₙ`.
* `isUnit_sub_smul_volMat_iff`, `existsUnique_forced`: the forced monopole system
  `(C - μ V) q = f` is uniquely solvable exactly off the resonances.
* `minnaertFreq_pos`, `minnaertFreq_sq`, `minnaertFreq_eq_sqrt_mul`, `tendsto_minnaertFreq`,
  `resonance_iff`: the model frequencies are `O(√δ)` and are exactly the frequencies carrying a
  nonzero mode.
* `minnaertFreq_single`, `minnaertFreq_sphere`, `minnaert_classical`: one bubble resonates at
  `v_b √(δ cap / |D|)`; with the ball's capacitance `sphereCap R = 4πR` and volume
  `ballVol R = 4πR³/3` this is
  `v_b √(3δ)/R = √(3κ_b/ρ)/R`, Minnaert's 1933 formula.
* `radius_eq_of_minnaertFreq`, `vol_eq_of_minnaertFreq`, `prod_vol_eq`: radius / volume recovery
  from the measured resonances.
* `tendsto_monopoleField`: monopole expansion `u = ∑ qⱼ e^{ik|x-zⱼ|}/(4π|x-zⱼ|)` has far field
  `(4π)⁻¹ ∑ qⱼ e^{-ik⟪θ, zⱼ⟫}`.
* `farChar_injective`, `measureFarField_injective`, `monopole_unique`: the far field on `ℝ³`
  determines positions and strengths (independence of characters).
* `subwavelengthHighContrastMinnaertResonance3D`: capstone.

## NOT ATTACKED

* The derivation of the capacitance model from the transmission problem (layer potentials,
  `S_D^{-1}`, the `O(δ)` remainder of `ωₙ`), the imaginary (radiative) part of the resonances.
* The values `cap = 4πR`, `|B_R| = 4πR³/3` are taken as the standard values, not derived from the
  single-layer potential of the sphere.
* That `monopoleGreen` solves the Helmholtz equation (proved elsewhere on main for
  `helmholtzGreen3D`; not imported here to keep the file Mathlib-only).
* Recovery from far-field data at a single frequency or limited aperture; positions are
  recovered from the far field as a function on all of `ℝ³`.
-/

@[expose] public section

noncomputable section

open Matrix Polynomial

namespace MathlibExt.Analysis.Scattering.SubwavelengthHighContrastMinnaertResonance3D

section Capacitance

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The volume matrix `V = diag(|D_1|, …, |D_N|)`. -/
def volMat (vol : ι → ℝ) : Matrix ι ι ℝ := diagonal vol

/-- `V^{-1/2} = diag(|D_i|^{-1/2})`. -/
def invSqrtVol (vol : ι → ℝ) : Matrix ι ι ℝ := diagonal fun i => (Real.sqrt (vol i))⁻¹

/-- The generalized capacitance matrix `𝒞 = V⁻¹ C`. -/
def genCap (C : Matrix ι ι ℝ) (vol : ι → ℝ) : Matrix ι ι ℝ := diagonal (fun i => (vol i)⁻¹) * C

/-- The symmetrized generalized capacitance matrix `V^{-1/2} C V^{-1/2}`. -/
def symCap (C : Matrix ι ι ℝ) (vol : ι → ℝ) : Matrix ι ι ℝ :=
  invSqrtVol vol * C * invSqrtVol vol

theorem symCap_posDef {C : Matrix ι ι ℝ} {vol : ι → ℝ} (hC : C.PosDef) (hv : ∀ i, 0 < vol i) :
    (symCap C vol).PosDef := by
  have hD : (invSqrtVol vol)ᴴ = invSqrtVol vol := by
    simp [invSqrtVol]
  have hinj : Function.Injective (invSqrtVol vol).mulVec := by
    rw [mulVec_injective_iff_isUnit, invSqrtVol, isUnit_diagonal, Pi.isUnit_iff]
    intro i
    exact (inv_pos.2 (Real.sqrt_pos.2 (hv i))).ne'.isUnit
  have := hC.conjTranspose_mul_mul_same hinj
  rwa [hD] at this

theorem charpoly_genCap {C : Matrix ι ι ℝ} {vol : ι → ℝ} (hv : ∀ i, 0 < vol i) :
    (genCap C vol).charpoly = (symCap C vol).charpoly := by
  have hsq : diagonal (fun i => (vol i)⁻¹) = invSqrtVol vol * invSqrtVol vol := by
    rw [invSqrtVol, diagonal_mul_diagonal]
    congr 1
    funext i
    rw [← mul_inv, Real.mul_self_sqrt (hv i).le]
  rw [genCap, symCap, hsq, mul_assoc, charpoly_mul_comm]

/-- The model resonance eigenvalues `λ_1, …, λ_N` (eigenvalues of `V^{-1/2} C V^{-1/2}`, hence of
`V⁻¹ C`). -/
def capEig {C : Matrix ι ι ℝ} {vol : ι → ℝ} (hC : C.PosDef) (hv : ∀ i, 0 < vol i) : ι → ℝ :=
  (symCap_posDef hC hv).1.eigenvalues

theorem capEig_pos {C : Matrix ι ι ℝ} {vol : ι → ℝ} (hC : C.PosDef) (hv : ∀ i, 0 < vol i)
    (n : ι) : 0 < capEig hC hv n :=
  (symCap_posDef hC hv).eigenvalues_pos n

theorem charpoly_genCap_eq_prod {C : Matrix ι ι ℝ} {vol : ι → ℝ} (hC : C.PosDef)
    (hv : ∀ i, 0 < vol i) :
    (genCap C vol).charpoly = ∏ n, (X - Polynomial.C (capEig hC hv n)) := by
  rw [charpoly_genCap hv, (symCap_posDef hC hv).1.charpoly_eq]
  rfl

theorem det_symCap_sub {C : Matrix ι ι ℝ} {vol : ι → ℝ} (hC : C.PosDef) (hv : ∀ i, 0 < vol i)
    (μ : ℝ) : (symCap C vol - μ • (1 : Matrix ι ι ℝ)).det = ∏ n, (capEig hC hv n - μ) := by
  have h := eval_charpoly (symCap C vol) μ
  rw [(symCap_posDef hC hv).1.charpoly_eq, eval_prod] at h
  have h2 : symCap C vol - μ • (1 : Matrix ι ι ℝ) = -(scalar ι μ - symCap C vol) := by
    rw [neg_sub, scalar_apply, smul_one_eq_diagonal]
  rw [h2, det_neg, ← h]
  simp only [eval_sub, eval_X, eval_C]
  rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun n _ => ?_
  simp only [capEig, RCLike.ofReal_real_eq_id, id]
  ring

theorem volMat_mul_symCap {C : Matrix ι ι ℝ} {vol : ι → ℝ} (hv : ∀ i, 0 < vol i) (μ : ℝ) :
    C - μ • volMat vol = diagonal (fun i => Real.sqrt (vol i)) *
      (symCap C vol - μ • (1 : Matrix ι ι ℝ)) * diagonal (fun i => Real.sqrt (vol i)) := by
  have hE : diagonal (fun i => Real.sqrt (vol i)) * invSqrtVol vol = 1 := by
    rw [invSqrtVol, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    exact mul_inv_cancel₀ (Real.sqrt_pos.2 (hv i)).ne'
  have hE' : invSqrtVol vol * diagonal (fun i => Real.sqrt (vol i)) = 1 := by
    rw [invSqrtVol, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    exact inv_mul_cancel₀ (Real.sqrt_pos.2 (hv i)).ne'
  have hV : volMat vol = diagonal (fun i => Real.sqrt (vol i)) *
      diagonal (fun i => Real.sqrt (vol i)) := by
    rw [volMat, diagonal_mul_diagonal]
    congr 1
    funext i
    rw [Real.mul_self_sqrt (hv i).le]
  rw [mul_sub, sub_mul, symCap, ← mul_assoc, ← mul_assoc, hE, one_mul, mul_assoc, hE', mul_one,
    mul_smul_comm, mul_one, smul_mul_assoc, hV]

/-- **Resonance determinant.** `det (C - μ V) = |D_1| ⋯ |D_N| · ∏ₙ (λₙ - μ)`. -/
theorem det_sub_smul_volMat {C : Matrix ι ι ℝ} {vol : ι → ℝ} (hC : C.PosDef)
    (hv : ∀ i, 0 < vol i) (μ : ℝ) :
    (C - μ • volMat vol).det = (∏ i, vol i) * ∏ n, (capEig hC hv n - μ) := by
  rw [volMat_mul_symCap hv, det_mul, det_mul, det_symCap_sub hC hv, det_diagonal]
  rw [mul_comm _ (∏ i, Real.sqrt (vol i)), ← mul_assoc, ← Finset.prod_mul_distrib]
  congr 2
  funext i
  exact Real.mul_self_sqrt (hv i).le

/-- Every generalized eigenvalue `C x = μ V x`, `x ≠ 0`, is positive (Rayleigh quotient). -/
theorem genEig_pos {C : Matrix ι ι ℝ} {vol : ι → ℝ} (hC : C.PosDef) (hv : ∀ i, 0 < vol i)
    {x : ι → ℝ} (hx : x ≠ 0) {μ : ℝ} (h : C *ᵥ x = μ • (volMat vol *ᵥ x)) : 0 < μ := by
  have h1 := hC.dotProduct_mulVec_pos hx
  have hV : (volMat vol).PosDef := posDef_diagonal_iff.2 hv
  have h2 := hV.dotProduct_mulVec_pos hx
  rw [h, dotProduct_smul, smul_eq_mul] at h1
  exact pos_of_mul_pos_left h1 h2.le

/-- The generalized eigenproblem `C x = μ V x` is the eigenproblem of `V⁻¹ C`. -/
theorem genCap_mulVec_iff {C : Matrix ι ι ℝ} {vol : ι → ℝ} (hv : ∀ i, 0 < vol i)
    (x : ι → ℝ) (μ : ℝ) :
    genCap C vol *ᵥ x = μ • x ↔ C *ᵥ x = μ • (volMat vol *ᵥ x) := by
  have h1 : diagonal vol * diagonal (fun i => (vol i)⁻¹) = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    exact mul_inv_cancel₀ (hv i).ne'
  have h2 : diagonal (fun i => (vol i)⁻¹) * diagonal vol = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    exact inv_mul_cancel₀ (hv i).ne'
  rw [genCap, volMat]
  constructor
  · intro h
    have := congrArg (fun y => diagonal vol *ᵥ y) h
    simp only [mulVec_mulVec, ← mul_assoc, h1, one_mul, mulVec_smul] at this
    exact this
  · intro h
    rw [← mulVec_mulVec, h, mulVec_smul, mulVec_mulVec, h2, one_mulVec]

/-- **The model resonances are exactly the eigenvalues `λₙ`.** -/
theorem exists_genEig_iff {C : Matrix ι ι ℝ} {vol : ι → ℝ} (hC : C.PosDef)
    (hv : ∀ i, 0 < vol i) (μ : ℝ) :
    (∃ x ≠ 0, C *ᵥ x = μ • (volMat vol *ᵥ x)) ↔ ∃ n, μ = capEig hC hv n := by
  have hiff : (∃ x ≠ 0, C *ᵥ x = μ • (volMat vol *ᵥ x)) ↔
      ∃ x ≠ 0, (C - μ • volMat vol) *ᵥ x = 0 := by
    simp only [sub_mulVec, smul_mulVec, sub_eq_zero]
  rw [hiff, exists_mulVec_eq_zero_iff, det_sub_smul_volMat hC hv,
    mul_eq_zero, Finset.prod_eq_zero_iff, Finset.prod_eq_zero_iff]
  constructor
  · rintro (⟨i, -, hi⟩ | ⟨n, -, hn⟩)
    · exact absurd hi (hv i).ne'
    · exact ⟨n, (sub_eq_zero.1 hn).symm⟩
  · rintro ⟨n, rfl⟩
    exact Or.inr ⟨n, Finset.mem_univ _, sub_self _⟩

/-- Off the resonances the forced monopole system `(C - μ V) q = f` is uniquely solvable. -/
theorem isUnit_sub_smul_volMat_iff {C : Matrix ι ι ℝ} {vol : ι → ℝ} (hC : C.PosDef)
    (hv : ∀ i, 0 < vol i) (μ : ℝ) :
    IsUnit (C - μ • volMat vol) ↔ ∀ n, μ ≠ capEig hC hv n := by
  rw [isUnit_iff_isUnit_det, det_sub_smul_volMat hC hv, isUnit_iff_ne_zero, mul_ne_zero_iff,
    Finset.prod_ne_zero_iff, Finset.prod_ne_zero_iff]
  constructor
  · rintro ⟨-, h⟩ n hn
    exact h n (Finset.mem_univ _) (by rw [hn, sub_self])
  · intro h
    exact ⟨fun i _ => (hv i).ne', fun n _ => sub_ne_zero.2 (h n).symm⟩

theorem existsUnique_forced {C : Matrix ι ι ℝ} {vol : ι → ℝ} (hC : C.PosDef)
    (hv : ∀ i, 0 < vol i) {μ : ℝ} (hμ : ∀ n, μ ≠ capEig hC hv n) (f : ι → ℝ) :
    ∃! q : ι → ℝ, (C - μ • volMat vol) *ᵥ q = f := by
  have hu := (isUnit_sub_smul_volMat_iff hC hv μ).2 hμ
  refine ⟨(C - μ • volMat vol)⁻¹ *ᵥ f, ?_, fun q hq => ?_⟩
  · simp only
    rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hu), one_mulVec]
  · rw [← hq, mulVec_mulVec, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 hu), one_mulVec]

/-- **Volume recovery (product form).** `|D_1| ⋯ |D_N| = det C / (λ_1 ⋯ λ_N)`. -/
theorem prod_vol_eq {C : Matrix ι ι ℝ} {vol : ι → ℝ} (hC : C.PosDef) (hv : ∀ i, 0 < vol i) :
    ∏ i, vol i = C.det / ∏ n, capEig hC hv n := by
  have h := det_sub_smul_volMat hC hv 0
  simp only [zero_smul, sub_zero] at h
  rw [h, mul_div_assoc, div_self (Finset.prod_ne_zero_iff.2 fun n _ => (capEig_pos hC hv n).ne'),
    mul_one]

end Capacitance

section Minnaert

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The model Minnaert resonant frequencies `ωₙ = v_b √(δ λₙ)`, `δ = ρ_b / ρ` the density
contrast and `v_b` the wave speed inside the bubbles. -/
def minnaertFreq {C : Matrix ι ι ℝ} {vol : ι → ℝ} (hC : C.PosDef) (hv : ∀ i, 0 < vol i)
    (δ vb : ℝ) (n : ι) : ℝ :=
  vb * Real.sqrt (δ * capEig hC hv n)

variable {C : Matrix ι ι ℝ} {vol : ι → ℝ} (hC : C.PosDef) (hv : ∀ i, 0 < vol i)
include hC hv

theorem minnaertFreq_pos {δ vb : ℝ} (hδ : 0 < δ) (hvb : 0 < vb) (n : ι) :
    0 < minnaertFreq hC hv δ vb n :=
  mul_pos hvb (Real.sqrt_pos.2 (mul_pos hδ (capEig_pos hC hv n)))

theorem minnaertFreq_sq {δ : ℝ} (hδ : 0 ≤ δ) (vb : ℝ) (n : ι) :
    minnaertFreq hC hv δ vb n ^ 2 = δ * vb ^ 2 * capEig hC hv n := by
  rw [minnaertFreq, mul_pow, Real.sq_sqrt (mul_nonneg hδ (capEig_pos hC hv n).le)]
  ring

/-- **`O(√δ)` scaling.** `ωₙ(δ) = √δ · v_b √λₙ`. -/
theorem minnaertFreq_eq_sqrt_mul {δ : ℝ} (hδ : 0 ≤ δ) (vb : ℝ) (n : ι) :
    minnaertFreq hC hv δ vb n = Real.sqrt δ * (vb * Real.sqrt (capEig hC hv n)) := by
  rw [minnaertFreq, Real.sqrt_mul hδ]
  ring

theorem tendsto_minnaertFreq (vb : ℝ) (n : ι) :
    Filter.Tendsto (fun δ => minnaertFreq hC hv δ vb n) (nhds 0) (nhds 0) := by
  have hc : Continuous fun δ : ℝ => vb * Real.sqrt (δ * capEig hC hv n) := by fun_prop
  simpa [minnaertFreq] using hc.tendsto 0

/-- **Characterization of the model resonances.** For `δ, v_b > 0`, a frequency `ω > 0` admits a
nonzero mode `C x = (ω² / (δ v_b²)) V x` iff `ω` is one of the `ωₙ`. -/
theorem resonance_iff {δ vb ω : ℝ} (hδ : 0 < δ) (hvb : 0 < vb) (hω : 0 < ω) :
    (∃ x ≠ 0, C *ᵥ x = (ω ^ 2 / (δ * vb ^ 2)) • (volMat vol *ᵥ x)) ↔
      ∃ n, ω = minnaertFreq hC hv δ vb n := by
  rw [exists_genEig_iff hC hv]
  have hd : 0 < δ * vb ^ 2 := by positivity
  refine exists_congr fun n => ?_
  constructor
  · intro h
    have hsq : ω ^ 2 = (minnaertFreq hC hv δ vb n) ^ 2 := by
      rw [minnaertFreq_sq hC hv hδ.le, ← h]
      field_simp
    exact (pow_left_inj₀ hω.le (minnaertFreq_pos hC hv hδ hvb n).le two_ne_zero).1 hsq
  · intro h
    rw [h, minnaertFreq_sq hC hv hδ.le]
    field_simp

end Minnaert

section SingleBubble

/-- One bubble: `C = (cap)`, `V = (vol)`. -/
theorem singleCap_posDef {cap : ℝ} (hcap : 0 < cap) :
    (diagonal fun _ : Unit => cap).PosDef :=
  posDef_diagonal_iff.2 fun _ => hcap

theorem capEig_single {cap v : ℝ} (hcap : 0 < cap) (hv : ∀ _ : Unit, 0 < v) :
    capEig (singleCap_posDef hcap) hv () = cap / v := by
  obtain ⟨n, hn⟩ := (exists_genEig_iff (singleCap_posDef hcap) hv (cap / v)).1
    ⟨fun _ => 1, fun h => one_ne_zero (congrFun h ()), by
      funext i
      simp [volMat, mulVec, dotProduct, diagonal, (hv ()).ne']⟩
  rw [hn]

/-- **Single-bubble Minnaert frequency** `ω_M = v_b √(δ · cap / |D|)`. -/
theorem minnaertFreq_single {cap v : ℝ} (hcap : 0 < cap) (hv : ∀ _ : Unit, 0 < v) (δ vb : ℝ) :
    minnaertFreq (singleCap_posDef hcap) hv δ vb () = vb * Real.sqrt (δ * (cap / v)) := by
  rw [minnaertFreq, capEig_single hcap]

/-- The capacitance `4πR` of the ball of radius `R` (standard value, an input of the model). -/
def sphereCap (R : ℝ) : ℝ := 4 * Real.pi * R

/-- The volume `4πR³/3` of the ball of radius `R`. -/
def ballVol (R : ℝ) : ℝ := 4 / 3 * Real.pi * R ^ 3

theorem sphereCap_pos {R : ℝ} (hR : 0 < R) : 0 < sphereCap R := by
  unfold sphereCap
  positivity

theorem ballVol_pos {R : ℝ} (hR : 0 < R) : 0 < ballVol R := by
  unfold ballVol
  positivity

/-- **Spherical bubble.** With the capacitance `4πR` and volume `4πR³/3` of the ball of radius
`R`, the model resonance is `ω_M = v_b √(3δ) / R`. -/
theorem minnaertFreq_sphere {R : ℝ} (hR : 0 < R) (δ vb : ℝ) (hδ : 0 ≤ δ) :
    minnaertFreq (singleCap_posDef (sphereCap_pos hR)) (fun _ => ballVol_pos hR) δ vb () =
      vb * Real.sqrt (3 * δ) / R := by
  rw [minnaertFreq_single (sphereCap_pos hR)]
  have : δ * (sphereCap R / ballVol R) = 3 * δ / R ^ 2 := by
    unfold sphereCap ballVol
    field_simp
  rw [this, Real.sqrt_div (by positivity), Real.sqrt_sq hR.le]
  ring

/-- **Classical Minnaert formula (1933).** With `δ = ρ_b / ρ` and `v_b = √(κ_b / ρ_b)`,
`ω_M = (1/R) √(3 κ_b / ρ)`. -/
theorem minnaert_classical {R ρ ρb κb : ℝ} (hR : 0 < R) (hρ : 0 < ρ) (hρb : 0 < ρb)
    (hκb : 0 < κb) :
    minnaertFreq (singleCap_posDef (sphereCap_pos hR)) (fun _ => ballVol_pos hR) (ρb / ρ)
        (Real.sqrt (κb / ρb)) () = Real.sqrt (3 * κb / ρ) / R := by
  rw [minnaertFreq_sphere hR _ _ (by positivity), ← Real.sqrt_mul (by positivity)]
  congr 2
  field_simp

/-- **Radius recovery** from the measured Minnaert frequency of a spherical bubble. -/
theorem radius_eq_of_minnaertFreq {R δ vb : ℝ} (hR : 0 < R) (hδ : 0 < δ) (hvb : 0 < vb) :
    R = vb * Real.sqrt (3 * δ) /
      minnaertFreq (singleCap_posDef (sphereCap_pos hR)) (fun _ => ballVol_pos hR) δ vb () := by
  rw [minnaertFreq_sphere hR _ _ hδ.le]
  have : 0 < vb * Real.sqrt (3 * δ) := by positivity
  field_simp

/-- **Single-bubble volume recovery** from the measured Minnaert frequency and the capacitance:
`|D| = δ v_b² cap / ω_M²`. -/
theorem vol_eq_of_minnaertFreq {cap v δ vb : ℝ} (hcap : 0 < cap) (hv : ∀ _ : Unit, 0 < v)
    (hδ : 0 < δ) (hvb : 0 < vb) :
    v = δ * vb ^ 2 * cap / minnaertFreq (singleCap_posDef hcap) hv δ vb () ^ 2 := by
  rw [minnaertFreq_sq _ _ hδ.le, capEig_single hcap hv]
  have := hv ()
  field_simp

end SingleBubble

section Monopole

open Complex

/-- Physical space `ℝ³`. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The plane-wave character `ξ ↦ e^{-i⟪ξ, z⟫}` of a monopole at `z`. -/
def farChar (z : E3) : Multiplicative E3 →* ℂ where
  toFun ξ := Complex.exp (-((inner ℝ (Multiplicative.toAdd ξ) z : ℝ) : ℂ) * I)
  map_one' := by simp
  map_mul' a b := by
    rw [toAdd_mul, inner_add_left, ← Complex.exp_add]
    congr 1
    push_cast
    ring

theorem farChar_apply (z ξ : E3) :
    farChar z (Multiplicative.ofAdd ξ) = Complex.exp (-((inner ℝ ξ z : ℝ) : ℂ) * I) := rfl

theorem farChar_injective : Function.Injective farChar := by
  intro z z' h
  by_contra hne
  have hw : z - z' ≠ 0 := sub_ne_zero.2 hne
  have hn : 0 < ‖z - z'‖ ^ 2 := by positivity
  set ξ : E3 := (Real.pi / ‖z - z'‖ ^ 2) • (z - z')
  have hξ : inner ℝ ξ (z - z') = Real.pi := by
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp
  have h1 := DFunLike.congr_fun h (Multiplicative.ofAdd ξ)
  rw [farChar_apply, farChar_apply] at h1
  have h2 : Complex.exp (-((inner ℝ ξ (z - z') : ℝ) : ℂ) * I) = 1 := by
    rw [inner_sub_right]
    push_cast
    rw [show -(((inner ℝ ξ z : ℝ) : ℂ) - ((inner ℝ ξ z' : ℝ) : ℂ)) * I =
      -((inner ℝ ξ z : ℝ) : ℂ) * I - -((inner ℝ ξ z' : ℝ) : ℂ) * I by ring,
      Complex.exp_sub, h1, div_self (Complex.exp_ne_zero _)]
  rw [hξ, show -((Real.pi : ℝ) : ℂ) * I = -(Real.pi * I) by ring, Complex.exp_neg,
    Complex.exp_pi_mul_I] at h2
  norm_num at h2

/-- The far-field pattern of monopoles of strengths `q j` at positions `z j`:
`F(ξ) = ∑ⱼ qⱼ e^{-i⟪ξ, zⱼ⟫}`. -/
def monopoleFarField {ι : Type*} [Fintype ι] (z : ι → E3) (q : ι → ℂ) (ξ : E3) : ℂ :=
  ∑ j, q j * farChar (z j) (Multiplicative.ofAdd ξ)

/-- The far field of a finitely supported monopole measure. -/
def measureFarField (m : E3 →₀ ℂ) (ξ : E3) : ℂ :=
  m.sum fun w c => c * farChar w (Multiplicative.ofAdd ξ)

/-- **Uniqueness of the monopole measure** (Dedekind–Artin independence of characters). -/
theorem measureFarField_injective : Function.Injective measureFarField := by
  intro m m' h
  have li : LinearIndependent ℂ (fun w : E3 => (⇑(farChar w) : Multiplicative E3 → ℂ)) :=
    (linearIndependent_monoidHom (Multiplicative E3) ℂ).comp farChar farChar_injective
  apply li
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply]
  funext ξ
  have := congrFun h (Multiplicative.toAdd ξ)
  simpa [measureFarField, Finsupp.sum, Finset.sum_apply] using this

/-- The monopole measure `∑ⱼ qⱼ δ_{zⱼ}`. -/
def monopoleMeasure {ι : Type*} [Fintype ι] (z : ι → E3) (q : ι → ℂ) : E3 →₀ ℂ :=
  ∑ j, Finsupp.single (z j) (q j)

theorem monopoleFarField_eq {ι : Type*} [Fintype ι] (z : ι → E3) (q : ι → ℂ) :
    monopoleFarField z q = measureFarField (monopoleMeasure z q) := by
  funext ξ
  rw [measureFarField, monopoleMeasure, ← Finsupp.sum_finsetSum_index (fun _ => by simp)
    (fun _ _ _ => by ring), monopoleFarField]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finsupp.sum_single_index (by simp)]

theorem monopoleMeasure_apply {ι : Type*} [Fintype ι] {z : ι → E3}
    (hz : Function.Injective z) (q : ι → ℂ) (j : ι) : monopoleMeasure z q (z j) = q j := by
  classical
  rw [monopoleMeasure, Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_single j (fun b _ hb => by
    rw [Finsupp.single_apply]
    exact ite_eq_right_iff.2 fun h => absurd (hz h) hb) (by simp)]
  simp

theorem monopoleFarField_zero {ι : Type*} [Fintype ι] (z : ι → E3) (q : ι → ℂ) :
    monopoleFarField z q 0 = ∑ j, q j := by
  simp [monopoleFarField]

/-- **Recovery of monopole positions and strengths from the far field.** Two configurations of
distinct positions and nonzero strengths with the same far field on all of `ℝ³` agree: every
monopole of one is a monopole of the other, with the same strength. -/
theorem monopole_unique {ι κ : Type*} [Fintype ι] [Fintype κ]
    {z : ι → E3} {q : ι → ℂ} {z' : κ → E3} {q' : κ → ℂ}
    (hz : Function.Injective z) (hz' : Function.Injective z') (hq : ∀ j, q j ≠ 0)
    (h : monopoleFarField z q = monopoleFarField z' q') :
    ∀ j, ∃ j', z' j' = z j ∧ q' j' = q j := by
  classical
  rw [monopoleFarField_eq, monopoleFarField_eq] at h
  have hm := measureFarField_injective h
  intro j
  have hj : z j ∈ (monopoleMeasure z' q').support := by
    rw [← hm, Finsupp.mem_support_iff, monopoleMeasure_apply hz]
    exact hq j
  have hsub : (monopoleMeasure z' q').support ⊆ Finset.univ.image z' := by
    intro w hw
    rw [Finsupp.mem_support_iff, monopoleMeasure, Finsupp.finsetSum_apply] at hw
    obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
    rw [Finsupp.single_apply] at hb
    split_ifs at hb with hbw
    · exact Finset.mem_image.2 ⟨b, Finset.mem_univ _, hbw⟩
    · exact absurd rfl hb
  obtain ⟨j', -, hj'⟩ := Finset.mem_image.1 (hsub hj)
  refine ⟨j', hj', ?_⟩
  rw [← monopoleMeasure_apply hz' q' j', ← hm, hj', monopoleMeasure_apply hz]

end Monopole

section MonopoleExpansion

open Complex Filter Topology

/-- The outgoing monopole `e^{ik|x|} / (4π|x|)`. -/
def monopoleGreen (k : ℝ) (x : E3) : ℂ :=
  Complex.exp (((k * ‖x‖ : ℝ) : ℂ) * I) / (4 * Real.pi * ‖x‖)

/-- The monopole-expansion field `u(x) = ∑ⱼ qⱼ e^{ik|x - zⱼ|} / (4π|x - zⱼ|)`. -/
def monopoleField {ι : Type*} [Fintype ι] (k : ℝ) (z : ι → E3) (q : ι → ℂ) (x : E3) : ℂ :=
  ∑ j, q j * monopoleGreen k (x - z j)

/-- The continuous profile `(-2⟪θ,z⟫ + s‖z‖²) / (‖θ - s z‖ + 1)`. -/
def phaseProfile (θ z : E3) (s : ℝ) : ℝ :=
  (-2 * inner ℝ θ z + s * ‖z‖ ^ 2) / (‖θ - s • z‖ + 1)

theorem continuous_phaseProfile (θ z : E3) : Continuous (phaseProfile θ z) := by
  unfold phaseProfile
  refine Continuous.div (by fun_prop) (by fun_prop) fun s => ?_
  positivity

theorem phaseProfile_zero {θ : E3} (hθ : ‖θ‖ = 1) (z : E3) :
    phaseProfile θ z 0 = -inner ℝ θ z := by
  rw [phaseProfile, zero_smul, sub_zero, hθ]
  ring

theorem norm_sub_smul_sq {θ : E3} (hθ : ‖θ‖ = 1) (z : E3) (s : ℝ) :
    ‖θ - s • z‖ ^ 2 = 1 - 2 * s * inner ℝ θ z + s ^ 2 * ‖z‖ ^ 2 := by
  rw [norm_sub_sq_real, norm_smul, real_inner_smul_right, hθ, mul_pow, Real.norm_eq_abs,
    sq_abs]
  ring

theorem norm_smul_sub_eq {r : ℝ} (hr : 0 < r) (θ z : E3) :
    ‖r • θ - z‖ = r * ‖θ - r⁻¹ • z‖ := by
  rw [← abs_of_pos hr, ← Real.norm_eq_abs, ← norm_smul, smul_sub, smul_smul,
    Real.norm_eq_abs, abs_of_pos hr, mul_inv_cancel₀ hr.ne', one_smul]

theorem norm_smul_sub_sub_eq {θ : E3} (hθ : ‖θ‖ = 1) (z : E3) {r : ℝ} (hr : 0 < r) :
    ‖r • θ - z‖ - r = phaseProfile θ z r⁻¹ := by
  rw [norm_smul_sub_eq hr, phaseProfile]
  have hsq := norm_sub_smul_sq hθ z r⁻¹
  set n := ‖θ - r⁻¹ • z‖
  have hn : 0 < n + 1 := by positivity
  rw [eq_div_iff hn.ne']
  have hr' : r * r⁻¹ = 1 := mul_inv_cancel₀ hr.ne'
  linear_combination r * hsq + (-2 * inner ℝ θ z + r⁻¹ * ‖z‖ ^ 2) * hr'

/-- **Phase asymptotics** `|rθ - z| - r → -⟪θ, z⟫`. -/
theorem tendsto_norm_smul_sub_sub {θ : E3} (hθ : ‖θ‖ = 1) (z : E3) :
    Tendsto (fun r : ℝ => ‖r • θ - z‖ - r) atTop (𝓝 (-inner ℝ θ z)) := by
  have h := ((continuous_phaseProfile θ z).tendsto 0).comp tendsto_inv_atTop_zero
  rw [phaseProfile_zero hθ] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  exact (norm_smul_sub_sub_eq hθ z hr).symm

/-- **Amplitude asymptotics** `r / |rθ - z| → 1`. -/
theorem tendsto_div_norm_smul_sub {θ : E3} (hθ : ‖θ‖ = 1) (z : E3) :
    Tendsto (fun r : ℝ => r / ‖r • θ - z‖) atTop (𝓝 1) := by
  have hc : ContinuousAt (fun s : ℝ => (‖θ - s • z‖)⁻¹) 0 := by
    refine ContinuousAt.inv₀ (by fun_prop) ?_
    simp [hθ]
  have h := hc.tendsto.comp tendsto_inv_atTop_zero
  simp only [zero_smul, sub_zero, hθ, inv_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  simp only [Function.comp_apply]
  rw [norm_smul_sub_eq hr, div_mul_eq_div_div, div_self hr.ne', one_div]

/-- Exact rewriting of one rescaled monopole term. -/
theorem smul_monopoleGreen_eq (k r : ℝ) (x : E3) :
    (r : ℂ) * Complex.exp (-((k * r : ℝ) : ℂ) * I) * monopoleGreen k x =
      ((r / ‖x‖ : ℝ) : ℂ) * Complex.exp (((k * (‖x‖ - r) : ℝ) : ℂ) * I) /
        (4 * Real.pi) := by
  rw [monopoleGreen]
  by_cases hx : ‖x‖ = 0
  · simp [hx]
  have hx' : ((‖x‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hx
  have hpi : ((Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [show ((k * (‖x‖ - r) : ℝ) : ℂ) * I = -((k * r : ℝ) : ℂ) * I + ((k * ‖x‖ : ℝ) : ℂ) * I by
    push_cast; ring, Complex.exp_add]
  push_cast
  field_simp

/-- **Monopole expansion: far field.** Along every direction `θ ∈ S²`,
`r e^{-ikr} u(rθ) → (4π)⁻¹ ∑ⱼ qⱼ e^{-ik⟪θ, zⱼ⟫} = (4π)⁻¹ F(kθ)`. -/
theorem tendsto_monopoleField {ι : Type*} [Fintype ι] (k : ℝ) (z : ι → E3) (q : ι → ℂ)
    {θ : E3} (hθ : ‖θ‖ = 1) :
    Tendsto (fun r : ℝ => (r : ℂ) * Complex.exp (-((k * r : ℝ) : ℂ) * I) *
        monopoleField k z q (r • θ)) atTop
      (𝓝 ((4 * Real.pi : ℂ)⁻¹ * monopoleFarField z q (k • θ))) := by
  have hterm : ∀ j, Tendsto (fun r : ℝ => q j * (((r / ‖r • θ - z j‖ : ℝ) : ℂ) *
      Complex.exp (((k * (‖r • θ - z j‖ - r) : ℝ) : ℂ) * I) / (4 * Real.pi))) atTop
      (𝓝 (q j * (((1 : ℝ) : ℂ) * Complex.exp (((k * -inner ℝ θ (z j) : ℝ) : ℂ) * I) /
        (4 * Real.pi)))) := by
    intro j
    have h1 := (Complex.continuous_ofReal.tendsto 1).comp (tendsto_div_norm_smul_sub hθ (z j))
    have hc : Continuous fun t : ℝ => Complex.exp (((k * t : ℝ) : ℂ) * I) := by fun_prop
    have h2 := (hc.tendsto (-inner ℝ θ (z j))).comp (tendsto_norm_smul_sub_sub hθ (z j))
    exact tendsto_const_nhds.mul ((h1.mul h2).div_const _)
  have hsum := tendsto_finsetSum Finset.univ fun j _ => hterm j
  convert hsum using 2
  · rw [monopoleField, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← smul_monopoleGreen_eq]
    ring
  · rw [monopoleFarField, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [farChar_apply, real_inner_smul_left]
    push_cast
    ring_nf

end MonopoleExpansion

section Capstone

open Complex Filter Topology

/-- **Capstone (capacitance-matrix model of subwavelength high-contrast resonance).** For `N`
bubbles with symmetric positive-definite capacitance matrix `C`, volumes `|D_i| > 0`, density
contrast `δ > 0` and interior wave speed `v_b > 0`:
1. `V^{-1/2} C V^{-1/2}` is positive definite and `V⁻¹ C` has characteristic polynomial
   `∏ₙ (X - λₙ)` with every `λₙ > 0` (exactly `N` real positive resonance eigenvalues);
2. the model resonant frequencies `ωₙ = v_b √(δ λₙ)` are positive and equal `√δ · v_b √λₙ`
   (`O(√δ)` as `δ → 0`);
3. a frequency `ω > 0` carries a nonzero mode `C x = (ω²/(δ v_b²)) V x` iff `ω = ωₙ` for some `n`;
4. a single spherical bubble of radius `R` resonates at `ω_M = v_b √(3δ) / R`;
5. the monopole-expansion field has far field `(4π)⁻¹ ∑ⱼ qⱼ e^{-ik⟪θ, zⱼ⟫}`;
6. that far field (on all of `ℝ³`) determines the monopole positions and strengths. -/
theorem subwavelengthHighContrastMinnaertResonance3D {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℝ} {vol : ι → ℝ} (hC : C.PosDef) (hv : ∀ i, 0 < vol i) {δ vb : ℝ}
    (hδ : 0 < δ) (hvb : 0 < vb) :
    (symCap C vol).PosDef ∧
    (genCap C vol).charpoly = ∏ n, (X - Polynomial.C (capEig hC hv n)) ∧
    (∀ n, 0 < capEig hC hv n) ∧
    (∀ n, 0 < minnaertFreq hC hv δ vb n ∧
      minnaertFreq hC hv δ vb n = Real.sqrt δ * (vb * Real.sqrt (capEig hC hv n))) ∧
    (∀ ω, 0 < ω → ((∃ x ≠ 0, C *ᵥ x = (ω ^ 2 / (δ * vb ^ 2)) • (volMat vol *ᵥ x)) ↔
      ∃ n, ω = minnaertFreq hC hv δ vb n)) ∧
    (∀ R (hR : 0 < R),
      minnaertFreq (singleCap_posDef (sphereCap_pos hR)) (fun _ => ballVol_pos hR) δ vb () =
        vb * Real.sqrt (3 * δ) / R) ∧
    (∀ (k : ℝ) (z : ι → E3) (q : ι → ℂ) (θ : E3), ‖θ‖ = 1 →
      Tendsto (fun r : ℝ => (r : ℂ) * Complex.exp (-((k * r : ℝ) : ℂ) * I) *
        monopoleField k z q (r • θ)) atTop
          (𝓝 ((4 * Real.pi : ℂ)⁻¹ * monopoleFarField z q (k • θ)))) ∧
    (∀ (z z' : ι → E3) (q q' : ι → ℂ), Function.Injective z → Function.Injective z' →
      (∀ j, q j ≠ 0) → monopoleFarField z q = monopoleFarField z' q' →
        ∀ j, ∃ j', z' j' = z j ∧ q' j' = q j) :=
  ⟨symCap_posDef hC hv, charpoly_genCap_eq_prod hC hv, capEig_pos hC hv,
    fun n => ⟨minnaertFreq_pos hC hv hδ hvb n, minnaertFreq_eq_sqrt_mul hC hv hδ.le vb n⟩,
    fun _ hω => resonance_iff hC hv hδ hvb hω,
    fun _ hR => minnaertFreq_sphere hR δ vb hδ.le,
    fun k z q _ hθ => tendsto_monopoleField k z q hθ,
    fun _ _ _ _ hz hz' hq h => monopole_unique hz hz' hq h⟩

end Capstone

end MathlibExt.Analysis.Scattering.SubwavelengthHighContrastMinnaertResonance3D
