/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CaroRogersLinearWeight3D
public import MathlibExt.Analysis.Scattering.CaroRogersQFormBound3D
public import MathlibExt.Analysis.Scattering.CaroRogersNormalForm3D

/-!
# Caro–Rogers Proposition 2.4 on `ℝ³`: assembly of `CaroRogersR3Target` (AH78, rung 5)

`caroRogersR3Target_of : CRLemma21 → CRNormalForm → CaroRogersR3Target`, and
`caroRogersR3Target_of_normalForm : CRNormalForm → CaroRogersR3Target` (`crLemma21` is proved), and
the unconditional `caroRogersR3Target` (`crNormalForm` is proved).
The two hypotheses are named statements proved separately (`CaroRogersQFormBound3D.norm_crQForm_le`,
`CaroRogersNormalForm3D.exists_crNormalForm`):

* `CRLemma21`: `|⟨q u, v⟩| ≤ 9(A + A²) M^{-1/2} ‖u‖_{Y^{1/2}} ‖v‖_{Y^{1/2}}` (`1 ≤ M ≤ τ`).
* `CRNormalForm`: for a CGO vector `ζ` of size `s`, a surjective map `T` (rotation `Re ζ ↦ s e₂`,
  `Im ζ ↦ s e₁`, then modulation by `s e₁`) carrying `X_ζ^{1/2}` to `X₀^{1/2}`, ball support to slab
  support, and `⟨L_ζ u + q_a u, v⟩` to `⟨P_s T u + q_{a'} T u, T v⟩` with `|a'ⱼ| ≤ 3A`.

Here `X₀ = (|p_τ|² + τ²)^{1/2}` is the normal-form weight, compared with the Caro–Rogers symbol at
fixed `M ≥ 1`: `crY_half_le_crX0` (`m^{1/2} ≤ M^{1/4} X₀^{1/2}`) and `crX0_half_le`
(`X₀^{1/2} ≤ 2 M^{1/4} m^{1/2}`). The analytic content is `exists_linear_est`
(`CaroRogersLinearWeight3D`), at `M = M(R, A)`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.CaroRogersProp24R3

open MeasureTheory Real SchwartzMap FourierTransform
open scoped SchwartzMap
open MathlibExt.Analysis.Scattering.CaroRogersFourierMultiplier3D
open MathlibExt.Analysis.Scattering.CaroRogersPhiCommutator3D
open MathlibExt.Analysis.Scattering.CaroRogersLinearWeight3D
open MathlibExt.Analysis.Scattering.CaroRogersProp24R3Contract

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! ## Section 1: the normal-form weight `X₀ = (|p_τ|² + τ²)^{1/2}` and `X₀ ~ m` at fixed `M` -/

section Weight

/-- `‖u‖_{X₀^b} = ‖X₀(D)^b u‖_{L²}`, `X₀(ξ) = (|p_τ(2πξ)|² + τ²)^{1/2}` (verbatim the definition
of `CaroRogersNormalForm3D`). -/
def crX0 (τ b : ℝ) (u : 𝓢(R3, ℂ)) : ℝ :=
  ‖(fourierMultiplierCLM ℂ (fun ξ ↦ ((Real.sqrt (Complex.normSq (pTau τ ξ) + τ ^ 2) ^ b : ℝ) : ℂ))
    u).toLp 2‖

/-- `X₀² = |p_τ|² + τ²`. -/
def x0Sq (τ : ℝ) (ξ : R3) : ℝ := Complex.normSq (pTau τ ξ) + τ ^ 2

theorem x0Sq_eq (τ : ℝ) (ξ : R3) :
    x0Sq τ ξ = (‖freq ξ‖ ^ 2 - τ ^ 2) ^ 2 + (2 * τ * freq ξ 2) ^ 2 + τ ^ 2 := by
  rw [x0Sq, pTau, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
  ring

theorem hasTemperateGrowth_x0Sq (τ : ℝ) : (x0Sq τ).HasTemperateGrowth := by
  have h1 : (fun ξ : R3 ↦ ‖freq ξ‖ ^ 2 - τ ^ 2).HasTemperateGrowth := by
    have := (Function.hasTemperateGrowth_norm_sq R3).comp hasTemperateGrowth_freq
    exact this.sub (Function.HasTemperateGrowth.const _)
  have h2 : (fun ξ : R3 ↦ freq ξ 2).HasTemperateGrowth :=
    (hasTemperateGrowth_coord 2).comp hasTemperateGrowth_freq
  have : x0Sq τ = fun ξ ↦ (‖freq ξ‖ ^ 2 - τ ^ 2) ^ 2 + (2 * τ * freq ξ 2) ^ 2 + τ ^ 2 :=
    funext (x0Sq_eq τ)
  rw [this]; fun_prop

theorem le_x0Sq (τ : ℝ) (ξ : R3) : τ ^ 2 ≤ x0Sq τ ξ := by
  rw [x0Sq]; linarith [Complex.normSq_nonneg (pTau τ ξ)]

variable {M τ : ℝ}

/-- The complex symbol `X₀^b = (X₀²)^{b/2}`. -/
def x0C (τ b : ℝ) (ξ : R3) : ℂ := ((x0Sq τ ξ ^ (b / 2) : ℝ) : ℂ)

theorem hasTemperateGrowth_x0C (hτ : 0 < τ) (b : ℝ) : (x0C τ b).HasTemperateGrowth := by
  have := hasTemperateGrowth_rpow_of_pos_le (hasTemperateGrowth_x0Sq τ) (by positivity : 0 < τ ^ 2)
    (le_x0Sq τ) (b / 2)
  unfold x0C; fun_prop

theorem crX0_eq (b : ℝ) (u : 𝓢(R3, ℂ)) :
    crX0 τ b u = ‖(fourierMultiplierCLM ℂ (x0C τ b) u).toLp 2‖ := by
  rw [crX0]
  congr 4
  funext ξ
  rw [x0C, ← x0Sq, Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith [le_x0Sq τ ξ, sq_nonneg τ])]
  ring_nf

theorem x0Sq_pos (hτ : 0 < τ) (ξ : R3) : 0 < x0Sq τ ξ :=
  lt_of_lt_of_le (by positivity) (le_x0Sq τ ξ)

theorem rpow_quarter_pow_four {Q : ℝ} (hQ : 0 ≤ Q) : (Q ^ ((1 / 2 : ℝ) / 2)) ^ 4 = Q := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hQ]; norm_num

/-- `X₀² ≤ 16 M m²` (`M ≥ 1`). -/
theorem x0Sq_le (hM : 1 ≤ M) (ξ : R3) : x0Sq τ ξ ≤ 16 * M * crSymSq M τ (freq ξ) := by
  have hM0 : 0 < M := by linarith
  have h1 := normSq_pTau_le (τ := τ) hM0 ξ
  rw [← Complex.normSq_eq_norm_sq] at h1
  have h2 := crSymSq_ge hM0 τ (freq ξ)
  have h3 : τ ^ 2 ≤ M * τ ^ 2 := le_mul_of_one_le_left (sq_nonneg τ) hM
  have h4 : 0 ≤ crSymSq M τ (freq ξ) := le_trans (by positivity) h2
  have h5 : crSymSq M τ (freq ξ) ≤ M * crSymSq M τ (freq ξ) := le_mul_of_one_le_left h4 hM
  rw [x0Sq]; nlinarith

/-- `m² ≤ M X₀²` (`M ≥ 1`). -/
theorem crSymSq_le_x0Sq (hM : 1 ≤ M) (ξ : R3) : crSymSq M τ (freq ξ) ≤ M * x0Sq τ ξ := by
  have hM0 : 0 < M := by linarith
  rw [x0Sq_eq, crSymSq]
  have hi : M⁻¹ ≤ M := by
    rw [inv_le_iff_one_le_mul₀ hM0]; nlinarith
  have a1 := mul_le_mul_of_nonneg_right hi (sq_nonneg (‖freq ξ‖ ^ 2 - τ ^ 2))
  have a2 := mul_le_mul_of_nonneg_right hi (by positivity : (0 : ℝ) ≤ τ ^ 2 * freq ξ 2 ^ 2)
  have a3 : 0 ≤ M * (3 * τ ^ 2 * freq ξ 2 ^ 2) := by positivity
  nlinarith

/-- **`X₀^{1/2} ≤ 2 M^{1/4} m^{1/2}`** in norm. -/
theorem crX0_half_le (hM : 1 ≤ M) (hτ : 0 < τ) (u : 𝓢(R3, ℂ)) :
    crX0 τ (1 / 2) u ≤ 2 * Real.sqrt (Real.sqrt M) * crY M τ (1 / 2) u := by
  have hM0 : 0 < M := by linarith
  rw [crX0_eq]
  refine norm_fourierMultiplierCLM_le_crY hM0 hτ (hasTemperateGrowth_x0C hτ _) (fun ξ ↦ ?_) u
  have hQ := (x0Sq_pos hτ ξ).le
  rw [x0C, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hQ _)]
  refine (pow_le_pow_iff_left₀ (by positivity) (mul_nonneg (by positivity)
    (crSym_pos hM0 hτ _ _).le) (by norm_num : (4 : ℕ) ≠ 0)).mp ?_
  rw [rpow_quarter_pow_four hQ, mul_pow, mul_pow,
    MathlibExt.Analysis.Scattering.CaroRogersLemma23_3D.crSym_half_pow_four hM0 hτ]
  have e : Real.sqrt (Real.sqrt M) ^ 4 = M := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt hM0.le]
  rw [e]
  have := x0Sq_le (τ := τ) hM ξ
  linarith

/-- **`m^{1/2} ≤ M^{1/4} X₀^{1/2}`** in norm. -/
theorem crY_half_le_crX0 (hM : 1 ≤ M) (hτ : 0 < τ) (u : 𝓢(R3, ℂ)) :
    crY M τ (1 / 2) u ≤ Real.sqrt (Real.sqrt M) * crX0 τ (1 / 2) u := by
  have hM0 : 0 < M := by linarith
  set h : R3 → ℂ := crSymC M τ (1 / 2) * x0C τ (-(1 / 2)) with hh
  have hht : h.HasTemperateGrowth :=
    (hasTemperateGrowth_crSymC hM0 hτ _).mul (hasTemperateGrowth_x0C hτ _)
  have e : crMD M τ (1 / 2) u =
      fourierMultiplierCLM ℂ h (fourierMultiplierCLM ℂ (x0C τ (1 / 2)) u) := by
    rw [fourierMultiplierCLM_fourierMultiplierCLM_apply hht (hasTemperateGrowth_x0C hτ _), crMD]
    congr 2
    funext ξ
    have hQ := x0Sq_pos hτ ξ
    simp only [hh, Pi.mul_apply, x0C, mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add hQ]
    norm_num
  rw [crY, e, crX0_eq]
  refine norm_fourierMultiplierCLM_toL2_le hht (fun ξ ↦ ?_) _
  have hQ := x0Sq_pos hτ ξ
  rw [hh, Pi.mul_apply, norm_mul, crSymC, x0C, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (crSym_pos hM0 hτ _ _).le, Real.norm_of_nonneg (by positivity)]
  have hs : crSym M τ (1 / 2) ξ ≤ Real.sqrt (Real.sqrt M) * x0Sq τ ξ ^ ((1 / 2 : ℝ) / 2) := by
    refine (pow_le_pow_iff_left₀ (crSym_pos hM0 hτ _ _).le (by positivity)
      (by norm_num : (4 : ℕ) ≠ 0)).mp ?_
    rw [mul_pow, rpow_quarter_pow_four hQ.le,
      MathlibExt.Analysis.Scattering.CaroRogersLemma23_3D.crSym_half_pow_four hM0 hτ]
    have e : Real.sqrt (Real.sqrt M) ^ 4 = M := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
        Real.sq_sqrt hM0.le]
    rw [e]; exact crSymSq_le_x0Sq hM ξ
  have hinv : x0Sq τ ξ ^ ((1 / 2 : ℝ) / 2) * x0Sq τ ξ ^ (-(1 / 2 : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add hQ]; norm_num
  have hp : 0 ≤ x0Sq τ ξ ^ (-(1 / 2 : ℝ) / 2) := by positivity
  calc crSym M τ (1 / 2) ξ * x0Sq τ ξ ^ (-(1 / 2 : ℝ) / 2)
      ≤ Real.sqrt (Real.sqrt M) * x0Sq τ ξ ^ ((1 / 2 : ℝ) / 2) * x0Sq τ ξ ^ (-(1 / 2 : ℝ) / 2) :=
        mul_le_mul_of_nonneg_right hs hp
    _ = Real.sqrt (Real.sqrt M) := by rw [mul_assoc, hinv, mul_one]

end Weight

/-! ## Section 2: assembly -/

section Assembly

/-- **The rotation/modulation normal form**, the statement proved in `CaroRogersNormalForm3D`
(`exists_crNormalForm`); carried here as a named hypothesis. -/
def CRNormalForm : Prop :=
  ∀ (ζ : Fin 3 → ℂ) (s : ℝ), IsCRZeta ζ s →
    ∃ T : 𝓢(R3, ℂ) → 𝓢(R3, ℂ), Function.Surjective T ∧
      (∀ u, crX ζ s (1 / 2) u = crX0 s (1 / 2) (T u)) ∧
      (∀ (R : ℝ) u, (∀ x : R3, R < ‖x‖ → u x = 0) → ∀ x : R3, R < |x 2| → T u x = 0) ∧
      ∀ (a : R3 → Fin 3 → ℝ), Continuous a → ∀ A : ℝ, (∀ x j, |a x j| ≤ A) →
        ∃ a' : R3 → Fin 3 → ℝ, Continuous a' ∧ (∀ x j, |a' x j| ≤ 3 * A) ∧
          ∀ u v, crPair (crZetaOp ζ u) v + crQForm a u v =
            crPair (crPTau s (T u)) (T v) + crQForm a' (T u) (T v)

/-- **Caro–Rogers Proposition 2.4 on `ℝ³`** (`CaroRogersR3Target`), from Lemma 2.1 and the
normal form. -/
theorem caroRogersR3Target_of (hL : CRLemma21) (hNF : CRNormalForm) : CaroRogersR3Target := by
  intro R A hR hA
  set R' := max R 1 with hR'
  have hR'1 : 1 ≤ R' := le_max_right _ _
  obtain ⟨M, C, S, hM1, hC, hMS, hest⟩ := exists_linear_est hL hR'1 (by positivity : 0 ≤ 3 * A)
  have hM0 : 0 < M := by linarith
  set k := Real.sqrt (Real.sqrt M) with hk
  have hk0 : 0 ≤ k := Real.sqrt_nonneg _
  refine ⟨2 * k * (C * (2 * k)), S, by positivity, ?_⟩
  intro a ha haA ζ s hs hζ u hu N hN
  have hs0 : 0 < s := hζ.1
  have hMs : M ≤ s := hMS.trans hs
  obtain ⟨T, hTs, hTX, hTsupp, hTq⟩ := hNF ζ s hζ
  obtain ⟨a', ha', ha'A, hpair⟩ := hTq a ha A haA
  -- `N ≥ 0`, tested on a preimage of `testBump`
  have hN0 : 0 ≤ N := by
    obtain ⟨v0, hv0⟩ := hTs testBump
    have h1 := hN v0
    have hp : 0 < crX ζ s (1 / 2) v0 := by
      rw [hTX, hv0]
      have h2 := crY_half_le_crX0 hM1 hs0 testBump
      have h3 := crY_half_testBump_pos hM0 hs0 (M := M)
      have h4 : 0 < k * crX0 s (1 / 2) testBump := lt_of_lt_of_le h3 h2
      rcases (mul_pos_iff.mp h4) with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · linarith
    by_contra hneg
    nlinarith [norm_nonneg (crPair (crZetaOp ζ u) v0 + crQForm a u v0)]
  -- the normal-form hypothesis
  have hNt : ∀ w, ‖crPair (crPTau s (T u)) w + crQForm a' (T u) w‖ ≤
      (N * (2 * k)) * crY M s (1 / 2) w := fun w ↦ by
    obtain ⟨v, rfl⟩ := hTs w
    rw [← hpair]
    refine (hN v).trans ?_
    rw [hTX, mul_assoc]
    exact mul_le_mul_of_nonneg_left (crX0_half_le hM1 hs0 (T v)) hN0
  have hsupp : ∀ x : R3, R' < |x 2| → T u x = 0 := fun x hx ↦
    hTsupp R u hu x (lt_of_le_of_lt (le_max_left _ _) hx)
  have hY := hest s hs a' ha' ha'A (T u) hsupp (N * (2 * k)) hNt
  rw [hTX]
  calc crX0 s (1 / 2) (T u) ≤ 2 * k * crY M s (1 / 2) (T u) := crX0_half_le hM1 hs0 (T u)
    _ ≤ 2 * k * (C * (N * (2 * k))) := mul_le_mul_of_nonneg_left hY (by positivity)
    _ = 2 * k * (C * (2 * k)) * N := by ring

/-- `CRLemma21` holds: it is `CaroRogersQFormBound3D.norm_crQForm_le`. -/
theorem crLemma21 : CRLemma21 := fun _ _ _ hM hMτ hA a ha haA u v ↦
  MathlibExt.Analysis.Scattering.CaroRogersQFormBound3D.norm_crQForm_le hM hMτ hA a ha haA u v

/-- **Caro–Rogers Proposition 2.4 on `ℝ³`** from the normal form alone. -/
theorem caroRogersR3Target_of_normalForm (hNF : CRNormalForm) : CaroRogersR3Target :=
  caroRogersR3Target_of crLemma21 hNF

/-- `CRNormalForm` holds: it is `CaroRogersNormalForm3D.exists_crNormalForm`. -/
theorem crNormalForm : CRNormalForm := fun _ _ hζ ↦
  MathlibExt.Analysis.Scattering.CaroRogersNormalForm3D.exists_crNormalForm hζ

/-- **Caro–Rogers Proposition 2.4 on `ℝ³`, unconditional**: `CaroRogersR3Target`. -/
theorem caroRogersR3Target : CaroRogersR3Target :=
  caroRogersR3Target_of_normalForm crNormalForm

end Assembly

end MathlibExt.Analysis.Scattering.CaroRogersProp24R3
