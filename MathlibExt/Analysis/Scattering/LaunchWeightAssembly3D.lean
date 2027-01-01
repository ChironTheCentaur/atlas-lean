/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LaunchFactorCmp3D
public import MathlibExt.Analysis.Scattering.LaunchRelCalc3D

/-!
# The own-bend weight `W′` and the conjugation as relative comparisons (K2B-4c, step 3, part f)

Item 1 of HANDOFF_K2B4C_STEP3E. The amplitude factors that depend on the bend are assembled from
the launch-coordinate pairs of `LaunchFactorCmp3D` into the `Rel` form that
`BoxKernelFactorCompare3D.factor_bounds` consumes.

* `cmp_bend`: the bend `κ = bendForm a₁ a₂ b c s` from the direction pairs `c = cos θ`,
  `s = sin θ` (both given with the SAME constants, as `cmp_dir` gives them, and `|c|, |s| ≤ 1`
  at both ends): `η ↦ 4Kη`, `η′ ↦ 4K(η(L + η′) + η′)`, `B = 2K`, `L ↦ 4KL`,
  `K = |a₁| + |b| + |a₂|`.
* `abs_le_of_mem_uIcc`, `abs_inv_le_of_cmp`: with the floor `m ≤ |κ_frozen|`, `η_κ ≤ m/2`,
  every point between the two values of `1/κ` has `|x| ≤ 2/m` (the `R` of `cmp_expMom`).
* `ownBendWeight_eq`: `W′(κ, μ) = G(κ⁻¹) · (½ κ⁻¹) · e^{−(F/2)(μ μ κ⁻¹)}`, `G = expMom`.
* `rel_ownBendWeight` (headline): for ANY `Cmp` pairs of `κ` (floor `m`, named input) and `λ`,
  `W′` is `Rel` against `G₁G₂G₃`, `G₃ = e^{max}` of the two Gaussian exponents, with every
  constant written out (`let`s) in the input constants.
* `rel_conj`: the conjugation `e^{−F(λ s + κ s²)}` likewise, against `e^{max}` of its exponents.

The floor `m` is a NAMED INPUT: its source is the #1783 box value (`norm_gammaV_le_class`,
`h1LocErr_of_class`, whose threshold lemma is still being proved), not `ρ²κ_min c_G/4`.

Conditions left to the consumer (REVIEW_1780 N1 and REVIEW_1780_47d5 N1/N2): `Rel.exp` puts the
envelope at the larger exponential, and its relative error is the ABSOLUTE exponent difference.
So the exponent differences must be kept `O(1)`-small by `δ/s ≤ ε₀ ≲ 1/8` (cone plus small `t`,
axis cone `R_t = t^{−2/5}`) before `e^{max}` is bounded by `e^{c}·e^{−c′λ²}` via
`LaunchWeightLip3D.exp_neg_min_le`; a large difference such as `F Δλ s` must not be fed here.
-/

@[expose] public section

noncomputable section

open Real Set

open MathlibExt.Analysis.Scattering.LaunchCmpCalc3D (Cmp)
open MathlibExt.Analysis.Scattering.LaunchRelCalc3D (Rel)
open MathlibExt.Analysis.Scattering.LaunchFactorCmp3D (expMom cmp_expMom launchMoment_eq_expMom)
open MathlibExt.Analysis.Scattering.KernelToBox3D (ownBendWeight)
open MathlibExt.Analysis.Scattering.ScatteringTensorSymbol3D (bendForm)

namespace MathlibExt.Analysis.Scattering.LaunchWeightAssembly3D

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-! ## The bend -/

/-- Derivative of `bendForm a₁ a₂ b (c y) (s y)`. -/
def bendD (a₁ a₂ b c s : ℝ) (c' s' : X →L[ℝ] ℝ) : X →L[ℝ] ℝ :=
  (2 * a₁ * c + 2 * b * s) • c' + (2 * b * c + 2 * a₂ * s) • s'

theorem hasFDerivAt_bend (a₁ a₂ b : ℝ) {c s : X → ℝ} {c' s' : X →L[ℝ] ℝ} {p : X}
    (hc : HasFDerivAt c c' p) (hs : HasFDerivAt s s' p) :
    HasFDerivAt (fun y => bendForm a₁ a₂ b (c y) (s y)) (bendD a₁ a₂ b (c p) (s p) c' s') p := by
  unfold bendForm bendD
  have h := (((hc.fun_mul hc).const_mul a₁).add (((hc.fun_mul hs).const_mul (2 * b)))).add
    ((hs.fun_mul hs).const_mul a₂)
  convert h using 1
  · funext y; simp only [Pi.add_apply]; ring
  · ext v; simp; ring

theorem abs_coef_le {a₁ b c s : ℝ} (hc : |c| ≤ 1) (hs : |s| ≤ 1) :
    |2 * a₁ * c + 2 * b * s| ≤ 2 * (|a₁| + |b|) := by
  calc _ ≤ |2 * a₁ * c| + |2 * b * s| := abs_add_le _ _
    _ = 2 * |a₁| * |c| + 2 * |b| * |s| := by simp [abs_mul]
    _ ≤ 2 * |a₁| * 1 + 2 * |b| * 1 := by gcongr
    _ = 2 * (|a₁| + |b|) := by ring

theorem abs_coef_sub_le (a₁ b c s c₀ s₀ : ℝ) :
    |(2 * a₁ * c + 2 * b * s) - (2 * a₁ * c₀ + 2 * b * s₀)| ≤
      2 * |a₁| * |c - c₀| + 2 * |b| * |s - s₀| := by
  calc _ = |2 * a₁ * (c - c₀) + 2 * b * (s - s₀)| := by ring_nf
    _ ≤ |2 * a₁ * (c - c₀)| + |2 * b * (s - s₀)| := abs_add_le _ _
    _ = _ := by simp [abs_mul]

/-- **The bend as a comparison.** -/
theorem cmp_bend (a₁ a₂ b : ℝ) {c₁ c₀ s₁ s₀ : X → ℝ} {c₁' c₀' s₁' s₀' : X →L[ℝ] ℝ} {p : X}
    {η η' L : ℝ} (hc : Cmp c₁ c₀ c₁' c₀' p η η' 1 L) (hs : Cmp s₁ s₀ s₁' s₀' p η η' 1 L)
    (hc1 : |c₁ p| ≤ 1) (hs1 : |s₁ p| ≤ 1) :
    Cmp (fun y => bendForm a₁ a₂ b (c₁ y) (s₁ y)) (fun y => bendForm a₁ a₂ b (c₀ y) (s₀ y))
      (bendD a₁ a₂ b (c₁ p) (s₁ p) c₁' s₁') (bendD a₁ a₂ b (c₀ p) (s₀ p) c₀' s₀') p
      (4 * (|a₁| + |b| + |a₂|) * η) (4 * (|a₁| + |b| + |a₂|) * (η * (L + η') + η'))
      (2 * (|a₁| + |b| + |a₂|)) (4 * (|a₁| + |b| + |a₂|) * L) := by
  have hcn := hc.norm_f'_le; have hsn := hs.norm_f'_le
  have e0 := hc.eta_nonneg; have e0' := hc.eta'_nonneg; have l0 := hc.L_nonneg
  obtain ⟨hcf, hcg, c1, c2, c3, c4⟩ := hc
  obtain ⟨hsf, hsg, s1, s2, s3, s4⟩ := hs
  set K := |a₁| + |b| + |a₂|
  have ha₁ := abs_nonneg a₁; have hb := abs_nonneg b; have ha₂ := abs_nonneg a₂
  refine ⟨hasFDerivAt_bend a₁ a₂ b hcf hsf, hasFDerivAt_bend a₁ a₂ b hcg hsg, ?_, ?_, ?_, ?_⟩
  · have key : bendForm a₁ a₂ b (c₁ p) (s₁ p) - bendForm a₁ a₂ b (c₀ p) (s₀ p) =
        a₁ * ((c₁ p + c₀ p) * (c₁ p - c₀ p)) +
          2 * b * ((c₁ p - c₀ p) * s₁ p + c₀ p * (s₁ p - s₀ p)) +
          a₂ * ((s₁ p + s₀ p) * (s₁ p - s₀ p)) := by unfold bendForm; ring
    rw [key]
    have hcc : |c₁ p + c₀ p| ≤ 2 := (abs_add_le _ _).trans (by linarith)
    have hss : |s₁ p + s₀ p| ≤ 2 := (abs_add_le _ _).trans (by linarith)
    calc _ ≤ |a₁| * (|c₁ p + c₀ p| * |c₁ p - c₀ p|) +
          2 * |b| * (|c₁ p - c₀ p| * |s₁ p| + |c₀ p| * |s₁ p - s₀ p|) +
          |a₂| * (|s₁ p + s₀ p| * |s₁ p - s₀ p|) := by
          refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
          · rw [abs_mul, abs_mul]
          · rw [abs_mul, abs_mul, abs_two]
            exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (by rw [abs_mul, abs_mul]))
              (by positivity)
          · rw [abs_mul, abs_mul]
      _ ≤ |a₁| * (2 * η) + 2 * |b| * (η * 1 + 1 * η) + |a₂| * (2 * η) := by gcongr
      _ ≤ 4 * K * η := by simp only [K]; nlinarith
  · have key : bendD a₁ a₂ b (c₁ p) (s₁ p) c₁' s₁' - bendD a₁ a₂ b (c₀ p) (s₀ p) c₀' s₀' =
        ((2 * a₁ * c₁ p + 2 * b * s₁ p) - (2 * a₁ * c₀ p + 2 * b * s₀ p)) • c₁' +
          (2 * a₁ * c₀ p + 2 * b * s₀ p) • (c₁' - c₀') +
        ((2 * b * c₁ p + 2 * a₂ * s₁ p) - (2 * b * c₀ p + 2 * a₂ * s₀ p)) • s₁' +
          (2 * b * c₀ p + 2 * a₂ * s₀ p) • (s₁' - s₀') := by unfold bendD; module
    rw [key]
    have P1 := abs_coef_sub_le a₁ b (c₁ p) (s₁ p) (c₀ p) (s₀ p)
    have Q1 := abs_coef_sub_le b a₂ (c₁ p) (s₁ p) (c₀ p) (s₀ p)
    have P0 := abs_coef_le (a₁ := a₁) (b := b) c3 s3
    have Q0 := abs_coef_le (a₁ := b) (b := a₂) c3 s3
    calc _ ≤ |(2 * a₁ * c₁ p + 2 * b * s₁ p) - (2 * a₁ * c₀ p + 2 * b * s₀ p)| * ‖c₁'‖ +
          |2 * a₁ * c₀ p + 2 * b * s₀ p| * ‖c₁' - c₀'‖ +
          |(2 * b * c₁ p + 2 * a₂ * s₁ p) - (2 * b * c₀ p + 2 * a₂ * s₀ p)| * ‖s₁'‖ +
          |2 * b * c₀ p + 2 * a₂ * s₀ p| * ‖s₁' - s₀'‖ := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
            · refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;>
                simp only [norm_smul, Real.norm_eq_abs, le_refl]
            · simp only [norm_smul, Real.norm_eq_abs, le_refl]
          · simp only [norm_smul, Real.norm_eq_abs, le_refl]
      _ ≤ (2 * |a₁| * η + 2 * |b| * η) * (L + η') + 2 * (|a₁| + |b|) * η' +
          (2 * |b| * η + 2 * |a₂| * η) * (L + η') + 2 * (|b| + |a₂|) * η' := by
          gcongr
          · exact P1.trans (by gcongr)
          · exact Q1.trans (by gcongr)
      _ ≤ 4 * K * (η * (L + η') + η') := by
          simp only [K]; nlinarith [mul_nonneg e0 (add_nonneg l0 e0')]
  · calc |bendForm a₁ a₂ b (c₀ p) (s₀ p)| ≤
          |a₁| * |c₀ p| ^ 2 + 2 * |b| * (|c₀ p| * |s₀ p|) + |a₂| * |s₀ p| ^ 2 := by
          unfold bendForm
          refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
          · rw [abs_mul, abs_pow]
          · rw [abs_mul, abs_mul, abs_mul, abs_two]; ring_nf; exact le_rfl
          · rw [abs_mul, abs_pow]
      _ ≤ |a₁| * 1 ^ 2 + 2 * |b| * (1 * 1) + |a₂| * 1 ^ 2 := by gcongr
      _ ≤ 2 * K := by simp only [K]; linarith
  · have P0 := abs_coef_le (a₁ := a₁) (b := b) c3 s3
    have Q0 := abs_coef_le (a₁ := b) (b := a₂) c3 s3
    unfold bendD
    calc _ ≤ |2 * a₁ * c₀ p + 2 * b * s₀ p| * ‖c₀'‖ + |2 * b * c₀ p + 2 * a₂ * s₀ p| * ‖s₀'‖ := by
          refine (norm_add_le _ _).trans ?_
          simp only [norm_smul, Real.norm_eq_abs, le_refl]
      _ ≤ 2 * (|a₁| + |b|) * L + 2 * (|b| + |a₂|) * L := by gcongr
      _ ≤ 4 * K * L := by simp only [K]; nlinarith

/-! ## The inverse bend stays in `[−2/m, 2/m]` -/

theorem abs_le_of_mem_uIcc {a b x R : ℝ} (hx : x ∈ uIcc a b) (ha : |a| ≤ R) (hb : |b| ≤ R) :
    |x| ≤ R := by
  rw [mem_uIcc] at hx
  rw [abs_le] at ha hb ⊢
  rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith

theorem abs_inv_le_of_cmp {κ₁ κ₀ : X → ℝ} {κ₁' κ₀' : X →L[ℝ] ℝ} {p : X} {η η' B L m : ℝ}
    (h : Cmp κ₁ κ₀ κ₁' κ₀' p η η' B L) (hm : 0 < m) (hgm : m ≤ |κ₀ p|) (hη : η ≤ m / 2) :
    ∀ x ∈ uIcc (κ₀ p)⁻¹ (κ₁ p)⁻¹, |x| ≤ 2 / m := by
  have h1 := h.2.2.1
  have hf : m / 2 ≤ |κ₁ p| := by
    have := abs_sub_abs_le_abs_sub (κ₀ p) (κ₁ p)
    rw [abs_sub_comm] at this
    linarith
  have key : ∀ y : ℝ, m / 2 ≤ |y| → |y⁻¹| ≤ 2 / m := fun y hy => by
    rw [abs_inv]
    calc |y|⁻¹ ≤ (m / 2)⁻¹ := by gcongr
      _ = 2 / m := by rw [inv_div]
  intro x hx
  exact abs_le_of_mem_uIcc hx (key _ (by linarith)) (key _ hf)

/-! ## `W′` -/

theorem ownBendWeight_eq (F S : ℝ) (χ : ℝ → ℝ) (κ μ : ℝ) :
    ownBendWeight F S χ κ μ =
      expMom S (fun l => χ l ^ 2) (fun l => F * l ^ 2 / 2) κ⁻¹ * (1 / 2 * κ⁻¹) *
        rexp (-(F / 2) * (μ * μ * κ⁻¹)) := by
  rw [ownBendWeight, launchMoment_eq_expMom]
  congr 1
  · ring
  · congr 1; ring

/-- **Headline: `W′` as a relative comparison**, for any `Cmp` pairs of the bend `κ` (frozen
floor `m`, named) and the slope `λ`. -/
theorem rel_ownBendWeight {F S χ₀ : ℝ} {χ : ℝ → ℝ} (hF : 0 ≤ F) (hS : 0 ≤ S)
    (hχc : Continuous χ) (hχ : ∀ l ∈ uIcc (-S) S, |χ l| ≤ χ₀)
    {κ₁ κ₀ l₁ l₀ : X → ℝ} {κ₁' κ₀' l₁' l₀' : X →L[ℝ] ℝ} {p : X}
    {ηκ ηκ' Bκ Lκ ηl ηl' Bl Ll m : ℝ}
    (hκ : Cmp κ₁ κ₀ κ₁' κ₀' p ηκ ηκ' Bκ Lκ) (hl : Cmp l₁ l₀ l₁' l₀' p ηl ηl' Bl Ll)
    (hm : 0 < m) (hgm : m ≤ |κ₀ p|) (hηκ : ηκ ≤ m / 2) :
    let ηu := 4 / m ^ 2 * ηκ
    let ηu' := 16 / m ^ 3 * ηκ * (Lκ + ηκ') + 4 / m ^ 2 * ηκ'
    let Bu := 1 / m
    let Lu := 4 / m ^ 2 * Lκ
    let A := F * S ^ 2 / 2
    let W := χ₀ ^ 2
    let R := 2 / m
    let c₀ := 2 * S * (W * rexp (A * R))
    let c₁ := 2 * S * (W * A * rexp (A * R))
    let c₂ := 2 * S * (W * A * A * rexp (A * R))
    -- moment factor `G(1/κ)`
    let η₁ := c₁ * ηu
    let η₁' := c₂ * ηu * (Lu + ηu') + c₁ * ηu'
    let G₁ := c₀ + η₁ + 1
    let L₁ := c₁ * Lu + η₁'
    -- prefactor `½ · 1/κ`
    let G₂ := |(1 / 2 : ℝ)| * (Bu + ηu + 1)
    let L₂ := Lu + ηu'
    -- exponent `−(F/2) λ λ (1/κ)`
    let ηq := ηl * (Bl + ηl) + Bl * ηl
    let ηq' := ηl * (Ll + ηl') + Bl * ηl' + ηl * (Ll + ηl') + Bl * ηl'
    let Bq := Bl * Bl
    let Lq := Bl * Ll + Bl * Ll
    let ηe := |-(F / 2)| * (ηq * (Bu + ηu) + Bq * ηu)
    let ηe' := |-(F / 2)| * (ηq * (Lu + ηu') + Bq * ηu' + ηu * (Lq + ηq') + Bu * ηq')
    let Le := |-(F / 2)| * (Bq * Lu + Bu * Lq)
    let G₃ := rexp (max (-(F / 2) * (l₀ p * l₀ p * (κ₀ p)⁻¹)) (-(F / 2) * (l₁ p * l₁ p * (κ₁ p)⁻¹)))
    let η₃' := ηe * (Le + ηe') + ηe'
    let L₃ := Le + ηe'
    let η₁₂' := η₁ * L₂ + ηu' + ηu * L₁ + η₁'
    ∃ W₁' W₀' : X →L[ℝ] ℝ,
      Rel (fun y => ownBendWeight F S χ (κ₁ y) (l₁ y)) (fun y => ownBendWeight F S χ (κ₀ y) (l₀ y))
        W₁' W₀' p (G₁ * G₂ * G₃) (η₁ + ηu + ηe)
        ((η₁ + ηu) * L₃ + η₃' + ηe * (L₁ + L₂) + η₁₂') (L₁ + L₂ + L₃) := by
  intro ηu ηu' Bu Lu A W R c₀ c₁ c₂ η₁ η₁' G₁ L₁ G₂ L₂ ηq ηq' Bq Lq ηe ηe' Le G₃ η₃' L₃ η₁₂'
  have hu := hκ.inv hm hgm hηκ
  have hR := abs_inv_le_of_cmp hκ hm hgm hηκ
  have hw : ∀ l ∈ uIcc (-S) S, |(fun l => χ l ^ 2) l| ≤ W := fun l hl => by
    simp only [W, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hχ l hl) 2
  have ha : ∀ l ∈ uIcc (-S) S, |(fun l => F * l ^ 2 / 2) l| ≤ A := fun l hl => by
    have hl' : |l| ≤ S := by
      rw [uIcc_of_le (by linarith), mem_Icc] at hl; rw [abs_le]; exact hl
    simp only [A]
    rw [abs_div, abs_mul, abs_of_nonneg hF, abs_two, abs_pow]
    gcongr
  have hwc : Continuous fun l => χ l ^ 2 := by fun_prop
  have R1 := Rel.of_cmp (cmp_expMom hS hwc (by fun_prop) hw ha hu hR)
  have R2 := (Rel.of_cmp hu).const_mul (1 / 2)
  have R3 := Rel.exp (((hl.mul hl).mul hu).smul (-(F / 2)))
  have R := (R1.mul R2).mul R3
  have hfun : ∀ (κ l : X → ℝ), (fun y => ownBendWeight F S χ (κ y) (l y)) =
      fun y => expMom S (fun l => χ l ^ 2) (fun l => F * l ^ 2 / 2) (κ y)⁻¹ *
        (1 / 2 * (κ y)⁻¹) * rexp (-(F / 2) * (l y * l y * (κ y)⁻¹)) := fun κ l => by
    funext y; exact ownBendWeight_eq F S χ (κ y) (l y)
  rw [hfun κ₁ l₁, hfun κ₀ l₀]
  exact ⟨_, _, R⟩

/-! ## The conjugation `e^{−F(λ s + κ s²)}` -/

/-- **The conjugation as a relative comparison**, from `Cmp` pairs of `λ`, `s` and `κ`. -/
theorem rel_conj (F : ℝ) {l₁ l₀ r₁ r₀ κ₁ κ₀ : X → ℝ} {l₁' l₀' r₁' r₀' κ₁' κ₀' : X →L[ℝ] ℝ}
    {p : X} {ηl ηl' Bl Ll ηr ηr' Br Lr ηκ ηκ' Bκ Lκ : ℝ}
    (hl : Cmp l₁ l₀ l₁' l₀' p ηl ηl' Bl Ll) (hr : Cmp r₁ r₀ r₁' r₀' p ηr ηr' Br Lr)
    (hκ : Cmp κ₁ κ₀ κ₁' κ₀' p ηκ ηκ' Bκ Lκ) :
    -- `λ s`
    let η₁ := ηl * (Br + ηr) + Bl * ηr
    let η₁' := ηl * (Lr + ηr') + Bl * ηr' + ηr * (Ll + ηl') + Br * ηl'
    let L₁ := Bl * Lr + Br * Ll
    -- `s s`
    let η₂ := ηr * (Br + ηr) + Br * ηr
    let η₂' := ηr * (Lr + ηr') + Br * ηr' + ηr * (Lr + ηr') + Br * ηr'
    let B₂ := Br * Br
    let L₂ := Br * Lr + Br * Lr
    -- `κ (s s)`
    let η₃ := ηκ * (B₂ + η₂) + Bκ * η₂
    let η₃' := ηκ * (L₂ + η₂') + Bκ * η₂' + η₂ * (Lκ + ηκ') + B₂ * ηκ'
    let L₃ := Bκ * L₂ + B₂ * Lκ
    -- exponent `−F(λ s + κ s s)`
    let ηe := |-F| * (η₁ + η₃)
    let ηe' := |-F| * (η₁' + η₃')
    let Le := |-F| * (L₁ + L₃)
    ∃ C₁' C₀' : X →L[ℝ] ℝ,
      Rel (fun y => rexp (-F * (l₁ y * r₁ y + κ₁ y * (r₁ y * r₁ y))))
        (fun y => rexp (-F * (l₀ y * r₀ y + κ₀ y * (r₀ y * r₀ y)))) C₁' C₀' p
        (rexp (max (-F * (l₀ p * r₀ p + κ₀ p * (r₀ p * r₀ p)))
          (-F * (l₁ p * r₁ p + κ₁ p * (r₁ p * r₁ p)))))
        ηe (ηe * (Le + ηe') + ηe') (Le + ηe') := by
  intro η₁ η₁' L₁ η₂ η₂' B₂ L₂ η₃ η₃' L₃ ηe ηe' Le
  exact ⟨_, _, Rel.exp (((hl.mul hr).add (hκ.mul (hr.mul hr))).smul (-F))⟩

end MathlibExt.Analysis.Scattering.LaunchWeightAssembly3D
