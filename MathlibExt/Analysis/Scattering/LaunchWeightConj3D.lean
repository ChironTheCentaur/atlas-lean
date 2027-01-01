/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LaunchWeightAssembly3D

/-!
# `W′` and the conjugation compared as ONE factor (K2B-4c, step 3, part i)

Audit G15 (VACUITY_AUDIT_ANALYTIC_SECOND) and REVIEW_1788_SECOND C1: compared ALONE against its
frozen value, the conjugation `e^{−F(λ s + κ s²)}` has envelope `e^{max}` of its own exponents,
and bounding that needs `F·δ ≲ 1`, an `F`-dependent smallness of `t`. Compared inside the product
with `W′`'s Gaussian, the envelope is ONE `e^{max}` of the summed exponent, which is
`e^{ηE} · e^{E₀}` with `E₀` the frozen summed exponent (`exp_max_le`), and `E₀` carries `W′`'s
Gaussian `−(F/(2κ₀)) μ₀²`. So the smallness of `t` stays `F`-free.

* `weightConj_eq`: `W′(κ, μ) · e^{−F(λ s + κ s²)} = G(1/κ) · (½ · 1/κ) · e^{E}`,
  `E = −(F/2)(μ μ κ⁻¹) + (−F)(λ s + κ (s s))`.
* `rel_weightConj_of_exp`: for ANY `Cmp` pair of the summed exponent `E` (with the bend floor `m`
  a named input), the product is `Rel` against `G₁ G₂ e^{max(E₀, E₁)}`; every constant is written
  out in the constants of `κ` and `E`.
* `cmp_weightConj_exp`: the `Cmp` pair of `E` from the pairs of `κ`, `μ`, `λ`, `s`, with
  explicit constants. They are POLYNOMIALS in the value bounds `Bμ, Bl, Br, Bκ` (audit G11):
  at large `μ` they grow, and the consumer absorbs them with `Γ`'s Gaussian AFTER
  `factor_bounds`, not before.
* `rel_weightConj`: the two combined.
* `exp_max_le`: `e^{max(E₀, E₁)} ≤ e^{η} · e^{E₀}` once `|E₁ − E₀| ≤ η`.
* `sumExp_self`, `sumExp_self_le` (second review W1): pass the SAME launch variable as `λ` and
  `μ`. Then `E₀ = −F[(λ + κs)²/(2κ) + κs²/2]` is negative definite, `E₀ ≤ −(F/(2κ))(λ + κs)²`.
  (Passing `μ = λ + 2κs` instead gives the indefinite `λ²/(2κ) + 3λs + 3κs²` and no Gaussian.)

Absorption (second review W2): the terms of `ηE` quadratic in the launch variable are absorbed by
`E₀`'s Gaussian with an `F`-free smallness of `t` off the axis cone; the linear and constant terms
leave a factor `e^{C F t² P²}`, so the envelope holds **up to `e^{O(F)}` in `B`**, a finite
constant that is harmless because `η` is chosen after `F` (the 5d inputs read `∃ F₀, ∀ F ≥ F₀,
∃ η₁`).
-/

@[expose] public section

noncomputable section

open Real Set

open MathlibExt.Analysis.Scattering.LaunchCmpCalc3D (Cmp)
open MathlibExt.Analysis.Scattering.LaunchRelCalc3D (Rel)
open MathlibExt.Analysis.Scattering.LaunchFactorCmp3D (expMom cmp_expMom)
open MathlibExt.Analysis.Scattering.KernelToBox3D (ownBendWeight)
open MathlibExt.Analysis.Scattering.LaunchWeightAssembly3D (ownBendWeight_eq abs_inv_le_of_cmp)

namespace MathlibExt.Analysis.Scattering.LaunchWeightConj3D

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The summed exponent of `W′(κ, μ) · e^{−F(λ s + κ s²)}`. -/
def sumExp (F κ μ l r : ℝ) : ℝ :=
  -(F / 2) * (μ * μ * κ⁻¹) + -F * (l * r + κ * (r * r))

theorem weightConj_eq (F S : ℝ) (χ : ℝ → ℝ) (κ μ l r : ℝ) :
    ownBendWeight F S χ κ μ * rexp (-F * (l * r + κ * (r * r))) =
      expMom S (fun l => χ l ^ 2) (fun l => F * l ^ 2 / 2) κ⁻¹ * (1 / 2 * κ⁻¹) *
        rexp (sumExp F κ μ l r) := by
  rw [ownBendWeight_eq, sumExp, Real.exp_add]
  ring

/-- With `μ = λ` (second review W1) the summed exponent completes the square. -/
theorem sumExp_self (F : ℝ) {κ : ℝ} (hκ : κ ≠ 0) (l r : ℝ) :
    sumExp F κ l l r = -F * ((l + κ * r) ^ 2 / (2 * κ) + κ * r ^ 2 / 2) := by
  unfold sumExp; field_simp; ring

/-- The frozen summed exponent is a Gaussian in `λ + κ s`. -/
theorem sumExp_self_le {F κ : ℝ} (hF : 0 ≤ F) (hκ : 0 < κ) (l r : ℝ) :
    sumExp F κ l l r ≤ -(F / (2 * κ)) * (l + κ * r) ^ 2 := by
  rw [sumExp_self F hκ.ne' l r]
  have : 0 ≤ F * (κ * r ^ 2 / 2) := by positivity
  have he : -(F / (2 * κ)) * (l + κ * r) ^ 2 = -F * ((l + κ * r) ^ 2 / (2 * κ)) := by ring
  rw [he]; nlinarith

/-- `e^{max(E₀, E₁)} ≤ e^{η} · e^{E₀}` once `|E₁ − E₀| ≤ η`. -/
theorem exp_max_le {E₀ E₁ η : ℝ} (h : |E₁ - E₀| ≤ η) :
    rexp (max E₀ E₁) ≤ rexp η * rexp E₀ := by
  rw [← Real.exp_add]
  refine exp_le_exp.2 (max_le (by linarith [abs_nonneg (E₁ - E₀), (abs_nonneg _).trans h]) ?_)
  linarith [le_abs_self (E₁ - E₀)]

/-- **The product against one exponential**, for any `Cmp` pair of the summed exponent. -/
theorem rel_weightConj_of_exp {F S χ₀ : ℝ} {χ : ℝ → ℝ} (hF : 0 ≤ F) (hS : 0 ≤ S)
    (hχc : Continuous χ) (hχ : ∀ l ∈ uIcc (-S) S, |χ l| ≤ χ₀)
    {κ₁ κ₀ E₁ E₀ : X → ℝ} {κ₁' κ₀' E₁' E₀' : X →L[ℝ] ℝ} {p : X}
    {ηκ ηκ' Bκ Lκ ηE ηE' BE LE m : ℝ}
    (hκ : Cmp κ₁ κ₀ κ₁' κ₀' p ηκ ηκ' Bκ Lκ) (hE : Cmp E₁ E₀ E₁' E₀' p ηE ηE' BE LE)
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
    let η₁ := c₁ * ηu
    let η₁' := c₂ * ηu * (Lu + ηu') + c₁ * ηu'
    let G₁ := c₀ + η₁ + 1
    let L₁ := c₁ * Lu + η₁'
    let G₂ := |(1 / 2 : ℝ)| * (Bu + ηu + 1)
    let L₂ := Lu + ηu'
    let G₃ := rexp (max (E₀ p) (E₁ p))
    let η₃' := ηE * (LE + ηE') + ηE'
    let L₃ := LE + ηE'
    let η₁₂' := η₁ * L₂ + ηu' + ηu * L₁ + η₁'
    ∃ W₁' W₀' : X →L[ℝ] ℝ,
      Rel (fun y => expMom S (fun l => χ l ^ 2) (fun l => F * l ^ 2 / 2) (κ₁ y)⁻¹ *
          (1 / 2 * (κ₁ y)⁻¹) * rexp (E₁ y))
        (fun y => expMom S (fun l => χ l ^ 2) (fun l => F * l ^ 2 / 2) (κ₀ y)⁻¹ *
          (1 / 2 * (κ₀ y)⁻¹) * rexp (E₀ y))
        W₁' W₀' p (G₁ * G₂ * G₃) (η₁ + ηu + ηE)
        ((η₁ + ηu) * L₃ + η₃' + ηE * (L₁ + L₂) + η₁₂') (L₁ + L₂ + L₃) := by
  intro ηu ηu' Bu Lu A W R c₀ c₁ c₂ η₁ η₁' G₁ L₁ G₂ L₂ G₃ η₃' L₃ η₁₂'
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
  have R3 := Rel.exp hE
  exact ⟨_, _, (R1.mul R2).mul R3⟩

/-- **The `Cmp` pair of the summed exponent**, with every constant polynomial in the value bounds
(audit G11). `hu` is the pair of `1/κ`, as `Cmp.inv` gives it. -/
theorem cmp_weightConj_exp (F : ℝ) {u₁ u₀ μ₁ μ₀ l₁ l₀ r₁ r₀ κ₁ κ₀ : X → ℝ}
    {u₁' u₀' μ₁' μ₀' l₁' l₀' r₁' r₀' κ₁' κ₀' : X →L[ℝ] ℝ} {p : X}
    {ηu ηu' Bu Lu ημ ημ' Bμ Lμ ηl ηl' Bl Ll ηr ηr' Br Lr ηκ ηκ' Bκ Lκ : ℝ}
    (hu : Cmp u₁ u₀ u₁' u₀' p ηu ηu' Bu Lu) (hμ : Cmp μ₁ μ₀ μ₁' μ₀' p ημ ημ' Bμ Lμ)
    (hl : Cmp l₁ l₀ l₁' l₀' p ηl ηl' Bl Ll) (hr : Cmp r₁ r₀ r₁' r₀' p ηr ηr' Br Lr)
    (hκ : Cmp κ₁ κ₀ κ₁' κ₀' p ηκ ηκ' Bκ Lκ) :
    -- `μ μ`
    let ηq := ημ * (Bμ + ημ) + Bμ * ημ
    let ηq' := ημ * (Lμ + ημ') + Bμ * ημ' + ημ * (Lμ + ημ') + Bμ * ημ'
    let Bq := Bμ * Bμ
    let Lq := Bμ * Lμ + Bμ * Lμ
    -- `(μ μ) u`
    let ηw := ηq * (Bu + ηu) + Bq * ηu
    let ηw' := ηq * (Lu + ηu') + Bq * ηu' + ηu * (Lq + ηq') + Bu * ηq'
    let Bw := Bq * Bu
    let Lw := Bq * Lu + Bu * Lq
    -- `λ s`
    let η₁ := ηl * (Br + ηr) + Bl * ηr
    let η₁' := ηl * (Lr + ηr') + Bl * ηr' + ηr * (Ll + ηl') + Br * ηl'
    let B₁ := Bl * Br
    let L₁ := Bl * Lr + Br * Ll
    -- `s s`, `κ (s s)`
    let η₂ := ηr * (Br + ηr) + Br * ηr
    let η₂' := ηr * (Lr + ηr') + Br * ηr' + ηr * (Lr + ηr') + Br * ηr'
    let B₂ := Br * Br
    let L₂ := Br * Lr + Br * Lr
    let η₃ := ηκ * (B₂ + η₂) + Bκ * η₂
    let η₃' := ηκ * (L₂ + η₂') + Bκ * η₂' + η₂ * (Lκ + ηκ') + B₂ * ηκ'
    let B₃ := Bκ * B₂
    let L₃ := Bκ * L₂ + B₂ * Lκ
    ∃ E₁' E₀' : X →L[ℝ] ℝ,
      Cmp (fun y => -(F / 2) * (μ₁ y * μ₁ y * u₁ y) + -F * (l₁ y * r₁ y + κ₁ y * (r₁ y * r₁ y)))
        (fun y => -(F / 2) * (μ₀ y * μ₀ y * u₀ y) + -F * (l₀ y * r₀ y + κ₀ y * (r₀ y * r₀ y)))
        E₁' E₀' p (|-(F / 2)| * ηw + |-F| * (η₁ + η₃)) (|-(F / 2)| * ηw' + |-F| * (η₁' + η₃'))
        (|-(F / 2)| * Bw + |-F| * (B₁ + B₃)) (|-(F / 2)| * Lw + |-F| * (L₁ + L₃)) := by
  intro ηq ηq' Bq Lq ηw ηw' Bw Lw η₁ η₁' B₁ L₁ η₂ η₂' B₂ L₂ η₃ η₃' B₃ L₃
  exact ⟨_, _, (((hμ.mul hμ).mul hu).smul (-(F / 2))).add
    (((hl.mul hr).add (hκ.mul (hr.mul hr))).smul (-F))⟩

/-- **Headline: `W′ · conjugation` as ONE relative comparison** from the pairs of `κ` (floor `m`,
named), `μ`, `λ`, `s`. The envelope `G₃ = e^{max}` of the SUMMED exponent, bounded by
`e^{ηE} e^{E₀}` through `exp_max_le` (audit G15). Every constant is EXPLICIT (second review of
#1793, W1): the errors `η`, `η′` and the derivative size `L` are the `let`s below, polynomial in
the input constants, `1/m`, `F`, `S`, `χ₀` and `e^{F S²/m}`; only the envelope `G` is existential,
with its bound. -/
theorem rel_weightConj {F S χ₀ : ℝ} {χ : ℝ → ℝ} (hF : 0 ≤ F) (hS : 0 ≤ S)
    (hχc : Continuous χ) (hχ : ∀ l ∈ uIcc (-S) S, |χ l| ≤ χ₀)
    {κ₁ κ₀ μ₁ μ₀ l₁ l₀ r₁ r₀ : X → ℝ} {κ₁' κ₀' μ₁' μ₀' l₁' l₀' r₁' r₀' : X →L[ℝ] ℝ} {p : X}
    {ηκ ηκ' Bκ Lκ ημ ημ' Bμ Lμ ηl ηl' Bl Ll ηr ηr' Br Lr m : ℝ}
    (hκ : Cmp κ₁ κ₀ κ₁' κ₀' p ηκ ηκ' Bκ Lκ) (hμ : Cmp μ₁ μ₀ μ₁' μ₀' p ημ ημ' Bμ Lμ)
    (hl : Cmp l₁ l₀ l₁' l₀' p ηl ηl' Bl Ll) (hr : Cmp r₁ r₀ r₁' r₀' p ηr ηr' Br Lr)
    (hm : 0 < m) (hgm : m ≤ |κ₀ p|) (hηκ : ηκ ≤ m / 2) :
    -- `u = 1/κ` (`Cmp.inv`)
    let ηu := 4 / m ^ 2 * ηκ
    let ηu' := 16 / m ^ 3 * ηκ * (Lκ + ηκ') + 4 / m ^ 2 * ηκ'
    let Bu := 1 / m
    let Lu := 4 / m ^ 2 * Lκ
    -- the summed exponent `E` (`cmp_weightConj_exp`)
    let ηq := ημ * (Bμ + ημ) + Bμ * ημ
    let ηq' := ημ * (Lμ + ημ') + Bμ * ημ' + ημ * (Lμ + ημ') + Bμ * ημ'
    let Bq := Bμ * Bμ
    let Lq := Bμ * Lμ + Bμ * Lμ
    let ηw := ηq * (Bu + ηu) + Bq * ηu
    let ηw' := ηq * (Lu + ηu') + Bq * ηu' + ηu * (Lq + ηq') + Bu * ηq'
    let Lw := Bq * Lu + Bu * Lq
    let ηa := ηl * (Br + ηr) + Bl * ηr
    let ηa' := ηl * (Lr + ηr') + Bl * ηr' + ηr * (Ll + ηl') + Br * ηl'
    let La := Bl * Lr + Br * Ll
    let η₂ := ηr * (Br + ηr) + Br * ηr
    let η₂' := ηr * (Lr + ηr') + Br * ηr' + ηr * (Lr + ηr') + Br * ηr'
    let B₂ := Br * Br
    let L₂ := Br * Lr + Br * Lr
    let ηb := ηκ * (B₂ + η₂) + Bκ * η₂
    let ηb' := ηκ * (L₂ + η₂') + Bκ * η₂' + η₂ * (Lκ + ηκ') + B₂ * ηκ'
    let Lb := Bκ * L₂ + B₂ * Lκ
    let ηE := |-(F / 2)| * ηw + |-F| * (ηa + ηb)
    let ηE' := |-(F / 2)| * ηw' + |-F| * (ηa' + ηb')
    let LE := |-(F / 2)| * Lw + |-F| * (La + Lb)
    -- the moment and the conjugation (`rel_weightConj_of_exp`)
    let A := F * S ^ 2 / 2
    let W := χ₀ ^ 2
    let c₁ := 2 * S * (W * A * rexp (A * (2 / m)))
    let c₂ := 2 * S * (W * A * A * rexp (A * (2 / m)))
    let η₁ := c₁ * ηu
    let η₁' := c₂ * ηu * (Lu + ηu') + c₁ * ηu'
    let L₁ := c₁ * Lu + η₁'
    let L₂' := Lu + ηu'
    let η₃' := ηE * (LE + ηE') + ηE'
    let L₃ := LE + ηE'
    let η₁₂' := η₁ * L₂' + ηu' + ηu * L₁ + η₁'
    ∃ (W₁' W₀' : X →L[ℝ] ℝ) (G : ℝ),
      Rel (fun y => ownBendWeight F S χ (κ₁ y) (μ₁ y) *
          rexp (-F * (l₁ y * r₁ y + κ₁ y * (r₁ y * r₁ y))))
        (fun y => ownBendWeight F S χ (κ₀ y) (μ₀ y) *
          rexp (-F * (l₀ y * r₀ y + κ₀ y * (r₀ y * r₀ y))))
        W₁' W₀' p G (η₁ + ηu + ηE) ((η₁ + ηu) * L₃ + η₃' + ηE * (L₁ + L₂') + η₁₂')
        (L₁ + L₂' + L₃) ∧
      G ≤ (2 * S * (χ₀ ^ 2 * rexp (F * S ^ 2 / 2 * (2 / m))) +
          2 * S * (χ₀ ^ 2 * (F * S ^ 2 / 2) * rexp (F * S ^ 2 / 2 * (2 / m))) *
            (4 / m ^ 2 * ηκ) + 1) *
        (|(1 / 2 : ℝ)| * (1 / m + 4 / m ^ 2 * ηκ + 1)) *
        (rexp (η₁ + ηu + ηE) * rexp (sumExp F (κ₀ p) (μ₀ p) (l₀ p) (r₀ p))) := by
  intro ηu ηu' Bu Lu ηq ηq' Bq Lq ηw ηw' Lw ηa ηa' La η₂ η₂' B₂ L₂ ηb ηb' Lb ηE ηE' LE A W c₁ c₂
    η₁ η₁' L₁ L₂' η₃' L₃ η₁₂'
  have hu := hκ.inv hm hgm hηκ
  obtain ⟨E₁', E₀', hE⟩ := cmp_weightConj_exp F hu hμ hl hr hκ
  obtain ⟨W₁', W₀', R⟩ := rel_weightConj_of_exp hF hS hχc hχ hκ hE hm hgm hηκ
  have hfun : ∀ (κ μ l r : X → ℝ), (fun y => ownBendWeight F S χ (κ y) (μ y) *
      rexp (-F * (l y * r y + κ y * (r y * r y)))) =
      fun y => expMom S (fun l => χ l ^ 2) (fun l => F * l ^ 2 / 2) (κ y)⁻¹ *
        (1 / 2 * (κ y)⁻¹) *
        rexp (-(F / 2) * (μ y * μ y * (κ y)⁻¹) + -F * (l y * r y + κ y * (r y * r y))) :=
    fun κ μ l r => by funext y; exact weightConj_eq F S χ (κ y) (μ y) (l y) (r y)
  rw [hfun κ₁ μ₁ l₁ r₁, hfun κ₀ μ₀ l₀ r₀]
  refine ⟨W₁', W₀', _, R, ?_⟩
  have hd := hE.2.2.1
  have h3 := exp_max_le hd
  have e0 := hκ.eta_nonneg
  have hm0 : 0 ≤ 1 / m := by positivity
  have G10 : 0 ≤ 2 * S * (χ₀ ^ 2 * rexp (F * S ^ 2 / 2 * (2 / m))) +
      2 * S * (χ₀ ^ 2 * (F * S ^ 2 / 2) * rexp (F * S ^ 2 / 2 * (2 / m))) *
        (4 / m ^ 2 * ηκ) + 1 := by positivity
  have G20 : 0 ≤ |(1 / 2 : ℝ)| * (1 / m + 4 / m ^ 2 * ηκ + 1) := by positivity
  refine mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_right (exp_le_exp.2 ?_)
    (exp_pos _).le)) (mul_nonneg G10 G20)
  have : 0 ≤ 2 * S * (χ₀ ^ 2 * (F * S ^ 2 / 2) * rexp (F * S ^ 2 / 2 * (2 / m))) *
      (4 / m ^ 2 * ηκ) + 4 / m ^ 2 * ηκ := by positivity
  exact le_add_of_nonneg_left this

end MathlibExt.Analysis.Scattering.LaunchWeightConj3D
