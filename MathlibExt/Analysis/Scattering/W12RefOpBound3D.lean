/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.W12TailInverse3D
import Mathlib

/-!
# A uniform bound on the reference operator `𝒮` (RC1, PT4 rung "uniform ‖𝒮‖")

`exists_refOp_inverse_formR` gives `‖𝒮‖ ≤ 1 + ‖T_g‖`, which grows like `τ` (`‖χ∇𝒜‖ ≍ τ^{1/2}`).
Here `‖𝒮‖ ≤ 2 + hiK` with `hiK` built only from high-frequency bounds:
on `ℋ`, `‖η ∂_m Φ 𝒜 ℋ z‖ ≤ √2 ‖z‖` and `‖η Φ 𝒜 ℋ z‖ ≤ √2/(Rτ) ‖z‖`, so

`hiK α β = Σ_m (‖r‖ (α + ‖ζ_m‖ β)² + 2 ‖G_m‖ α β) + ‖V‖ β²`, `α = √2`, `β = √2/(Rτ)`,

which stays bounded along the mollified family (`‖ζ‖ ≍ τ`, `‖G_T‖_∞ ≲ T`, `V_g ≤ T`, `τ ≍ T`).
`exists_tail_inverse_W12_unif` is `exists_tail_inverse_W12` with the hypothesis `‖𝒮‖ ≤ C` replaced
by `2 + hiK ≤ C`.

Status: DONE (rung "uniform ‖𝒮‖" of PT4_PLAN.md).
-/

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.W12RefOpBound3D

open MeasureTheory Real FourierTransform ContinuousLinearMap RCLike SchwartzMap LineDeriv
open scoped ENNReal _root_.InnerProductSpace ComplexConjugate SchwartzMap

open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D
open MathlibExt.Analysis.Scattering.W12PartialInverseOps3D
open MathlibExt.Analysis.Scattering.W12TailHS3D
open MathlibExt.Analysis.Scattering.W12ReferenceOp3D
open MathlibExt.Analysis.Scattering.W12HighCoercive3D
open MathlibExt.Analysis.Scattering.W12TailInverse3D
open MathlibExt.Analysis.Scattering.HabermanCGOSobolev3D
open MathlibExt.Analysis.Scattering.W12ConvolutionFinal3D
open MathlibExt.Analysis.InnerProductSpace.HSRankBound
open MathlibExt.Analysis.InnerProductSpace.PositiveTailInverse
open MathlibExt.Analysis.InnerProductSpace.ReferenceOperator

local notation "R3" => EuclideanSpace ℝ (Fin 3)

local notation "L2" => Lp ℂ 2 (volume : Measure R3)

/-! ## Section 1: the form, from above -/

section Form

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]

/-- The high-frequency constant `Σ_m (‖r‖ (α + ‖ζ_m‖β)² + 2‖G_m‖αβ) + ‖V‖β²`. -/
def hiK (α β : ℝ) (ζ : Fin 3 → ℂ) (r V : Lp ℂ ∞ (volume : Measure R3))
    (G : Fin 3 → Lp ℂ ∞ (volume : Measure R3)) : ℝ :=
  (∑ m, (‖r‖ * (α + ‖ζ m‖ * β) ^ 2 + 2 * ‖G m‖ * α * β)) + ‖V‖ * β ^ 2

theorem norm_coefForm_le (c : Lp ℂ ∞ (volume : Measure R3)) (L₁ L₂ : X →L[ℂ] L2) (a b : X) :
    ‖coefForm c L₁ L₂ a b‖ ≤ ‖c‖ * ‖L₂ a‖ * ‖L₁ b‖ := by
  rw [coefForm_apply]; exact norm_inner_mulCoef_le c _ _

theorem norm_comb_le {Ld Lφ : X →L[ℂ] L2} {z : ℂ} {a : X} {α β s : ℝ}
    (hA : ‖Ld a‖ ≤ α * s) (hB : ‖Lφ a‖ ≤ β * s) :
    ‖(Ld + z • Lφ) a‖ ≤ (α + ‖z‖ * β) * s ∧ ‖(Ld - z • Lφ) a‖ ≤ (α + ‖z‖ * β) * s := by
  have h1 : ‖z • Lφ a‖ ≤ ‖z‖ * β * s := by
    rw [norm_smul, mul_assoc]; exact mul_le_mul_of_nonneg_left hB (norm_nonneg _)
  constructor
  · calc ‖(Ld + z • Lφ) a‖ = ‖Ld a + z • Lφ a‖ := rfl
      _ ≤ ‖Ld a‖ + ‖z • Lφ a‖ := norm_add_le _ _
      _ ≤ α * s + ‖z‖ * β * s := add_le_add hA h1
      _ = (α + ‖z‖ * β) * s := by ring
  · calc ‖(Ld - z • Lφ) a‖ = ‖Ld a - z • Lφ a‖ := rfl
      _ ≤ ‖Ld a‖ + ‖z • Lφ a‖ := norm_sub_le _ _
      _ ≤ α * s + ‖z‖ * β * s := add_le_add hA h1
      _ = (α + ‖z‖ * β) * s := by ring

theorem norm_rTerm_le (r : Lp ℂ ∞ (volume : Measure R3)) {Ld Lφ : X →L[ℂ] L2} (z : ℂ) {a b : X}
    {α β s t : ℝ}
    (hA : ‖Ld a‖ ≤ α * s) (hB : ‖Lφ a‖ ≤ β * s) (hA' : ‖Ld b‖ ≤ α * t) (hB' : ‖Lφ b‖ ≤ β * t) :
    ‖coefForm r (Ld + z • Lφ) (Ld - (starRingEnd ℂ) z • Lφ) a b‖ ≤
      ‖r‖ * (α + ‖z‖ * β) ^ 2 * (s * t) := by
  refine (norm_coefForm_le r _ _ a b).trans ?_
  have ha := (norm_comb_le (z := (starRingEnd ℂ) z) hA hB).2
  have hb := (norm_comb_le (z := z) hA' hB').1
  rw [RCLike.norm_conj] at ha
  calc ‖r‖ * ‖(Ld - (starRingEnd ℂ) z • Lφ) a‖ * ‖(Ld + z • Lφ) b‖ ≤
        ‖r‖ * ((α + ‖z‖ * β) * s) * ((α + ‖z‖ * β) * t) :=
          mul_le_mul (mul_le_mul_of_nonneg_left ha (norm_nonneg r)) hb (norm_nonneg _)
            (mul_nonneg (norm_nonneg r) ((norm_nonneg _).trans ha))
    _ = ‖r‖ * (α + ‖z‖ * β) ^ 2 * (s * t) := by ring

theorem norm_gTerm_le (c : Lp ℂ ∞ (volume : Measure R3)) {Ld Lφ : X →L[ℂ] L2} {a b : X}
    {α β s t : ℝ} (hA : ‖Ld a‖ ≤ α * s) (hB : ‖Lφ a‖ ≤ β * s) (hA' : ‖Ld b‖ ≤ α * t)
    (hB' : ‖Lφ b‖ ≤ β * t) :
    ‖coefForm c Ld Lφ a b + coefForm c Lφ Ld a b‖ ≤ 2 * ‖c‖ * α * β * (s * t) := by
  refine (norm_add_le _ _).trans ?_
  have h1 := norm_coefForm_le c Ld Lφ a b
  have h2 := norm_coefForm_le c Lφ Ld a b
  have hc := norm_nonneg c
  have e1 : ‖c‖ * ‖Lφ a‖ * ‖Ld b‖ ≤ ‖c‖ * (β * s) * (α * t) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hB hc) hA' (norm_nonneg _)
      (mul_nonneg hc ((norm_nonneg _).trans hB))
  have e2 : ‖c‖ * ‖Ld a‖ * ‖Lφ b‖ ≤ ‖c‖ * (α * s) * (β * t) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hA hc) hB' (norm_nonneg _)
      (mul_nonneg hc ((norm_nonneg _).trans hA))
  nlinarith

theorem norm_vTerm_le (c : Lp ℂ ∞ (volume : Measure R3)) {Lφ : X →L[ℂ] L2} {a b : X}
    {β s t : ℝ} (hB : ‖Lφ a‖ ≤ β * s) (hB' : ‖Lφ b‖ ≤ β * t) :
    ‖coefForm c Lφ Lφ a b‖ ≤ ‖c‖ * β ^ 2 * (s * t) := by
  refine (norm_coefForm_le c Lφ Lφ a b).trans ?_
  have hc := norm_nonneg c
  calc ‖c‖ * ‖Lφ a‖ * ‖Lφ b‖ ≤ ‖c‖ * (β * s) * (β * t) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hB hc) hB' (norm_nonneg _)
          (mul_nonneg hc ((norm_nonneg _).trans hB))
    _ = ‖c‖ * β ^ 2 * (s * t) := by ring

/-- **The form from above**: `|ℛ(a, b)| ≤ hiK α β · s t` when the realisations of `a`, `b` are
bounded by `α s, β s` and `α t, β t`. -/
theorem norm_formR_le (ζ : Fin 3 → ℂ) (r V : Lp ℂ ∞ (volume : Measure R3))
    (G : Fin 3 → Lp ℂ ∞ (volume : Measure R3)) {Lφ : X →L[ℂ] L2} {Ld : Fin 3 → X →L[ℂ] L2}
    {a b : X} {α β s t : ℝ}
    (hA : ∀ m, ‖Ld m a‖ ≤ α * s) (hB : ‖Lφ a‖ ≤ β * s)
    (hA' : ∀ m, ‖Ld m b‖ ≤ α * t) (hB' : ‖Lφ b‖ ≤ β * t) :
    ‖formR ζ r V G Lφ Ld a b‖ ≤ hiK α β ζ r V G * (s * t) := by
  rw [formR_apply, hiK, add_mul, Finset.sum_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ (norm_vTerm_le V hB hB'))
  refine (norm_sub_le _ _).trans ?_
  have e1 : ‖∑ m, coefForm r (Ld m + ζ m • Lφ) (Ld m - (starRingEnd ℂ) (ζ m) • Lφ) a b‖ ≤
      ∑ m, ‖r‖ * (α + ‖ζ m‖ * β) ^ 2 * (s * t) :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ =>
      norm_rTerm_le r (ζ m) (hA m) hB (hA' m) hB')
  have e2 : ‖∑ m, (coefForm (G m) (Ld m) Lφ a b + coefForm (G m) Lφ (Ld m) a b)‖ ≤
      ∑ m, 2 * ‖G m‖ * α * β * (s * t) :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ =>
      norm_gTerm_le (G m) (hA m) hB (hA' m) hB')
  calc _ ≤ (∑ m, ‖r‖ * (α + ‖ζ m‖ * β) ^ 2 * (s * t)) + ∑ m, 2 * ‖G m‖ * α * β * (s * t) :=
        add_le_add e1 e2
    _ = ∑ m, (‖r‖ * (α + ‖ζ m‖ * β) ^ 2 + 2 * ‖G m‖ * α * β) * (s * t) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun m _ => by ring

end Form

/-! ## Section 2: the realisations on high frequencies -/

section High

variable {τ R : ℝ} {F : HabFrame}

theorem norm_unitE (m : Fin 3) : ‖unitE m‖ = 1 := by
  simp [unitE]

theorem norm_qL_le (hτ : 0 < τ) (hR : 4 ≤ R) (m : R3) (z : L2) :
    ‖qL hτ hR F m z‖ ≤ √2 * ‖m‖ * ‖z‖ := by
  have hsq : ‖qL hτ hR F m z‖ ^ 2 ≤ (√2 * ‖m‖ * ‖z‖) ^ 2 := by
    rw [norm_qL_sq, ← Lp.norm_fourier_eq z, mul_pow, norm_sq_eq_integral (𝓕 z : L2),
      ← integral_const_mul]
    refine integral_mono (integrable_norm_qFn_sq hτ hR m z)
      ((integrable_norm_sq _).const_mul _) fun ξ => ?_
    have h := norm_qFn_le (F := F) hτ hR m z ξ
    have h0 := norm_nonneg (qFn τ R F m z ξ)
    calc ‖qFn τ R F m z ξ‖ ^ 2 ≤ (√2 * ‖m‖ * ‖(𝓕 z : L2) ξ‖) ^ 2 := by gcongr
      _ = (√2 * ‖m‖) ^ 2 * ‖(𝓕 z : L2) ξ‖ ^ 2 := by ring
  have h0 : 0 ≤ √2 * ‖m‖ * ‖z‖ := by positivity
  nlinarith [norm_nonneg (qL hτ hR F m z)]

theorem norm_Ld_high_le (hτ : 0 < τ) (hR : 4 ≤ R) {DΦ : R3 → HabXDotSp τ F → R3 → ℂ}
    (hDΦ : ∀ m u, DΦ m (habEmbedDot τ F u) =ᵐ[volume] ⇑(∂_{m} u : 𝓢(R3, ℂ)))
    {η : R3 → ℝ} (hη : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) η) (hηc : HasCompactSupport η)
    (hη1 : ∀ x, |η x| ≤ 1) {Ld : Fin 3 → HabXDotSp τ F →L[ℂ] L2}
    (hLd : ∀ m ψ, Ld m ψ =ᵐ[volume] fun x => (η x : ℂ) * DΦ (unitE m) ψ x) (m : Fin 3)
    (z : L2) : ‖Ld m (opA hτ.ne' F (highCut τ R z))‖ ≤ √2 * ‖z‖ := by
  refine (norm_Ld_opA_highCut_le hτ hR hDΦ hη hηc hη1 (unitE m) (hLd m) z).trans ?_
  refine (norm_qL_le hτ hR (unitE m) z).trans ?_
  rw [norm_unitE, mul_one]

end High

/-! ## Section 3: `‖ℋ 𝒜⁻¹ℛ𝒜 ℋ‖ ≤ hiK` and `‖𝒮‖ ≤ 2 + hiK` -/

section Bound

variable {τ R : ℝ} {F : HabFrame}

theorem highCut_mul_self (τ R : ℝ) : highCut τ R * highCut τ R = highCut τ R :=
  ContinuousLinearMap.ext fun x => highCut_highCut τ R x

theorem norm_highCut_le (τ R : ℝ) : ‖highCut τ R‖ ≤ 1 :=
  opNorm_le_bound _ zero_le_one fun x => by
    rw [one_mul]; exact norm_proj_apply_le (highCut_mul_self τ R) (highCut_adjoint τ R) x

theorem norm_lowCut_le (τ R : ℝ) : ‖lowCut τ R‖ ≤ 1 :=
  opNorm_le_bound _ zero_le_one fun x => by
    rw [one_mul]; exact norm_proj_apply_le (lowCut_mul_self τ R) (lowCut_adjoint τ R) x

theorem norm_opT0L_le (hτ : τ ≠ 0) (F : HabFrame) : ‖opT0L hτ F‖ ≤ 1 :=
  LinearIsometry.norm_toContinuousLinearMap_le _

theorem norm_sandwich_le {P A : L2 →L[ℂ] L2} (hP : ‖P‖ ≤ 1) (hA : ‖A‖ ≤ 1) : ‖P * A * P‖ ≤ 1 := by
  calc ‖P * A * P‖ ≤ ‖P * A‖ * ‖P‖ := opNorm_comp_le _ _
    _ ≤ (‖P‖ * ‖A‖) * ‖P‖ := by gcongr; exact opNorm_comp_le _ _
    _ ≤ (1 * 1) * 1 := by gcongr
    _ = 1 := by ring

/-- `‖ℋ 𝒜⁻¹ℛ𝒜 ℋ‖ ≤ hiK √2 (√2/(Rτ))`. -/
theorem norm_highPert_le (hτ : 0 < τ) (hR : 4 ≤ R)
    {Φ : HabXDotSp τ F → R3 → ℂ} {DΦ : R3 → HabXDotSp τ F → R3 → ℂ}
    (hΦ : ∀ u, Φ (habEmbedDot τ F u) =ᵐ[volume] ⇑u)
    (hDΦ : ∀ m u, DΦ m (habEmbedDot τ F u) =ᵐ[volume] ⇑(∂_{m} u : 𝓢(R3, ℂ)))
    {η : R3 → ℝ} (hη : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) η) (hηc : HasCompactSupport η)
    (hη1 : ∀ x, |η x| ≤ 1)
    {Lφ : HabXDotSp τ F →L[ℂ] L2} (hLφ : ∀ ψ, Lφ ψ =ᵐ[volume] fun x => (η x : ℂ) * Φ ψ x)
    {Ld : Fin 3 → HabXDotSp τ F →L[ℂ] L2}
    (hLd : ∀ m ψ, Ld m ψ =ᵐ[volume] fun x => (η x : ℂ) * DΦ (unitE m) ψ x)
    (ζ : Fin 3 → ℂ) (r V : Lp ℂ ∞ (volume : Measure R3))
    (G : Fin 3 → Lp ℂ ∞ (volume : Measure R3)) :
    ‖highCut τ R * opPert hτ.ne' F (formR ζ r V G Lφ Ld) * highCut τ R‖ ≤
      hiK (√2) (√2 / (R * τ)) ζ r V G := by
  have hRτ : 0 < R * τ := by nlinarith
  have hβ : 0 ≤ √2 / (R * τ) := by positivity
  have hK : ∀ a b : L2, ‖formR ζ r V G Lφ Ld (opA hτ.ne' F (highCut τ R a))
      (opA hτ.ne' F (highCut τ R b))‖ ≤ hiK (√2) (√2 / (R * τ)) ζ r V G * (‖a‖ * ‖b‖) :=
    fun a b => norm_formR_le ζ r V G
      (fun m => norm_Ld_high_le hτ hR hDΦ hη hηc hη1 hLd m a)
      (norm_Lχ_opA_highCut_le hτ hR hΦ hη hηc hη1 hLφ a)
      (fun m => norm_Ld_high_le hτ hR hDΦ hη hηc hη1 hLd m b)
      (norm_Lχ_opA_highCut_le hτ hR hΦ hη hηc hη1 hLφ b)
  have hK0 : 0 ≤ hiK (√2) (√2 / (R * τ)) ζ r V G := by
    unfold hiK; positivity
  refine opNorm_le_bound _ hK0 fun z => ?_
  set y := (highCut τ R * opPert hτ.ne' F (formR ζ r V G Lφ Ld) * highCut τ R) z
  have hy : ⟪y, y⟫_ℂ = formR ζ r V G Lφ Ld (opA hτ.ne' F (highCut τ R y))
      (opA hτ.ne' F (highCut τ R z)) := by
    calc ⟪y, y⟫_ℂ = ⟪y, highCut τ R (opPert hτ.ne' F (formR ζ r V G Lφ Ld) (highCut τ R z))⟫_ℂ :=
          rfl
      _ = ⟪highCut τ R y, opPert hτ.ne' F (formR ζ r V G Lφ Ld) (highCut τ R z)⟫_ℂ := by
          rw [← adjoint_inner_left, highCut_adjoint]
      _ = _ := inner_opPert _ _ _ _ _
  have h2 : ‖y‖ ^ 2 ≤ hiK (√2) (√2 / (R * τ)) ζ r V G * (‖y‖ * ‖z‖) := by
    have := hK y z
    rw [← hy, inner_self_eq_norm_sq_to_K] at this
    simpa only [norm_pow, RCLike.norm_ofReal, abs_norm] using this
  rcases eq_or_lt_of_le (norm_nonneg y) with h0 | hpos
  · rw [← h0]; positivity
  · nlinarith

/-- **`‖𝒮‖ ≤ 2 + hiK`**, uniform in `τ` along the mollified family. -/
theorem norm_refOp_le (hτ : 0 < τ) (hR : 4 ≤ R)
    {Φ : HabXDotSp τ F → R3 → ℂ} {DΦ : R3 → HabXDotSp τ F → R3 → ℂ}
    (hΦ : ∀ u, Φ (habEmbedDot τ F u) =ᵐ[volume] ⇑u)
    (hDΦ : ∀ m u, DΦ m (habEmbedDot τ F u) =ᵐ[volume] ⇑(∂_{m} u : 𝓢(R3, ℂ)))
    {η : R3 → ℝ} (hη : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) η) (hηc : HasCompactSupport η)
    (hη1 : ∀ x, |η x| ≤ 1)
    {Lφ : HabXDotSp τ F →L[ℂ] L2} (hLφ : ∀ ψ, Lφ ψ =ᵐ[volume] fun x => (η x : ℂ) * Φ ψ x)
    {Ld : Fin 3 → HabXDotSp τ F →L[ℂ] L2}
    (hLd : ∀ m ψ, Ld m ψ =ᵐ[volume] fun x => (η x : ℂ) * DΦ (unitE m) ψ x)
    (ζ : Fin 3 → ℂ) (r V : Lp ℂ ∞ (volume : Measure R3))
    (G : Fin 3 → Lp ℂ ∞ (volume : Measure R3)) :
    ‖refOp hτ.ne' F R (opT hτ.ne' F (formR ζ r V G Lφ Ld))‖ ≤
      2 + hiK (√2) (√2 / (R * τ)) ζ r V G := by
  have hsplit : refOp hτ.ne' F R (opT hτ.ne' F (formR ζ r V G Lφ Ld)) =
      lowCut τ R * opT0L hτ.ne' F * lowCut τ R +
        (highCut τ R * opT0L hτ.ne' F * highCut τ R +
          highCut τ R * opPert hτ.ne' F (formR ζ r V G Lφ Ld) * highCut τ R) := by
    rw [refOp, opT, mul_add, add_mul]
  rw [hsplit]
  have h1 := norm_sandwich_le (norm_lowCut_le τ R) (norm_opT0L_le hτ.ne' F)
  have h2 := norm_sandwich_le (norm_highCut_le τ R) (norm_opT0L_le hτ.ne' F)
  have h3 := norm_highPert_le hτ hR hΦ hDΦ hη hηc hη1 hLφ hLd ζ r V G
  calc _ ≤ ‖lowCut τ R * opT0L hτ.ne' F * lowCut τ R‖ +
        (‖highCut τ R * opT0L hτ.ne' F * highCut τ R‖ +
          ‖highCut τ R * opPert hτ.ne' F (formR ζ r V G Lφ Ld) * highCut τ R‖) :=
        (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
    _ ≤ 1 + (1 + hiK (√2) (√2 / (R * τ)) ζ r V G) := add_le_add h1 (add_le_add h2 h3)
    _ = 2 + hiK (√2) (√2 / (R * τ)) ζ r V G := by ring

end Bound

/-! ## Section 4: the inverse package with the uniform bound -/

section Inverse

variable {τ R : ℝ} {F : HabFrame}

set_option maxHeartbeats 400000 in
-- the statement carries the b3, b4 and tail hypotheses at once; elaboration needs the margin
/-- **PT4a, uniform form.** `exists_tail_inverse_W12` with `‖𝒮‖ ≤ C` discharged by
`norm_refOp_le`: it suffices that `2 + hiK √2 (√2/(Rτ)) ≤ C`. -/
theorem exists_tail_inverse_W12_unif (hτ : 0 < τ) (hR : 4 ≤ R)
    {Φ : HabXDotSp τ F → R3 → ℂ} {DΦ : R3 → HabXDotSp τ F → R3 → ℂ}
    (hΦ : ∀ u, Φ (habEmbedDot τ F u) =ᵐ[volume] ⇑u)
    (hDΦ : ∀ m u, DΦ m (habEmbedDot τ F u) =ᵐ[volume] ⇑(∂_{m} u : 𝓢(R3, ℂ)))
    {η : R3 → ℝ} (hη : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) η) (hηc : HasCompactSupport η)
    (hη1 : ∀ x, |η x| ≤ 1)
    {Lφ : HabXDotSp τ F →L[ℂ] L2} (hLφ : ∀ ψ, Lφ ψ =ᵐ[volume] fun x => (η x : ℂ) * Φ ψ x)
    {Ld : Fin 3 → HabXDotSp τ F →L[ℂ] L2}
    (hLd : ∀ m ψ, Ld m ψ =ᵐ[volume] fun x => (η x : ℂ) * DΦ (unitE m) ψ x)
    (ζ : Fin 3 → ℂ) (r Vg : Lp ℂ ∞ (volume : Measure R3))
    (G : Fin 3 → Lp ℂ ∞ (volume : Measure R3))
    {lam : ℝ} (hlam : 0 < lam) (hlam1 : lam ≤ 2) (hr : ∀ᵐ x ∂volume, lam - 1 ≤ re (r x))
    (hRl : 8 ≤ lam * (R - 4)) (hK : 16 * coerK lam ζ r Vg G ≤ lam * (R * τ) ^ 2)
    {M₁ M₂ M₃ : ℝ}
    (h₁ : BesselBound (lowCut τ R * opT hτ.ne' F (formR ζ r Vg G Lφ Ld) * highCut τ R) M₁)
    (h₂ : BesselBound (highCut τ R * opT hτ.ne' F (formR ζ r Vg G Lφ Ld) * lowCut τ R) M₂)
    (h₃ : BesselBound (lowCut τ R * (opT hτ.ne' F (formR ζ r Vg G Lφ Ld) - opT0L hτ.ne' F) *
      lowCut τ R) M₃)
    {Vb : R3 → ℝ} (hVm : Measurable Vb) {Mb : ℝ} (hVM : ∀ x, Vb x ≤ Mb) (hV0 : ∀ x, 0 ≤ Vb x)
    (hVi : Integrable Vb)
    {C δ δ' : ℝ} (hδ : 0 < δ) (hδ' : 0 < δ') (hC1 : max 1 (lam / 8)⁻¹ ≤ C)
    (hC2 : 2 + hiK (√2) (√2 / (R * τ)) ζ r Vg G ≤ C)
    (hsmall : C * (3 * √δ + (C + 1) * (2 * (√δ' + √(2 * Mb) / (R * τ)) +
      (√δ' + √(2 * Mb) / (R * τ)) ^ 2)) ≤ 1 / 2) :
    ∃ Fr W : L2 →L[ℂ] L2, ∃ k₁ m : ℕ,
      δ * k₁ ≤ M₁ + M₂ + M₃ ∧ δ' * m ≤ τ * ballE R / (8 * π ^ 3) * ∫ x, Vb x ∧
      RankLe Fr (k₁ + 4 * m) ∧
      (opT hτ.ne' F (formR ζ r Vg G Lφ Ld) +
          tailU hτ.ne' F Lφ (sqrtCoef hVm hVM) ∘L adjoint (tailU hτ.ne' F Lφ (sqrtCoef hVm hVM))
          - Fr) * W = 1 ∧
      W * (opT hτ.ne' F (formR ζ r Vg G Lφ Ld) +
          tailU hτ.ne' F Lφ (sqrtCoef hVm hVM) ∘L adjoint (tailU hτ.ne' F Lφ (sqrtCoef hVm hVM))
          - Fr) = 1 ∧
      ‖W‖ ≤ 2 * C ∧ ‖W ∘L tailU hτ.ne' F Lφ (sqrtCoef hVm hVM)‖ ≤ 2 * C ∧
      ‖adjoint (tailU hτ.ne' F Lφ (sqrtCoef hVm hVM)) ∘L W‖ ≤ 2 * C ∧
      ‖adjoint (tailU hτ.ne' F Lφ (sqrtCoef hVm hVM)) ∘L W ∘L
        tailU hτ.ne' F Lφ (sqrtCoef hVm hVM)‖ ≤ 2 * C :=
  exists_tail_inverse_W12 hτ hR hΦ hDΦ hη hηc hη1 hLφ hLd ζ r Vg G hlam hlam1 hr hRl hK
    h₁ h₂ h₃ hVm hVM hV0 hVi hδ hδ' hC1
    ((norm_refOp_le hτ hR hΦ hDΦ hη hηc hη1 hLφ hLd ζ r Vg G).trans hC2) hsmall

end Inverse

end MathlibExt.Analysis.Scattering.W12RefOpBound3D
