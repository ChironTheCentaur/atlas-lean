/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.BoxCommutatorTranslationKernel3D

/-!
# The frozen launch amplitude is `C¹` off `0`, for general bending and matrix (BR-11g-4b, K2)

In straightened launch variables (`straighten`, #1549) the frozen `launchOp` is the line operator
with weight `bpWeight α ψ (θ, s, t) = e^{-s²/(2α(θ)) - α(θ) t²/2} ψ(s - α(θ) t)` along the lines
`t ↦ z + t (A e_θ, s)`. Its kernel at `v = y - x` is `|det A|⁻¹ t⁻² bpWeight`, with
`t = ‖A⁻¹ v₁₂‖`, `e_θ = A⁻¹ v₁₂ / t` and `s = v₂ / t` (forward branch; the backward branch is
the same with `β ∘ neg`, `ψ ∘ neg`). So with `P = A⁻¹ ∘ π₁₂` and `α(θ) = β(e_θ)`, the amplitude
`‖v‖² K(v)` that `BoxCommutatorOffDiagAmp3D` (#1571) needs is, up to `|det A|⁻¹`, `launchAmp P β ψ`.

## Main results

* `hasFDerivAt_tc`, `hasFDerivAt_uc`, `exists_hasFDerivAt_sc`: the coordinates `t = ‖P v‖`,
  `u = P v / t`, `s = v₂ / t` off the axis `P v = 0`, with `‖Dt‖ ≤ ‖P‖`, `‖Du‖ ≤ 2‖P‖ / t`,
  `‖Ds‖ ≤ (1 + |s| ‖P‖) / t`.
* `eventually_far_of_axis`: near a point of the axis with `v₂ ≠ 0`, `|s - b t| ≥ S'` for all
  `|b| ≤ B`, so the slope cut-off kills the amplitude there.
* `launchAmp_eq_bpWeight`, `launchAmp_eq_bpWeight'`: on a line,
  `launchAmp = (‖v‖ / t)² · bpWeight` with bending `β(u)` (the second through `bpWeight` itself).
* `hfb_amp`: off the axis, `‖v‖ ‖∇ launchAmp‖ ≤ ampConst · (1 + |s| + t)⁵ e^{g}`, with `g` the
  Gaussian exponent.
* `launchAmp_bounds` (**K2**): for any `P` with `‖v‖ ≤ q (‖P v‖ + |v₂|)` (for `P = A⁻¹ ∘ π₁₂`,
  `q = max ‖A‖ 1`), any bending `β` that is differentiable at the unit circle with
  `0 < β₀ ≤ β ≤ β₁`, `‖β'‖ ≤ B₁` there, and any slope cut-off `ψ`, differentiable with
  `|ψ| ≤ 1`, `|ψ'| ≤ M` and `ψ l = 0` for `|l| ≥ S'`: `launchAmp` is bounded, and
  differentiable at every `v ≠ 0` with `‖v‖ ‖∇ launchAmp(v)‖` bounded.
* `transAmp_cutoff_mul`: times a `C¹` cut-off `η` (`|η| ≤ 1`, `‖z‖ ‖∇η‖ ≤ E₁`, `η = 0` for
  `‖z‖ ≥ D`) such an amplitude is a `TransAmp` (`BoxCommutatorTranslationKernel3D`, #1581).

The `SlopeCutoff` of #1549 has no support condition; `ψ l = 0` for `|l| ≥ S'` is the extra
hypothesis agreed with BR-11d-1, and `|ψ| ≤ 1` follows from `0 ≤ ψ ≤ 1`. `α = β ∘ e_θ` with `β`
differentiable at the circle is the second agreed hypothesis: a merely continuous `α(θ)` gives a
kernel that need not be `C¹` across the ray `θ = 0`.

This is the FROZEN amplitude at one box centre: the kernel is translation-invariant. For a
curved kernel, the variable part `K - K_{z_j}` on each box is a separate step; #1581 covers only
translation-invariant kernels.

## What is not proved

* **K1**: that `launchOp` is the kernel operator with kernel `|det A|⁻¹ t⁻² (forward + backward)`.
  Only the pointwise formula `launchAmp_eq_bpWeight` is here.
* **K5 and the tail**: that `(1 - η) · launchAmp / ‖z‖²` is a `TransTail`, and the identification
  of #1549's `boxComm` with `⟨R u, u⟩`.
* The concrete `P = A⁻¹ ∘ π₁₂` with its `q`; the wiring to `abs_re_boxComm_launch_le`.
* **For whoever sums the boxes**: BR-11d-1's coercivity needs each `χ_j u` to be Schwartz, so the
  partition `χ_j` must be `C^∞` with bounded derivatives, not only measurable with `HasFDerivAt`
  as in the hypotheses of #1571.
* Constants are not sharp; no mathematical novelty is claimed (chain rule and Gaussian bounds).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.LaunchKernelAmp3D

open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D (E3)
open MathlibExt.Analysis.Scattering.BoxCommutatorTranslationKernel3D
open MeasureTheory

local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-! ## The coordinates `t = ‖P v‖`, `u = P v / t`, `s = v₂ / t` -/


variable (P : E3 →L[ℝ] E2)

/-- `t = ‖P v‖`. -/
theorem hasFDerivAt_tc {v : E3} (hv : P v ≠ 0) :
    HasFDerivAt (fun v => ‖P v‖) ((‖P v‖⁻¹ • innerSL ℝ (P v)).comp P) v := by
  have h := (hasStrictFDerivAt_norm_sq (P v)).hasFDerivAt.comp v P.hasFDerivAt
  have hn : 0 < ‖P v‖ := norm_pos_iff.2 hv
  have h2 := h.sqrt (by simpa using hn.ne')
  refine (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => ?_)).congr_fderiv ?_
  · simp [Real.sqrt_sq (norm_nonneg _)]
  · ext w
    simp [Real.sqrt_sq hn.le]
    field_simp

theorem norm_dtc_le {v : E3} : ‖(‖P v‖⁻¹ • innerSL ℝ (P v)).comp P‖ ≤ ‖P‖ := by
  by_cases hv : P v = 0
  · simp [hv]
  have hn : 0 < ‖P v‖ := norm_pos_iff.2 hv
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [norm_smul, innerSL_apply_norm, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne', one_mul]

/-- `u = t⁻¹ P v`. -/
theorem hasFDerivAt_uc {v : E3} (hv : P v ≠ 0) :
    HasFDerivAt (fun v => ‖P v‖⁻¹ • P v)
      (‖P v‖⁻¹ • P - (‖P v‖ ^ 2)⁻¹ • ((‖P v‖⁻¹ • innerSL ℝ (P v)).comp P).smulRight (P v)) v := by
  have hn : 0 < ‖P v‖ := norm_pos_iff.2 hv
  have h1 := (hasDerivAt_inv hn.ne').comp_hasFDerivAt v (hasFDerivAt_tc P hv)
  have h2 := h1.smul P.hasFDerivAt
  refine h2.congr_fderiv ?_
  ext w : 1
  simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, Function.comp_apply]
  module

theorem norm_duc_le {v : E3} (hv : P v ≠ 0) :
    ‖‖P v‖⁻¹ • P - (‖P v‖ ^ 2)⁻¹ • ((‖P v‖⁻¹ • innerSL ℝ (P v)).comp P).smulRight (P v)‖ ≤
      2 * ‖P‖ / ‖P v‖ := by
  have hn : 0 < ‖P v‖ := norm_pos_iff.2 hv
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, ContinuousLinearMap.norm_smulRight_apply, norm_inv, norm_norm,
    norm_inv, norm_pow, norm_norm]
  have := norm_dtc_le P (v := v)
  calc ‖P v‖⁻¹ * ‖P‖ + (‖P v‖ ^ 2)⁻¹ * (‖(‖P v‖⁻¹ • innerSL ℝ (P v)).comp P‖ * ‖P v‖)
      ≤ ‖P v‖⁻¹ * ‖P‖ + (‖P v‖ ^ 2)⁻¹ * (‖P‖ * ‖P v‖) := by gcongr
    _ = 2 * ‖P‖ / ‖P v‖ := by field_simp; ring

/-- `s = v₂ / t`. -/
theorem exists_hasFDerivAt_sc {v : E3} (hv : P v ≠ 0) :
    ∃ S' : E3 →L[ℝ] ℝ, HasFDerivAt (fun v : E3 => v 2 * ‖P v‖⁻¹) S' v ∧
      ‖S'‖ ≤ (1 + |v 2 * ‖P v‖⁻¹| * ‖P‖) / ‖P v‖ := by
  have hn : 0 < ‖P v‖ := norm_pos_iff.2 hv
  have h0 : HasFDerivAt (fun v : E3 => v 2) (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ) v :=
    (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).hasFDerivAt
  have h1 := (hasDerivAt_inv hn.ne').comp_hasFDerivAt v (hasFDerivAt_tc P hv)
  refine ⟨_, h0.mul h1, ?_⟩
  have hp : ‖(EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ)
      zero_le_one fun x => by simpa using PiLp.norm_apply_le x 2
  have hd := norm_dtc_le P (v := v)
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_neg, abs_inv, abs_of_pos (pow_pos hn 2), abs_inv, abs_of_pos hn, abs_mul, abs_inv,
    abs_of_pos hn]
  have e : (1 + |v 2| * ‖P v‖⁻¹ * ‖P‖) / ‖P v‖ =
      |v 2| * ((‖P v‖ ^ 2)⁻¹ * ‖P‖) + ‖P v‖⁻¹ * 1 := by field_simp; ring
  rw [e]
  gcongr

/-- The triple product rule with a norm bound. -/
theorem hasFDerivAt_mul3_bound {f g k : E3 → ℝ} {f' g' k' : E3 →L[ℝ] ℝ} {v : E3}
    (hf : HasFDerivAt f f' v) (hg : HasFDerivAt g g' v) (hk : HasFDerivAt k k' v) :
    ∃ D : E3 →L[ℝ] ℝ, HasFDerivAt (fun x => f x * g x * k x) D v ∧
      ‖D‖ ≤ |g v| * |k v| * ‖f'‖ + |f v| * |k v| * ‖g'‖ + |f v| * |g v| * ‖k'‖ := by
  refine ⟨_, (hf.mul hg).mul hk, ?_⟩
  have h1 : ‖f v • g' + g v • f'‖ ≤ |f v| * ‖g'‖ + |g v| * ‖f'‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, Pi.mul_apply, abs_mul]
  have h2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg (k v))
  nlinarith [h2]

/-- Near the axis `P v = 0` with `v₂ ≠ 0`, `|s - b t| ≥ S'` eventually, for `|b| ≤ B`. -/
theorem eventually_far_of_axis {v : E3} (hv : P v = 0) (h2 : v 2 ≠ 0) (B S' : ℝ) :
    ∀ᶠ x in nhds v, P x ≠ 0 → ∀ b : ℝ, |b| ≤ B → S' ≤ |x 2 * ‖P x‖⁻¹ - b * ‖P x‖| := by
  have hc : Continuous fun x : E3 => ‖P x‖ := continuous_norm.comp P.continuous
  have hc2 : Continuous fun x : E3 => x 2 :=
    (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).continuous
  set a := |v 2| / 2 with ha
  have ha0 : 0 < a := by positivity
  set δ := min 1 (a / (|S'| + |B| + 1)) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  have e1 : ∀ᶠ x in nhds v, ‖P x‖ < δ :=
    hc.continuousAt.eventually_lt continuousAt_const (by simpa [hv] using hδ0)
  have e2 : ∀ᶠ x in nhds v, a < |x 2| :=
    continuousAt_const.eventually_lt (continuous_abs.comp hc2).continuousAt
      (by simp only [ha]; linarith [abs_pos.2 h2])
  filter_upwards [e1, e2] with x h1 h2' hx b hb
  have hp : 0 < ‖P x‖ := norm_pos_iff.2 hx
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : δ * (|S'| + |B| + 1) ≤ a := by
    have := min_le_right 1 (a / (|S'| + |B| + 1))
    rw [← hδ] at this
    calc δ * (|S'| + |B| + 1) ≤ a / (|S'| + |B| + 1) * (|S'| + |B| + 1) := by gcongr
      _ = a := by field_simp
  have hs : a / ‖P x‖ < |x 2 * ‖P x‖⁻¹| := by
    rw [abs_mul, abs_inv, abs_norm, ← div_eq_mul_inv]
    exact div_lt_div_of_pos_right h2' hp
  have hbt : |b * ‖P x‖| ≤ |B| * δ := by
    rw [abs_mul, abs_norm]
    exact mul_le_mul (hb.trans (le_abs_self B)) h1.le (norm_nonneg _) (abs_nonneg _)
  have key : |S'| + |B| * δ ≤ a / ‖P x‖ := by
    rw [le_div_iff₀ hp]
    have hS := abs_nonneg S'
    have hB := abs_nonneg B
    nlinarith [mul_le_mul_of_nonneg_left h1.le hS, mul_le_mul_of_nonneg_left h1.le
      (mul_nonneg hB hδ0.le), mul_le_mul_of_nonneg_left hδ1 hB]
  have := abs_sub_abs_le_abs_sub (x 2 * ‖P x‖⁻¹) (b * ‖P x‖)
  linarith [le_abs_self S']

/-- A derivative at `v` together with a norm bound. -/
def HasFDerivBound (f : E3 → ℝ) (v : E3) (b : ℝ) : Prop :=
  ∃ D : E3 →L[ℝ] ℝ, HasFDerivAt f D v ∧ ‖D‖ ≤ b

namespace HasFDerivBound

variable {f g : E3 → ℝ} {v : E3} {b c : ℝ}

theorem of_hasFDerivAt {D : E3 →L[ℝ] ℝ} (h : HasFDerivAt f D v) (hb : ‖D‖ ≤ b) :
    HasFDerivBound f v b := ⟨D, h, hb⟩

theorem const (a : ℝ) : HasFDerivBound (fun _ => a) v 0 :=
  ⟨0, hasFDerivAt_const a v, by simp⟩

theorem mono (h : HasFDerivBound f v b) (hbc : b ≤ c) : HasFDerivBound f v c := by
  obtain ⟨D, h, hb⟩ := h; exact ⟨D, h, hb.trans hbc⟩

theorem add (hf : HasFDerivBound f v b) (hg : HasFDerivBound g v c) :
    HasFDerivBound (fun x => f x + g x) v (b + c) := by
  obtain ⟨D, h, hb⟩ := hf; obtain ⟨E, h', hc⟩ := hg
  exact ⟨_, h.add h', (norm_add_le _ _).trans (add_le_add hb hc)⟩

theorem sub (hf : HasFDerivBound f v b) (hg : HasFDerivBound g v c) :
    HasFDerivBound (fun x => f x - g x) v (b + c) := by
  obtain ⟨D, h, hb⟩ := hf; obtain ⟨E, h', hc⟩ := hg
  exact ⟨_, h.sub h', (norm_sub_le _ _).trans (add_le_add hb hc)⟩

theorem mul (hf : HasFDerivBound f v b) (hg : HasFDerivBound g v c) :
    HasFDerivBound (fun x => f x * g x) v (|f v| * c + |g v| * b) := by
  obtain ⟨D, h, hb⟩ := hf; obtain ⟨E, h', hc⟩ := hg
  refine ⟨_, h.mul h', (norm_add_le _ _).trans (add_le_add ?_ ?_)⟩ <;>
    rw [norm_smul, Real.norm_eq_abs] <;> gcongr

theorem comp {φ : ℝ → ℝ} {φ' : ℝ} (hφ : HasDerivAt φ φ' (f v)) (hf : HasFDerivBound f v b) :
    HasFDerivBound (fun x => φ (f x)) v (|φ'| * b) := by
  obtain ⟨D, h, hb⟩ := hf
  refine ⟨_, hφ.comp_hasFDerivAt v h, ?_⟩
  rw [norm_smul, Real.norm_eq_abs]; gcongr

theorem congr_eventually {f₁ : E3 → ℝ} (hf : HasFDerivBound f v b) (he : f₁ =ᶠ[nhds v] f) :
    HasFDerivBound f₁ v b := by
  obtain ⟨D, h, hb⟩ := hf; exact ⟨D, h.congr_of_eventuallyEq he, hb⟩

end HasFDerivBound

section Coords
variable {v : E3}

theorem hfb_t (hv : P v ≠ 0) : HasFDerivBound (fun x => ‖P x‖) v ‖P‖ :=
  .of_hasFDerivAt (hasFDerivAt_tc P hv) (norm_dtc_le P)

theorem hfb_s (hv : P v ≠ 0) :
    HasFDerivBound (fun x => x 2 * ‖P x‖⁻¹) v ((1 + |v 2 * ‖P v‖⁻¹| * ‖P‖) / ‖P v‖) := by
  obtain ⟨D, h, hb⟩ := exists_hasFDerivAt_sc P hv; exact ⟨D, h, hb⟩

theorem hfb_beta {β : E2 → ℝ} {β' : E2 →L[ℝ] ℝ} (hv : P v ≠ 0)
    (hβ : HasFDerivAt β β' (‖P v‖⁻¹ • P v)) {B₁ : ℝ} (hB : ‖β'‖ ≤ B₁) :
    HasFDerivBound (fun x => β (‖P x‖⁻¹ • P x)) v (B₁ * (2 * ‖P‖ / ‖P v‖)) := by
  refine ⟨_, hβ.comp v (hasFDerivAt_uc P hv), ?_⟩
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  exact mul_le_mul hB (norm_duc_le P hv) (norm_nonneg _) ((norm_nonneg _).trans hB)

end Coords

theorem HasFDerivBound.neg {f : E3 → ℝ} {v : E3} {b : ℝ} (hf : HasFDerivBound f v b) :
    HasFDerivBound (fun x => -f x) v b := by
  obtain ⟨D, h, hb⟩ := hf; exact ⟨_, h.neg, by rwa [norm_neg]⟩

section Ineq

theorem ineq_I {b b' β₀ B₁ p t : ℝ} (h0 : 0 < β₀) (hlo : β₀ ≤ b) (B0 : 0 ≤ B₁) (p0 : 0 ≤ p)
    (tpos : 0 < t) :
    |(-((2 * b) ^ 2)⁻¹)| * (|2| * (B₁ * (2 * p / t)) + |b'| * 0) ≤ B₁ * p / (β₀ ^ 2 * t) := by
  have bpos : 0 < b := h0.trans_le hlo
  rw [abs_neg, abs_of_pos (by positivity), abs_two, mul_zero, add_zero]
  have e : ((2 * b) ^ 2)⁻¹ * (2 * (B₁ * (2 * p / t))) = B₁ * p / (b ^ 2 * t) := by
    field_simp
  rw [e]
  gcongr

theorem ineq_G1 {s ρ b β₀ B₁ p t : ℝ} (h0 : 0 < β₀) (hlo : β₀ ≤ b) (B0 : 0 ≤ B₁)
    (p0 : 0 ≤ p) (tpos : 0 < t) (hsρ : |s| ≤ ρ) :
    |s * s| * (B₁ * p / (β₀ ^ 2 * t)) + |(2 * b)⁻¹| * (|s| * ((1 + p) * ρ / t) +
      |s| * ((1 + p) * ρ / t)) ≤ (B₁ * p / β₀ ^ 2 + (1 + p) / β₀) * ρ ^ 2 / t := by
  have bpos : 0 < b := h0.trans_le hlo
  have ρ0 : 0 ≤ ρ := (abs_nonneg s).trans hsρ
  rw [abs_mul, abs_inv, abs_of_pos (by positivity : (0:ℝ) < 2 * b)]
  have e2 : (2 * b)⁻¹ ≤ (2 * β₀)⁻¹ := by gcongr
  calc |s| * |s| * (B₁ * p / (β₀ ^ 2 * t)) + (2 * b)⁻¹ *
        (|s| * ((1 + p) * ρ / t) + |s| * ((1 + p) * ρ / t))
      ≤ ρ * ρ * (B₁ * p / (β₀ ^ 2 * t)) + (2 * β₀)⁻¹ *
        (ρ * ((1 + p) * ρ / t) + ρ * ((1 + p) * ρ / t)) := by gcongr
    _ = _ := by field_simp; ring

theorem ineq_G2 {ρ b β₁ B₁ p t : ℝ} (bpos : 0 < b) (hhi : b ≤ β₁) (B0 : 0 ≤ B₁)
    (p0 : 0 ≤ p) (tpos : 0 < t) (htρ : t ≤ ρ) :
    |b * (t * t)| * 0 + |(2 : ℝ)⁻¹| * (|b| * (|t| * p + |t| * p) + |t * t| * (B₁ * (2 * p / t)))
      ≤ (β₁ + B₁) * p * ρ ^ 2 / t := by
  rw [mul_zero, zero_add, abs_inv, abs_two, abs_of_pos bpos, abs_of_pos tpos,
    abs_of_pos (by positivity : 0 < t * t), le_div_iff₀ tpos]
  have e : (2⁻¹ * (b * (t * p + t * p) + t * t * (B₁ * (2 * p / t)))) * t =
      (b + B₁) * p * (t * t) := by field_simp; ring
  rw [e]
  have e1 : t * t ≤ ρ ^ 2 := by nlinarith
  have hb1 : 0 ≤ β₁ + B₁ := by linarith
  gcongr

end Ineq

section Amp
variable (β : E2 → ℝ) (ψ : ℝ → ℝ)

/-- The exponent `-s²/(2β(u)) - β(u) t²/2`. -/
def ampExpo (x : E3) : ℝ :=
  -((x 2 * ‖P x‖⁻¹) * (x 2 * ‖P x‖⁻¹) * (2 * β (‖P x‖⁻¹ • P x))⁻¹) -
    β (‖P x‖⁻¹ • P x) * (‖P x‖ * ‖P x‖) * 2⁻¹

/-- The launch slope `s - β(u) t`. -/
def ampSlope (x : E3) : ℝ := x 2 * ‖P x‖⁻¹ - β (‖P x‖⁻¹ • P x) * ‖P x‖

/-- The amplitude off the axis. -/
def ampCore (x : E3) : ℝ :=
  ‖x‖ ^ 2 * (‖P x‖⁻¹ * ‖P x‖⁻¹) * (Real.exp (ampExpo P β x) * ψ (ampSlope P β x))

variable {β ψ} {v : E3} {β' : E2 →L[ℝ] ℝ} {β₀ β₁ B₁ : ℝ}

theorem hfb_expo (hv : P v ≠ 0) (hβ : HasFDerivAt β β' (‖P v‖⁻¹ • P v)) (hB : ‖β'‖ ≤ B₁)
    (h0 : 0 < β₀) (hlo : β₀ ≤ β (‖P v‖⁻¹ • P v)) (hhi : β (‖P v‖⁻¹ • P v) ≤ β₁) :
    HasFDerivBound (ampExpo P β) v
      ((B₁ * ‖P‖ / β₀ ^ 2 + (1 + ‖P‖) / β₀ + (β₁ + B₁) * ‖P‖) *
        (1 + |v 2 * ‖P v‖⁻¹| + ‖P v‖) ^ 2 / ‖P v‖) := by
  set t := ‖P v‖ with ht
  set s := v 2 * ‖P v‖⁻¹ with hs
  set b := β (‖P v‖⁻¹ • P v) with hb
  set p := ‖P‖ with hp
  set ρ := 1 + |s| + t with hρ
  have tpos : 0 < t := norm_pos_iff.2 hv
  have p0 : 0 ≤ p := norm_nonneg _
  have B0 : 0 ≤ B₁ := (norm_nonneg _).trans hB
  have bpos : 0 < b := h0.trans_le hlo
  have hsρ : |s| ≤ ρ := by rw [hρ]; linarith
  have htρ : t ≤ ρ := by rw [hρ]; linarith [abs_nonneg s]
  have h1ρ : 1 ≤ ρ := by rw [hρ]; linarith [abs_nonneg s]
  have hT := hfb_t P hv
  have hS := (hfb_s P hv).mono (c := (1 + p) * ρ / t) (by
    rw [← hs, ← ht, ← hp]; gcongr; nlinarith)
  have hBt := hfb_beta P hv hβ hB
  rw [← ht, ← hp] at hBt
  -- `(2 b)⁻¹`
  have hI := ((HasFDerivBound.const (v := v) 2).mul hBt).comp
    (hasDerivAt_inv (x := 2 * b) (by positivity))
  have hI' := hI.mono (c := B₁ * p / (β₀ ^ 2 * t)) (ineq_I h0 hlo B0 p0 tpos)
  have hS2 := hS.mul hS
  have hG1 := hS2.mul hI'
  have hG1' := hG1.mono (c := (B₁ * p / β₀ ^ 2 + (1 + p) / β₀) * ρ ^ 2 / t)
    (ineq_G1 h0 hlo B0 p0 tpos hsρ)
  have hT2 := hT.mul hT
  have hG2 := (hBt.mul hT2).mul (HasFDerivBound.const (v := v) 2⁻¹)
  have hG2' := hG2.mono (c := (β₁ + B₁) * p * ρ ^ 2 / t)
    (ineq_G2 bpos hhi B0 p0 tpos htρ)
  have := hG1'.neg.sub hG2'
  refine this.mono (le_of_eq ?_)
  simp only [hρ, hs, ht]; ring


theorem ineq_h {ρ b β₁ B₁ p t : ℝ} (bpos : 0 < b) (hhi : b ≤ β₁) (B0 : 0 ≤ B₁)
    (p0 : 0 ≤ p) (tpos : 0 < t) (htρ : t ≤ ρ) :
    (1 + p) * ρ / t + (|b| * p + |t| * (B₁ * (2 * p / t))) ≤
      (1 + p + (β₁ + 2 * B₁) * p) * ρ / t := by
  rw [abs_of_pos bpos, abs_of_pos tpos]
  have e : |t| = t := abs_of_pos tpos
  have e1 : b * p + t * (B₁ * (2 * p / t)) = (b + 2 * B₁) * p * t / t := by field_simp
  rw [e1, ← add_div, div_le_div_iff_of_pos_right tpos]
  have : (b + 2 * B₁) * p * t ≤ (β₁ + 2 * B₁) * p * ρ := by
    have := mul_le_mul (by linarith : b + 2 * B₁ ≤ β₁ + 2 * B₁) htρ tpos.le (by linarith)
    nlinarith
  nlinarith

theorem hfb_slope (hv : P v ≠ 0) (hβ : HasFDerivAt β β' (‖P v‖⁻¹ • P v)) (hB : ‖β'‖ ≤ B₁)
    (h0 : 0 < β₀) (hlo : β₀ ≤ β (‖P v‖⁻¹ • P v)) (hhi : β (‖P v‖⁻¹ • P v) ≤ β₁) :
    HasFDerivBound (ampSlope P β) v
      ((1 + ‖P‖ + (β₁ + 2 * B₁) * ‖P‖) * (1 + |v 2 * ‖P v‖⁻¹| + ‖P v‖) / ‖P v‖) := by
  have tpos : 0 < ‖P v‖ := norm_pos_iff.2 hv
  have hS := (hfb_s P hv).mono (c := (1 + ‖P‖) * (1 + |v 2 * ‖P v‖⁻¹| + ‖P v‖) / ‖P v‖) (by
    gcongr; nlinarith [abs_nonneg (v 2 * ‖P v‖⁻¹), norm_nonneg P])
  have := hS.sub ((hfb_beta P hv hβ hB).mul (hfb_t P hv))
  exact this.mono (ineq_h (h0.trans_le hlo) hhi ((norm_nonneg _).trans hB) (norm_nonneg _) tpos
    (by linarith [abs_nonneg (v 2 * ‖P v‖⁻¹)]))


theorem hfb_normSq : HasFDerivBound (fun x : E3 => ‖x‖ ^ 2) v (2 * ‖v‖) :=
  .of_hasFDerivAt (hasStrictFDerivAt_norm_sq v).hasFDerivAt (by
    rw [two_smul]
    refine (norm_add_le _ _).trans ?_
    rw [innerSL_apply_norm]; linarith)

theorem ineq_F {q nv ρ p t : ℝ} (p0 : 0 ≤ p) (tpos : 0 < t)
    (hnv : nv ≤ q * t * ρ) (nv0 : 0 ≤ nv) :
    |nv ^ 2| * (|t⁻¹| * (|(-(t ^ 2)⁻¹)| * p) + |t⁻¹| * (|(-(t ^ 2)⁻¹)| * p)) +
      |t⁻¹ * t⁻¹| * (2 * nv) ≤ (2 * p * q ^ 2 * ρ ^ 2 + 2 * q * ρ) / t := by
  rw [abs_neg, abs_inv, abs_inv, abs_of_pos tpos, abs_of_pos (by positivity : 0 < t ^ 2),
    abs_of_nonneg (by positivity : 0 ≤ nv ^ 2), abs_of_pos (by positivity : 0 < t⁻¹ * t⁻¹)]
  have ρ0 : 0 ≤ q * t * ρ := nv0.trans hnv
  have e : nv ^ 2 * (t⁻¹ * ((t ^ 2)⁻¹ * p) + t⁻¹ * ((t ^ 2)⁻¹ * p)) + t⁻¹ * t⁻¹ * (2 * nv) =
      (2 * p * (nv / t) ^ 2 + 2 * (nv / t)) / t := by field_simp; ring
  rw [e]
  have h1 : nv / t ≤ q * ρ := by rw [div_le_iff₀ tpos]; linarith
  have h2 : 0 ≤ nv / t := by positivity
  rw [div_le_div_iff_of_pos_right tpos]
  have h3 : (nv / t) ^ 2 ≤ (q * ρ) ^ 2 := by gcongr
  nlinarith

theorem norm_le_qtρ {q : ℝ} (q0 : 0 ≤ q) (hq : ‖v‖ ≤ q * (‖P v‖ + |v 2|)) (hv : P v ≠ 0) :
    ‖v‖ ≤ q * ‖P v‖ * (1 + |v 2 * ‖P v‖⁻¹| + ‖P v‖) := by
  have tpos : 0 < ‖P v‖ := norm_pos_iff.2 hv
  have e : |v 2| = ‖P v‖ * |v 2 * ‖P v‖⁻¹| := by
    rw [abs_mul, abs_inv, abs_norm]; field_simp
  rw [e] at hq
  refine hq.trans ?_
  have := mul_le_mul_of_nonneg_left (by linarith [norm_nonneg (P v)] :
    1 + |v 2 * ‖P v‖⁻¹| ≤ 1 + |v 2 * ‖P v‖⁻¹| + ‖P v‖) (mul_nonneg q0 tpos.le)
  nlinarith

theorem hfb_F {q : ℝ} (q0 : 0 ≤ q) (hq : ‖v‖ ≤ q * (‖P v‖ + |v 2|)) (hv : P v ≠ 0) :
    HasFDerivBound (fun x => ‖x‖ ^ 2 * (‖P x‖⁻¹ * ‖P x‖⁻¹)) v
      ((2 * ‖P‖ * q ^ 2 * (1 + |v 2 * ‖P v‖⁻¹| + ‖P v‖) ^ 2 +
        2 * q * (1 + |v 2 * ‖P v‖⁻¹| + ‖P v‖)) / ‖P v‖) := by
  have tpos : 0 < ‖P v‖ := norm_pos_iff.2 hv
  have hTi := (hfb_t P hv).comp (hasDerivAt_inv tpos.ne')
  have := hfb_normSq.mul (hTi.mul hTi)
  exact this.mono (ineq_F (norm_nonneg _) tpos (norm_le_qtρ P q0 hq hv) (norm_nonneg _))


theorem ineq_amp {Fv e Ψv ψ' M Kh Kg q p ρ t nv : ℝ} (F0 : 0 ≤ Fv) (hF : Fv ≤ q ^ 2 * ρ ^ 2)
    (e0 : 0 < e) (hΨ : |Ψv| ≤ 1) (hψ' : |ψ'| ≤ M) (Kh0 : 0 ≤ Kh) (Kg0 : 0 ≤ Kg) (q0 : 0 ≤ q)
    (p0 : 0 ≤ p) (h1ρ : 1 ≤ ρ) (tpos : 0 < t) (hnv : nv ≤ q * t * ρ) :
    nv * (|Fv| * (|e| * (|ψ'| * (Kh * ρ / t)) + |Ψv| * (|e| * (Kg * ρ ^ 2 / t))) +
      |e * Ψv| * ((2 * p * q ^ 2 * ρ ^ 2 + 2 * q * ρ) / t)) ≤
      q * (q ^ 2 * (M * Kh + Kg) + 2 * p * q ^ 2 + 2 * q) * ρ ^ 5 * e := by
  have M0 : 0 ≤ M := (abs_nonneg _).trans hψ'
  have ρ0 : 0 ≤ ρ := by linarith
  rw [abs_of_nonneg F0, abs_of_pos e0, abs_mul, abs_of_pos e0]
  set C := q ^ 2 * (M * Kh + Kg) + 2 * p * q ^ 2 + 2 * q with hC
  have hX : |Fv| * 0 + (Fv * (e * (|ψ'| * (Kh * ρ / t)) + |Ψv| * (e * (Kg * ρ ^ 2 / t))) +
      e * |Ψv| * ((2 * p * q ^ 2 * ρ ^ 2 + 2 * q * ρ) / t)) ≤ e / t * (C * ρ ^ 4) := by
    rw [mul_zero, zero_add]
    calc Fv * (e * (|ψ'| * (Kh * ρ / t)) + |Ψv| * (e * (Kg * ρ ^ 2 / t))) +
          e * |Ψv| * ((2 * p * q ^ 2 * ρ ^ 2 + 2 * q * ρ) / t)
        ≤ q ^ 2 * ρ ^ 2 * (e * (M * (Kh * ρ / t)) + 1 * (e * (Kg * ρ ^ 2 / t))) +
          e * 1 * ((2 * p * q ^ 2 * ρ ^ 2 + 2 * q * ρ) / t) := by gcongr
      _ = e / t * (q ^ 2 * M * Kh * ρ ^ 3 + q ^ 2 * Kg * ρ ^ 4 + 2 * p * q ^ 2 * ρ ^ 2 +
          2 * q * ρ) := by field_simp; ring
      _ ≤ e / t * (C * ρ ^ 4) := by
        gcongr
        have r1 : ρ ≤ ρ ^ 4 := by nlinarith [pow_le_pow_right₀ h1ρ (by norm_num : 1 ≤ 4)]
        have r2 : ρ ^ 2 ≤ ρ ^ 4 := pow_le_pow_right₀ h1ρ (by norm_num)
        have r3 : ρ ^ 3 ≤ ρ ^ 4 := pow_le_pow_right₀ h1ρ (by norm_num)
        rw [hC]
        have a1 := mul_le_mul_of_nonneg_left r3 (by positivity : 0 ≤ q ^ 2 * M * Kh)
        have a2 := mul_le_mul_of_nonneg_left r2 (by positivity : 0 ≤ 2 * p * q ^ 2)
        have a3 := mul_le_mul_of_nonneg_left r1 (by positivity : 0 ≤ 2 * q)
        nlinarith
  rw [mul_zero, zero_add] at hX
  have hX0 : 0 ≤ Fv * (e * (|ψ'| * (Kh * ρ / t)) + |Ψv| * (e * (Kg * ρ ^ 2 / t))) +
      e * |Ψv| * ((2 * p * q ^ 2 * ρ ^ 2 + 2 * q * ρ) / t) := by positivity
  calc nv * _ ≤ (q * t * ρ) * (e / t * (C * ρ ^ 4)) := mul_le_mul hnv hX hX0 (by positivity)
    _ = q * C * ρ ^ 5 * e := by field_simp


/-- The constant in the derivative bound. -/
def ampConst (p q β₀ β₁ B₁ M : ℝ) : ℝ :=
  q * (q ^ 2 * (M * (1 + p + (β₁ + 2 * B₁) * p) +
    (B₁ * p / β₀ ^ 2 + (1 + p) / β₀ + (β₁ + B₁) * p)) + 2 * p * q ^ 2 + 2 * q)

theorem hfb_amp {ψ' M q : ℝ} (hv : P v ≠ 0) (hβ : HasFDerivAt β β' (‖P v‖⁻¹ • P v))
    (hB : ‖β'‖ ≤ B₁) (h0 : 0 < β₀) (hlo : β₀ ≤ β (‖P v‖⁻¹ • P v))
    (hhi : β (‖P v‖⁻¹ • P v) ≤ β₁) (hψ : HasDerivAt ψ ψ' (ampSlope P β v)) (hψ' : |ψ'| ≤ M)
    (hψ1 : |ψ (ampSlope P β v)| ≤ 1) (q0 : 0 ≤ q) (hq : ‖v‖ ≤ q * (‖P v‖ + |v 2|)) :
    ∃ D : E3 →L[ℝ] ℝ, HasFDerivAt (ampCore P β ψ) D v ∧
      ‖v‖ * ‖D‖ ≤ ampConst ‖P‖ q β₀ β₁ B₁ M * (1 + |v 2 * ‖P v‖⁻¹| + ‖P v‖) ^ 5 *
        Real.exp (ampExpo P β v) := by
  have tpos : 0 < ‖P v‖ := norm_pos_iff.2 hv
  have hE := (hfb_expo P hv hβ hB h0 hlo hhi).comp (Real.hasDerivAt_exp _)
  have hΨ := (hfb_slope P hv hβ hB h0 hlo hhi).comp hψ
  obtain ⟨D, hD, hb⟩ := (hfb_F P q0 hq hv).mul (hE.mul hΨ)
  refine ⟨D, hD, (mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans ?_⟩
  have hnv := norm_le_qtρ P q0 hq hv
  have p0 := norm_nonneg P
  have B0 : 0 ≤ B₁ := (norm_nonneg _).trans hB
  have bpos : 0 < β (‖P v‖⁻¹ • P v) := h0.trans_le hlo
  have h1ρ : 1 ≤ 1 + |v 2 * ‖P v‖⁻¹| + ‖P v‖ := by linarith [abs_nonneg (v 2 * ‖P v‖⁻¹)]
  have hF : ‖v‖ ^ 2 * (‖P v‖⁻¹ * ‖P v‖⁻¹) ≤
      q ^ 2 * (1 + |v 2 * ‖P v‖⁻¹| + ‖P v‖) ^ 2 := by
    have e : ‖v‖ ^ 2 * (‖P v‖⁻¹ * ‖P v‖⁻¹) = (‖v‖ / ‖P v‖) ^ 2 := by field_simp
    rw [e, ← mul_pow]
    have : ‖v‖ / ‖P v‖ ≤ q * (1 + |v 2 * ‖P v‖⁻¹| + ‖P v‖) := by
      rw [div_le_iff₀ tpos]; linarith
    gcongr
  have hβ1 : 0 ≤ β₁ := by linarith
  have hKh : 0 ≤ 1 + ‖P‖ + (β₁ + 2 * B₁) * ‖P‖ := by
    have := mul_nonneg (by linarith : 0 ≤ β₁ + 2 * B₁) p0; linarith
  have hKg : 0 ≤ B₁ * ‖P‖ / β₀ ^ 2 + (1 + ‖P‖) / β₀ + (β₁ + B₁) * ‖P‖ := by
    have := mul_nonneg (by linarith : 0 ≤ β₁ + B₁) p0
    have : 0 ≤ B₁ * ‖P‖ / β₀ ^ 2 := by positivity
    have : 0 ≤ (1 + ‖P‖) / β₀ := by positivity
    linarith
  have := ineq_amp (Fv := ‖v‖ ^ 2 * (‖P v‖⁻¹ * ‖P v‖⁻¹)) (by positivity) hF
    (Real.exp_pos (ampExpo P β v)) hψ1 hψ' hKh hKg
    q0 p0 h1ρ tpos hnv (Kh := 1 + ‖P‖ + (β₁ + 2 * B₁) * ‖P‖)
    (Kg := B₁ * ‖P‖ / β₀ ^ 2 + (1 + ‖P‖) / β₀ + (β₁ + B₁) * ‖P‖)
  refine this.trans_eq ?_
  simp only [ampConst]

theorem abs_ampCore_le {q : ℝ} (hv : P v ≠ 0) (hψ1 : ∀ l, |ψ l| ≤ 1) (q0 : 0 ≤ q)
    (hq : ‖v‖ ≤ q * (‖P v‖ + |v 2|)) :
    |ampCore P β ψ v| ≤ q ^ 2 * (1 + |v 2 * ‖P v‖⁻¹| + ‖P v‖) ^ 2 *
      Real.exp (ampExpo P β v) := by
  have tpos : 0 < ‖P v‖ := norm_pos_iff.2 hv
  have hnv := norm_le_qtρ P q0 hq hv
  have e : ‖v‖ ^ 2 * (‖P v‖⁻¹ * ‖P v‖⁻¹) = (‖v‖ / ‖P v‖) ^ 2 := by field_simp
  have h1 : ‖v‖ / ‖P v‖ ≤ q * (1 + |v 2 * ‖P v‖⁻¹| + ‖P v‖) := by
    rw [div_le_iff₀ tpos]; linarith
  rw [ampCore, e, abs_mul, abs_mul, abs_of_nonneg (by positivity),
    abs_of_pos (Real.exp_pos _)]
  calc (‖v‖ / ‖P v‖) ^ 2 * (Real.exp (ampExpo P β v) * |ψ (ampSlope P β v)|)
      ≤ (q * (1 + |v 2 * ‖P v‖⁻¹| + ‖P v‖)) ^ 2 * (Real.exp (ampExpo P β v) * 1) := by
        gcongr; exact hψ1 _
    _ = _ := by ring

/-- The exponent is at most `-c (s² + t²)`. -/
theorem ampExpo_le (h0 : 0 < β₀) (hlo : β₀ ≤ β (‖P v‖⁻¹ • P v))
    (hhi : β (‖P v‖⁻¹ • P v) ≤ β₁) :
    ampExpo P β v ≤ -(min (2 * β₁)⁻¹ (β₀ * 2⁻¹)) * ((v 2 * ‖P v‖⁻¹) * (v 2 * ‖P v‖⁻¹)) -
      min (2 * β₁)⁻¹ (β₀ * 2⁻¹) * (‖P v‖ * ‖P v‖) := by
  have bpos : 0 < β (‖P v‖⁻¹ • P v) := h0.trans_le hlo
  have h1 : min (2 * β₁)⁻¹ (β₀ * 2⁻¹) ≤ (2 * β (‖P v‖⁻¹ • P v))⁻¹ :=
    (min_le_left _ _).trans (by gcongr)
  have h2 : min (2 * β₁)⁻¹ (β₀ * 2⁻¹) ≤ β (‖P v‖⁻¹ • P v) * 2⁻¹ :=
    (min_le_right _ _).trans (by gcongr)
  have hs := mul_self_nonneg (v 2 * ‖P v‖⁻¹)
  have ht := mul_self_nonneg ‖P v‖
  simp only [ampExpo]
  nlinarith [mul_le_mul_of_nonneg_left h1 hs, mul_le_mul_of_nonneg_left h2 ht]


/-- `ρⁿ e^{-c(s² + t²)}` is bounded, with `ρ = 1 + |s| + t`. -/
theorem pow_mul_exp_le (n : ℕ) {c : ℝ} (hc : 0 < c) (s t : ℝ) (ht : 0 ≤ t) :
    (1 + |s| + t) ^ n * Real.exp (-c * (s * s) - c * (t * t)) ≤
      3 ^ n * n.factorial * Real.exp c / c ^ n := by
  set y := s * s + t * t with hy
  have y0 : 0 ≤ y := add_nonneg (mul_self_nonneg s) (mul_self_nonneg t)
  have hρ : 1 + |s| + t ≤ 3 * (1 + y) := by
    have h1 : |s| ≤ 1 + s * s := by nlinarith [abs_nonneg s, sq_abs s, abs_mul_abs_self s]
    have h2 : t ≤ 1 + t * t := by nlinarith
    linarith
  have hE := Real.pow_div_factorial_le_exp (x := c * (1 + y)) (mul_nonneg hc.le (by linarith)) n
  have e : -c * (s * s) - c * (t * t) = -(c * y) := by rw [hy]; ring
  rw [e]
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have h3 : (1 + y) ^ n ≤ n.factorial * Real.exp (c * (1 + y)) / c ^ n := by
    rw [mul_pow, div_le_iff₀ hf] at hE
    rw [le_div_iff₀ (by positivity)]; linarith
  calc (1 + |s| + t) ^ n * Real.exp (-(c * y))
      ≤ (3 * (1 + y)) ^ n * Real.exp (-(c * y)) := by
        gcongr
    _ = 3 ^ n * (1 + y) ^ n * Real.exp (-(c * y)) := by rw [mul_pow]
    _ ≤ 3 ^ n * (n.factorial * Real.exp (c * (1 + y)) / c ^ n) * Real.exp (-(c * y)) := by
        gcongr
    _ = 3 ^ n * n.factorial / c ^ n * (Real.exp (c * (1 + y)) * Real.exp (-(c * y))) := by
        ring
    _ = 3 ^ n * n.factorial * Real.exp c / c ^ n := by
        rw [← Real.exp_add, show c * (1 + y) + -(c * y) = c by ring]; ring


variable (β ψ) in
/-- **The amplitude** `‖v‖² K(v)` of one branch of the frozen launch kernel, in the coordinates
`t = ‖P v‖`, `u = P v / t`, `s = v₂ / t`; `0` on the axis `P v = 0`. -/
def launchAmp (v : E3) : ℝ := if P v = 0 then 0 else ampCore P β ψ v

theorem measurable_launchAmp (hβm : Measurable β) (hψm : Measurable ψ) :
    Measurable (launchAmp P β ψ) := by
  have hc : Measurable (ampCore P β ψ) := by
    unfold ampCore ampExpo ampSlope; fun_prop
  exact Measurable.ite (measurableSet_eq_fun P.measurable measurable_const) measurable_const hc


/-- **K2, general `β` and `A`.** The launch amplitude is bounded, and away from `0` it is
differentiable with `‖v‖ ‖∇a(v)‖` bounded; on the axis `P v = 0, v ≠ 0` it vanishes nearby, since
the slope cut-off `ψ` has compact support. -/
theorem launchAmp_bounds {β' : E2 → E2 →L[ℝ] ℝ} {ψ' : ℝ → ℝ} {q M S' : ℝ} (q0 : 0 ≤ q)
    (hP : ∀ v, ‖v‖ ≤ q * (‖P v‖ + |v 2|)) (h0 : 0 < β₀)
    (hβd : ∀ u : E2, ‖u‖ = 1 → HasFDerivAt β (β' u) u)
    (hβB : ∀ u : E2, ‖u‖ = 1 → ‖β' u‖ ≤ B₁)
    (hlo : ∀ u : E2, ‖u‖ = 1 → β₀ ≤ β u) (hhi : ∀ u : E2, ‖u‖ = 1 → β u ≤ β₁)
    (hψd : ∀ l, HasDerivAt ψ (ψ' l) l) (hψ' : ∀ l, |ψ' l| ≤ M) (hψ1 : ∀ l, |ψ l| ≤ 1)
    (hψS : ∀ l, S' ≤ |l| → ψ l = 0) :
    ∃ A₀ A₁ : ℝ, 0 ≤ A₀ ∧ 0 ≤ A₁ ∧ (∀ v, |launchAmp P β ψ v| ≤ A₀) ∧
      ∀ v, v ≠ 0 → ∃ D : E3 →L[ℝ] ℝ, HasFDerivAt (launchAmp P β ψ) D v ∧ ‖v‖ * ‖D‖ ≤ A₁ := by
  obtain ⟨u0, hu0⟩ := exists_norm_eq E2 (zero_le_one (α := ℝ))
  have hβ1 : β₀ ≤ β₁ := (hlo _ hu0).trans (hhi _ hu0)
  set c := min (2 * β₁)⁻¹ (β₀ * 2⁻¹) with hc
  have c0 : 0 < c := lt_min (by have := h0.trans_le hβ1; positivity) (by positivity)
  have M0 : 0 ≤ M := (abs_nonneg _).trans (hψ' 0)
  have B0 : 0 ≤ B₁ := (norm_nonneg _).trans (hβB _ hu0)
  set C2 := 3 ^ 2 * (Nat.factorial 2 : ℝ) * Real.exp c / c ^ 2
  set C5 := 3 ^ 5 * (Nat.factorial 5 : ℝ) * Real.exp c / c ^ 5
  have hK : 0 ≤ ampConst ‖P‖ q β₀ β₁ B₁ M := by
    have p0 := norm_nonneg P
    have : 0 ≤ (1 + ‖P‖ + (β₁ + 2 * B₁) * ‖P‖) := by
      have := mul_nonneg (by linarith : 0 ≤ β₁ + 2 * B₁) p0; linarith
    have : 0 ≤ B₁ * ‖P‖ / β₀ ^ 2 + (1 + ‖P‖) / β₀ + (β₁ + B₁) * ‖P‖ := by
      have := mul_nonneg (by linarith : 0 ≤ β₁ + B₁) p0
      have : 0 ≤ B₁ * ‖P‖ / β₀ ^ 2 := by positivity
      have : 0 ≤ (1 + ‖P‖) / β₀ := by positivity
      linarith
    unfold ampConst; positivity
  have hunit : ∀ v : E3, P v ≠ 0 → ‖‖P v‖⁻¹ • P v‖ = 1 := fun v hv => by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]
  -- the Gaussian factor, uniformly
  have hG : ∀ v : E3, P v ≠ 0 → ∀ n : ℕ,
      (1 + |v 2 * ‖P v‖⁻¹| + ‖P v‖) ^ n * Real.exp (ampExpo P β v) ≤
        3 ^ n * n.factorial * Real.exp c / c ^ n := fun v hv n => by
    refine le_trans ?_ (pow_mul_exp_le n c0 (v 2 * ‖P v‖⁻¹) ‖P v‖ (norm_nonneg _))
    gcongr
    have := ampExpo_le P h0 (hlo _ (hunit v hv)) (hhi _ (hunit v hv))
    rw [← hc] at this; linarith
  refine ⟨q ^ 2 * C2, ampConst ‖P‖ q β₀ β₁ B₁ M * C5, by positivity, by positivity, ?_, ?_⟩
  · intro v
    unfold launchAmp
    split_ifs with hv
    · rw [abs_zero]; positivity
    · refine (abs_ampCore_le P hv hψ1 q0 (hP v)).trans ?_
      rw [mul_assoc]; gcongr; exact hG v hv 2
  · intro v hv0
    by_cases hv : P v = 0
    · -- on the axis: locally zero
      have h2 : v 2 ≠ 0 := by
        intro h2
        have := hP v; rw [hv, h2, norm_zero, abs_zero, add_zero, mul_zero] at this
        exact hv0 (norm_le_zero_iff.1 this)
      have hev : launchAmp P β ψ =ᶠ[nhds v] fun _ => 0 := by
        filter_upwards [eventually_far_of_axis P hv h2 β₁ S'] with x hx
        unfold launchAmp
        split_ifs with hPx
        · rfl
        · have hb := hunit x hPx
          have hbx : |β (‖P x‖⁻¹ • P x)| ≤ β₁ := by
            rw [abs_of_pos (h0.trans_le (hlo _ hb))]; exact hhi _ hb
          simp only [ampCore, ampSlope]
          rw [hψS _ (hx hPx _ hbx), mul_zero, mul_zero]
      exact ⟨0, (hasFDerivAt_const (0 : ℝ) v).congr_of_eventuallyEq hev, by
        rw [norm_zero, mul_zero]; positivity⟩
    · have hev : launchAmp P β ψ =ᶠ[nhds v] ampCore P β ψ := by
        filter_upwards [(P.continuous.isOpen_preimage _ isOpen_compl_singleton).mem_nhds hv]
          with x hx
        simp only [launchAmp, show P x ≠ 0 from hx, ↓reduceIte]
      obtain ⟨D, hD, hb⟩ := hfb_amp P hv (hβd _ (hunit v hv)) (hβB _ (hunit v hv)) h0
        (hlo _ (hunit v hv)) (hhi _ (hunit v hv)) (hψd _) (hψ' _) (hψ1 _) q0 (hP v)
      refine ⟨D, hD.congr_of_eventuallyEq hev, hb.trans ?_⟩
      rw [mul_assoc]; gcongr; exact hG v hv 5


/-- On a line: `launchAmp` is `(‖v‖ / t)²` times `bpWeight` with bending `β(u)`. -/
theorem launchAmp_eq_bpWeight {v : E3} {t s : ℝ} {u : E2} (ht : 0 < t) (hu : ‖u‖ = 1)
    (hPv : P v = t • u) (hv2 : v 2 = t * s) :
    launchAmp P β ψ v = (‖v‖ / t) ^ 2 *
      (Real.exp (-(s ^ 2 / (2 * β u)) - β u / 2 * t ^ 2) * ψ (s - β u * t)) := by
  have hn : ‖P v‖ = t := by rw [hPv, norm_smul, hu, mul_one, Real.norm_of_nonneg ht.le]
  have hP0 : P v ≠ 0 := by rw [← norm_ne_zero_iff, hn]; exact ht.ne'
  have hu' : ‖P v‖⁻¹ • P v = u := by
    rw [hn, hPv, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
  have hs : v 2 * ‖P v‖⁻¹ = s := by rw [hv2, hn]; field_simp
  simp only [launchAmp, hP0, ↓reduceIte, ampCore, ampExpo, ampSlope]
  rw [hu', hs, hn]
  congr 1
  · field_simp
  · congr 2; ring

/-- `launchAmp_eq_bpWeight` through #1549's `bpWeight` itself (constant bending `β(u)`, any `θ`),
so the two formulas cannot drift apart. -/
theorem launchAmp_eq_bpWeight' {v : E3} {t s θ : ℝ} {u : E2} (ht : 0 < t) (hu : ‖u‖ = 1)
    (hPv : P v = t • u) (hv2 : v 2 = t * s) :
    launchAmp P β ψ v = (‖v‖ / t) ^ 2 *
      BasePointCutoffFrozenEllipticity3D.bpWeight (fun _ => β u) ψ (θ, s, t) := by
  rw [launchAmp_eq_bpWeight P ht hu hPv hv2]; rfl

end Amp


/-! ## The cut-off near part is a `TransAmp` -/

section Cutoff

variable {a η : E3 → ℝ} {η' : E3 → (E3 →L[ℝ] ℝ)} {A₀ A₁ E₁ D : ℝ}

/-- **K2 into `TransAmp`.** A bounded amplitude `a`, `C¹` off `0` with `‖z‖ ‖∇a‖ ≤ A₁`, times a
`C¹` cut-off `η` with `|η| ≤ 1`, `‖z‖ ‖∇η‖ ≤ E₁` and `η = 0` for `‖z‖ ≥ D`, is a `TransAmp`
(derivative `fderiv`), with constants `A₀`, `A₁ + A₀ E₁` and radius `D + 1`. -/
theorem transAmp_cutoff_mul (hD : 0 < D) (ham : Measurable a) (ha0 : ∀ z, |a z| ≤ A₀)
    (ha1 : ∀ z, z ≠ 0 → ∃ Da : E3 →L[ℝ] ℝ, HasFDerivAt a Da z ∧ ‖z‖ * ‖Da‖ ≤ A₁)
    (hη : ∀ z, HasFDerivAt η (η' z) z) (hη1 : ∀ z, |η z| ≤ 1) (hη' : ∀ z, ‖z‖ * ‖η' z‖ ≤ E₁)
    (hηS : ∀ z, D ≤ ‖z‖ → η z = 0) :
    TransAmp (fun z => η z * a z) (fun z => fderiv ℝ (fun z => η z * a z) z) A₀
      (A₁ + A₀ * E₁) (D + 1) := by
  obtain ⟨z₁, hz₁⟩ := exists_norm_eq E3 (zero_le_one (α := ℝ))
  have hz₁0 : z₁ ≠ 0 := by rw [← norm_ne_zero_iff, hz₁]; exact one_ne_zero
  have A00 : 0 ≤ A₀ := (abs_nonneg _).trans (ha0 0)
  have A10 : 0 ≤ A₁ := by
    obtain ⟨Da, -, h⟩ := ha1 z₁ hz₁0; exact (by positivity : 0 ≤ ‖z₁‖ * ‖Da‖).trans h
  have E10 : 0 ≤ E₁ := (by positivity : 0 ≤ ‖(0 : E3)‖ * ‖η' 0‖).trans (hη' 0)
  have hηc : Continuous η := continuous_iff_continuousAt.2 fun z => (hη z).continuousAt
  have hprod : ∀ z, z ≠ 0 → ∃ Da : E3 →L[ℝ] ℝ, HasFDerivAt a Da z ∧ ‖z‖ * ‖Da‖ ≤ A₁ ∧
      HasFDerivAt (fun z => η z * a z) (η z • Da + a z • η' z) z := fun z hz => by
    obtain ⟨Da, h, hb⟩ := ha1 z hz; exact ⟨Da, h, hb, (hη z).mul h⟩
  refine
    { D_pos := by linarith
      A₀_nonneg := A00
      A₁_nonneg := by positivity
      meas := hηc.measurable.mul ham
      meas' := fun v => measurable_fderiv_apply_const ℝ _ v
      deriv := fun z hz => by
        obtain ⟨Da, -, -, h⟩ := hprod z hz; exact h.differentiableAt.hasFDerivAt
      le := fun z => by
        rw [abs_mul]
        calc |η z| * |a z| ≤ 1 * A₀ := mul_le_mul (hη1 z) (ha0 z) (abs_nonneg _) zero_le_one
          _ = A₀ := one_mul _
      le' := fun z hz => by
        obtain ⟨Da, -, hb, h⟩ := hprod z hz
        rw [h.fderiv]
        calc ‖z‖ * ‖η z • Da + a z • η' z‖ ≤ ‖z‖ * (|η z| * ‖Da‖ + |a z| * ‖η' z‖) := by
              gcongr
              refine (norm_add_le _ _).trans ?_
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
          _ = |η z| * (‖z‖ * ‖Da‖) + |a z| * (‖z‖ * ‖η' z‖) := by ring
          _ ≤ 1 * A₁ + A₀ * E₁ := by
              gcongr
              · exact hη1 z
              · exact ha0 z
              · exact hη' z
          _ = A₁ + A₀ * E₁ := by ring
      supp := fun z hz => by
        have hev : (fun z => η z * a z) =ᶠ[nhds z] fun _ => 0 := by
          filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
            (show D < ‖z‖ by linarith)] with w hw
          rw [hηS w (le_of_lt hw), zero_mul]
        refine ⟨by rw [hηS z (by linarith), zero_mul], ?_⟩
        rw [hev.fderiv_eq, fderiv_const_apply] }

end Cutoff

end MathlibExt.Analysis.Scattering.LaunchKernelAmp3D
