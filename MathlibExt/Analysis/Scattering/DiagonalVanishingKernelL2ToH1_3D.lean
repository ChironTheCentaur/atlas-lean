/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib

/-!
# Kernels vanishing on the diagonal: Schur `L² → H¹` bound on a ball in `ℝ³` (BR-11b, piece A)

For an integral operator on `B_L ⊂ ℝ³`
`R u(x) = ∫ c(x,y) |x-y|⁻² u(y) dy` whose amplitude vanishes on the diagonal,
`|c(x,y)| ≤ C₀ |x-y|` and `‖∂ₓ c(x,y)‖ ≤ C₁` on `B_L × B_L`, the derivative of `R u` is in `L²`
with norm `O(L) ‖u‖`. Here:
* `integral_invSq_ball`: `∫_{|z|<ρ} |z|⁻² dz = 4πρ` (polar coordinates);
* `schur_ball_invSq`: Schur test on `B_L` for kernels `|G(x,y)| ≤ C |x-y|⁻²`:
  `|∬ G(x,y) u(y) v(x)| ≤ 8πL C ‖u‖₂ ‖v‖₂` for `u, v ∈ L²` supported in `B_L`;
* `abs_dkerE_le`: off the diagonal, `|∂ᵥ (c/|x-y|²)| ≤ (C₁ + 2C₀) ‖v‖ |x-y|⁻²`;
* `integral_kerE_fderiv`: integration by parts against the singular kernel, for each source
  point `y ∈ B_L` (mollify to `c/(|x-y|² + ε²)`, integrate by parts, `ε → 0` by dominated
  convergence);
* `kernel_op_L2`: `|∫ (R u) w| ≤ 16πL² C₀ ‖u‖₂ ‖w‖₂` for `w ∈ L²` supported in `B_L`
  (the `L²` part);
* `weak_fderiv_kernel_op` (headline): for `φ ∈ C¹` supported in `B_L`,
  `∫ (R u) ∂ᵥφ = -∫ (Dᵥ u) φ` with `Dᵥ` the operator with kernel `∂ᵥ (c/|x-y|²)`, and
  `|∫ (R u) ∂ᵥφ| ≤ 8πL (C₁ + 2C₀) ‖v‖ ‖u‖₂ ‖φ‖₂`, i.e. the weak derivative of `R u` on `B_L`
  along `v` is in `L²(B_L)` with that norm.

## Scope

This is piece A of BR-11b only: the part of the remainder whose amplitude vanishes on the diagonal.
The real curved-minus-frozen remainder also has a variable-amplitude piece `b(x,ω) |x-y|⁻²` with
`b = O(L)` that does NOT vanish on the diagonal; that is a variable Calderón–Zygmund kernel and
needs cancellation, which this file does not provide (piece B). The remainder is also not
symmetric, so the adjoint needs the same bound (for `R*` this also needs a bound on `∂_y c`).
Nothing here identifies the UV remainder with this form. Standalone estimate: nothing here
connects it to the cap of BR-11c; the comparison from the front-face models (#1535, #1537) to the
cap, in scattering variables, is still missing (see #1538). The Schur constant `8πL` is not sharp
(`4πL` is), which is harmless here.
Mathematics classical (Schur test; kernels of type `|x-y|^{-2}` in `ℝ³`); first formalization here.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.DiagonalVanishingKernelL2ToH1_3D

open MeasureTheory Real Set Metric

/-- Euclidean `ℝ³`. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- radial profile: `r⁻²` on `[0, ρ)`. -/
noncomputable def invSqProfile (ρ : ℝ) (r : ℝ) : ℝ := (Iio ρ).indicator (fun r => (r ^ 2)⁻¹) r

theorem radial_part (ρ : ℝ) :
    EqOn (fun y : ℝ => y ^ (3 - 1) • invSqProfile ρ y) ((Ioo 0 ρ).indicator 1) (Ioi 0) := by
  intro y hy
  simp only [invSqProfile, smul_eq_mul, indicator, mem_Iio, mem_Ioo, Pi.one_apply]
  have hy' : (0:ℝ) < y := hy
  by_cases h : y < ρ
  · simp [h, hy', hy'.ne']
  · simp [h]

theorem integral_invSq_ball (ρ : ℝ) (hρ : 0 < ρ) :
    Integrable (fun z : E3 => invSqProfile ρ ‖z‖) ∧
    ∫ z : E3, invSqProfile ρ ‖z‖ = 4 * π * ρ := by
  have hfin : Module.finrank ℝ E3 = 3 := by simp
  have hI : IntegrableOn (fun y : ℝ => y ^ (Module.finrank ℝ E3 - 1) • invSqProfile ρ y)
      (Ioi 0) := by
    rw [hfin]
    refine (integrableOn_congr_fun (radial_part ρ) measurableSet_Ioi).2 ?_
    exact (integrable_indicator_iff measurableSet_Ioo).2 (integrableOn_const (by simp) (by simp))
      |>.integrableOn
  refine ⟨(integrable_fun_norm_addHaar volume).2 hI, ?_⟩
  rw [integral_fun_norm_addHaar volume (invSqProfile ρ), hfin]
  rw [setIntegral_congr_fun measurableSet_Ioi (radial_part ρ)]
  rw [integral_indicator measurableSet_Ioo]
  simp only [Pi.one_apply]
  rw [Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.2 Ioo_subset_Ioi_self]
  simp only [integral_const, smul_eq_mul, mul_one, measureReal_restrict_apply_univ]
  rw [Measure.real, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith),
    EuclideanSpace.volume_ball_fin_three]
  simp only [ENNReal.ofReal_one, one_pow, one_mul, sub_zero, nsmul_eq_mul, Nat.cast_ofNat]
  rw [ENNReal.toReal_ofReal (by positivity)]
  ring
theorem le_of_forall_scaling {X A B c : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hc : 0 ≤ c)
    (h : ∀ t : ℝ, 0 < t → X ≤ c * (t * A + B / t)) : X ≤ 2 * c * (√A * √B) := by
  obtain ⟨a, ha, rfl⟩ : ∃ a, 0 ≤ a ∧ A = a ^ 2 := ⟨√A, Real.sqrt_nonneg _, (Real.sq_sqrt hA).symm⟩
  obtain ⟨b, hb, rfl⟩ : ∃ b, 0 ≤ b ∧ B = b ^ 2 := ⟨√B, Real.sqrt_nonneg _, (Real.sq_sqrt hB).symm⟩
  rw [Real.sqrt_sq ha, Real.sqrt_sq hb]
  by_contra hX; push Not at hX
  -- choose t so that c (t a² + b²/t) is below X
  rcases ha.lt_or_eq with ha' | ha'
  · rcases hb.lt_or_eq with hb' | hb'
    · have := h (b / a) (by positivity)
      have e : c * (b / a * a ^ 2 + b ^ 2 / (b / a)) = 2 * c * (a * b) := by
        field_simp; ring
      linarith
    · subst hb'
      have hX0 : 0 < X := by simpa using hX
      rcases hc.lt_or_eq with hc' | hc'
      · have := h (X / (2 * c * a ^ 2)) (by positivity)
        have e : c * (X / (2 * c * a ^ 2) * a ^ 2 + 0 ^ 2 / (X / (2 * c * a ^ 2))) = X / 2 := by
          field_simp; ring
        linarith
      · subst hc'; have := h 1 one_pos; simp at this; linarith
  · subst ha'
    have hX0 : 0 < X := by simpa using hX
    rcases hb.lt_or_eq with hb' | hb'
    · rcases hc.lt_or_eq with hc' | hc'
      · have := h (2 * c * b ^ 2 / X) (by positivity)
        have e : c * (2 * c * b ^ 2 / X * 0 ^ 2 + b ^ 2 / (2 * c * b ^ 2 / X)) = X / 2 := by
          field_simp; ring
        linarith
      · subst hc'; have := h 1 one_pos; simp at this; linarith
    · subst hb'; have := h 1 one_pos; simp at this; linarith

theorem invSqProfile_nonneg (ρ r : ℝ) : 0 ≤ invSqProfile ρ r := by
  unfold invSqProfile; exact indicator_nonneg (fun _ _ => by positivity) _

theorem measurable_invSqProfile (ρ : ℝ) : Measurable (invSqProfile ρ) := by
  unfold invSqProfile
  exact ((measurable_id (α := ℝ)).pow_const 2).inv.indicator measurableSet_Iio

/-- Translated kernel: `∫ y, invSqProfile ρ ‖y - x‖ = 4 π ρ`. -/
theorem integral_invSq_shift (ρ : ℝ) (hρ : 0 < ρ) (x : E3) :
    Integrable (fun y : E3 => invSqProfile ρ ‖y - x‖) ∧
    ∫ y : E3, invSqProfile ρ ‖y - x‖ = 4 * π * ρ := by
  obtain ⟨hi, he⟩ := integral_invSq_ball ρ hρ
  refine ⟨hi.comp_sub_right x, ?_⟩
  rw [integral_sub_right_eq_self (fun z : E3 => invSqProfile ρ ‖z‖) x, he]

theorem integral_invSq_shift' (ρ : ℝ) (hρ : 0 < ρ) (y : E3) :
    Integrable (fun x : E3 => invSqProfile ρ ‖y - x‖) ∧
    ∫ x : E3, invSqProfile ρ ‖y - x‖ = 4 * π * ρ := by
  simp_rw [norm_sub_rev y]; exact integral_invSq_shift ρ hρ y

/-- The two-point kernel `invSqProfile (2L) ‖y - x‖`. -/
noncomputable def pairKernel (L : ℝ) (p : E3 × E3) : ℝ := invSqProfile (2 * L) ‖p.2 - p.1‖

theorem pairKernel_apply (L : ℝ) (x y : E3) :
    pairKernel L (x, y) = invSqProfile (2 * L) ‖y - x‖ := rfl

/-- **Schur test on a ball for kernels `≤ C |x - y|⁻²`.** For `u, v ∈ L²` vanishing outside
`B = ball 0 L`, `|∫∫ G(x,y) u(y) v(x)| ≤ 8 π L C ‖u‖₂ ‖v‖₂`. -/
theorem schur_ball_invSq {L C : ℝ} (hL : 0 < L) (hC : 0 ≤ C) {G : E3 → E3 → ℝ}
    (hG : AEStronglyMeasurable (fun p : E3 × E3 => G p.1 p.2) (volume.prod volume))
    (hbd : ∀ x ∈ ball (0 : E3) L, ∀ y ∈ ball (0 : E3) L, |G x y| ≤ C * (‖x - y‖ ^ 2)⁻¹)
    {u v : E3 → ℝ} (hu : MemLp u 2) (hv : MemLp v 2)
    (hu0 : ∀ y ∉ ball (0 : E3) L, u y = 0) (hv0 : ∀ x ∉ ball (0 : E3) L, v x = 0) :
    Integrable (fun p : E3 × E3 => G p.1 p.2 * u p.2 * v p.1) (volume.prod volume) ∧
    |∫ p : E3 × E3, G p.1 p.2 * u p.2 * v p.1 ∂(volume.prod volume)| ≤
      8 * π * L * C * (√(∫ y, u y ^ 2) * √(∫ x, v x ^ 2)) := by
  have hpi := Real.pi_pos
  have hk0 : ∀ p, 0 ≤ pairKernel L p := fun p => invSqProfile_nonneg _ _
  have hkm : Measurable (pairKernel L) :=
    (measurable_invSqProfile _).comp (measurable_snd.sub measurable_fst).norm
  have hu2 : Integrable fun y => u y ^ 2 := hu.integrable_sq
  have hv2 : Integrable fun x => v x ^ 2 := hv.integrable_sq
  have hum := hu.aestronglyMeasurable
  have hvm := hv.aestronglyMeasurable
  -- pointwise domination
  have hdom : ∀ p : E3 × E3,
      |G p.1 p.2 * u p.2 * v p.1| ≤ C * (pairKernel L p * (|u p.2| * |v p.1|)) := by
    intro p
    by_cases h2 : p.2 ∈ ball (0 : E3) L
    · by_cases h1 : p.1 ∈ ball (0 : E3) L
      · have hlt : ‖p.2 - p.1‖ < 2 * L := by
          have := norm_sub_le p.2 p.1
          rw [mem_ball_zero_iff] at h1 h2; linarith
        have hkp : pairKernel L p = (‖p.1 - p.2‖ ^ 2)⁻¹ := by
          simp only [pairKernel, invSqProfile, indicator, mem_Iio, hlt, ite_true]
          rw [norm_sub_rev]
        rw [abs_mul, abs_mul, hkp]
        have := hbd p.1 h1 p.2 h2
        have h3 : 0 ≤ |u p.2| * |v p.1| := by positivity
        nlinarith [mul_le_mul_of_nonneg_right this h3]
      · rw [hv0 _ h1]; simp
    · rw [hu0 _ h2]; simp
  -- the two Schur pieces
  have hA : Integrable (fun p : E3 × E3 => pairKernel L p * u p.2 ^ 2) (volume.prod volume) ∧
      ∫ p : E3 × E3, pairKernel L p * u p.2 ^ 2 ∂(volume.prod volume) =
        8 * π * L * ∫ y, u y ^ 2 := by
    have hmeas : AEStronglyMeasurable (fun p : E3 × E3 => pairKernel L p * u p.2 ^ 2)
        (volume.prod volume) :=
      hkm.aestronglyMeasurable.mul ((hum.comp_snd).pow 2)
    have hint : Integrable (fun p : E3 × E3 => pairKernel L p * u p.2 ^ 2)
        (volume.prod volume) := by
      rw [integrable_prod_iff' hmeas]
      refine ⟨Filter.Eventually.of_forall fun y => ?_, ?_⟩
      · simp_rw [pairKernel_apply]
        exact (integral_invSq_shift' (2 * L) (by positivity) y).1.mul_const _
      · have e : ∀ y, ∫ x, ‖pairKernel L (x, y) * u y ^ 2‖ = 8 * π * L * u y ^ 2 := fun y => by
          simp_rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hk0 _),
            abs_of_nonneg (sq_nonneg (u y)),
            pairKernel_apply]
          rw [MeasureTheory.integral_mul_const, (integral_invSq_shift' (2 * L) (by positivity) y).2]
          ring
        simp_rw [e]; exact hu2.const_mul _
    refine ⟨hint, ?_⟩
    rw [integral_prod_symm _ hint]
    have e : ∀ y, ∫ x, pairKernel L (x, y) * u y ^ 2 = 8 * π * L * u y ^ 2 := fun y => by
      simp_rw [pairKernel_apply]
      rw [MeasureTheory.integral_mul_const, (integral_invSq_shift' (2 * L) (by positivity) y).2]
      ring
    simp_rw [e]; rw [MeasureTheory.integral_const_mul]
  have hB : Integrable (fun p : E3 × E3 => pairKernel L p * v p.1 ^ 2) (volume.prod volume) ∧
      ∫ p : E3 × E3, pairKernel L p * v p.1 ^ 2 ∂(volume.prod volume) =
        8 * π * L * ∫ x, v x ^ 2 := by
    have hmeas : AEStronglyMeasurable (fun p : E3 × E3 => pairKernel L p * v p.1 ^ 2)
        (volume.prod volume) :=
      hkm.aestronglyMeasurable.mul ((hvm.comp_fst).pow 2)
    have hint : Integrable (fun p : E3 × E3 => pairKernel L p * v p.1 ^ 2)
        (volume.prod volume) := by
      rw [integrable_prod_iff hmeas]
      refine ⟨Filter.Eventually.of_forall fun x => ?_, ?_⟩
      · simp_rw [pairKernel_apply]
        exact (integral_invSq_shift (2 * L) (by positivity) x).1.mul_const _
      · have e : ∀ x, ∫ y, ‖pairKernel L (x, y) * v x ^ 2‖ = 8 * π * L * v x ^ 2 := fun x => by
          simp_rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hk0 _),
            abs_of_nonneg (sq_nonneg (v x)),
            pairKernel_apply]
          rw [MeasureTheory.integral_mul_const, (integral_invSq_shift (2 * L) (by positivity) x).2]
          ring
        simp_rw [e]; exact hv2.const_mul _
    refine ⟨hint, ?_⟩
    rw [integral_prod _ hint]
    have e : ∀ x, ∫ y, pairKernel L (x, y) * v x ^ 2 = 8 * π * L * v x ^ 2 := fun x => by
      simp_rw [pairKernel_apply]
      rw [MeasureTheory.integral_mul_const, (integral_invSq_shift (2 * L) (by positivity) x).2]
      ring
    simp_rw [e]; rw [MeasureTheory.integral_const_mul]
  have hmeasF : AEStronglyMeasurable (fun p : E3 × E3 => G p.1 p.2 * u p.2 * v p.1)
      (volume.prod volume) := (hG.mul hum.comp_snd).mul hvm.comp_fst
  have hint : Integrable (fun p : E3 × E3 => G p.1 p.2 * u p.2 * v p.1) (volume.prod volume) := by
    refine ((hA.1.add hB.1).const_mul (C / 2)).mono' hmeasF
      (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs]
    refine (hdom p).trans ?_
    have := hk0 p
    have h2 : |u p.2| * |v p.1| ≤ (u p.2 ^ 2 + v p.1 ^ 2) / 2 := by
      nlinarith [sq_nonneg (|u p.2| - |v p.1|), sq_abs (u p.2), sq_abs (v p.1)]
    calc C * (pairKernel L p * (|u p.2| * |v p.1|))
        ≤ C * (pairKernel L p * ((u p.2 ^ 2 + v p.1 ^ 2) / 2)) := by gcongr
      _ = C / 2 * (pairKernel L p * u p.2 ^ 2 + pairKernel L p * v p.1 ^ 2) := by ring
  refine ⟨hint, ?_⟩
  have hAn : 0 ≤ ∫ y, u y ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hBn : 0 ≤ ∫ x, v x ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have key := le_of_forall_scaling hAn hBn (by positivity : 0 ≤ 4 * π * L * C)
    (X := |∫ p : E3 × E3, G p.1 p.2 * u p.2 * v p.1 ∂(volume.prod volume)|) (fun t ht => by
      have hmono : |∫ p : E3 × E3, G p.1 p.2 * u p.2 * v p.1 ∂(volume.prod volume)| ≤
          ∫ p : E3 × E3,
            C / 2 * (t * (pairKernel L p * u p.2 ^ 2) + (pairKernel L p * v p.1 ^ 2) / t)
            ∂(volume.prod volume) := by
        refine (abs_integral_le_integral_abs).trans (integral_mono hint.abs
          (((hA.1.const_mul t).add (hB.1.div_const t)).const_mul _) fun p => ?_)
        refine (hdom p).trans ?_
        have := hk0 p
        have h2 : |u p.2| * |v p.1| ≤ (t * u p.2 ^ 2 + v p.1 ^ 2 / t) / 2 := by
          have hst : 0 < √t := Real.sqrt_pos.2 ht
          have hs2 : √t ^ 2 = t := Real.sq_sqrt ht.le
          have e1 : t * u p.2 ^ 2 + v p.1 ^ 2 / t =
              (√t * |u p.2|) ^ 2 + (|v p.1| / √t) ^ 2 := by
            rw [mul_pow, div_pow, hs2, sq_abs, sq_abs]
          have e2 : |u p.2| * |v p.1| = (√t * |u p.2|) * (|v p.1| / √t) := by
            field_simp
          rw [e1, e2]; nlinarith [sq_nonneg (√t * |u p.2| - |v p.1| / √t)]
        calc C * (pairKernel L p * (|u p.2| * |v p.1|))
            ≤ C * (pairKernel L p * ((t * u p.2 ^ 2 + v p.1 ^ 2 / t) / 2)) := by
              gcongr
          _ = C / 2 * (t * (pairKernel L p * u p.2 ^ 2) + pairKernel L p * v p.1 ^ 2 / t) := by ring
      rw [MeasureTheory.integral_const_mul, integral_add (hA.1.const_mul t) (hB.1.div_const t),
        MeasureTheory.integral_const_mul, integral_div, hA.2, hB.2] at hmono
      calc _ ≤ C / 2 * (t * (8 * π * L * ∫ y, u y ^ 2) + 8 * π * L * (∫ x, v x ^ 2) / t) := hmono
        _ = 4 * π * L * C * (t * (∫ y, u y ^ 2) + (∫ x, v x ^ 2) / t) := by ring)
  linarith

/-! ## The kernel `c(x,y)/|x-y|²` and its mollification -/

/-- Mollified kernel `c(x,y) / (|x-y|² + ε²)`; `ε = 0` is the kernel itself. -/
noncomputable def kerE (c : E3 → E3 → ℝ) (ε : ℝ) (x y : E3) : ℝ :=
  c x y * (‖x - y‖ ^ 2 + ε ^ 2)⁻¹

/-- Its `x`-derivative along `v`, written for every `ε` (at `ε = 0`, off the diagonal, the
derivative of the kernel). -/
noncomputable def dkerE (c : E3 → E3 → ℝ) (c' : E3 → E3 → (E3 →L[ℝ] ℝ)) (v : E3) (ε : ℝ)
    (x y : E3) : ℝ :=
  c' x y v * (‖x - y‖ ^ 2 + ε ^ 2)⁻¹ -
    c x y * (((‖x - y‖ ^ 2 + ε ^ 2) ^ 2)⁻¹ * (2 * inner ℝ (x - y) v))

theorem hasLineDerivAt_kerE {c : E3 → E3 → ℝ} {c' : E3 → E3 → (E3 →L[ℝ] ℝ)}
    (hcd : ∀ x y, HasFDerivAt (fun x => c x y) (c' x y) x) (v : E3) {ε : ℝ} (hε : ε ≠ 0)
    (x y : E3) :
    HasLineDerivAt ℝ (fun x => kerE c ε x y) (dkerE c c' v ε x y) x v := by
  have h2 : HasFDerivAt (fun x : E3 => ‖x - y‖ ^ 2 + ε ^ 2)
      (2 • (innerSL ℝ (x - y)).comp (ContinuousLinearMap.id ℝ E3)) x :=
    (((hasFDerivAt_id x).sub_const y).norm_sq).add_const _
  have hq : ‖x - y‖ ^ 2 + ε ^ 2 ≠ 0 := by positivity
  have h3 := (hasDerivAt_inv hq).comp_hasFDerivAt x h2
  have h4 := (hcd x y).mul h3
  have h5 := h4.hasLineDerivAt v
  convert h5 using 1
  case e'_9 => rfl
  case e'_10 =>
    unfold dkerE
    simp only [add_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply,
      smul_eq_mul, Function.comp_apply]
    ring

theorem abs_dkerE_le {c : E3 → E3 → ℝ} {c' : E3 → E3 → (E3 →L[ℝ] ℝ)} {C₀ C₁ : ℝ} (v : E3)
    (ε : ℝ) {x y : E3} (hxy : x ≠ y) (h0 : |c x y| ≤ C₀ * ‖x - y‖) (h1 : ‖c' x y‖ ≤ C₁) :
    |dkerE c c' v ε x y| ≤ (C₁ + 2 * C₀) * ‖v‖ * (‖x - y‖ ^ 2)⁻¹ := by
  have hr : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  set r := ‖x - y‖ with hrdef
  have hC₀ : 0 ≤ C₀ := by
    have := (abs_nonneg _).trans h0; exact nonneg_of_mul_nonneg_left this hr
  set q := r ^ 2 + ε ^ 2 with hqdef
  have hq : r ^ 2 ≤ q := by rw [hqdef]; nlinarith [sq_nonneg ε]
  have hr2 : 0 < r ^ 2 := by positivity
  have hqi : q⁻¹ ≤ (r ^ 2)⁻¹ := inv_anti₀ hr2 hq
  have hqi2 : (q ^ 2)⁻¹ ≤ ((r ^ 2) ^ 2)⁻¹ := inv_anti₀ (by positivity) (by gcongr)
  have hA : |c' x y v| ≤ C₁ * ‖v‖ :=
    (Real.norm_eq_abs _ ▸ (c' x y).le_opNorm v).trans (by gcongr)
  have hI : |inner ℝ (x - y) v| ≤ r * ‖v‖ := abs_real_inner_le_norm _ _
  calc |dkerE c c' v ε x y|
      ≤ |c' x y v| * q⁻¹ + |c x y| * ((q ^ 2)⁻¹ * (2 * |inner ℝ (x - y) v|)) := by
        unfold dkerE
        rw [← hrdef, ← hqdef]
        refine (abs_sub _ _).trans (le_of_eq ?_)
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : (0:ℝ) < q⁻¹),
          abs_of_pos (by positivity : (0:ℝ) < (q ^ 2)⁻¹), abs_two]
    _ ≤ (C₁ * ‖v‖) * (r ^ 2)⁻¹ + (C₀ * r) * (((r ^ 2) ^ 2)⁻¹ * (2 * (r * ‖v‖))) := by
        have hv : 0 ≤ ‖v‖ := norm_nonneg _
        gcongr
        exact (abs_nonneg _).trans hA
    _ = (C₁ + 2 * C₀) * ‖v‖ * (r ^ 2)⁻¹ := by field_simp

theorem invSqProfile_of_mem_ball {L : ℝ} {x y : E3} (hx : x ∈ ball (0 : E3) L)
    (hy : y ∈ ball (0 : E3) L) : invSqProfile (2 * L) ‖x - y‖ = (‖x - y‖ ^ 2)⁻¹ := by
  have hlt : ‖x - y‖ < 2 * L := by
    rw [mem_ball_zero_iff] at hx hy
    calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le _ _
      _ < 2 * L := by linarith
  simp [invSqProfile, indicator, hlt]

theorem abs_kerE_le {c : E3 → E3 → ℝ} {C₀ L : ℝ} (ε : ℝ) {x y : E3}
    (hx : x ∈ ball (0 : E3) L) (hy : y ∈ ball (0 : E3) L) (hC₀ : 0 ≤ C₀)
    (h0 : |c x y| ≤ C₀ * ‖x - y‖) :
    |kerE c ε x y| ≤ 2 * L * C₀ * invSqProfile (2 * L) ‖x - y‖ := by
  rw [invSqProfile_of_mem_ball hx hy]
  rcases eq_or_ne x y with rfl | hxy
  · have : c x x = 0 := by simpa using h0
    simp [kerE, this]
  · have hr : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
    have hlt : ‖x - y‖ < 2 * L := by
      rw [mem_ball_zero_iff] at hx hy
      calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le _ _
        _ < 2 * L := by linarith
    have hq : (‖x - y‖ ^ 2 + ε ^ 2)⁻¹ ≤ (‖x - y‖ ^ 2)⁻¹ :=
      inv_anti₀ (by positivity) (by nlinarith [sq_nonneg ε])
    unfold kerE
    rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < (‖x - y‖ ^ 2 + ε ^ 2)⁻¹)]
    calc |c x y| * (‖x - y‖ ^ 2 + ε ^ 2)⁻¹ ≤ (C₀ * ‖x - y‖) * (‖x - y‖ ^ 2)⁻¹ := by gcongr
      _ = C₀ * (‖x - y‖ * (‖x - y‖ ^ 2)⁻¹) := by ring
      _ ≤ C₀ * (2 * L * (‖x - y‖ ^ 2)⁻¹) := by gcongr
      _ = _ := by ring

/-- Domination by `A · r⁻² · |χ|` with `χ` continuous, compactly supported gives integrability. -/
theorem integrable_of_invSq_dom {L A : ℝ} (hL : 0 < L) (y : E3) {F χ : E3 → ℝ}
    (hF : AEStronglyMeasurable F) (hχ : Continuous χ) (hχc : HasCompactSupport χ)
    (hb : ∀ᵐ x, |F x| ≤ A * invSqProfile (2 * L) ‖x - y‖ * |χ x|) : Integrable F := by
  have hI := ((integral_invSq_shift (2 * L) (by positivity) y).1).const_mul A
  obtain ⟨M, hM⟩ := hχ.bounded_above_of_compact_support hχc
  have h2 : Integrable (fun x => |χ x| * (A * invSqProfile (2 * L) ‖x - y‖)) :=
    hI.bdd_mul (continuous_abs.comp hχ).aestronglyMeasurable
      (ae_of_all _ fun x => by simpa using hM x)
  refine h2.mono' hF ?_
  filter_upwards [hb] with x hx
  rw [Real.norm_eq_abs]; linarith

/-- **Integration by parts against the kernel**, for one source point `y` in the ball: the
mollified identity, passed to the limit `ε → 0` by dominated convergence. -/
theorem integral_kerE_fderiv {c : E3 → E3 → ℝ} {c' : E3 → E3 → (E3 →L[ℝ] ℝ)} {C₀ C₁ L : ℝ}
    (hL : 0 < L) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hcc : Continuous (fun p : E3 × E3 => c p.1 p.2))
    (hc'c : Continuous (fun p : E3 × E3 => c' p.1 p.2))
    (hcd : ∀ x y, HasFDerivAt (fun x => c x y) (c' x y) x)
    (h0 : ∀ x ∈ ball (0 : E3) L, ∀ y ∈ ball (0 : E3) L, |c x y| ≤ C₀ * ‖x - y‖)
    (h1 : ∀ x ∈ ball (0 : E3) L, ∀ y ∈ ball (0 : E3) L, ‖c' x y‖ ≤ C₁)
    {φ : E3 → ℝ} (hφ : ContDiff ℝ 1 φ) (hφs : tsupport φ ⊆ ball (0 : E3) L) (v : E3)
    {y : E3} (hy : y ∈ ball (0 : E3) L) :
    ∫ x, kerE c 0 x y * fderiv ℝ φ x v = - ∫ x, dkerE c c' v 0 x y * φ x := by
  have hφc : HasCompactSupport φ :=
    IsCompact.of_isClosed_subset (isCompact_closedBall 0 L) (isClosed_tsupport φ)
      (hφs.trans ball_subset_closedBall)
  have hψc : HasCompactSupport (fun x => fderiv ℝ φ x v) := hφc.fderiv_apply ℝ v
  have hψcont : Continuous (fun x => fderiv ℝ φ x v) :=
    (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hφcont : Continuous φ := hφ.continuous
  have hφ0 : ∀ x ∉ ball (0 : E3) L, φ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (hφs h)
  have hψ0 : ∀ x ∉ ball (0 : E3) L, fderiv ℝ φ x v = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport (f := fun x => fderiv ℝ φ x v)
      fun h => hx (hφs ((tsupport_fderiv_apply_subset ℝ (f := φ) v) h))
  have hcx : Continuous fun x => c x y := hcc.comp (continuous_id.prodMk continuous_const)
  have hc'x : Continuous fun x => c' x y v :=
    (hc'c.comp (continuous_id.prodMk continuous_const)).clm_apply continuous_const
  have hKm : ∀ ε, Measurable fun x => kerE c ε x y := fun ε => by
    unfold kerE; exact hcx.measurable.mul (by fun_prop)
  have hDm : ∀ ε, Measurable fun x => dkerE c c' v ε x y := fun ε => by
    unfold dkerE
    exact (hc'x.measurable.mul (by fun_prop)).sub (hcx.measurable.mul (by fun_prop))
  -- dominations, uniform in `ε`
  have hKb : ∀ ε, ∀ (χ : E3 → ℝ), (∀ x ∉ ball (0 : E3) L, χ x = 0) → ∀ x,
      |kerE c ε x y * χ x| ≤ 2 * L * C₀ * invSqProfile (2 * L) ‖x - y‖ * |χ x| := by
    intro ε χ hχ0 x
    by_cases hx : x ∈ ball (0 : E3) L
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (abs_kerE_le ε hx hy hC₀ (h0 x hx y hy)) (abs_nonneg _)
    · simp [hχ0 x hx]
  have hDb : ∀ ε, ∀ᵐ x, |dkerE c c' v ε x y * φ x| ≤
      (C₁ + 2 * C₀) * ‖v‖ * invSqProfile (2 * L) ‖x - y‖ * |φ x| := by
    intro ε
    filter_upwards [Measure.ae_ne volume y] with x hxy
    by_cases hx : x ∈ ball (0 : E3) L
    · rw [abs_mul, invSqProfile_of_mem_ball hx hy]
      exact mul_le_mul_of_nonneg_right (abs_dkerE_le v ε hxy (h0 x hx y hy) (h1 x hx y hy))
        (abs_nonneg _)
    · simp [hφ0 x hx]
  -- the mollified identity
  have hibp : ∀ ε : ℝ, ε ≠ 0 →
      ∫ x, kerE c ε x y * fderiv ℝ φ x v = - ∫ x, dkerE c c' v ε x y * φ x := by
    intro ε hε
    have i1 : Integrable (fun x => dkerE c c' v ε x y * φ x) :=
      integrable_of_invSq_dom hL y ((hDm ε).mul hφcont.measurable).aestronglyMeasurable
        hφcont hφc (hDb ε)
    have i2 : Integrable (fun x => kerE c ε x y * fderiv ℝ φ x v) :=
      integrable_of_invSq_dom hL y ((hKm ε).mul hψcont.measurable).aestronglyMeasurable
        hψcont hψc (ae_of_all _ (hKb ε (fun x => fderiv ℝ φ x v) hψ0))
    have i3 : Integrable (fun x => kerE c ε x y * φ x) :=
      integrable_of_invSq_dom hL y ((hKm ε).mul hφcont.measurable).aestronglyMeasurable
        hφcont hφc (ae_of_all _ (hKb ε φ hφ0))
    have h := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
      (μ := volume) (B := ContinuousLinearMap.mul ℝ ℝ) (v := v)
      (f := fun x => kerE c ε x y) (f' := fun x => dkerE c c' v ε x y) (g := φ)
      (g' := fun x => fderiv ℝ φ x v)
      (by simpa only [ContinuousLinearMap.mul_apply'] using i1)
      (by simpa only [ContinuousLinearMap.mul_apply'] using i2)
      (by simpa only [ContinuousLinearMap.mul_apply'] using i3)
      (fun x _ => hasLineDerivAt_kerE hcd v hε x y)
      (fun x _ => ((hφ.differentiable one_ne_zero) x).hasFDerivAt.hasLineDerivAt v)
    simpa only [ContinuousLinearMap.mul_apply'] using h
  -- limits
  have hlimK : Filter.Tendsto (fun ε => ∫ x, kerE c ε x y * fderiv ℝ φ x v) (nhdsWithin 0 {0}ᶜ)
      (nhds (∫ x, kerE c 0 x y * fderiv ℝ φ x v)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x => 2 * L * C₀ * invSqProfile (2 * L) ‖x - y‖ * |fderiv ℝ φ x v|)
      (Filter.Eventually.of_forall fun ε => ((hKm ε).mul hψcont.measurable).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ε => ae_of_all _ fun x => by
        rw [Real.norm_eq_abs]; exact hKb ε (fun x => fderiv ℝ φ x v) hψ0 x) ?_ ?_
    · exact integrable_of_invSq_dom (A := 2 * L * C₀) hL y
        ((((measurable_invSqProfile _).comp (measurable_id.sub_const y).norm).const_mul _).mul
          (continuous_abs.comp hψcont).measurable).aestronglyMeasurable hψcont hψc
        (ae_of_all _ fun x => by
          rw [abs_mul, abs_abs, abs_of_nonneg (by
            have := invSqProfile_nonneg (2 * L) ‖x - y‖; positivity)])
    · filter_upwards [Measure.ae_ne volume y] with x hxy
      have hne : ‖x - y‖ ^ 2 + (0:ℝ) ^ 2 ≠ 0 := by
        have : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
        positivity
      have hca : ContinuousAt (fun ε : ℝ => kerE c ε x y * fderiv ℝ φ x v) 0 := by
        unfold kerE
        exact ((continuousAt_const.mul
          ((continuousAt_const.add (continuous_pow 2).continuousAt).inv₀ hne)).mul
            continuousAt_const)
      exact hca.tendsto.mono_left nhdsWithin_le_nhds
  have hlimD : Filter.Tendsto (fun ε => ∫ x, dkerE c c' v ε x y * φ x) (nhdsWithin 0 {0}ᶜ)
      (nhds (∫ x, dkerE c c' v 0 x y * φ x)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x => (C₁ + 2 * C₀) * ‖v‖ * invSqProfile (2 * L) ‖x - y‖ * |φ x|)
      (Filter.Eventually.of_forall fun ε => ((hDm ε).mul hφcont.measurable).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ε => by
        filter_upwards [hDb ε] with x hx; rw [Real.norm_eq_abs]; exact hx) ?_ ?_
    · exact integrable_of_invSq_dom (A := (C₁ + 2 * C₀) * ‖v‖) hL y
        ((((measurable_invSqProfile _).comp (measurable_id.sub_const y).norm).const_mul _).mul
          (continuous_abs.comp hφcont).measurable).aestronglyMeasurable hφcont hφc
        (ae_of_all _ fun x => by
          rw [abs_mul, abs_abs, abs_of_nonneg (by
            have := invSqProfile_nonneg (2 * L) ‖x - y‖; positivity)])
    · filter_upwards [Measure.ae_ne volume y] with x hxy
      have hne : ‖x - y‖ ^ 2 + (0:ℝ) ^ 2 ≠ 0 := by
        have : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
        positivity
      have hq : ContinuousAt (fun ε : ℝ => ‖x - y‖ ^ 2 + ε ^ 2) 0 :=
        continuousAt_const.add (continuous_pow 2).continuousAt
      have hca : ContinuousAt (fun ε : ℝ => dkerE c c' v ε x y * φ x) 0 := by
        unfold dkerE
        exact (((continuousAt_const.mul (hq.inv₀ hne)).sub
          (continuousAt_const.mul (((hq.pow 2).inv₀ (pow_ne_zero 2 hne)).mul
            continuousAt_const))).mul continuousAt_const)
      exact hca.tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique (hlimK.congr' ?_) hlimD.neg
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact hibp ε hε

/-- **`L²` bound** of `R u(x) = ∫ c(x,y) |x-y|⁻² u(y) dy` on `B_L`, from `|c(x,y)| ≤ C₀ |x-y|`
alone: tested against `w ∈ L²` supported in `B_L`, `|∫ (R u) w| ≤ 16πL² C₀ ‖u‖₂ ‖w‖₂`. -/
theorem kernel_op_L2 {c : E3 → E3 → ℝ} {C₀ L : ℝ} (hL : 0 < L) (hC₀ : 0 ≤ C₀)
    (hcc : Continuous (fun p : E3 × E3 => c p.1 p.2))
    (h0 : ∀ x ∈ ball (0 : E3) L, ∀ y ∈ ball (0 : E3) L, |c x y| ≤ C₀ * ‖x - y‖)
    {u w : E3 → ℝ} (hu : MemLp u 2) (hu0 : ∀ y ∉ ball (0 : E3) L, u y = 0)
    (hw : MemLp w 2) (hw0 : ∀ x ∉ ball (0 : E3) L, w x = 0) :
    |∫ x, (∫ y, kerE c 0 x y * u y) * w x| ≤
      8 * π * L * (2 * L * C₀) * (√(∫ y, u y ^ 2) * √(∫ x, w x ^ 2)) := by
  have hKm : AEStronglyMeasurable (fun p : E3 × E3 => kerE c 0 p.1 p.2) (volume.prod volume) := by
    unfold kerE; exact (hcc.measurable.mul (by fun_prop)).aestronglyMeasurable
  have S1 := schur_ball_invSq hL (by positivity : 0 ≤ 2 * L * C₀) hKm
    (fun x hx y hy => by
      have := abs_kerE_le (c := c) 0 hx hy hC₀ (h0 x hx y hy)
      rwa [invSqProfile_of_mem_ball hx hy] at this) hu hw hu0 hw0
  have e : ∫ x, (∫ y, kerE c 0 x y * u y) * w x =
      ∫ p : E3 × E3, kerE c 0 p.1 p.2 * u p.2 * w p.1 ∂(volume.prod volume) := by
    rw [integral_prod _ S1.1]
    simp_rw [← integral_mul_const]
  rw [e]
  exact S1.2

/-- **Weak `H¹` bound for kernels vanishing on the diagonal.** For
`R u(x) = ∫ c(x,y) |x-y|⁻² u(y) dy` with `|c(x,y)| ≤ C₀ |x-y|` and `‖∂ₓ c‖ ≤ C₁` on
`B_L × B_L`, and `u ∈ L²` supported in `B_L`: the distributional derivative of `R u` along `v`,
tested on `C¹` functions supported in `B_L`, is the operator with kernel `dkerE` (identity),
and is bounded by `8πL(C₁+2C₀)‖v‖ ‖u‖ ‖φ‖`. -/
theorem weak_fderiv_kernel_op {c : E3 → E3 → ℝ} {c' : E3 → E3 → (E3 →L[ℝ] ℝ)} {C₀ C₁ L : ℝ}
    (hL : 0 < L) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hcc : Continuous (fun p : E3 × E3 => c p.1 p.2))
    (hc'c : Continuous (fun p : E3 × E3 => c' p.1 p.2))
    (hcd : ∀ x y, HasFDerivAt (fun x => c x y) (c' x y) x)
    (h0 : ∀ x ∈ ball (0 : E3) L, ∀ y ∈ ball (0 : E3) L, |c x y| ≤ C₀ * ‖x - y‖)
    (h1 : ∀ x ∈ ball (0 : E3) L, ∀ y ∈ ball (0 : E3) L, ‖c' x y‖ ≤ C₁)
    {u : E3 → ℝ} (hu : MemLp u 2) (hu0 : ∀ y ∉ ball (0 : E3) L, u y = 0)
    {φ : E3 → ℝ} (hφ : ContDiff ℝ 1 φ) (hφs : tsupport φ ⊆ ball (0 : E3) L) (v : E3) :
    ∫ x, (∫ y, kerE c 0 x y * u y) * fderiv ℝ φ x v =
        - ∫ x, (∫ y, dkerE c c' v 0 x y * u y) * φ x ∧
      |∫ x, (∫ y, kerE c 0 x y * u y) * fderiv ℝ φ x v| ≤
        8 * π * L * ((C₁ + 2 * C₀) * ‖v‖) * (√(∫ y, u y ^ 2) * √(∫ x, φ x ^ 2)) := by
  have hφc : HasCompactSupport φ :=
    IsCompact.of_isClosed_subset (isCompact_closedBall 0 L) (isClosed_tsupport φ)
      (hφs.trans ball_subset_closedBall)
  have hψcont : Continuous (fun x => fderiv ℝ φ x v) :=
    (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hφ0 : ∀ x ∉ ball (0 : E3) L, φ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (hφs h)
  have hψ0 : ∀ x ∉ ball (0 : E3) L, fderiv ℝ φ x v = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport (f := fun x => fderiv ℝ φ x v)
      fun h => hx (hφs ((tsupport_fderiv_apply_subset ℝ (f := φ) v) h))
  have hφL : MemLp φ 2 := hφ.continuous.memLp_of_hasCompactSupport hφc
  have hψL : MemLp (fun x => fderiv ℝ φ x v) 2 :=
    hψcont.memLp_of_hasCompactSupport (hφc.fderiv_apply ℝ v)
  have hKm : AEStronglyMeasurable (fun p : E3 × E3 => kerE c 0 p.1 p.2) (volume.prod volume) := by
    unfold kerE; exact (hcc.measurable.mul (by fun_prop)).aestronglyMeasurable
  have hDm : AEStronglyMeasurable (fun p : E3 × E3 => dkerE c c' v 0 p.1 p.2)
      (volume.prod volume) := by
    unfold dkerE
    exact (((hc'c.clm_apply continuous_const).measurable.mul (by fun_prop)).sub
      (hcc.measurable.mul (by fun_prop))).aestronglyMeasurable
  have S1 := schur_ball_invSq hL (by positivity : 0 ≤ 2 * L * C₀) hKm
    (fun x hx y hy => by
      have := abs_kerE_le (c := c) 0 hx hy hC₀ (h0 x hx y hy)
      rwa [invSqProfile_of_mem_ball hx hy] at this) hu hψL hu0 hψ0
  have S2 := schur_ball_invSq hL (by positivity : 0 ≤ (C₁ + 2 * C₀) * ‖v‖) hDm
    (fun x hx y hy => by
      rcases eq_or_ne x y with rfl | hxy
      · simp [dkerE]
      · exact abs_dkerE_le v 0 hxy (h0 x hx y hy) (h1 x hx y hy)) hu hφL hu0 hφ0
  have hid : ∫ x, (∫ y, kerE c 0 x y * u y) * fderiv ℝ φ x v =
      - ∫ x, (∫ y, dkerE c c' v 0 x y * u y) * φ x := by
    simp_rw [← integral_mul_const]
    rw [integral_integral_swap S1.1,
      integral_integral_swap (f := fun x y => dkerE c c' v 0 x y * u y * φ x) S2.1,
      ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    by_cases hy : y ∈ ball (0 : E3) L
    · have e1 : (fun x => kerE c 0 x y * u y * fderiv ℝ φ x v) =
          fun x => u y * (kerE c 0 x y * fderiv ℝ φ x v) := funext fun x => by ring
      have e2 : (fun x => dkerE c c' v 0 x y * u y * φ x) =
          fun x => u y * (dkerE c c' v 0 x y * φ x) := funext fun x => by ring
      simp only [e1, e2, integral_const_mul]
      rw [integral_kerE_fderiv hL hC₀ hC₁ hcc hc'c hcd h0 h1 hφ hφs v hy]
      ring
    · simp [hu0 y hy]
  refine ⟨hid, ?_⟩
  rw [hid, abs_neg]
  have e : ∫ x, (∫ y, dkerE c c' v 0 x y * u y) * φ x =
      ∫ p : E3 × E3, dkerE c c' v 0 p.1 p.2 * u p.2 * φ p.1 ∂(volume.prod volume) := by
    rw [integral_prod _ S2.1]
    simp_rw [← integral_mul_const]
  rw [e]
  exact S2.2

end MathlibExt.Analysis.Scattering.DiagonalVanishingKernelL2ToH1_3D
