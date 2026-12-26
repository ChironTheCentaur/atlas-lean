/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticDKernel3D

/-!
# Piece (d5b): the plane mass of `E·(a + b F)` in one frame

For `E` bounded by `K` and `1/3`-Hölder along the plane of `V` (constant `Hh`), `a, b` bounded by `B`,
`L`-Lipschitz and vanishing off the ball of radius `ρ`, and `F` continuous, with `0 < σ' < 1/3`:

`wMassF V σ' (E (a + b F))² ≤ C (1 + ∫_{B_{ρ+1}} |F|²) + C ∫_{|w| < 1} ∫_{B_{ρ+1}} |F(x + planeV V w) − F(x)|² / |w|^{2+2σ'}`

with `C` depending only on `σ', ρ, B, L, K, Hh` (`wMassF_sq_le_frame`).
-/

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticDFrame3D

open MeasureTheory Set Metric Real
open scoped ENNReal FourierTransform
open UnboundedMagneticDPlaneGag3D UnboundedMagneticDKernel3D HabermanSliceSobolev3D
open HabermanMixedNorm3D (ev)

local notation "R3" => EuclideanSpace ℝ (Fin 3)

theorem norm_planeV (V : R3 ≃ₗᵢ[ℝ] R3) (w : ℂ) : ‖planeV V w‖ = ‖w‖ := by
  have h0 : ‖V (ev 0)‖ = 1 := by rw [V.norm_map]; simp [ev]
  have h1 : ‖V (ev 1)‖ = 1 := by rw [V.norm_map]; simp [ev]
  have h01 : inner ℝ (V (ev 0)) (V (ev 1)) = 0 := by
    rw [V.inner_map_map]; simp [ev, EuclideanSpace.inner_single_left]
  have hsq : ‖planeV V w‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, planeV, inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_right,
      inner_smul_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, h0, h1, h01, real_inner_comm, h01, Complex.sq_norm,
      Complex.normSq_apply]
    simp
  have := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at this

/-- The pointwise bound on a translate difference. -/
theorem norm_sub_translate_le {B L K Hh : ℝ} (_hB : 0 ≤ B) (hK : 0 ≤ K) (hHh : 0 ≤ Hh)
    {V : R3 ≃ₗᵢ[ℝ] R3} {E a b F : R3 → ℂ}
    (hEK : ∀ x, ‖E x‖ ≤ K) (hEH : ∀ x w, ‖w‖ ≤ 1 → ‖E (x + planeV V w) - E x‖ ≤ Hh * ‖w‖ ^ (1 / 3 : ℝ))
    (haB : ∀ x, ‖a x‖ ≤ B) (hbB : ∀ x, ‖b x‖ ≤ B)
    (haL : ∀ x y, ‖a x - a y‖ ≤ L * ‖x - y‖) (hbL : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖)
    {w : ℂ} (hw : ‖w‖ ≤ 1) (x : R3) :
    ‖E (x + planeV V w) * (a (x + planeV V w) + b (x + planeV V w) * F (x + planeV V w)) -
        E x * (a x + b x * F x)‖ ≤
      (K * L + Hh * B) * ‖w‖ ^ (1 / 3 : ℝ) * (1 + ‖F x‖) +
        K * B * ‖F (x + planeV V w) - F x‖ := by
  set v := planeV V w
  have hv : ‖v‖ = ‖w‖ := norm_planeV V w
  have hw3 : ‖w‖ ≤ ‖w‖ ^ (1 / 3 : ℝ) := by
    rcases eq_or_lt_of_le (norm_nonneg w) with h | h
    · rw [← h, Real.zero_rpow (by norm_num)]
    · exact Real.self_le_rpow_of_le_one (norm_nonneg _) hw (by norm_num)
  have hL : 0 ≤ L := by
    have := haL (ev 0) 0
    by_contra hneg
    push Not at hneg
    have h1 : ‖ev 0 - (0 : R3)‖ = 1 := by simp [ev]
    rw [h1, mul_one] at this
    linarith [norm_nonneg (a (ev 0) - a 0)]
  have e : E (x + v) * (a (x + v) + b (x + v) * F (x + v)) - E x * (a x + b x * F x) =
      E (x + v) * ((a (x + v) - a x) + b (x + v) * (F (x + v) - F x) + (b (x + v) - b x) * F x) +
        (E (x + v) - E x) * (a x + b x * F x) := by ring
  rw [e]
  have hFx := norm_nonneg (F x)
  have hd := norm_nonneg (F (x + v) - F x)
  have ha' : ‖a (x + v) - a x‖ ≤ L * ‖w‖ := by
    have := haL (x + v) x; rwa [add_sub_cancel_left, hv] at this
  have hb' : ‖b (x + v) - b x‖ ≤ L * ‖w‖ := by
    have := hbL (x + v) x; rwa [add_sub_cancel_left, hv] at this
  have h1 : ‖(a (x + v) - a x) + b (x + v) * (F (x + v) - F x) + (b (x + v) - b x) * F x‖ ≤
      L * ‖w‖ * (1 + ‖F x‖) + B * ‖F (x + v) - F x‖ := by
    calc _ ≤ ‖a (x + v) - a x‖ + ‖b (x + v) * (F (x + v) - F x)‖ + ‖(b (x + v) - b x) * F x‖ :=
          norm_add₃_le
      _ ≤ L * ‖w‖ + B * ‖F (x + v) - F x‖ + L * ‖w‖ * ‖F x‖ := by
          rw [norm_mul, norm_mul]
          gcongr
          · exact hbB _
      _ = _ := by ring
  have h2 : ‖a x + b x * F x‖ ≤ B * (1 + ‖F x‖) := by
    calc _ ≤ ‖a x‖ + ‖b x‖ * ‖F x‖ := (norm_add_le _ _).trans (by rw [norm_mul])
      _ ≤ B + B * ‖F x‖ := by gcongr; exacts [haB x, hbB x]
      _ = _ := by ring
  have h3 := hEH x w hw
  have hr : 0 ≤ ‖w‖ ^ (1 / 3 : ℝ) := Real.rpow_nonneg (norm_nonneg _) _
  calc _ ≤ ‖E (x + v)‖ * ‖(a (x + v) - a x) + b (x + v) * (F (x + v) - F x) +
          (b (x + v) - b x) * F x‖ + ‖E (x + v) - E x‖ * ‖a x + b x * F x‖ := by
        refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul]
    _ ≤ K * (L * ‖w‖ * (1 + ‖F x‖) + B * ‖F (x + v) - F x‖) +
          Hh * ‖w‖ ^ (1 / 3 : ℝ) * (B * (1 + ‖F x‖)) := by
        gcongr
        · exact hEK _
    _ ≤ K * (L * ‖w‖ ^ (1 / 3 : ℝ) * (1 + ‖F x‖) + B * ‖F (x + v) - F x‖) +
          Hh * ‖w‖ ^ (1 / 3 : ℝ) * (B * (1 + ‖F x‖)) := by gcongr
    _ = _ := by ring

theorem enorm_sq_le_two (z₁ z₂ : ℂ) : ‖z₁ - z₂‖ₑ ^ 2 ≤ 2 * ‖z₁‖ₑ ^ 2 + 2 * ‖z₂‖ₑ ^ 2 := by
  have hr : ‖z₁ - z₂‖ ^ 2 ≤ 2 * ‖z₁‖ ^ 2 + 2 * ‖z₂‖ ^ 2 := by
    nlinarith [norm_sub_le z₁ z₂, norm_nonneg (z₁ - z₂), norm_nonneg z₁, norm_nonneg z₂,
      sq_nonneg (‖z₁‖ - ‖z₂‖)]
  have e : ∀ z : ℂ, ‖z‖ₑ ^ 2 = ENNReal.ofReal (‖z‖ ^ 2) := fun z => by
    rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
  rw [e, e, e, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal hr

theorem enorm_sq_of_le {z : ℂ} {X Y : ℝ} (_hX : 0 ≤ X) (_hY : 0 ≤ Y) {c₁ c₂ : ℝ}
    (h : ‖z‖ ≤ c₁ * X + c₂ * Y) (_hc₁ : 0 ≤ c₁) (_hc₂ : 0 ≤ c₂) :
    ‖z‖ₑ ^ 2 ≤ ENNReal.ofReal (2 * c₁ ^ 2) * ENNReal.ofReal (X ^ 2) +
      ENNReal.ofReal (2 * c₂ ^ 2) * ENNReal.ofReal (Y ^ 2) := by
  have hr : ‖z‖ ^ 2 ≤ 2 * c₁ ^ 2 * X ^ 2 + 2 * c₂ ^ 2 * Y ^ 2 := by
    have h0 := norm_nonneg z
    nlinarith [sq_nonneg (c₁ * X - c₂ * Y), mul_nonneg hc₁ hX, mul_nonneg hc₂ hY]
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal hr

theorem div_rpow_le_ofReal {w : ℂ} {p q : ℝ} (hq : 0 < q) :
    ENNReal.ofReal (‖w‖ ^ q) / ‖w‖ₑ ^ p ≤ ENNReal.ofReal (‖w‖ ^ (-(p - q))) := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp [Real.zero_rpow hq.ne']
  · have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos hn, ← ENNReal.ofReal_div_of_pos
      (Real.rpow_pos_of_pos hn _)]
    refine le_of_eq (congrArg _ ?_)
    rw [← Real.rpow_sub hn]; ring_nf

theorem inv_rpow_eq_ofReal {w : ℂ} (hw : w ≠ 0) (p : ℝ) :
    (‖w‖ₑ ^ p)⁻¹ = ENNReal.ofReal (‖w‖ ^ (-p)) := by
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos hn, ← ENNReal.ofReal_inv_of_pos
    (Real.rpow_pos_of_pos hn _), Real.rpow_neg hn.le]

/-- **d5b.** The plane mass of `E (a + b F)` in one frame. -/
theorem wMassF_sq_le_frame {σ' : ℝ} (h0 : 0 < σ') (h13 : σ' < 1 / 3) {ρ B L K Hh : ℝ}
    (_hρ : 0 ≤ ρ) (hB : 0 ≤ B) (hL : 0 ≤ L) (hK : 0 ≤ K) (hHh : 0 ≤ Hh) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (V : R3 ≃ₗᵢ[ℝ] R3) (E a b F : R3 → ℂ), Continuous E → Continuous a →
      Continuous b → Continuous F → (∀ x, ‖E x‖ ≤ K) →
      (∀ x w, ‖w‖ ≤ 1 → ‖E (x + planeV V w) - E x‖ ≤ Hh * ‖w‖ ^ (1 / 3 : ℝ)) →
      (∀ x, ρ < ‖x‖ → a x = 0) → (∀ x, ρ < ‖x‖ → b x = 0) →
      (∀ x, ‖a x‖ ≤ B) → (∀ x, ‖b x‖ ≤ B) →
      (∀ x y, ‖a x - a y‖ ≤ L * ‖x - y‖) → (∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖) →
      wMassF V σ' (fun x => E x * (a x + b x * F x)) ^ 2 ≤
        C * (1 + ∫⁻ x in closedBall (0 : R3) (ρ + 1), ‖F x‖ₑ ^ 2) +
        C * ∫⁻ w in ball (0 : ℂ) 1,
          (∫⁻ x in closedBall (0 : R3) (ρ + 1), ‖F (x + planeV V w) - F x‖ₑ ^ 2) /
            ‖w‖ₑ ^ (2 + 2 * σ') := by
  set p : ℝ := 2 + 2 * σ'
  set c₁ := K * L + Hh * B
  set c₂ := K * B
  set α : ℝ≥0∞ := ENNReal.ofReal (2 * (K * B) ^ 2)
  set β : ℝ≥0∞ := ENNReal.ofReal (2 * c₁ ^ 2)
  set γ : ℝ≥0∞ := ENNReal.ofReal (2 * c₂ ^ 2)
  set I₁ := ∫⁻ w in ball (0 : ℂ) 1, ENNReal.ofReal (‖w‖ ^ (-(p - 2 / 3)))
  set I₂ := ∫⁻ w in (ball (0 : ℂ) 1)ᶜ, ENNReal.ofReal (‖w‖ ^ (-p))
  have hI₁ : I₁ ≠ ⊤ := (lintegral_ball_rpow_lt_top (by simp only [p]; linarith)).ne
  have hI₂ : I₂ ≠ ⊤ := (lintegral_compl_ball_rpow_lt_top (by simp only [p]; linarith)).ne
  set Vb := volume (closedBall (0 : R3) (ρ + 1))
  have hVb : Vb ≠ ⊤ := measure_closedBall_lt_top.ne
  set κ := kerC2⁻¹
  have hκ : κ ≠ ⊤ := ENNReal.inv_ne_top.2 kerC2_ne_zero
  set C₀ : ℝ≥0∞ := (α + κ * (2 * β * I₁ + 4 * α * I₂)) * (Vb + 1)
  refine ⟨C₀ + κ * γ, ?_, ?_⟩
  · refine ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top,
      ENNReal.mul_ne_top hκ (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (ENNReal.mul_ne_top
        (by norm_num) ENNReal.ofReal_ne_top) hI₁, ENNReal.mul_ne_top (ENNReal.mul_ne_top
        (by norm_num) ENNReal.ofReal_ne_top) hI₂⟩)⟩) (ENNReal.add_ne_top.2 ⟨hVb, by norm_num⟩),
      ENNReal.mul_ne_top hκ ENNReal.ofReal_ne_top⟩
  intro V E a b F hE ha hb hF hEK hEH has hbs haB hbB haL hbL
  set f : R3 → ℂ := fun x => E x * (a x + b x * F x)
  have hfc : Continuous f := hE.mul (ha.add (hb.mul hF))
  have hfs : ∀ x, ρ < ‖x‖ → f x = 0 := fun x hx => by simp [f, has x hx, hbs x hx]
  have hfcs : HasCompactSupport f :=
    HasCompactSupport.intro (isCompact_closedBall (0 : R3) ρ) fun x hx => hfs x (by
      simpa [mem_closedBall_zero_iff] using hx)
  set A := ∫⁻ x in closedBall (0 : R3) (ρ + 1), ‖F x‖ₑ ^ 2
  set Δ : ℂ → ℝ≥0∞ := fun w =>
    ∫⁻ x in closedBall (0 : R3) (ρ + 1), ‖F (x + planeV V w) - F x‖ₑ ^ 2
  have hFm : Measurable fun x => ‖F x‖ₑ ^ 2 := hF.measurable.eNorm.pow_const 2
  have hball : ∀ x, x ∉ closedBall (0 : R3) (ρ + 1) → ρ + 1 < ‖x‖ := fun x hx => by
    simpa [mem_closedBall_zero_iff] using hx
  -- the `L²` norm of `f`
  have hpt1 : ∀ x, ‖f x‖ₑ ^ 2 ≤ (closedBall (0 : R3) (ρ + 1)).indicator
      (fun x => α * (1 + ‖F x‖ₑ ^ 2)) x := by
    intro x
    by_cases hx : x ∈ closedBall (0 : R3) (ρ + 1)
    · rw [indicator_of_mem hx]
      have h1 : ‖f x‖ ≤ (K * B) * 1 + (K * B) * ‖F x‖ := by
        simp only [f, norm_mul]
        calc ‖E x‖ * ‖a x + b x * F x‖ ≤ K * (B + B * ‖F x‖) := by
              gcongr
              · exact hEK x
              · exact (norm_add_le _ _).trans (by rw [norm_mul]; gcongr; exacts [haB x, hbB x])
          _ = _ := by ring
      have h2 := enorm_sq_of_le zero_le_one (norm_nonneg _) h1 (by positivity) (by positivity)
      refine h2.trans (le_of_eq ?_)
      simp only [α, one_pow, ENNReal.ofReal_one, mul_one]
      rw [mul_add, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
      simp only [mul_one]
    · rw [indicator_of_notMem hx, hfs x (by linarith [hball x hx])]; simp
  have hIf : ∫⁻ x, ‖f x‖ₑ ^ 2 ≤ α * (Vb + A) := by
    refine (lintegral_mono hpt1).trans (le_of_eq ?_)
    rw [lintegral_indicator measurableSet_closedBall, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_add_left measurable_const, setLIntegral_const, one_mul]
  -- the translates
  have hGin : ∀ w : ℂ, ‖w‖ ≤ 1 → ∫⁻ x, ‖f (x + planeV V w) - f x‖ₑ ^ 2 ≤
      2 * β * ENNReal.ofReal (‖w‖ ^ (2 / 3 : ℝ)) * (Vb + A) + γ * Δ w := by
    intro w hw
    have hv : ‖planeV V w‖ = ‖w‖ := norm_planeV V w
    have hpt : ∀ x, ‖f (x + planeV V w) - f x‖ₑ ^ 2 ≤ (closedBall (0 : R3) (ρ + 1)).indicator
        (fun x => 2 * β * ENNReal.ofReal (‖w‖ ^ (2 / 3 : ℝ)) * (1 + ‖F x‖ₑ ^ 2) +
          γ * ‖F (x + planeV V w) - F x‖ₑ ^ 2) x := by
      intro x
      by_cases hx : x ∈ closedBall (0 : R3) (ρ + 1)
      · rw [indicator_of_mem hx]
        have h1 := norm_sub_translate_le hB hK hHh hEK hEH haB hbB haL hbL hw x (F := F)
        have h1' : ‖f (x + planeV V w) - f x‖ ≤ (K * L + Hh * B) * (‖w‖ ^ (1 / 3 : ℝ) *
            (1 + ‖F x‖)) + (K * B) * ‖F (x + planeV V w) - F x‖ := h1.trans (le_of_eq (by ring))
        have hr : 0 ≤ ‖w‖ ^ (1 / 3 : ℝ) * (1 + ‖F x‖) := by positivity
        have h2 := enorm_sq_of_le hr (norm_nonneg (F (x + planeV V w) - F x)) h1'
          (by positivity) (by positivity)
        have hX : ENNReal.ofReal ((‖w‖ ^ (1 / 3 : ℝ) * (1 + ‖F x‖)) ^ 2) ≤
            2 * ENNReal.ofReal (‖w‖ ^ (2 / 3 : ℝ)) * (1 + ‖F x‖ₑ ^ 2) := by
          rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_one,
            ← ENNReal.ofReal_add zero_le_one (by positivity),
            show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have e : (‖w‖ ^ (1 / 3 : ℝ)) ^ 2 = ‖w‖ ^ (2 / 3 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]; norm_num
          rw [mul_pow, e]
          have hw0 : 0 ≤ ‖w‖ ^ (2 / 3 : ℝ) := by positivity
          nlinarith [sq_nonneg (1 - ‖F x‖), norm_nonneg (F x), mul_nonneg hw0
            (sq_nonneg (1 - ‖F x‖))]
        have k1 : ENNReal.ofReal (2 * (K * L + Hh * B) ^ 2) *
            ENNReal.ofReal ((‖w‖ ^ (1 / 3 : ℝ) * (1 + ‖F x‖)) ^ 2) ≤
            2 * β * ENNReal.ofReal (‖w‖ ^ (2 / 3 : ℝ)) * (1 + ‖F x‖ₑ ^ 2) :=
          calc _ ≤ β * (2 * ENNReal.ofReal (‖w‖ ^ (2 / 3 : ℝ)) * (1 + ‖F x‖ₑ ^ 2)) :=
                mul_le_mul_right hX _
            _ = _ := by ring
        have k2 : ENNReal.ofReal (2 * (K * B) ^ 2) *
            ENNReal.ofReal (‖F (x + planeV V w) - F x‖ ^ 2) =
            γ * ‖F (x + planeV V w) - F x‖ₑ ^ 2 := by
          rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
        exact h2.trans (add_le_add k1 k2.le)
      · rw [indicator_of_notMem hx]
        have hx' := hball x hx
        have h1 : ρ < ‖x + planeV V w‖ := by
          have := norm_sub_norm_le x (-planeV V w)
          rw [sub_neg_eq_add, norm_neg, hv] at this
          linarith
        rw [hfs x (by linarith), hfs _ h1]; simp
    refine (lintegral_mono hpt).trans (le_of_eq ?_)
    rw [lintegral_indicator measurableSet_closedBall,
      lintegral_add_left ((hFm.const_add 1).const_mul _)]
    congr 1
    · rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num)
        ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top), lintegral_add_left measurable_const,
        setLIntegral_const, one_mul]
    · exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have hGout : ∀ w : ℂ, ∫⁻ x, ‖f (x + planeV V w) - f x‖ₑ ^ 2 ≤ 4 * (α * (Vb + A)) := by
    intro w
    have htr : ∫⁻ x, ‖f (x + planeV V w)‖ₑ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 :=
      lintegral_add_right_eq_self (fun x => ‖f x‖ₑ ^ 2) (planeV V w)
    have hm : Measurable fun x => 2 * ‖f (x + planeV V w)‖ₑ ^ 2 :=
      ((hfc.comp (continuous_id.add continuous_const)).measurable.eNorm.pow_const 2).const_mul 2
    have hsplit : ∫⁻ x, (2 * ‖f (x + planeV V w)‖ₑ ^ 2 + 2 * ‖f x‖ₑ ^ 2) =
        2 * (∫⁻ x, ‖f (x + planeV V w)‖ₑ ^ 2) + 2 * ∫⁻ x, ‖f x‖ₑ ^ 2 := by
      rw [lintegral_add_left hm, lintegral_const_mul' _ _ (by norm_num),
        lintegral_const_mul' _ _ (by norm_num)]
    have hT : ∫⁻ x, ‖f (x + planeV V w)‖ₑ ^ 2 ≤ α * (Vb + A) := htr.trans_le hIf
    calc ∫⁻ x, ‖f (x + planeV V w) - f x‖ₑ ^ 2
        ≤ ∫⁻ x, (2 * ‖f (x + planeV V w)‖ₑ ^ 2 + 2 * ‖f x‖ₑ ^ 2) :=
          lintegral_mono fun x => enorm_sq_le_two _ _
      _ = 2 * (∫⁻ x, ‖f (x + planeV V w)‖ₑ ^ 2) + 2 * ∫⁻ x, ‖f x‖ₑ ^ 2 := hsplit
      _ ≤ 2 * (α * (Vb + A)) + 2 * (α * (Vb + A)) :=
          add_le_add (mul_le_mul_right hT 2) (mul_le_mul_right hIf 2)
      _ = 4 * (α * (Vb + A)) := by ring
  -- the double integral
  set G : ℂ → ℝ≥0∞ := fun w => ∫⁻ x, ‖f (x + planeV V w) - f x‖ₑ ^ 2
  have hmW : Measurable fun w : ℂ => ENNReal.ofReal (‖w‖ ^ (2 / 3 : ℝ)) / ‖w‖ₑ ^ p :=
    (measurable_norm.pow_const _).ennreal_ofReal.div (measurable_eNorm.pow_const _)
  have hgag : ∫⁻ w : ℂ, G w / ‖w‖ₑ ^ p ≤
      2 * β * (Vb + A) * I₁ + γ * (∫⁻ w in ball (0 : ℂ) 1, Δ w / ‖w‖ₑ ^ p) +
        4 * (α * (Vb + A)) * I₂ := by
    rw [← lintegral_add_compl _ measurableSet_ball]
    have hin : ∫⁻ w in ball (0 : ℂ) 1, G w / ‖w‖ₑ ^ p ≤
        2 * β * (Vb + A) * I₁ + γ * (∫⁻ w in ball (0 : ℂ) 1, Δ w / ‖w‖ₑ ^ p) := by
      calc ∫⁻ w in ball (0 : ℂ) 1, G w / ‖w‖ₑ ^ p
          ≤ ∫⁻ w in ball (0 : ℂ) 1, (2 * β * (Vb + A) *
              (ENNReal.ofReal (‖w‖ ^ (2 / 3 : ℝ)) / ‖w‖ₑ ^ p) + γ * (Δ w / ‖w‖ₑ ^ p)) := by
            refine setLIntegral_mono' measurableSet_ball fun w hw => ?_
            rw [mem_ball_zero_iff] at hw
            calc G w / ‖w‖ₑ ^ p ≤ (2 * β * ENNReal.ofReal (‖w‖ ^ (2 / 3 : ℝ)) * (Vb + A) +
                  γ * Δ w) / ‖w‖ₑ ^ p := by gcongr; exact hGin w hw.le
              _ = _ := by
                  simp only [ENNReal.add_div, div_eq_mul_inv]; ring
        _ = 2 * β * (Vb + A) * (∫⁻ w in ball (0 : ℂ) 1,
              ENNReal.ofReal (‖w‖ ^ (2 / 3 : ℝ)) / ‖w‖ₑ ^ p) +
              γ * (∫⁻ w in ball (0 : ℂ) 1, Δ w / ‖w‖ₑ ^ p) := by
            rw [lintegral_add_left (hmW.const_mul _), lintegral_const_mul _ hmW,
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        _ ≤ _ := by
            refine add_le_add (mul_le_mul_right ?_ _) le_rfl
            refine setLIntegral_mono' measurableSet_ball fun w _ => ?_
            exact div_rpow_le_ofReal (by norm_num)
    have hout : ∫⁻ w in (ball (0 : ℂ) 1)ᶜ, G w / ‖w‖ₑ ^ p ≤ 4 * (α * (Vb + A)) * I₂ := by
      calc ∫⁻ w in (ball (0 : ℂ) 1)ᶜ, G w / ‖w‖ₑ ^ p
          ≤ ∫⁻ w in (ball (0 : ℂ) 1)ᶜ, 4 * (α * (Vb + A)) * ENNReal.ofReal (‖w‖ ^ (-p)) := by
            refine setLIntegral_mono' measurableSet_ball.compl fun w hw => ?_
            have hw0 : w ≠ 0 := by
              rintro rfl; simp at hw
            rw [div_eq_mul_inv, inv_rpow_eq_ofReal hw0]
            gcongr
            exact hGout w
        _ = _ := lintegral_const_mul _ (measurable_norm.pow_const _).ennreal_ofReal
    calc _ ≤ (2 * β * (Vb + A) * I₁ + γ * (∫⁻ w in ball (0 : ℂ) 1, Δ w / ‖w‖ₑ ^ p)) +
          4 * (α * (Vb + A)) * I₂ := add_le_add hin hout
      _ = _ := by ring
  have hW := wMassF_sq_le V h0 (by linarith) hfc hfcs
  simp only [ENNReal.rpow_two] at hW
  have hVA : Vb + A ≤ (Vb + 1) * (1 + A) :=
    calc Vb + A ≤ Vb + A + (Vb * A + 1) := le_self_add
      _ = (Vb + 1) * (1 + A) := by ring
  calc wMassF V σ' f ^ 2 ≤ (∫⁻ x, ‖f x‖ₑ ^ 2) + κ * ∫⁻ w : ℂ, G w / ‖w‖ₑ ^ p := hW
    _ ≤ α * (Vb + A) + κ * (2 * β * (Vb + A) * I₁ + γ * (∫⁻ w in ball (0 : ℂ) 1,
          Δ w / ‖w‖ₑ ^ p) + 4 * (α * (Vb + A)) * I₂) := add_le_add hIf (mul_le_mul_right hgag _)
    _ = (α + κ * (2 * β * I₁ + 4 * α * I₂)) * (Vb + A) +
          κ * γ * ∫⁻ w in ball (0 : ℂ) 1, Δ w / ‖w‖ₑ ^ p := by ring
    _ ≤ (α + κ * (2 * β * I₁ + 4 * α * I₂)) * ((Vb + 1) * (1 + A)) +
          κ * γ * ∫⁻ w in ball (0 : ℂ) 1, Δ w / ‖w‖ₑ ^ p := by gcongr
    _ ≤ (C₀ + κ * γ) * (1 + A) + (C₀ + κ * γ) * ∫⁻ w in ball (0 : ℂ) 1, Δ w / ‖w‖ₑ ^ p := by
        rw [← mul_assoc]
        gcongr
        · exact le_self_add
        · exact le_add_self

end MathlibExt.Analysis.Scattering.UnboundedMagneticDFrame3D
