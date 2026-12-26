/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticQIdentity3D

/-!
# Piece Q3D-1: the Hölder bound for the amplitude magnetic term, and `L³` interpolation

Frozen in `ms9/Q3_SPLIT.md`, section "Piece Q3D-1".

* `norm_integral_magPart_le`: `magPart P₁ P₂ f₁ Df₁ f₂ Df₂` is integrable on `B`, and its integral
  is bounded by Hölder `3, 6, 2` (the `i H·(f₁ Df₂ − f₂ Df₁)` part) and `3, 3, 6, 6`
  (`(A₁² − A₂²) f₁ f₂ = H (A₁ + A₂) f₁ f₂`).
* `eLpNorm_three_le_interp`: `‖f‖₃ ≤ ‖f‖₂^θ ‖f‖_p^{1−θ}` for `p > 3`, `1/3 = θ/2 + (1−θ)/p`, on any
  measure (Hölder for `|f|^{3θ} · |f|^{3(1−θ)}`).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticQIdentity3D

open MeasureTheory Metric
open scoped ENNReal
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJIdentity3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! ### Hölder for two, three and four factors -/

instance holderTriple_6_6_3 : ENNReal.HolderTriple 6 6 3 := by
  have := UnboundedMagneticSolB3D.holderTriple_of_inv (p := 6) (q := 6) (r := 3) (by norm_num)
    (by norm_num) (by norm_num) (by rw [← NNReal.coe_inj]; push_cast; norm_num)
  exact_mod_cast this

instance holderTriple_32_3_1 : ENNReal.HolderTriple (3 / 2) 3 1 := by
  have := UnboundedMagneticSolB3D.holderTriple_of_inv (p := 3 / 2) (q := 3) (r := 1) (by norm_num)
    (by norm_num) (by norm_num) (by rw [← NNReal.coe_inj]; push_cast; norm_num)
  rw [show ((3 / 2 : NNReal) : ℝ≥0∞) = 3 / 2 by
    rw [ENNReal.coe_div (by norm_num)]; norm_num] at this
  exact_mod_cast this

theorem eLpNorm_mul_le_holder {μ : Measure R3} (p q r : ℝ≥0∞) [ENNReal.HolderTriple p q r]
    {a b : R3 → ℂ} (ha : AEStronglyMeasurable a μ) (hb : AEStronglyMeasurable b μ) :
    eLpNorm (fun x => a x * b x) r μ ≤ eLpNorm a p μ * eLpNorm b q μ :=
  eLpNorm_smul_le_mul_eLpNorm (φ := a) (f := b) ha hb

theorem lintegral_eNorm_mul3_le {μ : Measure R3} {a b c : R3 → ℂ}
    (ha : AEStronglyMeasurable a μ) (hb : AEStronglyMeasurable b μ)
    (hc : AEStronglyMeasurable c μ) :
    ∫⁻ x, ‖a x‖ₑ * ‖b x‖ₑ * ‖c x‖ₑ ∂μ ≤ eLpNorm a 3 μ * eLpNorm b 6 μ * eLpNorm c 2 μ := by
  have h1 := eLpNorm_mul_le_holder (μ := μ) 2 2 1 (ha.mul hb) hc
  have h2 := eLpNorm_mul_le_holder (μ := μ) 3 6 2 ha hb
  rw [eLpNorm_one_eq_lintegral_eNorm (f := fun x => (a * b) x * c x) ((ha.mul hb).mul hc)] at h1
  simp only [Pi.mul_apply, eNorm_mul] at h1
  exact h1.trans (mul_le_mul' h2 le_rfl)

theorem lintegral_eNorm_mul4_le {μ : Measure R3} {a b c d : R3 → ℂ}
    (ha : AEStronglyMeasurable a μ) (hb : AEStronglyMeasurable b μ)
    (hc : AEStronglyMeasurable c μ) (hd : AEStronglyMeasurable d μ) :
    ∫⁻ x, ‖a x‖ₑ * ‖b x‖ₑ * (‖c x‖ₑ * ‖d x‖ₑ) ∂μ ≤
      eLpNorm a 3 μ * eLpNorm b 3 μ * (eLpNorm c 6 μ * eLpNorm d 6 μ) := by
  have h1 := eLpNorm_mul_le_holder (μ := μ) (3 / 2) 3 1 (ha.mul hb) (hc.mul hd)
  have h2 := eLpNorm_mul_le_holder (μ := μ) 3 3 (3 / 2) ha hb
  have h3 := eLpNorm_mul_le_holder (μ := μ) 6 6 3 hc hd
  rw [eLpNorm_one_eq_lintegral_eNorm (f := fun x => (a * b) x * (c * d) x)
    ((ha.mul hb).mul (hc.mul hd))] at h1
  simp only [Pi.mul_apply, eNorm_mul] at h1
  exact h1.trans (mul_le_mul' h2 h3)

/-! ### The amplitude magnetic term -/

theorem eNorm_magPart_le (P₁ P₂ : MagPot) (f₁ : R3 → ℂ) (Df₁ : Fin 3 → R3 → ℂ) (f₂ : R3 → ℂ)
    (Df₂ : Fin 3 → R3 → ℂ) (x : R3) :
    ‖magPart P₁ P₂ f₁ Df₁ f₂ Df₂ x‖ₑ ≤
      ∑ j, ((‖potDiff P₁ P₂ j x‖ₑ * ‖f₁ x‖ₑ * ‖Df₂ j x‖ₑ +
          ‖potDiff P₁ P₂ j x‖ₑ * ‖f₂ x‖ₑ * ‖Df₁ j x‖ₑ) +
        ‖potDiff P₁ P₂ j x‖ₑ * ‖(P₁.A j x : ℂ) + P₂.A j x‖ₑ * (‖f₁ x‖ₑ * ‖f₂ x‖ₑ)) := by
  unfold magPart
  refine (eNorm_add_le _ _).trans ?_
  rw [Finset.sum_add_distrib]
  refine add_le_add ((eNorm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_))
    ((eNorm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_))
  · have hI : ‖Complex.I‖ₑ = 1 := by rw [← ofReal_norm, Complex.norm_I, ENNReal.ofReal_one]
    rw [eNorm_mul, eNorm_mul, hI, one_mul]
    calc ‖potDiff P₁ P₂ j x‖ₑ * ‖f₁ x * Df₂ j x - f₂ x * Df₁ j x‖ₑ
        ≤ ‖potDiff P₁ P₂ j x‖ₑ * (‖f₁ x * Df₂ j x‖ₑ + ‖f₂ x * Df₁ j x‖ₑ) :=
          mul_le_mul' le_rfl eNorm_sub_le
      _ = _ := by rw [eNorm_mul, eNorm_mul, mul_add, mul_assoc, mul_assoc]
  · have e : ((P₁.A j x : ℂ) ^ 2 - (P₂.A j x : ℂ) ^ 2) * (f₁ x * f₂ x) =
        potDiff P₁ P₂ j x * ((P₁.A j x : ℂ) + P₂.A j x) * (f₁ x * f₂ x) := by
      unfold potDiff; ring
    rw [e, eNorm_mul, eNorm_mul, eNorm_mul]

theorem norm_integral_magPart_le {P₁ P₂ : MagPot} {f₁ f₂ : R3 → ℂ} {Df₁ Df₂ : Fin 3 → R3 → ℂ}
    (hA₁ : ∀ j, MemLp (fun x => (P₁.A j x : ℂ)) 3 μB)
    (hA₂ : ∀ j, MemLp (fun x => (P₂.A j x : ℂ)) 3 μB)
    (hf₁ : MemLp f₁ 6 μB) (hf₂ : MemLp f₂ 6 μB)
    (hD₁ : ∀ j, MemLp (Df₁ j) 2 μB) (hD₂ : ∀ j, MemLp (Df₂ j) 2 μB) :
    Integrable (magPart P₁ P₂ f₁ Df₁ f₂ Df₂) μB ∧
    ‖∫ x, magPart P₁ P₂ f₁ Df₁ f₂ Df₂ x ∂μB‖ₑ ≤
      ∑ j, eLpNorm (potDiff P₁ P₂ j) 3 μB *
        ((eLpNorm f₁ 6 μB * eLpNorm (Df₂ j) 2 μB + eLpNorm f₂ 6 μB * eLpNorm (Df₁ j) 2 μB) +
          eLpNorm (fun x => (P₁.A j x : ℂ) + P₂.A j x) 3 μB *
            (eLpNorm f₁ 6 μB * eLpNorm f₂ 6 μB)) := by
  have hH : ∀ j, MemLp (potDiff P₁ P₂ j) 3 μB := fun j => (hA₁ j).sub (hA₂ j)
  have hS : ∀ j, MemLp (fun x => (P₁.A j x : ℂ) + P₂.A j x) 3 μB := fun j => (hA₁ j).add (hA₂ j)
  have mH := fun j => (hH j).aestronglyMeasurable
  have mS := fun j => (hS j).aestronglyMeasurable
  have a₁ := fun j => (hA₁ j).aestronglyMeasurable
  have a₂ := fun j => (hA₂ j).aestronglyMeasurable
  have n₁ := fun j => (hD₁ j).aestronglyMeasurable
  have n₂ := fun j => (hD₂ j).aestronglyMeasurable
  have m₁ := hf₁.aestronglyMeasurable
  have m₂ := hf₂.aestronglyMeasurable
  have tH := fun j => (hH j).eLpNorm_ne_top
  have tS := fun j => (hS j).eLpNorm_ne_top
  have u₁ := fun j => (hD₁ j).eLpNorm_ne_top
  have u₂ := fun j => (hD₂ j).eLpNorm_ne_top
  have t₁ := hf₁.eLpNorm_ne_top
  have t₂ := hf₂.eLpNorm_ne_top
  set R := ∑ j, eLpNorm (potDiff P₁ P₂ j) 3 μB *
    ((eLpNorm f₁ 6 μB * eLpNorm (Df₂ j) 2 μB + eLpNorm f₂ 6 μB * eLpNorm (Df₁ j) 2 μB) +
      eLpNorm (fun x => (P₁.A j x : ℂ) + P₂.A j x) 3 μB * (eLpNorm f₁ 6 μB * eLpNorm f₂ 6 μB))
  have hR : R ≠ ⊤ := by
    refine ENNReal.sum_ne_top.2 fun j _ => ENNReal.mul_ne_top (tH j)
      (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top t₁ (u₂ j),
        ENNReal.mul_ne_top t₂ (u₁ j)⟩,
        ENNReal.mul_ne_top (tS j) (ENNReal.mul_ne_top t₁ t₂)⟩)
  have hL : ∫⁻ x, ‖magPart P₁ P₂ f₁ Df₁ f₂ Df₂ x‖ₑ ∂μB ≤ R := by
    refine (lintegral_mono fun x => eNorm_magPart_le P₁ P₂ f₁ Df₁ f₂ Df₂ x).trans ?_
    have m3 : ∀ {a b c : R3 → ℂ}, AEStronglyMeasurable a μB → AEStronglyMeasurable b μB →
        AEStronglyMeasurable c μB → AEMeasurable (fun x => ‖a x‖ₑ * ‖b x‖ₑ * ‖c x‖ₑ) μB :=
      fun ha hb hc => (ha.eNorm.mul hb.eNorm).mul hc.eNorm
    rw [lintegral_finsetSum' (f := fun j x =>
        ‖potDiff P₁ P₂ j x‖ₑ * ‖f₁ x‖ₑ * ‖Df₂ j x‖ₑ + ‖potDiff P₁ P₂ j x‖ₑ * ‖f₂ x‖ₑ * ‖Df₁ j x‖ₑ +
          ‖potDiff P₁ P₂ j x‖ₑ * ‖(P₁.A j x : ℂ) + P₂.A j x‖ₑ * (‖f₁ x‖ₑ * ‖f₂ x‖ₑ)) _
      fun j _ => ((m3 (mH j) m₁ (n₂ j)).add (m3 (mH j) m₂ (n₁ j))).add
        (((mH j).eNorm.mul (mS j).eNorm).mul (m₁.eNorm.mul m₂.eNorm))]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [lintegral_add_left' (f := fun x =>
        ‖potDiff P₁ P₂ j x‖ₑ * ‖f₁ x‖ₑ * ‖Df₂ j x‖ₑ + ‖potDiff P₁ P₂ j x‖ₑ * ‖f₂ x‖ₑ * ‖Df₁ j x‖ₑ)
        ((m3 (mH j) m₁ (n₂ j)).add (m3 (mH j) m₂ (n₁ j))),
      lintegral_add_left' (f := fun x => ‖potDiff P₁ P₂ j x‖ₑ * ‖f₁ x‖ₑ * ‖Df₂ j x‖ₑ)
        (m3 (mH j) m₁ (n₂ j)),
      mul_add, mul_add]
    refine add_le_add (add_le_add ?_ ?_) ?_
    · exact (lintegral_eNorm_mul3_le (mH j) m₁ (n₂ j)).trans_eq (by ring)
    · exact (lintegral_eNorm_mul3_le (mH j) m₂ (n₁ j)).trans_eq (by ring)
    · exact (lintegral_eNorm_mul4_le (mH j) (mS j) m₁ m₂).trans_eq (by ring)
  have hm : AEStronglyMeasurable (magPart P₁ P₂ f₁ Df₁ f₂ Df₂) μB := by
    have e : magPart P₁ P₂ f₁ Df₁ f₂ Df₂ = fun x =>
        (∑ j, Complex.I * potDiff P₁ P₂ j x * (f₁ x * Df₂ j x - f₂ x * Df₁ j x)) +
          ∑ j, ((P₁.A j x : ℂ) ^ 2 - (P₂.A j x : ℂ) ^ 2) * (f₁ x * f₂ x) := rfl
    rw [e]
    refine (Finset.aestronglyMeasurable_fun_sum _ fun j _ => ?_).add
      (Finset.aestronglyMeasurable_fun_sum _ fun j _ => ?_)
    · exact (aestronglyMeasurable_const.mul (mH j)).mul
        ((m₁.mul (n₂ j)).sub (m₂.mul (n₁ j)))
    · exact (((a₁ j).pow 2).sub ((a₂ j).pow 2)).mul (m₁.mul m₂)
  refine ⟨⟨hm, (hL.trans_lt (lt_top_iff_ne_top.2 hR))⟩, ?_⟩
  exact (eNorm_integral_le_lintegral_eNorm _).trans hL

/-! ### `L³` from `L²` and `Lᵖ` -/

/-- L³ from L² and Lᵖ, p > 3, on any measure: 1/3 = θ/2 + (1−θ)/p. -/
theorem eLpNorm_three_le_interp {μ : Measure R3} {f : R3 → ℂ} (hf : AEStronglyMeasurable f μ)
    {p θ : ℝ} (hp : 3 < p) (hθ : θ = (1 / 3 - 1 / p) / (1 / 2 - 1 / p)) :
    eLpNorm f 3 μ ≤ eLpNorm f 2 μ ^ θ * eLpNorm f (ENNReal.ofReal p) μ ^ (1 - θ) := by
  have hp0 : 0 < p := by linarith
  have hd : 0 < 1 / 2 - 1 / p := by
    rw [sub_pos]; exact one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  have hn : 0 < 1 / 3 - 1 / p := by
    rw [sub_pos]; exact one_div_lt_one_div_of_lt (by norm_num) hp
  have hθ0 : 0 < θ := by rw [hθ]; positivity
  have hθ1 : θ < 1 := by rw [hθ, div_lt_one hd]; linarith
  have hp2 : 0 < p - 2 := by linarith
  have hθ' : θ = 2 * (p - 3) / (3 * (p - 2)) := by
    rw [hθ]; field_simp
  have hθ23 : θ < 2 / 3 := by
    rw [hθ', div_lt_iff₀ (by positivity)]; linarith
  have key : θ / 2 + (1 - θ) / p = 1 / 3 := by
    rw [hθ']; field_simp; ring
  set a : ℝ := 2 / (3 * θ) with ha
  set b : ℝ := p / (3 * (1 - θ)) with hb
  have h1θ : 0 < 1 - θ := by linarith
  have hab : a.HolderConjugate b := by
    rw [Real.holderConjugate_iff]
    refine ⟨?_, ?_⟩
    · rw [ha, lt_div_iff₀ (by positivity)]; linarith
    · rw [ha, hb, inv_div, inv_div]
      have : 3 * θ / 2 + 3 * (1 - θ) / p = 3 * (θ / 2 + (1 - θ) / p) := by ring
      rw [this, key]; norm_num
  set F : R3 → ℝ≥0∞ := fun x => ‖f x‖ₑ ^ (3 * θ)
  set G : R3 → ℝ≥0∞ := fun x => ‖f x‖ₑ ^ (3 * (1 - θ))
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hab (hf.eNorm.pow_const _) (hf.eNorm.pow_const _)
    (f := F) (g := G)
  have eFG : ∀ x, (F * G) x = ‖f x‖ₑ ^ (3 : ℝ) := fun x => by
    simp only [Pi.mul_apply, F, G]
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity)]
    congr 1; ring
  have eF : ∀ x, F x ^ a = ‖f x‖ₑ ^ (2 : ℝ) := fun x => by
    simp only [F]; rw [← ENNReal.rpow_mul]; congr 1; rw [ha]; field_simp
  have eG : ∀ x, G x ^ b = ‖f x‖ₑ ^ p := fun x => by
    simp only [G]; rw [← ENNReal.rpow_mul]; congr 1; rw [hb]; field_simp
  simp only [eFG, eF, eG] at hH
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hf,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hf,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hp0) ENNReal.ofReal_ne_top hf,
    ENNReal.toReal_ofReal hp0.le]
  simp only [ENNReal.toReal_ofNat]
  calc (∫⁻ x, ‖f x‖ₑ ^ (3 : ℝ) ∂μ) ^ (1 / (3 : ℝ))
      ≤ ((∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / a) * (∫⁻ x, ‖f x‖ₑ ^ p ∂μ) ^ (1 / b)) ^
          (1 / (3 : ℝ)) := ENNReal.rpow_le_rpow hH (by norm_num)
    _ = ((∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ))) ^ θ *
          ((∫⁻ x, ‖f x‖ₑ ^ p ∂μ) ^ (1 / p)) ^ (1 - θ) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
        congr 2
        · rw [ha]; field_simp
        · rw [hb]; field_simp

end MathlibExt.Analysis.Scattering.UnboundedMagneticQIdentity3D
