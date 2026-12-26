/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticPhaseGs3D
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.RingTheory.Complex

/-!
# The Cauchy phase is `1/3`-Hölder along its own plane (lemma d3 of piece (d))

For `ζ₀` unit (`IsUnitCR`), `g` continuous and vanishing off the unit ball, and `B < ∞` bounding the
`L³(ℂ)` norm of every slice `w ↦ g(x - P w)` (`P = planeMap ζ₀`),

  `‖Φ(x + P η) - Φ(x)‖ ≤ K · B · |η|^{1/3}`,   `Φ = cauchyPhase ζ₀ g`  (`cauchyPhase_holder_plane`).

Proof: `Φ(x + Pη) - Φ(x) = (2π)⁻¹ ∫ g(x - P u) ((u + η)⁻¹ - u⁻¹) du` (shift `w = u + η`); Hölder
`L³ × L^{3/2}` on `ℂ`; `‖(· + η)⁻¹ - (·)⁻¹‖_{3/2}^{3/2} = |η|^{1/2} I` with
`I = ∫ |(v + 1)⁻¹ - v⁻¹|^{3/2} dv` (the linear change of variables `u = η v`, Jacobian `|η|²`); and
`I < ∞` from `|(v+1)⁻¹ - v⁻¹| = 1/(|v||v+1|)`, which is `≤ 2/|v|` near `0`, `≤ 2/|v+1|` near `-1`
and `≤ 36 (1 + |v|)⁻²` elsewhere (`kerI_lt_top`).

`D3HolderStmt` is the frozen statement of `a2/d5c/D3_HOLDER_FREEZE.lean` (sha 550b0051) with the
hypothesis `B ≠ ⊤` added (`D3_HOLDER_FREEZE_v2.lean`): without it the frozen statement is false,
since `B = ⊤` makes the slice hypothesis empty and `B.toReal = 0`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticPhaseHolderPlane3D

open MeasureTheory Set Metric
open scoped ENNReal
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPhase3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- The kernel difference `(v + η)⁻¹ - v⁻¹`. -/
def kerD (η v : ℂ) : ℂ := (v + η)⁻¹ - v⁻¹

theorem measurable_kerD (η : ℂ) : Measurable (kerD η) :=
  ((measurable_id.add_const η).inv).sub measurable_inv

/-- `I = ∫ |(v + 1)⁻¹ - v⁻¹|^{3/2} dv`. -/
def kerI : ℝ≥0∞ := ∫⁻ v : ℂ, ‖kerD 1 v‖ₑ ^ (3 / 2 : ℝ)

theorem norm_kerD_one {v : ℂ} (h0 : v ≠ 0) (h1 : v + 1 ≠ 0) :
    ‖kerD 1 v‖ = (‖v‖ * ‖v + 1‖)⁻¹ := by
  have e : kerD 1 v = -(v * (v + 1))⁻¹ := by
    unfold kerD
    field_simp
    ring
  rw [e, norm_neg, norm_inv, norm_mul]

/-- `(2/|v|)^{3/2}` on the disc of radius `1/2`. -/
def bT (v : ℂ) : ℝ := (closedBall (0 : ℂ) (1 / 2)).indicator (fun v => (2 * ‖v‖⁻¹) ^ (3 / 2 : ℝ)) v

/-- The majorant of `|(v+1)⁻¹ - v⁻¹|^{3/2}`. -/
def bnd (v : ℂ) : ℝ := bT v + bT (v + 1) + (36 : ℝ) ^ (3 / 2 : ℝ) * (1 + ‖v‖) ^ (-(3 : ℝ))

theorem bT_nonneg (v : ℂ) : 0 ≤ bT v :=
  indicator_nonneg (fun _ _ => by positivity) v

theorem rpow_aux {y : ℝ} (hy : 0 < y) :
    (36 * (y ^ 2)⁻¹) ^ (3 / 2 : ℝ) = (36 : ℝ) ^ (3 / 2 : ℝ) * y ^ (-(3 : ℝ)) := by
  rw [Real.mul_rpow (by norm_num) (by positivity)]
  congr 1
  rw [← Real.rpow_two, ← Real.rpow_neg hy.le, ← Real.rpow_mul hy.le]
  norm_num

theorem rpow_kerD_le {v : ℂ} (h0 : v ≠ 0) (h1 : v + 1 ≠ 0) :
    ‖kerD 1 v‖ ^ (3 / 2 : ℝ) ≤ bnd v := by
  rw [norm_kerD_one h0 h1]
  have ha : 0 < ‖v‖ := norm_pos_iff.2 h0
  have hb : 0 < ‖v + 1‖ := norm_pos_iff.2 h1
  have hab1 : 1 ≤ ‖v‖ + ‖v + 1‖ := by
    have := norm_sub_le (v + 1) v
    simp only [add_sub_cancel_left, norm_one] at this
    linarith
  have hab2 : ‖v‖ ≤ ‖v + 1‖ + 1 := by
    have := norm_sub_le (v + 1) 1
    simp only [add_sub_cancel_right, norm_one] at this
    linarith
  have t1 := bT_nonneg v
  have t2 := bT_nonneg (v + 1)
  have t3 : 0 ≤ (36 : ℝ) ^ (3 / 2 : ℝ) * (1 + ‖v‖) ^ (-(3 : ℝ)) := by positivity
  unfold bnd
  by_cases c1 : ‖v‖ ≤ 1 / 2
  · have hk : (‖v‖ * ‖v + 1‖)⁻¹ ≤ 2 * ‖v‖⁻¹ := by
      rw [mul_inv]
      have : ‖v + 1‖⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ hb (by norm_num)]; linarith
      nlinarith [inv_pos.2 ha]
    have : (‖v‖ * ‖v + 1‖)⁻¹ ^ (3 / 2 : ℝ) ≤ bT v := by
      rw [bT, indicator_of_mem (mem_closedBall_zero_iff.2 c1)]
      exact Real.rpow_le_rpow (by positivity) hk (by norm_num)
    linarith
  by_cases c2 : ‖v + 1‖ ≤ 1 / 2
  · have hk : (‖v‖ * ‖v + 1‖)⁻¹ ≤ 2 * ‖v + 1‖⁻¹ := by
      rw [mul_inv]
      have : ‖v‖⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ ha (by norm_num)]; linarith
      nlinarith [inv_pos.2 hb]
    have : (‖v‖ * ‖v + 1‖)⁻¹ ^ (3 / 2 : ℝ) ≤ bT (v + 1) := by
      rw [bT, indicator_of_mem (mem_closedBall_zero_iff.2 c2)]
      exact Real.rpow_le_rpow (by positivity) hk (by norm_num)
    linarith
  push Not at c1 c2
  have hk : (‖v‖ * ‖v + 1‖)⁻¹ ≤ 36 * ((1 + ‖v‖) ^ 2)⁻¹ := by
    rw [inv_le_comm₀ (by positivity) (by positivity), mul_inv, inv_inv]
    by_cases c3 : 2 ≤ ‖v‖
    · nlinarith
    · push Not at c3
      nlinarith
  have : (‖v‖ * ‖v + 1‖)⁻¹ ^ (3 / 2 : ℝ) ≤
      (36 : ℝ) ^ (3 / 2 : ℝ) * (1 + ‖v‖) ^ (-(3 : ℝ)) := by
    rw [← rpow_aux (by positivity : (0 : ℝ) < 1 + ‖v‖)]
    exact Real.rpow_le_rpow (by positivity) hk (by norm_num)
  linarith

theorem integrable_bT : Integrable bT volume := by
  have h := integrableOn_ball_of_norm_le_rpow (μ := (volume : Measure ℂ)) (F := ℝ)
    (f := fun v : ℂ => (2 * ‖v‖⁻¹) ^ (3 / 2 : ℝ)) (C := (2 : ℝ) ^ (3 / 2 : ℝ)) (α := 3 / 2) (r := 1)
    (by rw [Complex.finrank_real_complex]; norm_num)
    (by rw [Complex.finrank_real_complex]; norm_num)
    (Filter.Eventually.of_forall fun v => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity),
        Real.mul_rpow (by norm_num) (by positivity), Real.inv_rpow (norm_nonneg _),
        Real.rpow_neg (norm_nonneg _)])
    (by fun_prop)
  exact (h.mono_set (closedBall_subset_ball (by norm_num))).integrable_indicator
    measurableSet_closedBall

theorem integrable_bnd : Integrable bnd volume := by
  have h3 : Integrable (fun v : ℂ => (1 + ‖v‖) ^ (-(3 : ℝ))) volume :=
    integrable_one_add_norm (by rw [Complex.finrank_real_complex]; norm_num)
  exact (integrable_bT.add (integrable_bT.comp_add_right 1)).add (h3.const_mul _)

theorem kerI_lt_top : kerI < ∞ := by
  refine lt_of_le_of_lt ?_ integrable_bnd.lintegral_lt_top
  refine lintegral_mono_ae ?_
  filter_upwards [Measure.ae_ne volume (0 : ℂ), Measure.ae_ne volume (-1 : ℂ)] with v h0 h1
  have h1' : v + 1 ≠ 0 := fun h => h1 (eq_neg_of_add_eq_zero_left h)
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (rpow_kerD_le h0 h1')

theorem kerD_mul {η : ℂ} (v : ℂ) : kerD η (η * v) = η⁻¹ * kerD 1 v := by
  unfold kerD
  rw [show η * v + η = η * (v + 1) by ring, mul_inv, mul_inv, mul_sub]

/-- **Scaling**: `∫ |(u + η)⁻¹ - u⁻¹|^{3/2} du = |η|^{1/2} I`. -/
theorem lintegral_kerD {η : ℂ} (hη : η ≠ 0) :
    ∫⁻ u : ℂ, ‖kerD η u‖ₑ ^ (3 / 2 : ℝ) = ENNReal.ofReal (‖η‖ ^ (1 / 2 : ℝ)) * kerI := by
  set r := ‖η‖ with hr_def
  have hr : 0 < r := norm_pos_iff.2 hη
  set L : ℂ →ₗ[ℝ] ℂ := Algebra.lmul ℝ ℂ η with hL
  have hdet : LinearMap.det L = r ^ 2 := by
    rw [hL, ← Algebra.norm_apply, Algebra.norm_complex_apply, Complex.normSq_eq_norm_sq]
  have hdet0 : LinearMap.det L ≠ 0 := by rw [hdet]; positivity
  have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure ℂ) hdet0
  have hLm : Measurable L := L.continuous_of_finiteDimensional.measurable
  have hFm : Measurable fun u : ℂ => ‖kerD η u‖ₑ ^ (3 / 2 : ℝ) :=
    ((measurable_kerD η).eNorm).pow_const _
  have key : ENNReal.ofReal ((r ^ 2)⁻¹) * ∫⁻ u : ℂ, ‖kerD η u‖ₑ ^ (3 / 2 : ℝ) =
      ENNReal.ofReal ((r⁻¹) ^ (3 / 2 : ℝ)) * kerI := by
    have e1 := lintegral_map (μ := volume) hFm hLm
    rw [hmap, lintegral_smul_measure, hdet, abs_of_nonneg (by positivity), smul_eq_mul] at e1
    rw [e1, kerI, ← lintegral_const_mul _ ((measurable_kerD 1).eNorm.pow_const _)]
    refine lintegral_congr fun v => ?_
    have : L v = η * v := rfl
    rw [this, kerD_mul, eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), eNorm_inv hη,
      ← ofReal_norm, ← hr_def, ← ENNReal.ofReal_inv_of_pos hr,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
  have h1 : ENNReal.ofReal (r ^ 2) * ENNReal.ofReal ((r ^ 2)⁻¹) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one]
  calc ∫⁻ u : ℂ, ‖kerD η u‖ₑ ^ (3 / 2 : ℝ)
      = ENNReal.ofReal (r ^ 2) * (ENNReal.ofReal ((r ^ 2)⁻¹) *
          ∫⁻ u : ℂ, ‖kerD η u‖ₑ ^ (3 / 2 : ℝ)) := by rw [← mul_assoc, h1, one_mul]
    _ = ENNReal.ofReal (r ^ 2 * (r⁻¹) ^ (3 / 2 : ℝ)) * kerI := by
        rw [key, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    _ = ENNReal.ofReal (r ^ (1 / 2 : ℝ)) * kerI := by
        congr 2
        rw [Real.inv_rpow hr.le, ← Real.rpow_neg hr.le, ← Real.rpow_two, ← Real.rpow_add hr]
        norm_num

/-- The frozen statement d3 (v2: `B ≠ ⊤` added). -/
def D3HolderStmt : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ (ζ0 : Fin 3 → ℂ), IsUnitCR ζ0 → ∀ g : R3 → ℂ, Continuous g →
    (∀ y, 1 < ‖y‖ → g y = 0) → ∀ B : ℝ≥0∞, B ≠ ⊤ →
    (∀ x, eLpNorm (fun w : ℂ => g (x - planeMap ζ0 w)) 3 volume ≤ B) →
    ∀ (x : R3) (η : ℂ),
      ‖cauchyPhase ζ0 g (x + planeMap ζ0 η) - cauchyPhase ζ0 g x‖ ≤ K * B.toReal * ‖η‖ ^ (1 / 3 : ℝ)

theorem planeMap_add (ζ0 : Fin 3 → ℂ) (u η : ℂ) :
    planeMap ζ0 (u + η) = planeMap ζ0 u + planeMap ζ0 η := by
  simp only [planeMap, map_add]

/-- The shift identity `Φ(x + Pη) - Φ(x) = (2π)⁻¹ ∫ g(x - P u) ((u + η)⁻¹ - u⁻¹) du`. -/
theorem cauchyPhase_shift_sub {ζ0 : Fin 3 → ℂ} (hζ : IsUnitCR ζ0) {g : R3 → ℂ}
    (hg : Continuous g) (hg0 : ∀ y, 1 < ‖y‖ → g y = 0) (x : R3) (η : ℂ) :
    cauchyPhase ζ0 g (x + planeMap ζ0 η) - cauchyPhase ζ0 g x =
      (2 * Real.pi)⁻¹ * ∫ u : ℂ, g (x - planeMap ζ0 u) * kerD η u := by
  have hcs : HasCompactSupport g := HasCompactSupport.intro (isCompact_closedBall (0 : R3) 1)
    fun y hy => hg0 y (by simpa using hy)
  obtain ⟨M, hM⟩ := hg.bounded_above_of_compact_support hcs
  have hA : Integrable (fun u : ℂ => g (x - planeMap ζ0 u) / (u + η)) volume := by
    have h := (integrable_kernel hζ hg hg0 hM (x + planeMap ζ0 η)).comp_add_right η
    refine h.congr (Filter.Eventually.of_forall fun u => ?_)
    simp only [planeMap_add, div_eq_inv_mul]
    congr 2
    abel
  have hB : Integrable (fun u : ℂ => g (x - planeMap ζ0 u) / u) volume := by
    refine (integrable_kernel hζ hg hg0 hM x).congr (Filter.Eventually.of_forall fun u => ?_)
    simp only [div_eq_inv_mul]
  have hshift : ∫ w : ℂ, g (x + planeMap ζ0 η - planeMap ζ0 w) / w =
      ∫ u : ℂ, g (x - planeMap ζ0 u) / (u + η) := by
    rw [← integral_add_right_eq_self (fun w : ℂ => g (x + planeMap ζ0 η - planeMap ζ0 w) / w) η]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    simp only [planeMap_add]
    congr 2
    abel
  unfold cauchyPhase
  rw [hshift, ← mul_sub, ← integral_sub hA hB]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  simp only [kerD, div_eq_mul_inv]
  ring

/-- **d3.** The Cauchy phase is `1/3`-Hölder along its own plane, with constant `K · B`. -/
theorem cauchyPhase_holder_plane : D3HolderStmt := by
  set K : ℝ := (2 * Real.pi)⁻¹ * (kerI ^ (1 / (3 / 2 : ℝ))).toReal
  refine ⟨K, by positivity, fun ζ0 hζ g hg hg0 B hB hsl x η => ?_⟩
  rcases eq_or_ne η 0 with rfl | hη
  · simp [planeMap]
  rw [cauchyPhase_shift_sub hζ hg hg0 x η]
  set f : ℂ → ℂ := fun u => g (x - planeMap ζ0 u)
  have hfm : Measurable f := (hg.comp (continuous_const.sub (planeL ζ0).continuous)).measurable
  have hconj : (3 / 2 : ℝ).HolderConjugate 3 := by
    rw [Real.holderConjugate_iff]; norm_num
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj
    (measurable_kerD η).eNorm.aemeasurable hfm.eNorm.aemeasurable
  have hf3 : (∫⁻ u, ‖f u‖ₑ ^ (3 : ℝ)) ^ (1 / (3 : ℝ)) ≤ B := by
    have := hsl x
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      hfm.aestronglyMeasurable] at this
    simpa using this
  have hI : kerI ^ (1 / (3 / 2 : ℝ)) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) kerI_lt_top.ne
  have hscale : (∫⁻ u : ℂ, ‖kerD η u‖ₑ ^ (3 / 2 : ℝ)) ^ (1 / (3 / 2 : ℝ)) =
      ENNReal.ofReal (‖η‖ ^ (1 / 3 : ℝ)) * kerI ^ (1 / (3 / 2 : ℝ)) := by
    rw [lintegral_kerD hη, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.rpow_mul (norm_nonneg _)]
    norm_num
  have he : ‖(((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ∫ u : ℂ, f u * kerD η u‖ₑ ≤
      ENNReal.ofReal ((2 * Real.pi)⁻¹) *
        (ENNReal.ofReal (‖η‖ ^ (1 / 3 : ℝ)) * kerI ^ (1 / (3 / 2 : ℝ)) * B) := by
    rw [eNorm_mul]
    gcongr
    · rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    · calc ‖∫ u : ℂ, f u * kerD η u‖ₑ
          ≤ ∫⁻ u, ‖f u * kerD η u‖ₑ := eNorm_integral_le_lintegral_eNorm _
        _ = ∫⁻ u, ((fun u => ‖kerD η u‖ₑ) * fun u => ‖f u‖ₑ) u :=
            lintegral_congr fun u => by rw [eNorm_mul, mul_comm]; rfl
        _ ≤ _ := hH
        _ ≤ _ := by rw [hscale]; gcongr
  have hfin : ENNReal.ofReal ((2 * Real.pi)⁻¹) *
      (ENNReal.ofReal (‖η‖ ^ (1 / 3 : ℝ)) * kerI ^ (1 / (3 / 2 : ℝ)) * B) =
      ENNReal.ofReal (K * B.toReal * ‖η‖ ^ (1 / 3 : ℝ)) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hI, ENNReal.ofReal_toReal hB]
    ring
  rw [hfin, ← ofReal_norm] at he
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 he

end MathlibExt.Analysis.Scattering.UnboundedMagneticPhaseHolderPlane3D
