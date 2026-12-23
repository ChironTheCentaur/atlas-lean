/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HabermanThm53Assembly3D
public import MathlibExt.Analysis.Scattering.HabermanLemma33Strichartz3D
public import MathlibExt.Analysis.Scattering.FourierPlancherelL1L2
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Haberman (21): the potential part of Theorem 5.3 (AH81, Q2 + Q5)

Haberman (arXiv:1410.2201), proof of Theorem 5.3, estimate (21), for the potential
`q_a = -∇·a + |a|²` with `a ∈ L³` of compact support, in the form needed by `HabThm53`:
a majorant `P τ U` of `habPotRatio τ (F.map (rotU U)) a`, measurable in `U`, whose dyadic
`τ, U`-average tends to `0`.

Route (Haberman's, with one substitution). Approximate `a` by a smooth compactly supported `a'`
(`exist_eLpNorm_sub_le` + a cutoff), `g = a - a'`. Then
`⟨q_a, u⟩ = ⟨q_{a'}, u⟩ + ∫ (|a|² - |a'|²) u - ∫ Du(g)`:
* `⟨q_{a'}, u⟩ = ∫ conj Φ · û` with `Φ ∈ L²`, so its square is `≤ τ⁻¹ ‖Φ‖₂² ‖u‖²_{X^{1/2}}`;
* `∫ Du(g)` is `∑ⱼ ∫ conj Ψⱼ · û`, `|Ψⱼ(ξ)| ≤ |2πξ| |ĝⱼ(ξ)|`, so its square is bounded by
  `‖u‖²_{X^{1/2}}` times `‖Ψⱼ‖²_{Ẋ^{-1/2}}`, whose `τ,U`-average is `≤ C ‖gⱼ‖₂²` by Lemma 5.2;
* `∫ (|a|² - |a'|²) u` is bounded by Hölder `(2,3,6)` and `‖u‖₆ ≲ ‖u‖_{X^{1/2}}` (`habLemma33_13`),
  instead of Haberman's Sobolev embedding `L^{3/2} ⊂ H^{-1/2}` (not in Mathlib).
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D

open MeasureTheory Set Real FourierTransform Filter Topology
open MathlibExt.Analysis.Scattering.HabermanW13Calderon3D
open scoped ENNReal ComplexInnerProductSpace SchwartzMap ContDiff

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! ## Section 1: Fourier pairings for real `L¹ ∩ L²` functions against Schwartz functions -/

section Pairing

/-- `Du(b) = ∑ⱼ bⱼ ∂ⱼu`. -/
theorem fderiv_apply_eq_sum (u : 𝓢(R3, ℂ)) (x b : R3) :
    fderiv ℝ u x b = ∑ j, ((b j : ℝ) : ℂ) * fderiv ℝ u x (EuclideanSpace.single j 1) := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr b]
  simp [map_sum, Complex.real_smul]

/-- `𝓕(∂ₘu)(ξ) = 2πi ⟨ξ, m⟩ û(ξ)`. -/
theorem fourier_fderiv_schwartz (u : 𝓢(R3, ℂ)) (m ξ : R3) :
    𝓕 (fun x => fderiv ℝ u x m) ξ =
      (2 * π * Complex.I) * (inner ℝ ξ m : ℝ) * (𝓕 u : 𝓢(R3, ℂ)) ξ := by
  have : (inner ℝ · m : R3 → ℝ).HasTemperateGrowth := ((innerSL ℝ).flip m).hasTemperateGrowth
  have h := congrArg (fun f : 𝓢(R3, ℂ) => f ξ) (SchwartzMap.fourier_lineDerivOp_eq u m)
  simp only [smul_apply, SchwartzMap.smulLeftCLM_apply_apply this, smul_eq_mul,
    Complex.real_smul] at h
  rw [← mul_assoc] at h
  exact h

/-- Pairing of a real `L¹ ∩ L²` function with a Schwartz function on the Fourier side. -/
theorem integral_ofReal_mul_eq {r : R3 → ℝ} (hr1 : Integrable r) (hr2 : MemLp r 2)
    (w : 𝓢(R3, ℂ)) :
    ∫ x, (r x : ℂ) * w x =
      ∫ ξ, starRingEnd ℂ (𝓕 (fun x => (r x : ℂ)) ξ) * (𝓕 w : 𝓢(R3, ℂ)) ξ := by
  have h1 : Integrable (fun x => (r x : ℂ)) := hr1.ofReal
  have h2 : MemLp (fun x => (r x : ℂ)) 2 := hr2.ofReal
  have e : ∀ ξ, (𝓕 w : 𝓢(R3, ℂ)) ξ = 𝓕 (⇑w) ξ := fun ξ => rfl
  simp_rw [e]
  rw [FourierPlancherelL1L2.integral_conj_mul_fourier_eq h1 h2 w.integrable (w.memLp 2)]
  simp

/-- Pairing of a real `L¹ ∩ L²` function with `∂ₘu` on the Fourier side. -/
theorem integral_ofReal_mul_fderiv_eq {r : R3 → ℝ} (hr1 : Integrable r) (hr2 : MemLp r 2)
    (u : 𝓢(R3, ℂ)) (m : R3) :
    ∫ x, (r x : ℂ) * fderiv ℝ u x m =
      ∫ ξ, starRingEnd ℂ (starRingEnd ℂ ((2 * π * Complex.I) * (inner ℝ ξ m : ℝ)) *
        𝓕 (fun x => (r x : ℂ)) ξ) * (𝓕 u : 𝓢(R3, ℂ)) ξ := by
  have h := integral_ofReal_mul_eq hr1 hr2 (LineDeriv.lineDerivOp m u)
  simp only [SchwartzMap.lineDerivOp_apply_eq_fderiv] at h
  rw [h]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  have e2 : (𝓕 (LineDeriv.lineDerivOp m u) : 𝓢(R3, ℂ)) ξ =
      (2 * π * Complex.I) * (inner ℝ ξ m : ℝ) * (𝓕 u : 𝓢(R3, ℂ)) ξ :=
    fourier_fderiv_schwartz u m ξ
  simp only []
  rw [e2, map_mul, Complex.conj_conj]
  ring

/-- Hölder in the `X^{∓1/2}_ζ` pair: `|∫ conj G · û|² ≤ ‖G‖²_{X^{-1/2}} ‖u‖²_{X^{1/2}}`. -/
theorem enorm_integral_conj_mul_sq_le {τ : ℝ} (hτ : 0 < τ) (F : HabFrame) {G : R3 → ℂ}
    (hG : AEMeasurable G) (u : 𝓢(R3, ℂ)) :
    ‖∫ ξ, starRingEnd ℂ (G ξ) * (𝓕 u : 𝓢(R3, ℂ)) ξ‖ₑ ^ 2 ≤
      habXHat τ F (-(1 / 2)) G * habX τ F (1 / 2) u := by
  set w : R3 → ℝ≥0∞ := fun ξ ↦ ‖habSym τ F (freq ξ)‖ₑ + ENNReal.ofReal τ with hw_def
  have hmeas_sym : Measurable fun ξ : R3 ↦ habSym τ F (freq ξ) := by
    unfold habSym freq; fun_prop
  have hw : Measurable w := hmeas_sym.eNorm.add measurable_const
  have hw0 : ∀ ξ, w ξ ≠ 0 := fun ξ h ↦ by
    have : ENNReal.ofReal τ = 0 := (add_eq_zero.1 h).2
    simp only [ENNReal.ofReal_eq_zero] at this
    linarith
  have hwt : ∀ ξ, w ξ ≠ ⊤ := fun ξ ↦ ENNReal.add_ne_top.2 ⟨eNorm_ne_top, ENNReal.ofReal_ne_top⟩
  set v : R3 → ℂ := fun ξ ↦ (𝓕 u : 𝓢(R3, ℂ)) ξ
  have hv : AEMeasurable v := (𝓕 u : 𝓢(R3, ℂ)).continuous.aemeasurable
  have hpt : ∀ ξ, ‖G ξ‖ₑ * ‖v ξ‖ₑ =
      (w ξ ^ (-(1 / 2) : ℝ) * ‖G ξ‖ₑ) * (w ξ ^ (1 / 2 : ℝ) * ‖v ξ‖ₑ) := by
    intro ξ
    have : w ξ ^ (-(1 / 2) : ℝ) * w ξ ^ (1 / 2 : ℝ) = 1 := by
      rw [← ENNReal.rpow_add _ _ (hw0 ξ) (hwt ξ)]; simp
    calc ‖G ξ‖ₑ * ‖v ξ‖ₑ = (w ξ ^ (-(1 / 2) : ℝ) * w ξ ^ (1 / 2 : ℝ)) * (‖G ξ‖ₑ * ‖v ξ‖ₑ) := by
          rw [this, one_mul]
      _ = _ := by ring
  have h1 : ‖∫ ξ, starRingEnd ℂ (G ξ) * v ξ‖ₑ ≤ ∫⁻ ξ, ‖G ξ‖ₑ * ‖v ξ‖ₑ := by
    refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq ?_)
    refine lintegral_congr fun ξ ↦ ?_
    rw [eNorm_mul, RCLike.eNorm_conj]
  simp_rw [hpt] at h1
  have hHo := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume : Measure R3)
    Real.HolderConjugate.two_two
    ((hw.pow_const (-(1 / 2) : ℝ)).aemeasurable.mul hG.eNorm)
    ((hw.pow_const (1 / 2 : ℝ)).aemeasurable.mul hv.eNorm)
  have e1 : ∀ ξ, (w ξ ^ (-(1 / 2) : ℝ) * ‖G ξ‖ₑ) ^ (2 : ℝ) =
      w ξ ^ (2 * (-(1 / 2)) : ℝ) * ‖G ξ‖ₑ ^ 2 := by
    intro ξ
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ENNReal.rpow_two]
    norm_num
  have e2 : ∀ ξ, (w ξ ^ (1 / 2 : ℝ) * ‖v ξ‖ₑ) ^ (2 : ℝ) =
      w ξ ^ (2 * (1 / 2) : ℝ) * ‖v ξ‖ₑ ^ 2 := by
    intro ξ
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ENNReal.rpow_two]
    norm_num
  simp only [Pi.mul_apply, e1, e2] at hHo
  have hX1 : ∫⁻ ξ, w ξ ^ (2 * (-(1 / 2)) : ℝ) * ‖G ξ‖ₑ ^ 2 = habXHat τ F (-(1 / 2)) G := rfl
  have hX2 : ∫⁻ ξ, w ξ ^ (2 * (1 / 2) : ℝ) * ‖v ξ‖ₑ ^ 2 = habX τ F (1 / 2) u := rfl
  rw [hX1, hX2] at hHo
  have h2 := (h1.trans hHo)
  calc ‖∫ ξ, starRingEnd ℂ (G ξ) * v ξ‖ₑ ^ 2
      ≤ (habXHat τ F (-(1 / 2)) G ^ (1 / 2 : ℝ) * habX τ F (1 / 2) u ^ (1 / 2 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ zero_le h2 2
    _ = _ := by
      rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast (habX τ F (1 / 2) u ^ _),
        ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
      norm_num

end Pairing

/-! ## Section 2: splitting `⟨q_a, u⟩` into eight pairings -/

section Split

theorem sq_add_eight_le (x y : ℝ≥0∞) (z w : Fin 3 → ℝ≥0∞) :
    (x + y + ∑ j, z j + ∑ j, w j) ^ 2 ≤ 8 * (x ^ 2 + y ^ 2 + ∑ j, z j ^ 2 + ∑ j, w j ^ 2) := by
  have := ENNReal.rpow_sum_le_const_mul_sum_rpow (s := Finset.univ)
    (f := ![x, y, z 0, z 1, z 2, w 0, w 1, w 2]) (p := 2) (by norm_num)
  norm_num [Fin.sum_univ_succ] at this
  simp only [Fin.sum_univ_three]
  convert this using 2 <;> ring

theorem exists_bound_schwartz (w : 𝓢(R3, ℂ)) : ∃ C, ∀ x, ‖w x‖ ≤ C :=
  ⟨‖w.toBoundedContinuousFunction‖, fun x => by
    simpa using w.toBoundedContinuousFunction.norm_coe_le_norm x⟩

theorem integrable_ofReal_mul_schwartz {r : R3 → ℝ} (hr : Integrable r) (w : 𝓢(R3, ℂ)) :
    Integrable (fun x => (r x : ℂ) * w x) := by
  obtain ⟨C, hC⟩ := exists_bound_schwartz w
  exact hr.ofReal.mul_bdd w.continuous.aestronglyMeasurable (Eventually.of_forall hC)

/-- The `j`-th (real) component of a vector field. -/
def habCompR (b : R3 → R3) (j : Fin 3) : R3 → ℝ := fun x => b x j

theorem integrable_habCompR {b : R3 → R3} (hb : Integrable b) (j : Fin 3) :
    Integrable (habCompR b j) :=
  (EuclideanSpace.proj j : R3 →L[ℝ] ℝ).integrable_comp hb

theorem memLp_habCompR {b : R3 → R3} {p : ℝ≥0∞} (hb : MemLp b p) (j : Fin 3) :
    MemLp (habCompR b j) p :=
  (EuclideanSpace.proj j : R3 →L[ℝ] ℝ).comp_memLp' hb

theorem habCompR_sub (b c : R3 → R3) (j : Fin 3) (x : R3) :
    habCompR (b - c) j x = habCompR b j x - habCompR c j x := by
  simp [habCompR]

/-- The Fourier symbol of `∫ bⱼ ∂ⱼu`: `conj(2πi ξⱼ) 𝓕(bⱼ)(ξ)`. -/
def habPsi (b : R3 → R3) (j : Fin 3) (ξ : R3) : ℂ :=
  starRingEnd ℂ ((2 * π * Complex.I) * (inner ℝ ξ (EuclideanSpace.single j 1) : ℝ)) *
    𝓕 (fun x => (habCompR b j x : ℂ)) ξ

theorem continuous_habPsi {b : R3 → R3} (hb : Integrable b) (j : Fin 3) :
    Continuous (habPsi b j) := by
  unfold habPsi
  refine Continuous.mul ?_ (continuous_fourier_of_integrable (integrable_habCompR hb j).ofReal)
  fun_prop

theorem integral_habCompR_mul_fderiv_eq {b : R3 → R3} (hb1 : Integrable b) (hb2 : MemLp b 2)
    (u : 𝓢(R3, ℂ)) (j : Fin 3) :
    ∫ x, (habCompR b j x : ℂ) * fderiv ℝ u x (EuclideanSpace.single j 1) =
      ∫ ξ, starRingEnd ℂ (habPsi b j ξ) * (𝓕 u : 𝓢(R3, ℂ)) ξ :=
  integral_ofReal_mul_fderiv_eq (integrable_habCompR hb1 j) (memLp_habCompR hb2 j) u _

theorem integrable_habCompR_mul_fderiv {b : R3 → R3} (hb1 : Integrable b) (u : 𝓢(R3, ℂ))
    (j : Fin 3) :
    Integrable fun x => (habCompR b j x : ℂ) * fderiv ℝ u x (EuclideanSpace.single j 1) :=
  integrable_ofReal_mul_schwartz (integrable_habCompR hb1 j)
    (LineDeriv.lineDerivOp (EuclideanSpace.single j (1 : ℝ)) u)

theorem integrable_sq_norm {b : R3 → R3} (hb2 : MemLp b 2) :
    Integrable fun x => ‖b x‖ ^ 2 :=
  (memLp_two_iff_integrable_sq_norm hb2.aestronglyMeasurable).1 hb2

/-- `⟨q_a, u⟩ = ∫ |a|² u - ∑ⱼ ∫ aⱼ ∂ⱼu`. -/
theorem habPotForm_eq {a : R3 → R3} (ha1 : Integrable a) (ha2 : MemLp a 2) (u : 𝓢(R3, ℂ)) :
    habPotForm a u = (∫ x, ((‖a x‖ ^ 2 : ℝ) : ℂ) * u x) -
      ∑ j, ∫ x, (habCompR a j x : ℂ) * fderiv ℝ u x (EuclideanSpace.single j 1) := by
  have hj := integrable_habCompR_mul_fderiv ha1 u
  unfold habPotForm
  have e : (fun x => ((‖a x‖ ^ 2 : ℝ) : ℂ) * u x - fderiv ℝ u x (a x)) = fun x =>
      ((‖a x‖ ^ 2 : ℝ) : ℂ) * u x -
        ∑ j, (habCompR a j x : ℂ) * fderiv ℝ u x (EuclideanSpace.single j 1) :=
    funext fun x => by rw [fderiv_apply_eq_sum u x (a x)]; rfl
  rw [e, integral_sub (integrable_ofReal_mul_schwartz (integrable_sq_norm ha2) u)
    (integrable_finsetSum _ fun j _ => hj j), integral_finsetSum _ fun j _ => hj j]

/-- The split `⟨q_a, u⟩ = ∫ |a'|² u + ∫ (|a|² - |a'|²) u - ∑ⱼ ∫ a'ⱼ ∂ⱼu - ∑ⱼ ∫ (a - a')ⱼ ∂ⱼu`. -/
theorem habPotForm_split {a a' : R3 → R3} (ha1 : Integrable a) (ha2 : MemLp a 2)
    (ha'1 : Integrable a') (ha'2 : MemLp a' 2) (u : 𝓢(R3, ℂ)) :
    habPotForm a u = (∫ x, ((‖a' x‖ ^ 2 : ℝ) : ℂ) * u x) +
      (∫ x, ((‖a x‖ ^ 2 - ‖a' x‖ ^ 2 : ℝ) : ℂ) * u x) -
      (∑ j, ∫ x, (habCompR a' j x : ℂ) * fderiv ℝ u x (EuclideanSpace.single j 1)) -
      ∑ j, ∫ x, (habCompR (a - a') j x : ℂ) * fderiv ℝ u x (EuclideanSpace.single j 1) := by
  rw [habPotForm_eq ha1 ha2]
  have hh' := integrable_ofReal_mul_schwartz (integrable_sq_norm ha'2) u
  have hhd : Integrable fun x => ((‖a x‖ ^ 2 - ‖a' x‖ ^ 2 : ℝ) : ℂ) * u x :=
    integrable_ofReal_mul_schwartz ((integrable_sq_norm ha2).sub (integrable_sq_norm ha'2)) u
  rw [← integral_add hh' hhd]
  have e0 : ∀ x, ((‖a' x‖ ^ 2 : ℝ) : ℂ) * u x + ((‖a x‖ ^ 2 - ‖a' x‖ ^ 2 : ℝ) : ℂ) * u x =
      ((‖a x‖ ^ 2 : ℝ) : ℂ) * u x := fun x => by push_cast; ring
  simp_rw [e0]
  have ej : ∀ j, ∫ x, (habCompR a j x : ℂ) * fderiv ℝ u x (EuclideanSpace.single j 1) =
      (∫ x, (habCompR a' j x : ℂ) * fderiv ℝ u x (EuclideanSpace.single j 1)) +
      ∫ x, (habCompR (a - a') j x : ℂ) * fderiv ℝ u x (EuclideanSpace.single j 1) := by
    intro j
    rw [← integral_add (integrable_habCompR_mul_fderiv ha'1 u j)
      (integrable_habCompR_mul_fderiv (ha1.sub ha'1) u j)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [habCompR_sub]
    push_cast; ring
  simp_rw [ej, Finset.sum_add_distrib]
  ring

end Split

/-! ## Section 3: the pointwise majorant of `habPotRatio` -/

section Majorant

theorem two_inv_add_three_inv_add_six_inv : (2 : ℝ≥0∞)⁻¹ + 3⁻¹ + 6⁻¹ = 1 := by
  have h2 : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
  have h3 : (3 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 3) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
  have h6 : (6 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 6) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
  rw [h2, h3, h6, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

/-- Hölder `(2, 3, 6)` for the bad part of `|a|²`:
`|∫ (|a|² - |a'|²) u| ≤ ‖a - a'‖₂ ‖|a| + |a'|‖₃ ‖u‖₆`. -/
theorem enorm_integral_sq_sub_le {a a' : R3 → R3} (ha : AEStronglyMeasurable a)
    (ha' : AEStronglyMeasurable a') (u : 𝓢(R3, ℂ)) :
    ‖∫ x, ((‖a x‖ ^ 2 - ‖a' x‖ ^ 2 : ℝ) : ℂ) * u x‖ₑ ≤
      eLpNorm (a - a') 2 volume * eLpNorm (fun x => ‖a x‖ + ‖a' x‖) 3 volume *
        eLpNorm (⇑u) 6 volume := by
  set k : R3 → ℝ := fun x => ‖(a - a') x‖ * (‖a x‖ + ‖a' x‖)
  have hk : AEStronglyMeasurable k :=
    (ha.sub ha').norm.mul (ha.norm.add ha'.norm)
  have hu : AEStronglyMeasurable (⇑u) volume := u.continuous.aestronglyMeasurable
  have hpt : ∀ x, ‖((‖a x‖ ^ 2 - ‖a' x‖ ^ 2 : ℝ) : ℂ) * u x‖ ≤ ‖k x • u x‖ := by
    intro x
    rw [norm_mul, norm_smul, Complex.norm_real]
    gcongr
    have e : ‖a x‖ ^ 2 - ‖a' x‖ ^ 2 = (‖a x‖ - ‖a' x‖) * (‖a x‖ + ‖a' x‖) := by ring
    rw [e, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity :
      (0 : ℝ) ≤ ‖a x‖ + ‖a' x‖), abs_of_nonneg (norm_nonneg _)]
    gcongr
    simpa using abs_norm_sub_norm_le (a x) (a' x)
  calc ‖∫ x, ((‖a x‖ ^ 2 - ‖a' x‖ ^ 2 : ℝ) : ℂ) * u x‖ₑ
      ≤ ∫⁻ x, ‖((‖a x‖ ^ 2 - ‖a' x‖ ^ 2 : ℝ) : ℂ) * u x‖ₑ := eNorm_integral_le_lintegral_eNorm _
    _ ≤ ∫⁻ x, ‖k x • u x‖ₑ := lintegral_mono fun x => by
          rw [← ofReal_norm, ← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hpt x)
    _ = eLpNorm (k • ⇑u) 1 volume := (eLpNorm_one_eq_lintegral_eNorm (hk.smul hu)).symm
    _ ≤ eLpNorm k ((2 : ℝ≥0∞)⁻¹ + 3⁻¹)⁻¹ volume * eLpNorm (⇑u) 6 volume := by
          have : ENNReal.HolderTriple ((2 : ℝ≥0∞)⁻¹ + 3⁻¹)⁻¹ 6 1 :=
            ⟨by rw [inv_inv, inv_one, two_inv_add_three_inv_add_six_inv]⟩
          exact eLpNorm_smul_le_mul_eLpNorm hk hu
    _ ≤ eLpNorm (a - a') 2 volume * eLpNorm (fun x => ‖a x‖ + ‖a' x‖) 3 volume *
          eLpNorm (⇑u) 6 volume := by
          gcongr
          have := ENNReal.HolderTriple.of 2 3
          have h := eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 3) (r := ((2 : ℝ≥0∞)⁻¹ + 3⁻¹)⁻¹) (μ := volume)
            (ha.sub ha').norm (ha.norm.add ha'.norm)
          rw [eLpNorm_norm] at h
          · exact h
          · exact ha.sub ha'

/-- The majorant constant of `habPotRatio τ G a` attached to an approximant `a'` and a constant
`C` of the embedding `X^{1/2}_ζ ⊂ L⁶`: good part (`X^{-1/2}`-norms of `L²` symbols), the Hölder
part, and the `Ẋ^{-1/2}`-norms of the symbols of `∂ⱼ(a - a')ⱼ`. -/
def habPotMaj (τ : ℝ) (G : HabFrame) (a a' : R3 → R3) (C : ℝ≥0∞) : ℝ≥0∞ :=
  (habXHat τ G (-(1 / 2)) (𝓕 (fun x => ((‖a' x‖ ^ 2 : ℝ) : ℂ))) +
      ∑ j, habXHat τ G (-(1 / 2)) (habPsi a' j)) +
    (eLpNorm (a - a') 2 volume * eLpNorm (fun x => ‖a x‖ + ‖a' x‖) 3 volume * C) ^ 2 +
    ∑ j, habXdotHat τ G (-(1 / 2)) (habPsi (a - a') j)

/-- **The pointwise majorant**: `|⟨q_a, u⟩|² ≤ 8 · habPotMaj · ‖u‖²_{X^{1/2}_ζ}`. -/
theorem enorm_habPotForm_sq_le {τ : ℝ} (hτ : 0 < τ) (G : HabFrame) {a a' : R3 → R3}
    (ha1 : Integrable a) (ha2 : MemLp a 2) (ha'1 : Integrable a') (ha'2 : MemLp a' 2)
    (hh'2 : MemLp (fun x => ‖a' x‖ ^ 2) 2) {C : ℝ≥0∞}
    (hC : ∀ u : 𝓢(R3, ℂ), eLpNorm (⇑u) 6 volume ≤ C * habX τ G (1 / 2) u ^ (1 / 2 : ℝ))
    (u : 𝓢(R3, ℂ)) :
    ‖habPotForm a u‖ₑ ^ 2 ≤ 8 * habPotMaj τ G a a' C * habX τ G (1 / 2) u := by
  rw [habPotForm_split ha1 ha2 ha'1 ha'2 u]
  set X := habX τ G (1 / 2) u
  set T0 := ∫ x, ((‖a' x‖ ^ 2 : ℝ) : ℂ) * u x
  set T1 := ∫ x, ((‖a x‖ ^ 2 - ‖a' x‖ ^ 2 : ℝ) : ℂ) * u x
  set A : Fin 3 → ℂ := fun j =>
    ∫ x, (habCompR a' j x : ℂ) * fderiv ℝ u x (EuclideanSpace.single j 1) with hA_def
  set D : Fin 3 → ℂ := fun j =>
    ∫ x, (habCompR (a - a') j x : ℂ) * fderiv ℝ u x (EuclideanSpace.single j 1) with hD_def
  set K := eLpNorm (a - a') 2 volume * eLpNorm (fun x => ‖a x‖ + ‖a' x‖) 3 volume
  have htri : ‖T0 + T1 - ∑ j, A j - ∑ j, D j‖ₑ ≤
      ‖T0‖ₑ + ‖T1‖ₑ + ∑ j, ‖A j‖ₑ + ∑ j, ‖D j‖ₑ := by
    calc ‖T0 + T1 - ∑ j, A j - ∑ j, D j‖ₑ
        ≤ ‖T0 + T1 - ∑ j, A j‖ₑ + ‖∑ j, D j‖ₑ := eNorm_sub_le
      _ ≤ (‖T0 + T1‖ₑ + ‖∑ j, A j‖ₑ) + ‖∑ j, D j‖ₑ := by gcongr; exact eNorm_sub_le
      _ ≤ (‖T0‖ₑ + ‖T1‖ₑ + ∑ j, ‖A j‖ₑ) + ∑ j, ‖D j‖ₑ := by
          gcongr
          · exact eNorm_add_le _ _
          · exact eNorm_sum_le _ _
          · exact eNorm_sum_le _ _
  have h0 : ‖T0‖ₑ ^ 2 ≤ habXHat τ G (-(1 / 2)) (𝓕 (fun x => ((‖a' x‖ ^ 2 : ℝ) : ℂ))) * X := by
    have hi := (integrable_sq_norm ha'2)
    simp only [T0]
    rw [integral_ofReal_mul_eq hi hh'2 u]
    exact enorm_integral_conj_mul_sq_le hτ G
      (continuous_fourier_of_integrable hi.ofReal).aemeasurable u
  have hA : ∀ j, ‖A j‖ₑ ^ 2 ≤ habXHat τ G (-(1 / 2)) (habPsi a' j) * X := by
    intro j
    simp only [hA_def]
    rw [integral_habCompR_mul_fderiv_eq ha'1 ha'2 u j]
    exact enorm_integral_conj_mul_sq_le hτ G (continuous_habPsi ha'1 j).aemeasurable u
  have hD : ∀ j, ‖D j‖ₑ ^ 2 ≤ habXdotHat τ G (-(1 / 2)) (habPsi (a - a') j) * X := by
    intro j
    simp only [hD_def]
    rw [integral_habCompR_mul_fderiv_eq (ha1.sub ha'1) (ha2.sub ha'2) u j]
    exact (enorm_integral_conj_mul_sq_le hτ G
      (continuous_habPsi (ha1.sub ha'1) j).aemeasurable u).trans
      (mul_le_mul' (habXHat_neg_half_le_habXdotHat _ _ _) le_rfl)
  have h1 : ‖T1‖ₑ ^ 2 ≤ (K * C) ^ 2 * X := by
    have hb := (enorm_integral_sq_sub_le ha1.aestronglyMeasurable ha'1.aestronglyMeasurable u).trans
      (mul_le_mul' (le_refl K) (hC u))
    calc ‖T1‖ₑ ^ 2 ≤ (K * (C * X ^ (1 / 2 : ℝ))) ^ 2 := pow_le_pow_left₀ zero_le hb 2
      _ = (K * C) ^ 2 * X := by
          rw [mul_pow, mul_pow, mul_pow, ← ENNReal.rpow_natCast (X ^ _), ← ENNReal.rpow_mul]
          norm_num
          ring
  calc ‖T0 + T1 - ∑ j, A j - ∑ j, D j‖ₑ ^ 2
      ≤ (‖T0‖ₑ + ‖T1‖ₑ + ∑ j, ‖A j‖ₑ + ∑ j, ‖D j‖ₑ) ^ 2 := pow_le_pow_left₀ zero_le htri 2
    _ ≤ 8 * (‖T0‖ₑ ^ 2 + ‖T1‖ₑ ^ 2 + ∑ j, ‖A j‖ₑ ^ 2 + ∑ j, ‖D j‖ₑ ^ 2) := sq_add_eight_le _ _ _ _
    _ ≤ 8 * (habXHat τ G (-(1 / 2)) (𝓕 (fun x => ((‖a' x‖ ^ 2 : ℝ) : ℂ))) * X + (K * C) ^ 2 * X +
          ∑ j, habXHat τ G (-(1 / 2)) (habPsi a' j) * X +
          ∑ j, habXdotHat τ G (-(1 / 2)) (habPsi (a - a') j) * X) := by
        gcongr
        exacts [hA _, hD _]
    _ = 8 * habPotMaj τ G a a' C * X := by
        simp only [habPotMaj, ← Finset.sum_mul]
        ring

/-- The sup-ratio is bounded by the majorant. -/
theorem habPotRatio_le_maj {τ : ℝ} (hτ : 0 < τ) (G : HabFrame) {a a' : R3 → R3}
    (ha1 : Integrable a) (ha2 : MemLp a 2) (ha'1 : Integrable a') (ha'2 : MemLp a' 2)
    (hh'2 : MemLp (fun x => ‖a' x‖ ^ 2) 2) {C : ℝ≥0∞}
    (hC : ∀ u : 𝓢(R3, ℂ), eLpNorm (⇑u) 6 volume ≤ C * habX τ G (1 / 2) u ^ (1 / 2 : ℝ)) :
    habPotRatio τ G a ≤ 8 * habPotMaj τ G a a' C :=
  iSup_le fun u => ENNReal.div_le_of_le_mul
    (enorm_habPotForm_sq_le hτ G ha1 ha2 ha'1 ha'2 hh'2 hC u)

end Majorant

end MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
