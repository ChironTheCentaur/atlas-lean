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
def habPotPsi (b : R3 → R3) (j : Fin 3) (ξ : R3) : ℂ :=
  starRingEnd ℂ ((2 * π * Complex.I) * (inner ℝ ξ (EuclideanSpace.single j 1) : ℝ)) *
    𝓕 (fun x => (habCompR b j x : ℂ)) ξ

theorem continuous_habPotPsi {b : R3 → R3} (hb : Integrable b) (j : Fin 3) :
    Continuous (habPotPsi b j) := by
  unfold habPotPsi
  refine Continuous.mul ?_ (continuous_fourier_of_integrable (integrable_habCompR hb j).ofReal)
  fun_prop

theorem integral_habCompR_mul_fderiv_eq {b : R3 → R3} (hb1 : Integrable b) (hb2 : MemLp b 2)
    (u : 𝓢(R3, ℂ)) (j : Fin 3) :
    ∫ x, (habCompR b j x : ℂ) * fderiv ℝ u x (EuclideanSpace.single j 1) =
      ∫ ξ, starRingEnd ℂ (habPotPsi b j ξ) * (𝓕 u : 𝓢(R3, ℂ)) ξ :=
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
          have h := eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 3)
            (r := ((2 : ℝ≥0∞)⁻¹ + 3⁻¹)⁻¹) (μ := volume)
            (ha.sub ha').norm (ha.norm.add ha'.norm)
          rw [eLpNorm_norm] at h
          · exact h
          · exact ha.sub ha'

/-- The majorant constant of `habPotRatio τ G a` attached to an approximant `a'` and a constant
`C` of the embedding `X^{1/2}_ζ ⊂ L⁶`: good part (`X^{-1/2}`-norms of `L²` symbols), the Hölder
part, and the `Ẋ^{-1/2}`-norms of the symbols of `∂ⱼ(a - a')ⱼ`. -/
def habPotMaj (τ : ℝ) (G : HabFrame) (a a' : R3 → R3) (C : ℝ≥0∞) : ℝ≥0∞ :=
  (habXHat τ G (-(1 / 2)) (𝓕 (fun x => ((‖a' x‖ ^ 2 : ℝ) : ℂ))) +
      ∑ j, habXHat τ G (-(1 / 2)) (habPotPsi a' j)) +
    (eLpNorm (a - a') 2 volume * eLpNorm (fun x => ‖a x‖ + ‖a' x‖) 3 volume * C) ^ 2 +
    ∑ j, habXdotHat τ G (-(1 / 2)) (habPotPsi (a - a') j)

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
  have hA : ∀ j, ‖A j‖ₑ ^ 2 ≤ habXHat τ G (-(1 / 2)) (habPotPsi a' j) * X := by
    intro j
    simp only [hA_def]
    rw [integral_habCompR_mul_fderiv_eq ha'1 ha'2 u j]
    exact enorm_integral_conj_mul_sq_le hτ G (continuous_habPotPsi ha'1 j).aemeasurable u
  have hD : ∀ j, ‖D j‖ₑ ^ 2 ≤ habXdotHat τ G (-(1 / 2)) (habPotPsi (a - a') j) * X := by
    intro j
    simp only [hD_def]
    rw [integral_habCompR_mul_fderiv_eq (ha1.sub ha'1) (ha2.sub ha'2) u j]
    exact (enorm_integral_conj_mul_sq_le hτ G
      (continuous_habPotPsi (ha1.sub ha'1) j).aemeasurable u).trans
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
          ∑ j, habXHat τ G (-(1 / 2)) (habPotPsi a' j) * X +
          ∑ j, habXdotHat τ G (-(1 / 2)) (habPotPsi (a - a') j) * X) := by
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

/-! ## Section 4: measurability in `(τ, U)` and the averaged bound -/

section Average


/-- `(τ, U) ↦ ‖g‖²_{Ẋ^{-1/2}_{ζ(τ, UF)}}` is measurable (this is Q5 for the potential part). -/
theorem measurable_habXdotHat_rot (F : HabFrame) {g : R3 → ℂ} (hg : Measurable g) :
    Measurable fun p : ℝ × Rot => habXdotHat p.1 (F.map (rotU p.2)) (-(1 / 2)) g := by
  simp_rw [habXdotHat_neg_half]
  have hpt : ∀ (τ : ℝ) (U : Rot) (ξ : R3), habSym τ (F.map (rotU U)) (freq ξ) =
      habSym τ F ((rotU U).symm (freq ξ)) := by
    intro τ U ξ
    conv_lhs => rw [← (rotU U).apply_symm_apply (freq ξ)]
    exact habSym_map τ (rotU U) F _
  simp_rw [hpt]
  have hc : Continuous fun q : (ℝ × Rot) × R3 =>
      habSym q.1.1 F (((star q.1.2 : Rot) : R3 →L[ℝ] R3) (freq q.2)) := by
    have h1 : Continuous fun q : (ℝ × Rot) × R3 =>
        ((star q.1.2 : Rot) : R3 →L[ℝ] R3) (freq q.2) := by
      refine Continuous.clm_apply ?_ ?_
      · exact continuous_subtype_val.comp (continuous_star.comp
          (continuous_snd.comp continuous_fst))
      · unfold freq; fun_prop
    have h0 : Continuous fun q : (ℝ × Rot) × R3 => q.1.1 := continuous_fst.fst
    unfold habSym
    refine Continuous.add (Complex.continuous_ofReal.comp ?_)
      ((Complex.continuous_ofReal.comp ?_).mul continuous_const)
    · exact (h1.norm.pow 2).neg.add ((continuous_const.mul h0).mul (continuous_const.inner h1))
    · exact (continuous_const.mul h0).mul (continuous_const.inner h1)
  have hmeas : Measurable fun q : (ℝ × Rot) × R3 =>
      (‖habSym q.1.1 F ((rotU q.1.2).symm (freq q.2))‖ₑ)⁻¹ * ‖g q.2‖ₑ ^ 2 :=
    (hc.measurable.eNorm.inv).mul ((hg.comp measurable_snd).eNorm.pow_const 2)
  exact hmeas.lintegral_prod_right'

/-- `e⁻¹ e² = e` in `ℝ≥0∞` for finite `e` (also at `e = 0`). -/
theorem inv_mul_sq_eq (e : ℝ≥0∞) (he : e ≠ ⊤) : e⁻¹ * e ^ 2 = e := by
  rcases eq_or_ne e 0 with h | h
  · simp [h]
  · rw [pow_two, ← mul_assoc, ENNReal.inv_mul_cancel h he, one_mul]

theorem inv_sq_mul_sq_le_one (e : ℝ≥0∞) : (e ^ 2)⁻¹ * e ^ 2 ≤ 1 := ENNReal.inv_mul_le_one _

theorem enorm_habPotPsi_le (b : R3 → R3) (j : Fin 3) (ξ : R3) :
    ‖habPotPsi b j ξ‖ₑ ≤ ‖freq ξ‖ₑ * ‖𝓕 (fun x => (habCompR b j x : ℂ)) ξ‖ₑ := by
  unfold habPotPsi
  rw [eNorm_mul, RCLike.eNorm_conj]
  gcongr
  rw [← ofReal_norm, ← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ?_
  have hj : |ξ j| ≤ ‖ξ‖ := by
    have := PiLp.norm_apply_le ξ j
    simpa [Real.norm_eq_abs] using this
  have hin : inner ℝ ξ (EuclideanSpace.single j (1 : ℝ)) = ξ j := by
    simp [EuclideanSpace.inner_single_right]
  rw [hin, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_I, Complex.norm_real,
    Complex.norm_ofNat, Real.norm_eq_abs, Real.norm_eq_abs, freq, norm_smul, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos]
  have : |(2 : ℝ) * π| = 2 * π := abs_of_pos (by positivity)
  rw [this, mul_one]
  gcongr

/-- **Lemma 5.2 for a derivative symbol**: the `τ, U`-average of `‖habPotPsi b j‖²_{Ẋ^{-1/2}}` is
`≤ (221184/π + 2) ‖𝓕 bⱼ‖₂²`, uniformly in `M`. -/
theorem habXdotAvg_habPotPsi_le {M : ℝ} (hM : 0 < M) (F : HabFrame) {b : R3 → R3}
    (hb : Integrable b) (j : Fin 3) :
    habXdotAvg M F (habPotPsi b j) ≤ (ENNReal.ofReal (221184 / π) + 2) *
      ∫⁻ ξ, ‖𝓕 (fun x => (habCompR b j x : ℂ)) ξ‖ₑ ^ 2 := by
  set f := 𝓕 (fun x => (habCompR b j x : ℂ))
  have hmeas : Measurable (habPotPsi b j) := (continuous_habPotPsi hb j).measurable
  refine (habermanLemma52 hM F hmeas).trans ?_
  have hlow : hdotNegHalfLow (8 * M) (habPotPsi b j) ≤
      ENNReal.ofReal (8 * M) * ∫⁻ ξ, ‖f ξ‖ₑ ^ 2 := by
    unfold hdotNegHalfLow
    calc ∫⁻ ξ in lowSet (8 * M), (‖freq ξ‖ₑ)⁻¹ * ‖habPotPsi b j ξ‖ₑ ^ 2
        ≤ ∫⁻ ξ in lowSet (8 * M), ENNReal.ofReal (8 * M) * ‖f ξ‖ₑ ^ 2 := by
          refine setLIntegral_mono (measurable_const.mul
            ((continuous_fourier_of_integrable
              (integrable_habCompR hb j).ofReal).measurable.eNorm.pow_const 2)) fun ξ hξ => ?_
          calc (‖freq ξ‖ₑ)⁻¹ * ‖habPotPsi b j ξ‖ₑ ^ 2
              ≤ (‖freq ξ‖ₑ)⁻¹ * (‖freq ξ‖ₑ * ‖f ξ‖ₑ) ^ 2 := by
                gcongr; exact enorm_habPotPsi_le b j ξ
            _ = ‖freq ξ‖ₑ * ‖f ξ‖ₑ ^ 2 := by
                rw [mul_pow, ← mul_assoc, inv_mul_sq_eq _ eNorm_ne_top]
            _ ≤ ENNReal.ofReal (8 * M) * ‖f ξ‖ₑ ^ 2 := by
                gcongr
                rw [← ofReal_norm]
                exact ENNReal.ofReal_le_ofReal (le_of_lt hξ)
      _ ≤ ∫⁻ ξ, ENNReal.ofReal (8 * M) * ‖f ξ‖ₑ ^ 2 := setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal (8 * M) * ∫⁻ ξ, ‖f ξ‖ₑ ^ 2 :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have hhigh : hdotNegOneHigh (8 * M) (habPotPsi b j) ≤ ∫⁻ ξ, ‖f ξ‖ₑ ^ 2 := by
    unfold hdotNegOneHigh
    refine (setLIntegral_le_lintegral _ _).trans (lintegral_mono fun ξ => ?_)
    calc (‖freq ξ‖ₑ ^ 2)⁻¹ * ‖habPotPsi b j ξ‖ₑ ^ 2
        ≤ (‖freq ξ‖ₑ ^ 2)⁻¹ * (‖freq ξ‖ₑ * ‖f ξ‖ₑ) ^ 2 := by
          gcongr; exact enorm_habPotPsi_le b j ξ
      _ = ((‖freq ξ‖ₑ ^ 2)⁻¹ * ‖freq ξ‖ₑ ^ 2) * ‖f ξ‖ₑ ^ 2 := by ring
      _ ≤ 1 * ‖f ξ‖ₑ ^ 2 := by gcongr; exact inv_sq_mul_sq_le_one _
      _ = ‖f ξ‖ₑ ^ 2 := one_mul _
  calc ENNReal.ofReal (27648 / (π * M)) * hdotNegHalfLow (8 * M) (habPotPsi b j) +
        2 * hdotNegOneHigh (8 * M) (habPotPsi b j)
      ≤ ENNReal.ofReal (27648 / (π * M)) * (ENNReal.ofReal (8 * M) * ∫⁻ ξ, ‖f ξ‖ₑ ^ 2) +
        2 * ∫⁻ ξ, ‖f ξ‖ₑ ^ 2 := by gcongr
    _ = (ENNReal.ofReal (221184 / π) + 2) * ∫⁻ ξ, ‖f ξ‖ₑ ^ 2 := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        have : 27648 / (π * M) * (8 * M) = 221184 / π := by
          field_simp; ring
        rw [this, add_mul]

theorem measurable_habXdotHat_rot_U (τ : ℝ) (F : HabFrame) {g : R3 → ℂ} (hg : Measurable g) :
    Measurable fun U : Rot => habXdotHat τ (F.map (rotU U)) (-(1 / 2)) g :=
  Measurable.comp (g := fun p : ℝ × Rot => habXdotHat p.1 (F.map (rotU p.2)) (-(1 / 2)) g)
    (f := Prod.mk τ) (measurable_habXdotHat_rot F hg) measurable_prodMk_left

/-- The explicit majorant `Q(τ, U)` attached to the constants `KA` (good part), `KB` (Hölder
part) and the bad field `g = a - a'`. -/
def habPotQ (τ : ℝ) (F : HabFrame) (U : Rot) (KA KB : ℝ≥0∞) (g : R3 → R3) : ℝ≥0∞ :=
  8 * ((ENNReal.ofReal τ)⁻¹ * KA + KB +
    ∑ j, habXdotHat τ (F.map (rotU U)) (-(1 / 2)) (habPotPsi g j))

theorem measurable_habPotQ_rot (F : HabFrame) (KA KB : ℝ≥0∞) {g : R3 → R3} (hg : Integrable g) :
    Measurable fun p : ℝ × Rot => habPotQ p.1 F p.2 KA KB g := by
  have h1 : Measurable fun p : ℝ × Rot => (ENNReal.ofReal p.1)⁻¹ * KA + KB :=
    ((measurable_fst.ennreal_ofReal.inv).mul_const _).add_const _
  have h2 : Measurable fun p : ℝ × Rot =>
      ∑ j, habXdotHat p.1 (F.map (rotU p.2)) (-(1 / 2)) (habPotPsi g j) :=
    Finset.measurable_sum _ fun j _ =>
      measurable_habXdotHat_rot F (continuous_habPotPsi hg j).measurable
  exact measurable_const.mul (h1.add h2)

theorem measurable_habPotQ (τ : ℝ) (F : HabFrame) (KA KB : ℝ≥0∞) {g : R3 → R3}
    (hg : Integrable g) : Measurable fun U => habPotQ τ F U KA KB g :=
  Measurable.comp (g := fun p : ℝ × Rot => habPotQ p.1 F p.2 KA KB g) (f := Prod.mk τ)
    (measurable_habPotQ_rot F KA KB hg) measurable_prodMk_left

/-- **The averaged bound for `Q`**: the dyadic `τ, U`-average of `Q` is
`≤ 8 (M⁻¹ KA + KB + (221184/π + 2) ∑ⱼ ‖𝓕 gⱼ‖₂²)`. -/
theorem avg_habPotQ_le {M : ℝ} (hM : 0 < M) (F : HabFrame) (KA KB : ℝ≥0∞) {g : R3 → R3}
    (hg : Integrable g) :
    (ENNReal.ofReal M)⁻¹ * ∫⁻ τ in Icc M (2 * M), ∫⁻ U, habPotQ τ F U KA KB g ∂rotRho ≤
      8 * ((ENNReal.ofReal M)⁻¹ * KA + KB + (ENNReal.ofReal (221184 / π) + 2) *
        ∑ j, ∫⁻ ξ, ‖𝓕 (fun x => (habCompR g j x : ℂ)) ξ‖ₑ ^ 2) := by
  set hd : Fin 3 → ℝ → Rot → ℝ≥0∞ := fun j τ U =>
    habXdotHat τ (F.map (rotU U)) (-(1 / 2)) (habPotPsi g j)
  have hjm : ∀ j, Measurable fun p : ℝ × Rot => hd j p.1 p.2 := fun j =>
    measurable_habXdotHat_rot F (continuous_habPotPsi hg j).measurable
  set f : ℝ → ℝ≥0∞ := fun τ => (ENNReal.ofReal τ)⁻¹ * KA + KB
  have hf : Measurable f := ((measurable_id.ennreal_ofReal.inv).mul_const _).add_const _
  have h8 : (8 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hinner : ∀ τ, ∫⁻ U, habPotQ τ F U KA KB g ∂rotRho =
      8 * (f τ + ∑ j, ∫⁻ U, hd j τ U ∂rotRho) := by
    intro τ
    unfold habPotQ
    rw [lintegral_const_mul' _ _ h8, lintegral_add_left measurable_const, lintegral_const,
      measure_univ, mul_one, lintegral_finsetSum (f := fun j U => hd j τ U) _
        fun j _ => measurable_habXdotHat_rot_U τ F (continuous_habPotPsi hg j).measurable]
  simp_rw [hinner]
  have hHm : ∀ j, Measurable fun τ => ∫⁻ U, hd j τ U ∂rotRho := fun j =>
    (hjm j).lintegral_prod_right'
  rw [lintegral_const_mul' _ _ h8, lintegral_add_left hf,
    lintegral_finsetSum _ fun j _ => hHm j]
  have hfI : ∫⁻ τ in Icc M (2 * M), f τ ≤
      ((ENNReal.ofReal M)⁻¹ * KA + KB) * ENNReal.ofReal M := by
    calc ∫⁻ τ in Icc M (2 * M), f τ
        ≤ ∫⁻ τ in Icc M (2 * M), ((ENNReal.ofReal M)⁻¹ * KA + KB) :=
          setLIntegral_mono measurable_const fun τ hτ => by
            simp only [f]
            gcongr
            exact hτ.1
      _ = _ := by rw [setLIntegral_const, volume_Icc_two_mul]
  have hM0 : ENNReal.ofReal M ≠ 0 := by simpa using hM
  have havg : ∀ j, (ENNReal.ofReal M)⁻¹ * ∫⁻ τ in Icc M (2 * M), ∫⁻ U, hd j τ U ∂rotRho ≤
      (ENNReal.ofReal (221184 / π) + 2) *
        ∫⁻ ξ, ‖𝓕 (fun x => (habCompR g j x : ℂ)) ξ‖ₑ ^ 2 := by
    intro j
    rw [← habXdotAvg_eq_rot M F (continuous_habPotPsi hg j).measurable]
    exact habXdotAvg_habPotPsi_le hM F hg j
  calc (ENNReal.ofReal M)⁻¹ * (8 * ((∫⁻ τ in Icc M (2 * M), f τ) +
        ∑ j, ∫⁻ τ in Icc M (2 * M), ∫⁻ U, hd j τ U ∂rotRho))
      ≤ (ENNReal.ofReal M)⁻¹ * (8 * (((ENNReal.ofReal M)⁻¹ * KA + KB) * ENNReal.ofReal M +
        ∑ j, ∫⁻ τ in Icc M (2 * M), ∫⁻ U, hd j τ U ∂rotRho)) :=
        mul_le_mul' le_rfl (mul_le_mul' le_rfl (add_le_add hfI le_rfl))
    _ = 8 * (((ENNReal.ofReal M)⁻¹ * KA + KB) * (ENNReal.ofReal M * (ENNReal.ofReal M)⁻¹) +
        ∑ j, (ENNReal.ofReal M)⁻¹ * ∫⁻ τ in Icc M (2 * M), ∫⁻ U, hd j τ U ∂rotRho) := by
        rw [← Finset.mul_sum]; ring
    _ ≤ 8 * (((ENNReal.ofReal M)⁻¹ * KA + KB) * 1 + ∑ j, (ENNReal.ofReal (221184 / π) + 2) *
        ∫⁻ ξ, ‖𝓕 (fun x => (habCompR g j x : ℂ)) ξ‖ₑ ^ 2) := by
        rw [ENNReal.mul_inv_cancel hM0 ENNReal.ofReal_ne_top]
        exact mul_le_mul' le_rfl (add_le_add le_rfl (Finset.sum_le_sum fun j _ => havg j))
    _ = _ := by rw [mul_one, ← Finset.mul_sum]

end Average

/-! ## Section 5: from the majorant constant to `Q`, and finiteness of the good part -/

section Constants

/-- `‖Φ‖²_{X^{-1/2}} ≤ τ⁻¹ ‖Φ‖₂²`. -/
theorem habXHat_neg_half_le_inv {τ : ℝ} (hτ : 0 < τ) (F : HabFrame) (Φ : R3 → ℂ) :
    habXHat τ F (-(1 / 2)) Φ ≤ (ENNReal.ofReal τ)⁻¹ * ∫⁻ ξ, ‖Φ ξ‖ₑ ^ 2 := by
  have h0 : ENNReal.ofReal τ ≠ 0 := by simpa using hτ
  calc habXHat τ F (-(1 / 2)) Φ
      = (ENNReal.ofReal τ)⁻¹ * (ENNReal.ofReal τ * habXHat τ F (-(1 / 2)) Φ) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel h0 ENNReal.ofReal_ne_top, one_mul]
    _ ≤ _ := by gcongr; exact habXHat_neg_half_le_L2 hτ F Φ

/-- The good-part constant `KA = ‖𝓕|a'|²‖₂² + ∑ⱼ ‖habPotPsi a' j‖₂²`. -/
def habKA (a' : R3 → R3) : ℝ≥0∞ :=
  (∫⁻ ξ, ‖𝓕 (fun x => ((‖a' x‖ ^ 2 : ℝ) : ℂ)) ξ‖ₑ ^ 2) + ∑ j, ∫⁻ ξ, ‖habPotPsi a' j ξ‖ₑ ^ 2

/-- The Hölder-part constant `KB = (‖a - a'‖₂ ‖|a| + |a'|‖₃ C)²`. -/
def habPotKB (a a' : R3 → R3) (C : ℝ≥0∞) : ℝ≥0∞ :=
  (eLpNorm (a - a') 2 volume * eLpNorm (fun x => ‖a x‖ + ‖a' x‖) 3 volume * C) ^ 2

theorem habPotMaj_le (τ : ℝ) (hτ : 0 < τ) (G : HabFrame) (a a' : R3 → R3) (C : ℝ≥0∞) :
    habPotMaj τ G a a' C ≤ (ENNReal.ofReal τ)⁻¹ * habKA a' + habPotKB a a' C +
      ∑ j, habXdotHat τ G (-(1 / 2)) (habPotPsi (a - a') j) := by
  unfold habPotMaj habKA habPotKB
  gcongr
  rw [mul_add, Finset.mul_sum]
  exact add_le_add (habXHat_neg_half_le_inv hτ G _)
    (Finset.sum_le_sum fun j _ => habXHat_neg_half_le_inv hτ G _)

/-- **(21), pointwise form.** For `τ > 0` and any rotation, the potential ratio of `a` is bounded
by the explicit measurable majorant `habPotQ` built from an approximant `a'`. -/
theorem habPotRatio_le_habPotQ {τ : ℝ} (hτ : 0 < τ) (F : HabFrame) (U : Rot) {a a' : R3 → R3}
    (ha1 : Integrable a) (ha2 : MemLp a 2) (ha'1 : Integrable a') (ha'2 : MemLp a' 2)
    (hh'2 : MemLp (fun x => ‖a' x‖ ^ 2) 2) {C : ℝ≥0∞}
    (hC : ∀ u : 𝓢(R3, ℂ),
      eLpNorm (⇑u) 6 volume ≤ C * habX τ (F.map (rotU U)) (1 / 2) u ^ (1 / 2 : ℝ)) :
    habPotRatio τ (F.map (rotU U)) a ≤ habPotQ τ F U (habKA a') (habPotKB a a' C) (a - a') :=
  (habPotRatio_le_maj hτ _ ha1 ha2 ha'1 ha'2 hh'2 hC).trans
    (mul_le_mul' le_rfl (habPotMaj_le τ hτ _ a a' C))

/-- `∫ |𝓕 f|² < ∞` for `f ∈ L¹ ∩ L²`. -/
theorem lintegral_fourier_sq_ne_top {f : R3 → ℂ} (hf1 : Integrable f) (hf2 : MemLp f 2) :
    ∫⁻ ξ, ‖𝓕 f ξ‖ₑ ^ 2 ≠ ⊤ := by
  have h := FourierPlancherelL1L2.memLp_two_fourier hf1 hf2
  rw [← eLpNorm_two_sq_eq h.aestronglyMeasurable]
  exact ENNReal.pow_ne_top h.eLpNorm_ne_top

/-- For a smooth compactly supported `a'`, `‖habPotPsi a' j‖₂ < ∞` (it is `-𝓕(∂ⱼ a'ⱼ)`). -/
theorem lintegral_habPotPsi_sq_ne_top {a' : R3 → R3} (hs : ContDiff ℝ ∞ a')
    (hc : HasCompactSupport a') (j : Fin 3) :
    ∫⁻ ξ, ‖habPotPsi a' j ξ‖ₑ ^ 2 ≠ ⊤ := by
  set L : R3 →L[ℝ] ℂ := Complex.ofRealCLM.comp (EuclideanSpace.proj j : R3 →L[ℝ] ℝ)
  have hφs : ContDiff ℝ ∞ (fun x => L (a' x)) := L.contDiff.comp hs
  have hφc : HasCompactSupport (fun x => L (a' x)) := hc.comp_left (g := L) (map_zero L)
  set φ : 𝓢(R3, ℂ) := hφc.toSchwartzMap hφs
  have hφ : ∀ x, φ x = (habCompR a' j x : ℂ) := fun x => rfl
  set m : R3 := EuclideanSpace.single j 1
  set D : 𝓢(R3, ℂ) := 𝓕 (LineDeriv.lineDerivOp m φ)
  have hpt : ∀ ξ, ‖habPotPsi a' j ξ‖ₑ = ‖D ξ‖ₑ := by
    intro ξ
    have e1 : D ξ = (2 * π * Complex.I) * (inner ℝ ξ m : ℝ) * (𝓕 φ : 𝓢(R3, ℂ)) ξ :=
      fourier_fderiv_schwartz φ m ξ
    have e2 : (𝓕 φ : 𝓢(R3, ℂ)) ξ = 𝓕 (fun x => (habCompR a' j x : ℂ)) ξ := rfl
    rw [e1, e2, habPotPsi]
    simp only [eNorm_mul, RCLike.eNorm_conj, m]
  simp_rw [hpt]
  rw [← eLpNorm_two_sq_eq D.continuous.aestronglyMeasurable]
  exact ENNReal.pow_ne_top (D.memLp 2).eLpNorm_ne_top

theorem habKA_ne_top {a' : R3 → R3} (hs : ContDiff ℝ ∞ a') (hc : HasCompactSupport a') :
    habKA a' ≠ ⊤ := by
  have hcont : Continuous a' := hs.continuous
  have hq : Continuous fun x => ((‖a' x‖ ^ 2 : ℝ) : ℂ) := by fun_prop
  have hqc : HasCompactSupport fun x => ((‖a' x‖ ^ 2 : ℝ) : ℂ) :=
    hc.comp_left (g := fun v : R3 => ((‖v‖ ^ 2 : ℝ) : ℂ)) (by simp)
  unfold habKA
  refine ENNReal.add_ne_top.2 ⟨lintegral_fourier_sq_ne_top (hq.integrable_of_hasCompactSupport hqc)
    (hq.memLp_of_hasCompactSupport hqc), ?_⟩
  exact ENNReal.sum_ne_top.2 fun j _ => lintegral_habPotPsi_sq_ne_top hs hc j

end Constants

/-! ## Section 6: smooth compactly supported approximants with support control -/

section Approx

/-- A smooth compactly supported approximant of `a ∈ L³` (supported in `‖x‖ ≤ R`) that is
`ε`-close in `L³` and `C_R ε`-close in `L²`: approximate in `L³` (`exist_eLpNorm_sub_le`) and
multiply by a smooth cutoff equal to `1` on the support of `a`. -/
theorem exists_habApprox {a : R3 → R3} (ha : MemLp a 3) {R : ℝ} (hR : ∀ x, R < ‖x‖ → a x = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ a' : R3 → R3, ContDiff ℝ ∞ a' ∧ HasCompactSupport a' ∧
      eLpNorm (a - a') 3 volume ≤ ENNReal.ofReal ε ∧
      eLpNorm (a - a') 2 volume ≤
        volume (Metric.ball (0 : R3) (|R| + 2)) ^ (1 / 2 - 1 / 3 : ℝ) * ENNReal.ofReal ε := by
  obtain ⟨φ, hφc, hφs, hφ⟩ := ha.exist_eLpNorm_sub_le (p := 3) (by norm_num) (by norm_num) hε
  let b : ContDiffBump (0 : R3) := ⟨|R| + 1, |R| + 2, by positivity, by linarith⟩
  set a' : R3 → R3 := fun x => b x • φ x with ha'_def
  have hbs : ContDiff ℝ ∞ (⇑b) := b.contDiff
  have hs : ContDiff ℝ ∞ a' := hbs.smul hφs
  have hc : HasCompactSupport a' := hφc.smul_left (f := ⇑b)
  have hkey : ∀ x, a x - a' x = b x • (a x - φ x) := by
    intro x
    by_cases hx : ‖x‖ ≤ |R| + 1
    · have h1 : b x = 1 := b.one_of_mem_closedBall (by simpa using hx)
      simp [a', h1]
    · have h0 : a x = 0 := hR x (by have := le_abs_self R; push Not at hx; linarith)
      simp [a', h0]
  have hle : ∀ x, ‖(a - a') x‖ ≤ ‖(a - φ) x‖ := by
    intro x
    rw [Pi.sub_apply, Pi.sub_apply, hkey x, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg b.nonneg]
    exact mul_le_of_le_one_left (norm_nonneg _) b.le_one
  have hm : AEStronglyMeasurable (a - a') volume :=
    ha.aestronglyMeasurable.sub hs.continuous.aestronglyMeasurable
  have h3 : eLpNorm (a - a') 3 volume ≤ ENNReal.ofReal ε :=
    (eLpNorm_mono hm hle).trans hφ
  refine ⟨a', hs, hc, h3, ?_⟩
  set B := Metric.ball (0 : R3) (|R| + 2)
  have hsupp : Function.support (a - a') ⊆ B := by
    intro x hx
    by_contra hxB
    have hb0 : b x = 0 := by
      rw [← Function.notMem_support, b.support_eq]; exact hxB
    exact hx (by rw [Pi.sub_apply, hkey x, hb0, zero_smul])
  rw [← eLpNorm_restrict_eq_of_support_subset hm hsupp]
  have h23 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict B) (p := 2) (q := 3)
    (by norm_num) hm.restrict
  rw [Measure.restrict_apply_univ] at h23
  refine h23.trans ?_
  rw [mul_comm]
  have e : (1 / (2 : ℝ≥0∞).toReal - 1 / (3 : ℝ≥0∞).toReal) = (1 / 2 - 1 / 3 : ℝ) := by norm_num
  rw [e]
  gcongr
  exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans h3

/-- `a ∈ L³` with bounded support is in `L¹` and `L²`. -/
theorem memLp_of_memLp_three_of_support {a : R3 → R3} (ha : MemLp a 3) {R : ℝ}
    (hR : ∀ x, R < ‖x‖ → a x = 0) {p : ℝ≥0∞} (hp : p ≤ 3) : MemLp a p := by
  set B := Metric.closedBall (0 : R3) |R|
  have hsupp : Function.support a ⊆ B := by
    intro x hx
    by_contra hxB
    simp only [B, Metric.mem_closedBall, dist_zero_right, not_le] at hxB
    exact hx (hR x (lt_of_le_of_lt (le_abs_self R) hxB))
  have hfin : IsFiniteMeasure (volume.restrict B) := by
    have : volume B < ⊤ := measure_closedBall_lt_top
    exact isFiniteMeasure_restrict.2 this.ne
  have h3 : MemLp a 3 (volume.restrict B) := ha.restrict B
  have hpB : MemLp a p (volume.restrict B) := h3.mono_exponent hp
  have h := hpB.eLpNorm_lt_top
  rw [eLpNorm_restrict_eq_of_support_subset ha.aestronglyMeasurable hsupp] at h
  exact h

end Approx

/-! ## Section 7: Haberman's (21) in the form of `HabThm53`'s `P` -/

section Main

theorem lintegral_fourier_habCompR_sq_le {g : R3 → R3} (hg1 : Integrable g) (hg2 : MemLp g 2)
    (j : Fin 3) :
    ∫⁻ ξ, ‖𝓕 (fun x => (habCompR g j x : ℂ)) ξ‖ₑ ^ 2 ≤ eLpNorm g 2 volume ^ 2 := by
  have h1 : Integrable fun x => (habCompR g j x : ℂ) := (integrable_habCompR hg1 j).ofReal
  have h2 : MemLp (fun x => (habCompR g j x : ℂ)) 2 := (memLp_habCompR hg2 j).ofReal
  rw [← eLpNorm_two_sq_eq (continuous_fourier_of_integrable h1).aestronglyMeasurable,
    FourierPlancherelL1L2.eLpNorm_two_fourier h1 h2]
  gcongr
  refine eLpNorm_mono h2.aestronglyMeasurable fun x => ?_
  rw [Complex.norm_real]
  exact PiLp.norm_apply_le (g x) j

theorem eLpNorm_norm_add_norm_le {a a' : R3 → R3} (ha : AEStronglyMeasurable a)
    (ha' : AEStronglyMeasurable a') :
    eLpNorm (fun x => ‖a x‖ + ‖a' x‖) 3 volume ≤
      2 * eLpNorm a 3 volume + eLpNorm (a - a') 3 volume := by
  have h1 : eLpNorm (fun x => ‖a x‖ + ‖a' x‖) 3 volume ≤
      eLpNorm a 3 volume + eLpNorm a' 3 volume := by
    have := eLpNorm_add_le (p := 3) (μ := volume) (f := fun x => ‖a x‖) (g := fun x => ‖a' x‖)
      (by norm_num)
    rwa [eLpNorm_norm, eLpNorm_norm] at this
  have h2 : eLpNorm a' 3 volume ≤ eLpNorm a 3 volume + eLpNorm (a - a') 3 volume := by
    have e : a' = a - (a - a') := by abel
    calc eLpNorm a' 3 volume = eLpNorm (a - (a - a')) 3 volume := by rw [← e]
      _ ≤ _ := eLpNorm_sub_le (by norm_num)
  calc eLpNorm (fun x => ‖a x‖ + ‖a' x‖) 3 volume
      ≤ eLpNorm a 3 volume + (eLpNorm a 3 volume + eLpNorm (a - a') 3 volume) :=
        h1.trans (add_le_add le_rfl h2)
    _ = 2 * eLpNorm a 3 volume + eLpNorm (a - a') 3 volume := by ring

/-- **Haberman (21), Q2 + Q5.** For `a ∈ L³` vanishing outside a ball and every frame `F`, there is
a majorant `P τ U` of the potential ratio `habPotRatio τ (F.map (rotU U)) a` (all `τ > 0`),
measurable in `U` for each `τ`, whose dyadic `τ, U`-average tends to `0`. It is `P = ⨅ₙ Qₙ`
with `Qₙ` the explicit majorant (`habPotQ`) of the `1/(n+1)`-approximant (`exists_habApprox`). -/
theorem habPot_avg_tendsto {a : R3 → R3} (ha : MemLp a 3) {R : ℝ}
    (hR : ∀ x, R < ‖x‖ → a x = 0) (F : HabFrame) :
    ∃ P : ℝ → Rot → ℝ≥0∞, (∀ τ, Measurable (P τ)) ∧ Measurable (fun p : ℝ × Rot => P p.1 p.2) ∧
      (∀ τ, 0 < τ → ∀ U, habPotRatio τ (F.map (rotU U)) a ≤ P τ U) ∧
      Tendsto (fun M : ℝ => (ENNReal.ofReal M)⁻¹ *
        ∫⁻ τ in Icc M (2 * M), ∫⁻ U, P τ U ∂rotRho) atTop (𝓝 0) := by
  obtain ⟨C, hCt, hC⟩ := habLemma33_13
  have ha1 : Integrable a :=
    memLp_one_iff_integrable.1 (memLp_of_memLp_three_of_support ha hR (by norm_num))
  have ha2 : MemLp a 2 := memLp_of_memLp_three_of_support ha hR (by norm_num)
  have hap : ∀ n : ℕ, ∃ a' : R3 → R3, ContDiff ℝ ∞ a' ∧ HasCompactSupport a' ∧
      eLpNorm (a - a') 3 volume ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1)) ∧
      eLpNorm (a - a') 2 volume ≤ volume (Metric.ball (0 : R3) (|R| + 2)) ^ (1 / 2 - 1 / 3 : ℝ) *
        ENNReal.ofReal (1 / ((n : ℝ) + 1)) :=
    fun n => exists_habApprox ha hR (by positivity)
  choose A hAs hAc hA3 hA2 using hap
  have hAcont : ∀ n, Continuous (A n) := fun n => (hAs n).continuous
  have hA1 : ∀ n, Integrable (A n) := fun n => (hAcont n).integrable_of_hasCompactSupport (hAc n)
  have hAL2 : ∀ n, MemLp (A n) 2 := fun n => (hAcont n).memLp_of_hasCompactSupport (hAc n)
  have hAh : ∀ n, MemLp (fun x => ‖A n x‖ ^ 2) 2 := fun n => by
    have hq : Continuous fun x => ‖A n x‖ ^ 2 := by have := hAcont n; fun_prop
    exact hq.memLp_of_hasCompactSupport
      ((hAc n).comp_left (g := fun v : R3 => ‖v‖ ^ 2) (by simp))
  set Q : ℕ → ℝ → Rot → ℝ≥0∞ := fun n τ U =>
    habPotQ τ F U (habKA (A n)) (habPotKB a (A n) C) (a - A n)
  refine ⟨fun τ U => ⨅ n, Q n τ U, fun τ => Measurable.iInf fun n =>
    measurable_habPotQ τ F _ _ (ha1.sub (hA1 n)), Measurable.iInf fun n =>
    measurable_habPotQ_rot F _ _ (ha1.sub (hA1 n)), fun τ hτ U => le_iInf fun n =>
    habPotRatio_le_habPotQ hτ F U ha1 ha2 (hA1 n) (hAL2 n) (hAh n)
      (fun u => hC hτ (F.map (rotU U)) u), ?_⟩
  -- the bad part tends to `0` with `n`
  set V := volume (Metric.ball (0 : R3) (|R| + 2)) ^ (1 / 2 - 1 / 3 : ℝ)
  have hV : V ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) measure_ball_lt_top.ne
  set e : ℕ → ℝ≥0∞ := fun n => V * ENNReal.ofReal (1 / ((n : ℝ) + 1))
  set S' := 2 * eLpNorm a 3 volume + 1
  have hS' : S' ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (by norm_num)
    ha.eLpNorm_ne_top, ENNReal.one_ne_top⟩
  set cL := ENNReal.ofReal (221184 / π) + 2
  have hcL : cL ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, by norm_num⟩
  set bad : ℕ → ℝ≥0∞ := fun n => 8 * ((e n * S' * C) ^ 2 + cL * (3 * e n ^ 2))
  have he : Tendsto e atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      have := ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using this
    have := ENNReal.Tendsto.const_mul h0 (Or.inr hV)
    rwa [mul_zero] at this
  have hbad : Tendsto bad atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => (e n * S' * C) ^ 2) atTop (𝓝 0) := by
      have := ENNReal.Tendsto.pow (n := 2)
        (ENNReal.Tendsto.mul_const (ENNReal.Tendsto.mul_const he (Or.inr hS')) (Or.inr hCt))
      simpa using this
    have h2 : Tendsto (fun n => cL * (3 * e n ^ 2)) atTop (𝓝 0) := by
      have := ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul
        (ENNReal.Tendsto.pow (n := 2) he) (Or.inr (by norm_num : (3 : ℝ≥0∞) ≠ ⊤))) (Or.inr hcL)
      simpa using this
    have := ENNReal.Tendsto.const_mul (h1.add h2) (Or.inr (by norm_num : (8 : ℝ≥0∞) ≠ ⊤))
    simpa [bad] using this
  -- the bound for one approximant
  have hQn : ∀ n, ∀ M : ℝ, 0 < M → (ENNReal.ofReal M)⁻¹ *
      ∫⁻ τ in Icc M (2 * M), ∫⁻ U, Q n τ U ∂rotRho ≤
        8 * ((ENNReal.ofReal M)⁻¹ * habKA (A n)) + bad n := by
    intro n M hM
    have hg1 : Integrable (a - A n) := ha1.sub (hA1 n)
    have hg2 : MemLp (a - A n) 2 := ha2.sub (hAL2 n)
    refine (avg_habPotQ_le hM F _ _ hg1).trans ?_
    have hgS : eLpNorm (fun x => ‖a x‖ + ‖A n x‖) 3 volume ≤ S' :=
      (eLpNorm_norm_add_norm_le ha.aestronglyMeasurable (hAcont n).aestronglyMeasurable).trans
        (add_le_add le_rfl ((hA3 n).trans (by
          rw [ENNReal.ofReal_le_one]
          rw [div_le_one (by positivity)]
          have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          linarith)))
    have hKB : habPotKB a (A n) C ≤ (e n * S' * C) ^ 2 := by
      unfold habPotKB
      gcongr
      exact hA2 n
    have hsum : cL * ∑ j, ∫⁻ ξ, ‖𝓕 (fun x => (habCompR (a - A n) j x : ℂ)) ξ‖ₑ ^ 2 ≤
        cL * (3 * e n ^ 2) := by
      gcongr
      calc ∑ j, ∫⁻ ξ, ‖𝓕 (fun x => (habCompR (a - A n) j x : ℂ)) ξ‖ₑ ^ 2
          ≤ ∑ _j : Fin 3, e n ^ 2 := Finset.sum_le_sum fun j _ =>
            (lintegral_fourier_habCompR_sq_le hg1 hg2 j).trans (by gcongr; exact hA2 n)
        _ = 3 * e n ^ 2 := by simp
    calc 8 * ((ENNReal.ofReal M)⁻¹ * habKA (A n) + habPotKB a (A n) C + cL *
          ∑ j, ∫⁻ ξ, ‖𝓕 (fun x => (habCompR (a - A n) j x : ℂ)) ξ‖ₑ ^ 2)
        ≤ 8 * ((ENNReal.ofReal M)⁻¹ * habKA (A n) + (e n * S' * C) ^ 2 + cL * (3 * e n ^ 2)) := by
          gcongr
      _ = 8 * ((ENNReal.ofReal M)⁻¹ * habKA (A n)) + bad n := by simp only [bad]; ring
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  have hδ2 : 0 < δ / 2 := ENNReal.half_pos hδ.ne'
  obtain ⟨n, hn⟩ := (hbad.eventually (eventually_le_nhds hδ2)).exists
  have hM : Tendsto (fun M : ℝ => 8 * ((ENNReal.ofReal M)⁻¹ * habKA (A n))) atTop (𝓝 0) := by
    have hinv : Tendsto (fun M : ℝ => (ENNReal.ofReal M)⁻¹) atTop (𝓝 0) := by
      exact ENNReal.inv_top ▸ tendsto_inv_iff.2 ENNReal.tendsto_ofReal_atTop
    have := ENNReal.Tendsto.const_mul (ENNReal.Tendsto.mul_const hinv
      (Or.inr (habKA_ne_top (hAs n) (hAc n)))) (Or.inr (by norm_num : (8 : ℝ≥0∞) ≠ ⊤))
    simpa using this
  filter_upwards [hM.eventually (eventually_le_nhds hδ2), eventually_gt_atTop 0] with M hM1 hM0
  calc (ENNReal.ofReal M)⁻¹ * ∫⁻ τ in Icc M (2 * M), ∫⁻ U, (⨅ n, Q n τ U) ∂rotRho
      ≤ (ENNReal.ofReal M)⁻¹ * ∫⁻ τ in Icc M (2 * M), ∫⁻ U, Q n τ U ∂rotRho := by
        gcongr with τ U
        exact iInf_le _ n
    _ ≤ 8 * ((ENNReal.ofReal M)⁻¹ * habKA (A n)) + bad n := hQn n M hM0
    _ ≤ δ / 2 + δ / 2 := add_le_add hM1 hn
    _ = δ := ENNReal.add_halves δ

/-- **(21) in `HabThm53`'s exact shape**: dyadic `M = 2^k`, for `τ ∈ [2^k, 2·2^k]`. -/
theorem habPot_dyadic {a : R3 → R3} (ha : MemLp a 3) {R : ℝ}
    (hR : ∀ x, R < ‖x‖ → a x = 0) (F : HabFrame) :
    ∃ P : ℝ → Rot → ℝ≥0∞, (∀ τ, Measurable (P τ)) ∧ Measurable (fun p : ℝ × Rot => P p.1 p.2) ∧
      (∀ (k : ℕ) (τ : ℝ), τ ∈ Icc ((2 : ℝ) ^ k) (2 * 2 ^ k) → ∀ U,
        habPotRatio τ (F.map (rotU U)) a ≤ P τ U) ∧
      Tendsto (fun k : ℕ => (ENNReal.ofReal (2 ^ k))⁻¹ *
        ∫⁻ τ in Icc ((2 : ℝ) ^ k) (2 * 2 ^ k), ∫⁻ U, P τ U ∂rotRho) atTop (𝓝 0) := by
  obtain ⟨P, hPm, hPj, hPle, hPt⟩ := habPot_avg_tendsto ha hR F
  refine ⟨P, hPm, hPj, fun k τ hτ U => hPle τ (lt_of_lt_of_le (by positivity) hτ.1) U, ?_⟩
  exact hPt.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)

/-- `(U F)ᶜ = U (Fᶜ)` for the negated frame. -/
theorem HabFrame.map_neg_eq (U : R3 ≃ₗᵢ[ℝ] R3) (F : HabFrame) : (F.map U).neg = F.neg.map U := by
  cases F
  simp only [HabFrame.map, HabFrame.neg, map_neg]

/-- The four potential ratios of `habRatioSum`. -/
def habPotRatioSum (τ : ℝ) (G : HabFrame) (a₁ a₂ : R3 → R3) : ℝ≥0∞ :=
  habPotRatio τ G a₁ + habPotRatio τ G.neg a₁ + (habPotRatio τ G a₂ + habPotRatio τ G.neg a₂)

/-- The four multiplier ratios of `habRatioSum`. -/
def habMulRatioSum (τ : ℝ) (G : HabFrame) (a₁ a₂ : R3 → R3) : ℝ≥0∞ :=
  habMulRatio τ G a₁ + habMulRatio τ G.neg a₁ + (habMulRatio τ G a₂ + habMulRatio τ G.neg a₂)

theorem habRatioSum_eq (τ : ℝ) (G : HabFrame) (a₁ a₂ : R3 → R3) :
    habRatioSum τ G a₁ a₂ = habPotRatioSum τ G a₁ a₂ + habMulRatioSum τ G a₁ a₂ := by
  unfold habRatioSum habPotRatioSum habMulRatioSum
  ring

/-- **(21) for both potentials and both frames `±ζ`**: the potential half of `HabThm53`. -/
theorem habPotSum_dyadic {a₁ a₂ : R3 → R3} (ha₁ : MemLp a₁ 3) (ha₂ : MemLp a₂ 3) {R : ℝ}
    (hR₁ : ∀ x, R < ‖x‖ → a₁ x = 0) (hR₂ : ∀ x, R < ‖x‖ → a₂ x = 0) (F : HabFrame) :
    ∃ P : ℝ → Rot → ℝ≥0∞, (∀ τ, Measurable (P τ)) ∧ Measurable (fun p : ℝ × Rot => P p.1 p.2) ∧
      (∀ (k : ℕ) (τ : ℝ), τ ∈ Icc ((2 : ℝ) ^ k) (2 * 2 ^ k) → ∀ U,
        habPotRatioSum τ (F.map (rotU U)) a₁ a₂ ≤ P τ U) ∧
      Tendsto (fun k : ℕ => (ENNReal.ofReal (2 ^ k))⁻¹ *
        ∫⁻ τ in Icc ((2 : ℝ) ^ k) (2 * 2 ^ k), ∫⁻ U, P τ U ∂rotRho) atTop (𝓝 0) := by
  obtain ⟨P1, -, hP1j, hP1, hT1⟩ := habPot_dyadic ha₁ hR₁ F
  obtain ⟨P2, -, hP2j, hP2, hT2⟩ := habPot_dyadic ha₁ hR₁ F.neg
  obtain ⟨P3, -, hP3j, hP3, hT3⟩ := habPot_dyadic ha₂ hR₂ F
  obtain ⟨P4, -, hP4j, hP4, hT4⟩ := habPot_dyadic ha₂ hR₂ F.neg
  have hj : Measurable fun p : ℝ × Rot => P1 p.1 p.2 + P2 p.1 p.2 + (P3 p.1 p.2 + P4 p.1 p.2) :=
    (hP1j.add hP2j).add (hP3j.add hP4j)
  refine ⟨fun τ U => P1 τ U + P2 τ U + (P3 τ U + P4 τ U), fun τ =>
    Measurable.comp (g := fun p : ℝ × Rot => P1 p.1 p.2 + P2 p.1 p.2 + (P3 p.1 p.2 + P4 p.1 p.2))
      (f := Prod.mk τ) hj measurable_prodMk_left, hj, fun k τ hτ U => ?_, ?_⟩
  · unfold habPotRatioSum
    rw [HabFrame.map_neg_eq]
    exact add_le_add (add_le_add (hP1 k τ hτ U) (hP2 k τ hτ U))
      (add_le_add (hP3 k τ hτ U) (hP4 k τ hτ U))
  · have hU : ∀ (Q : ℝ → Rot → ℝ≥0∞), Measurable (fun p : ℝ × Rot => Q p.1 p.2) →
        Measurable fun τ => ∫⁻ U, Q τ U ∂rotRho := fun Q hQ => hQ.lintegral_prod_right'
    have hUm : ∀ (Q : ℝ → Rot → ℝ≥0∞), Measurable (fun p : ℝ × Rot => Q p.1 p.2) → ∀ τ,
        Measurable fun U => Q τ U := fun Q hQ τ =>
      Measurable.comp (g := fun p : ℝ × Rot => Q p.1 p.2) (f := Prod.mk τ) hQ measurable_prodMk_left
    set av : (ℝ → Rot → ℝ≥0∞) → ℕ → ℝ≥0∞ := fun Q k => (ENNReal.ofReal (2 ^ k))⁻¹ *
      ∫⁻ τ in Icc ((2 : ℝ) ^ k) (2 * 2 ^ k), ∫⁻ U, Q τ U ∂rotRho with hav
    have e : ∀ k : ℕ, av (fun τ U => P1 τ U + P2 τ U + (P3 τ U + P4 τ U)) k =
        av P1 k + av P2 k + (av P3 k + av P4 k) := by
      intro k
      simp only [hav]
      have hin : ∀ τ, ∫⁻ U, (P1 τ U + P2 τ U + (P3 τ U + P4 τ U)) ∂rotRho =
          ∫⁻ U, P1 τ U ∂rotRho + ∫⁻ U, P2 τ U ∂rotRho +
            (∫⁻ U, P3 τ U ∂rotRho + ∫⁻ U, P4 τ U ∂rotRho) := by
        intro τ
        have m12 : Measurable fun U => P1 τ U + P2 τ U := (hUm P1 hP1j τ).add (hUm P2 hP2j τ)
        rw [lintegral_add_left m12, lintegral_add_left (hUm P1 hP1j τ),
          lintegral_add_left (hUm P3 hP3j τ)]
      simp_rw [hin]
      have m12 : Measurable fun τ => ∫⁻ U, P1 τ U ∂rotRho + ∫⁻ U, P2 τ U ∂rotRho :=
        (hU P1 hP1j).add (hU P2 hP2j)
      rw [lintegral_add_left m12, lintegral_add_left (hU P1 hP1j),
        lintegral_add_left (hU P3 hP3j)]
      ring
    change Tendsto (av (fun τ U => P1 τ U + P2 τ U + (P3 τ U + P4 τ U))) atTop (𝓝 0)
    have h4 : Tendsto (fun k => av P1 k + av P2 k + (av P3 k + av P4 k)) atTop (𝓝 0) := by
      have := (hT1.add hT2).add (hT3.add hT4)
      simp only [add_zero] at this
      exact this
    rwa [show av (fun τ U => P1 τ U + P2 τ U + (P3 τ U + P4 τ U)) =
      fun k => av P1 k + av P2 k + (av P3 k + av P4 k) from funext e]

end Main

end MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
