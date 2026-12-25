/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.W12RotationRecover3D
public import MathlibExt.Analysis.Scattering.W12LogRatioTest3D

/-!
# Theorem 1.4 for `W^{1,2}` conductivities, from averaged trace decay (RC1 rung R3e)

Chen–Jiang–Liu–Tao, arXiv:2612.17170v3, Theorem 1.4 (`n = 3`), CONDITIONAL on one named input:
`W12TraceDecay`, the conclusion of their Lemma 3.2 (averaged trace decay of the mollified
response), stated in `W12RotationRecover3D` and proved by a separate rung.

* `symK_lim_eq_habPotHat`: the limit symbol of the rotation test is Haberman's potential
  transform, `symK 0 |a|² a (-2π k) = q̂_a(k)`.
* `calderon_w12_of_traceDecay`: for `γ₁, γ₂ ∈ W^{1,2}` with `c ≤ γⱼ ≤ C`, `γⱼ = 1` off `B_R`,
  a cutoff `η` with `|η|² = 1` on `B_{R+1}` and an orthonormal frame `(F, e₃)`,
  `W12TraceDecay` for `hⱼ = ½ log γⱼ` gives `γ₁ = γ₂` a.e.
* `w12TraceDecay_self`: the named input holds for equal conductivities (it is not vacuous).

Chain: `symK_eq_of_traceDecay` (Lemma 3.4) ⇒ equal limit symbols ⇒ `q̂_{a₁} = q̂_{a₂}` ⇒
`ae_eq_of_habPotHat_eq_W12` (the `W^{1,2}` back end).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.W12CalderonCapstone3D

open MeasureTheory Filter Set Metric Real Topology
open scoped ENNReal _root_.InnerProductSpace ComplexConjugate

open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanCGOSobolev3D (unitE)
open MathlibExt.Analysis.Scattering.HabermanW13Calderon3D
open MathlibExt.Analysis.Scattering.HabermanLogRatioTest3D
open MathlibExt.Analysis.Scattering.W12FreeKernel3D
open MathlibExt.Analysis.Scattering.W12RotationLimit3D
open MathlibExt.Analysis.Scattering.W12RotationRecover3D
open MathlibExt.Analysis.Scattering.W12LogRatioTest3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! ## Section 1: the limit symbol is Haberman's potential transform -/

theorem inner_unitE (v : R3) (m : Fin 3) : inner ℝ v (unitE m) = v m := by
  simp [unitE, EuclideanSpace.inner_single_right]

theorem sum_mul_inner_unitE (v ξ : R3) : ∑ m, ξ m * inner ℝ v (unitE m) = inner ℝ v ξ := by
  simp only [inner_unitE]
  simp [PiLp.inner_apply, mul_comm]

theorem sum_inner_unitE_sq (v : R3) : ∑ m, (inner ℝ v (unitE m)) ^ 2 = ‖v‖ ^ 2 := by
  simp only [inner_unitE, EuclideanSpace.real_norm_sq_eq]

/-- `symK 0 V G` as one integral. -/
theorem symK_zero_eq_integral {V : R3 → ℂ} {G : Fin 3 → R3 → ℂ} (hV : Integrable V)
    (hG : ∀ m, Integrable (G m)) (ξ : R3) :
    symK (fun _ => 0) V G ξ = ∫ x, (-(Complex.I * ∑ m, ((ξ m : ℝ) : ℂ) * G m x) + V x) *
      Complex.exp (Complex.I * (inner ℝ ξ x : ℝ)) := by
  set E : R3 → ℂ := fun x => Complex.exp (Complex.I * (inner ℝ ξ x : ℝ))
  have hI : ∀ m, Integrable fun x => G m x * E x := fun m => integrable_pairFT_integrand (hG m) ξ
  have hVE : Integrable fun x => V x * E x := integrable_pairFT_integrand hV ξ
  have hS : Integrable fun x => ∑ m, ((ξ m : ℝ) : ℂ) * (G m x * E x) :=
    integrable_finsetSum _ fun m _ => (hI m).const_mul _
  have e : (fun x => (-(Complex.I * ∑ m, ((ξ m : ℝ) : ℂ) * G m x) + V x) * E x) =
      fun x => -(Complex.I * ∑ m, ((ξ m : ℝ) : ℂ) * (G m x * E x)) + V x * E x := by
    funext x
    simp only [add_mul, neg_mul, mul_assoc, Finset.sum_mul]
  have hA : Integrable fun x => -(Complex.I * ∑ m, ((ξ m : ℝ) : ℂ) * (G m x * E x)) :=
    (hS.const_mul Complex.I).neg
  rw [e, integral_add hA hVE, integral_neg, integral_const_mul,
    integral_finsetSum _ fun m _ => (hI m).const_mul _]
  simp only [integral_const_mul, symK, pairFT, zero_mul, integral_zero, mul_zero, zero_sub, E]

/-- **The limit symbol is Haberman's potential transform**: `symK 0 |a|² a (-2πk) = q̂_a(k)`. -/
theorem symK_lim_eq_habPotHat {a : R3 → R3} (hw : Integrable (limW a))
    (hg : ∀ m, Integrable (limG a m)) (k : R3) :
    symK (fun _ => 0) (limW a) (limG a) (-(2 * π) • k) = habPotHat a k := by
  rw [symK_zero_eq_integral hw hg, habPotHat]
  congr 1
  funext x
  have h1 : ∑ m, (((-(2 * π) • k) m : ℝ) : ℂ) * limG a m x =
      ((-(2 * π) * inner ℝ (a x) k : ℝ) : ℂ) := by
    simp only [limG, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
    congr 1
    rw [sum_mul_inner_unitE, inner_smul_right]
  have h2 : limW a x = ((‖a x‖ ^ 2 : ℝ) : ℂ) := by
    simp only [limW, sum_inner_unitE_sq]
  have h3 : Complex.exp (Complex.I * (inner ℝ (-(2 * π) • k) x : ℝ)) = planeWave k x := by
    rw [planeWave, real_inner_smul_left, real_inner_comm]
    congr 1
    push_cast
    ring
  rw [h1, h2, h3]
  push_cast
  ring

/-! ## Section 2: the named input is satisfiable -/

open MathlibExt.Analysis.Scattering.W12TraceIdentity3D
open MathlibExt.Analysis.Scattering.W12WindowLemma3D in
/-- Non-vacuity: for equal conductivities the response vanishes, so `W12TraceDecay` holds. -/
theorem w12TraceDecay_self {η : R3 → ℂ} (hη : Continuous η) (hηc : HasCompactSupport η)
    (h : R3 → ℝ) (F : HabFrame) (e3 : R3) : W12TraceDecay hη hηc h h F e3 := by
  have h0 : ∀ T τ F' e3', trNormQT hη hηc h h T τ F' e3' = 0 := by
    intro T τ F' e3'
    unfold trNormQT
    split_ifs with he
    · rw [trNormW_eq]
      simp [QT, trW, trB]
    · rfl
  unfold W12TraceDecay
  simp only [h0, dirAvg, lintegral_zero, avgT, mul_zero]
  exact tendsto_const_nhds

/-! ## Section 3: the conditional capstone -/

variable {γ₁ γ₂ : R3 → ℝ} {dγ₁ dγ₂ : R3 → R3} {c₁ C₁ c₂ C₂ R : ℝ}

/-- **Theorem 1.4 (`n = 3`), CONDITIONAL on `W12TraceDecay`** (Lemma 3.2's conclusion): two
`W^{1,2}` conductivities with `c ≤ γⱼ ≤ C`, `γⱼ = 1` off `B_R`, whose mollified response has
averaged trace decay, are equal a.e. -/
theorem calderon_w12_of_traceDecay (hγ₁ : HabConductivityW12 γ₁ dγ₁ c₁ C₁ R)
    (hγ₂ : HabConductivityW12 γ₂ dγ₂ c₂ C₂ R) {η : R3 → ℂ} (hη : Continuous η)
    (hηc : HasCompactSupport η) (hη1 : ∀ x, ‖x‖ ≤ R + 1 → conj (η x) * η x = 1)
    (F : HabFrame) {e3 : R3} (he3 : ‖e3‖ = 1) (h13 : inner ℝ F.e1 e3 = 0)
    (h23 : inner ℝ F.e2 e3 = 0)
    (hdecay : W12TraceDecay hη hηc (habF γ₁) (habF γ₂) F e3) :
    γ₁ =ᵐ[volume] γ₂ := by
  set B := habK c₁ C₁ + habK c₂ C₂
  have hB₁ : ∀ x, |habF γ₁ x| ≤ B := fun x =>
    (hγ₁.abs_habF_le x).trans (le_add_of_nonneg_right (habK_nonneg _ _))
  have hB₂ : ∀ x, |habF γ₂ x| ≤ B := fun x =>
    (hγ₂.abs_habF_le x).trans (le_add_of_nonneg_left (habK_nonneg _ _))
  have hA₁ := hγ₁.memLp_habA (p := 2) le_rfl
  have hA₂ := hγ₂.memLp_habA (p := 2) le_rfl
  have hsym := symK_eq_of_traceDecay hη hηc (hγ₁.memLp_habF 2) hB₁ hγ₁.habF_out
    (hγ₂.memLp_habF 2) hB₂ hγ₂.habF_out hη1 hγ₁.hasWeakGrad_habF hA₁ hγ₂.hasWeakGrad_habF hA₂
    F he3 h13 h23 hdecay
  have hq : habPotHat (habA γ₁ dγ₁) = habPotHat (habA γ₂ dγ₂) := by
    funext k
    rw [← symK_lim_eq_habPotHat (integrable_limW hA₁)
        (integrable_limG (hγ₁.memLp_habF 2) hγ₁.habF_out hγ₁.hasWeakGrad_habF hA₁),
      ← symK_lim_eq_habPotHat (integrable_limW hA₂)
        (integrable_limG (hγ₂.memLp_habF 2) hγ₂.habF_out hγ₂.hasWeakGrad_habF hA₂), hsym]
  exact ae_eq_of_habPotHat_eq_W12 hγ₁ hγ₂ hq

end MathlibExt.Analysis.Scattering.W12CalderonCapstone3D
