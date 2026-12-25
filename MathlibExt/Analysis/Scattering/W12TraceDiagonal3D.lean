/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.W12FreeQRankOne3D

/-!
# The trace of `Z ∘ freeQ` is the kernel on a graph (RC1 rung R3c, part 1)

Chen–Jiang–Liu–Tao, arXiv:2612.17170v3, proof of Lemma 3.4 (`lem:step7d-w12`): for the rotation
test operators `(Z g)(θ) = m(θ) g(ρ θ)`, "the diagonal of the kernel of `Z Q_T`" is
`m(θ) K(ρ θ, θ)`, and its integral is the trace.

Here `Z` is any bounded operator on `Weights` that acts on the output plane waves of `freeQ` as a
multiplication-composition: `Z (uⱼ(x)) = m · (uⱼ(x) ∘ ρ)` a.e. (hypothesis `hZ`), with `m` bounded
measurable and `ρ` measurable. Then (`trW_freeQ_graph`)

  `trW (Z ∘ freeQ) = ∫ m(θ) K(ρ θ, θ) dσ(θ)`,   `K = freeKerQ` (output `θ'`, input `θ`),

and `θ ↦ m(θ) K(ρ θ, θ)` is integrable. The generic one-term statement is
`integral_inner_wave_graph` (Fubini on `ℝ³ × circle`).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.W12TraceDiagonal3D

open MeasureTheory Filter
open scoped ENNReal _root_.InnerProductSpace ComplexConjugate

open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D
open MathlibExt.Analysis.Scattering.HabermanCGOSobolev3D
open MathlibExt.Analysis.Scattering.W12PartialInverseOps3D
open MathlibExt.Analysis.Scattering.W12SourceOps3D
open MathlibExt.Analysis.Scattering.W12RealiseSol3D
open MathlibExt.Analysis.Scattering.W12FixedPointWeakEq3D
open MathlibExt.Analysis.Scattering.W12PairingExpand3D
open MathlibExt.Analysis.Scattering.W12PairingOps3D
open MathlibExt.Analysis.Scattering.W12FreeKernel3D
open MathlibExt.Analysis.Scattering.W12TraceIdentity3D
open MathlibExt.Analysis.Scattering.W12FreeQRankOne3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! ## Section 1: one term -/

section Term

variable {c : R3 → ℂ} {a b m : ℝ → ℂ} {k₁ k₂ : ℝ → R3} {ρ : ℝ → ℝ} {Ma Mb Mm : ℝ}

/-- The joint integrand `c(x) · a(θ) e^{i⟪k₁ θ, x⟫} · m(θ) b(ρθ) e^{i⟪k₂(ρθ), x⟫}`. -/
def graphF (c : R3 → ℂ) (a b m : ℝ → ℂ) (k₁ k₂ : ℝ → R3) (ρ : ℝ → ℝ) (p : R3 × ℝ) : ℂ :=
  c p.1 * (a p.2 * pw (k₁ p.2) p.1 * (m p.2 * (b (ρ p.2) * pw (k₂ (ρ p.2)) p.1)))

theorem integrable_graphF (hc : Integrable c) (ha : Continuous a) (hMa : ∀ θ, ‖a θ‖ ≤ Ma)
    (hb : Continuous b) (hMb : ∀ θ, ‖b θ‖ ≤ Mb) (hm : AEStronglyMeasurable m circleMeasure)
    (hMm : ∀ θ, ‖m θ‖ ≤ Mm) (hk₁ : Continuous k₁) (hk₂ : Continuous k₂) (hρ : Measurable ρ) :
    Integrable (graphF c a b m k₁ k₂ ρ) ((volume : Measure R3).prod circleMeasure) := by
  have hdom : Integrable (fun p : R3 × ℝ => ‖c p.1‖ * (Ma * (Mm * Mb)))
      ((volume : Measure R3).prod circleMeasure) :=
    hc.norm.mul_prod (integrable_const _)
  have h1 : Continuous fun p : R3 × ℝ => a p.2 * pw (k₁ p.2) p.1 := by
    unfold pw
    fun_prop
  have h2 : Measurable fun p : R3 × ℝ => b (ρ p.2) * pw (k₂ (ρ p.2)) p.1 := by
    have hg : Continuous fun q : R3 × ℝ => b q.2 * pw (k₂ q.2) q.1 := by
      unfold pw
      fun_prop
    exact hg.measurable.comp (measurable_fst.prodMk (hρ.comp measurable_snd))
  have hmeas : AEStronglyMeasurable (graphF c a b m k₁ k₂ ρ)
      ((volume : Measure R3).prod circleMeasure) :=
    hc.aestronglyMeasurable.comp_fst.mul (h1.aestronglyMeasurable.mul
      (hm.comp_snd.mul h2.aestronglyMeasurable))
  refine hdom.mono' hmeas (Eventually.of_forall fun p => ?_)
  simp only [graphF, norm_mul, norm_pw, mul_one]
  have hMa0 : 0 ≤ Ma := (norm_nonneg _).trans (hMa 0)
  have hMm0 : 0 ≤ Mm := (norm_nonneg _).trans (hMm 0)
  gcongr
  · exact hMa _
  · exact hMm _
  · exact hMb _

/-- **One term on the graph of `ρ`.** If `Z (b e^{i⟪k₂, x⟫}) = m · (b e^{i⟪k₂, x⟫} ∘ ρ)` a.e., then
`∫ c(x) ⟪conj(a e^{i⟪k₁, x⟫}), Z (b e^{i⟪k₂, x⟫})⟫ dx = ∫ m(θ) a(θ) b(ρθ) ĉ(k₁ θ + k₂ (ρθ)) dσ`,
and the right side is integrable. -/
theorem integral_inner_wave_graph (hc : Integrable c) (ha : Continuous a) (hMa : ∀ θ, ‖a θ‖ ≤ Ma)
    (hb : Continuous b) (hMb : ∀ θ, ‖b θ‖ ≤ Mb) (hm : AEStronglyMeasurable m circleMeasure)
    (hMm : ∀ θ, ‖m θ‖ ≤ Mm) (hk₁ : Continuous k₁) (hk₂ : Continuous k₂) (hρ : Measurable ρ)
    (Z : Weights →L[ℂ] Weights)
    (hZ : ∀ x, (Z (waveU b k₂ x) : ℝ → ℂ) =ᵐ[circleMeasure]
      fun θ => m θ * (b (ρ θ) * pw (k₂ (ρ θ)) x)) :
    Integrable (fun θ => m θ * (a θ * b (ρ θ)) * pairFT c (k₁ θ + k₂ (ρ θ))) circleMeasure ∧
      ∫ x, c x * ⟪waveV a k₁ x, Z (waveU b k₂ x)⟫_ℂ =
        ∫ θ, m θ * (a θ * b (ρ θ)) * pairFT c (k₁ θ + k₂ (ρ θ)) ∂circleMeasure := by
  have hF := integrable_graphF hc ha hMa hb hMb hm hMm hk₁ hk₂ hρ
  have hx : ∀ x, c x * ⟪waveV a k₁ x, Z (waveU b k₂ x)⟫_ℂ =
      ∫ θ, graphF c a b m k₁ k₂ ρ (x, θ) ∂circleMeasure := by
    intro x
    have hV : (waveV a k₁ x : ℝ → ℂ) =ᵐ[circleMeasure] fun θ => conj (a θ * pw (k₁ θ) x) :=
      coeFn_toW (f := fun θ => conj (a θ * pw (k₁ θ) x))
        (Complex.continuous_conj.comp (ha.mul (continuous_pw_comp hk₁ x)))
        (fun θ => by rw [Complex.norm_conj]; exact bound_wave hMa x θ)
    rw [MeasureTheory.L2.inner_def, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hV, hZ x] with θ h1 h2
    rw [h1, h2, RCLike.inner_apply, Complex.conj_conj, graphF]
    ring
  have hz : ∀ θ, ∫ x : R3, graphF c a b m k₁ k₂ ρ (x, θ) =
      m θ * (a θ * b (ρ θ)) * pairFT c (k₁ θ + k₂ (ρ θ)) := by
    intro θ
    rw [pairFT, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [graphF, pw, inner_add_left, Complex.ofReal_add, mul_add, Complex.exp_add]
    ring
  refine ⟨hF.integral_prod_right.congr (Eventually.of_forall hz), ?_⟩
  calc ∫ x, c x * ⟪waveV a k₁ x, Z (waveU b k₂ x)⟫_ℂ
      = ∫ x : R3, ∫ θ, graphF c a b m k₁ k₂ ρ (x, θ) ∂circleMeasure :=
        integral_congr_ae (Eventually.of_forall hx)
    _ = ∫ θ, (∫ x : R3, graphF c a b m k₁ k₂ ρ (x, θ)) ∂circleMeasure :=
        integral_integral_swap (f := fun x θ => graphF c a b m k₁ k₂ ρ (x, θ)) hF
    _ = _ := integral_congr_ae (Eventually.of_forall hz)

end Term

theorem pairFT_neg (s : R3 → ℂ) (ξ : R3) : pairFT (fun x => -s x) ξ = -pairFT s ξ := by
  rw [pairFT, pairFT, ← integral_neg]
  simp only [neg_mul]

/-! ## Section 2: `freeQ` -/

section FreeQ

variable {τ : ℝ} (F : HabFrame) {η : R3 → ℂ} (hη : Continuous η)
  (hηc : HasCompactSupport η) {e3 : R3} (he3 : ‖e3‖ = 1)
  (r V : Lp ℂ ∞ (volume : Measure R3)) (G : Fin 3 → Lp ℂ ∞ (volume : Measure R3))
  (hηr : ∀ᵐ x ∂(volume : Measure R3),
      conj (η x) * η x = 1 ∨ (r x = 0 ∧ V x = 0 ∧ ∀ m, G m x = 0))
  (hr : Integrable (fun x => r x)) (hV : Integrable (fun x => V x))
  (hG : ∀ m, Integrable (fun x => G m x))
  {m : ℝ → ℂ} {Mm : ℝ} (hm : AEStronglyMeasurable m circleMeasure) (hMm : ∀ θ, ‖m θ‖ ≤ Mm)
  {ρ : ℝ → ℝ} (hρ : Measurable ρ)

include hηr hr hV hG hm hMm hρ in
/-- **The trace of `Z ∘ freeQ` is the kernel on the graph of `ρ`**: if `Z` acts on every output
wave of `freeQ` as `g ↦ m · (g ∘ ρ)`, then `trW (Z ∘ freeQ) = ∫ m(θ) K(ρ θ, θ) dσ(θ)`, with
`K = freeKerQ`, and the integrand is integrable. -/
theorem trW_freeQ_graph (Z : Weights →L[ℂ] Weights)
    (hZ : ∀ j x, (Z (uQ τ F e3 j x) : ℝ → ℂ) =ᵐ[circleMeasure]
      fun θ => m θ * (bJ (habZeta τ F) (circleFreq τ F.neg e3) j (ρ θ) *
        pw (circleFreq τ F.neg e3 (ρ θ)) x)) :
    Integrable (fun θ => m θ * freeKerQ τ F e3 (fun x => r x) (fun x => V x)
        (fun m x => G m x) (ρ θ) θ) circleMeasure ∧
      trW (Z ∘L freeQ (τ := τ) F hη hηc he3 r V G) =
        ∫ θ, m θ * freeKerQ τ F e3 (fun x => r x) (fun x => V x) (fun m x => G m x) (ρ θ) θ
          ∂circleMeasure := by
  have hk₁ := continuous_circleFreq τ F e3
  have hk₂ := continuous_circleFreq τ F.neg e3
  have hterm := fun j : J10 => integral_inner_wave_graph (integrable_cJ hr hV hG j)
    (continuous_aJ hk₁ j) (norm_aJ_free_le F he3 j) (continuous_bJ hk₂ j)
    (norm_bJ_free_le F he3 j) hm hMm hk₁ hk₂ hρ Z (hZ j)
  have hsum : ∀ θ, m θ * freeKerQ τ F e3 (fun x => r x) (fun x => V x) (fun m x => G m x) (ρ θ) θ
      = ∑ j, m θ * (aJ (habZeta τ F) (circleFreq τ F e3) j θ *
          bJ (habZeta τ F) (circleFreq τ F.neg e3) j (ρ θ)) *
          pairFT (cQ r V G j) (circleFreq τ F e3 θ + circleFreq τ F.neg e3 (ρ θ)) := by
    intro θ
    simp only [freeKerQ, pairKer, cQ, cJ, aJ, bJ, Fintype.sum_sum_type, Sum.elim_inl,
      Sum.elim_inr, Fintype.univ_unit, Finset.sum_singleton, Fin.sum_univ_three, pairFT_neg]
    ring
  have hint : Integrable (fun θ => m θ * freeKerQ τ F e3 (fun x => r x) (fun x => V x)
      (fun m x => G m x) (ρ θ) θ) circleMeasure := by
    simp only [hsum]
    exact integrable_finsetSum _ fun j _ => (hterm j).1
  refine ⟨hint, ?_⟩
  rw [(trace_freeQ F hη hηc he3 r V G hηr hr hV hG Z).2]
  have e : ∀ j, ∫ x, cQ r V G j x * ⟪vQ τ F e3 j x, Z (uQ τ F e3 j x)⟫_ℂ =
      ∫ θ, m θ * (aJ (habZeta τ F) (circleFreq τ F e3) j θ *
          bJ (habZeta τ F) (circleFreq τ F.neg e3) j (ρ θ)) *
          pairFT (cQ r V G j) (circleFreq τ F e3 θ + circleFreq τ F.neg e3 (ρ θ)) ∂circleMeasure :=
    fun j => (hterm j).2
  have e' : ∀ j, Integrable (fun θ => m θ * (aJ (habZeta τ F) (circleFreq τ F e3) j θ *
      bJ (habZeta τ F) (circleFreq τ F.neg e3) j (ρ θ)) *
      pairFT (cQ r V G j) (circleFreq τ F e3 θ + circleFreq τ F.neg e3 (ρ θ))) circleMeasure :=
    fun j => (hterm j).1
  rw [Finset.sum_congr rfl fun j _ => e j, ← integral_finsetSum _ fun j _ => e' j]
  exact integral_congr_ae (Eventually.of_forall fun θ => (hsum θ).symm)

end FreeQ

end MathlibExt.Analysis.Scattering.W12TraceDiagonal3D
