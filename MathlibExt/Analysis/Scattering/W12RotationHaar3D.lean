/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.W12RotationLimit3D
public import MathlibExt.Analysis.Scattering.W12WindowLemma3D

/-!
# The Haar step of the rotation test (RC1 rung R3c, part 3c-1)

Chen–Jiang–Liu–Tao, arXiv:2612.17170v3, end of the proof of Lemma 3.4, in abstract form.

Let `K T τ F e₃` be kernels whose circle-tested traces are bounded by a trace-norm-like
quantity `Φ T τ F e₃` (`hlink`), and which converge on the graph of `circMap (λ/τ)`, uniformly in
`τ ∈ [T, 2T]`, the frame and `θ`, to `k(λ b'(θ))` (`hlim`). If the averaged `Φ` decays
(`hdecay`, the shape of Lemma 3.2), then `k ≡ 0` (`symbol_eq_zero_of_traceDecay`).

Proof: test with `m = conj k(λ b'_U)`, so the tested trace tends to `∫ |k(λ b'_U)|²`; it is
also `≤ sup |k| · Φ`. Averaging over `τ` and `U ∈ O(3)` and letting `T → ∞` gives
`∫_U ∫_θ |k(λ U⁻¹ b'(θ))|² = 0`; continuity in `U` and full support of Haar measure give
`k(λ U⁻¹ e₃) = 0` for every `U` (at `θ = 2π`), and `O(3)` is transitive on the sphere
(`exists_rot_symm_apply_eq`, by a reflection).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.W12RotationHaar3D

open MeasureTheory Filter Set Real Topology
open scoped ENNReal _root_.InnerProductSpace ComplexConjugate

open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.W12SourceOps3D
open MathlibExt.Analysis.Scattering.W12RotationTest3D
open MathlibExt.Analysis.Scattering.W12RotationLimit3D
open MathlibExt.Analysis.Scattering.W12WindowLemma3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! ## Section 1: scalar lemmas -/

/-- A pointwise bound on `[T, 2T]` passes to the average `avgT`. -/
theorem le_avgT_of_forall {T : ℝ} (hT : 0 < T) {c a b : ℝ≥0∞} (ha : a ≠ ∞) {Ψ : ℝ → ℝ≥0∞}
    (h : ∀ τ ∈ Icc T (2 * T), c ≤ a * Ψ τ + b) : c ≤ a * avgT T Ψ + b := by
  have hvol : (volume : Measure ℝ) (Icc T (2 * T)) = ENNReal.ofReal T := by
    rw [Real.volume_Icc]; congr 1; ring
  have h1 : ∫⁻ _ in Icc T (2 * T), c ≤ ∫⁻ τ in Icc T (2 * T), (a * Ψ τ + b) :=
    lintegral_mono_ae ((ae_restrict_mem measurableSet_Icc).mono fun τ hτ => h τ hτ)
  rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ha, setLIntegral_const,
    setLIntegral_const, hvol] at h1
  have h0 : ENNReal.ofReal T ≠ 0 := (ENNReal.ofReal_pos.2 hT).ne'
  have ht : ENNReal.ofReal T ≠ ∞ := ENNReal.ofReal_ne_top
  unfold avgT
  generalize (∫⁻ τ in Icc T (2 * T), Ψ τ) = I at h1 ⊢
  generalize ENNReal.ofReal T = t at h0 ht h1 ⊢
  calc c = c * t * t⁻¹ := by
        rw [mul_assoc, ENNReal.mul_inv_cancel h0 ht, mul_one]
    _ ≤ (a * I + b * t) * t⁻¹ := by gcongr
    _ = a * (t⁻¹ * I) + b * (t * t⁻¹) := by ring
    _ = _ := by rw [ENNReal.mul_inv_cancel h0 ht, mul_one]

/-- `c ≤ M ε` for every `ε > 0` forces `c = 0`. -/
theorem eq_zero_of_le_mul_eps {c : ℝ≥0∞} {M : ℝ} (h : ∀ ε : ℝ, 0 < ε → c ≤ ENNReal.ofReal (M * ε)) :
    c = 0 := by
  have h1 : Tendsto (fun ε : ℝ => M * ε) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id (x := 𝓝 (0 : ℝ)))).const_mul M
  have h2 : Tendsto (fun ε : ℝ => ENNReal.ofReal (M * ε)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal h1
  exact le_antisymm (ge_of_tendsto h2 (eventually_nhdsWithin_of_forall fun ε hε => h ε hε))
    bot_le

/-! ## Section 2: rotations -/

theorem circB'_map (V : R3 ≃ₗᵢ[ℝ] R3) (F : HabFrame) (e3 : R3) (θ : ℝ) :
    circB' (F.map V) (V e3) θ = V (circB' F e3 θ) := by
  simp only [circB', HabFrame.map, map_add, map_smul]

theorem circB'_two_pi (F : HabFrame) (e3 : R3) : circB' F e3 (2 * π) = e3 := by
  simp [circB']

/-- **`O(3)` is transitive on the unit sphere**: `U⁻¹ e₃ = u` for some rotation `U`. -/
theorem exists_rot_symm_apply_eq {e3 u : R3} (h : ‖e3‖ = ‖u‖) :
    ∃ U : Rot, (rotU U).symm e3 = u := by
  set R : R3 ≃ₗᵢ[ℝ] R3 := Submodule.reflection (ℝ ∙ (e3 - u))ᗮ
  refine ⟨Unitary.linearIsometryEquiv.symm R.symm, ?_⟩
  have e : rotU (Unitary.linearIsometryEquiv.symm R.symm) = R.symm :=
    MulEquiv.apply_symm_apply _ _
  rw [e, LinearIsometryEquiv.symm_symm]
  exact Submodule.reflection_sub h

/-- The rotated frame stays orthonormal. -/
theorem map_orth (V : R3 ≃ₗᵢ[ℝ] R3) (F : HabFrame) {e3 : R3} (he3 : ‖e3‖ = 1)
    (h13 : inner ℝ F.e1 e3 = 0) (h23 : inner ℝ F.e2 e3 = 0) :
    ‖V e3‖ = 1 ∧ inner ℝ (F.map V).e1 (V e3) = 0 ∧ inner ℝ (F.map V).e2 (V e3) = 0 := by
  refine ⟨by rw [LinearIsometryEquiv.norm_map, he3], ?_, ?_⟩
  · simp only [HabFrame.map, LinearIsometryEquiv.inner_map_map, h13]
  · simp only [HabFrame.map, LinearIsometryEquiv.inner_map_map, h23]

/-! ## Section 3: the tested bound at one frame -/

section Abstract

variable {k : R3 → ℂ} {K : ℝ → ℝ → HabFrame → R3 → ℝ → ℝ → ℂ}
  {Φ : ℝ → ℝ → HabFrame → R3 → ℝ≥0∞}

/-- **The tested bound at one frame**: if the tested trace is bounded by `M Φ` and the kernel is
`ε`-close to `k(λ b')` on the graph, then `∫ |k(λ b')|² ≤ M Φ + M ε`. -/
theorem integral_sq_le_of_link (hk : Continuous k) {T τ : ℝ} {F : HabFrame} {e3 : R3}
    (he3 : ‖e3‖ = 1) (h23 : inner ℝ F.e2 e3 = 0) {lam M ε : ℝ}
    (hM : ∀ ξ : R3, ‖ξ‖ ≤ |lam| → ‖k ξ‖ ≤ M)
    (hlink : ∀ m : ℝ → ℂ, Continuous m → (∀ θ, ‖m θ‖ ≤ M) →
      Integrable (fun θ => m θ * K T τ F e3 (circMap (lam / τ) θ) θ) circleMeasure ∧
      ‖∫ θ, m θ * K T τ F e3 (circMap (lam / τ) θ) θ ∂circleMeasure‖ₑ ≤
        ENNReal.ofReal M * Φ T τ F e3)
    (hK : ∀ θ, ‖K T τ F e3 (circMap (lam / τ) θ) θ - k (lam • circB' F e3 θ)‖ ≤ ε) :
    ENNReal.ofReal (∫ θ, ‖k (lam • circB' F e3 θ)‖ ^ 2 ∂circleMeasure) ≤
      ENNReal.ofReal M * Φ T τ F e3 + ENNReal.ofReal (M * ε) := by
  set kk : ℝ → ℂ := fun θ => k (lam • circB' F e3 θ)
  set K' : ℝ → ℂ := fun θ => K T τ F e3 (circMap (lam / τ) θ) θ
  have hkk : Continuous kk := hk.comp ((continuous_circB' F e3).const_smul lam)
  have hbd : ∀ θ, ‖kk θ‖ ≤ M := fun θ => hM _ (by
    rw [norm_smul, norm_circB' F he3 h23, mul_one, Real.norm_eq_abs])
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hbd 0)
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans (hK 0)
  set m : ℝ → ℂ := fun θ => conj (kk θ)
  have hm : Continuous m := Complex.continuous_conj.comp hkk
  have hmb : ∀ θ, ‖m θ‖ ≤ M := fun θ => by simp only [m, RCLike.norm_conj]; exact hbd θ
  obtain ⟨hint, hb⟩ := hlink m hm hmb
  have hint2 : Integrable (fun θ => m θ * kk θ) circleMeasure :=
    Integrable.of_bound (hm.mul hkk).aestronglyMeasurable (M * M)
      (Eventually.of_forall fun θ => by
        rw [norm_mul]; exact mul_le_mul (hmb θ) (hbd θ) (norm_nonneg _) hM0)
  have e1 : (∫ θ, m θ * kk θ ∂circleMeasure) = ((∫ θ, ‖kk θ‖ ^ 2 ∂circleMeasure : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    congr 1
    funext θ
    simp only [m, Complex.conj_mul', Complex.ofReal_pow]
  have e2 : (∫ θ, m θ * kk θ ∂circleMeasure) =
      (∫ θ, m θ * K' θ ∂circleMeasure) - ∫ θ, (m θ * K' θ - m θ * kk θ) ∂circleMeasure := by
    rw [integral_sub hint hint2]; ring
  have hsmall : ‖∫ θ, (m θ * K' θ - m θ * kk θ) ∂circleMeasure‖ ≤ M * ε := by
    have := norm_integral_le_of_norm_le_const (μ := circleMeasure)
      (f := fun θ => m θ * K' θ - m θ * kk θ) (C := M * ε) (Eventually.of_forall fun θ => by
        rw [← mul_sub, norm_mul]
        exact mul_le_mul (hmb θ) (hK θ) (norm_nonneg _) hM0)
    simpa using this
  have hI0 : 0 ≤ ∫ θ, ‖kk θ‖ ^ 2 ∂circleMeasure := integral_nonneg fun θ => by positivity
  have hreal : ∫ θ, ‖kk θ‖ ^ 2 ∂circleMeasure ≤ ‖∫ θ, m θ * K' θ ∂circleMeasure‖ + M * ε := by
    have h1 : ∫ θ, ‖kk θ‖ ^ 2 ∂circleMeasure = ‖∫ θ, m θ * kk θ ∂circleMeasure‖ := by
      rw [e1, Complex.norm_real, Real.norm_of_nonneg hI0]
    rw [h1, e2]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl hsmall)
  calc ENNReal.ofReal (∫ θ, ‖kk θ‖ ^ 2 ∂circleMeasure)
      ≤ ENNReal.ofReal (‖∫ θ, m θ * K' θ ∂circleMeasure‖ + M * ε) := ENNReal.ofReal_le_ofReal hreal
    _ = ‖∫ θ, m θ * K' θ ∂circleMeasure‖ₑ + ENNReal.ofReal (M * ε) := by
        rw [ENNReal.ofReal_add (norm_nonneg _) (mul_nonneg hM0 hε0), ofReal_norm]
    _ ≤ _ := add_le_add hb le_rfl

/-! ## Section 4: continuity in the rotation and vanishing -/

/-- The rotated mean square `g(U) = ∫ |k(λ U⁻¹ b'(θ))|² dσ(θ)`. -/
def rotMeanSq (k : R3 → ℂ) (lam : ℝ) (F : HabFrame) (e3 : R3) (U : Rot) : ℝ :=
  ∫ θ, ‖k (lam • (rotU U).symm (circB' F e3 θ))‖ ^ 2 ∂circleMeasure

theorem continuous_rotU_symm_apply (x : R3) : Continuous fun U : Rot => (rotU U).symm x := by
  have hs : Continuous fun U : Rot => ((star U : Rot) : R3 →L[ℝ] R3) := by
    have : Continuous fun U : Rot => star (U : R3 →L[ℝ] R3) :=
      continuous_star.comp continuous_subtype_val
    simpa [Unitary.coe_star] using this
  simp only [rotU_symm_apply]
  exact hs.clm_apply continuous_const

theorem continuous_rot_integrand_θ (hk : Continuous k) (lam : ℝ) (F : HabFrame) (e3 : R3)
    (U : Rot) : Continuous fun θ => ‖k (lam • (rotU U).symm (circB' F e3 θ))‖ ^ 2 :=
  ((hk.comp (((rotU U).symm.continuous.comp (continuous_circB' F e3)).const_smul lam)).norm).pow 2

theorem continuous_rot_integrand_U (hk : Continuous k) (lam : ℝ) (F : HabFrame) (e3 : R3)
    (θ : ℝ) : Continuous fun U : Rot => ‖k (lam • (rotU U).symm (circB' F e3 θ))‖ ^ 2 :=
  ((hk.comp ((continuous_rotU_symm_apply _).const_smul lam)).norm).pow 2

theorem continuous_rotMeanSq (hk : Continuous k) (lam : ℝ) (F : HabFrame) {e3 : R3}
    (he3 : ‖e3‖ = 1) (h23 : inner ℝ F.e2 e3 = 0) : Continuous (rotMeanSq k lam F e3) := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : R3) |lam|).exists_bound_of_continuousOn hk.continuousOn
  have hθ := continuous_rot_integrand_θ hk lam F e3
  have hU := continuous_rot_integrand_U hk lam F e3
  unfold rotMeanSq
  refine continuous_of_dominated (bound := fun _ => M ^ 2) (fun U => (hθ U).aestronglyMeasurable)
    (fun U => ?_) (integrable_const _) (Eventually.of_forall hU)
  · refine Eventually.of_forall fun θ => ?_
    have hn : ‖k (lam • (rotU U).symm (circB' F e3 θ))‖ ≤ M := hM _ (by
      rw [mem_closedBall_zero_iff, norm_smul, LinearIsometryEquiv.norm_map,
        norm_circB' F he3 h23, mul_one, Real.norm_eq_abs])
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) hn 2

/-- If the rotated mean square vanishes, then `k(λ U⁻¹ e₃) = 0` (evaluate at `θ = 2π`). -/
theorem eq_zero_of_rotMeanSq_eq_zero (hk : Continuous k) {lam : ℝ} {F : HabFrame} {e3 : R3}
    (he3 : ‖e3‖ = 1) (h23 : inner ℝ F.e2 e3 = 0) {U : Rot} (h : rotMeanSq k lam F e3 U = 0) :
    k (lam • (rotU U).symm e3) = 0 := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : R3) |lam|).exists_bound_of_continuousOn hk.continuousOn
  have hc : Continuous fun θ => ‖k (lam • (rotU U).symm (circB' F e3 θ))‖ ^ 2 :=
    continuous_rot_integrand_θ hk lam F e3 U
  have hint : Integrable (fun θ => ‖k (lam • (rotU U).symm (circB' F e3 θ))‖ ^ 2) circleMeasure :=
    Integrable.of_bound hc.aestronglyMeasurable (M ^ 2) (Eventually.of_forall fun θ => by
      have hn : ‖k (lam • (rotU U).symm (circB' F e3 θ))‖ ≤ M := hM _ (by
        rw [mem_closedBall_zero_iff, norm_smul, LinearIsometryEquiv.norm_map,
          norm_circB' F he3 h23, mul_one, Real.norm_eq_abs])
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg _) hn 2)
  have hae := (integral_eq_zero_iff_of_nonneg (fun θ => by positivity) hint).1 h
  have hne : ENNReal.ofReal (1 / (2 * π)) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
  have hae' : (fun θ => ‖k (lam • (rotU U).symm (circB' F e3 θ))‖ ^ 2) =ᵐ[volume.restrict
      (Ioc 0 (2 * π))] (0 : ℝ → ℝ) := by
    unfold circleMeasure at hae
    exact (Measure.ae_ennreal_smul_measure_iff hne).1 hae
  have heq := Measure.eqOn_Ioc_of_ae_eq volume hae' hc.continuousOn continuousOn_const
    (show 2 * π ∈ Ioc 0 (2 * π) from ⟨by positivity, le_rfl⟩)
  simp only [circB'_two_pi, Pi.zero_apply] at heq
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 heq)

/-! ## Section 5: the Haar step -/

/-- **The Haar step of Lemma 3.4**: tested-trace bounds, uniform convergence of the kernels on the
rotation graphs, and decay of the `τ`- and `O(3)`-averaged trace norm force the limit symbol to
vanish identically. -/
theorem symbol_eq_zero_of_traceDecay (hk : Continuous k)
    (hlink : ∀ (T τ : ℝ) (F' : HabFrame) (e3' : R3), ‖e3'‖ = 1 → inner ℝ F'.e1 e3' = 0 →
      inner ℝ F'.e2 e3' = 0 → ∀ (m : ℝ → ℂ) (M : ℝ), Continuous m → (∀ θ, ‖m θ‖ ≤ M) →
      ∀ s : ℝ, Integrable (fun θ => m θ * K T τ F' e3' (circMap s θ) θ) circleMeasure ∧
        ‖∫ θ, m θ * K T τ F' e3' (circMap s θ) θ ∂circleMeasure‖ₑ ≤
          ENNReal.ofReal M * Φ T τ F' e3')
    (hlim : ∀ (lam ε : ℝ), 0 < ε → ∀ᶠ T in atTop, ∀ τ ∈ Icc T (2 * T), ∀ (F' : HabFrame)
      (e3' : R3), ‖e3'‖ = 1 → inner ℝ F'.e1 e3' = 0 → inner ℝ F'.e2 e3' = 0 → ∀ θ : ℝ,
        ‖K T τ F' e3' (circMap (lam / τ) θ) θ - k (lam • circB' F' e3' θ)‖ ≤ ε)
    (F : HabFrame) {e3 : R3} (he3 : ‖e3‖ = 1) (h13 : inner ℝ F.e1 e3 = 0)
    (h23 : inner ℝ F.e2 e3 = 0)
    (hdecay : Tendsto (fun T => avgT T (fun τ => dirAvg (Φ T τ) F e3)) atTop (𝓝 0)) :
    k = 0 := by
  -- Step 1: for every `λ`, the Haar mean of the rotated mean square vanishes.
  have hstep : ∀ lam : ℝ, ∀ U : Rot, rotMeanSq k lam F e3 U = 0 := by
    intro lam
    obtain ⟨M, hM⟩ :=
      (isCompact_closedBall (0 : R3) |lam|).exists_bound_of_continuousOn hk.continuousOn
    have hM' : ∀ ξ : R3, ‖ξ‖ ≤ |lam| → ‖k ξ‖ ≤ M := fun ξ hξ =>
      hM ξ (mem_closedBall_zero_iff.2 hξ)
    set c : ℝ≥0∞ := ∫⁻ U, ENNReal.ofReal (rotMeanSq k lam F e3 U) ∂rotRho
    have hc : c = 0 := by
      refine eq_zero_of_le_mul_eps (M := M) fun ε hε => ?_
      have hev : ∀ᶠ T in atTop, c ≤ ENNReal.ofReal M *
          avgT T (fun τ => dirAvg (Φ T τ) F e3) + ENNReal.ofReal (M * ε) := by
        filter_upwards [hlim lam ε hε, eventually_gt_atTop 0] with T hT hT0
        refine le_avgT_of_forall hT0 ENNReal.ofReal_ne_top fun τ hτ => ?_
        have hU : ∀ U : Rot, ENNReal.ofReal (rotMeanSq k lam F e3 U) ≤
            ENNReal.ofReal M * Φ T τ (F.map (rotU U).symm) ((rotU U).symm e3) +
              ENNReal.ofReal (M * ε) := by
          intro U
          obtain ⟨n1, o1, o2⟩ := map_orth (rotU U).symm F he3 h13 h23
          have := integral_sq_le_of_link (K := K) (Φ := Φ) hk n1 o2 hM'
            (fun m hm hmb => hlink T τ _ _ n1 o1 o2 m M hm hmb (lam / τ))
            (hT τ hτ _ _ n1 o1 o2)
          simpa only [rotMeanSq, circB'_map] using this
        calc c ≤ ∫⁻ U, (ENNReal.ofReal M * Φ T τ (F.map (rotU U).symm) ((rotU U).symm e3) +
              ENNReal.ofReal (M * ε)) ∂rotRho := lintegral_mono hU
          _ = ENNReal.ofReal M * dirAvg (Φ T τ) F e3 + ENNReal.ofReal (M * ε) := by
              rw [lintegral_add_right _ measurable_const,
                lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const, measure_univ,
                mul_one]
              rfl
      have hlim' : Tendsto (fun T => ENNReal.ofReal M * avgT T (fun τ => dirAvg (Φ T τ) F e3) +
          ENNReal.ofReal (M * ε)) atTop (𝓝 (ENNReal.ofReal M * 0 + ENNReal.ofReal (M * ε))) :=
        (ENNReal.Tendsto.const_mul hdecay (Or.inr ENNReal.ofReal_ne_top)).add tendsto_const_nhds
      rw [mul_zero, zero_add] at hlim'
      exact ge_of_tendsto hlim' hev
    have hgc := continuous_rotMeanSq hk lam F he3 h23
    have hmeas : Measurable fun U => ENNReal.ofReal (rotMeanSq k lam F e3 U) :=
      ENNReal.measurable_ofReal.comp hgc.measurable
    have hae := (lintegral_eq_zero_iff hmeas).1 hc
    have hall : (fun U => ENNReal.ofReal (rotMeanSq k lam F e3 U)) = fun _ => (0 : ℝ≥0∞) :=
      (Continuous.ae_eq_iff_eq rotRho (ENNReal.continuous_ofReal.comp hgc) continuous_const).1 hae
    intro U
    have h1 : ENNReal.ofReal (rotMeanSq k lam F e3 U) = 0 := congrFun hall U
    rw [ENNReal.ofReal_eq_zero] at h1
    exact le_antisymm h1 (integral_nonneg fun θ => by positivity)
  -- Step 2: every `ξ` is `λ U⁻¹ e₃`.
  funext ξ
  rcases eq_or_ne ξ 0 with rfl | hξ
  · have := eq_zero_of_rotMeanSq_eq_zero hk he3 h23 (hstep 0 1)
    simpa using this
  · have hn : ‖e3‖ = ‖‖ξ‖⁻¹ • ξ‖ := by
      rw [he3, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hξ)]
    obtain ⟨U, hU⟩ := exists_rot_symm_apply_eq hn
    have := eq_zero_of_rotMeanSq_eq_zero hk he3 h23 (hstep ‖ξ‖ U)
    rwa [hU, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hξ), one_smul] at this

end Abstract

end MathlibExt.Analysis.Scattering.W12RotationHaar3D
