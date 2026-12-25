/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.W12FixedPointWeakEq3D

/-!
# The conjugated weak form in physical variables (RC1 rung 1c, part 3b-iii)

Chen–Jiang–Liu–Tao, arXiv:2612.17170v3, proof of Proposition 2.7. Part 3b-i/ii
(`W12FixedPointWeakEq3D`) gave the conjugated weak equation `flatInt + rInt` on `ℝ³` against
smooth compactly supported tests `χ`. This file undoes the conjugation.

* `conjForm_physical`: for any locally integrable `u, ∂u` and the test `χ = e^{x·ζ} Θ`
  (`Θ` smooth, compactly supported, complex), with the Definition 2.2 coefficients
  `r = γχ_c² - 1`, `G = -γχ_c∇χ_c`, `V = γ|∇χ_c|²` and a realisation cut-off `η` with
  `|η| = 1` wherever a coefficient is nonzero,

    `flatInt χ u ∂u + rInt χ u ∂u = ∫ ∑ₘ γ ∂ₘ(χ_c Θ) (∂ₘχ_c W + χ_c ∂ₘW)`,

  where `W = e^{x·ζ} u` and `∂ₘW = e^{x·ζ}(∂ₘu + ζₘu)`: the conjugated form is the physical
  form `∫ γ ∇(χ_c W)·∇(χ_c Θ)`. Only the coefficient identities a.e. are used, so `γ, χ_c`
  need no regularity here.
* `integrable_cont_coef`: continuous compactly supported × `L^∞` × locally integrable is
  integrable (the integrability of every term of `flatInt, rInt`).
* `physical_eq_of_opT_eq_opSrc`: with `u = φ_g - Φ(𝒜 z)` (the difference of the plane-wave
  superposition and the realised fixed point), the physical form vanishes on every such test.

## Status

PARTIAL (RC1 rung 1c, part 3b-iii). Not yet done (`HANDOFF.md` of RC1): passing from the
tests `χ_c Θ` to box tests `1_Q e` (mollification, division by `χ_c > 0`), the real and
imaginary parts as `H1Box3` solutions (`IsConjSol`), and the pairing hypothesis `hpair`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.W12PhysicalWeakEq3D

open MeasureTheory Real Filter
open scoped ENNReal InnerProductSpace ComplexConjugate

open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D
open MathlibExt.Analysis.Scattering.HabermanCGOSobolev3D
open MathlibExt.Analysis.Scattering.HabermanCGOWeakSol3D
open MathlibExt.Analysis.Scattering.W12FixedPointWeakEq3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! ## Section 1: integrability -/

section Integrable

/-- An `L^∞` function is a.e. bounded by its `L^∞` norm. -/
theorem ae_norm_le_top (c : Lp ℂ ∞ (volume : Measure R3)) :
    ∀ᵐ x ∂(volume : Measure R3), ‖c x‖ ≤ (eLpNorm c ∞ volume).toReal := by
  filter_upwards [ae_le_eLpNormEssSup (f := (c : R3 → ℂ)) (μ := volume)] with x hx
  rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable c)] at hx
  calc ‖c x‖ = (‖c x‖ₑ).toReal := (toReal_eNorm _).symm
    _ ≤ _ := ENNReal.toReal_mono (Lp.eLpNorm_ne_top c) hx

/-- Continuous compactly supported times locally integrable is integrable. -/
theorem integrable_cont_mul {K f : R3 → ℂ} (hK : Continuous K) (hKc : HasCompactSupport K)
    (hf : LocallyIntegrable f volume) : Integrable (fun x => K x * f x) volume := by
  simpa only [smul_eq_mul] using hf.integrable_smul_left_of_hasCompactSupport hK hKc

/-- Continuous compactly supported × `L^∞` × locally integrable is integrable. -/
theorem integrable_cont_coef {K f : R3 → ℂ} (hK : Continuous K) (hKc : HasCompactSupport K)
    (c : Lp ℂ ∞ (volume : Measure R3)) (hf : LocallyIntegrable f volume) :
    Integrable (fun x => K x * (c x * f x)) volume := by
  have h := (integrable_cont_mul hK hKc hf).bdd_mul (Lp.aestronglyMeasurable c)
    (ae_norm_le_top c)
  exact h.congr (ae_of_all _ fun x => by ring)

/-- Splitting `flatInt + rInt` into one integral. -/
theorem integral_split {a b c d : Fin 3 → R3 → ℂ} {e : R3 → ℂ}
    (ha : ∀ m, Integrable (a m) volume) (hb : ∀ m, Integrable (b m) volume)
    (hc : ∀ m, Integrable (c m) volume) (hd : ∀ m, Integrable (d m) volume)
    (he : Integrable e volume) :
    (∑ m, ∫ x, a m x) + ((∑ m, ∫ x, b m x) - (∑ m, ((∫ x, c m x) + ∫ x, d m x)) + ∫ x, e x) =
      ∫ x, ((∑ m, a m x) + ((∑ m, b m x) - (∑ m, (c m x + d m x)) + e x)) := by
  have hs : ∀ f : Fin 3 → R3 → ℂ, (∀ m, Integrable (f m) volume) →
      Integrable (fun x => ∑ m, f m x) volume :=
    fun f hf => integrable_finsetSum _ fun m _ => hf m
  have hcd : ∀ m, Integrable (fun x => c m x + d m x) volume := fun m => (hc m).add (hd m)
  have hB := hs b hb
  have hCD := hs _ hcd
  have hBCD : Integrable (fun x => (∑ m, b m x) - ∑ m, (c m x + d m x)) volume := hB.sub hCD
  have hR : Integrable (fun x => (∑ m, b m x) - (∑ m, (c m x + d m x)) + e x) volume :=
    hBCD.add he
  rw [integral_add (hs a ha) hR, integral_add hBCD he, integral_sub hB hCD,
    integral_finsetSum _ fun m _ => ha m, integral_finsetSum _ fun m _ => hb m,
    integral_finsetSum _ fun m _ => hcd m]
  simp_rw [integral_add (hc _) (hd _)]

end Integrable

/-! ## Section 2: the physical form -/

section Physical

variable {τ : ℝ} {F : HabFrame}

/-- Cancelling the realisation cut-off `η` where `|η| = 1`, or where the coefficient is zero. -/
theorem eta_cancel {η w : ℂ} (h : conj η * η = 1 ∨ w = 0) (X Y : ℂ) :
    conj η * X * (w * (η * Y)) = X * (w * Y) := by
  rcases h with h | h
  · linear_combination X * w * Y * h
  · rw [h]; ring

/-- **The conjugated form in physical variables.** For the test `χ = e^{x·ζ} Θ` and the
Definition 2.2 coefficients, `flatInt + rInt` at `(u, ∂u)` is `∫ γ ∇(χ_c W)·∇(χ_c Θ)` with
`W = e^{x·ζ} u`, `∂ₘW = e^{x·ζ}(∂ₘu + ζₘu)`. -/
theorem conjForm_physical {u : R3 → ℂ} {du : Fin 3 → R3 → ℂ}
    (hu : LocallyIntegrable u volume) (hdu : ∀ m, LocallyIntegrable (du m) volume)
    (r V : Lp ℂ ∞ (volume : Measure R3)) (G : Fin 3 → Lp ℂ ∞ (volume : Measure R3))
    {η : R3 → ℂ} (hη : Continuous η) {γ χc : R3 → ℝ}
    (hcoef : ∀ᵐ x ∂(volume : Measure R3),
      r x = ((γ x * χc x ^ 2 - 1 : ℝ) : ℂ) ∧
      V x = ((γ x * ∑ m, (fderiv ℝ χc x (unitE m)) ^ 2 : ℝ) : ℂ) ∧
      ∀ m, G m x = ((-(γ x * χc x * fderiv ℝ χc x (unitE m)) : ℝ) : ℂ))
    (hηr : ∀ᵐ x ∂(volume : Measure R3),
      conj (η x) * η x = 1 ∨ (r x = 0 ∧ V x = 0 ∧ ∀ m, G m x = 0))
    {Θ : R3 → ℂ} (hΘ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Θ) (hΘc : HasCompactSupport Θ) :
    flatInt (habZeta τ F) (fun y => habCGOExp τ F y * Θ y) u du +
        rInt (habZeta τ F) r V G η (fun y => habCGOExp τ F y * Θ y) u du =
      ∫ x, ∑ m, (γ x : ℂ) *
        ((fderiv ℝ χc x (unitE m) : ℂ) * Θ x + (χc x : ℂ) * fderiv ℝ Θ x (unitE m)) *
        ((fderiv ℝ χc x (unitE m) : ℂ) * (habCGOExp τ F x * u x) +
          (χc x : ℂ) * (habCGOExp τ F x * (du m x + habZeta τ F m * u x))) := by
  set χ : R3 → ℂ := fun y => habCGOExp τ F y * Θ y with hχdef
  have hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ := contDiff_exp_mul hΘ
  have hχc : HasCompactSupport χ := hΘc.mul_left
  have hdχ := fun m : Fin 3 => continuous_fderiv_apply hχ (unitE m)
  have hdχc := fun m : Fin 3 => hasCompactSupport_fderiv_apply hχc (unitE m)
  have hcη : Continuous fun x => conj (η x) := Complex.continuous_conj.comp hη
  have hk : ∀ m : Fin 3, Continuous fun x => fderiv ℝ χ x (unitE m) - habZeta τ F m * χ x :=
    fun m => (hdχ m).sub (continuous_const.mul hχ.continuous)
  have hkc : ∀ m : Fin 3,
      HasCompactSupport fun x => fderiv ℝ χ x (unitE m) - habZeta τ F m * χ x :=
    fun m => (hdχc m).sub hχc.mul_left
  have hf : ∀ m, LocallyIntegrable (fun x => du m x + habZeta τ F m * u x) volume :=
    fun m => by
      have h2 : LocallyIntegrable (fun x => habZeta τ F m * u x) volume := hu.smul (habZeta τ F m)
      exact (hdu m).add h2
  -- every term is `K * (c * f)`, `K` continuous with compact support
  have wrap : ∀ {K : R3 → ℂ}, Continuous K →
      Continuous fun x => conj (η x) * K x * η x := fun hK => (hcη.mul hK).mul hη
  have wrapc : ∀ {K : R3 → ℂ}, HasCompactSupport K →
      HasCompactSupport fun x => conj (η x) * K x * η x := fun hK => hK.mul_left.mul_right
  unfold flatInt rInt
  rw [integral_split (fun m => integrable_cont_mul (hk m) (hkc m) (hf m))
    (fun m => (integrable_cont_coef (wrap (hk m)) (wrapc (hkc m)) r (hf m)).congr
      (ae_of_all _ fun x => by ring))
    (fun m => (integrable_cont_coef (wrap hχ.continuous) (wrapc hχc) (G m) (hdu m)).congr
      (ae_of_all _ fun x => by ring))
    (fun m => (integrable_cont_coef (wrap (hdχ m)) (wrapc (hdχc m)) (G m) hu).congr
      (ae_of_all _ fun x => by ring))
    ((integrable_cont_coef (wrap hχ.continuous) (wrapc hχc) V hu).congr
      (ae_of_all _ fun x => by ring))]
  refine integral_congr_ae ?_
  filter_upwards [hcoef, hηr] with x ⟨hr, hV, hG⟩ hη'
  have hr' : conj (η x) * η x = 1 ∨ r x = 0 := hη'.imp_right fun h => h.1
  have hV' : conj (η x) * η x = 1 ∨ V x = 0 := hη'.imp_right fun h => h.2.1
  have hG' : ∀ m, ∀ X Y : ℂ, conj (η x) * X * (G m x * (η x * Y)) = X * (G m x * Y) :=
    fun m => eta_cancel (hη'.imp_right fun h => h.2.2 m)
  simp only [eta_cancel hr', eta_cancel hV', hG']
  simp only [hr, hV, hG, hχdef, fderiv_exp_mul τ F (hΘ.differentiable (by simp)) x,
    Fin.sum_univ_three]
  push_cast
  ring

end Physical

/-! ## Section 3: the realised fixed point -/

section Fixed

open MathlibExt.Analysis.Scattering.W12PartialInverseOps3D
open MathlibExt.Analysis.Scattering.W12SourceOps3D
open MathlibExt.Analysis.Scattering.W12RealiseSol3D

local notation "L2" => Lp ℂ 2 (volume : Measure R3)

variable {τ : ℝ} {F : HabFrame} {Φ : HabXDotSp τ F → R3 → ℂ} {DΦ : R3 → HabXDotSp τ F → R3 → ℂ}

/-- The realised function `Φ ψ` is locally integrable. -/
theorem locInt_realise (hR : HabRealise6 τ F Φ DΦ) (ψ : HabXDotSp τ F) :
    LocallyIntegrable (Φ ψ) volume :=
  locInt_of_cut fun χ hχ hχc K hK h1 =>
    ((intF hR ψ (Complex.continuous_ofReal.comp hχ)
      (hχc.comp_left Complex.ofReal_zero)).integrableOn).congr_fun
      (fun x hx => by simp [h1 x hx]) hK.measurableSet

/-- The realised derivative `DΦ n ψ` is locally integrable. -/
theorem locInt_realiseD (hR : HabRealise6 τ F Φ DΦ) (ψ : HabXDotSp τ F) (n : R3) :
    LocallyIntegrable (DΦ n ψ) volume :=
  locInt_of_cut fun χ hχ hχc K hK h1 =>
    ((intD hR ψ n (Complex.continuous_ofReal.comp hχ)
      (hχc.comp_left Complex.ofReal_zero)).integrableOn).congr_fun
      (fun x hx => by simp [h1 x hx]) hK.measurableSet

/-- The derivative of the plane-wave superposition is continuous. -/
theorem continuous_fderiv_planeFun {Θ' : Type*} [MeasurableSpace Θ'] {ν : Measure Θ'}
    [IsProbabilityMeasure ν] {k : Θ' → R3} (hk : Measurable k) {Kb : ℝ}
    (hKb : ∀ θ, ‖k θ‖ ≤ Kb) (g : Lp ℂ 2 ν) : Continuous (fderiv ℝ (planeFun k ν g)) := by
  have h : fderiv ℝ (planeFun k ν g) = fun x => ∫ θ, planeDerInt k g x θ ∂ν :=
    funext fun x => (hasFDerivAt_planeFun hk hKb g x).fderiv
  rw [h]
  refine continuous_of_dominated (bound := fun θ => Kb * ‖g θ‖)
    (fun x => aestronglyMeasurable_planeDerInt hk g x)
    (fun x => ae_of_all _ fun θ => (norm_planeDerInt_le k g x θ).trans
      (mul_le_mul_of_nonneg_right (hKb θ) (norm_nonneg _)))
    ((integrable_of_L2 g).norm.const_mul Kb) (ae_of_all _ fun θ => ?_)
  unfold planeDerInt
  fun_prop

/-- **The fixed point solves the physical equation against `χ_c Θ`.** If `𝒯 z = 𝒞 g`, then
for every smooth compactly supported `Θ` the physical form `∫ γ ∇(χ_c W)·∇(χ_c Θ)` takes the
same value on `W = e^{x·ζ} φ_g` and on `W = e^{x·ζ} Φ(𝒜 z)`. -/
theorem physical_eq_of_opT_eq_opSrc (hτ : τ ≠ 0) (hR : HabRealise6 τ F Φ DΦ)
    (r V : Lp ℂ ∞ (volume : Measure R3)) (G : Fin 3 → Lp ℂ ∞ (volume : Measure R3))
    {η : R3 → ℂ} (hη : Continuous η) (hηc : HasCompactSupport η)
    {Lφ : HabXDotSp τ F →L[ℂ] L2} {Ld : Fin 3 → HabXDotSp τ F →L[ℂ] L2}
    (hLφ : ∀ ψ, (Lφ ψ : R3 → ℂ) =ᵐ[volume] fun x => η x * Φ ψ x)
    (hLd : ∀ m ψ, (Ld m ψ : R3 → ℂ) =ᵐ[volume] fun x => η x * DΦ (unitE m) ψ x)
    {e3 : R3} (he3 : ‖e3‖ = 1) (h13 : inner ℝ F.e1 e3 = 0) (h23 : inner ℝ F.e2 e3 = 0)
    (z : L2) (g : Weights)
    (hfix : opT hτ F (formR (habZeta τ F) r V G Lφ Ld) z =
      opSrc hτ F (formRSrc (habZeta τ F) r V G Lφ Ld (extOp hη hηc τ F e3)
        (fun m => extDOp hη hηc τ F he3 (unitE m))) g)
    {γ χc : R3 → ℝ}
    (hcoef : ∀ᵐ x ∂(volume : Measure R3),
      r x = ((γ x * χc x ^ 2 - 1 : ℝ) : ℂ) ∧
      V x = ((γ x * ∑ m, (fderiv ℝ χc x (unitE m)) ^ 2 : ℝ) : ℂ) ∧
      ∀ m, G m x = ((-(γ x * χc x * fderiv ℝ χc x (unitE m)) : ℝ) : ℂ))
    (hηr : ∀ᵐ x ∂(volume : Measure R3),
      conj (η x) * η x = 1 ∨ (r x = 0 ∧ V x = 0 ∧ ∀ m, G m x = 0))
    {Θ : R3 → ℂ} (hΘ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Θ) (hΘc : HasCompactSupport Θ) :
    (∫ x, ∑ m, (γ x : ℂ) *
        ((fderiv ℝ χc x (unitE m) : ℂ) * Θ x + (χc x : ℂ) * fderiv ℝ Θ x (unitE m)) *
        ((fderiv ℝ χc x (unitE m) : ℂ) * (habCGOExp τ F x * Φ (opA hτ F z) x) +
          (χc x : ℂ) * (habCGOExp τ F x *
            (DΦ (unitE m) (opA hτ F z) x + habZeta τ F m * Φ (opA hτ F z) x)))) =
      ∫ x, ∑ m, (γ x : ℂ) *
        ((fderiv ℝ χc x (unitE m) : ℂ) * Θ x + (χc x : ℂ) * fderiv ℝ Θ x (unitE m)) *
        ((fderiv ℝ χc x (unitE m) : ℂ) *
            (habCGOExp τ F x * planeFun (circleFreq τ F e3) circleMeasure g x) +
          (χc x : ℂ) * (habCGOExp τ F x *
            (fderiv ℝ (planeFun (circleFreq τ F e3) circleMeasure g) x (unitE m) +
              habZeta τ F m * planeFun (circleFreq τ F e3) circleMeasure g x))) := by
  have hk := continuous_circleFreq τ F e3
  have hKb := norm_circleFreq_le τ F he3
  have hφ : LocallyIntegrable (planeFun (circleFreq τ F e3) circleMeasure g) volume :=
    (fun x => (hasFDerivAt_planeFun hk.measurable hKb g x).differentiableAt.continuousAt) |>
      continuous_iff_continuousAt.2 |>.locallyIntegrable
  have hdφ : ∀ m : Fin 3, LocallyIntegrable
      (fun x => fderiv ℝ (planeFun (circleFreq τ F e3) circleMeasure g) x (unitE m)) volume :=
    fun m => ((continuous_fderiv_planeFun hk.measurable hKb g).clm_apply
      continuous_const).locallyIntegrable
  rw [← conjForm_physical (locInt_realise hR _) (fun m => locInt_realiseD hR _ _) r V G hη
      hcoef hηr hΘ hΘc,
    ← conjForm_physical hφ hdφ r V G hη hcoef hηr hΘ hΘc]
  exact weakEq_free_of_opT_eq_opSrc hτ hR r V G hη hηc hLφ hLd he3 h13 h23 z g hfix
    (contDiff_exp_mul hΘ) hΘc.mul_left

end Fixed

end MathlibExt.Analysis.Scattering.W12PhysicalWeakEq3D
