/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.W12PhysicalWeakEq3D
public import MathlibExt.Analysis.Scattering.W12MollifiedIdentity3D
public import MathlibExt.Analysis.Scattering.HabermanBrownDataLink3D

/-!
# The realised difference as a box solution (RC1 rung 1c, part 3b-iv)

Chen–Jiang–Liu–Tao, arXiv:2612.17170v3, proof of Proposition 2.7. Part 3b-iii
(`W12PhysicalWeakEq3D`) showed that the physical form `∫ γ ∇(χ_c W)·∇(χ_c Θ)` takes equal values
on `W = e^{x·ζ} φ_g` and `W = e^{x·ζ} Φ(𝒜 z)`. This file:

* `integral_physInt_sub`, `physical_zero_of_opT_eq_opSrc`: the physical form is linear, so it
  vanishes on `W = e^{x·ζ}(φ_g - Φ(𝒜 z))` against every `χ_c Θ`.
* `integral_inner_weak_eq_zero`: `∫ ⟪∇φ, A⟫ = 0` for smooth compactly supported `φ` and
  `A ∈ L²_loc` gives the same for compactly supported weak tests with `L²` gradient (mollify).
* `integral_inner_physGradR_eq_zero`: real tests `φ` through `Θ = φ/χ_c` (`χ_c` smooth, nowhere
  zero), any real functional `ℓ` (real and imaginary part): `∫ γ ⟪∇φ, ℓ∇(χ_c W)⟫ = 0`.
* `integral_box_physGradR_eq_zero`: the box equation `∫_{Q_L} γ ⟪ℓ∇(χ_c W), ∇e⟫ = 0` for every
  `C²` function `e` vanishing on `∂Q_L` (the form `isWeakHarmonicMeas_toH1Box3` takes).

## Status

PARTIAL (RC1 rung 1c, part 3b-iv). Not yet done (`HANDOFF.md` of RC1): `ℓ(χ_c W)` as an
`H1Box3` element (`L²_loc` and weak gradient of `φ_g - Φ(𝒜 z)`, product rules with `e^{x·ζ}`
and `χ_c`), the identity `cutH1 hc w = χ_c w`, hence `IsConjSol`; and the pairing hypothesis
`hpair`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.W12BoxConjSol3D

open MeasureTheory Real Filter
open scoped ENNReal _root_.InnerProductSpace ComplexConjugate Pointwise

open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D
open MathlibExt.Analysis.Scattering.HabermanCGOSobolev3D
open MathlibExt.Analysis.Scattering.HabermanCGOWeakSol3D
open MathlibExt.Analysis.Scattering.W12FixedPointWeakEq3D
open MathlibExt.Analysis.Scattering.W12PhysicalWeakEq3D
open MathlibExt.Analysis.Scattering.W12PartialInverseOps3D
open MathlibExt.Analysis.Scattering.W12SourceOps3D
open MathlibExt.Analysis.Scattering.W12RealiseSol3D
open MathlibExt.Analysis.Scattering.HabermanTestDensity3D
open MathlibExt.Analysis.Scattering.HabermanBrownProduct3D
open MathlibExt.Analysis.Scattering.WeakGradZeroR3
open MathlibExt.Analysis.Scattering.HabermanBrownDataLink3D
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

local notation "L2" => Lp ℂ 2 (volume : Measure R3)

/-! ## Section 1: subtraction -/

section Sub

variable {τ : ℝ} {F : HabFrame}

/-- Continuous compactly supported × bounded measurable × locally integrable is integrable. -/
theorem integrable_cont_bdd {K c f : R3 → ℂ} (hK : Continuous K) (hKc : HasCompactSupport K)
    (hc : AEStronglyMeasurable c volume) {C : ℝ} (hC : ∀ x, ‖c x‖ ≤ C)
    (hf : LocallyIntegrable f volume) : Integrable (fun x => K x * (c x * f x)) volume := by
  have h := (integrable_cont_mul hK hKc hf).bdd_mul hc (ae_of_all _ hC)
  exact h.congr (ae_of_all _ fun x => by ring)

/-- The physical integrand `∑ₘ γ ∂ₘ(χ_c Θ) (∂ₘχ_c W + χ_c ∂ₘW)`, `W = e^{x·ζ}u`. -/
def physInt (τ : ℝ) (F : HabFrame) (γ χc : R3 → ℝ) (Θ u : R3 → ℂ) (du : Fin 3 → R3 → ℂ)
    (x : R3) : ℂ :=
  ∑ m, (γ x : ℂ) *
    ((fderiv ℝ χc x (unitE m) : ℂ) * Θ x + (χc x : ℂ) * fderiv ℝ Θ x (unitE m)) *
    ((fderiv ℝ χc x (unitE m) : ℂ) * (habCGOExp τ F x * u x) +
      (χc x : ℂ) * (habCGOExp τ F x * (du m x + habZeta τ F m * u x)))

/-- The physical integrand is integrable for bounded measurable `γ` and `C¹` `χ_c`. -/
theorem integrable_physInt {γ χc : R3 → ℝ} (hγ : AEStronglyMeasurable γ volume) {Cγ : ℝ}
    (hCγ : ∀ x, |γ x| ≤ Cγ) (hχc : ContDiff ℝ 1 χc)
    {Θ : R3 → ℂ} (hΘ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Θ) (hΘc : HasCompactSupport Θ)
    {u : R3 → ℂ} {du : Fin 3 → R3 → ℂ}
    (hu : LocallyIntegrable u volume) (hdu : ∀ m, LocallyIntegrable (du m) volume) :
    Integrable (physInt τ F γ χc Θ u du) volume := by
  have hγc : AEStronglyMeasurable (fun x => (γ x : ℂ)) volume :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable hγ
  have hCγ' : ∀ x, ‖(γ x : ℂ)‖ ≤ Cγ := fun x => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hCγ x
  have hdc : ∀ m : Fin 3, Continuous fun x => ((fderiv ℝ χc x (unitE m) : ℝ) : ℂ) := fun m =>
    Complex.continuous_ofReal.comp ((hχc.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have hcc : Continuous fun x => ((χc x : ℝ) : ℂ) := Complex.continuous_ofReal.comp hχc.continuous
  have hE : Continuous (habCGOExp τ F) := (contDiff_habCGOExp τ F).continuous
  have hT : ∀ m : Fin 3, Continuous fun x =>
      (fderiv ℝ χc x (unitE m) : ℂ) * Θ x + (χc x : ℂ) * fderiv ℝ Θ x (unitE m) := fun m =>
    ((hdc m).mul hΘ.continuous).add (hcc.mul (continuous_fderiv_apply hΘ (unitE m)))
  have hTc : ∀ m : Fin 3, HasCompactSupport fun x =>
      (fderiv ℝ χc x (unitE m) : ℂ) * Θ x + (χc x : ℂ) * fderiv ℝ Θ x (unitE m) := fun m =>
    hΘc.mul_left.add (hasCompactSupport_fderiv_apply hΘc (unitE m)).mul_left
  have hf : ∀ m, LocallyIntegrable (fun x => du m x + habZeta τ F m * u x) volume :=
    fun m => by
      have h2 : LocallyIntegrable (fun x => habZeta τ F m * u x) volume := hu.smul (habZeta τ F m)
      exact (hdu m).add h2
  refine integrable_finsetSum _ fun m _ => ?_
  have h1 := integrable_cont_bdd (((hT m).mul (hdc m)).mul hE)
    ((hTc m).mul_right.mul_right) hγc hCγ' hu
  have h2 := integrable_cont_bdd (((hT m).mul hcc).mul hE)
    ((hTc m).mul_right.mul_right) hγc hCγ' (hf m)
  exact (h1.add h2).congr (ae_of_all _ fun x => by simp only [Pi.add_apply, Pi.mul_apply]; ring)

/-- The physical form is linear in `(u, ∂u)`. -/
theorem integral_physInt_sub {γ χc : R3 → ℝ} (hγ : AEStronglyMeasurable γ volume) {Cγ : ℝ}
    (hCγ : ∀ x, |γ x| ≤ Cγ) (hχc : ContDiff ℝ 1 χc)
    {Θ : R3 → ℂ} (hΘ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Θ) (hΘc : HasCompactSupport Θ)
    {u₁ u₂ : R3 → ℂ} {du₁ du₂ : Fin 3 → R3 → ℂ}
    (hu₁ : LocallyIntegrable u₁ volume) (hdu₁ : ∀ m, LocallyIntegrable (du₁ m) volume)
    (hu₂ : LocallyIntegrable u₂ volume) (hdu₂ : ∀ m, LocallyIntegrable (du₂ m) volume) :
    ∫ x, physInt τ F γ χc Θ (fun y => u₁ y - u₂ y) (fun m y => du₁ m y - du₂ m y) x =
      (∫ x, physInt τ F γ χc Θ u₁ du₁ x) - ∫ x, physInt τ F γ χc Θ u₂ du₂ x := by
  rw [← integral_sub (integrable_physInt hγ hCγ hχc hΘ hΘc hu₁ hdu₁)
    (integrable_physInt hγ hCγ hχc hΘ hΘc hu₂ hdu₂)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [physInt, Fin.sum_univ_three]
  ring

end Sub

/-! ## Section 2: the realised difference -/

section Fixed

variable {τ : ℝ} {F : HabFrame} {Φ : HabXDotSp τ F → R3 → ℂ} {DΦ : R3 → HabXDotSp τ F → R3 → ℂ}

/-- **The difference `ω = φ_g - Φ(𝒜 z)` solves the physical equation against `χ_c Θ`.**
If `𝒯 z = 𝒞 g`, then with `W = e^{x·ζ} ω`, `∫ γ ∇(χ_c W)·∇(χ_c Θ) = 0` for every smooth compactly
supported `Θ` (`γ` bounded measurable, `χ_c` of class `C¹`). -/
theorem physical_zero_of_opT_eq_opSrc (hτ : τ ≠ 0) (hR : HabRealise6 τ F Φ DΦ)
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
    {γ χc : R3 → ℝ} (hγ : AEStronglyMeasurable γ volume) {Cγ : ℝ}
    (hCγ : ∀ x, |γ x| ≤ Cγ) (hχc : ContDiff ℝ 1 χc)
    (hcoef : ∀ᵐ x ∂(volume : Measure R3),
      r x = ((γ x * χc x ^ 2 - 1 : ℝ) : ℂ) ∧
      V x = ((γ x * ∑ m, (fderiv ℝ χc x (unitE m)) ^ 2 : ℝ) : ℂ) ∧
      ∀ m, G m x = ((-(γ x * χc x * fderiv ℝ χc x (unitE m)) : ℝ) : ℂ))
    (hηr : ∀ᵐ x ∂(volume : Measure R3),
      conj (η x) * η x = 1 ∨ (r x = 0 ∧ V x = 0 ∧ ∀ m, G m x = 0))
    {Θ : R3 → ℂ} (hΘ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Θ) (hΘc : HasCompactSupport Θ) :
    ∫ x, physInt τ F γ χc Θ
      (fun y => planeFun (circleFreq τ F e3) circleMeasure g y - Φ (opA hτ F z) y)
      (fun m y => fderiv ℝ (planeFun (circleFreq τ F e3) circleMeasure g) y (unitE m) -
        DΦ (unitE m) (opA hτ F z) y) x = 0 := by
  have hk := continuous_circleFreq τ F e3
  have hKb := norm_circleFreq_le τ F he3
  have hφ : LocallyIntegrable (planeFun (circleFreq τ F e3) circleMeasure g) volume :=
    (fun x => (hasFDerivAt_planeFun hk.measurable hKb g x).differentiableAt.continuousAt) |>
      continuous_iff_continuousAt.2 |>.locallyIntegrable
  have hdφ : ∀ m : Fin 3, LocallyIntegrable
      (fun x => fderiv ℝ (planeFun (circleFreq τ F e3) circleMeasure g) x (unitE m)) volume :=
    fun m => ((continuous_fderiv_planeFun hk.measurable hKb g).clm_apply
      continuous_const).locallyIntegrable
  rw [integral_physInt_sub hγ hCγ hχc hΘ hΘc hφ hdφ (locInt_realise hR _)
    (fun m => locInt_realiseD hR _ _), sub_eq_zero]
  exact (physical_eq_of_opT_eq_opSrc hτ hR r V G hη hηc hLφ hLd he3 h13 h23 z g hfix hcoef hηr
    hΘ hΘc).symm

end Fixed

/-! ## Section 3: from smooth tests to weak tests -/

section Weak

/-- **Smooth tests to weak tests.** If `∫ ⟪∇φ, A⟫ = 0` for every smooth compactly supported `φ`
and `A ∈ L²_loc`, then `∫ ⟪dφ, A⟫ = 0` for every compactly supported `φ ∈ L¹_loc` with a compactly
supported weak gradient `dφ ∈ L²` (mollification, `tendsto_integral_inner_molG`). -/
theorem integral_inner_weak_eq_zero {A : R3 → R3} (hA : MemL2LocV A)
    (heq : ∀ φ : R3 → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ →
      ∫ x, inner ℝ (gradient φ x) (A x) = 0)
    {φ : R3 → ℝ} {dφ : R3 → R3} (hφl : LocallyIntegrable φ volume) (hφc : HasCompactSupport φ)
    (hdφ : MemLp dφ 2 volume) (hdφc : HasCompactSupport dφ) (hw : HasWeakGrad φ dφ) :
    ∫ x, inner ℝ (dφ x) (A x) = 0 := by
  have hdφl : LocallyIntegrable dφ volume := hdφ.locallyIntegrable (by norm_num)
  set K : Set R3 := Metric.closedBall (0 : R3) 1 + tsupport dφ with hK_def
  have hK : IsCompact K := (isCompact_closedBall 0 1).add hdφc
  obtain ⟨χ, hχ, hχc, hχK⟩ := exists_cutoff hK
  set A' : R3 → R3 := fun x => χ x • A x
  have hA' : MemLp A' 2 volume := hA χ hχ hχc
  have hGK : ∀ n x, x ∉ K → molG (bumpSeq n) dφ x = 0 := fun n x hx => by
    by_contra hne; exact hx (support_molG_subset dφ n hne)
  have hdK : ∀ x, x ∉ K → dφ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (tsupport_subset_closedBall_add _ h)
  have hpt : ∀ w : R3 → R3, (∀ x, x ∉ K → w x = 0) → ∀ x,
      inner ℝ (w x) (A x) = inner ℝ (w x) (A' x) := by
    intro w hw0 x
    by_cases hx : x ∈ K
    · simp only [A', hχK x hx, one_smul]
    · simp [hw0 x hx]
  have hn : ∀ n, ∫ x, inner ℝ (molG (bumpSeq n) dφ x) (A' x) = 0 := fun n => by
    have h := heq _ (contDiff_molT (bumpSeq n) hφl) (hasCompactSupport_molT (bumpSeq n) hφc)
    simp only [gradient_molT hφl hdφl hw n] at h
    rw [← h]
    exact integral_congr_ae (ae_of_all _ fun x => (hpt _ (hGK n) x).symm)
  have hL := tendsto_integral_inner_molG hA' hdφ
  simp only [hn] at hL
  have h0 : ∫ x, inner ℝ (dφ x) (A' x) = 0 := tendsto_nhds_unique tendsto_const_nhds hL |>.symm
  rw [← h0]
  exact integral_congr_ae (ae_of_all _ fun x => hpt _ hdK x)

end Weak

/-! ## Section 4: real tests through `χ_c` -/

section Real

variable {τ : ℝ} {F : HabFrame}

/-- The component `∂ₘ(χ_c W) = ∂ₘχ_c W + χ_c ∂ₘW` of the gradient of `χ_c W`, `W = e^{x·ζ}u`. -/
def physGrad (τ : ℝ) (F : HabFrame) (χc : R3 → ℝ) (u : R3 → ℂ) (du : Fin 3 → R3 → ℂ)
    (x : R3) (m : Fin 3) : ℂ :=
  (fderiv ℝ χc x (unitE m) : ℂ) * (habCGOExp τ F x * u x) +
    (χc x : ℂ) * (habCGOExp τ F x * (du m x + habZeta τ F m * u x))

/-- The real part (for `ℓ = Re`, or any real functional) of `∇(χ_c W)`, as a vector of `ℝ³`. -/
def physGradR (ℓ : ℂ →L[ℝ] ℝ) (τ : ℝ) (F : HabFrame) (χc : R3 → ℝ) (u : R3 → ℂ)
    (du : Fin 3 → R3 → ℂ) (x : R3) : R3 :=
  WithLp.toLp 2 fun m => ℓ (physGrad τ F χc u du x m)

theorem physGradR_apply (ℓ : ℂ →L[ℝ] ℝ) (χc : R3 → ℝ) (u : R3 → ℂ) (du : Fin 3 → R3 → ℂ)
    (x : R3) (m : Fin 3) : physGradR ℓ τ F χc u du x m = ℓ (physGrad τ F χc u du x m) := rfl

/-- `∂ₘχ_c (φ/χ_c) + χ_c ∂ₘ(φ/χ_c) = ∂ₘφ`. -/
theorem fderiv_div_cut {φ χc : R3 → ℝ} (hφ : Differentiable ℝ φ) (hχc : Differentiable ℝ χc)
    (hne : ∀ x, χc x ≠ 0) (x v : R3) :
    fderiv ℝ χc x v * (φ x / χc x) + χc x * fderiv ℝ (fun y => φ y / χc y) x v =
      fderiv ℝ φ x v := by
  have hq : Differentiable ℝ fun y => φ y / χc y := fun y => by
    simp only [div_eq_mul_inv]
    exact (hφ y).fun_mul ((hχc y).fun_inv (hne y))
  have hfun : φ = fun y => χc y * (φ y / χc y) := funext fun y => by field_simp [hne y]
  conv_rhs => rw [hfun]
  rw [fderiv_fun_mul (hχc x) (hq x)]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

theorem part_real_mul' (ℓ : ℂ →L[ℝ] ℝ) (r : ℝ) (z : ℂ) : ℓ ((r : ℂ) * z) = r * ℓ z := by
  rw [← Complex.real_smul, map_smul, smul_eq_mul]

/-- **Real tests.** If the physical form at `(u, ∂u)` vanishes against every `χ_c Θ`, then for
every real functional `ℓ`, `∫ γ ⟪∇φ, ℓ ∇(χ_c W)⟫ = 0` for every smooth compactly supported real
`φ` (take `Θ = φ/χ_c`, which needs `χ_c` smooth and nowhere zero). -/
theorem integral_inner_physGradR_eq_zero {γ χc : R3 → ℝ} (hγ : AEStronglyMeasurable γ volume)
    {Cγ : ℝ} (hCγ : ∀ x, |γ x| ≤ Cγ) (hχc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χc)
    (hne : ∀ x, χc x ≠ 0) {u : R3 → ℂ} {du : Fin 3 → R3 → ℂ}
    (hu : LocallyIntegrable u volume) (hdu : ∀ m, LocallyIntegrable (du m) volume)
    (h0 : ∀ Θ : R3 → ℂ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Θ → HasCompactSupport Θ →
      ∫ x, physInt τ F γ χc Θ u du x = 0)
    (ℓ : ℂ →L[ℝ] ℝ) {φ : R3 → ℝ} (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (hφc : HasCompactSupport φ) :
    ∫ x, inner ℝ (gradient φ x) (γ x • physGradR ℓ τ F χc u du x) = 0 := by
  have hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun y => φ y / χc y := hφ.div hχc hne
  set Θ : R3 → ℂ := fun y => ((φ y / χc y : ℝ) : ℂ) with hΘdef
  have hΘ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Θ := Complex.ofRealCLM.contDiff.comp hq
  have hqc : HasCompactSupport fun y => φ y / χc y := by
    refine hφc.mono fun y hy h => hy ?_
    simp [h]
  have hΘc : HasCompactSupport Θ := hqc.comp_left Complex.ofReal_zero
  have h := congrArg ℓ (h0 Θ hΘ hΘc)
  rw [map_zero, ← ContinuousLinearMap.integral_comp_comm ℓ
    (integrable_physInt hγ hCγ (hχc.of_le (by simp)) hΘ hΘc hu hdu)] at h
  rw [← h]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have hd : ∀ m : Fin 3, fderiv ℝ Θ x (unitE m) =
      ((fderiv ℝ (fun y => φ y / χc y) x (unitE m) : ℝ) : ℂ) := fun m => by
    rw [hΘdef, fderiv_ofReal_comp ((hq.differentiable (by simp)) x)]
    rfl
  have hpt : ∀ m : Fin 3, (fderiv ℝ χc x (unitE m) : ℂ) * Θ x +
      (χc x : ℂ) * fderiv ℝ Θ x (unitE m) = ((fderiv ℝ φ x (unitE m) : ℝ) : ℂ) := fun m => by
    rw [hd m, ← fderiv_div_cut (hφ.differentiable (by simp)) (hχc.differentiable (by simp)) hne]
    simp only [hΘdef]
    push_cast
    ring
  simp only [physInt, hpt, map_sum, real_inner_eq_sum, PiLp.smul_apply, smul_eq_mul,
    physGradR_apply, gradient_apply_eq]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [show ((γ x : ℂ) * ((fderiv ℝ φ x (unitE m) : ℝ) : ℂ) *
      ((fderiv ℝ χc x (unitE m) : ℂ) * (habCGOExp τ F x * u x) +
        (χc x : ℂ) * (habCGOExp τ F x * (du m x + habZeta τ F m * u x)))) =
      ((γ x * fderiv ℝ φ x (unitE m) : ℝ) : ℂ) * physGrad τ F χc u du x m by
    simp only [physGrad]; push_cast; ring, part_real_mul']
  ring

/-- **Box tests.** Under the hypotheses of `integral_inner_physGradR_eq_zero`, and with
`γ ∇(χ_c W) ∈ L²_loc`, `∫_{Q_L} γ ⟪ℓ ∇(χ_c W), ∇e⟫ = 0` for every `C²` function `e` vanishing on
`∂Q_L` (the test `1_Q e`, `indicator_box_test`). -/
theorem integral_box_physGradR_eq_zero {L : ℝ} (hL : 0 < L) {γ χc : R3 → ℝ}
    (hγ : AEStronglyMeasurable γ volume) {Cγ : ℝ} (hCγ : ∀ x, |γ x| ≤ Cγ)
    (hχc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χc) (hne : ∀ x, χc x ≠ 0)
    {u : R3 → ℂ} {du : Fin 3 → R3 → ℂ}
    (hu : LocallyIntegrable u volume) (hdu : ∀ m, LocallyIntegrable (du m) volume)
    (h0 : ∀ Θ : R3 → ℂ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Θ → HasCompactSupport Θ →
      ∫ x, physInt τ F γ χc Θ u du x = 0)
    (ℓ : ℂ →L[ℝ] ℝ) (hA : MemL2LocV fun x => γ x • physGradR ℓ τ F χc u du x)
    {e : R3 → ℝ} (he : ContDiff ℝ 2 e) (hb : VanishesBoxBdryR L e) :
    ∫ x in boxSetND b3 L, γ x * inner ℝ (physGradR ℓ τ F χc u du x) (gradient e x) = 0 := by
  obtain ⟨hφi, -, hφc, hdφ, hdφc, hw⟩ := indicator_box_test hL he hb
  have h := integral_inner_weak_eq_zero hA
    (fun φ hφ hφc => integral_inner_physGradR_eq_zero hγ hCγ hχc hne hu hdu h0 ℓ hφ hφc)
    hφi.locallyIntegrable hφc hdφ hdφc hw
  rw [← integral_indicator (measurableSet_boxSetND b3 L), ← h]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ boxSetND b3 L
  · simp only [Set.indicator_of_mem hx, real_inner_smul_right, real_inner_comm]
  · simp [Set.indicator_of_notMem hx]

end Real

end MathlibExt.Analysis.Scattering.W12BoxConjSol3D
