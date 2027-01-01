/-
Copyright (c) 2027 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LocalInjectivity3D
public import MathlibExt.Analysis.Scattering.CurveTransformL2F3D

/-!
# The normal operator of tensor rigidity as `I^† I` (rows Nt, kernelCoVAE; nForm link 12)

`NormalOps K` asks for one continuous linear map `L2F → L2F` per chart, weight `F` and curve
family. Here it is the adjoint form of the weighted ray transform:

* `GoodTransform fam F r I`: `I : L2F r →L L²(curveMeasure fam r)` is the class of `B_F u` for
  EVERY representative `u` of its argument, and the family's cutoff is measurable.
  (`CurveTransformL2F3D.bfCLM` is such an `I` for measurable representatives of a flow
  family
  with `TransformBounds`; every representative is the same statement once the launch pushforward
  is absolutely continuous, as in `BF_ae_congr`. That discharge is NOT done here.)
* `ntAdj K c F fam := I^† ∘ I` for a chosen good `I`, and `0` if there is none.
* `ntAdj_eq_zero_of_BF_ae` (nForm link 12): `B_F g = 0` at a.e. launch with `χ(λ) ≠ 0`,
  `θ ∈ (0, 2π]` and base point in the region gives `ntAdj c F fam u = 0`, for every `F`, every
  height and every family with `fam.χ = K.χ`. The curve measure's weight is
  `χ(λ)² 1_{(0,2π]}(θ) dens_r(z)`, which is exactly the premise's set.
* `normalKernelCoVAE_ntAdj_body`: the body of `GlobalTensorRigidity3D.NormalKernelCoVAE`, with
  `F₀ = 0` and `η₁ = 1`.

Why not `ntOfLin (normalFn …)` (`KernelToBox3D.normalFn`): its weight is a Gaussian in `λ`
over `θ ∈ (-π, π)`, so it reads launches with `χ(λ) = 0`, where `TrueFam` gives no geodesic and the
premise gives no `B_F = 0`; and `u ↦ normalFn (B_F (rep u))` is not linear on `L2F` for a general
family. Relating `I^† I` to the launch-point formula is the kernel identity (lane A2), not this
file.

Vacuity (REVIEW of REMAINING_INPUTS, F3): `ntAdj` is `0` where no good transform exists, and the
kernel property holds for `0`. So it means something only together with `starSol` and
`normalUpper` for the SAME `ntAdj`; `starSolBoundOn_zero_false` is the abstract control that
`StarSolBoundOn` fails for `N = 0` once one admissible field has positive norm and zero
`H⁻¹_box` divergence.

No mathematical novelty is claimed. The method is that of P. Stefanov, G. Uhlmann, A. Vasy
(J. Anal. Math. 136 (2018), 151-208, arXiv:1410.5145).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.NormalOpAdjoint3D

open Set MeasureTheory
open MathlibExt.Analysis.Scattering.ScatTensorDefs3D
open MathlibExt.Analysis.Scattering.CurveTransformL2F3D

/-- **A good transform**: the family's cutoff is measurable, and `I f` is the class of `B_F u`
for every representative `u` of `f`. -/
def GoodTransform {ch : ScatChart} (fam : CurveFamily ch) (F r : ℝ)
    (I : ch.L2F r →L[ℂ] Lp ℂ 2 (curveMeasure fam r)) : Prop :=
  Measurable fam.χ ∧ ∀ (f : ch.L2F r) (u : E3 → Sym6), (f : E3 → Sym6) =ᵐ[ch.measureF r] u →
    (I f : E3 × ℝ × ℝ → ℂ) =ᵐ[curveMeasure fam r] fun m => fam.BF F u m.1 m.2.1 m.2.2

/-- **The normal operators `I^† I`**, `0` where no good transform exists. -/
def ntAdj (K : LocalInjectivity3D.ChartClass) : LocalInjectivity3D.NormalOps K := fun _c F fam =>
  open Classical in
  if h : ∃ I, GoodTransform fam F K.r I then
    (ContinuousLinearMap.adjoint h.choose).comp h.choose
  else 0

theorem ntAdj_of_good {K : LocalInjectivity3D.ChartClass} {c : LocalInjectivity3D.ChartAt K}
    {F : ℝ} {fam : CurveFamily c.ch} (h : ∃ I, GoodTransform fam F K.r I) :
    ntAdj K c F fam = (ContinuousLinearMap.adjoint h.choose).comp h.choose := by
  simp only [ntAdj, h, ↓reduceDIte]

/-- Control: without a good transform the operator is `0` (the vacuity of F3). -/
theorem ntAdj_of_not_good {K : LocalInjectivity3D.ChartClass} {c : LocalInjectivity3D.ChartAt K}
    {F : ℝ} {fam : CurveFamily c.ch} (h : ¬ ∃ I, GoodTransform fam F K.r I) :
    ntAdj K c F fam = 0 := by
  simp only [ntAdj, h, ↓reduceDIte]

/-- Where the curve weight is nonzero, the launch is one the premise reads. -/
theorem mem_of_curveWeight_ne_zero {ch : ScatChart} (fam : CurveFamily ch) (r : ℝ)
    {m : E3 × ℝ × ℝ} (hm : curveWeight fam r m ≠ 0) :
    fam.χ m.2.1 ≠ 0 ∧ m.2.2 ∈ Ioc 0 (2 * Real.pi) ∧ m.1 ∈ ch.region := by
  unfold curveWeight at hm
  refine ⟨fun h0 => hm (by simp [h0]), ?_, ?_⟩
  · by_contra hθ
    exact hm (by simp [hθ])
  · by_contra hz
    have : ch.dens r m.1 = 0 := by simp [ScatChart.dens, hz]
    exact hm (by simp [this])

/-- **The premise gives `B_F g = 0` almost everywhere for the curve measure.** -/
theorem BF_ae_curveMeasure {K : LocalInjectivity3D.ChartClass} {ch : ScatChart}
    (fam : CurveFamily ch) (hχ : fam.χ = K.χ) (hχm : Measurable fam.χ) (F r : ℝ)
    {g : E3 → Sym6}
    (hBF : ∀ᵐ m ∂(volume : Measure (E3 × ℝ × ℝ)), K.χ m.2.1 ≠ 0 →
      m.2.2 ∈ Ioc 0 (2 * Real.pi) → m.1 ∈ ch.region → fam.BF F g m.1 m.2.1 m.2.2 = 0) :
    ∀ᵐ m ∂curveMeasure fam r, fam.BF F g m.1 m.2.1 m.2.2 = 0 := by
  rw [curveMeasure, ae_withDensity_iff (measurable_curveWeight fam r hχm)]
  filter_upwards [hBF] with m hm hw
  obtain ⟨h1, h2, h3⟩ := mem_of_curveWeight_ne_zero fam r hw
  exact hm (hχ ▸ h1) h2 h3

/-- **nForm link 12 / kernelCoVAE at one chart.** If `B_F g` vanishes at almost every launch that
the normal form reads, and `g` represents `u`, then `ntAdj c F fam u = 0`. No height, no lower
bound on `F`, no `TrueFam`. -/
theorem ntAdj_eq_zero_of_BF_ae {K : LocalInjectivity3D.ChartClass}
    (c : LocalInjectivity3D.ChartAt K) (F : ℝ) (fam : CurveFamily c.ch) (hχ : fam.χ = K.χ)
    (u : c.ch.L2F K.r) (g : E3 → Sym6)
    (hug : (u : E3 → Sym6) =ᵐ[c.ch.measureF K.r] g)
    (hBF : ∀ᵐ m ∂(volume : Measure (E3 × ℝ × ℝ)), K.χ m.2.1 ≠ 0 →
      m.2.2 ∈ Ioc 0 (2 * Real.pi) → m.1 ∈ c.ch.region → fam.BF F g m.1 m.2.1 m.2.2 = 0) :
    ntAdj K c F fam u = 0 := by
  by_cases h : ∃ I, GoodTransform fam F K.r I
  · rw [ntAdj_of_good h]
    have hI := h.choose_spec
    have hzero : h.choose u = 0 := by
      rw [Lp.eq_zero_iff_ae_eq_zero]
      filter_upwards [hI.2 u g hug, BF_ae_curveMeasure fam hχ hI.1 F K.r hBF] with m h1 h2
      rw [h1, h2]
      rfl
    simp [hzero]
  · rw [ntAdj_of_not_good h]
    rfl

/-- **The body of `GlobalTensorRigidity3D.NormalKernelCoVAE K (ntAdj K)`**, with `F₀ = 0` and
`η₁ = 1` (any values work). The wrapper is `NormalOpAdjointWired3D.normalKernelCoVAE_ntAdj`. -/
theorem normalKernelCoVAE_ntAdj_body (K : LocalInjectivity3D.ChartClass) :
    ∃ F₀ : ℝ, ∀ F, F₀ ≤ F → ∃ η₁ > 0, ∀ c : LocalInjectivity3D.ChartAt K, c.η ≤ η₁ →
      ∀ fam : CurveFamily c.ch, LocalInjectivity3D.TrueFam K fam →
      ∀ (u : c.ch.L2F K.r) (g : E3 → Sym6),
        (u : E3 → Sym6) =ᵐ[c.ch.measureF K.r] g →
        (∀ᵐ m ∂(volume : Measure (E3 × ℝ × ℝ)), K.χ m.2.1 ≠ 0 →
          m.2.2 ∈ Ioc 0 (2 * Real.pi) → m.1 ∈ c.ch.region → fam.BF F g m.1 m.2.1 m.2.2 = 0) →
        ntAdj K c F fam u = 0 :=
  ⟨0, fun _ _ => ⟨1, one_pos, fun c _ fam hfam u g hug hBF =>
    ntAdj_eq_zero_of_BF_ae c _ fam hfam.2.2.1 u g hug hBF⟩⟩

/-- **Control (F3), abstract form**: `StarSolBoundOn` fails for `N = 0` as soon as one admissible
field has positive norm, zero `H⁻¹_box` divergence, and `h1Box 0 = 0`. -/
theorem starSolBoundOn_zero_false {ι V W : Type*} [Zero V]
    (B : ScatStarSolBoxNorms3D.BoxNorms ι V W) (nrm : V → ℝ) (δF : V → W)
    (adm : ℝ → Set V) (C δ₀ : ℝ) (h0 : B.h1Box 0 = 0) {u : V} (hu : u ∈ adm δ₀)
    (hdiv : B.hm1Box (δF u) = 0) (hpos : 0 < nrm u) :
    ¬ ScatStarSolBoxNorms3D.StarSolBoundOn B nrm (fun _ => 0) δF adm C δ₀ := by
  intro h
  have := h u hu
  simp only [h0, hdiv, add_zero, mul_zero, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at this
  linarith

end MathlibExt.Analysis.Scattering.NormalOpAdjoint3D
