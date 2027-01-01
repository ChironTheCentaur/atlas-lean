/-
Copyright (c) 2027 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LocalInjectivity3D
public import MathlibExt.Analysis.Scattering.KernelToBox3D

/-!
# The ψ-cut launch-point normal operator (RULING_1805_NT_SECOND, route (c))

The ruled `Nt` is the launch-point operator of `KernelToBox3D.normalFn` with its weight
multiplied by
`ψ(μ)²`, `supp ψ ⊆ {K.χ ≠ 0}`, so that it reads only launches where `TrueFam` and the
`NormalKernelCoVAE` premise speak.

* `launchOp W p b z = ∫_{(λ, θ)} 1_(0,2π](θ) W(z,λ,θ) b(z,λ,θ) • p(z,λ,θ)`, one integral over
  `ℝ × ℝ` (θ range aligned with the premise's `Ioc 0 (2π)`; `normalFnW` uses `Ioo (-π) π` as an
  iterated integral, and the two agree for 2π-periodic integrands by Fubini, NOT proved here).
* `psiCutWeight … ψ = ownBendWeightCut … · ψ(λ)²`, and `psiCutWeight_ne_zero`: nonzero only where
  `ψ ≠ 0`, hence where `K.χ ≠ 0` when `supp ψ ⊆ {χ ≠ 0}`.
* `GoodNormal c F fam W T`: `T f` is the class of `launchOp W p (B_F u)` for EVERY representative
  `u` of `f` (this is how linearity on `L2F` is obtained, #1805's pattern).
* `ntPsi K Wt := T` for a chosen good `T`, else `0`.
* `ntPsi_eq_zero_of_BF_ae` (nForm link 12, ψ route): for a weight family supported in
  `{K.χ ≠ 0}`, `B_F g = 0` at a.e. launch with `χ(λ) ≠ 0`, `θ ∈ (0, 2π]`, base in the region
  gives `ntPsi K Wt c F fam u = 0`. No height, no `F` bound, no `TrueFam`.
* `normalKernelCoVAE_ntPsi_body`: the body of `NormalKernelCoVAE K (ntPsi K Wt)`.

Vacuity (F3): `ntPsi = 0` where no good operator exists; starSol/normalUpper must be proved for
this same `ntPsi` (control `NormalOpAdjoint3D.starSolBoundOn_zero_false`).

No mathematical novelty is claimed. Method: P. Stefanov, G. Uhlmann, A. Vasy (J. Anal. Math. 136
(2018), arXiv:1410.5145).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.NormalOpPsiCut3D

open Set MeasureTheory
open MathlibExt.Analysis.Scattering.ScatTensorDefs3D

/-- The launch-point operator with weight `W`, over `(λ, θ) ∈ ℝ × (0, 2π]`. -/
def launchOp (W : E3 → ℝ → ℝ → ℝ) (p : E3 → ℝ → ℝ → Sym6) (b : E3 → ℝ → ℝ → ℂ) (z : E3) :
    Sym6 :=
  ∫ q : ℝ × ℝ, (Ioc (0 : ℝ) (2 * Real.pi)).indicator (fun _ => (1 : ℂ)) q.2 •
    (((W z q.1 q.2 : ℝ) : ℂ) * b z q.1 q.2) • p z q.1 q.2

/-- The ψ-cut own-bend weight `ownBendWeightCut · ψ(λ)²`. -/
def psiCutWeight (F S : ℝ) (χ ζ ψ : ℝ → ℝ) (xf : E3 → ℝ) (κ : E3 → ℝ → ℝ) (z : E3)
    (l θ : ℝ) : ℝ :=
  KernelToBox3D.ownBendWeightCut F S χ ζ (xf z) (κ z θ) l * ψ l ^ 2

/-- The ψ-cut weight is nonzero only where `ψ` is. -/
theorem psiCutWeight_ne_zero {F S : ℝ} {χ ζ ψ : ℝ → ℝ} {xf : E3 → ℝ} {κ : E3 → ℝ → ℝ}
    {z : E3} {l θ : ℝ} (h : psiCutWeight F S χ ζ ψ xf κ z l θ ≠ 0) : ψ l ≠ 0 := by
  intro h0
  exact h (by simp [psiCutWeight, h0])

/-- The ψ-cut weight is at most the own-bend cut weight, if `ψ² ≤ 1` and the weight is `≥ 0`. -/
theorem psiCutWeight_le {F S : ℝ} {χ ζ ψ : ℝ → ℝ} {xf : E3 → ℝ} {κ : E3 → ℝ → ℝ} {z : E3}
    {l θ : ℝ} (h0 : 0 ≤ KernelToBox3D.ownBendWeightCut F S χ ζ (xf z) (κ z θ) l)
    (hψ : ψ l ^ 2 ≤ 1) :
    psiCutWeight F S χ ζ ψ xf κ z l θ ≤ KernelToBox3D.ownBendWeightCut F S χ ζ (xf z) (κ z θ) l :=
  by unfold psiCutWeight; nlinarith

/-- The launch tensor `symPair (vel at t = 0)`. -/
def launchP {ch : ScatChart} (fam : CurveFamily ch) (z : E3) (l θ : ℝ) : Sym6 :=
  symPair (fam.vel z l θ 0)

/-- **A good operator**: `T f` is the class of the launch-point formula for every representative. -/
def GoodNormal {K : LocalInjectivity3D.ChartClass} (c : LocalInjectivity3D.ChartAt K) (F : ℝ)
    (fam : CurveFamily c.ch) (W : E3 → ℝ → ℝ → ℝ) (T : c.ch.L2F K.r →L[ℂ] c.ch.L2F K.r) :
    Prop :=
  ∀ (f : c.ch.L2F K.r) (u : E3 → Sym6), (f : E3 → Sym6) =ᵐ[c.ch.measureF K.r] u →
    (T f : E3 → Sym6) =ᵐ[c.ch.measureF K.r]
      fun z => launchOp W (launchP fam) (fun z l θ => fam.BF F u z l θ) z

/-- **The ψ-cut normal operators** for a weight family `Wt c F`: a chosen good operator,
else `0`. -/
def ntPsi (K : LocalInjectivity3D.ChartClass)
    (Wt : LocalInjectivity3D.ChartAt K → ℝ → E3 → ℝ → ℝ → ℝ) : LocalInjectivity3D.NormalOps K :=
  fun c F fam =>
  open Classical in
  if h : ∃ T, GoodNormal c F fam (Wt c F) T then h.choose else 0

theorem ntPsi_of_not_good {K : LocalInjectivity3D.ChartClass}
    {Wt : LocalInjectivity3D.ChartAt K → ℝ → E3 → ℝ → ℝ → ℝ} {c : LocalInjectivity3D.ChartAt K}
    {F : ℝ} {fam : CurveFamily c.ch} (h : ¬ ∃ T, GoodNormal c F fam (Wt c F) T) :
    ntPsi K Wt c F fam = 0 := by
  simp only [ntPsi, h, ↓reduceDIte]

/-- The launch-point formula vanishes at `z` when `B_F` vanishes at a.e. launch the weight reads. -/
theorem launchOp_eq_zero {W : E3 → ℝ → ℝ → ℝ} {p : E3 → ℝ → ℝ → Sym6} {b : E3 → ℝ → ℝ → ℂ}
    {z : E3} (h : ∀ᵐ q ∂(volume : Measure (ℝ × ℝ)), W z q.1 q.2 ≠ 0 →
      q.2 ∈ Ioc 0 (2 * Real.pi) → b z q.1 q.2 = 0) :
    launchOp W p b z = 0 := by
  unfold launchOp
  refine integral_eq_zero_of_ae ?_
  filter_upwards [h] with q hq
  by_cases hθ : q.2 ∈ Ioc (0 : ℝ) (2 * Real.pi)
  · by_cases hW : W z q.1 q.2 = 0
    · simp [hW]
    · simp [hq hW hθ]
  · simp [hθ]

/-- **nForm link 12 / kernelCoVAE at one chart, ψ route.** -/
theorem ntPsi_eq_zero_of_BF_ae {K : LocalInjectivity3D.ChartClass}
    {Wt : LocalInjectivity3D.ChartAt K → ℝ → E3 → ℝ → ℝ → ℝ}
    (hW : ∀ c F z l θ, Wt c F z l θ ≠ 0 → K.χ l ≠ 0)
    (c : LocalInjectivity3D.ChartAt K) (F : ℝ) (fam : CurveFamily c.ch)
    (u : c.ch.L2F K.r) (g : E3 → Sym6)
    (hug : (u : E3 → Sym6) =ᵐ[c.ch.measureF K.r] g)
    (hBF : ∀ᵐ m ∂(volume : Measure (E3 × ℝ × ℝ)), K.χ m.2.1 ≠ 0 →
      m.2.2 ∈ Ioc 0 (2 * Real.pi) → m.1 ∈ c.ch.region → fam.BF F g m.1 m.2.1 m.2.2 = 0) :
    ntPsi K Wt c F fam u = 0 := by
  by_cases h : ∃ T, GoodNormal c F fam (Wt c F) T
  · have hT := h.choose_spec u g hug
    have hz : ntPsi K Wt c F fam = h.choose := by simp only [ntPsi, h, ↓reduceDIte]
    rw [hz, Lp.eq_zero_iff_ae_eq_zero]
    have hfib := Measure.ae_ae_of_ae_prod hBF
    have hfib' : ∀ᵐ z ∂c.ch.measureF K.r, ∀ᵐ q ∂(volume : Measure (ℝ × ℝ)),
        K.χ q.1 ≠ 0 → q.2 ∈ Ioc 0 (2 * Real.pi) → z ∈ c.ch.region →
          fam.BF F g z q.1 q.2 = 0 := by
      rw [ScatChart.measureF, ae_withDensity_iff
        ((c.ch.measurable_dens K.r).coe_nnreal_ennreal)]
      filter_upwards [hfib] with z hz _
      exact hz
    have hreg : ∀ᵐ z ∂c.ch.measureF K.r, z ∈ c.ch.region := by
      rw [ScatChart.measureF, ae_withDensity_iff
        ((c.ch.measurable_dens K.r).coe_nnreal_ennreal)]
      refine Filter.Eventually.of_forall fun z hz => ?_
      by_contra hzr
      exact hz (by simp [ScatChart.dens, hzr])
    filter_upwards [hT, hfib', hreg] with z h1 h2 h3
    rw [h1]
    refine launchOp_eq_zero ?_
    filter_upwards [h2] with q hq hWq hθ
    exact hq (hW c F z q.1 q.2 hWq) hθ h3
  · rw [ntPsi_of_not_good h]
    rfl

/-- **The body of `GlobalTensorRigidity3D.NormalKernelCoVAE K (ntPsi K Wt)`**, with `F₀ = 0`
and `η₁ = 1`. -/
theorem normalKernelCoVAE_ntPsi_body (K : LocalInjectivity3D.ChartClass)
    {Wt : LocalInjectivity3D.ChartAt K → ℝ → E3 → ℝ → ℝ → ℝ}
    (hW : ∀ c F z l θ, Wt c F z l θ ≠ 0 → K.χ l ≠ 0) :
    ∃ F₀ : ℝ, ∀ F, F₀ ≤ F → ∃ η₁ > 0, ∀ c : LocalInjectivity3D.ChartAt K, c.η ≤ η₁ →
      ∀ fam : CurveFamily c.ch, LocalInjectivity3D.TrueFam K fam →
      ∀ (u : c.ch.L2F K.r) (g : E3 → Sym6),
        (u : E3 → Sym6) =ᵐ[c.ch.measureF K.r] g →
        (∀ᵐ m ∂(volume : Measure (E3 × ℝ × ℝ)), K.χ m.2.1 ≠ 0 →
          m.2.2 ∈ Ioc 0 (2 * Real.pi) → m.1 ∈ c.ch.region → fam.BF F g m.1 m.2.1 m.2.2 = 0) →
        ntPsi K Wt c F fam u = 0 :=
  ⟨0, fun _ _ => ⟨1, one_pos, fun c _ fam _ u g hug hBF =>
    ntPsi_eq_zero_of_BF_ae hW c _ fam u g hug hBF⟩⟩

end MathlibExt.Analysis.Scattering.NormalOpPsiCut3D
