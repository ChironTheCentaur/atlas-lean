/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ChordChartPart3D

/-!
# Regularity of the cut-off chart amplitudes (`BR-13c-V2`, statement only)

`V2` writes the hybrid form as `∑ᵢ ∑ⱼ ∫ x, … F x i * ∫ y, K_{ij}(x, y) F y j`. Moving the sums
out of the `x`-integral, and applying the change of variables on the sphere, needs the kernels to
be measurable and bounded on pairs of a small ball. The kernel of sheet `b` and entry `(i, j)` is
`gaussCut χ (slope) · chartAmp b i j`, divided by `|ψ|²` and multiplied by the Jacobian; the
last two are explicit. This file names the remaining fact about the amplitude, `cutAmp`, and
states it as `KernelRegStatement`. It is not proved here.

## Why it holds

On pairs of `ball x₁ ρ₁` with `|slope| < S`, the chart slope of `ψ(x, y)` is below `S √h`, so for
`h` small the global launch `(e⁻¹ x, ± vel(x, y))` is a small launch (`capChart_slope_small` in
`CapChartTangency3D`); there `exitT` is continuous, `exitT ≥ τm` exceeds the chord time
`time(x, y) = |ψ(x, y)|_g` for `ρ₁` small, so the weight `DΦ₂` is taken at times `≥ 0`, where it
is continuous and invertible, and `Ring.inverse` is continuous at units. Where `|slope| ≥ S` the
cut `gaussCut χ` vanishes. Every argument ranges over a compact set, which gives the bound.

## Main definitions

* `cutAmp`: `gaussCut χ (slope) · chartAmp b i j` on off-diagonal pairs of `ball x₁ ρ₁`, else `0`.
* `KernelRegStatement`: for every `ρ₁` below some `ρ₀` and every slope cut, for `h` small,
  `cutAmp` is measurable and bounded, for both sheets and every entry.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D hiding E3
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.FlatCapRescalingToLaunchOp3D
open MathlibExt.Analysis.Scattering.VecLensCapCarlemanInjectivity3D
open MathlibExt.Analysis.Scattering.ThinCapDefs3D
open MathlibExt.Analysis.Scattering.VecThinCapDefs3D
open MathlibExt.Analysis.Scattering.VecThinCapHybrid3D

noncomputable section

namespace MathlibExt.Analysis.Scattering.ChordKernelReg3D

open Classical in
/-- The cut-off chart amplitude of sheet `b`, entry `(i, j)`: `gaussCut χ` of the slope of
`ψ(x, y)` at the scale `√h`, times `chartAmp b i j (x, y)`, on off-diagonal pairs of
`ball x₁ ρ₁`, and `0` elsewhere. -/
def cutAmp (G : Form3D) (DΦ₂ : Weight) (e : OpenPartialHomeomorph E3 E3) (g : Form3D)
    (φ : E3 × E3 → ℝ → E3 × E3) (ψ : E3 × E3 → E3) (exitT : E3 → E3 → ℝ) (χ : ℝ → ℝ)
    (x₁ : E3) (ρ₁ h : ℝ) (b : Bool) (i j : Fin 3) (q : E3 × E3) : ℝ :=
  if q.1 ∈ ball x₁ ρ₁ ∧ q.2 ∈ ball x₁ ρ₁ ∧ q.1 ≠ q.2 then
    gaussCut χ (slope x₁ 1 h q.1 (ψ q)) *
      chartAmp G DΦ₂ (chartChordMaps e g φ ψ exitT) e b i j q
  else 0

/-- **Regularity of the cut-off chart amplitudes.** Under `V2`'s hypotheses, and a positive lower
bound `τm` on `exitT` over the small launches near `p`, there is `ρ₀ > 0` such that for every
`ρ₁ ≤ ρ₀` and every slope cut, for `h` small, every `cutAmp` is measurable and bounded. -/
def KernelRegStatement : Prop :=
  ∀ (G : Form3D) (DΦ₂ : Weight) (r₀ R' c₀ C M r_c ρ cg Cg Mg Kg σ ρJ ρ₂ CJ₂ ρm τm : ℝ) (p : E3)
    (e : OpenPartialHomeomorph E3 E3) (g : Form3D) (φ : E3 × E3 → ℝ → E3 × E3)
    (ψ : E3 × E3 → E3) (exitT : E3 → E3 → ℝ),
    CapSetting G r₀ R' c₀ C M r_c p e g ρ cg Cg Mg Kg → A2Data g (e p) φ ψ ρ₂ CJ₂ → 0 < σ →
    0 < ρJ → ρJ ≤ ρ₂ → ball (e p) ρJ ⊆ e.target →
    ContinuousOn (fun q : (E3 × E3) × ℝ => DΦ₂ q.1 q.2) (univ ×ˢ Ici 0) →
    (∀ q τ, 0 ≤ τ → IsUnit (DΦ₂ q τ)) →
    ContinuousOn (fun q : E3 × E3 => exitT q.1 q.2) (smallLaunches G (e.symm '' ball (e p) ρJ) σ) →
    0 < ρm → ρm ≤ ρJ → 0 < τm →
    (∀ q ∈ smallLaunches G (e.symm '' ball (e p) ρm) σ, τm ≤ exitT q.1 q.2) →
    ∃ ρ₀ > 0, ρ₀ ≤ ρm ∧ ∀ ρ₁ ∈ Ioc 0 ρ₀, ∀ (χ : ℝ → ℝ) (S : ℝ), SlopeCut χ S →
      ∃ h₀ > 0, ∃ B : ℝ, ∀ h ∈ Ioo 0 h₀, ∀ (b : Bool) (i j : Fin 3),
        Measurable (cutAmp G DΦ₂ e g φ ψ exitT χ (e p) ρ₁ h b i j) ∧
        ∀ q, |cutAmp G DΦ₂ e g φ ψ exitT χ (e p) ρ₁ h b i j q| ≤ B

/-- Off the off-diagonal pairs of the ball, `cutAmp` is `0`. -/
theorem cutAmp_of_not {G : Form3D} {DΦ₂ : Weight} {e : OpenPartialHomeomorph E3 E3} {g : Form3D}
    {φ : E3 × E3 → ℝ → E3 × E3} {ψ : E3 × E3 → E3} {exitT : E3 → E3 → ℝ} {χ : ℝ → ℝ}
    {x₁ : E3} {ρ₁ h : ℝ} {b : Bool} {i j : Fin 3} {q : E3 × E3}
    (hq : ¬ (q.1 ∈ ball x₁ ρ₁ ∧ q.2 ∈ ball x₁ ρ₁ ∧ q.1 ≠ q.2)) :
    cutAmp G DΦ₂ e g φ ψ exitT χ x₁ ρ₁ h b i j q = 0 := by
  simp only [cutAmp, hq, ite_false]

end MathlibExt.Analysis.Scattering.ChordKernelReg3D
