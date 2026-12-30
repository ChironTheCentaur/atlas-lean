/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.DecayKernelHalfSobolev3D
public import MathlibExt.Analysis.Scattering.FlatCapFormBound3D
public import MathlibExt.Analysis.Scattering.CurvedNoReturnChords3D

/-!
# Shared definitions for the thin-cap route to the curved cap estimate (`BR-13`)

The curved cap estimate is reduced to the flat one (`FlatCapFormBound3D`) by comparing the two
kernels on a thin cap, in coordinates in which the metric is Euclidean to first order at the
touching point `x₁`. This file fixes the objects the pieces `A1` to `A7` share, and states each
piece as a proposition. Nothing is proved here except elementary facts about the definitions.

* `slope`, `sheetKer`: one sheet of the cap kernel, for a displacement `V` and an amplitude `j`;
* `metricWeight`: the launch weight `capWeight χ / |w|_g`, whose curved kernel has no metric factor;
* `SmallInvExp`, `AmpBounds`: what is used of the inverse exponential map and of the amplitude;
* `RateKernel`: a kernel bounded by `A e^{-c|x-y|} / |x-y|`, with gradient `A e^{-c|x-y|} / |x-y|²`;
* `GoodMetric`: a `C³` metric, Euclidean to first order at `x₁`, with the convexity bound on a ball;
* `CapChart`: coordinates near a boundary point that bring a metric to that form.

## References

* G. Uhlmann, A. Vasy, *The inverse problem for the local geodesic ray transform*, Invent. Math.
  205 (2016), 83-120, doi:10.1007/s00222-015-0631-7.
* A. Vasy, *A semiclassical approach to geometric X-ray transforms in the presence of convexity*,
  arXiv:2012.14307.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric Real
open scoped ContDiff
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D hiding E3
open MathlibExt.Analysis.Scattering.CurvedGrazingGeodesicExistencePicard3D
open MathlibExt.Analysis.Scattering.OuterShellLocalToGlobalLayerPeeling3D
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.UVLensCapArtificialBoundary3D
open MathlibExt.Analysis.Scattering.LensCapCarlemanInjectivity3D
open MathlibExt.Analysis.Scattering.FlatCapRescalingToLaunchOp3D
open MathlibExt.Analysis.Scattering.GlobalCapBoxPatching3D
open MathlibExt.Analysis.Scattering.GlobalCapDuality3D
open MathlibExt.Analysis.Scattering.TwoSidedGrazingFlowRegularity3D
open MathlibExt.Analysis.Scattering.GeodesicFlowC2Dependence3D
open MathlibExt.Analysis.Scattering.CurvedNoReturnChords3D
open MathlibExt.Analysis.Scattering.GeodesicExpMapKernelSplit3D
open MathlibExt.Analysis.Scattering.GeodesicKernelDiagonalSplit3D

noncomputable section

namespace MathlibExt.Analysis.Scattering.ThinCapDefs3D

/-! ## Kernels -/

/-- The slope of a displacement `V` at `z`, at the scale `√h` of the cap. -/
def slope (x₁ : E3) (d h : ℝ) (z V : E3) : ℝ := inner ℝ (z + d • x₁) V / (‖V‖ * √h)

/-- One sheet of the cap kernel. The forward and the backward sheet have the same kernel when `χ` is
even. -/
def sheetKer (χ : ℝ → ℝ) (x₁ : E3) (d h : ℝ) (z V : E3) (j : ℝ) : ℝ :=
  gaussCut χ (slope x₁ d h z V) * (‖V‖ ^ 2)⁻¹ * j

/-- The launch weight `capWeight χ` divided by the metric length of the direction. -/
def metricWeight (g : Form3D) (χ : ℝ → ℝ) (x₁ : E3) (d h : ℝ) (z : E3) (w : Dir) : ℝ :=
  capWeight χ x₁ d h z w / √(g z w w)

/-- A smooth slope cut-off. -/
structure SlopeCut (χ : ℝ → ℝ) (S : ℝ) : Prop where
  pos : 0 < S
  smooth : ContDiff ℝ 2 χ
  even : ∀ l, χ (-l) = χ l
  mem : ∀ l, 0 ≤ χ l ∧ χ l ≤ 1
  zero : ∀ l, S ≤ |l| → χ l = 0

/-- `|k(x, y)| ≤ A e^{-c|x-y|} / |x-y|` and `|∇k(x, y)| ≤ A e^{-c|x-y|} / |x-y|²`. -/
structure RateKernel (c : ℝ) (k : E3 × E3 → ℝ) (A : ℝ) : Prop where
  A_nonneg : 0 ≤ A
  smooth : ∀ p, p.1 ≠ p.2 → ContDiffAt ℝ 1 k p
  le : ∀ p, p.1 ≠ p.2 → |k p| ≤ A * rexp (-(c * ‖p.1 - p.2‖)) * ‖p.1 - p.2‖⁻¹
  le' : ∀ p, p.1 ≠ p.2 → ‖fderiv ℝ k p‖ ≤ A * rexp (-(c * ‖p.1 - p.2‖)) * (‖p.1 - p.2‖ ^ 2)⁻¹

/-- The squared `H^{-1/2}` norm. `capHalfNorm` is its value at the function in the chart. -/
def halfNorm (lam : ℝ) (u : E3 → ℝ) : ℝ :=
  ∫ ξ, ‖FourierTransform.fourier (fun x => (u x : ℂ)) ξ‖ ^ 2 / √(lam + π ^ 2 * ‖ξ‖ ^ 2)

theorem halfNorm_scaled (lam : ℝ) (O : E3 ≃ₗᵢ[ℝ] E3) (x₁ : E3) (d c h : ℝ) (F : E3 → ℝ) :
    halfNorm lam (scaled h c (framed O x₁ d F)) = capHalfNorm lam O x₁ d c h F := rfl

/-! ## What is used of the inverse exponential map -/

/-- `ψ(z, y)` is `y - z` up to `ε |y - z|²` near `(x₁, x₁)`, for every `ε`, with its derivative. -/
def SmallInvExp (x₁ : E3) (ψ : E3 × E3 → E3) : Prop :=
  ∀ ε > 0, ∃ ρ > 0, ∀ p : E3 × E3, p.1 ∈ ball x₁ ρ → p.2 ∈ ball x₁ ρ →
    ContDiffAt ℝ 1 ψ p ∧ ‖ψ p - (p.2 - p.1)‖ ≤ ε * ‖p.2 - p.1‖ ^ 2 ∧
    ‖fderiv ℝ ψ p - (ContinuousLinearMap.snd ℝ E3 E3 - ContinuousLinearMap.fst ℝ E3 E3)‖ ≤
      ε * ‖p.2 - p.1‖

/-- An amplitude on `ball x₁ ρ`, `C¹` off the diagonal with bounded gradient, and `a` on it. -/
structure AmpBounds (x₁ : E3) (ρ C a : ℝ) (J : E3 × E3 → ℝ) : Prop where
  smooth : ∀ p : E3 × E3, p.1 ∈ ball x₁ ρ → p.2 ∈ ball x₁ ρ → p.1 ≠ p.2 → ContDiffAt ℝ 1 J p
  sub_le : ∀ p : E3 × E3, p.1 ∈ ball x₁ ρ → p.2 ∈ ball x₁ ρ → |J p - a| ≤ C * ‖p.2 - p.1‖
  deriv_le : ∀ p : E3 × E3, p.1 ∈ ball x₁ ρ → p.2 ∈ ball x₁ ρ → p.1 ≠ p.2 →
    ‖fderiv ℝ J p‖ ≤ C

/-! ## Metrics -/

/-- A `C³` metric on `ℝ³`: symmetric and positive definite at each point. -/
structure SmoothMetric (g : Form3D) : Prop where
  smooth : ContDiff ℝ 3 g
  symm : ∀ x u w, g x u w = g x w u
  coercive : ∀ x, IsCoercive (g x)

/-- The metric of the comparison: Euclidean to first order at `x₁ ∈ S_ρ`, with the bounds of the
collar on the shell `ρ/2 ≤ |x| ≤ 2ρ` and the convexity condition up to radius `4ρ`. -/
structure GoodMetric (g : Form3D) (ρ : ℝ) (x₁ : E3) (c₀ C M K : ℝ) : Prop extends
    SmoothMetric g where
  ρ_pos : 0 < ρ
  norm_x₁ : ‖x₁‖ = ρ
  eq_euclid : ∀ u w, g x₁ u w = inner ℝ u w
  deriv_eq_zero : fderiv ℝ g x₁ = 0
  c₀_pos : 0 < c₀
  lower : ∀ x w, c₀ * ‖w‖ ^ 2 ≤ g x w w
  C_pos : 0 < C
  M_nonneg : 0 ≤ M
  K_nonneg : 0 ≤ K
  bounds : CollarMetricBounds g (metricDeriv g) (ρ / 2) (2 * ρ) c₀ C M
  lipschitz : DerivLipschitz (metricDeriv g) (2 * ρ) K
  convex : 3 / (2 * c₀) * M * (4 * ρ) < 1

/-- Coordinates `e` near `p ∈ S_r` in which the metric `G` becomes `g` near `x₁ = e p`, and the
ball of radius `r` lies in the ball of radius `ρ`. -/
structure CapChart (G : Form3D) (r : ℝ) (p : E3) (e : OpenPartialHomeomorph E3 E3) (g : Form3D)
    (ρ : ℝ) : Prop where
  mem : p ∈ e.source
  smooth : ContDiffOn ℝ ∞ e e.source
  smooth_symm : ContDiffOn ℝ ∞ e.symm e.target
  isometry : ∀ y ∈ e.target, ∀ a b : E3,
    g y a b = G (e.symm y) (fderiv ℝ e.symm y a) (fderiv ℝ e.symm y b)
  inside : ∀ x ∈ e.source, ‖x‖ ≤ r → ‖e x‖ ≤ ρ

/-! ## The pieces, as propositions -/

/-- `A1`: the Schur bound at any exponential rate, for two functions. -/
def A1Statement : Prop :=
  ∀ lam c : ℝ, 0 < lam → 0 < c → ∃ C : ℝ, 0 < C ∧ ∀ (k : E3 × E3 → ℝ) (A : ℝ), RateKernel c k A →
    ∀ u v : E3 → ℝ, Integrable u → MemLp u 2 → Integrable v → MemLp v 2 →
      Integrable (fun p : E3 × E3 => k p * (u p.1 * v p.2)) ∧
      |∫ p : E3 × E3, k p * (u p.1 * v p.2)| ≤ C * A * (halfNorm lam u + halfNorm lam v)

/-- `A2`: the geodesics near `(x₁, 0)` form a family; its exponential map has an inverse `ψ` on
a ball, close to `y - z`, and the Jacobian is an amplitude equal to `1` on the diagonal. -/
def A2Statement : Prop :=
  ∀ (g : Form3D) (x₁ : E3), SmoothMetric g → fderiv ℝ g x₁ = 0 →
    ∃ (C S P : Set (E3 × E3)) (δ T : ℝ) (φ : E3 × E3 → ℝ → E3 × E3) (ψ : E3 × E3 → E3)
      (ρ₁ CJ : ℝ), IsGeodesicFamily g univ C S δ T φ P ∧ 0 < ρ₁ ∧ 0 ≤ CJ ∧ SmallInvExp x₁ ψ ∧
      AmpBounds x₁ ρ₁ CJ 1 (fun p => (expJac g φ (p.1, ψ p))⁻¹) ∧
      (∀ z ∈ ball x₁ ρ₁, ∀ w ∈ ball (0 : E3) ρ₁,
        (z, w) ∈ P ∧ 0 < expJac g φ (z, w) ∧ ψ (z, expMap g φ (z, w)) = w) ∧
      ∀ z ∈ ball x₁ ρ₁, ∀ y ∈ ball x₁ ρ₁, (z, ψ (z, y)) ∈ P ∧ expMap g φ (z, ψ (z, y)) = y

/-- `A3`: on small caps the form is the two-sheet kernel form, with an inverse exponential map and
an amplitude that have the bounds `A4` uses. -/
def A3Statement : Prop :=
  ∀ (g : Form3D) (ρ : ℝ) (x₁ : E3) (c₀ C M K : ℝ), GoodMetric g ρ x₁ c₀ C M K →
    ∃ (ψ : E3 × E3 → E3) (J : E3 × E3 → ℝ) (ρ₁ CJ : ℝ), 0 < ρ₁ ∧ 0 ≤ CJ ∧ SmallInvExp x₁ ψ ∧
      AmpBounds x₁ ρ₁ CJ 1 J ∧
      ∀ (χ : ℝ → ℝ) (S d η : ℝ), SlopeCut χ S → 0 < d → d ≤ 1 → 0 < η → η < ρ / 2 →
        lensCap x₁ d ρ η ⊆ ball x₁ ρ₁ →
        ∃ h₀ > 0, ∀ h ∈ Ioo 0 h₀, ∀ F, CapFn x₁ d ρ η F →
          capForm g (metricDeriv g) (ρ / 2) (2 * ρ) x₁ d ρ η (metricWeight g χ x₁ d) h F =
            ∫ z, rexp (2 * capDepth x₁ d ρ η z / h) * F z *
              ∫ y, 2 * sheetKer χ x₁ d h z (ψ (z, y)) (J (z, y)) * F y

/-- `A4`: one sheet of the difference kernel, in the chart, is a `RateKernel` with a small
constant. -/
def A4Statement : Prop :=
  ∃ c : ℝ, 0 < c ∧
  ∀ (ρ d S a ρJ CJ : ℝ) (x₁ : E3) (O : E3 ≃ₗᵢ[ℝ] E3) (χ : ℝ → ℝ) (ψ : E3 × E3 → E3),
    0 < ρ → ‖x₁‖ = ρ → 0 < d → d ≤ 1 → O x₁ = ρ • EuclideanSpace.single 2 1 → SlopeCut χ S →
    SmallInvExp x₁ ψ → 0 < ρJ → 0 ≤ CJ →
    ∀ A > 0, ∃ ρ₀ > 0, ∀ η : ℝ, 0 < η → lensCap x₁ d ρ η ⊆ ball x₁ ρ₀ →
      ∃ h₀ > 0, ∀ h ∈ Ioo 0 h₀, ∀ J : E3 × E3 → ℝ, AmpBounds x₁ ρJ CJ a J →
        ∃ k : E3 × E3 → ℝ, RateKernel c k A ∧
          ∀ z ∈ lensCap x₁ d ρ η, ∀ y ∈ lensCap x₁ d ρ η, z ≠ y →
            h * rexp ((capDepth x₁ d ρ η z - capDepth x₁ d ρ η y) / h) *
                (sheetKer χ x₁ d h z (ψ (z, y)) (J (z, y)) - sheetKer χ x₁ d h z (y - z) a) =
              k (chart h ((1 + d) * ρ - η) (O (z + d • x₁)),
                chart h ((1 + d) * ρ - η) (O (y + d • x₁)))

/-- `A5`, coordinates: every boundary point of a convex sphere has a `CapChart` to a
`GoodMetric`. -/
def A5ChartStatement : Prop :=
  ∀ (G : Form3D) (r₀ R r c₀ C M : ℝ) (p : E3), SmoothMetric G → 0 < r₀ → r₀ < r → r ≤ R →
    ‖p‖ = r → 0 < c₀ → 0 < C → 0 ≤ M → CollarMetricBounds G (metricDeriv G) r₀ R c₀ C M →
    3 / (2 * c₀) * M * R < 1 →
    ∃ (e : OpenPartialHomeomorph E3 E3) (g : Form3D) (ρ c₀' C' M' K' : ℝ),
      CapChart G r p e g ρ ∧ GoodMetric g ρ (e p) c₀' C' M' K'

/-- `A5`, geodesics: the inverse chart maps unit-speed geodesics to unit-speed geodesics. -/
def A5GeodesicStatement : Prop :=
  ∀ (G g : Form3D) (r ρ : ℝ) (p : E3) (e : OpenPartialHomeomorph E3 E3), SmoothMetric G →
    SmoothMetric g → CapChart G r p e g ρ → ∀ (γ γ' γ'' : ℝ → E3) (a b : ℝ), a < b →
    GeodesicOn g (metricDeriv g) γ γ' γ'' a b → (∀ t ∈ Icc a b, γ t ∈ e.target) →
    ∃ ζ'' : ℝ → E3, GeodesicOn G (metricDeriv G) (fun t => e.symm (γ t))
      (fun t => fderiv ℝ e.symm (γ t) (γ' t)) ζ'' a b

/-- `A6`: coercivity on every thin enough cap, for a `GoodMetric`. -/
def A6Statement : Prop :=
  ∀ (g : Form3D) (ρ : ℝ) (x₁ : E3) (c₀ C M K d : ℝ), GoodMetric g ρ x₁ c₀ C M K → 0 < d →
    d ≤ 1 → ∃ η₀ > 0, ∀ η ∈ Ioo 0 η₀,
      LensCapCoercivity g (metricDeriv g) (ρ / 2) (2 * ρ) x₁ d ρ η

/-- `A7`, first step: `lensCapInjectivity_of_coercivity` for a measurable bounded function, which is
what the chart gives when `p` lies on the outer sphere `S_R`. -/
def A7MeasurableStatement : Prop :=
  ∀ (g : Form3D) (ρ : ℝ) (x₁ : E3) (c₀ C M K d η : ℝ), GoodMetric g ρ x₁ c₀ C M K → 0 < d →
    d ≤ 1 → 0 < η → η ≤ ρ / 2 →
    LensCapCoercivity g (metricDeriv g) (ρ / 2) (2 * ρ) x₁ d ρ η → ∀ F, CapFn x₁ d ρ η F →
    (∀ (γ γ' γ'' : ℝ → E3) (a b s : ℝ), a < b →
      ShellGeodesicOn g (metricDeriv g) γ γ' γ'' (ρ / 2) (2 * ρ) a b →
      ‖γ a‖ = 2 * ρ → ‖γ b‖ = 2 * ρ → s ∈ Icc a b → γ s ∈ lensCap x₁ d ρ η →
      InCapCone x₁ d ρ η (convexConst c₀ C M ((1 + d) * (2 * ρ))) (γ s) (γ' s) →
      ∫ t in a..b, F (γ t) = 0) →
    ∀ᵐ z, 0 < capDepth x₁ d ρ η z → F z = 0

/-- `A7`: injectivity of the X-ray transform of the shell, for a `C³` metric with convex spheres. -/
def A7Statement : Prop :=
  ∀ (G : Form3D) (r₀ R c₀ C M : ℝ), SmoothMetric G → 0 < r₀ → r₀ < R → 0 < c₀ → 0 < C → 0 ≤ M →
    CollarMetricBounds G (metricDeriv G) r₀ R c₀ C M → 3 / (2 * c₀) * M * R < 1 →
    ∀ f : E3 → ℝ, ContinuousOn f (outerShell3D r₀ R) →
      ShellXRayVanishes G (metricDeriv G) r₀ R f → ∀ z ∈ outerShell3D r₀ R, f z = 0

end MathlibExt.Analysis.Scattering.ThinCapDefs3D
