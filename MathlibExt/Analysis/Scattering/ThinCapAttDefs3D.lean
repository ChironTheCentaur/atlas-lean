/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ThinCapDefs3D

/-!
# The X-ray transform with matrix weights on a curved shell: definitions and statements (`BR-13n`)

For `N ≥ 1`, a weight `W(x, v) : ℝᴺ →L ℝᴺ`, invertible and `C²` near the shell, and
`f : ℝ³ → ℝᴺ`, the weighted transform along a unit-speed chord `γ` of the shell
`r₀ ≤ ‖x‖ ≤ R`, with both ends on `S_R`, is `∫_a^b W(γ t, γ' t) f(γ t) dt`.
The target is its injectivity (`WA7Statement`) for a `C³` metric with the collar bounds and the
convexity condition of #1624, with no smallness of `W`.

Corollaries:
* the attenuated transform `∫ exp(-∫_t^b a) f` (`AttA7Statement`, `N = 1`);
* the transform of a `GL_N` connection, where `W` is the inverse parallel transport.

The route copies the scalar thin-cap route of #1624 (`A1`–`A7`). The one new idea is to
normalise at the launch. On the chord launched at `z` with velocity `v`, the data are multiplied by
`W(z, v)⁻¹` (`wChordIntegral`). On a thin cap the weighted cap form is then the two-sheet kernel
form, with the matrix amplitude `J · (A₊ + A₋)/2`, where `A₊ = W(z, v_{zy})⁻¹ W(y, v'_{zy})` is the
forward sheet and `A₋ = W(z, -v_{zy})⁻¹ W(y, -v'_{zy})` the backward one (the chord reaches `y`
with `-v'`). This is a function of the pair `(z, y)` and is `I` on the diagonal. So `A4` applies
entry by entry, with `a = δᵢⱼ`, although the
weight depends on the direction. This is how `V4` treats the `6 × 6` weight of the vector line.

* `WA3Statement`: the weighted cap form is the kernel form, with entrywise amplitudes with `A4`'s
  bounds.
* `WA6Statement`: coercivity of the weighted cap form on every thin enough cap.
* `WA7MeasurableStatement`: injectivity on one cap from the weighted data of the cap's chords.
* `WA7Statement`: injectivity on the shell.
* `AttA7Statement`: the attenuated transform, and `attA7_zero`, which recovers #1624's `A7` at
  `a = 0`.

## Scope

PSUZ take `C^∞` weights. Here the weight is `C²` near the shell, and the metric `C³`, as in #1624.
That is this route's choice and not theirs.

## References

No mathematical novelty is claimed. Injectivity of the X-ray transform with matrix weights, and of
the attenuated and connection transforms, on manifolds with a strictly convex foliation is in
Paternain–Salo–Uhlmann–Zhou, by the Uhlmann–Vasy method.

* G. P. Paternain, M. Salo, G. Uhlmann, H. Zhou, *The geodesic X-ray transform with matrix weights*,
  Amer. J. Math. 141 (2019), 1707–1750.
* G. Uhlmann, A. Vasy, *The inverse problem for the local geodesic ray transform*,
  Invent. Math. 205 (2016), 83–120.

Earlier results for the attenuated transform are in two dimensions: Arbuzov–Bukhgeim–Kazantsev
(1998) in the plane, and Salo–Uhlmann (2011) on simple surfaces.

* E. V. Arbuzov, A. L. Bukhgeim, S. G. Kazantsev, *Two-dimensional tomography problems and the
  theory of A-analytic functions*, Siberian Adv. Math. 8 (1998), 1–20.
* M. Salo, G. Uhlmann, *The attenuated ray transform on simple surfaces*, J. Differential Geom. 88
  (2011), 161–187.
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
open MathlibExt.Analysis.Scattering.GeodesicFlowC2Dependence3D
open MathlibExt.Analysis.Scattering.ThinCapDefs3D
open MathlibExt.Analysis.Scattering.GlobalCapBoxPatching3D
open MathlibExt.Analysis.Scattering.GeodesicExpMapKernelSplit3D
open MathlibExt.Analysis.Scattering.GeodesicKernelDiagonalSplit3D

noncomputable section

namespace MathlibExt.Analysis.Scattering.ThinCapAttDefs3D

/-- The values: `ℝᴺ` with its Euclidean norm. -/
abbrev Vec (N : ℕ) : Type := EuclideanSpace ℝ (Fin N)

/-- A matrix weight on the tangent bundle: `W x v : ℝᴺ →L ℝᴺ`. -/
abbrev MWeight (N : ℕ) : Type := E3 → E3 → Vec N →L[ℝ] Vec N

/-- `W` is a weight of the shell: on `V × {v ≠ 0}`, for an open `V` containing the closed shell,
it is `C²` and invertible. (The product form makes the neighbourhood uniform in `v`, so a chart
pulls it back to a ball weight near any cap, including the part of the ball outside the shell.) -/
structure IsShellWeight {N : ℕ} (W : MWeight N) (r₀ R : ℝ) : Prop where
  exists_open : ∃ V : Set E3, IsOpen V ∧ outerShell3D r₀ R ⊆ V ∧
    ContDiffOn ℝ 2 (fun q : E3 × E3 => W q.1 q.2) (V ×ˢ {v | v ≠ 0}) ∧
    ∀ x ∈ V, ∀ v : E3, v ≠ 0 → IsUnit (W x v)

/-- `W` is a weight near the ball `B̄(x₁, ρ)`: on an open set containing every `(x, v)` with
`x ∈ B̄(x₁, ρ)` and `v ≠ 0`, it is `C²` and invertible. This is what the cap pieces ask, in the
chart, where the weight is pulled back from the shell's and known only near the cap. -/
structure IsBallWeight {N : ℕ} (W : MWeight N) (x₁ : E3) (ρ : ℝ) : Prop where
  exists_open : ∃ U : Set (E3 × E3), IsOpen U ∧
    (∀ x ∈ closedBall x₁ ρ, ∀ v : E3, v ≠ 0 → (x, v) ∈ U) ∧
    ContDiffOn ℝ 2 (fun q : E3 × E3 => W q.1 q.2) U ∧ ∀ q ∈ U, IsUnit (W q.1 q.2)

/-! ## The weighted transform -/

/-- `f`'s weighted transform vanishes: over every unit-speed chord of the shell with both ends on
`S_R`, `∫_a^b W(γ t, γ' t) f(γ t) dt = 0`. -/
def WShellXRayVanishes {N : ℕ} (g : Form3D) (Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ) (r₀ R : ℝ)
    (W : MWeight N) (f : E3 → Vec N) : Prop :=
  ∀ (γ γ' γ'' : ℝ → E3) (a b : ℝ), a < b → ShellGeodesicOn g Dg γ γ' γ'' r₀ R a b →
    ‖γ a‖ = R → ‖γ b‖ = R → ∫ t in a..b, W (γ t) (γ' t) (f (γ t)) = 0

/-- The attenuated transform vanishes: `∫_a^b exp(-∫_t^b a(γ s) ds) f(γ t) dt = 0` on every
chord. -/
def AttShellXRayVanishes (g : Form3D) (Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ) (r₀ R : ℝ)
    (att f : E3 → ℝ) : Prop :=
  ∀ (γ γ' γ'' : ℝ → E3) (a b : ℝ), a < b → ShellGeodesicOn g Dg γ γ' γ'' r₀ R a b →
    ‖γ a‖ = R → ‖γ b‖ = R → ∫ t in a..b, rexp (-∫ s in t..b, att (γ s)) * f (γ t) = 0

/-! ## The weighted cap form -/

/-- `I` is the weighted integral of `F` over a chord of the shell that passes `z` with velocity
`v` at time `0` and has both ends on `S_R`, normalised at the launch:
`I = ∫_a^b W(z, v)⁻¹ W(γ t, γ' t) F(γ t) dt`. -/
def IsWChordIntegral {N : ℕ} (g : Form3D) (Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ) (r₀ R : ℝ)
    (W : MWeight N) (F : E3 → Vec N) (z v : E3) (I : Vec N) : Prop :=
  ∃ (γ γ' γ'' : ℝ → E3) (a b : ℝ), a < 0 ∧ 0 < b ∧ ShellGeodesicOn g Dg γ γ' γ'' r₀ R a b ∧
    γ 0 = z ∧ γ' 0 = v ∧ ‖γ a‖ = R ∧ ‖γ b‖ = R ∧
    I = ∫ t in a..b, (W z v).inverse (W (γ t) (γ' t) (F (γ t)))

open Classical in
/-- The normalised weighted integral of `F` over the chord launched at `z` with velocity `v`, and
`0` if there is no such chord. -/
def wChordIntegral {N : ℕ} (g : Form3D) (Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ) (r₀ R : ℝ)
    (W : MWeight N) (F : E3 → Vec N) (z v : E3) : Vec N :=
  if h : ∃ I, IsWChordIntegral g Dg r₀ R W F z v I then h.choose else 0

/-- The weighted cap form, `capForm` with values in `ℝᴺ`:
`∫ e^{2 D(z)/h} ⟪F z, ∫ W_h(z, w) (weighted integral along the chord launched at z) dw⟫ dz`. -/
def wCapForm {N : ℕ} (g : Form3D) (Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ) (r₀ R : ℝ) (W : MWeight N)
    (x₀ : E3) (d r η : ℝ) (Wh : ℝ → E3 → Dir → ℝ) (h : ℝ) (F : E3 → Vec N) : ℝ :=
  ∫ z, rexp (2 * capDepth x₀ d r η z / h) *
    inner ℝ (F z) (∫ w : Dir, Wh h z w • wChordIntegral g Dg r₀ R W F z (launch g z w)
      ∂(volume : Measure E3).toSphere)

/-- A bounded measurable `ℝᴺ`-valued function supported in the cap. -/
def VCapFn {N : ℕ} (x₀ : E3) (d r η : ℝ) (F : E3 → Vec N) : Prop :=
  Measurable F ∧ (∃ m, ∀ z, ‖F z‖ ≤ m) ∧ ∀ z ∉ lensCap x₀ d r η, F z = 0

/-- `LensCapCoercivity` for the weighted cap form, with `ℝᴺ`-valued test functions. -/
def WLensCapCoercivity {N : ℕ} (g : Form3D) (Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ) (r₀ R : ℝ)
    (W : MWeight N) (x₀ : E3) (d r η : ℝ) : Prop :=
  ∃ (S B h₀ c : ℝ) (k : ℕ) (Wh : ℝ → E3 → Dir → ℝ), 0 < h₀ ∧ 0 < c ∧
    (∀ h z w, |Wh h z w| ≤ B) ∧
    (∀ h ∈ Ioo 0 h₀, ∀ z ∈ lensCap x₀ d r η, ∀ w, Wh h z w ≠ 0 →
      inner ℝ (z + d • x₀) (launch g z w) ^ 2 ≤ S ^ 2 * h) ∧
    ∀ h ∈ Ioo 0 h₀, ∀ F : E3 → Vec N, VCapFn x₀ d r η F →
      ∀ φ : E3 → Vec N, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        c * h ^ k * (∫ z, Real.exp (capDepth x₀ d r η z / h) * inner ℝ (F z) (φ z)) ^ 2 ≤
          ((∫ z, ‖φ z‖ ^ 2) + ∫ z, ‖fderiv ℝ φ z‖ ^ 2) * wCapForm g Dg r₀ R W x₀ d r η Wh h F

/-! ## The pieces, as propositions -/

/-- `WA3`: `A3` for the weighted cap form. On small caps the weighted form is the two-sheet kernel
form, with one inverse exponential map and, for each entry `(i, j)`, an amplitude `J i j` with the
bounds of `A4` and diagonal value `δᵢⱼ`. The kernel `sheetKer` is linear in the amplitude, so the
two sheets, whose weight ratios differ, enter through their mean (`wRatio`): `J i j` is
`expJac⁻¹ · entry (wRatio …) i j`. The sums stay inside the `z`-integral, as the pointwise identity
gives them (no integrability in `z` is asked). -/
def WA3Statement : Prop :=
  ∀ (N : ℕ) (g : Form3D) (ρ : ℝ) (x₁ : E3) (c₀ C M K : ℝ) (W : MWeight N)
    (ρW : ℝ), GoodMetric g ρ x₁ c₀ C M K → 0 < ρW → IsBallWeight W x₁ ρW →
    ∃ (ψ : E3 × E3 → E3) (J : Fin N → Fin N → E3 × E3 → ℝ) (ρ₁ CJ : ℝ), 0 < ρ₁ ∧ ρ₁ ≤ ρW ∧ 0 ≤ CJ ∧
      SmallInvExp x₁ ψ ∧ (∀ i j, AmpBounds x₁ ρ₁ CJ (if i = j then 1 else 0) (J i j)) ∧
      ∀ (χ : ℝ → ℝ) (S d η : ℝ), SlopeCut χ S → 0 < d → d ≤ 1 → 0 < η → η < ρ / 2 →
        lensCap x₁ d ρ η ⊆ ball x₁ ρ₁ →
        ∃ h₀ > 0, ∀ h ∈ Ioo 0 h₀, ∀ F : E3 → Vec N, VCapFn x₁ d ρ η F →
          wCapForm g (metricDeriv g) (ρ / 2) (2 * ρ) W x₁ d ρ η (metricWeight g χ x₁ d) h F =
            ∫ z, rexp (2 * capDepth x₁ d ρ η z / h) * ∑ i, ∑ j, F z i *
              ∫ y, 2 * sheetKer χ x₁ d h z (ψ (z, y)) (J i j (z, y)) * F y j

/-- The launch-normalised weight between `z` and `y` on the chart chord of `A2`'s family, averaged
over the two sheets. The unit launch velocity at `z` is `u = ψ(z, y)/|ψ(z, y)|_g` and the arrival
velocity at `y` is `u' = ∂ₜφ(z, ψ(z, y))(1)/|ψ(z, y)|_g`. The forward sheet's ratio is
`W(z, u)⁻¹ W(y, u')`, the backward sheet's (launch `-u`, the chord reaching `y` with `-u'`) is
`W(z, -u)⁻¹ W(y, -u')`, and this is their mean. On the diagonal `ψ(z, z) = 0` and both velocities
vanish, so the value there is set to `I`, the limit (`AmpBounds` asks smoothness only off the
diagonal). -/
noncomputable def wRatio {N : ℕ} (g : Form3D) (φ : E3 × E3 → ℝ → E3 × E3) (ψ : E3 × E3 → E3)
    (W : MWeight N) (p : E3 × E3) : Vec N →L[ℝ] Vec N :=
  let n := (√(g p.1 (ψ p) (ψ p)))⁻¹
  haveI := Classical.propDecidable (p.1 = p.2)
  if p.1 = p.2 then ContinuousLinearMap.id ℝ (Vec N) else
    (1 / 2 : ℝ) • ((W p.1 (n • ψ p)).inverse ∘L W p.2 (n • (φ (p.1, ψ p) 1).2) +
      (W p.1 (-(n • ψ p))).inverse ∘L W p.2 (-(n • (φ (p.1, ψ p) 1).2)))

/-- The entry `(i, j)` of a linear map of `ℝᴺ`. -/
def entry {N : ℕ} (A : Vec N →L[ℝ] Vec N) (i j : Fin N) : ℝ :=
  inner ℝ (EuclideanSpace.single i 1) (A (EuclideanSpace.single j 1))

/-- `WRatio`: with `A2`'s geodesic family and inverse exponential map, every entry of the
launch-normalised weight has `A4`'s amplitude bounds with diagonal value `δᵢⱼ`, on a small ball.
This is the amplitude factor that `WA3` multiplies `A3`'s `expJac⁻¹` by. -/
def WRatioStatement : Prop :=
  ∀ (N : ℕ) (g : Form3D) (x₁ : E3) (C S P : Set (E3 × E3)) (δ T : ℝ)
    (φ : E3 × E3 → ℝ → E3 × E3) (ψ : E3 × E3 → E3) (ρA : ℝ) (W : MWeight N) (ρW : ℝ),
    SmoothMetric g → IsGeodesicFamily g univ C S δ T φ P → 0 < ρA → SmallInvExp x₁ ψ →
    (∀ z ∈ ball x₁ ρA, ∀ y ∈ ball x₁ ρA, (z, ψ (z, y)) ∈ P ∧ expMap g φ (z, ψ (z, y)) = y) →
    0 < ρW → IsBallWeight W x₁ ρW →
    ∃ ρ₂ CW : ℝ, 0 < ρ₂ ∧ ρ₂ ≤ min ρA ρW ∧ 0 ≤ CW ∧
      ∀ i j, AmpBounds x₁ ρ₂ CW (if i = j then 1 else 0) (fun p => entry (wRatio g φ ψ W p) i j)

/-- `WA6`: coercivity of the weighted cap form on every thin enough cap, for a `GoodMetric`. -/
def WA6Statement : Prop :=
  ∀ (N : ℕ) (g : Form3D) (ρ : ℝ) (x₁ : E3) (c₀ C M K d : ℝ) (W : MWeight N) (ρW : ℝ),
    GoodMetric g ρ x₁ c₀ C M K → 0 < ρW → IsBallWeight W x₁ ρW → 0 < d → d ≤ 1 →
    ∃ η₀ > 0, ∀ η ∈ Ioo 0 η₀, WLensCapCoercivity g (metricDeriv g) (ρ / 2) (2 * ρ) W x₁ d ρ η

/-- `WA7`, first step: injectivity on one cap from the weighted data of the chords in the cap
cone. -/
def WA7MeasurableStatement : Prop :=
  ∀ (N : ℕ) (g : Form3D) (ρ : ℝ) (x₁ : E3) (c₀ C M K d η : ℝ) (W : MWeight N) (ρW : ℝ),
    GoodMetric g ρ x₁ c₀ C M K → 0 < ρW → IsBallWeight W x₁ ρW → 0 < d → d ≤ 1 → 0 < η →
    η ≤ ρ / 2 → lensCap x₁ d ρ η ⊆ ball x₁ ρW →
    WLensCapCoercivity g (metricDeriv g) (ρ / 2) (2 * ρ) W x₁ d ρ η →
    ∀ F : E3 → Vec N, VCapFn x₁ d ρ η F →
    (∀ (γ γ' γ'' : ℝ → E3) (a b s : ℝ), a < b →
      ShellGeodesicOn g (metricDeriv g) γ γ' γ'' (ρ / 2) (2 * ρ) a b →
      ‖γ a‖ = 2 * ρ → ‖γ b‖ = 2 * ρ → s ∈ Icc a b → γ s ∈ lensCap x₁ d ρ η →
      InCapCone x₁ d ρ η (convexConst c₀ C M ((1 + d) * (2 * ρ))) (γ s) (γ' s) →
      ∫ t in a..b, W (γ t) (γ' t) (F (γ t)) = 0) →
    ∀ᵐ z, 0 < capDepth x₁ d ρ η z → F z = 0

/-- `WA7`: injectivity of the X-ray transform with matrix weights on the shell, for a `C³` metric
with convex spheres. -/
def WA7Statement : Prop :=
  ∀ (N : ℕ) (G : Form3D) (r₀ R c₀ C M : ℝ) (W : MWeight N), SmoothMetric G → 0 < r₀ → r₀ < R →
    0 < c₀ → 0 < C → 0 ≤ M → CollarMetricBounds G (metricDeriv G) r₀ R c₀ C M →
    3 / (2 * c₀) * M * R < 1 → IsShellWeight W r₀ R →
    ∀ f : E3 → Vec N, ContinuousOn f (outerShell3D r₀ R) →
      WShellXRayVanishes G (metricDeriv G) r₀ R W f → ∀ z ∈ outerShell3D r₀ R, f z = 0

/-- `AttA7`: injectivity of the attenuated X-ray transform on the shell, for a `C³` metric with
convex spheres and any `C³` attenuation. -/
def AttA7Statement : Prop :=
  ∀ (G : Form3D) (r₀ R c₀ C M : ℝ) (att : E3 → ℝ), SmoothMetric G → 0 < r₀ → r₀ < R → 0 < c₀ →
    0 < C → 0 ≤ M → CollarMetricBounds G (metricDeriv G) r₀ R c₀ C M →
    3 / (2 * c₀) * M * R < 1 → ContDiff ℝ 3 att →
    ∀ f : E3 → ℝ, ContinuousOn f (outerShell3D r₀ R) →
      AttShellXRayVanishes G (metricDeriv G) r₀ R att f → ∀ z ∈ outerShell3D r₀ R, f z = 0

/-- `AttW`: an attenuation gives a weight of the shell (`N = 1`) that is, on every chord, a
nonzero constant times `exp(-∫_t^b a)`. (For instance `exp(-∫_0^{τ(x,v)} a)`, with `τ` the exit
time through a larger sphere `S_{R'}`, which the chords of the shell cross transversally; inward or
trapped states, where `τ` may not exist, are handled by a cutoff in the exponent that is `1` near
the compact set of shell-chord states.) -/
def AttWStatement : Prop :=
  ∀ (G : Form3D) (r₀ R c₀ C M : ℝ) (att : E3 → ℝ), SmoothMetric G → 0 < r₀ → r₀ < R → 0 < c₀ →
    0 < C → 0 ≤ M → CollarMetricBounds G (metricDeriv G) r₀ R c₀ C M →
    3 / (2 * c₀) * M * R < 1 → ContDiff ℝ 3 att →
    ∃ W : MWeight 1, IsShellWeight W r₀ R ∧
      ∀ (γ γ' γ'' : ℝ → E3) (a b : ℝ), a < b →
        ShellGeodesicOn G (metricDeriv G) γ γ' γ'' r₀ R a b →
        ‖γ a‖ = R → ‖γ b‖ = R → ∃ κ : ℝ, κ ≠ 0 ∧ ∀ t ∈ Icc a b, ∀ u : Vec 1,
          W (γ t) (γ' t) u = (κ * rexp (-∫ s in t..b, att (γ s))) • u

/-- The identity is a weight of every shell: the unweighted case. -/
theorem isShellWeight_id (N : ℕ) (r₀ R : ℝ) :
    IsShellWeight (fun _ _ => ContinuousLinearMap.id ℝ (Vec N)) r₀ R :=
  ⟨⟨univ, isOpen_univ, subset_univ _, contDiffOn_const, fun _ _ _ _ => isUnit_one⟩⟩

/-! ## Consistency with #1624 at zero attenuation -/

/-- With no attenuation the attenuated data are the X-ray data. -/
theorem attShellXRayVanishes_zero_iff (g : Form3D) (Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ)
    (r₀ R : ℝ) (f : E3 → ℝ) :
    AttShellXRayVanishes g Dg r₀ R (fun _ => 0) f ↔ ShellXRayVanishes g Dg r₀ R f := by
  simp [AttShellXRayVanishes, ShellXRayVanishes]

/-- At `a = 0` the attenuated statement gives `A7` of #1624. -/
theorem attA7_zero (h : AttA7Statement) : A7Statement :=
  fun G r₀ R c₀ C M hG hr₀ hrR hc₀ hC hM hb hconv f hf hx =>
    h G r₀ R c₀ C M (fun _ => 0) hG hr₀ hrR hc₀ hC hM hb hconv contDiff_const f hf
      ((attShellXRayVanishes_zero_iff _ _ _ _ _).2 hx)

end MathlibExt.Analysis.Scattering.ThinCapAttDefs3D
