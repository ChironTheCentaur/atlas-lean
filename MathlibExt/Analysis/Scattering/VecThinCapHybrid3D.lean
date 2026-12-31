/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.VecThinCapDefs3D

/-!
# The chart form of the curved vector thin-cap line (`BR-13c-1`, `V0` part 2)

The curved per-cap estimate is proved in the coordinates of `A5`'s `CapChart`, where the metric
is Euclidean to first order at the cap point. Only base points move into the chart: the vector
field keeps its global components, and the transform stays #1579's global `chordTransform`, with
its weight `DΦ₂` and its exits on `S_{R'}`. This file fixes the objects of that hybrid form and
states the three pieces that use the chart.

* `pullField e F`: a field on the chart pulled back to global points, with no frame change.
* `chartLaunch e g x w`: the global launch of a chart direction, `D(e⁻¹)(x) (w/|w|_g)`.
* `hybridCapForm`, `HybridCoercivity`: #1600's `vecCapForm` and `VecLensCapCoercivity` with chart
  base points and global transforms. For the identity chart they are #1600's own
  (`hybridCapForm_refl`, `hybridCoercivity_refl_iff`), which is the check that the statements
  can hold where the Euclidean instance lives.
* `projPL`, `normL`: `P_v` as a linear map, and the normalized launch weight
  `metricWeight · P_v ∘ snd ∘ DΦ₂((z, v), exitT)⁻¹` of the plan.
* `HybridKernelForm`: the form equals the sum over entries and sheets of the two-sheet kernel
  forms with amplitudes `A b i j`.
* `A2Data`, `chartChordMaps`, `LaunchChordsOn` (restatement of 01:40Z): the chord maps of a
  pair are those of the chart geodesic of `A2`'s family, pushed to global vectors; the only
  global chords are those of the small-slope launches near `p`, for their exit times. The pair
  chords of `VecThinCapDefs3D.V1Statement` (`IsChordOn` on global `admPairs`) are no longer used:
  `V2` would have had to show that they are the short chords.
* `V1cStatement` (replaces `VecThinCapDefs3D.V1Statement`), `V2Statement`, `V4Statement`,
  `V5Statement`.

## Not checked by an instance

`normL`, `HybridKernelForm` and `chartAmp` are definitions that only `V2` and `V4` use; for the
identity chart and the flat weight `normL` reduces to the launch weight of the flat vector
estimate, which is not proved here. `chartLaunch` and `pullField` are the identity for the
identity chart, so a mistake that swaps `e` and `e.symm` in them is not caught by the checks.
`chartChordMaps_refl_euclid` checks the chart chord maps against the straight ones for the
identity chart, the Euclidean metric and the straight family, so it does not catch an `e` /
`e.symm` swap either. `LaunchChordsOn` has no instance here.

## Gaps named by the statement review (BGmob95, 01:14Z), and where they went

* Chart `AmpBounds` for `chartAmp` from `V1`: `V1cStatement` now outputs them directly.
* `V1` at the inner radius `r_c - δ`: `V1cStatement` now takes `δ` and outputs `LaunchChordsOn` at
  `r_c - δ`.
* Inside `V2`: `CapChart.inside` with `‖e p‖ = ρ` makes `De(p)` map `T_p S_{r_c}` onto
  `T_{e p} S_ρ`, so small chart slope gives small global (radial) slope, as `LaunchChordsOn`
  needs.

## References

* G. Uhlmann, A. Vasy, *The inverse problem for the local geodesic ray transform*, Invent. Math.
  205 (2016), 83-120.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D hiding E3
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.UVLensCapArtificialBoundary3D
open MathlibExt.Analysis.Scattering.LensCapCarlemanInjectivity3D
open MathlibExt.Analysis.Scattering.GlobalCapBoxPatching3D
open MathlibExt.Analysis.Scattering.GeodesicFlowC2Dependence3D
open MathlibExt.Analysis.Scattering.ConformalOuterShellLayerPeeling3D
open MathlibExt.Analysis.Scattering.ConformalOuterShellLinearPeeling3D
open MathlibExt.Analysis.Scattering.VecLensCapCarlemanInjectivity3D
open MathlibExt.Analysis.Scattering.GeodesicExpMapKernelSplit3D
open MathlibExt.Analysis.Scattering.GeodesicKernelDiagonalSplit3D
open MathlibExt.Analysis.Scattering.ThinCapDefs3D
open MathlibExt.Analysis.Scattering.VecThinCapDefs3D

noncomputable section

namespace MathlibExt.Analysis.Scattering.VecThinCapHybrid3D

/-! ## The hybrid form -/

open Classical in
/-- A field on the chart, at global points: `F (e y)` on the source, `0` off it. -/
def pullField (e : OpenPartialHomeomorph E3 E3) (F : E3 → E3) : E3 → E3 :=
  fun y => if y ∈ e.source then F (e y) else 0

/-- The global launch of the chart direction `w` at the chart point `x`. -/
def chartLaunch (e : OpenPartialHomeomorph E3 E3) (g : Form3D) (x : E3) (w : Dir) : E3 :=
  fderiv ℝ e.symm x (launch g x ↑w)

/-- #1600's `vecCapForm` with chart base points: the chart cap `lensCap x₁ 1 ρ η` and chart
launches, and the global transform of the pulled-back field along the global chord. -/
def hybridCapForm (G : Form3D) (DG : E3 → E3 → E3 → E3 →L[ℝ] ℝ) (DΦ₂ : Weight) (r₀ R' : ℝ)
    (e : OpenPartialHomeomorph E3 E3) (g : Form3D) (x₁ : E3) (ρ η : ℝ)
    (L : ℝ → E3 → Dir → (E3 × E3) →L[ℝ] E3) (h : ℝ) (F : E3 → E3) : ℝ :=
  ∫ x, Real.exp (2 * capDepth x₁ 1 ρ η x / h) *
    ∫ w : Dir, inner ℝ (F x) (L h x w (vecChordTransform G DG DΦ₂ r₀ R' (pullField e F)
      (e.symm x) (chartLaunch e g x w))) ∂(volume : Measure E3).toSphere

/-- #1600's `VecLensCapCoercivity` for the hybrid form, on the chart cap `lensCap x₁ 1 ρ η`. -/
def HybridCoercivity (G : Form3D) (DG : E3 → E3 → E3 → E3 →L[ℝ] ℝ) (DΦ₂ : Weight) (r₀ R' : ℝ)
    (e : OpenPartialHomeomorph E3 E3) (g : Form3D) (x₁ : E3) (ρ η : ℝ) : Prop :=
  ∃ (S B h₀ c : ℝ) (k : ℕ) (L : ℝ → E3 → Dir → (E3 × E3) →L[ℝ] E3), 0 < h₀ ∧ 0 < c ∧
    (∀ h x w, ‖L h x w‖ ≤ B) ∧
    (∀ h ∈ Ioo 0 h₀, ∀ x ∈ lensCap x₁ 1 ρ η, ∀ w, L h x w ≠ 0 →
      inner ℝ (x + (1 : ℝ) • x₁) (launch g x ↑w) ^ 2 ≤ S ^ 2 * h) ∧
    ∀ h ∈ Ioo 0 h₀, ∀ F : E3 → E3, Measurable F → (∃ m, ∀ x, ‖F x‖ ≤ m) →
      (∀ x ∉ lensCap x₁ 1 ρ η, F x = 0) → ∀ φ : E3 → E3, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        c * h ^ k * (∫ x, Real.exp (capDepth x₁ 1 ρ η x / h) * inner ℝ (F x) (φ x)) ^ 2 ≤
          ((∫ x, ‖φ x‖ ^ 2) + ∫ x, ‖fderiv ℝ φ x‖ ^ 2) *
            hybridCapForm G DG DΦ₂ r₀ R' e g x₁ ρ η L h F

/-! ## The normalized launch weight and the kernel form -/

/-- `P_v` at `z` as a linear map: `u ↦ G(v, v) u - 2 G(u, v) v`. -/
def projPL (G : Form3D) (z v : E3) : E3 →L[ℝ] E3 :=
  G z v v • ContinuousLinearMap.id ℝ E3 - (2 : ℝ) • ((G z).flip v).smulRight v

/-- The normalized launch weight of the plan, at the chart point `x` and chart direction `w`:
`metricWeight · P_v ∘ snd ∘ DΦ₂((z, v), exitT z v)⁻¹` with `z = e⁻¹ x`, `v` the global launch,
cut off to `closedBall x₁ ρ₁`. The cut-off does not change the form on caps inside the ball, and
makes `normL` bounded (`V4`'s hypothesis), since off the chart's target `e.symm x` is junk. -/
def normL (G : Form3D) (DΦ₂ : Weight) (c : ChordMaps) (e : OpenPartialHomeomorph E3 E3)
    (g : Form3D) (χ : ℝ → ℝ) (x₁ : E3) (ρ₁ : ℝ) : ℝ → E3 → Dir → (E3 × E3) →L[ℝ] E3 :=
  fun h x w => (closedBall x₁ ρ₁).indicator (fun x => metricWeight g χ x₁ 1 h x w •
    ((projPL G (e.symm x) (chartLaunch e g x w)).comp
      ((ContinuousLinearMap.snd ℝ E3 E3).comp
        (DΦ₂ (e.symm x, chartLaunch e g x w)
          (c.exitT (e.symm x) (chartLaunch e g x w))).inverse))) x

/-- On small caps, the hybrid form with launch weight `L` is the sum over entries `(i, j)` and
sheets `b` of the kernel forms with displacement `ψ`, Jacobian `J` and amplitudes `A b i j`, in
global components. -/
def HybridKernelForm (G : Form3D) (DG : E3 → E3 → E3 → E3 →L[ℝ] ℝ) (DΦ₂ : Weight) (r₀ R' : ℝ)
    (e : OpenPartialHomeomorph E3 E3) (g : Form3D) (x₁ : E3) (ρ η : ℝ) (χ : ℝ → ℝ)
    (L : ℝ → E3 → Dir → (E3 × E3) →L[ℝ] E3) (ψ : E3 × E3 → E3) (J : E3 × E3 → ℝ)
    (A : Bool → Fin 3 → Fin 3 → E3 × E3 → ℝ) : Prop :=
  ∃ h₀ > 0, ∀ h ∈ Ioo 0 h₀, ∀ F : E3 → E3, Measurable F → (∃ m, ∀ x, ‖F x‖ ≤ m) →
    (∀ x ∉ lensCap x₁ 1 ρ η, F x = 0) →
      hybridCapForm G DG DΦ₂ r₀ R' e g x₁ ρ η L h F =
        ∑ i : Fin 3, ∑ j : Fin 3, ∫ x, Real.exp (2 * capDepth x₁ 1 ρ η x / h) * F x i *
          ∫ y, (∑ b : Bool, sheetKer χ x₁ 1 h x (ψ (x, y)) (A b i j (x, y) * J (x, y))) * F y j

/-- The chart amplitudes: `vecAmp` at the global points of a chart pair. -/
def chartAmp (G : Form3D) (DΦ₂ : Weight) (c : ChordMaps) (e : OpenPartialHomeomorph E3 E3)
    (b : Bool) (i j : Fin 3) (q : E3 × E3) : ℝ :=
  vecAmp G DΦ₂ c b i j (e.symm q.1, e.symm q.2)

/-! ## Chord maps from the chart -/

/-- `A2`'s conclusion for the chart metric `g` at `x₁`, with the family `φ` and the inverse `ψ` of
the exponential map named, so that `V1c` and `V2` use the same ones. -/
def A2Data (g : Form3D) (x₁ : E3) (φ : E3 × E3 → ℝ → E3 × E3) (ψ : E3 × E3 → E3) (ρ₁ CJ : ℝ) :
    Prop :=
  ∃ (C S P : Set (E3 × E3)) (δ T : ℝ), IsGeodesicFamily g univ C S δ T φ P ∧ 0 < ρ₁ ∧ 0 ≤ CJ ∧
    SmallInvExp x₁ ψ ∧ AmpBounds x₁ ρ₁ CJ 1 (fun p => (expJac g φ (p.1, ψ p))⁻¹) ∧
    (∀ z ∈ ball x₁ ρ₁, ∀ w ∈ ball (0 : E3) ρ₁,
      (z, w) ∈ P ∧ 0 < expJac g φ (z, w) ∧ ψ (z, expMap g φ (z, w)) = w) ∧
    ∀ z ∈ ball x₁ ρ₁, ∀ y ∈ ball x₁ ρ₁, (z, ψ (z, y)) ∈ P ∧ expMap g φ (z, ψ (z, y)) = y

/-- `A2` is `A2Data` for every metric flat to first order at `x₁`. -/
theorem a2Statement_iff : A2Statement ↔ ∀ (g : Form3D) (x₁ : E3), SmoothMetric g →
    fderiv ℝ g x₁ = 0 → ∃ φ ψ ρ₁ CJ, A2Data g x₁ φ ψ ρ₁ CJ := by
  constructor
  · intro h g x₁ hg h0
    obtain ⟨C, S, P, δ, T, φ, ψ, ρ₁, CJ, H⟩ := h g x₁ hg h0
    exact ⟨φ, ψ, ρ₁, CJ, C, S, P, δ, T, H⟩
  · intro h g x₁ hg h0
    obtain ⟨φ, ψ, ρ₁, CJ, C, S, P, δ, T, H⟩ := h g x₁ hg h0
    exact ⟨C, S, P, δ, T, φ, ψ, ρ₁, CJ, H⟩

/-- The chord maps of the chart, at global pairs `(z, y)` with chart points `x = e z`,
`x' = e y`: the chart geodesic from `x` to `x'` is `s ↦ φ (x, ψ (x, x')) s` on `[0, 1]`, of speed
`t = |ψ (x, x')|_g`. The launch and the arrival velocity are its unit velocities at `x` and `x'`,
pushed to global vectors by `e⁻¹`; the time is `t`. No global chord between `z` and `y` enters:
`exitT` is only the exit time of a global launch through `S_{R'}`. -/
def chartChordMaps (e : OpenPartialHomeomorph E3 E3) (g : Form3D) (φ : E3 × E3 → ℝ → E3 × E3)
    (ψ : E3 × E3 → E3) (exitT : E3 → E3 → ℝ) : ChordMaps where
  vel q := fderiv ℝ e.symm (e q.1)
    ((√(g (e q.1) (ψ (e q.1, e q.2)) (ψ (e q.1, e q.2))))⁻¹ • ψ (e q.1, e q.2))
  velAt q := fderiv ℝ e.symm (e q.2)
    ((√(g (e q.1) (ψ (e q.1, e q.2)) (ψ (e q.1, e q.2))))⁻¹ • (φ (e q.1, ψ (e q.1, e q.2)) 1).2)
  time q := √(g (e q.1) (ψ (e q.1, e q.2)) (ψ (e q.1, e q.2)))
  exitT := exitT

/-- The exit times of the global launches: every `G`-unit launch at a point of `U` with radial
slope at most `σ` lies on a unit chord of the shell `r_in ≤ ‖x‖ ≤ R'` with both ends on `S_{R'}`,
and `exitT` is the time from the launch to the forward exit. Backward exits are the exits of
`(z, -v)`, which has the same slope. -/
def LaunchChordsOn (G : Form3D) (DG : E3 → E3 → E3 → E3 →L[ℝ] ℝ) (r_in R' : ℝ)
    (exitT : E3 → E3 → ℝ) (U : Set E3) (σ : ℝ) : Prop :=
  ∀ z ∈ U, ∀ v : E3, G z v v = 1 → inner ℝ z v ^ 2 ≤ σ ^ 2 * ‖z‖ ^ 2 * ‖v‖ ^ 2 →
    ∃ (γ γ' γ'' : ℝ → E3) (T t₀ : ℝ), IsUnitShellGeodesic3D G DG γ γ' γ'' r_in R' T ∧
      ‖γ (-T)‖ = R' ∧ ‖γ T‖ = R' ∧ t₀ ∈ Icc (-T) T ∧ γ t₀ = z ∧ γ' t₀ = v ∧ exitT z v = T - t₀

/-! ## The pieces that use the chart -/

/-- The common hypotheses on a cap: a `C³` metric `G` with the collar bounds and the convexity
condition up to `R'`, a cap point `p ∈ S_{r_c}`, and an `A5` chart to a `GoodMetric` `g`. -/
structure CapSetting (G : Form3D) (r₀ R' c₀ C M r_c : ℝ) (p : E3) (e : OpenPartialHomeomorph E3 E3)
    (g : Form3D) (ρ cg Cg Mg Kg : ℝ) : Prop where
  smooth : SmoothMetric G
  smooth4 : ContDiff ℝ 4 G
  r₀_pos : 0 < r₀
  r₀_lt : r₀ < r_c
  lt_R' : r_c < R'
  c₀_pos : 0 < c₀
  C_pos : 0 < C
  M_nonneg : 0 ≤ M
  bounds : CollarMetricBounds G (metricDeriv G) r₀ R' c₀ C M
  convex : 3 / (2 * c₀) * M * R' < 1
  norm_p : ‖p‖ = r_c
  chart : CapChart G r_c p e g ρ
  good : GoodMetric g ρ (e p) cg Cg Mg Kg

/-- The `G`-unit launches at points of `U` with radial slope at most `σ`: where `LaunchChordsOn`
pins `exitT`, and where `V2` needs it continuous. -/
def smallLaunches (G : Form3D) (U : Set E3) (σ : ℝ) : Set (E3 × E3) :=
  {q | q.1 ∈ U ∧ G q.1 q.2 q.2 = 1 ∧ inner ℝ q.1 q.2 ^ 2 ≤ σ ^ 2 * ‖q.1‖ ^ 2 * ‖q.2‖ ^ 2}

/-- `V2`: the hybrid form with the normalized launch weight is the kernel form with the chart
amplitudes. The chord maps are `chartChordMaps` of the chart family `φ` and inverse `ψ` of `A2`
(the same `ψ` is the kernel's displacement), with exit times of the global small-slope launches
near `p` (`LaunchChordsOn` at the inner radius `r_c - δ`, `V1c`'s output). Inside `V2`: the
tangency lemma (small chart slope gives small global slope), the global chord through a chart
launch is `e⁻¹` of the chart geodesic on the chart part (`A5`) and does not come back to the cap,
and the change of variables. The weight is continuous and invertible for `τ ≥ 0` and `exitT`
continuous on the small launches, so that both sides are true integrals (review of 02:01Z). -/
def V2Statement : Prop :=
  A5GeodesicStatement →
  ∀ (G : Form3D) (DΦ₂ : Weight) (r₀ R' c₀ C M r_c ρ cg Cg Mg Kg σ ρJ δ ρ₂ CJ₂ : ℝ) (p : E3)
    (e : OpenPartialHomeomorph E3 E3) (g : Form3D) (φ : E3 × E3 → ℝ → E3 × E3)
    (ψ : E3 × E3 → E3) (exitT : E3 → E3 → ℝ),
    CapSetting G r₀ R' c₀ C M r_c p e g ρ cg Cg Mg Kg → A2Data g (e p) φ ψ ρ₂ CJ₂ → 0 < σ →
    0 < ρJ → ρJ ≤ ρ₂ → ball (e p) ρJ ⊆ e.target → 0 < δ → δ ≤ r_c - r₀ →
    LaunchChordsOn G (metricDeriv G) (r_c - δ) R' exitT (e.symm '' ball (e p) ρJ) σ →
    ContinuousOn (fun q : (E3 × E3) × ℝ => DΦ₂ q.1 q.2) (univ ×ˢ Ici 0) →
    (∀ q τ, 0 ≤ τ → IsUnit (DΦ₂ q τ)) →
    ContinuousOn (fun q : E3 × E3 => exitT q.1 q.2) (smallLaunches G (e.symm '' ball (e p) ρJ) σ) →
    ∃ (J : E3 × E3 → ℝ) (ρ₁ CJ : ℝ), 0 < ρ₁ ∧ ρ₁ < ρJ ∧ 0 ≤ CJ ∧ AmpBounds (e p) ρ₁ CJ 1 J ∧
      ∀ (χ : ℝ → ℝ) (S η : ℝ), SlopeCut χ S → 0 < η → η < ρ / 2 →
        lensCap (e p) 1 ρ η ⊆ ball (e p) ρ₁ →
        HybridKernelForm G (metricDeriv G) DΦ₂ (r_c - δ) R' e g (e p) ρ η χ
          (normL G DΦ₂ (chartChordMaps e g φ ψ exitT) e g χ (e p) ρ₁) ψ J
          (chartAmp G DΦ₂ (chartChordMaps e g φ ψ exitT) e)

/-- `V1c`: the amplitude bounds, for the chart chord maps. Under `V1`'s hypotheses on the weight
(the conformal pair's flow, `C²` and invertible for `τ ≥ 0`), for every `A2` family of the chart
and every inner radius `r_c - δ`, there are exit times of the small-slope launches near `p` and
bounds of the chart amplitudes on both sheets with diagonal value `δᵢⱼ`. The conformal factor
does not enter (only the weight does), so it is not a hypothesis: the assembly calls `V1c` at
every level `r_c ∈ (r₀, R]`, where `f` need not vanish beyond `r_c`. `exitT` is continuous
and nonnegative everywhere, so that `normL` is bounded for every slope cut (the weight is
invertible at `exitT`). This replaces `VecThinCapDefs3D.V1Statement`, whose chords between global
pairs `V2` cannot use cheaply. -/
def V1cStatement : Prop :=
  ∀ (G g₂ : Form3D) (Dg₂ : E3 → E3 → E3 → E3 →L[ℝ] ℝ)
    (r₀ R' c₀ C M r_c ρ cg Cg Mg Kg : ℝ) (p : E3) (e : OpenPartialHomeomorph E3 E3) (g : Form3D),
    CapSetting G r₀ R' c₀ C M r_c p e g ρ cg Cg Mg Kg →
    ∀ Fl : ConformalChordFlow G g₂ (metricDeriv G) Dg₂ r₀ R',
      ContDiffOn ℝ 2 (fun q : (E3 × E3) × ℝ => Fl.DΦ₂ q.1 q.2) (univ ×ˢ Ici 0) →
      (∀ q τ, 0 ≤ τ → IsUnit (Fl.DΦ₂ q τ)) →
      ∀ (φ : E3 × E3 → ℝ → E3 × E3) (ψ : E3 × E3 → E3) (ρ₂ CJ₂ : ℝ),
        A2Data g (e p) φ ψ ρ₂ CJ₂ → ∀ δ : ℝ, 0 < δ → δ ≤ r_c - r₀ →
        ∃ (σ ρJ CJ : ℝ) (exitT : E3 → E3 → ℝ), 0 < σ ∧ 0 < ρJ ∧ ρJ ≤ ρ₂ ∧ 0 ≤ CJ ∧
          ball (e p) ρJ ⊆ e.target ∧
          LaunchChordsOn G (metricDeriv G) (r_c - δ) R' exitT (e.symm '' ball (e p) ρJ) σ ∧
          Continuous (fun q : E3 × E3 => exitT q.1 q.2) ∧ (∀ z v, 0 ≤ exitT z v) ∧
          ∀ (b : Bool) (i j : Fin 3), AmpBounds (e p) ρJ CJ (if i = j then 1 else 0)
            (chartAmp G Fl.DΦ₂ (chartChordMaps e g φ ψ exitT) e b i j)

/-- `V4`: the assembly. From `A1`, `A4` (one call per entry and sheet), the kernel form with
amplitudes that have `A4`'s bounds with diagonal value `δᵢⱼ`, and #1629's flat vector duality, the
hybrid estimate holds on every thin enough chart cap. The launch weight is a family `L χ` in the
slope cut, with the kernel form for every slope cut, because the flat lower bound holds only for
the cut-off `V4` chooses (review of 01:47Z: with `χ` given, `χ = 0` and `L = 0` make every
hypothesis trivial). `V2` supplies `L χ = normL … χ …`. -/
def V4Statement : Prop :=
  A1Statement → A4Statement →
  ∀ (G : Form3D) (DΦ₂ : Weight) (r₀ R' c₀ C M r_c ρ cg Cg Mg Kg δ ρA CA : ℝ) (p : E3)
    (e : OpenPartialHomeomorph E3 E3) (g : Form3D)
    (L : (ℝ → ℝ) → ℝ → E3 → Dir → (E3 × E3) →L[ℝ] E3) (ψ : E3 × E3 → E3) (J : E3 × E3 → ℝ)
    (ρ₁ CJ : ℝ) (A : Bool → Fin 3 → Fin 3 → E3 × E3 → ℝ),
    CapSetting G r₀ R' c₀ C M r_c p e g ρ cg Cg Mg Kg → 0 < δ → δ ≤ r_c - r₀ →
    (∀ χ S, SlopeCut χ S → ∃ B, ∀ h x w, ‖L χ h x w‖ ≤ B) →
    (∀ χ h x w, L χ h x w ≠ 0 → metricWeight g χ (e p) 1 h x w ≠ 0) →
    0 < ρ₁ → 0 ≤ CJ → SmallInvExp (e p) ψ → AmpBounds (e p) ρ₁ CJ 1 J →
    0 < ρA → 0 ≤ CA → (∀ b i j, AmpBounds (e p) ρA CA (if i = j then 1 else 0) (A b i j)) →
    (∀ (χ : ℝ → ℝ) (S : ℝ), SlopeCut χ S → ∀ η, 0 < η → η < ρ / 2 →
      lensCap (e p) 1 ρ η ⊆ ball (e p) ρ₁ →
      HybridKernelForm G (metricDeriv G) DΦ₂ (r_c - δ) R' e g (e p) ρ η χ (L χ) ψ J A) →
    ∃ η₀ > 0, ∀ η ∈ Ioo 0 η₀, HybridCoercivity G (metricDeriv G) DΦ₂ (r_c - δ) R' e g (e p) ρ η

/-- `V5`: the transfer. The hybrid estimate on a chart cap whose global preimage lies at least
`δ / 2` above the inner sphere `S_{r_c - δ}` of its shell (the gap), with a weight bounded along
chords, gives the per-cap conclusion on the preimage of the positive-depth part of the cap. It
uses `A5`'s geodesic covariance and `A7`'s `chord_transfer_cases`. -/
def V5Statement : Prop :=
  A5GeodesicStatement →
  ∀ (G : Form3D) (DΦ₂ : Weight) (r₀ R' c₀ C M r_c ρ cg Cg Mg Kg δ η : ℝ) (p : E3)
    (e : OpenPartialHomeomorph E3 E3) (g : Form3D),
    CapSetting G r₀ R' c₀ C M r_c p e g ρ cg Cg Mg Kg → 0 < δ → δ ≤ r_c - r₀ → 0 < η →
    η ≤ ρ / 2 →
    (∀ y ∈ lensCap (e p) 1 ρ η, y ∈ e.target ∧ r_c - δ / 2 ≤ ‖e.symm y‖ ∧ ‖e.symm y‖ < R') →
    (∀ T₀, ∃ K, 0 ≤ K ∧ WeightBoundedOnChords G (metricDeriv G) DΦ₂ r₀ R' T₀ K) →
    HybridCoercivity G (metricDeriv G) DΦ₂ (r_c - δ) R' e g (e p) ρ η →
    PerCapVanishing G (metricDeriv G) DΦ₂ r₀ R' r_c δ
      (e.source ∩ e ⁻¹' {x | 0 < capDepth (e p) 1 ρ η x})

/-! ## Checks -/

/-- `projPL` is `projP`. -/
theorem projPL_apply (G : Form3D) (z v u : E3) : projPL G z v u = projP G z v u := by
  simp [projPL, projP, mul_smul]

/-- For the identity chart, the field is not moved. -/
theorem pullField_refl (F : E3 → E3) : pullField (OpenPartialHomeomorph.refl E3) F = F := by
  funext y; simp [pullField]

/-- For the identity chart, the launch is not moved. -/
theorem chartLaunch_refl (g : Form3D) (x : E3) (w : Dir) :
    chartLaunch (OpenPartialHomeomorph.refl E3) g x w = launch g x ↑w := by
  simp [chartLaunch]

/-- **For the identity chart, the hybrid form is #1600's `vecCapForm`** (with `d = 1`). -/
theorem hybridCapForm_refl (G : Form3D) (DG : E3 → E3 → E3 → E3 →L[ℝ] ℝ) (DΦ₂ : Weight)
    (r₀ R' : ℝ) (x₁ : E3) (ρ η : ℝ) (L : ℝ → E3 → Dir → (E3 × E3) →L[ℝ] E3) (h : ℝ)
    (F : E3 → E3) :
    hybridCapForm G DG DΦ₂ r₀ R' (OpenPartialHomeomorph.refl E3) G x₁ ρ η L h F =
      vecCapForm G DG DΦ₂ r₀ R' x₁ 1 ρ η L h F := by
  simp only [hybridCapForm, vecCapForm, pullField_refl, chartLaunch_refl]
  rfl

/-- **For the identity chart, the hybrid estimate is #1600's `VecLensCapCoercivity`** (`d = 1`).
So the Euclidean instance of #1600's estimate at the shell `r_c - δ` is an instance of `V5`'s
hypothesis at the same parameters. -/
theorem hybridCoercivity_refl_iff (G : Form3D) (DG : E3 → E3 → E3 → E3 →L[ℝ] ℝ)
    (DΦ₂ : Weight) (r₀ R' : ℝ) (x₁ : E3) (ρ η : ℝ) :
    HybridCoercivity G DG DΦ₂ r₀ R' (OpenPartialHomeomorph.refl E3) G x₁ ρ η ↔
      VecLensCapCoercivity G DG DΦ₂ r₀ R' x₁ 1 ρ η := by
  simp only [HybridCoercivity, VecLensCapCoercivity, hybridCapForm_refl]

/-- The straight family: `(z, w) ↦ (z + s w, w)`, and its inverse exponential map `y - z`. -/
def flatFamily : E3 × E3 → ℝ → E3 × E3 := fun q s => (q.1 + s • q.2, q.2)

/-- **For the identity chart, the Euclidean metric and the straight family, the chart chord maps
are the straight ones** (`flatChordMaps`, for which `vecAmp_euclid` holds). This checks the
normalization by the speed and that the arrival velocity is the velocity, not the position, of
the family at time one. -/
theorem chartChordMaps_refl_euclid (exitT : E3 → E3 → ℝ) (q : E3 × E3) :
    (chartChordMaps (OpenPartialHomeomorph.refl E3) euclid3D flatFamily
        (fun q => q.2 - q.1) exitT).vel q = (flatChordMaps exitT).vel q ∧
      (chartChordMaps (OpenPartialHomeomorph.refl E3) euclid3D flatFamily
        (fun q => q.2 - q.1) exitT).velAt q = (flatChordMaps exitT).velAt q ∧
      (chartChordMaps (OpenPartialHomeomorph.refl E3) euclid3D flatFamily
        (fun q => q.2 - q.1) exitT).time q = (flatChordMaps exitT).time q := by
  have hn : √(euclid3D q.1 (q.2 - q.1) (q.2 - q.1)) = ‖q.2 - q.1‖ := by
    change √(inner ℝ (q.2 - q.1) (q.2 - q.1)) = _
    rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  refine ⟨?_, ?_, hn⟩ <;>
    simp only [chartChordMaps, flatChordMaps, flatFamily, OpenPartialHomeomorph.refl_symm,
      mfld_simps, fderiv_id, ContinuousLinearMap.id_apply, hn]

end MathlibExt.Analysis.Scattering.VecThinCapHybrid3D
