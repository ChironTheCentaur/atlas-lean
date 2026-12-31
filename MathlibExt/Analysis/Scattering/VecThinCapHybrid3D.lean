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
* `V2Statement`, `V4Statement`, `V5Statement`.

## Not checked by an instance

`normL`, `HybridKernelForm` and `chartAmp` are definitions that only `V2` and `V4` use; for the
identity chart and the flat weight `normL` reduces to the launch weight of the flat vector
estimate, which is not proved here. `chartLaunch` and `pullField` are the identity for the
identity chart, so a mistake that swaps `e` and `e.symm` in them is not caught by the checks.

## Gaps named by the statement review (BGmob95, 01:14Z)

* `V4` takes chart `AmpBounds` for `chartAmp`; they follow from `V1` composed with
  `e.symm × e.symm` (about 0.25 session, not yet owned).
* `V1` gives `IsChordOn` at `r₀`, `V2` needs it at `r_c - δ`: instantiate `V1` at `r₀' = r_c - δ`,
  which needs a restriction lemma for `ConformalChordFlow`.
* Inside `V2`: `CapChart.inside` with `‖e p‖ = ρ` makes `De(p)` map `T_p S_{r_c}` onto
  `T_{e p} S_ρ`, so chart pairs on small caps land in `V1`'s `admPairs`.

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
open MathlibExt.Analysis.Scattering.ConformalOuterShellLinearPeeling3D
open MathlibExt.Analysis.Scattering.VecLensCapCarlemanInjectivity3D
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

/-- `V2`: the hybrid form with the normalized launch weight is the kernel form with the chart
amplitudes. Given chord maps that are true chords on the small-slope pairs about `p` (`V1`'s
output), there are `A3`'s chart objects `ψ`, `J` such that on every small enough cap and for
every even slope cut `χ`, `HybridKernelForm` holds with `A = chartAmp`. The chart pairs the kernel
sees for small `h` must be shown to lie in the global `admPairs`; that is part of `V2`. -/
def V2Statement : Prop :=
  ∀ (G : Form3D) (DΦ₂ : Weight) (r₀ R' c₀ C M r_c ρ cg Cg Mg Kg d σ ρJ δ : ℝ) (p : E3)
    (e : OpenPartialHomeomorph E3 E3) (g : Form3D) (c : ChordMaps),
    CapSetting G r₀ R' c₀ C M r_c p e g ρ cg Cg Mg Kg → 0 < d → d ≤ 1 → 0 < σ → 0 < ρJ →
    0 < δ → δ ≤ r_c - r₀ → c.IsChordOn G (metricDeriv G) (r_c - δ) R' (admPairs p d σ ρJ) →
    ∃ (ψ : E3 × E3 → E3) (J : E3 × E3 → ℝ) (ρ₁ CJ : ℝ), 0 < ρ₁ ∧ 0 ≤ CJ ∧
      SmallInvExp (e p) ψ ∧ AmpBounds (e p) ρ₁ CJ 1 J ∧
      ∀ (χ : ℝ → ℝ) (S η : ℝ), SlopeCut χ S → 0 < η → η < ρ / 2 →
        lensCap (e p) 1 ρ η ⊆ ball (e p) ρ₁ →
        HybridKernelForm G (metricDeriv G) DΦ₂ (r_c - δ) R' e g (e p) ρ η χ
          (normL G DΦ₂ c e g χ (e p) ρ₁) ψ J (chartAmp G DΦ₂ c e)

/-- `V4`: the assembly. From `A1`, `A4` (one call per entry and sheet), the kernel form with
amplitudes that have `A4`'s bounds with diagonal value `δᵢⱼ`, and #1629's flat vector duality, the
hybrid estimate holds on every thin enough chart cap. -/
def V4Statement : Prop :=
  A1Statement → A4Statement →
  ∀ (G : Form3D) (DΦ₂ : Weight) (r₀ R' c₀ C M r_c ρ cg Cg Mg Kg δ ρA CA : ℝ) (p : E3)
    (e : OpenPartialHomeomorph E3 E3) (g : Form3D) (χ : ℝ → ℝ) (S : ℝ)
    (L : ℝ → E3 → Dir → (E3 × E3) →L[ℝ] E3) (ψ : E3 × E3 → E3) (J : E3 × E3 → ℝ) (ρ₁ CJ : ℝ)
    (A : Bool → Fin 3 → Fin 3 → E3 × E3 → ℝ),
    CapSetting G r₀ R' c₀ C M r_c p e g ρ cg Cg Mg Kg → 0 < δ → δ ≤ r_c - r₀ → SlopeCut χ S →
    (∃ B, ∀ h x w, ‖L h x w‖ ≤ B) →
    (∀ h x w, L h x w ≠ 0 → metricWeight g χ (e p) 1 h x w ≠ 0) →
    0 < ρ₁ → 0 ≤ CJ → SmallInvExp (e p) ψ → AmpBounds (e p) ρ₁ CJ 1 J →
    0 < ρA → 0 ≤ CA → (∀ b i j, AmpBounds (e p) ρA CA (if i = j then 1 else 0) (A b i j)) →
    (∀ η, 0 < η → η < ρ / 2 → lensCap (e p) 1 ρ η ⊆ ball (e p) ρ₁ →
      HybridKernelForm G (metricDeriv G) DΦ₂ (r_c - δ) R' e g (e p) ρ η χ L ψ J A) →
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

end MathlibExt.Analysis.Scattering.VecThinCapHybrid3D
