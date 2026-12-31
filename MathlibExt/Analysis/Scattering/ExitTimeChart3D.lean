/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.GeodesicFlowSmooth3D
public import MathlibExt.Analysis.Scattering.SphereNormalExpMap3D
public import MathlibExt.Analysis.Scattering.SUVEdgeExitTime3D
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Convex.Deriv

/-!
# The exit-time hypotheses in the normal chart of a sphere (nonlinear rigidity, wiring 2)

`SUVEdgeExitTime3D.ExitTimeHyp α Uq r₀ t₁ κ` asks for a smooth `α` with
`geodX α p t = x + λ t + t² α(p, t)` strictly convex in `t` and `α ≥ κ` on the region
`|x|, |λ| ≤ r₀`, `q ∈ Uq`, `|t| ≤ t₁`. This file builds it from the level coordinate of the
normal exponential map of a sphere `S_{r_c}` (RULING 28: the level is the `g`-normal coordinate,
never the Euclidean `r_c - ‖z‖`), and the tangent convexity of `S_{r_c}`.

* The chart. `e` is `SphereNormalExpMap3D`'s thin-tube inverse of `normalExp g r_c ρ V`; the level
  coordinate is `levelCoord e r_c y = ‖e.symm y‖ - r_c` (signed `g`-distance to `S_{r_c}` along
  `g`-unit normals, positive outside). With `q = (y, ω)`, the launch from `p = (x, q, λ)` is
  `(e w, De_w u)`, `w = (r_c + x) ŷ`, `u = ω - ⟪ŷ, ω⟫ ŷ + λ ŷ`: it starts at level `x` with level
  speed `λ`.
* The curve. `levelAlong` follows the level along `biFlow` of the cut-off geodesic field
  (`GeodesicFlowSmooth3D`, globally `C^∞`); no new smoothness proof is made (RULING 25).
* `α` is the Taylor remainder `∫₀¹ (1 - s) ∂ₜ² (χ · level)(p, s t) ds` with a smooth cut-off `χ`,
  so it is globally `C^∞` and `ExitTimeHyp.smooth` is met as stated (no change to `#1745`).
* `lower` and `convex` come from positivity on the compact base
  `{x = λ = t = 0, ‖y‖ = r_c, ω ⊥ y, ‖ω‖ = 1}` and compactness. Positivity there compares the
  level with the Euclidean `‖z‖ - r_c` (same sign, `|‖z‖ - r_c| ≤ L |level|`) and uses the
  hypothesis `0 < ‖ω‖² + ⟪z, Γ(z, ω)⟫` for tangent `ω` (tangent convexity of the sphere).

## Main results

* `taylor_two`: second-order Taylor formula with integral remainder.
* `contDiff_mul_of_tsupport`: a cut-off globalises a function smooth on an open set.
* `exists_exitTimeHyp`: the instance, with `geodX α = level along the flow` on the region and the
  flow a true geodesic there.
-/

@[expose] public section

open Set Metric Filter Topology
open scoped ContDiff NNReal

noncomputable section

namespace MathlibExt.Analysis.Scattering.ExitTimeChart3D

/-! ## Part A: one-variable and cut-off tools -/

section Tools

/-- **Taylor's formula of order two with integral remainder.** -/
theorem taylor_two {f f' f'' : ℝ → ℝ} {δ t : ℝ}
    (hf : ∀ u, |u| < δ → HasDerivAt f (f' u) u) (hf' : ∀ u, |u| < δ → HasDerivAt f' (f'' u) u)
    (hc : ContinuousOn f'' (Ioo (-δ) δ)) (ht : |t| < δ) :
    f t = f 0 + f' 0 * t + t ^ 2 * ∫ s in (0 : ℝ)..1, (1 - s) * f'' (s * t) := by
  have hsub : uIcc 0 t ⊆ Ioo (-δ) δ := by
    intro u hu
    have : |u| ≤ |t| := by
      rcases le_total 0 t with h | h
      · rw [uIcc_of_le h] at hu
        rw [abs_of_nonneg hu.1, abs_of_nonneg h]; exact hu.2
      · rw [uIcc_of_ge h] at hu
        rw [abs_of_nonpos hu.2, abs_of_nonpos h]; linarith [hu.1]
    rw [mem_Ioo, ← abs_lt]
    exact this.trans_lt ht
  -- `g u = f u + f' u (t - u)` has derivative `f'' u (t - u)`
  have hg : ∀ u ∈ uIcc 0 t, HasDerivAt (fun u => f u + f' u * (t - u)) (f'' u * (t - u)) u := by
    intro u hu
    have hu' : |u| < δ := abs_lt.2 (hsub hu)
    have h1 : HasDerivAt (fun y => f' y * (t - y)) (f'' u * (t - u) + f' u * (-1)) u :=
      (hf' u hu').mul ((hasDerivAt_id u).const_sub t)
    have h2 : HasDerivAt (fun y => f y + f' y * (t - y))
        (f' u + (f'' u * (t - u) + f' u * (-1))) u := (hf u hu').add h1
    convert h2 using 1
    ring
  have hint : IntervalIntegrable (fun u => f'' u * (t - u)) MeasureTheory.volume 0 t :=
    ((hc.mono hsub).mul (continuousOn_const.sub continuousOn_id)).intervalIntegrable
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hg hint
  simp only [sub_self, mul_zero, add_zero, sub_zero] at hFTC
  rcases eq_or_ne t 0 with rfl | ht0
  · simp
  -- substitution `u = s t`
  have hsubst : ∫ s in (0 : ℝ)..1, (1 - s) * f'' (s * t) =
      t⁻¹ * ∫ u in (0 : ℝ)..t, (1 - u / t) * f'' u := by
    have := intervalIntegral.integral_comp_mul_right (fun u => (1 - u / t) * f'' u) ht0
      (a := 0) (b := 1)
    simp only [zero_mul, one_mul, smul_eq_mul] at this
    rw [← this]
    refine intervalIntegral.integral_congr fun s _ => ?_
    rw [mul_div_assoc, div_self ht0, mul_one]
  have hlin : ∫ u in (0 : ℝ)..t, (1 - u / t) * f'' u =
      t⁻¹ * ∫ u in (0 : ℝ)..t, f'' u * (t - u) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ => ?_
    field_simp
  rw [hsubst, hlin, hFTC]
  field_simp
  ring

/-- A smooth cut-off with topological support in an open set globalises a function smooth there. -/
theorem contDiff_mul_of_tsupport {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {χ F : E → ℝ} {D : Set E} (hD : IsOpen D) (hχ : ContDiff ℝ ∞ χ) (hs : tsupport χ ⊆ D)
    (hF : ContDiffOn ℝ ∞ F D) : ContDiff ℝ ∞ (fun z => χ z * F z) := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  by_cases hx : x ∈ D
  · exact hχ.contDiffAt.mul (hF.contDiffAt (hD.mem_nhds hx))
  · have hx' : x ∉ tsupport χ := fun h => hx (hs h)
    have hev : (fun z => χ z * F z) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx'] with z hz
      simp [hz]
    exact contDiffAt_const.congr_of_eventuallyEq hev

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The `t`-derivative of a function of `(p, t)`: `∂ₜ H = DH (0, 1)`. -/
def dt (H : P × ℝ → ℝ) (z : P × ℝ) : ℝ := fderiv ℝ H z ((0 : P), (1 : ℝ))

theorem contDiffOn_dt {H : P × ℝ → ℝ} {D : Set (P × ℝ)} (hD : IsOpen D)
    (hH : ContDiffOn ℝ ∞ H D) : ContDiffOn ℝ ∞ (dt H) D :=
  (hH.fderiv_of_isOpen hD (by simp)).clm_apply contDiffOn_const

theorem hasDerivAt_slice {H : P × ℝ → ℝ} {D : Set (P × ℝ)} (hD : IsOpen D)
    (hH : ContDiffOn ℝ ∞ H D) {p : P} {t : ℝ} (hpt : (p, t) ∈ D) :
    HasDerivAt (fun u => H (p, u)) (dt H (p, t)) t := by
  have hd : HasFDerivAt H (fderiv ℝ H (p, t)) (p, t) :=
    ((hH.differentiableOn (by simp)) _ hpt |>.differentiableAt (hD.mem_nhds hpt)).hasFDerivAt
  have hl : HasDerivAt (fun u : ℝ => (p, u)) ((0 : P), (1 : ℝ)) t :=
    (hasDerivAt_const t p).prodMk (hasDerivAt_id t)
  exact hd.comp_hasDerivAt t hl

/-- The Taylor remainder of order two in `t` of `K = ∂ₜ² H` (after a cut-off). -/
def taylorRem (K : P × ℝ → ℝ) (p : P) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, (1 - s) * K (p, s * t)

theorem contDiff_taylorRem {K : P × ℝ → ℝ} (hK : ContDiff ℝ ∞ K) :
    ContDiff ℝ ∞ (fun z : P × ℝ => taylorRem K z.1 z.2) := by
  have hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun w : (P × ℝ) × ℝ => (1 - w.2) * K (w.1.1, w.2 * w.1.2)) := by
    have : ContDiff ℝ ∞ (fun w : (P × ℝ) × ℝ => (w.1.1, w.2 * w.1.2)) := by fun_prop
    exact (contDiff_const.sub contDiff_snd).mul (hK.comp this)
  exact hf.parametric_intervalIntegral (μ := MeasureTheory.volume) (a := 0) (b := 1)

end Tools

/-! ## Part B: the launch chart and the level along the flow -/

section Chart

open MathlibExt.Analysis.Scattering.SphereNormalExpMap3D
open MathlibExt.Analysis.Scattering.GeodesicFlowSmooth3D
open MathlibExt.Analysis.Scattering.SUVEdgeExitTime3D
open MathlibExt.Analysis.Scattering.TwoSidedGrazingFlowRegularity3D
open MathlibExt.Analysis.Scattering.CurvedGrazingGeodesicExistencePicard3D
open MathlibExt.Analysis.Scattering.GeodesicFlowC2Dependence3D
open MathlibExt.Analysis.Scattering.OuterShellSemigeodesicGauge3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- The base variables `q = (y, ω)`: a position `y` (used through `ŷ`) and a direction `ω`. -/
abbrev Q3 := E3 × E3

/-- `ŷ = y / ‖y‖`. -/
def unitDir (y : E3) : E3 := ‖y‖⁻¹ • y

/-- The launch position in the source of the normal map: `w = (r_c + x) ŷ`. -/
def launchW (rc : ℝ) (p : Coord Q3) : E3 := (rc + p.1) • unitDir p.2.1.1

/-- The launch direction in the source: the tangential part of `ω` plus `λ ŷ`. -/
def launchU (p : Coord Q3) : E3 :=
  p.2.1.2 - inner ℝ (unitDir p.2.1.1) p.2.1.2 • unitDir p.2.1.1 + p.2.2 • unitDir p.2.1.1

/-- **The launch chart** `p = (x, (y, ω), λ) ↦ (e w, De_w u)`. -/
def launchChart (e : OpenPartialHomeomorph E3 E3) (rc : ℝ) (p : Coord Q3) : E3 × E3 :=
  (e (launchW rc p), fderiv ℝ e (launchW rc p) (launchU p))

/-- **The level coordinate** `x̃ y = ‖e⁻¹ y‖ - r_c`: the `g`-normal coordinate of `S_{r_c}`. -/
def levelCoord (e : OpenPartialHomeomorph E3 E3) (rc : ℝ) (y : E3) : ℝ := ‖e.symm y‖ - rc

variable {K : ℝ≥0} {X : E3 × E3 → E3 × E3}

/-- The phase point at time `t` along the flow from the launch of `p`. -/
def flowAt (hX : LipschitzWith K X) (e : OpenPartialHomeomorph E3 E3) (rc : ℝ)
    (z : Coord Q3 × ℝ) : E3 × E3 :=
  biFlow hX (launchChart e rc z.1) z.2

/-- The level along the flow: `H(p, t) = x̃(γ_p(t))`. -/
def levelAlong (hX : LipschitzWith K X) (e : OpenPartialHomeomorph E3 E3) (rc : ℝ)
    (z : Coord Q3 × ℝ) : ℝ :=
  levelCoord e rc (flowAt hX e rc z).1

/-- Launch parameters with `y ≠ 0` and `|x| < η`. -/
def launchSet (η : ℝ) : Set (Coord Q3) := {p | p.2.1.1 ≠ 0 ∧ |p.1| < η}

/-- The open set where the level along the flow is smooth and the flow is the geodesic flow. -/
def chartDom (hX : LipschitzWith K X) (e : OpenPartialHomeomorph E3 E3) (rc η V : ℝ) :
    Set (Coord Q3 × ℝ) :=
  {z | z.1 ∈ launchSet η ∧ (flowAt hX e rc z).1 ∈ e.target ∧ ‖(flowAt hX e rc z).2‖ < V + 1}

lemma norm_unitDir {y : E3} (hy : y ≠ 0) : ‖unitDir y‖ = 1 := by
  rw [unitDir, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hy)]

lemma isOpen_launchSet (η : ℝ) : IsOpen (launchSet η) :=
  (isOpen_ne_fun (continuous_fst.comp (continuous_fst.comp continuous_snd)) continuous_const).inter
    (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const)

lemma contDiffAt_unitDir {y : E3} (hy : y ≠ 0) : ContDiffAt ℝ ∞ unitDir y :=
  ((contDiffAt_norm ℝ hy).inv (norm_ne_zero_iff.2 hy)).smul contDiffAt_id

lemma contDiffOn_launchW (rc η : ℝ) : ContDiffOn ℝ ∞ (launchW rc) (launchSet η) := by
  intro p hp
  refine ContDiffAt.contDiffWithinAt ?_
  have hu : ContDiffAt ℝ ∞ (fun p : Coord Q3 => unitDir p.2.1.1) p :=
    ContDiffAt.comp (g := unitDir) (f := fun p : Coord Q3 => p.2.1.1) p
      (contDiffAt_unitDir hp.1) (by fun_prop)
  exact ((contDiffAt_const.add contDiffAt_fst).smul hu)

lemma contDiffOn_launchU (η : ℝ) : ContDiffOn ℝ ∞ launchU (launchSet η) := by
  intro p hp
  refine ContDiffAt.contDiffWithinAt ?_
  have hu : ContDiffAt ℝ ∞ (fun p : Coord Q3 => unitDir p.2.1.1) p :=
    ContDiffAt.comp (g := unitDir) (f := fun p : Coord Q3 => p.2.1.1) p
      (contDiffAt_unitDir hp.1) (by fun_prop)
  have hω : ContDiffAt ℝ ∞ (fun p : Coord Q3 => p.2.1.2) p := by fun_prop
  have hl : ContDiffAt ℝ ∞ (fun p : Coord Q3 => p.2.2) p := by fun_prop
  exact (hω.sub ((hu.inner ℝ hω).smul hu)).add (hl.smul hu)

variable {g : Metric3} {rc ρ V η : ℝ}

lemma norm_launchW {p : Coord Q3} (hp : p ∈ launchSet η) (hη : η ≤ rc) :
    ‖launchW rc p‖ = rc + p.1 := by
  have h1 : 0 < rc + p.1 := by
    have := (abs_lt.1 hp.2).1
    linarith
  rw [launchW, norm_smul, norm_unitDir hp.1, mul_one, Real.norm_of_nonneg h1.le]

lemma launchW_mem_annulus (hη : η ≤ rc) {p : Coord Q3} (hp : p ∈ launchSet η) :
    launchW rc p ∈ annulus rc η := by
  change |‖launchW rc p‖ - rc| < η
  rw [norm_launchW hp hη, add_sub_cancel_left]
  exact hp.2

/-- A thin-tube chart: the output of `SphereNormalExpMap3D.exists_normalExp_inverse`. -/
structure TubeChart (g : Metric3) (rc ρ V η : ℝ) (e : OpenPartialHomeomorph E3 E3) : Prop where
  tube : IsNormalTube g rc ρ V η
  source_eq : e.source = annulus rc η
  eqOn : EqOn e (normalExp g rc ρ V) e.source
  smooth : ContDiffOn ℝ ∞ e e.source
  smooth_symm : ContDiffOn ℝ ∞ e.symm e.target

theorem exists_tubeChart (h : NormalExpSetting g rc ρ V) :
    ∃ η, ∃ e : OpenPartialHomeomorph E3 E3, TubeChart g rc ρ V η e := by
  obtain ⟨η, ht, e, hs, heq, hcd, hcds, -⟩ := exists_normalExp_inverse h
  exact ⟨η, e, ht, hs, heq, hcd, hcds⟩

section TubeChartFacts

variable (h : NormalExpSetting g rc ρ V) {e : OpenPartialHomeomorph E3 E3}
  (hc : TubeChart g rc ρ V η e)
include h hc

lemma TubeChart.η_le : η ≤ rc := hc.tube.le.trans h.ρ_lt.le

lemma TubeChart.ne_zero {w : E3} (hw : w ∈ e.source) : w ≠ 0 := by
  rw [hc.source_eq] at hw
  exact ne_zero_of_mem_annulus (hc.η_le h) hw

lemma TubeChart.launchW_mem {p : Coord Q3} (hp : p ∈ launchSet η) : launchW rc p ∈ e.source := by
  rw [hc.source_eq]
  exact launchW_mem_annulus (hc.η_le h) hp

omit h in
lemma TubeChart.target_sub {y : E3} (hy : y ∈ e.target) : |‖y‖ - rc| < ρ := by
  have hs := e.map_target hy
  have hy' : e (e.symm y) = y := e.right_inv hy
  rw [← hy', hc.eqOn hs]
  rw [hc.source_eq] at hs
  exact hc.tube.mapsTo hs

omit h in
lemma TubeChart.sphere_sub {y : E3} (hy : ‖y‖ = rc) : y ∈ e.source := by
  rw [hc.source_eq]
  change |‖y‖ - rc| < η
  rw [hy, sub_self, abs_zero]
  exact hc.tube.pos

theorem contDiffOn_launchChart : ContDiffOn ℝ ∞ (launchChart e rc) (launchSet η) := by
  have hW := contDiffOn_launchW (rc := rc) (η := η)
  have hmaps : MapsTo (launchW rc) (launchSet η) e.source := fun p hp => hc.launchW_mem h hp
  refine (hc.smooth.comp hW hmaps).prodMk ?_
  exact ((hc.smooth.fderiv_of_isOpen e.open_source (by simp)).comp hW hmaps).clm_apply
    (contDiffOn_launchU η)

theorem contDiffOn_levelCoord : ContDiffOn ℝ ∞ (levelCoord e rc) e.target := by
  have hn : ContDiffOn ℝ ∞ (fun w : E3 => ‖w‖) e.source := fun w hw =>
    (contDiffAt_norm ℝ (hc.ne_zero h hw)).contDiffWithinAt
  exact (hn.comp hc.smooth_symm (fun y hy => e.map_target hy)).sub contDiffOn_const

end TubeChartFacts

lemma cutField_eq_geodesicField (h : NormalExpSetting g rc ρ V) {q : E3 × E3}
    (h1 : |‖q.1‖ - rc| ≤ ρ) (h2 : ‖q.2‖ ≤ V + 1) :
    cutField g rc ρ V q = geodesicField g (metricDeriv g) q := by
  rw [cutField, posBump_eq_one h.ρ_pos h.ρ_lt h1, velBump_eq_one h.V_nonneg h2, one_mul, one_smul]

section Flow

variable (h : NormalExpSetting g rc ρ V) {e : OpenPartialHomeomorph E3 E3}
  (hc : TubeChart g rc ρ V η e) (hX : LipschitzWith K (cutField g rc ρ V))
include h hc

theorem contDiffOn_flowAt :
    ContDiffOn ℝ ∞ (flowAt hX e rc) (launchSet η ×ˢ univ) := by
  have hb := contDiff_biFlow hX (n := ⊤) le_top (contDiff_cutField h)
  have hL : ContDiffOn ℝ ∞ (fun z : Coord Q3 × ℝ => (launchChart e rc z.1, z.2))
      (launchSet η ×ˢ univ) :=
    ((contDiffOn_launchChart h hc).comp contDiffOn_fst
      (fun (z : Coord Q3 × ℝ) (hz : z ∈ launchSet η ×ˢ univ) => hz.1)).prodMk contDiffOn_snd
  exact hb.comp_contDiffOn hL

theorem isOpen_chartDom : IsOpen (chartDom hX e rc η V) := by
  have hcont := (contDiffOn_flowAt h hc hX).continuousOn
  have ho := hcont.isOpen_inter_preimage (t := e.target ×ˢ {b : E3 | ‖b‖ < V + 1})
    ((isOpen_launchSet η).prod isOpen_univ)
    (e.open_target.prod (isOpen_lt continuous_norm continuous_const))
  convert ho using 1
  ext z
  simp [chartDom, launchSet, and_assoc]

theorem contDiffOn_levelAlong : ContDiffOn ℝ ∞ (levelAlong hX e rc) (chartDom hX e rc η V) := by
  have hf : ContDiffOn ℝ ∞ (fun z => (flowAt hX e rc z).1) (chartDom hX e rc η V) :=
    (contDiffOn_fst.comp (contDiffOn_flowAt h hc hX) (mapsTo_univ _ _)).mono
      fun z hz => ⟨hz.1, mem_univ _⟩
  exact (contDiffOn_levelCoord h hc).comp hf fun z hz => hz.2.1

omit h hc in
lemma flowAt_zero (p : Coord Q3) : flowAt hX e rc (p, 0) = launchChart e rc p := by
  simp [flowAt, biFlow_zero]

theorem levelAlong_zero {p : Coord Q3} (hp : p ∈ launchSet η) :
    levelAlong hX e rc (p, 0) = p.1 := by
  rw [levelAlong, flowAt_zero hX, levelCoord, launchChart, e.left_inv (hc.launchW_mem h hp),
    norm_launchW hp (hc.η_le h)]
  ring

/-- On `chartDom` the cut-off flow is the geodesic flow. -/
theorem hasDerivAt_flow_geodesic {z : Coord Q3 × ℝ} (hz : z ∈ chartDom hX e rc η V) :
    HasDerivAt (biFlow hX (launchChart e rc z.1))
      (geodesicField g (metricDeriv g) (flowAt hX e rc z)) z.2 := by
  have h1 := hasDerivAt_biFlow hX (launchChart e rc z.1) z.2
  rwa [← flowAt, cutField_eq_geodesicField h (hc.target_sub hz.2.1).le hz.2.2.le] at h1

/-- **Level speed at launch.** `∂ₜ x̃(γ_p(t)) = λ` at `t = 0`. -/
theorem dt_levelAlong_zero {p : Coord Q3} (hz : (p, 0) ∈ chartDom hX e rc η V) :
    dt (levelAlong hX e rc) (p, 0) = p.2.2 := by
  have hp : p ∈ launchSet η := hz.1
  set w := launchW rc p with hw
  set u := launchU p with hu
  have hws : w ∈ e.source := hc.launchW_mem h hp
  have hslice := hasDerivAt_slice (isOpen_chartDom h hc hX) (contDiffOn_levelAlong h hc hX) hz
  -- the flow's first derivative at launch
  have hΦ := hasDerivAt_flow_geodesic h hc hX hz
  rw [flowAt_zero hX] at hΦ
  have hγ : HasDerivAt (fun t => (biFlow hX (launchChart e rc p) t).1)
      (launchChart e rc p).2 0 := by
    have := (hasFDerivAt_fst (𝕜 := ℝ) (E := E3) (F := E3)).comp_hasDerivAt (0 : ℝ) hΦ
    simpa [Function.comp_def, geodesicField] using this
  have hew : e w ∈ e.target := e.map_source hws
  have hlev : HasFDerivAt (levelCoord e rc) (fderiv ℝ (levelCoord e rc) (e w)) (e w) :=
    (((contDiffOn_levelCoord h hc).differentiableOn (by simp)) _ hew).differentiableAt
      (e.open_target.mem_nhds hew) |>.hasFDerivAt
  have h1 : HasDerivAt (fun t => levelAlong hX e rc (p, t))
      (fderiv ℝ (levelCoord e rc) (e w) (fderiv ℝ e w u)) 0 := by
    have := hlev.comp_hasDerivAt_of_eq (0 : ℝ) hγ (by simp [biFlow_zero, launchChart, hw])
    simpa [Function.comp_def, levelAlong, flowAt, launchChart, hw, hu] using this
  have hA := hslice.unique h1
  rw [hA]
  -- the same derivative along the straight line `w + s u` in the source
  have he : HasFDerivAt e (fderiv ℝ e w) w :=
    ((hc.smooth.differentiableOn (by simp)) _ hws).differentiableAt
      (e.open_source.mem_nhds hws) |>.hasFDerivAt
  have hcl : HasDerivAt (fun s : ℝ => w + s • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add w
  have hF : HasDerivAt (fun s : ℝ => levelCoord e rc (e (w + s • u)))
      (fderiv ℝ (levelCoord e rc) (e w) (fderiv ℝ e w u)) 0 := by
    have h2 := he.comp_hasDerivAt_of_eq (0 : ℝ) hcl (by simp)
    exact hlev.comp_hasDerivAt_of_eq (0 : ℝ) h2 (by simp)
  have hev : (fun s : ℝ => levelCoord e rc (e (w + s • u))) =ᶠ[𝓝 0]
      fun s => √(‖w + s • u‖ ^ 2) - rc := by
    have hcont : Continuous fun s : ℝ => w + s • u := by fun_prop
    have hmem : ∀ᶠ s in 𝓝 (0 : ℝ), w + s • u ∈ e.source :=
      hcont.continuousAt.eventually_mem (by simpa using e.open_source.mem_nhds hws)
    filter_upwards [hmem] with s hs
    rw [levelCoord, e.left_inv hs, Real.sqrt_sq (norm_nonneg _)]
  have hw0 : w ≠ 0 := hc.ne_zero h hws
  have hN : HasDerivAt (fun s : ℝ => √(‖w + s • u‖ ^ 2) - rc)
      ((2 * inner ℝ (w + (0 : ℝ) • u) u) / (2 * √(‖w + (0 : ℝ) • u‖ ^ 2))) 0 :=
    (hcl.norm_sq.sqrt (by simpa using hw0)).sub_const rc
  have hB := hF.unique (hN.congr_of_eventuallyEq hev)
  rw [hB]
  simp only [zero_smul, add_zero, Real.sqrt_sq (norm_nonneg _)]
  have hwn : ‖w‖ = rc + p.1 := norm_launchW hp (hc.η_le h)
  have hpos : 0 < rc + p.1 := by
    have := (abs_lt.1 hp.2).1
    linarith [hc.η_le h]
  have hy : ‖unitDir p.2.1.1‖ = 1 := norm_unitDir hp.1
  have hyy : inner ℝ (unitDir p.2.1.1) (unitDir p.2.1.1) = 1 := by
    rw [real_inner_self_eq_norm_sq, hy, one_pow]
  have hin : inner ℝ w u = (rc + p.1) * p.2.2 := by
    rw [hw, hu, launchW, launchU, real_inner_smul_left, inner_add_right, inner_sub_right,
      real_inner_smul_right, real_inner_smul_right, hyy]
    ring
  rw [hin, hwn]
  field_simp

/-! ## Part C: positivity on the base -/

/-- The base of the instance: tangent directions on `S_{r_c}` of Euclidean length in `[ν₁, ν₂]`
(the user picks the band, e.g. to contain the `g`-unit tangent vectors; `ν₂ < V + 1`). -/
def baseSet (rc ν₁ ν₂ : ℝ) : Set Q3 :=
  {q | ‖q.1‖ = rc ∧ inner ℝ q.1 q.2 = 0 ∧ ν₁ ≤ ‖q.2‖ ∧ ‖q.2‖ ≤ ν₂}

/-- The base point `((0, q, 0), 0)`: level `0`, level speed `0`, time `0`. -/
def basePt (q : Q3) : Coord Q3 × ℝ := (((0 : ℝ), q, (0 : ℝ)), (0 : ℝ))

omit h hc in
lemma isCompact_baseSet (rc ν₁ ν₂ : ℝ) : IsCompact (baseSet rc ν₁ ν₂) := by
  have c1 : IsClosed {q : Q3 | ‖q.1‖ = rc} :=
    isClosed_eq (continuous_norm.comp continuous_fst) continuous_const
  have c2 : IsClosed {q : Q3 | inner ℝ q.1 q.2 = 0} :=
    isClosed_eq (continuous_fst.inner continuous_snd) continuous_const
  have c3 : IsClosed {q : Q3 | ν₁ ≤ ‖q.2‖} :=
    isClosed_le continuous_const (continuous_norm.comp continuous_snd)
  have c4 : IsClosed {q : Q3 | ‖q.2‖ ≤ ν₂} :=
    isClosed_le (continuous_norm.comp continuous_snd) continuous_const
  have hcl : IsClosed (baseSet rc ν₁ ν₂) := by
    have : baseSet rc ν₁ ν₂ = {q : Q3 | ‖q.1‖ = rc} ∩ {q : Q3 | inner ℝ q.1 q.2 = 0} ∩
        {q : Q3 | ν₁ ≤ ‖q.2‖} ∩ {q : Q3 | ‖q.2‖ ≤ ν₂} := by
      ext q; simp [baseSet, and_assoc]
    rw [this]
    exact ((c1.inter c2).inter c3).inter c4
  refine ((isCompact_sphere (0 : E3) rc).prod (isCompact_closedBall (0 : E3) ν₂)).of_isClosed_subset
    hcl ?_
  rintro q ⟨h1, -, -, h4⟩
  exact ⟨by simpa using h1, by simpa using h4⟩

section Base

variable {ν₁ ν₂ : ℝ}

theorem launchChart_base {q : Q3} (hq : q ∈ baseSet rc ν₁ ν₂) :
    launchChart e rc ((0 : ℝ), q, (0 : ℝ)) = q := by
  obtain ⟨h1, h2, -, -⟩ := hq
  have hrc := h.rc_pos
  have hq0 : q.1 ≠ 0 := by rintro h0; rw [h0, norm_zero] at h1; linarith
  have hW : launchW rc ((0 : ℝ), q, (0 : ℝ)) = q.1 := by
    simp only [launchW, unitDir, add_zero, h1, smul_smul, mul_inv_cancel₀ hrc.ne', one_smul]
  have hU : launchU ((0 : ℝ), q, (0 : ℝ)) = q.2 := by
    simp [launchU, unitDir, real_inner_smul_left, h2]
  have hsph : q.1 ∈ sphere (0 : E3) rc := by simpa using h1
  have hsrc : q.1 ∈ e.source := hc.sphere_sub h1
  have hev : (e : E3 → E3) =ᶠ[𝓝 q.1] normalExp g rc ρ V :=
    Filter.eventuallyEq_of_mem (e.open_source.mem_nhds hsrc) hc.eqOn
  have hD : fderiv ℝ e q.1 = sphereDeriv g rc q.1 := by
    rw [hev.fderiv_eq]
    exact (hasFDerivAt_normalExp_sphere h hc.tube hsph).fderiv
  rw [launchChart, hW, hU, hc.eqOn hsrc, normalExp_of_mem_sphere h hsph, hD, sphereDeriv_apply,
    h2, mul_zero, zero_smul, sub_zero]

theorem basePt_mem (hν : ν₂ < V + 1) {q : Q3} (hq : q ∈ baseSet rc ν₁ ν₂) :
    basePt q ∈ chartDom hX e rc η V := by
  have hrc := h.rc_pos
  have hq0 : q.1 ≠ 0 := by
    rintro h0; have := hq.1; rw [h0, norm_zero] at this; linarith
  refine ⟨⟨hq0, by simpa [basePt] using hc.tube.pos⟩, ?_, ?_⟩
  · rw [basePt, flowAt_zero hX, launchChart_base h hc hq]
    have hsrc : q.1 ∈ e.source := hc.sphere_sub hq.1
    have := e.map_source hsrc
    rwa [hc.eqOn hsrc, normalExp_of_mem_sphere h (by simpa using hq.1)] at this
  · rw [basePt, flowAt_zero hX, launchChart_base h hc hq]
    exact hq.2.2.2.trans_lt hν

/-- **Positivity on the base.** At a base point the second `t`-derivative of the level along the
flow is positive: the level dominates `(‖γ‖ - r_c) / L`, and `‖γ(t)‖² - r_c² ≈ t² A` with
`2 A = ∂ₜ² ‖γ‖² > 0` by tangent convexity. -/
theorem dt2_levelAlong_base_pos (hν₁ : 0 < ν₁) (hν : ν₂ < V + 1)
    (hconv : ∀ z v : E3, ‖z‖ = rc → v ≠ 0 → inner ℝ z v = 0 →
      0 < ‖v‖ ^ 2 + inner ℝ z (christoffel g (metricDeriv g) z v))
    {q : Q3} (hq : q ∈ baseSet rc ν₁ ν₂) :
    0 < dt (dt (levelAlong hX e rc)) (basePt q) := by
  have hrc := h.rc_pos
  obtain ⟨hq1, hq2, hq3, hq4⟩ := hq
  set y₀ := q.1 with hy₀
  set v₀ := q.2 with hv₀
  set p₀ : Coord Q3 := ((0 : ℝ), q, (0 : ℝ)) with hp₀
  set H := levelAlong hX e rc with hHdef
  set D := chartDom hX e rc η V with hDdef
  have hD : IsOpen D := isOpen_chartDom h hc hX
  have hH : ContDiffOn ℝ ∞ H D := contDiffOn_levelAlong h hc hX
  have hH1 : ContDiffOn ℝ ∞ (dt H) D := contDiffOn_dt hD hH
  have hH2 : ContDiffOn ℝ ∞ (dt (dt H)) D := contDiffOn_dt hD hH1
  have hz0 : (p₀, (0 : ℝ)) ∈ D := basePt_mem h hc hX hν ⟨hq1, hq2, hq3, hq4⟩
  have hL0 : launchChart e rc p₀ = (y₀, v₀) := launchChart_base h hc ⟨hq1, hq2, hq3, hq4⟩
  -- the flow from the base point
  set Φ : ℝ → E3 × E3 := biFlow hX (y₀, v₀) with hΦdef
  have hflow : ∀ t, flowAt hX e rc (p₀, t) = Φ t := fun t => by
    simp only [flowAt, hL0, hΦdef]
  have hΦ0 : Φ 0 = (y₀, v₀) := biFlow_zero hX _
  have hΦc : Continuous Φ :=
    ((contDiff_biFlow hX (n := ⊤) le_top (contDiff_cutField h)).comp
      (contDiff_const.prodMk contDiff_id)).continuous
  have hcut0 : cutField g rc ρ V (Φ 0) = (v₀, christoffel g (metricDeriv g) y₀ v₀) := by
    rw [hΦ0, cutField_eq_geodesicField h (by simp [hq1, h.ρ_pos.le]) (by linarith)]
    rfl
  -- a time window where `(p₀, u)` stays in `D`
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.isOpen_iff.1 hD _ hz0
  have hδD : ∀ u : ℝ, |u| < δ₁ → (p₀, u) ∈ D := fun u hu => hball (by
    rw [mem_ball, Prod.dist_eq, dist_self, Real.dist_eq, sub_zero]
    simpa using hu)
  -- Taylor for the level `f u = H (p₀, u)`
  set f'' : ℝ → ℝ := fun u => dt (dt H) (p₀, u) with hf''
  have hcont'' : ContinuousOn f'' (Ioo (-δ₁) δ₁) :=
    hH2.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      fun u hu => hδD u (abs_lt.2 hu)
  have hTf : ∀ t, |t| < δ₁ → H (p₀, t) = t ^ 2 * ∫ s in (0 : ℝ)..1, (1 - s) * f'' (s * t) := by
    intro t ht
    have := taylor_two (f := fun u => H (p₀, u)) (f' := fun u => dt H (p₀, u)) (f'' := f'')
      (fun u hu => hasDerivAt_slice hD hH (hδD u hu))
      (fun u hu => hasDerivAt_slice hD hH1 (hδD u hu)) hcont'' ht
    rw [this, hHdef, levelAlong_zero h hc hX (hz0.1), dt_levelAlong_zero h hc hX hz0]
    simp [hp₀]
  set B : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..1, (1 - s) * f'' (s * t) with hBdef
  have hBc : ContinuousAt B 0 := by
    have hcd : ContDiffOn ℝ ∞ (fun w : ℝ × ℝ => (1 - w.2) * f'' (w.2 * w.1))
        (Ioo (-δ₁) δ₁ ×ˢ uIcc 0 1) := by
      have hm : ContDiffOn ℝ ∞ (fun w : ℝ × ℝ => (p₀, w.2 * w.1)) (Ioo (-δ₁) δ₁ ×ˢ uIcc 0 1) :=
        (contDiff_const.prodMk (contDiff_snd.mul contDiff_fst)).contDiffOn
      refine (contDiffOn_const.sub contDiffOn_snd).mul (hH2.comp hm ?_)
      rintro ⟨t, s⟩ ⟨ht, hs⟩
      apply hδD
      rw [uIcc_of_le zero_le_one] at hs
      rw [abs_mul, abs_of_nonneg hs.1]
      calc s * |t| ≤ 1 * |t| := mul_le_mul_of_nonneg_right hs.2 (abs_nonneg _)
        _ < δ₁ := by rw [one_mul]; exact abs_lt.2 ht
    have := hcd.parametric_intervalIntegral (f := fun t s => (1 - s) * f'' (s * t))
      (μ := MeasureTheory.volume) isOpen_Ioo
    exact (this.continuousOn.continuousAt (Ioo_mem_nhds (by linarith) hδ₁))
  have hB0 : B 0 = f'' 0 / 2 := by
    simp only [hBdef, mul_zero]
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_sub
      intervalIntegrable_const intervalIntegral.intervalIntegrable_id]
    simp
    ring
  -- the Euclidean side: `φ = ‖γ‖²`
  set γ : ℝ → E3 := fun t => (Φ t).1 with hγdef
  set φ : ℝ → ℝ := fun t => ‖γ t‖ ^ 2 with hφdef
  have hΦs : ContDiff ℝ ∞ Φ :=
    (contDiff_biFlow hX (n := ⊤) le_top (contDiff_cutField h)).comp
      (contDiff_const.prodMk contDiff_id)
  have hφs : ContDiff ℝ ∞ φ := (contDiff_fst.comp hΦs).norm_sq ℝ
  have hφ1s : ContDiff ℝ ∞ (deriv φ) := (contDiff_infty_iff_deriv.1 hφs).2
  have hφ2s : ContDiff ℝ ∞ (deriv (deriv φ)) := (contDiff_infty_iff_deriv.1 hφ1s).2
  have hdΦ : ∀ t, HasDerivAt Φ (cutField g rc ρ V (Φ t)) t := fun t => hasDerivAt_biFlow hX _ t
  have hdγ : ∀ t, HasDerivAt γ (cutField g rc ρ V (Φ t)).1 t := fun t => by
    have := (hasFDerivAt_fst (𝕜 := ℝ) (E := E3) (F := E3)).comp_hasDerivAt t (hdΦ t)
    simpa [Function.comp_def] using this
  have hdv : ∀ t, HasDerivAt (fun t => (Φ t).2) (cutField g rc ρ V (Φ t)).2 t := fun t => by
    have := (hasFDerivAt_snd (𝕜 := ℝ) (E := E3) (F := E3)).comp_hasDerivAt t (hdΦ t)
    simpa [Function.comp_def] using this
  have hdφ : ∀ t, deriv φ t = 2 * inner ℝ (γ t) (cutField g rc ρ V (Φ t)).1 := fun t =>
    (hdγ t).norm_sq.deriv
  have hγ0 : γ 0 = y₀ := by simp [hγdef, hΦ0]
  have hφ0 : φ 0 = rc ^ 2 := by simp [hφdef, hγ0, hq1]
  have hφ10 : deriv φ 0 = 0 := by
    rw [hdφ, hcut0, hγ0]
    simp [hq2]
  -- near `t = 0` the bump is `1`, so `φ' = 2 ⟪γ, v⟫` there
  have hS : IsOpen {w : E3 × E3 | |‖w.1‖ - rc| < ρ ∧ ‖w.2‖ < V + 1} :=
    (isOpen_lt (continuous_abs.comp ((continuous_norm.comp continuous_fst).sub continuous_const))
      continuous_const).inter (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const)
  have hS0 : Φ 0 ∈ {w : E3 × E3 | |‖w.1‖ - rc| < ρ ∧ ‖w.2‖ < V + 1} := by
    rw [hΦ0]
    exact ⟨by simp [hq1, h.ρ_pos], hq4.trans_lt hν⟩
  have hevS := hΦc.continuousAt.eventually_mem (hS.mem_nhds hS0)
  have hev1 : deriv φ =ᶠ[𝓝 0] fun t => 2 * inner ℝ (γ t) (Φ t).2 := by
    filter_upwards [hevS] with t ht
    rw [hdφ, cutField_eq_geodesicField h ht.1.le ht.2.le]
    rfl
  have hφ20 : deriv (deriv φ) 0 =
      2 * (‖v₀‖ ^ 2 + inner ℝ y₀ (christoffel g (metricDeriv g) y₀ v₀)) := by
    have hd := ((hdγ 0).inner ℝ (hdv 0)).const_mul 2
    rw [hev1.deriv_eq, hd.deriv, hcut0, hγ0, hΦ0, real_inner_self_eq_norm_sq]
    simp only
    ring
  -- Taylor for `φ`
  set A : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..1, (1 - s) * deriv (deriv φ) (s * t) with hAdef
  have hTφ : ∀ t, φ t = rc ^ 2 + t ^ 2 * A t := by
    intro t
    have := taylor_two (δ := |t| + 1) (f := φ) (f' := deriv φ) (f'' := deriv (deriv φ))
      (fun u _ => (hφs.differentiable (by simp) u).hasDerivAt)
      (fun u _ => (hφ1s.differentiable (by simp) u).hasDerivAt) hφ2s.continuous.continuousOn
      (by linarith)
    rw [this, hφ0, hφ10]
    ring
  have hcu : Continuous (fun w : ℝ × ℝ => (1 - w.2) * deriv (deriv φ) (w.2 * w.1)) :=
    (continuous_const.sub continuous_snd).mul
      (hφ2s.continuous.comp (continuous_snd.mul continuous_fst))
  have hAc : Continuous A :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun t s => (1 - s) * deriv (deriv φ) (s * t)) hcu 0 1
  have hA0 : A 0 = ‖v₀‖ ^ 2 + inner ℝ y₀ (christoffel g (metricDeriv g) y₀ v₀) := by
    simp only [hAdef, mul_zero]
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_sub
      intervalIntegrable_const intervalIntegral.intervalIntegrable_id, hφ20]
    simp
    ring
  have hω0 : v₀ ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hq3; linarith
  have hApos : 0 < A 0 := by rw [hA0]; exact hconv y₀ v₀ hq1 hω0 hq2
  -- a Lipschitz bound for `e` near `y₀`
  have hy₀s : y₀ ∈ e.source := hc.sphere_sub hq1
  have hey₀ : e y₀ = y₀ := by rw [hc.eqOn hy₀s, normalExp_of_mem_sphere h (by simpa using hq1)]
  have hfd : ContinuousOn (fderiv ℝ e) e.source :=
    hc.smooth.continuousOn_fderiv_of_isOpen e.open_source (by simp)
  set L : ℝ := ‖fderiv ℝ e y₀‖ + 1 with hLdef
  have hLpos : 0 < L := by positivity
  obtain ⟨δL, hδL, hδLs⟩ : ∃ δL > 0, ∀ w ∈ ball y₀ δL, w ∈ e.source ∧ ‖fderiv ℝ e w‖ ≤ L := by
    have h1 : ∀ᶠ w in 𝓝 y₀, w ∈ e.source := e.open_source.mem_nhds hy₀s
    have h2 : ∀ᶠ w in 𝓝 y₀, ‖fderiv ℝ e w‖ < L :=
      ((hfd.continuousAt (e.open_source.mem_nhds hy₀s)).norm).eventually
        (gt_mem_nhds (by linarith))
    obtain ⟨δL, hδL, hb⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and h2)
    exact ⟨δL, hδL, fun w hw => ⟨(hb w hw).1, (hb w hw).2.le⟩⟩
  have hLip : ∀ w₁ ∈ ball y₀ δL, ∀ w₂ ∈ ball y₀ δL, ‖e w₁ - e w₂‖ ≤ L * ‖w₁ - w₂‖ := by
    intro w₁ h₁ w₂ h₂
    refine (convex_ball y₀ δL).norm_image_sub_le_of_norm_fderiv_le (fun w hw => ?_)
      (fun w hw => (hδLs w hw).2) h₂ h₁
    exact ((hc.smooth.differentiableOn (by simp)) _ (hδLs w hw).1).differentiableAt
      (e.open_source.mem_nhds (hδLs w hw).1)
  -- eventually: `γ t ∈ target`, `e⁻¹ (γ t)` near `y₀`, `A t > 0`, `|t| < δ₁`
  have hy₀t : y₀ ∈ e.target := by rw [← hey₀]; exact e.map_source hy₀s
  have hsy₀ : e.symm y₀ = y₀ := by rw [← hey₀, e.left_inv hy₀s, hey₀]
  have hγc : Continuous γ := continuous_fst.comp hΦc
  have hevT : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ e.target :=
    hγc.continuousAt.eventually_mem (by rw [hγ0]; exact e.open_target.mem_nhds hy₀t)
  have hevW : ∀ᶠ t in 𝓝 (0 : ℝ), e.symm (γ t) ∈ ball y₀ (δL / 2) := by
    have hca : ContinuousAt (fun t => e.symm (γ t)) 0 :=
      (e.continuousAt_symm (by rw [hγ0]; exact hy₀t)).comp' hγc.continuousAt
    exact hca.eventually_mem (by
      simp only [hγ0, hsy₀]
      exact ball_mem_nhds _ (by linarith))
  have hevA : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < A t := hAc.continuousAt.eventually (lt_mem_nhds hApos)
  have hevδ : ∀ᶠ t in 𝓝 (0 : ℝ), |t| < δ₁ := by
    have : ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ Ioo (-δ₁) δ₁ := Ioo_mem_nhds (by linarith) hδ₁
    filter_upwards [this] with t ht using abs_lt.2 ht
  -- the comparison `B t ≥ A t / (L (‖γ t‖ + r_c))` for small `t ≠ 0`
  have hcmp : ∀ᶠ t in 𝓝[≠] (0 : ℝ), A t / (L * (‖γ t‖ + rc)) ≤ B t := by
    have hne : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t ≠ 0 := self_mem_nhdsWithin
    filter_upwards [nhdsWithin_le_nhds (hevT.and (hevW.and (hevA.and hevδ))), hne] with
      t ⟨hT, hW, hA, hδ⟩ ht0
    set w := e.symm (γ t) with hw
    have hws : w ∈ e.source := e.map_target hT
    have hew : e w = γ t := e.right_inv hT
    have hw0 : w ≠ 0 := hc.ne_zero h hws
    have ht2 : 0 < t ^ 2 := by positivity
    have hden : 0 < ‖γ t‖ + rc := by positivity
    -- `‖γ t‖ - r_c = t² A t / (‖γ t‖ + r_c) > 0`
    have hrel : (‖γ t‖ - rc) * (‖γ t‖ + rc) = t ^ 2 * A t := by
      have := hTφ t
      simp only [hφdef] at this
      nlinarith [this]
    have hrpos : 0 < ‖γ t‖ - rc := by
      have : 0 < (‖γ t‖ - rc) * (‖γ t‖ + rc) := by rw [hrel]; positivity
      exact pos_of_mul_pos_left this hden.le
    -- the level `x = ‖w‖ - r_c` is `≥ 0`
    have hx : 0 ≤ ‖w‖ - rc := by
      by_contra hneg
      push Not at hneg
      have hin : ‖w‖ < rc := by linarith
      have hwA : w ∈ annulus rc η := by rw [← hc.source_eq]; exact hws
      have := hc.tube.inside w hwA hin
      rw [← hc.eqOn hws, hew] at this
      linarith
    -- `w' = r_c ŵ` on the sphere, near `y₀`
    set w' : E3 := rc • unitDir w with hw'
    have hw'n : ‖w'‖ = rc := by rw [hw', norm_smul, norm_unitDir hw0, Real.norm_of_nonneg hrc.le,
      mul_one]
    have hww' : w - w' = (‖w‖ - rc) • unitDir w := by
      simp only [hw', unitDir, smul_smul, sub_mul, sub_smul,
        mul_inv_cancel₀ (norm_ne_zero_iff.2 hw0), one_smul]
    have hnww' : ‖w - w'‖ = ‖w‖ - rc := by
      rw [hww', norm_smul, norm_unitDir hw0, mul_one, Real.norm_of_nonneg hx]
    have hwy : ‖w - y₀‖ < δL / 2 := by simpa [dist_eq_norm] using hW
    have hxle : ‖w‖ - rc ≤ ‖w - y₀‖ := by
      have := norm_sub_norm_le w y₀
      rwa [hq1] at this
    have hw'b : w' ∈ ball y₀ δL := by
      rw [mem_ball, dist_eq_norm]
      calc ‖w' - y₀‖ = ‖(w - y₀) - (w - w')‖ := by congr 1; abel
        _ ≤ ‖w - y₀‖ + ‖w - w'‖ := norm_sub_le _ _
        _ < δL := by rw [hnww']; linarith
    have hwb : w ∈ ball y₀ δL := by
      rw [mem_ball, dist_eq_norm]; linarith
    have hew' : e w' = w' := by
      rw [hc.eqOn (hc.sphere_sub hw'n), normalExp_of_mem_sphere h (by simpa using hw'n)]
    have hlip := hLip w hwb w' hw'b
    rw [hew, hew', hnww'] at hlip
    have hr : ‖γ t‖ - rc ≤ L * (‖w‖ - rc) := by
      calc ‖γ t‖ - rc = ‖γ t‖ - ‖w'‖ := by rw [hw'n]
        _ ≤ ‖γ t - w'‖ := norm_sub_norm_le _ _
        _ ≤ L * (‖w‖ - rc) := hlip
    -- `H (p₀, t) = ‖w‖ - r_c = t² B t`
    have hHt : H (p₀, t) = ‖w‖ - rc := by
      simp only [hHdef, levelAlong, hflow, levelCoord, hw, hγdef]
    have hTt := hTf t hδ
    rw [hHt] at hTt
    have hfin : t ^ 2 * A t ≤ t ^ 2 * (L * (‖γ t‖ + rc) * B t) := by
      calc t ^ 2 * A t = (‖γ t‖ - rc) * (‖γ t‖ + rc) := hrel.symm
        _ ≤ (L * (‖w‖ - rc)) * (‖γ t‖ + rc) := mul_le_mul_of_nonneg_right hr hden.le
        _ = t ^ 2 * (L * (‖γ t‖ + rc) * B t) := by rw [hTt]; ring
    have hfin' := le_of_mul_le_mul_left hfin ht2
    rw [div_le_iff₀ (by positivity)]
    linarith
  -- pass to the limit
  have hlimB : Tendsto B (𝓝[≠] 0) (𝓝 (B 0)) := hBc.tendsto.mono_left nhdsWithin_le_nhds
  have hlimA : Tendsto (fun t => A t / (L * (‖γ t‖ + rc))) (𝓝[≠] 0)
      (𝓝 (A 0 / (L * (‖γ 0‖ + rc)))) := by
    refine (ContinuousAt.tendsto ?_).mono_left nhdsWithin_le_nhds
    exact hAc.continuousAt.div (continuousAt_const.mul
      ((hγc.norm.add continuous_const).continuousAt)) (by rw [hγ0, hq1]; positivity)
  have hle := le_of_tendsto_of_tendsto hlimA hlimB hcmp
  rw [hB0, hγ0, hq1] at hle
  have : 0 < A 0 / (L * (rc + rc)) := by positivity
  have hf0 : 0 < f'' 0 := by linarith
  simpa [hf'', basePt] using hf0

/-! ## Part D: the instance -/

/-- **`ExitTimeHyp` from the normal chart** (for a fixed thin-tube chart and cut-off flow). There
are `α`, an open `Uq ⊇` base, and `r₀, t₁, κ > 0` with `ExitTimeHyp α Uq r₀ t₁ κ`; on the region,
`geodX α p t` is the level `x̃` along the flow from the launch of `p`, and `(p, t)` lies in
`chartDom` (so the flow is the `g`-geodesic flow there, `hasDerivAt_flow_geodesic`). -/
theorem exists_exitTimeHyp_of_tubeChart (hν₁ : 0 < ν₁) (hν : ν₂ < V + 1)
    (hconv : ∀ z v : E3, ‖z‖ = rc → v ≠ 0 → inner ℝ z v = 0 →
      0 < ‖v‖ ^ 2 + inner ℝ z (christoffel g (metricDeriv g) z v)) :
    ∃ (α : Coord Q3 → ℝ → ℝ) (Uq : Set Q3) (r₀ t₁ κ : ℝ),
      ExitTimeHyp α Uq r₀ t₁ κ ∧ baseSet rc ν₁ ν₂ ⊆ Uq ∧
      ∀ p, InRegion Uq r₀ p → ∀ t ∈ Icc (-t₁) t₁,
        geodX α p t = levelAlong hX e rc (p, t) ∧ (p, t) ∈ chartDom hX e rc η V := by
  set H := levelAlong hX e rc with hHdef
  set D := chartDom hX e rc η V with hDdef
  have hD : IsOpen D := isOpen_chartDom h hc hX
  have hH : ContDiffOn ℝ ∞ H D := contDiffOn_levelAlong h hc hX
  have hH1 : ContDiffOn ℝ ∞ (dt H) D := contDiffOn_dt hD hH
  have hH2 : ContDiffOn ℝ ∞ (dt (dt H)) D := contDiffOn_dt hD hH1
  set K₀ : Set (Coord Q3 × ℝ) := basePt '' baseSet rc ν₁ ν₂ with hK₀def
  have hbc : Continuous basePt := by unfold basePt; fun_prop
  have hK₀c : IsCompact K₀ := (isCompact_baseSet rc ν₁ ν₂).image hbc
  have hK₀D : K₀ ⊆ D := by
    rintro _ ⟨q, hq, rfl⟩
    exact basePt_mem h hc hX hν hq
  -- the cut-off
  obtain ⟨δ₀, hδ₀, hcth⟩ := hK₀c.exists_cthickening_subset_open hD hK₀D
  have hdisj : Disjoint (thickening δ₀ K₀)ᶜ (cthickening (δ₀ / 2) K₀) :=
    disjoint_compl_left_iff_subset.2 (cthickening_subset_thickening' hδ₀ (by linarith) K₀)
  obtain ⟨χ, hχs, -, hχ0, hχ1⟩ := exists_contDiff_zero_iff_one_iff_of_isClosed (n := ⊤)
    isOpen_thickening.isClosed_compl isClosed_cthickening hdisj
  have htsupp : tsupport χ ⊆ D := by
    have hsupp : Function.support χ ⊆ thickening δ₀ K₀ := fun z hz => by
      by_contra hn
      exact hz ((hχ0 z).1 hn)
    exact (closure_mono hsupp).trans ((closure_thickening_subset_cthickening _ _).trans hcth)
  set Kt : Coord Q3 × ℝ → ℝ := fun z => χ z * dt (dt H) z with hKtdef
  have hKt : ContDiff ℝ ∞ Kt := contDiff_mul_of_tsupport hD hχs htsupp hH2
  set α : Coord Q3 → ℝ → ℝ := taylorRem Kt with hαdef
  have hα : ContDiff ℝ ∞ (fun z : Coord Q3 × ℝ => α z.1 z.2) := contDiff_taylorRem hKt
  have hαK : ∀ z ∈ cthickening (δ₀ / 2) K₀, Kt z = dt (dt H) z := fun z hz => by
    simp [hKtdef, (hχ1 z).1 hz]
  -- positivity of `α` and `Kt` on `K₀`
  have hpos : ∀ z ∈ K₀, 0 < α z.1 z.2 ∧ 0 < Kt z := by
    rintro _ ⟨q, hq, rfl⟩
    have hK := dt2_levelAlong_base_pos h hc hX hν₁ hν hconv hq
    have hKq : Kt (basePt q) = dt (dt H) (basePt q) :=
      hαK _ (self_subset_cthickening _ ⟨q, hq, rfl⟩)
    refine ⟨?_, by rw [hKq]; exact hK⟩
    have hval : α (basePt q).1 (basePt q).2 = Kt (basePt q) / 2 := by
      simp only [hαdef, taylorRem, basePt, mul_zero]
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_sub
        intervalIntegrable_const intervalIntegral.intervalIntegrable_id]
      simp
      ring
    rw [hval, hKq]
    positivity
  -- a uniform margin
  set m : Coord Q3 × ℝ → ℝ := fun z => min (α z.1 z.2) (Kt z) with hmdef
  have hmc : Continuous m := hα.continuous.min hKt.continuous
  obtain ⟨κ, hκ, hκK⟩ : ∃ κ > 0, ∀ z ∈ K₀, 2 * κ ≤ m z := by
    rcases K₀.eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, by simp [he]⟩
    obtain ⟨z₀, hz₀, hmin⟩ := hK₀c.exists_isMinOn hne hmc.continuousOn
    refine ⟨m z₀ / 2, ?_, fun z hz => by linarith [isMinOn_iff.1 hmin z hz]⟩
    have := hpos z₀ hz₀
    simp only [hmdef, gt_iff_lt]
    have : 0 < min (α z₀.1 z₀.2) (Kt z₀) := lt_min this.1 this.2
    linarith
  set U : Set (Coord Q3 × ℝ) := {z | κ < α z.1 z.2 ∧ 0 < Kt z} with hUdef
  have hUo : IsOpen U :=
    (isOpen_lt continuous_const hα.continuous).inter (isOpen_lt continuous_const hKt.continuous)
  have hK₀U : K₀ ⊆ U := fun z hz => by
    have h1 := hκK z hz
    have h2 := hpos z hz
    have h3 : m z ≤ α z.1 z.2 := min_le_left _ _
    exact ⟨by linarith, h2.2⟩
  obtain ⟨δ₁, hδ₁, hth⟩ := hK₀c.exists_thickening_subset_open hUo hK₀U
  set δ := min δ₁ (δ₀ / 2) with hδdef
  have hδ : 0 < δ := lt_min hδ₁ (by linarith)
  have hδth : thickening δ K₀ ⊆ U := (thickening_mono (min_le_left _ _) K₀).trans hth
  have hδc : thickening δ K₀ ⊆ cthickening (δ₀ / 2) K₀ :=
    (thickening_mono (min_le_right _ _) K₀).trans (thickening_subset_cthickening _ _)
  have hδD : thickening δ K₀ ⊆ D :=
    hδc.trans ((cthickening_mono (by linarith) K₀).trans hcth)
  set Uq : Set Q3 := thickening (δ / 2) (baseSet rc ν₁ ν₂) with hUqdef
  have hreg : ∀ p, InRegion Uq (δ / 2) p → ∀ u : ℝ, |u| < δ → (p, u) ∈ thickening δ K₀ := by
    intro p ⟨hx, hq, hl⟩ u hu
    obtain ⟨k, hk, hdk⟩ := mem_thickening_iff.1 hq
    refine mem_thickening_iff.2 ⟨basePt k, ⟨k, hk, rfl⟩, ?_⟩
    simp only [basePt, Prod.dist_eq, Real.dist_eq, sub_zero]
    have h1 : |p.1| < δ := by linarith
    have h2 : dist p.2.1 k < δ := by linarith
    have h3 : |p.2.2| < δ := by linarith
    exact max_lt (max_lt h1 (max_lt h2 h3)) hu
  -- the Taylor identity on the region
  have hgeo : ∀ p, InRegion Uq (δ / 2) p → ∀ t, |t| < δ →
      geodX α p t = H (p, t) := by
    intro p hp t ht
    have hmem : ∀ u : ℝ, |u| < δ → (p, u) ∈ thickening δ K₀ := hreg p hp
    have hT := taylor_two (f := fun u => H (p, u)) (f' := fun u => dt H (p, u))
      (f'' := fun u => Kt (p, u))
      (fun u hu => hasDerivAt_slice hD hH (hδD (hmem u hu)))
      (fun u hu => by
        rw [hαK _ (hδc (hmem u hu))]
        exact hasDerivAt_slice hD hH1 (hδD (hmem u hu)))
      (hKt.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn ht
    have h0 := hδD (hmem 0 (by simpa using hδ))
    rw [hT, hHdef, levelAlong_zero h hc hX h0.1, dt_levelAlong_zero h hc hX h0]
    rfl
  refine ⟨α, Uq, δ / 2, δ / 2, κ, ⟨hα, isOpen_thickening, by positivity, by positivity, hκ, ?_, ?_⟩,
    self_subset_thickening (by positivity) _, ?_⟩
  · -- lower
    intro p hp t ht
    exact (hδth (hreg p hp t (by linarith))).1.le
  · -- convex
    intro p hp
    have hmem : ∀ u : ℝ, |u| < δ → (p, u) ∈ thickening δ K₀ := hreg p hp
    have hderiv : ∀ u : ℝ, |u| < δ → HasDerivAt (fun u => H (p, u)) (dt H (p, u)) u :=
      fun u hu => hasDerivAt_slice hD hH (hδD (hmem u hu))
    have hderiv2 : ∀ u : ℝ, |u| < δ → HasDerivAt (fun u => dt H (p, u)) (Kt (p, u)) u :=
      fun u hu => by
        rw [hαK _ (hδc (hmem u hu))]
        exact hasDerivAt_slice hD hH1 (hδD (hmem u hu))
    have hIcc : ∀ u ∈ Icc (-(δ / 2)) (δ / 2), |u| < δ := fun u hu => by
      rw [abs_lt]; constructor <;> linarith [hu.1, hu.2]
    have hconvH : StrictConvexOn ℝ (Icc (-(δ / 2)) (δ / 2)) (fun u => H (p, u)) := by
      refine strictConvexOn_of_deriv2_pos (convex_Icc _ _)
        (fun u hu => (hderiv u (hIcc u hu)).continuousAt.continuousWithinAt) fun x hx => ?_
      rw [interior_Icc] at hx
      have hx' : |x| < δ := hIcc x (Ioo_subset_Icc_self hx)
      have hev : deriv (fun u => H (p, u)) =ᶠ[𝓝 x] fun u => dt H (p, u) := by
        have hopen : IsOpen {u : ℝ | |u| < δ} := isOpen_lt continuous_abs continuous_const
        filter_upwards [hopen.mem_nhds hx'] with u hu using (hderiv u hu).deriv
      change 0 < deriv (deriv fun u => H (p, u)) x
      rw [hev.deriv_eq, (hderiv2 x hx').deriv]
      exact (hδth (hmem x hx')).2
    exact hconvH.congr fun u hu => (hgeo p hp u (hIcc u hu)).symm
  · -- the identification on the region
    intro p hp t ht
    have ht' : |t| < δ := by rw [abs_lt]; constructor <;> linarith [ht.1, ht.2]
    exact ⟨hgeo p hp t ht', hδD (hreg p hp t ht')⟩

end Base

end Flow

/-- **Wiring 2: the exit-time hypotheses in the `g`-normal chart of `S_{r_c}`.** Under
`NormalExpSetting g r_c ρ V` and tangent convexity of `S_{r_c}`
(`0 < ‖v‖² + ⟪z, Γ(z, v)⟫` for `‖z‖ = r_c`, `v ≠ 0`, `v ⊥ z`), there are a Lipschitz constant for
the cut-off geodesic field, a thin-tube chart `e` of the normal map, and `α, Uq, r₀, t₁, κ` with
`ExitTimeHyp α Uq r₀ t₁ κ`, `Uq` containing the chosen base of tangent directions, `geodX α p` equal
on the region to the level `x̃ = ‖e⁻¹ ·‖ - r_c` along the flow from the launch of `p`, and the flow
the `g`-geodesic flow there (`chartDom`, `hasDerivAt_flow_geodesic`). -/
theorem exists_exitTimeHyp (h : NormalExpSetting g rc ρ V) {ν₁ ν₂ : ℝ} (hν₁ : 0 < ν₁)
    (hν : ν₂ < V + 1)
    (hconv : ∀ z v : E3, ‖z‖ = rc → v ≠ 0 → inner ℝ z v = 0 →
      0 < ‖v‖ ^ 2 + inner ℝ z (christoffel g (metricDeriv g) z v)) :
    ∃ (K : ℝ≥0) (hX : LipschitzWith K (cutField g rc ρ V)) (η : ℝ)
      (e : OpenPartialHomeomorph E3 E3), TubeChart g rc ρ V η e ∧
      ∃ (α : Coord Q3 → ℝ → ℝ) (Uq : Set Q3) (r₀ t₁ κ : ℝ),
        ExitTimeHyp α Uq r₀ t₁ κ ∧ baseSet rc ν₁ ν₂ ⊆ Uq ∧
        ∀ p, InRegion Uq r₀ p → ∀ t ∈ Icc (-t₁) t₁,
          geodX α p t = levelAlong hX e rc (p, t) ∧ (p, t) ∈ chartDom hX e rc η V := by
  obtain ⟨K, hX⟩ := exists_lipschitz_cutField h
  obtain ⟨η, e, hc⟩ := exists_tubeChart h
  exact ⟨K, hX, η, e, hc, exists_exitTimeHyp_of_tubeChart h hc hX hν₁ hν hconv⟩

end Chart

end MathlibExt.Analysis.Scattering.ExitTimeChart3D
