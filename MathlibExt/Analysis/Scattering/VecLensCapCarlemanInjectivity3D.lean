/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LensCapCarlemanInjectivity3D
public import MathlibExt.Analysis.Scattering.ConformalOuterShellLinearPeeling3D
public import MathlibExt.Analysis.Scattering.LensCoverCollarInjectivity3D

/-!
# Lens-cap Carleman reduction for the `DΦ₂`-weighted vector transform (BR-12h)

`LensCapCarlemanInjectivity3D` (#1541) reduces local injectivity of the scalar geodesic X-ray
transform on a lens cap to one coercivity estimate. This file does the same for the transform that
#1579 (`ConformalOuterShellLinearPeeling3D`) needs: the transform of vector fields `w` along unit
chords `γ` on `[-T, T]`, `chordTransform g₁ DΦ₂ w γ γ' T`, which is
`∫₀^{2T} DΦ₂(γ(s - T), γ'(s - T); 2T - s) (0, P_{γ'} w(γ(s - T))) ds`, with the flow-derivative
weight `DΦ₂` and `P_v u = g(v, v) u - 2 g(u, v) v`. The weight is kept in the statement:
the data are #1579's `chordTransform`, verbatim.

## Main results

* `VecLensCapCoercivity`: #1541's estimate for vector fields, with the six components of the
  transform as data, paired with `F` through a bounded launch weight `L h z w : E3 × E3 →L E3`.
* `abs_vecCapForm_le`: the lower layer costs `O(1)` as `h → 0`, given a bound `K` on `DΦ₂` along
  the chords of the cap (`WeightBoundedOnChords`, for chords of half-time at most `T₀`).
* `weightBoundedOnChords_of_continuousOn`, `weightBoundedOnChords_of_flow`: that bound, for every
  `T₀`, from the joint continuity of `DΦ₂` (the field `cont_D` of #1579's `ConformalChordFlow`).
* `vecLensCapInjectivity_of_coercivity` (headline): under the estimate, a bounded measurable `F`
  that vanishes off the cap and has zero transform on the chords of the admissible cone vanishes
  almost everywhere above the lower face of the cap.
* `unit_of_shellGeodesicOn`, `exists_vecChord_of_small_slope`: the adapter from #1541's geodesics
  (`ShellGeodesicOn` on `[a, b]`) to #1579's (`IsUnitShellGeodesic3D` on `[-T, T]`), and chords of
  #1579's kind for every launch of small slope, so the form is made of true transforms.
* `continuousOn_grad`: the `g`-gradient of a `C¹` function is continuous on the shell.
* `collarGradInjectivity_of_vecLensCapCoercivity` (headline of the glue): estimates on one cap at
  each point of each level give #1579's named hypothesis `CollarGradInjectivity`, through #1590's
  cover of a level by caps. `collarGradInjectivity_of_vecLensCapCoercivity_flow` is the same with
  the weight bound discharged for #1579's flow package.

## Choices

* The transform over the chord through a launch is chosen once (`vecChordTransform`). Its
  independence of the choice is NOT proved, and the reduction does not need it: it uses only that
  zero data make each term vanish, and a size bound, both true for any choice.
* The estimate is asked for every bounded measurable vector field, not only for gradients. In the
  flat case it is, component by component, the scalar estimate that `FlatCapCoercivity3D` proves
  (#1592 sums it over the components), so it does not fail there. The transform keeps all
  components of `F`; it has no kernel of potential fields, unlike the transform of `F · v`.

## What is not proved

* `VecLensCapCoercivity` is NOT proved for any curved `g₁`. It is the Uhlmann–Vasy-type estimate
  for the weighted vector transform. For curved metrics, its proof would also have to choose the
  launch weight `L`, which is where the structure of `DΦ₂` enters.
* The weight bound is asked only on chords of bounded half-time `T ≤ T₀`. Without that cap it
  can fail: `DΦ₂ p τ` grows with `τ` (already like `1 + τ` in the flat case), and a curved shell
  may hold arbitrarily long unit geodesics. The chords of a cap have half-time at most
  `(1 + d) R / √κ` by #1541's `chord_length_le`, which is the `T₀` used.

## References

No mathematical novelty is claimed.
* G. Uhlmann, A. Vasy, *The inverse problem for the local geodesic ray transform*,
  Invent. Math. 205 (2016), 83–120.
* P. Stefanov, G. Uhlmann, A. Vasy, *Boundary rigidity with partial data*,
  J. Amer. Math. Soc. 29 (2016), 299–332.
* G. P. Paternain, M. Salo, G. Uhlmann, H. Zhou, *The geodesic X-ray transform with matrix
  weights*, Amer. J. Math. 141 (2019), arXiv:1605.07894. The transform here is of this kind.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D (koszulForm)
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D hiding E3
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.UVLensCapArtificialBoundary3D
open MathlibExt.Analysis.Scattering.LensCapCarlemanInjectivity3D
open MathlibExt.Analysis.Scattering.ConformalOuterShellLinearPeeling3D

noncomputable section

namespace MathlibExt.Analysis.Scattering.VecLensCapCarlemanInjectivity3D

/-- The weight `DΦ₂` of #1579: a linear map of phase space for each base point and time. -/
abbrev Weight : Type := E3 × E3 → ℝ → (E3 × E3) →L[ℝ] (E3 × E3)

/-! ## The transform over the chord through a launch -/

/-- `I` is #1579's `chordTransform` of `F` over a unit chord `γ` on `[-T, T]`, with both exits on
`S_R`, that passes `z` with velocity `v` at some time `t₀ ∈ [-T, T]`. -/
def IsVecChordTransform (g : Form3D) (Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ) (DΦ₂ : Weight)
    (r₀ R : ℝ) (F : E3 → E3) (z v : E3) (I : E3 × E3) : Prop :=
  ∃ (γ γ' γ'' : ℝ → E3) (T t₀ : ℝ), IsUnitShellGeodesic3D g Dg γ γ' γ'' r₀ R T ∧
    t₀ ∈ Icc (-T) T ∧ γ t₀ = z ∧ γ' t₀ = v ∧ ‖γ (-T)‖ = R ∧ ‖γ T‖ = R ∧
    I = chordTransform g DΦ₂ F γ γ' T

open Classical in
/-- The transform over a chord through the launch `(z, v)`, chosen once and for all, and `0` if
there is none. Whether it depends on the choice is not proved: the reduction does not need it. -/
def vecChordTransform (g : Form3D) (Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ) (DΦ₂ : Weight) (r₀ R : ℝ)
    (F : E3 → E3) (z v : E3) : E3 × E3 :=
  if h : ∃ I, IsVecChordTransform g Dg DΦ₂ r₀ R F z v I then h.choose else 0

/-- The weighted normal form of the cap: `∫ e^{2D/h} ∫ ⟪F z, L_h(z, w) (transform)⟫ dw dz`. The
launch weight `L h z w` maps the six components of the transform to a vector. -/
def vecCapForm (g : Form3D) (Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ) (DΦ₂ : Weight) (r₀ R : ℝ)
    (x₀ : E3) (d r η : ℝ) (L : ℝ → E3 → Dir → (E3 × E3) →L[ℝ] E3) (h : ℝ) (F : E3 → E3) : ℝ :=
  ∫ z, Real.exp (2 * capDepth x₀ d r η z / h) *
    ∫ w : Dir, inner ℝ (F z) (L h z w (vecChordTransform g Dg DΦ₂ r₀ R F z (launch g z w)))
      ∂(volume : Measure E3).toSphere

/-- **The hypothesis: coercivity of the weighted vector form on one cap.** #1541's
`LensCapCoercivity` for vector fields `F`, with #1579's transform (weight `DΦ₂` and `P_v`) as the
data. The launch weights are bounded uniformly in `h` and supported on slopes
`⟪z + d x₀, v⟫² ≤ S² h`. Not proved here for any cap. -/
def VecLensCapCoercivity (g : Form3D) (Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ) (DΦ₂ : Weight)
    (r₀ R : ℝ) (x₀ : E3) (d r η : ℝ) : Prop :=
  ∃ (S B h₀ c : ℝ) (k : ℕ) (L : ℝ → E3 → Dir → (E3 × E3) →L[ℝ] E3), 0 < h₀ ∧ 0 < c ∧
    (∀ h z w, ‖L h z w‖ ≤ B) ∧
    (∀ h ∈ Ioo 0 h₀, ∀ z ∈ lensCap x₀ d r η, ∀ w, L h z w ≠ 0 →
      inner ℝ (z + d • x₀) (launch g z w) ^ 2 ≤ S ^ 2 * h) ∧
    ∀ h ∈ Ioo 0 h₀, ∀ F : E3 → E3, Measurable F → (∃ m, ∀ z, ‖F z‖ ≤ m) →
      (∀ z ∉ lensCap x₀ d r η, F z = 0) → ∀ φ : E3 → E3, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        c * h ^ k * (∫ z, Real.exp (capDepth x₀ d r η z / h) * inner ℝ (F z) (φ z)) ^ 2 ≤
          ((∫ z, ‖φ z‖ ^ 2) + ∫ z, ‖fderiv ℝ φ z‖ ^ 2) *
            vecCapForm g Dg DΦ₂ r₀ R x₀ d r η L h F

/-- The data hypothesis: the transform vanishes on every unit chord with exits on `S_R` that has
one admissible launch in the cap. -/
def VecConeDataVanish (g : Form3D) (Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ) (DΦ₂ : Weight) (r₀ R : ℝ)
    (x₀ : E3) (d r η κ : ℝ) (F : E3 → E3) : Prop :=
  ∀ (γ γ' γ'' : ℝ → E3) (T s : ℝ), IsUnitShellGeodesic3D g Dg γ γ' γ'' r₀ R T →
    ‖γ (-T)‖ = R → ‖γ T‖ = R → s ∈ Icc (-T) T → γ s ∈ lensCap x₀ d r η →
    InCapCone x₀ d r η κ (γ s) (γ' s) → chordTransform g DΦ₂ F γ γ' T = 0

/-- A bound on the weight along every unit chord of the shell of half-time at most `T₀`. -/
def WeightBoundedOnChords (g : Form3D) (Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ) (DΦ₂ : Weight)
    (r₀ R T₀ K : ℝ) : Prop :=
  ∀ (γ γ' γ'' : ℝ → E3) (T : ℝ), IsUnitShellGeodesic3D g Dg γ γ' γ'' r₀ R T → T ≤ T₀ →
    ∀ s ∈ Icc (0 : ℝ) (2 * T), ‖DΦ₂ (γ (s - T), γ' (s - T)) (2 * T - s)‖ ≤ K

section Layer

variable {g : Form3D} {Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {DΦ₂ : Weight} {x₀ z v : E3}
  {r₀ R r c₀ C M d η K : ℝ} {F : E3 → E3}

/-- Cauchy–Schwarz for the metric against a unit vector: `g(u, v)² ≤ g(u, u)`. -/
theorem sq_g_le (hc₀ : 0 ≤ c₀) (hg : CollarMetricBounds g Dg r₀ R c₀ C M) {x u v : E3}
    (hx : x ∈ outerShell3D r₀ R) (hv : g x v v = 1) : g x u v ^ 2 ≤ g x u u := by
  have hs := hg.symm x (shell_subset_ball hx) v u
  have h := hg.lower x hx (u - g x u v • v)
  have e : g x (u - g x u v • v) (u - g x u v • v) = g x u u - g x u v ^ 2 := by
    simp only [map_sub, map_smul, sub_apply, smul_apply,
      smul_eq_mul, hv, hs]
    ring
  have : 0 ≤ c₀ * ‖u - g x u v • v‖ ^ 2 := by positivity
  linarith

/-- `|g(u, v)| ≤ √C ‖u‖` for a unit vector `v`. -/
theorem abs_g_le (hc₀ : 0 ≤ c₀) (hC : 0 ≤ C) (hg : CollarMetricBounds g Dg r₀ R c₀ C M)
    {x u v : E3} (hx : x ∈ outerShell3D r₀ R) (hv : g x v v = 1) :
    |g x u v| ≤ √C * ‖u‖ := by
  have h := (sq_g_le hc₀ hg hx hv (u := u)).trans (hg.upper x hx u)
  refine (Real.abs_le_sqrt h).trans (le_of_eq ?_)
  rw [Real.sqrt_mul hC, Real.sqrt_sq (norm_nonneg _)]

/-- Unit-speed vectors are short: `c₀ ‖w‖² ≤ g(w, w) = 1`. -/
theorem norm_sq_le_of_unit (hc₀ : 0 < c₀) (hg : CollarMetricBounds g Dg r₀ R c₀ C M) {x w : E3}
    (hx : x ∈ outerShell3D r₀ R) (hw : g x w w = 1) : ‖w‖ ^ 2 ≤ 1 / c₀ := by
  rw [le_div_iff₀ hc₀]
  have := hg.lower x hx w
  linarith

/-- The weight `P_v` of #1579 is bounded for unit `v`: `‖P_v u‖ ≤ (1 + 2 √(C/c₀)) ‖u‖`. -/
theorem norm_projP_le (hc₀ : 0 < c₀) (hC : 0 ≤ C) (hg : CollarMetricBounds g Dg r₀ R c₀ C M)
    {x u v : E3} (hx : x ∈ outerShell3D r₀ R) (hv : g x v v = 1) :
    ‖projP g x v u‖ ≤ (1 + 2 * √(C / c₀)) * ‖u‖ := by
  have h1 := abs_g_le hc₀.le hC hg hx hv (u := u)
  have h2 : ‖v‖ ≤ √(1 / c₀) := Real.le_sqrt_of_sq_le (norm_sq_le_of_unit hc₀ hg hx hv)
  have h3 : √C * √(1 / c₀) = √(C / c₀) := by rw [← Real.sqrt_mul hC, mul_one_div]
  rw [projP, hv, one_smul]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_two]
  have h4 : |g x u v| * ‖v‖ ≤ √(C / c₀) * ‖u‖ := by
    rw [← h3]
    calc |g x u v| * ‖v‖ ≤ (√C * ‖u‖) * √(1 / c₀) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = √C * √(1 / c₀) * ‖u‖ := by ring
  nlinarith [norm_nonneg u]

/-- #1579's transform over one unit chord is bounded by the length of the chord. -/
theorem norm_chordTransform_le (hc₀ : 0 < c₀) (hC : 0 ≤ C)
    {T₀ : ℝ} (hg : CollarMetricBounds g Dg r₀ R c₀ C M)
    (hK : WeightBoundedOnChords g Dg DΦ₂ r₀ R T₀ K)
    {m : ℝ} (hF : ∀ z, ‖F z‖ ≤ m) {γ γ' γ'' : ℝ → E3} {T : ℝ}
    (hγ : IsUnitShellGeodesic3D g Dg γ γ' γ'' r₀ R T) (hT₀ : T ≤ T₀) :
    ‖chordTransform g DΦ₂ F γ γ' T‖ ≤ K * ((1 + 2 * √(C / c₀)) * m) * (2 * T) := by
  have hT := hγ.hτ
  rw [chordTransform]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_).trans
    (le_of_eq (by rw [sub_zero, abs_of_pos (by linarith)]))
  rw [uIoc_of_le (by linarith)] at hs
  have hs' : s ∈ Icc (0 : ℝ) (2 * T) := Ioc_subset_Icc_self hs
  have ht : s - T ∈ Icc (-T) T := ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
  have hD := hK γ γ' γ'' T hγ hT₀ s hs'
  have hP := norm_projP_le hc₀ hC hg (hγ.in_shell _ ht) (hγ.unit _ ht) (u := F (γ (s - T)))
  have hP' : ‖projP g (γ (s - T)) (γ' (s - T)) (F (γ (s - T)))‖ ≤ (1 + 2 * √(C / c₀)) * m :=
    hP.trans (mul_le_mul_of_nonneg_left (hF _) (by positivity))
  refine ((DΦ₂ _ _).le_opNorm _).trans ?_
  have hz : ‖((0 : E3), projP g (γ (s - T)) (γ' (s - T)) (F (γ (s - T))))‖ =
      ‖projP g (γ (s - T)) (γ' (s - T)) (F (γ (s - T)))‖ := by
    rw [Prod.norm_def]; simp
  rw [hz]
  exact mul_le_mul hD hP' (norm_nonneg _) ((norm_nonneg _).trans hD)

theorem norm_vecChordTransform_le (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M) (hd : 0 ≤ d)
    (hx : ‖x₀‖ = r) (hrR : r ≤ R) (hconv : 3 / (2 * c₀) * M * ((1 + d) * R) < 1)
    (hg : CollarMetricBounds g Dg r₀ R c₀ C M) (hK : WeightBoundedOnChords g Dg DΦ₂ r₀ R
      ((1 + d) * R / √(convexConst c₀ C M ((1 + d) * R))) K)
    (hK0 : 0 ≤ K) {m : ℝ} (hF : ∀ z, ‖F z‖ ≤ m) :
    ‖vecChordTransform g Dg DΦ₂ r₀ R F z v‖ ≤
      K * ((1 + 2 * √(C / c₀)) * m) *
        (2 * ((1 + d) * R / √(convexConst c₀ C M ((1 + d) * R)))) := by
  have hm : 0 ≤ m := (norm_nonneg _).trans (hF 0)
  have hR : 0 ≤ R := (norm_nonneg x₀).trans (hx.le.trans hrR)
  rw [vecChordTransform]
  split_ifs with h
  · obtain ⟨γ, γ', γ'', T, t₀, hγ, -, -, -, -, -, hI⟩ := h.choose_spec
    rw [hI]
    have hL := chord_length_le hc₀ hC hM hd hx hrR hconv hg (ofUnit hγ) (by linarith [hγ.hτ])
    refine (norm_chordTransform_le hc₀ hC.le hg hK hF hγ (by linarith)).trans ?_
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · rw [norm_zero]; positivity

lemma vecChordTransform_eq_zero {κ : ℝ} (hz : z ∈ lensCap x₀ d r η)
    (hcone : InCapCone x₀ d r η κ z v) (hI : VecConeDataVanish g Dg DΦ₂ r₀ R x₀ d r η κ F) :
    vecChordTransform g Dg DΦ₂ r₀ R F z v = 0 := by
  rw [vecChordTransform]
  split_ifs with h
  · obtain ⟨γ, γ', γ'', T, t₀, hγ, ht, h0, h1, h2, h3, h4⟩ := h.choose_spec
    rw [h4]
    refine hI γ γ' γ'' T t₀ hγ h2 h3 ht ?_ ?_
    · rwa [h0]
    · rwa [h0, h1]
  · rfl

/-- **The lower face costs `O(1)`** for the weighted vector form: #1541's `abs_capForm_le`. -/
theorem abs_vecCapForm_le (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M) (hd : 0 ≤ d)
    (hx : ‖x₀‖ = r) (hrR : r ≤ R) (hconv : 3 / (2 * c₀) * M * ((1 + d) * R) < 1)
    (hg : CollarMetricBounds g Dg r₀ R c₀ C M) (hK : WeightBoundedOnChords g Dg DΦ₂ r₀ R
      ((1 + d) * R / √(convexConst c₀ C M ((1 + d) * R))) K)
    (hK0 : 0 ≤ K) {L : ℝ → E3 → Dir → (E3 × E3) →L[ℝ] E3} {S B h m : ℝ} (hh : 0 < h)
    (hL : ∀ h z w, ‖L h z w‖ ≤ B)
    (hLs : ∀ z ∈ lensCap x₀ d r η, ∀ w, L h z w ≠ 0 →
      inner ℝ (z + d • x₀) (launch g z w) ^ 2 ≤ S ^ 2 * h)
    (hm : ∀ z, ‖F z‖ ≤ m) (hF0 : ∀ z ∉ lensCap x₀ d r η, F z = 0)
    (hI : VecConeDataVanish g Dg DΦ₂ r₀ R x₀ d r η (convexConst c₀ C M ((1 + d) * R)) F) :
    |vecCapForm g Dg DΦ₂ r₀ R x₀ d r η L h F| ≤
      ∫ z, (closedBall (0 : E3) r).indicator (fun _ =>
        Real.exp (S ^ 2 / convexConst c₀ C M ((1 + d) * R)) *
          (m * (B * (K * ((1 + 2 * √(C / c₀)) * m) *
            (2 * ((1 + d) * R / √(convexConst c₀ C M ((1 + d) * R)))))) *
            ((volume : Measure E3).toSphere.real univ))) z := by
  set κ := convexConst c₀ C M ((1 + d) * R) with hκdef
  have hκ : 0 < κ := div_pos (by linarith) hC
  have hm0 : 0 ≤ m := (norm_nonneg _).trans (hm 0)
  have hB : 0 ≤ B := (norm_nonneg _).trans (hL 0 0 ⟨EuclideanSpace.single 0 1, by simp⟩)
  have hR : 0 ≤ R := (norm_nonneg x₀).trans (hx.le.trans hrR)
  rw [vecCapForm, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le
    ((integrable_indicator_iff isClosed_closedBall.measurableSet).2
      (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne)) (ae_of_all _ fun z => ?_)
  by_cases hz : z ∈ lensCap x₀ d r η
  swap
  · simp only [hF0 z hz, inner_zero_left, integral_zero, mul_zero, norm_zero]
    exact indicator_nonneg (fun _ _ => by positivity) _
  rw [indicator_of_mem (show z ∈ closedBall (0 : E3) r by simpa using hz.1)]
  rcases lt_or_ge (S ^ 2 * h) (2 * κ * capDepth x₀ d r η z) with h1 | h1
  · have h2 : ∀ w : Dir, inner ℝ (F z) (L h z w
        (vecChordTransform g Dg DΦ₂ r₀ R F z (launch g z w))) = 0 := fun w => by
      by_cases hw : L h z w = 0
      · rw [hw, zero_apply, inner_zero_right]
      · rw [vecChordTransform_eq_zero hz (lt_of_le_of_lt (hLs z hz w hw) h1) hI, map_zero,
          inner_zero_right]
    simp only [h2, integral_zero, mul_zero, norm_zero]
    positivity
  · rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have h2 : 2 * capDepth x₀ d r η z / h ≤ S ^ 2 / κ := by
      rw [div_le_div_iff₀ hh hκ]; linarith
    have h3 : ‖∫ w : Dir, inner ℝ (F z) (L h z w
        (vecChordTransform g Dg DΦ₂ r₀ R F z (launch g z w))) ∂(volume : Measure E3).toSphere‖ ≤
        m * (B * (K * ((1 + 2 * √(C / c₀)) * m) * (2 * ((1 + d) * R / √κ)))) *
          (volume : Measure E3).toSphere.real univ := by
      refine norm_integral_le_of_norm_le_const (ae_of_all _ fun w => ?_)
      rw [Real.norm_eq_abs]
      refine (abs_real_inner_le_norm _ _).trans (mul_le_mul (hm z) ?_ (norm_nonneg _) hm0)
      refine ((L h z w).le_opNorm _).trans (mul_le_mul (hL h z w) ?_ (norm_nonneg _) hB)
      exact norm_vecChordTransform_le hc₀ hC hM hd hx hrR hconv hg hK hK0 hm
    calc Real.exp (2 * capDepth x₀ d r η z / h) * ‖∫ w : Dir, inner ℝ (F z) (L h z w
          (vecChordTransform g Dg DΦ₂ r₀ R F z (launch g z w))) ∂(volume : Measure E3).toSphere‖
        ≤ Real.exp (S ^ 2 / κ) * (m * (B * (K * ((1 + 2 * √(C / c₀)) * m) *
          (2 * ((1 + d) * R / √κ)))) * (volume : Measure E3).toSphere.real univ) :=
          mul_le_mul (Real.exp_le_exp.2 h2) h3 (norm_nonneg _) (Real.exp_pos _).le
      _ = _ := by ring

end Layer

/-! ## The two geodesic predicates -/

section Adapter

variable {g : Form3D} {Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {DΦ₂ : Weight} {γ γ' γ'' : ℝ → E3}
  {x₀ z v : E3} {r₀ R r c₀ C M K d η a b : ℝ}

/-- A curve on `[a, b]`, translated by `c`, on `[a - c, b - c]`. -/
lemma hasDerivWithinAt_translate {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α α' : ℝ → F} {c : ℝ} (h : ∀ t ∈ Icc a b, HasDerivWithinAt α (α' t) (Icc a b) t) :
    ∀ t ∈ Icc (a - c) (b - c),
      HasDerivWithinAt (fun t => α (t + c)) (α' (t + c)) (Icc (a - c) (b - c)) t := by
  have hmaps : MapsTo (fun t : ℝ => t + c) (Icc (a - c) (b - c)) (Icc a b) :=
    fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  intro t ht
  have hh : HasDerivWithinAt (fun t : ℝ => t + c) (1 : ℝ) (Icc (a - c) (b - c)) t :=
    HasDerivAt.hasDerivWithinAt ((hasDerivAt_id' t).add_const c)
  have := (h (t + c) (hmaps ht)).hasFDerivWithinAt.comp_hasDerivWithinAt t hh hmaps
  simp only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] at this
  exact this

/-- **Adapter (#1541 to #1579).** A geodesic of #1541 on `[a, b]` (`ShellGeodesicOn`), moved to
the symmetric interval `[-T, T]` with `T = (b - a) / 2`, is a unit geodesic of #1579
(`IsUnitShellGeodesic3D`). The converse is #1541's `ofUnit`. -/
theorem unit_of_shellGeodesicOn (hab : a < b) (h : ShellGeodesicOn g Dg γ γ' γ'' r₀ R a b) :
    IsUnitShellGeodesic3D g Dg (fun t => γ (t + (a + b) / 2)) (fun t => γ' (t + (a + b) / 2))
      (fun t => γ'' (t + (a + b) / 2)) r₀ R ((b - a) / 2) := by
  have e : Icc (-((b - a) / 2)) ((b - a) / 2) = Icc (a - (a + b) / 2) (b - (a + b) / 2) := by
    congr 1 <;> ring
  have hmaps : ∀ t ∈ Icc (-((b - a) / 2)) ((b - a) / 2), t + (a + b) / 2 ∈ Icc a b :=
    fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨by linarith, fun t ht => h.in_shell _ (hmaps t ht), fun t ht => ?_, fun t ht => ?_,
    fun t ht => h.ode _ (hmaps t ht), fun t ht => h.unit _ (hmaps t ht)⟩
  · rw [e] at ht ⊢; exact hasDerivWithinAt_translate h.hasDeriv_γ t ht
  · rw [e] at ht ⊢; exact hasDerivWithinAt_translate h.hasDeriv_γ' t ht

/-- **Launches with small slopes have a transform** (the form is made of true transforms): #1541's
`exists_chord_of_small_slope`, for #1579's unit chords on `[-T, T]`. -/
theorem exists_vecChord_of_small_slope (hr₀ : 0 < r₀) (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M)
    (hK0 : 0 ≤ K) (hd : 0 ≤ d) (hx : ‖x₀‖ = r) (hrR : r ≤ R) (hη : η ≤ r - r₀)
    (hconv : 3 / (2 * c₀) * M * ((1 + d) * R) < 1) (hg : CollarMetricBounds g Dg r₀ R c₀ C M)
    (hK : DerivLipschitz Dg R K) (hz : z ∈ lensCap x₀ d r η) (hzR : ‖z‖ < R)
    (hunit : g z v v = 1)
    (hs : inner ℝ (z + d • x₀) v ^ 2 <
      2 * convexConst c₀ C M ((1 + d) * R) * (r₀ * (r - r₀ - η))) (F : E3 → E3) :
    ∃ I, IsVecChordTransform g Dg DΦ₂ r₀ R F z v I := by
  obtain ⟨_, γ, γ', γ'', a, b, ha, hb, h, h0, h1, h2, h3, -⟩ :=
    exists_chord_of_small_slope hr₀ hc₀ hC hM hK0 hd hx hrR hη hconv hg hK hz hzR hunit hs
      (fun _ => 0)
  set c := (a + b) / 2 with hc
  refine ⟨_, _, _, _, (b - a) / 2, -c, unit_of_shellGeodesicOn (ha.trans hb) h,
    ⟨by linarith, by linarith⟩, ?_, ?_, ?_, ?_, rfl⟩
  · show γ (-c + (a + b) / 2) = z; rw [hc, neg_add_cancel]; exact h0
  · show γ' (-c + (a + b) / 2) = v; rw [hc, neg_add_cancel]; exact h1
  · rw [show -((b - a) / 2) + c = a by ring]; exact h2
  · rw [show (b - a) / 2 + c = b by ring]; exact h3

end Adapter

section Main

variable {g : Form3D} {Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {DΦ₂ : Weight} {x₀ : E3}
  {r₀ R r c₀ C M d η K : ℝ}

/-- `‖e • u‖ = |e|` and `‖fderiv (e • u)‖ = ‖fderiv e‖` for a unit coordinate vector `u`. -/
lemma norm_fderiv_smul_single {e : E3 → ℝ} (he : Differentiable ℝ e) (a : Fin 3) (z : E3) :
    ‖fderiv ℝ (fun y => e y • EuclideanSpace.single a (1 : ℝ)) z‖ = ‖fderiv ℝ e z‖ := by
  rw [fderiv_smul_const (he z), ContinuousLinearMap.norm_smulRight_apply]
  simp

/-- **Carleman reduction for the weighted vector transform** (headline). Under the estimate
`VecLensCapCoercivity`, a bounded measurable vector field `F` that vanishes off the cap and whose
#1579 transform (weight `DΦ₂`, `P_v`) vanishes on the chords of the admissible cone vanishes almost
everywhere above the lower face `D = 0`. -/
theorem vecLensCapInjectivity_of_coercivity (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M)
    (hg : CollarMetricBounds g Dg r₀ R c₀ C M) (hd : 0 ≤ d) (hx : ‖x₀‖ = r) (hrR : r ≤ R)
    (hconv : 3 / (2 * c₀) * M * ((1 + d) * R) < 1)
    (hK : WeightBoundedOnChords g Dg DΦ₂ r₀ R
      ((1 + d) * R / √(convexConst c₀ C M ((1 + d) * R))) K) (hK0 : 0 ≤ K)
    (hco : VecLensCapCoercivity g Dg DΦ₂ r₀ R x₀ d r η) {F : E3 → E3} (hFm : Measurable F)
    {m : ℝ} (hFb : ∀ z, ‖F z‖ ≤ m) (hF0 : ∀ z ∉ lensCap x₀ d r η, F z = 0)
    (hI : VecConeDataVanish g Dg DΦ₂ r₀ R x₀ d r η (convexConst c₀ C M ((1 + d) * R)) F) :
    ∀ᵐ z, 0 < capDepth x₀ d r η z → F z = 0 := by
  obtain ⟨S, B, h₀, c, k, L, hh₀, hc, hL, hLs, hco⟩ := hco
  have hm0 : 0 ≤ m := (norm_nonneg _).trans (hFb 0)
  have hbd := fun h (hh : h ∈ Ioo 0 h₀) =>
    abs_vecCapForm_le hc₀ hC hM hd hx hrR hconv hg hK hK0 hh.1 hL (hLs h hh) hFb hF0 hI
  set Q := ∫ z, (closedBall (0 : E3) r).indicator (fun _ =>
        Real.exp (S ^ 2 / convexConst c₀ C M ((1 + d) * R)) *
          (m * (B * (K * ((1 + 2 * √(C / c₀)) * m) *
            (2 * ((1 + d) * R / √(convexConst c₀ C M ((1 + d) * R)))))) *
            ((volume : Measure E3).toSphere.real univ))) z
  set U : Set E3 := {z | 0 < capDepth x₀ d r η z}
  have hUo : IsOpen U := isOpen_lt continuous_const contDiff_capDepth.continuous
  have hcomp : ∀ a : Fin 3, ∀ᵐ z, z ∈ U → F z a = 0 := by
    intro a
    set Fa : E3 → ℝ := fun z => F z a
    have hFam : Measurable Fa := (EuclideanSpace.proj a).continuous.measurable.comp hFm
    have hFab : ∀ z, |Fa z| ≤ m := fun z => by
      have := PiLp.norm_apply_le (F z) a
      rw [Real.norm_eq_abs] at this
      exact this.trans (hFb z)
    have hFi : Integrable Fa := by
      refine ((integrable_indicator_iff isClosed_closedBall.measurableSet).2
        (integrableOn_const (C := m) (isCompact_closedBall (0 : E3) r).measure_lt_top.ne)).mono'
        hFam.aestronglyMeasurable (ae_of_all _ fun z => ?_)
      by_cases hz : z ∈ lensCap x₀ d r η
      · rw [indicator_of_mem (show z ∈ closedBall (0 : E3) r by simpa using hz.1),
          Real.norm_eq_abs]
        exact hFab z
      · simp only [Fa, hF0 z hz, PiLp.zero_apply, norm_zero]
        exact indicator_nonneg (fun _ _ => hm0) _
    have htest : ∀ ψ : E3 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
        ∫ z, ψ z • Fa z = 0 := by
      intro ψ hψ hψs hψU
      obtain ⟨δ, hδ, hδ'⟩ : ∃ δ, 0 < δ ∧ ∀ z ∈ tsupport ψ, δ ≤ capDepth x₀ d r η z := by
        rcases (tsupport ψ).eq_empty_or_nonempty with h | h
        · exact ⟨1, one_pos, by simp [h]⟩
        · obtain ⟨z, hz, hz'⟩ := hψs.isCompact.exists_isMinOn h
            contDiff_capDepth.continuous.continuousOn
          exact ⟨_, hψU hz, fun y hy => hz' hy⟩
      have h1 := nonpos_of_forall_le_exp (X := (∫ z, ψ z • Fa z) ^ 2) (Q := Q)
        (A₁ := (∫ z, ψ z ^ 2) + 2 * (∫ z, ‖fderiv ℝ ψ z‖ ^ 2))
        (A₂ := 2 * (∫ z, (ψ z * ‖z + d • x₀‖) ^ 2)) k hc hδ hh₀ fun h hh => by
          set e : E3 → ℝ := fun z => Real.exp (-capDepth x₀ d r η z / h) * ψ z with he
          have hes : ContDiff ℝ ∞ e := (contDiff_capDepth.neg.div_const h).exp.mul hψ
          set φ : E3 → E3 := fun z => e z • EuclideanSpace.single a (1 : ℝ) with hφ
          have hφs : ContDiff ℝ ∞ φ := hes.smul contDiff_const
          have hφc : HasCompactSupport φ := hψs.mul_left.smul_right
          have h2 := hco h hh F hFm ⟨m, hFb⟩ hF0 φ hφs hφc
          have hpair : ∀ z, Real.exp (capDepth x₀ d r η z / h) * inner ℝ (F z) (φ z) =
              ψ z • Fa z := fun z => by
            have hs : inner ℝ (F z) (φ z) = F z a * e z := by
              simp only [hφ, inner_smul_right, EuclideanSpace.inner_single_right, one_mul]
              simp [mul_comm]
            have : Real.exp (capDepth x₀ d r η z / h) * Real.exp (-capDepth x₀ d r η z / h) =
                1 := by
              rw [← Real.exp_add, neg_div, add_neg_cancel, Real.exp_zero]
            rw [hs, smul_eq_mul, he]
            linear_combination (F z a * ψ z) * this
          have hG1 : ∀ z, ‖φ z‖ ^ 2 = e z ^ 2 := fun z => by
            simp [hφ, norm_smul]
          have hG2 : ∀ z, ‖fderiv ℝ φ z‖ ^ 2 = ‖fderiv ℝ e z‖ ^ 2 := fun z => by
            rw [norm_fderiv_smul_single (hes.differentiable (by simp))]
          simp only [hpair, hG1, hG2] at h2
          have hN := sobolev_damped_le hψ hψs hh.1 hδ'
          refine h2.trans ((mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hbd h hh))
            ?_).trans (mul_le_mul_of_nonneg_right hN ?_))
          · exact add_nonneg (integral_nonneg fun _ => by positivity)
              (integral_nonneg fun _ => by positivity)
          · exact (abs_nonneg _).trans (hbd h hh)
      exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h1 (sq_nonneg _))
    exact hUo.ae_eq_zero_of_integral_contDiff_smul_eq_zero (f := Fa) (μ := volume)
      (hFi.locallyIntegrable.locallyIntegrableOn U) htest
  filter_upwards [ae_all_iff.2 hcomp] with z hz hzU
  ext a
  simpa using hz a hzU

end Main

/-! ## The glue: per-cap estimates give `CollarGradInjectivity` -/

section Glue

variable {g : Form3D} {Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {DΦ₂ : Weight}
  {r₀ r₁ R c₀ C M K : ℝ}

lemma collarMetricBounds_mono (hg : CollarMetricBounds g Dg r₀ R c₀ C M) (h : r₀ ≤ r₁) :
    CollarMetricBounds g Dg r₁ R c₀ C M :=
  ⟨hg.symm, hg.cont, hg.deriv, fun x hx => hg.lower x ⟨h.trans hx.1, hx.2⟩,
    fun x hx => hg.upper x ⟨h.trans hx.1, hx.2⟩, fun x hx => hg.deriv_bd x ⟨h.trans hx.1, hx.2⟩⟩

lemma isUnitShellGeodesic3D_mono {γ γ' γ'' : ℝ → E3} {T : ℝ}
    (hγ : IsUnitShellGeodesic3D g Dg γ γ' γ'' r₁ R T) (h : r₀ ≤ r₁) :
    IsUnitShellGeodesic3D g Dg γ γ' γ'' r₀ R T :=
  ⟨hγ.hτ, fun t ht => ⟨h.trans (hγ.in_shell t ht).1, (hγ.in_shell t ht).2⟩, hγ.hasDeriv_γ,
    hγ.hasDeriv_γ', hγ.ode, hγ.unit⟩

lemma weightBoundedOnChords_mono {T₀ : ℝ} (hK : WeightBoundedOnChords g Dg DΦ₂ r₀ R T₀ K)
    (h : r₀ ≤ r₁) :
    WeightBoundedOnChords g Dg DΦ₂ r₁ R T₀ K :=
  fun γ γ' γ'' T hγ => hK γ γ' γ'' T (isUnitShellGeodesic3D_mono hγ h)

/-- A `C¹` function that vanishes outside `‖z‖ < r_c` has zero derivative there, also on
`S_{r_c}`. -/
theorem fderiv_eq_zero_of_le_norm {f : E3 → ℝ} {r_c : ℝ} (hr : 0 < r_c) (hf : ContDiff ℝ 1 f)
    (hf0 : ∀ z, r_c ≤ ‖z‖ → f z = 0) {x : E3} (hx : r_c ≤ ‖x‖) : fderiv ℝ f x = 0 := by
  have hout : ∀ y : E3, r_c < ‖y‖ → fderiv ℝ f y = 0 := fun y hy => by
    have hU : {z : E3 | r_c < ‖z‖} ∈ 𝓝 y := (isOpen_lt continuous_const continuous_norm).mem_nhds hy
    have : f =ᶠ[𝓝 y] fun _ => 0 := Filter.mem_of_superset hU fun z hz => hf0 z (le_of_lt hz)
    rw [this.fderiv_eq, fderiv_const_apply]
  rcases hx.lt_or_eq with hx | hx
  · exact hout x hx
  have hc : Tendsto (fun t : ℝ => t • x) (𝓝[>] 1) (𝓝 x) := by
    have h0 : Continuous fun t : ℝ => t • x := continuous_id.smul continuous_const
    have := (h0.tendsto (1 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi (1 : ℝ)))
    simpa using this
  have h1 := ((hf.continuous_fderiv one_ne_zero).tendsto x).comp hc
  have h2 : (fderiv ℝ f ∘ fun t : ℝ => t • x) =ᶠ[𝓝[>] 1] fun _ => 0 :=
    eventually_mem_nhdsWithin.mono fun t (ht : 1 < t) => by
      refine hout _ ?_
      rw [norm_smul, Real.norm_of_nonneg (by linarith), ← hx]
      nlinarith
  exact tendsto_nhds_unique h1 (tendsto_const_nhds.congr' h2.symm)

/-- The `g`-gradient of such a function vanishes on the shell outside `‖z‖ < r_c`. -/
theorem grad_eq_zero_of_le_norm (hc₀ : 0 < c₀) (hg : CollarMetricBounds g Dg r₀ R c₀ C M)
    {f : E3 → ℝ} {w : E3 → E3} {r_c : ℝ} (hr : 0 < r_c) (hf : ContDiff ℝ 1 f)
    (hf0 : ∀ z, r_c ≤ ‖z‖ → f z = 0)
    (hw : ∀ x ∈ outerShell3D r₀ R, ∀ u, g x (w x) u = fderiv ℝ f x u) {x : E3}
    (hxs : x ∈ outerShell3D r₀ R) (hx : r_c ≤ ‖x‖) : w x = 0 :=
  metric_eq_zero_of_forall hg hc₀ hxs fun u => by
    rw [hw x hxs u, fderiv_eq_zero_of_le_norm hr hf hf0 hx, zero_apply]

/-- A covector is bounded by its values on the coordinate vectors. -/
theorem abs_apply_le_sum (φ : E3 →L[ℝ] ℝ) (e : E3) :
    |φ e| ≤ (∑ i, |φ (EuclideanSpace.single i 1)|) * ‖e‖ := by
  have he : e = ∑ i, e i • (EuclideanSpace.single i (1 : ℝ) : E3) := by
    ext k; simp [Pi.single_apply]
  conv_lhs => rw [he]
  rw [map_sum, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [map_smul, smul_eq_mul, abs_mul, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have := PiLp.norm_apply_le e i
  rwa [Real.norm_eq_abs] at this

/-- The `g`-gradient moves no faster than `∇f` and `g`: for `x, y` in the shell,
`c₀ ‖w x - w y‖ ≤ ‖Df x - Df y‖ + Σᵢ |g x (w y) eᵢ - g y (w y) eᵢ|`. -/
theorem grad_sub_le (hg : CollarMetricBounds g Dg r₀ R c₀ C M) {f : E3 → ℝ}
    {w : E3 → E3} (hw : ∀ x ∈ outerShell3D r₀ R, ∀ u, g x (w x) u = fderiv ℝ f x u) {x y : E3}
    (hx : x ∈ outerShell3D r₀ R) (hy : y ∈ outerShell3D r₀ R) :
    c₀ * ‖w x - w y‖ ≤ ‖fderiv ℝ f x - fderiv ℝ f y‖ +
      ∑ i, |g x (w y) (EuclideanSpace.single i 1) - g y (w y) (EuclideanSpace.single i 1)| := by
  set e := w x - w y
  have h1 := hg.lower x hx e
  have h2 : g x e e = (fderiv ℝ f x - fderiv ℝ f y) e - (g x (w y) - g y (w y)) e := by
    simp only [e, map_sub, sub_apply, hw x hx, hw y hy]
    ring
  have h3 : |(fderiv ℝ f x - fderiv ℝ f y) e| ≤ ‖fderiv ℝ f x - fderiv ℝ f y‖ * ‖e‖ := by
    rw [← Real.norm_eq_abs]; exact (fderiv ℝ f x - fderiv ℝ f y).le_opNorm e
  have h4 := abs_apply_le_sum (g x (w y) - g y (w y)) e
  rw [h2] at h1
  simp only [sub_apply] at h1 h3 h4
  set A := ‖fderiv ℝ f x - fderiv ℝ f y‖
  set B := ∑ i, |g x (w y) (EuclideanSpace.single i 1) - g y (w y) (EuclideanSpace.single i 1)|
  have h5 : c₀ * ‖e‖ ^ 2 ≤ A * ‖e‖ + B * ‖e‖ := by
    linarith [le_abs_self (fderiv ℝ f x e - fderiv ℝ f y e), neg_abs_le (g x (w y) e - g y (w y) e)]
  rcases (norm_nonneg e).eq_or_lt with h6 | h6
  · rw [← h6, mul_zero]; positivity
  · refine le_of_mul_le_mul_right ?_ h6
    calc c₀ * ‖e‖ * ‖e‖ = c₀ * ‖e‖ ^ 2 := by ring
      _ ≤ A * ‖e‖ + B * ‖e‖ := h5
      _ = (A + B) * ‖e‖ := by ring

/-- **The `g`-gradient of a `C¹` function is continuous on the shell.** -/
theorem continuousOn_grad (hc₀ : 0 < c₀) (hg : CollarMetricBounds g Dg r₀ R c₀ C M)
    {f : E3 → ℝ} {w : E3 → E3} (hf : ContDiff ℝ 1 f)
    (hw : ∀ x ∈ outerShell3D r₀ R, ∀ u, g x (w x) u = fderiv ℝ f x u) :
    ContinuousOn w (outerShell3D r₀ R) := by
  intro y hy
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have hD : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  have h1 : Tendsto (fun x => ‖fderiv ℝ f x - fderiv ℝ f y‖) (𝓝[outerShell3D r₀ R] y) (𝓝 0) := by
    have := (hD.tendsto y).sub_const (fderiv ℝ f y)
    rw [sub_self] at this
    simpa using this.norm.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun x => ∑ i, |g x (w y) (EuclideanSpace.single i 1) -
      g y (w y) (EuclideanSpace.single i 1)|) (𝓝[outerShell3D r₀ R] y) (𝓝 0) := by
    have : ∀ i : Fin 3, Tendsto (fun x => |g x (w y) (EuclideanSpace.single i 1) -
        g y (w y) (EuclideanSpace.single i 1)|) (𝓝[outerShell3D r₀ R] y) (𝓝 0) := fun i => by
      have hc := ((hg.deriv y (shell_subset_ball hy) (w y) (EuclideanSpace.single i 1)
        ).continuousWithinAt.mono fun z hz => shell_subset_ball (r₀ := r₀) hz).tendsto
      have := (hc.sub_const (g y (w y) (EuclideanSpace.single i 1))).abs
      simpa using this
    simpa using tendsto_finsetSum Finset.univ fun i _ => this i
  have h3 := (h1.add h2).div_const c₀
  rw [add_zero, zero_div] at h3
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h3
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [le_div_iff₀ hc₀, mul_comm]
  exact grad_sub_le hg hw hx hy

/-- The centre of a cap has positive depth. -/
theorem capDepth_self_pos {p : E3} {d r η : ℝ} (hd : 0 ≤ d) (hp : ‖p‖ = r) (hη : 0 < η)
    (hηr : η < r) : 0 < capDepth p d r η p := by
  have h1 : ‖p + d • p‖ = (1 + d) * r := by
    rw [show p + d • p = (1 + d) • p by rw [add_smul, one_smul], norm_smul,
      Real.norm_of_nonneg (by linarith), hp]
  rw [capDepth, h1]
  have : 0 < η * (2 * (1 + d) * r - η) := mul_pos hη (by nlinarith)
  nlinarith

/-- **The weight is bounded on chords of bounded length.** If `DΦ₂` is jointly continuous for
times `τ ≥ 0`, it is bounded on the compact set of (shell point, `g`-unit vector, time in
`[0, 2 T₀]`), so along every unit chord of half-time at most `T₀`. -/
theorem weightBoundedOnChords_of_continuousOn (hc₀ : 0 < c₀)
    (hg : CollarMetricBounds g Dg r₀ R c₀ C M)
    (hD : ContinuousOn (fun q : (E3 × E3) × ℝ => DΦ₂ q.1 q.2) (univ ×ˢ Ici 0)) (T₀ : ℝ) :
    ∃ K, 0 ≤ K ∧ WeightBoundedOnChords g Dg DΦ₂ r₀ R T₀ K := by
  have hsc : IsCompact (outerShell3D r₀ R) :=
    (isCompact_closedBall (0 : E3) R).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)) fun z hz => by simpa using hz.2
  have hS : IsCompact ((outerShell3D r₀ R ×ˢ closedBall (0 : E3) √(1 / c₀)) ×ˢ
      Icc (0 : ℝ) (2 * T₀)) :=
    (hsc.prod (isCompact_closedBall _ _)).prod isCompact_Icc
  obtain ⟨K, hK⟩ := hS.exists_bound_of_continuousOn
    (hD.mono fun q hq => ⟨mem_univ _, hq.2.1⟩)
  refine ⟨max K 0, le_max_right _ _, fun γ γ' γ'' T hγ hT s hs => ?_⟩
  have ht : s - T ∈ Icc (-T) T := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hx := hγ.in_shell _ ht
  have hv : ‖γ' (s - T)‖ ≤ √(1 / c₀) :=
    Real.le_sqrt_of_sq_le (norm_sq_le_of_unit hc₀ hg hx (hγ.unit _ ht))
  refine (hK ((γ (s - T), γ' (s - T)), 2 * T - s)
    ⟨⟨hx, by simpa using hv⟩, by linarith [hs.2], by linarith [hs.1]⟩).trans (le_max_left _ _)

/-- #1579's flow package bounds its weight on chords of bounded length. -/
theorem weightBoundedOnChords_of_flow {g₂ : Form3D} {Dg₂ : E3 → E3 → E3 → E3 →L[ℝ] ℝ}
    (Fl : ConformalChordFlow g g₂ Dg Dg₂ r₀ R) (hc₀ : 0 < c₀)
    (hg : CollarMetricBounds g Dg r₀ R c₀ C M) (T₀ : ℝ) :
    ∃ K, 0 ≤ K ∧ WeightBoundedOnChords g Dg Fl.DΦ₂ r₀ R T₀ K :=
  weightBoundedOnChords_of_continuousOn hc₀ hg Fl.cont_D T₀

/-- **One cap.** Under the estimate on a cap at `p ∈ S_{r_c}` of depth `η`, posed on the shell
`‖x‖ ≥ r_c - 2η`, the `g`-gradient of a `C¹` function vanishing outside `‖z‖ < r_c`, with zero
transform on the chords that stay above `r_c - 2η`, vanishes on the part of the cap of positive
depth.

The estimate's inner radius is `r_c - 2η`, strictly below the bottom `r_c - η` of the cap. At inner
radius `r_c - η` the hypothesis cannot hold: launches near the tip of the cap dip below `r_c - η`,
their transform is `0`, and the flat instance `lensCapCoercivity_euclid` needs `r₀ < r - η`
strictly. -/
theorem grad_eq_zero_of_vecLensCapCoercivity (hr₀ : 0 ≤ r₀) (hc₀ : 0 < c₀) (hC : 0 < C)
    (hM : 0 ≤ M) (hg : CollarMetricBounds g Dg r₀ R c₀ C M) {r_c d η : ℝ} {p : E3}
    (hK : WeightBoundedOnChords g Dg DΦ₂ r₀ R
      ((1 + d) * R / √(convexConst c₀ C M ((1 + d) * R))) K) (hK0 : 0 ≤ K)
    (hrR : r_c ≤ R) (hd : 0 ≤ d) (hη0 : 0 < η) (hη : 2 * η ≤ r_c - r₀)
    (hconv : 3 / (2 * c₀) * M * ((1 + d) * R) < 1) (hp : ‖p‖ = r_c)
    (hco : VecLensCapCoercivity g Dg DΦ₂ (r_c - 2 * η) R p d r_c η) {f : E3 → ℝ} {w : E3 → E3}
    (hf : ContDiff ℝ 1 f) (hf0 : ∀ z, r_c ≤ ‖z‖ → f z = 0)
    (hw : ∀ x ∈ outerShell3D r₀ R, ∀ u, g x (w x) u = fderiv ℝ f x u)
    (hdata : ∀ (γ γ' γ'' : ℝ → E3) (T : ℝ), IsUnitShellGeodesic3D g Dg γ γ' γ'' r₀ R T →
      ‖γ (-T)‖ = R → ‖γ T‖ = R → (∀ t ∈ Icc (-T) T, r_c - 2 * η ≤ ‖γ t‖) →
      chordTransform g DΦ₂ w γ γ' T = 0) :
    ∀ z, 0 < capDepth p d r_c η z → ‖z‖ ≤ r_c → w z = 0 := by
  have hr : 0 < r_c := by linarith
  have hr₁ : r₀ ≤ r_c - 2 * η := by linarith
  have hg1 := collarMetricBounds_mono hg hr₁
  have hK1 := weightBoundedOnChords_mono hK hr₁
  have hη' : η ≤ (1 + d) * r_c := by nlinarith [mul_nonneg hd hr.le]
  have hsub0 : lensCap p d r_c η ⊆ outerShell3D r₀ R :=
    lensCap_subset_shell hd hp hrR (by linarith)
  have hwc := continuousOn_grad hc₀ hg hf hw
  have hwz : ∀ x ∈ outerShell3D r₀ R, r_c ≤ ‖x‖ → w x = 0 := fun x hx hx' =>
    grad_eq_zero_of_le_norm hc₀ hg hr hf hf0 hw hx hx'
  have hzsh : ∀ z, 0 < capDepth p d r_c η z → ‖z‖ ≤ r_c → z ∈ outerShell3D r₀ R :=
    fun z hz hzr => ⟨by linarith [norm_gt_of_capDepth_pos hd hp hz], hzr.trans hrR⟩
  set F := (lensCap p d r_c η).indicator w with hF
  -- `F` is bounded and measurable
  have hsc : IsCompact (outerShell3D r₀ R) :=
    (isCompact_closedBall (0 : E3) R).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)) fun z hz => by simpa using hz.2
  obtain ⟨m, hm⟩ := hsc.exists_bound_of_continuousOn hwc
  have hFb : ∀ z, ‖F z‖ ≤ max m 0 := fun z => by
    by_cases hz : z ∈ lensCap p d r_c η
    · rw [hF, indicator_of_mem hz]; exact (hm z (hsub0 hz)).trans (le_max_left _ _)
    · rw [hF, indicator_of_notMem hz, norm_zero]; exact le_max_right _ _
  have hFm : Measurable F := by
    classical
    rw [hF, ← piecewise_eq_indicator]
    exact (hwc.mono hsub0).measurable_piecewise continuousOn_const measurableSet_lensCap
  have hF0 : ∀ z ∉ lensCap p d r_c η, F z = 0 := fun z hz => indicator_of_notMem hz w
  -- the data of `F`
  have hI : VecConeDataVanish g Dg DΦ₂ (r_c - 2 * η) R p d r_c η
      (convexConst c₀ C M ((1 + d) * R)) F := by
    intro γ γ' γ'' T s hγ hγa hγb hs _ hcone
    have hT := hγ.hτ
    have hcongr : chordTransform g DΦ₂ F γ γ' T = chordTransform g DΦ₂ w γ γ' T := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le (by linarith)] at ht
      have hu : t - T ∈ Icc (-T) T := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hFw : F (γ (t - T)) = w (γ (t - T)) := by
        rcases le_or_gt ‖γ (t - T)‖ r_c with h1 | h1
        · exact indicator_of_mem (mem_lensCap_of_cone hc₀ hC hM hd hp hrR hη' hconv hg1
            (ofUnit hγ) hs hcone hu h1) w
        · have h2 : γ (t - T) ∉ lensCap p d r_c η := fun h2 => absurd h2.1 (not_le.2 h1)
          have h3 : γ (t - T) ∈ outerShell3D r₀ R :=
            ⟨hr₁.trans (hγ.in_shell _ hu).1, (hγ.in_shell _ hu).2⟩
          rw [hF, indicator_of_notMem h2, hwz _ h3 h1.le]
      simp only [hFw]
    rw [hcongr]
    exact hdata γ γ' γ'' T (isUnitShellGeodesic3D_mono hγ hr₁) hγa hγb
      fun t ht => (hγ.in_shell t ht).1
  have hae := vecLensCapInjectivity_of_coercivity hc₀ hC hM hg1 hd hp hrR hconv hK1 hK0 hco hFm
    hFb hF0 hI
  intro z hz hzr
  rcases hzr.lt_or_eq with hzr | hzr
  swap
  · exact hwz z (hzsh z hz hzr.le) hzr.ge
  -- inside the ball: `F = w` on an open set where `F = 0` a.e., and `w` is continuous there
  set V : Set E3 := {y | 0 < capDepth p d r_c η y} ∩ ball 0 r_c
  have hVo : IsOpen V :=
    (isOpen_lt continuous_const contDiff_capDepth.continuous).inter isOpen_ball
  have hVcap : ∀ y ∈ V, y ∈ lensCap p d r_c η := fun y hy =>
    (mem_lensCap_iff hη').2 ⟨(mem_ball_zero_iff.1 hy.2).le, hy.1⟩
  have hNo : IsOpen (V ∩ w ⁻¹' {0}ᶜ) :=
    (hwc.mono fun y hy => hsub0 (hVcap y hy)).isOpen_inter_preimage hVo isOpen_compl_singleton
  have hN : volume (V ∩ w ⁻¹' {0}ᶜ) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hae] with y hy hyN
    have h1 := hy hyN.1.1
    rw [hF, indicator_of_mem (hVcap y hyN.1)] at h1
    exact hyN.2 h1
  have hE := (hNo.measure_eq_zero_iff volume).1 hN
  by_contra hw0
  have : z ∈ V ∩ w ⁻¹' {0}ᶜ := ⟨⟨hz, mem_ball_zero_iff.2 hzr⟩, hw0⟩
  rw [hE] at this
  exact this

/-- **`CollarGradInjectivity` from estimates on caps** (headline of the glue). If at every point
`p` of every level `S_{r_c}`, `r_c ∈ (r₀, R]`, some cap of depth `η` with `2η ≤ r_c - r₀`
satisfies the weighted vector estimate `VecLensCapCoercivity` on the shell `‖x‖ ≥ r_c - 2η` (with
`DΦ₂` and `P_v` in its data; the inner radius sits strictly below the cap), and the weight
`DΦ₂` is bounded along the chords, then #1579's named hypothesis `CollarGradInjectivity` holds. The
cover of each level by caps is #1590's compactness argument; no depth uniform in `p` is needed. -/
theorem collarGradInjectivity_of_vecLensCapCoercivity (hr₀ : 0 < r₀) (hc₀ : 0 < c₀) (hC : 0 < C)
    (hM : 0 ≤ M) (hg : CollarMetricBounds g Dg r₀ R c₀ C M)
    (hK : ∀ T₀, ∃ K, 0 ≤ K ∧ WeightBoundedOnChords g Dg DΦ₂ r₀ R T₀ K)
    (hcap : ∀ r_c ∈ Ioc r₀ R, ∀ p : E3, ‖p‖ = r_c → ∃ d η : ℝ, 0 ≤ d ∧ 0 < η ∧ 2 * η ≤ r_c - r₀ ∧
      3 / (2 * c₀) * M * ((1 + d) * R) < 1 ∧
      VecLensCapCoercivity g Dg DΦ₂ (r_c - 2 * η) R p d r_c η) :
    CollarGradInjectivity g Dg DΦ₂ r₀ R := by
  intro r_c hr
  have hr0 : 0 < r_c := hr₀.trans hr.1
  have hcap' : ∀ p ∈ sphere (0 : E3) r_c, ∃ d η : ℝ, 0 ≤ d ∧ 0 < η ∧ 2 * η ≤ r_c - r₀ ∧
      3 / (2 * c₀) * M * ((1 + d) * R) < 1 ∧
      VecLensCapCoercivity g Dg DΦ₂ (r_c - 2 * η) R p d r_c η := fun p hp =>
    hcap r_c hr p (by simpa using hp)
  choose! d η hd hη0 hη hconv hco using hcap'
  obtain ⟨t, htS, δ', hδ', -, hcov⟩ := LensCoverCollarInjectivity3D.exists_shell_subset_of_cover hr0
    (fun p => {z | 0 < capDepth p (d p) r_c (η p) z}) fun p hp =>
      ⟨isOpen_lt continuous_const contDiff_capDepth.continuous,
        capDepth_self_pos (hd p hp) (by simpa using hp) (hη0 p hp) (by linarith [hη p hp])⟩
  have hsum : 0 ≤ ∑ p ∈ t, 2 * η p :=
    Finset.sum_nonneg fun p hp => by linarith [hη0 p (htS p hp)]
  refine ⟨δ' + ∑ p ∈ t, 2 * η p, by linarith, δ', ⟨hδ', by linarith⟩,
    fun f w hf hf0 hw hdata x hx hx1 hx2 => ?_⟩
  obtain ⟨p, hpt, hxp⟩ := hcov x (by linarith) hx2
  have hpS := htS p hpt
  have hle : 2 * η p ≤ δ' + ∑ q ∈ t, 2 * η q := by
    have := Finset.single_le_sum (f := fun q => 2 * η q)
      (fun q hq => by linarith [hη0 q (htS q hq)]) hpt
    linarith
  obtain ⟨K, hK0, hKp⟩ := hK ((1 + d p) * R / √(convexConst c₀ C M ((1 + d p) * R)))
  refine grad_eq_zero_of_vecLensCapCoercivity hr₀.le hc₀ hC hM hg hKp hK0 hr.2 (hd p hpS)
    (hη0 p hpS) (hη p hpS) (hconv p hpS) (by simpa using hpS) (hco p hpS) hf hf0 hw
    (fun γ γ' γ'' T hγ ha hb hin => hdata γ γ' γ'' T hγ ha hb fun s hs => ?_) x hxp hx2
  linarith [hin s hs]

/-- **`CollarGradInjectivity` from estimates on caps, for #1579's flow.** The weight bound is
discharged from the continuity of the flow package's `DΦ₂`. -/
theorem collarGradInjectivity_of_vecLensCapCoercivity_flow {g₂ : Form3D}
    {Dg₂ : E3 → E3 → E3 → E3 →L[ℝ] ℝ} (Fl : ConformalChordFlow g g₂ Dg Dg₂ r₀ R) (hr₀ : 0 < r₀)
    (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M) (hg : CollarMetricBounds g Dg r₀ R c₀ C M)
    (hcap : ∀ r_c ∈ Ioc r₀ R, ∀ p : E3, ‖p‖ = r_c → ∃ d η : ℝ, 0 ≤ d ∧ 0 < η ∧ 2 * η ≤ r_c - r₀ ∧
      3 / (2 * c₀) * M * ((1 + d) * R) < 1 ∧
      VecLensCapCoercivity g Dg Fl.DΦ₂ (r_c - 2 * η) R p d r_c η) :
    CollarGradInjectivity g Dg Fl.DΦ₂ r₀ R :=
  collarGradInjectivity_of_vecLensCapCoercivity hr₀ hc₀ hC hM hg
    (weightBoundedOnChords_of_flow Fl hc₀ hg) hcap

end Glue

end MathlibExt.Analysis.Scattering.VecLensCapCarlemanInjectivity3D
