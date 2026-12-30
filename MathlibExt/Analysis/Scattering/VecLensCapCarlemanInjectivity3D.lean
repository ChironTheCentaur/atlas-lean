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

DOCSTRING PENDING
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

/-- A bound on the weight along every unit chord of the shell. -/
def WeightBoundedOnChords (g : Form3D) (Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ) (DΦ₂ : Weight)
    (r₀ R K : ℝ) : Prop :=
  ∀ (γ γ' γ'' : ℝ → E3) (T : ℝ), IsUnitShellGeodesic3D g Dg γ γ' γ'' r₀ R T →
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
    (hg : CollarMetricBounds g Dg r₀ R c₀ C M) (hK : WeightBoundedOnChords g Dg DΦ₂ r₀ R K)
    {m : ℝ} (hF : ∀ z, ‖F z‖ ≤ m) {γ γ' γ'' : ℝ → E3} {T : ℝ}
    (hγ : IsUnitShellGeodesic3D g Dg γ γ' γ'' r₀ R T) :
    ‖chordTransform g DΦ₂ F γ γ' T‖ ≤ K * ((1 + 2 * √(C / c₀)) * m) * (2 * T) := by
  have hT := hγ.hτ
  rw [chordTransform]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_).trans
    (le_of_eq (by rw [sub_zero, abs_of_pos (by linarith)]))
  rw [uIoc_of_le (by linarith)] at hs
  have hs' : s ∈ Icc (0 : ℝ) (2 * T) := Ioc_subset_Icc_self hs
  have ht : s - T ∈ Icc (-T) T := ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
  have hD := hK γ γ' γ'' T hγ s hs'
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
    (hg : CollarMetricBounds g Dg r₀ R c₀ C M) (hK : WeightBoundedOnChords g Dg DΦ₂ r₀ R K)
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
    refine (norm_chordTransform_le hc₀ hC.le hg hK hF hγ).trans ?_
    have hL := chord_length_le hc₀ hC hM hd hx hrR hconv hg (ofUnit hγ) (by linarith [hγ.hτ])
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
    (hg : CollarMetricBounds g Dg r₀ R c₀ C M) (hK : WeightBoundedOnChords g Dg DΦ₂ r₀ R K)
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
    (hK : WeightBoundedOnChords g Dg DΦ₂ r₀ R K) (hK0 : 0 ≤ K)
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

end MathlibExt.Analysis.Scattering.VecLensCapCarlemanInjectivity3D
