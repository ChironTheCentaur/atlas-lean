/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UVLensCapArtificialBoundary3D
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Injectivity on a lens cap from one coercivity estimate (BR-11e, first rung)

`UVLensCapArtificialBoundary3D` reduces the injectivity of the geodesic X-ray transform on the outer
shell `r₀ ≤ ‖z‖ ≤ R` to `LensCapInjectivity`: a function on ONE lens cap with vanishing integrals
along the chords of an admissible cone is zero. That cone closes at the artificial lower face
`D = 0` (`D = capDepth` is the depth above it). This file replaces that property by one estimate
with a small parameter `h`, in which nothing has to be uniform down to `D = 0`.

## The argument

Let `F` be the function truncated to the cap and `u = e^{D/h} F`. Use the launches whose slope
`⟪z + d x₀, v⟫` is at most `S √h` in absolute value, for a fixed `S`.

* A launch at `z` with such a slope is in the admissible cone unless `D(z) ≤ S² h / (2 κ)`. So the
  normal operator applied to `u` vanishes above a layer of thickness `O(h)`. In that layer the
  weight `e^{D/h}` is bounded. Hence the form `⟨A_h u, u⟩` is `O(1)` as `h → 0`
  (`abs_capForm_le`).
* `LensCapCoercivity`, THE HYPOTHESIS, says that `⟨A_h u, u⟩ ≥ c h^k ‖u‖²` in the norm dual to `H¹`.
* For `ψ` supported in `D ≥ δ > 0` this gives `|∫ F ψ|² ≤ C h^{-k-2} e^{-2 δ / h}`, which tends to
  `0`. So `F = 0` for `D > 0`.

## Main results

* `chordIntegral_eq`: the integral over the chord through a launch does not depend on choices.
* `exists_chord_of_small_slope`: in a cap with `η < r - r₀`, launches with small slopes are on
  chords, also near the lower face. So for small `h` the operator is made of true ray integrals.
* `abs_capForm_le`, `sobolev_damped_le`: the two bounds of the argument.
* `lensCapInjectivity_of_coercivity`: `LensCapCoercivity` implies `LensCapInjectivity`.
* `shell_xray_injective_of_coercivity`: one such cap at every point gives injectivity of the X-ray
  transform of the shell on continuous functions.

## What is not proved

`LensCapCoercivity` is NOT proved in this file. For the Euclidean metric it is proved later, in
`FlatCapCoercivity3D` (`lensCapCoercivity_euclid`). For a curved metric it is where the analysis
is: comparison of the curved operator with a frozen model, on boxes of size `h` in depth and `√h`
along the level sets of `D`, for a smooth enough metric and a thin cap with
`η < r - r₀`. It is suggested by Vasy's Theorem 1.1 (no artificial boundary), whose operator has the
same weight and slopes, but it does not follow from that theorem. His theorems say that `A_h` has a
left inverse. The lower bound on the FORM needs more: the real part of the principal symbol must be
positive, and then an inequality of Gårding type. Using the weight `e^{D/h}` in a region that has an
artificial boundary, with the `O(1)` layer and the limit `h → 0`, is the route of this file and not
that of his Theorem 1.2.

A proof must also choose `W_h` so that the integrand of `capForm` is measurable, because otherwise
its integral is `0` in Lean and the estimate fails.

Frozen models with a compact slope cut-off are developed separately (BR-9b). Their slope is at the
scale `√h` used here, but it is the slope of the straightened chord, while `W_h` sees the slope at
the launch point. The two differ by a multiple of the time along the chord. This
does not matter for the exact Gaussian weight, but it does for a compact cut-off. That step and the
comparison with the curved operator are not done.

The conclusion is injectivity on continuous functions only. There is no stability estimate, and no
statement on boundary rigidity.

## References

No mathematical novelty is claimed.

* A. Vasy, *A semiclassical approach to geometric X-ray transforms in the presence of convexity*,
  arXiv:2012.14307, Section 3: the exponential weight `e^{x/h}`, the slope cut-off at scale `√h`
  and the operator `A_h`. In his theorem with an artificial boundary (Theorem 1.2) the weight is
  `e^{1/(x h)}` instead and scattering operators are used at that boundary.
* G. Uhlmann, A. Vasy, *The inverse problem for the local geodesic ray transform*,
  Invent. Math. 205 (2016), 83–120 (arXiv:1210.2084): lens caps and artificial boundary.
* Letting the parameter tend to `0` (or `∞`) against a cut-off is the usual end of a Carleman
  estimate argument.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D hiding E3
open MathlibExt.Analysis.Scattering.CurvedGrazingGeodesicExistencePicard3D
open MathlibExt.Analysis.Scattering.OuterShellLocalToGlobalLayerPeeling3D
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.UVLensCapArtificialBoundary3D

noncomputable section

namespace MathlibExt.Analysis.Scattering.LensCapCarlemanInjectivity3D

/-- Launch directions, as points of the Euclidean unit sphere. -/
abbrev Dir : Type := Metric.sphere (0 : E3) 1

/-! ## Ray integrals over the chord through a launch -/

/-- `I` is the integral of `F` over a chord of the shell that passes `z` with velocity `v` at
time `0` and has both endpoints on `S_R`. -/
def IsChordIntegral (g : Form3D) (Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ) (r₀ R : ℝ) (F : E3 → ℝ)
    (z v : E3) (I : ℝ) : Prop :=
  ∃ (γ γ' γ'' : ℝ → E3) (a b : ℝ), a < 0 ∧ 0 < b ∧ ShellGeodesicOn g Dg γ γ' γ'' r₀ R a b ∧
    γ 0 = z ∧ γ' 0 = v ∧ ‖γ a‖ = R ∧ ‖γ b‖ = R ∧ I = ∫ t in a..b, F (γ t)

open Classical in
/-- The integral of `F` over the chord launched at `z` with velocity `v`, and `0` if there is no
such chord. By `chordIntegral_eq` it does not depend on any choice. -/
def chordIntegral (g : Form3D) (Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ) (r₀ R : ℝ) (F : E3 → ℝ)
    (z v : E3) : ℝ :=
  if h : ∃ I, IsChordIntegral g Dg r₀ R F z v I then h.choose else 0

/-- The unit-speed launch velocity in direction `w`. -/
def launch (g : Form3D) (z w : E3) : E3 := (√(g z w w))⁻¹ • w

/-! ## The weighted normal form and the hypothesis -/

/-- The quadratic form `⟨A_h u, u⟩` of the cap, written with `F = e^{-D/h} u`:
`∫ e^{2 D(z)/h} F(z) ∫ W_h(z, w) (∫ F along the chord launched at z in direction w) dw dz`. -/
def capForm (g : Form3D) (Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ) (r₀ R : ℝ) (x₀ : E3) (d r η : ℝ)
    (W : ℝ → E3 → Dir → ℝ) (h : ℝ) (F : E3 → ℝ) : ℝ :=
  ∫ z, Real.exp (2 * capDepth x₀ d r η z / h) * F z *
    ∫ w : Dir, W h z w * chordIntegral g Dg r₀ R F z (launch g z w) ∂(volume : Measure E3).toSphere

/-- **The hypothesis: coercivity of the weighted normal form on one cap.** There are launch weights
`W_h`, bounded uniformly in `h` and supported on the slopes `⟪z + d x₀, v⟫² ≤ S² h`, such that for
all small `h` and all bounded measurable `F` supported in the cap, with `u = e^{D/h} F`,
`c h^k (∫ u φ)² ≤ ‖φ‖²_{H¹} ⟨A_h u, u⟩` for every test function `φ`.
In other words `⟨A_h u, u⟩ ≥ c h^k ‖u‖²` in the norm dual to `H¹`. This is weaker than the bound
in `H^{-1/2}` that the order `-1` of `A_h` suggests, and any power of `h` may be lost.

It is not proved here for any nonempty cap. The integrals run over chords with both endpoints on
`S_R`; where a launch has no such chord, `chordIntegral` is `0`. For `η < r - r₀` and small `h` this
does not happen (`exists_chord_of_small_slope`), so the form is then made of true ray integrals.
For `η = r - r₀` some of these zeros are a convention and not data. -/
def LensCapCoercivity (g : Form3D) (Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ) (r₀ R : ℝ) (x₀ : E3)
    (d r η : ℝ) : Prop :=
  ∃ (S B h₀ c : ℝ) (k : ℕ) (W : ℝ → E3 → Dir → ℝ), 0 < h₀ ∧ 0 < c ∧
    (∀ h z w, |W h z w| ≤ B) ∧
    (∀ h ∈ Ioo 0 h₀, ∀ z ∈ lensCap x₀ d r η, ∀ w, W h z w ≠ 0 →
      inner ℝ (z + d • x₀) (launch g z w) ^ 2 ≤ S ^ 2 * h) ∧
    ∀ h ∈ Ioo 0 h₀, ∀ F : E3 → ℝ, Measurable F → (∃ m, ∀ z, |F z| ≤ m) →
      (∀ z ∉ lensCap x₀ d r η, F z = 0) → ∀ φ : E3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        c * h ^ k * (∫ z, Real.exp (capDepth x₀ d r η z / h) * F z * φ z) ^ 2 ≤
          ((∫ z, φ z ^ 2) + ∫ z, ‖fderiv ℝ φ z‖ ^ 2) * capForm g Dg r₀ R x₀ d r η W h F

section Chords

variable {g : Form3D} {Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {γ γ' γ'' : ℝ → E3} {x₀ z v : E3}
  {r₀ R r c₀ C M K a b d η : ℝ} {F : E3 → ℝ}

lemma launch_unit (hc₀ : 0 < c₀) (hC₁ : ∀ w : E3, c₀ * ‖w‖ ^ 2 ≤ g z w w) {w : E3}
    (hw : ‖w‖ = 1) : g z (launch g z w) (launch g z w) = 1 := by
  have h1 : 0 < g z w w := by have := hC₁ w; rw [hw] at this; linarith
  have h2 := Real.mul_self_sqrt h1.le
  have h3 : √(g z w w) ≠ 0 := (Real.sqrt_pos.2 h1).ne'
  simp only [launch, map_smul, smul_apply, smul_eq_mul]
  field_simp
  linarith

/-- Chords of the shell have bounded length. -/
theorem chord_length_le (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M) (hd : 0 ≤ d) (hx : ‖x₀‖ = r)
    (hrR : r ≤ R) (hconv : 3 / (2 * c₀) * M * ((1 + d) * R) < 1)
    (hg : CollarMetricBounds g Dg r₀ R c₀ C M) (h : ShellGeodesicOn g Dg γ γ' γ'' r₀ R a b)
    (hab : a ≤ b) :
    b - a ≤ 2 * ((1 + d) * R / √(convexConst c₀ C M ((1 + d) * R))) := by
  have hκ : 0 < convexConst c₀ C M ((1 + d) * R) := div_pos (by linarith) hC
  have hR : 0 ≤ (1 + d) * R := by
    have : 0 ≤ R := (norm_nonneg x₀).trans (hx.le.trans hrR)
    positivity
  have hm : (a + b) / 2 ∈ Icc a b := ⟨by linarith, by linarith⟩
  have h1 := capDepth_ge (η := 0) hc₀ hC hM hd hx hrR hconv hg h hm (left_mem_Icc.2 hab)
  have h2 := capDepth_ge (η := 0) hc₀ hC hM hd hx hrR hconv hg h hm (right_mem_Icc.2 hab)
  have h3 := norm_add_offset_le hd hx hrR (h.in_shell a (left_mem_Icc.2 hab)).2
  have h4 := norm_add_offset_le hd hx hrR (h.in_shell b (right_mem_Icc.2 hab)).2
  have h5 := pow_le_pow_left₀ (norm_nonneg _) h3 2
  have h6 := pow_le_pow_left₀ (norm_nonneg _) h4 2
  simp only [capDepth] at h1 h2
  set κ := convexConst c₀ C M ((1 + d) * R)
  have h7 : κ * ((b - a) / 2) ^ 2 ≤ ((1 + d) * R) ^ 2 := by
    nlinarith [sq_nonneg ‖γ ((a + b) / 2) + d • x₀‖]
  have h8 : (b - a) / 2 ≤ (1 + d) * R / √κ := by
    rw [le_div_iff₀ (Real.sqrt_pos.2 hκ)]
    refine le_of_sq_le_sq ?_ hR
    rw [mul_pow, Real.sq_sqrt hκ.le]
    linarith
  linarith

lemma abs_chordIntegral_le (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M) (hd : 0 ≤ d)
    (hx : ‖x₀‖ = r) (hrR : r ≤ R) (hconv : 3 / (2 * c₀) * M * ((1 + d) * R) < 1)
    (hg : CollarMetricBounds g Dg r₀ R c₀ C M) {m : ℝ} (hF : ∀ z, |F z| ≤ m) :
    |chordIntegral g Dg r₀ R F z v| ≤
      m * (2 * ((1 + d) * R / √(convexConst c₀ C M ((1 + d) * R)))) := by
  have hm : 0 ≤ m := (abs_nonneg _).trans (hF 0)
  have hR : 0 ≤ R := (norm_nonneg x₀).trans (hx.le.trans hrR)
  rw [chordIntegral]
  split_ifs with h
  · obtain ⟨γ, γ', γ'', a, b, ha, hb, hγ, -, -, -, -, hI⟩ := h.choose_spec
    rw [hI, ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const fun t _ => hF (γ t)).trans ?_
    rw [abs_of_pos (by linarith)]
    exact mul_le_mul_of_nonneg_left
      (chord_length_le hc₀ hC hM hd hx hrR hconv hg hγ (by linarith)) hm
  · rw [abs_zero]; positivity

/-- A chord meets `S_R` only at its endpoints. -/
lemma norm_lt_of_mem_Ioo (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M) (hR : 0 ≤ R)
    (hconv : 3 / (2 * c₀) * M * R < 1) (hg : CollarMetricBounds g Dg r₀ R c₀ C M)
    (h : ShellGeodesicOn g Dg γ γ' γ'' r₀ R a b) {s : ℝ} (hs : s ∈ Ioo a b) : ‖γ s‖ < R := by
  have e : (1 + 0) * R = R := by ring
  have hκ : 0 < convexConst c₀ C M R := div_pos (by linarith) hC
  have hc : 3 / (2 * c₀) * M * ((1 + 0) * R) < 1 := by rwa [add_zero, one_mul]
  have hs' := Ioo_subset_Icc_self hs
  have hab : a ≤ b := (hs.1.trans hs.2).le
  have h1 := capDepth_ge (x₀ := 0) (r := 0) (η := 0) hc₀ hC hM le_rfl norm_zero hR hc hg h hs'
    (left_mem_Icc.2 hab)
  have h2 := capDepth_ge (x₀ := 0) (r := 0) (η := 0) hc₀ hC hM le_rfl norm_zero hR hc hg h hs'
    (right_mem_Icc.2 hab)
  have h3 := pow_le_pow_left₀ (norm_nonneg _) (h.in_shell a (left_mem_Icc.2 hab)).2 2
  have h4 := pow_le_pow_left₀ (norm_nonneg _) (h.in_shell b (right_mem_Icc.2 hab)).2 2
  refine lt_of_le_of_ne (h.in_shell s hs').2 fun h5 => ?_
  rw [e] at h1 h2
  simp only [capDepth, smul_zero, add_zero, h5] at h1 h2
  set κ := convexConst c₀ C M R
  set p := inner ℝ (γ s) (γ' s)
  have h6 : 0 < s - a := by linarith [hs.1]
  have h7 : 0 < b - s := by linarith [hs.2]
  have h8 : 0 < p := by
    by_contra hp
    have := mul_nonneg_of_nonpos_of_nonpos (not_lt.1 hp) (by linarith : a - s ≤ 0)
    have : 0 < κ / 2 * (a - s) ^ 2 := by have : a - s ≠ 0 := by linarith
                                         positivity
    linarith
  have : 0 < κ / 2 * (b - s) ^ 2 := by positivity
  have := mul_pos h8 h7
  linarith

/-- **The chord integral is well defined**: every chord through the launch gives the same value. -/
theorem chordIntegral_eq (hR : 0 < R) (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M) (hK0 : 0 ≤ K)
    (hconv : 3 / (2 * c₀) * M * R < 1) (hg : CollarMetricBounds g Dg r₀ R c₀ C M)
    (hK : DerivLipschitz Dg R K) (h : ShellGeodesicOn g Dg γ γ' γ'' r₀ R a b) (ha : a < 0)
    (hb : 0 < b) (hγa : ‖γ a‖ = R) (hγb : ‖γ b‖ = R) :
    chordIntegral g Dg r₀ R F (γ 0) (γ' 0) = ∫ t in a..b, F (γ t) := by
  have hex : ∃ I, IsChordIntegral g Dg r₀ R F (γ 0) (γ' 0) I :=
    ⟨_, γ, γ', γ'', a, b, ha, hb, h, rfl, rfl, hγa, hγb, rfl⟩
  rw [chordIntegral, dite_eq_left hex]
  obtain ⟨β, β', β'', a', b', ha', hb', hβ, h0, h1, hβa, hβb, hI⟩ := hex.choose_spec
  rw [hI]
  have key : ∀ t ∈ Icc (max a a') (min b b'), β t = γ t := fun t ht => by
    have hc : (0 : ℝ) ∈ Icc (max a a') (min b b') :=
      ⟨(max_lt ha ha').le, (lt_min hb hb').le⟩
    exact (ShellGeodesicOn.unique hR hc₀ hM hK0 hg hK
      (hβ.mono (le_max_right _ _) (min_le_right _ _))
      (h.mono (le_max_left _ _) (min_le_left _ _)) hc h0 h1 ht).1
  have hlt : max a a' < min b b' := (max_lt ha ha').trans (lt_min hb hb')
  have inβ := fun {s} (hs : s ∈ Ioo a' b') => norm_lt_of_mem_Ioo hc₀ hC hM hR.le hconv hg hβ hs
  have inγ := fun {s} (hs : s ∈ Ioo a b) => norm_lt_of_mem_Ioo hc₀ hC hM hR.le hconv hg h hs
  have hb2 : b = b' := by
    rcases lt_trichotomy b b' with h2 | h2 | h2
    · have h3 := key b ⟨max_le (by linarith) (by linarith), by rw [min_eq_left h2.le]⟩
      have h4 := inβ (s := b) ⟨by linarith, h2⟩
      rw [h3, hγb] at h4; exact absurd h4 (lt_irrefl _)
    · exact h2
    · have h3 := key b' ⟨max_le (by linarith) (by linarith), by rw [min_eq_right h2.le]⟩
      have h4 := inγ (s := b') ⟨by linarith, h2⟩
      rw [← h3, hβb] at h4; exact absurd h4 (lt_irrefl _)
  have ha2 : a = a' := by
    rcases lt_trichotomy a a' with h2 | h2 | h2
    · have h3 := key a' ⟨by rw [max_eq_right h2.le], le_min (by linarith) (by linarith)⟩
      have h4 := inγ (s := a') ⟨h2, by linarith⟩
      rw [← h3, hβa] at h4; exact absurd h4 (lt_irrefl _)
    · exact h2
    · have h3 := key a ⟨by rw [max_eq_left h2.le], le_min (by linarith) (by linarith)⟩
      have h4 := inβ (s := a) ⟨h2, by linarith⟩
      rw [h3, hγa] at h4; exact absurd h4 (lt_irrefl _)
  subst hb2 ha2
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le (by linarith)] at ht
  simp only [key t (by simpa using ht)]

/-- **Launches with small slopes are chords, also near the lower face.** If the cap keeps the
distance `r - r₀ - η > 0` from the core, every unit launch in the cap with
`⟪z + d x₀, v⟫² < 2 κ r₀ (r - r₀ - η)` is on a chord of the shell. -/
theorem exists_chord_of_small_slope (hr₀ : 0 < r₀) (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M)
    (hK0 : 0 ≤ K) (hd : 0 ≤ d) (hx : ‖x₀‖ = r) (hrR : r ≤ R) (hη : η ≤ r - r₀)
    (hconv : 3 / (2 * c₀) * M * ((1 + d) * R) < 1) (hg : CollarMetricBounds g Dg r₀ R c₀ C M)
    (hK : DerivLipschitz Dg R K) (hz : z ∈ lensCap x₀ d r η) (hzR : ‖z‖ < R)
    (hunit : g z v v = 1)
    (hs : inner ℝ (z + d • x₀) v ^ 2 <
      2 * convexConst c₀ C M ((1 + d) * R) * (r₀ * (r - r₀ - η))) (F : E3 → ℝ) :
    ∃ I, IsChordIntegral g Dg r₀ R F z v I := by
  have hκ : 0 < convexConst c₀ C M ((1 + d) * R) := div_pos (by linarith) hC
  have hr : 0 ≤ r := hx ▸ norm_nonneg _
  have hdr := mul_nonneg hd hr
  have hz2 := hz.2
  have h1 : ((1 + d) * r - η) ^ 2 < ‖z + d • x₀‖ ^ 2 :=
    pow_lt_pow_left₀ hz2 (by nlinarith) two_ne_zero
  have h2 : r₀ * (r - r₀ - η) ≤ capDepth x₀ d r (r - r₀) z := by
    rw [capDepth]
    nlinarith [mul_nonneg hdr (by linarith : 0 ≤ r - r₀ - η), sq_nonneg (r - r₀ - η)]
  obtain ⟨γ, γ', γ'', a, b, ha, hb, h, h3, h4, h5, h6⟩ :=
    exists_shell_chord_of_cone (η := r - r₀) ((norm_nonneg z).trans_lt hzR) hc₀ hC hM hK0 hd hx
      hrR le_rfl hconv hg hK hzR hunit (hs.trans_le (mul_le_mul_of_nonneg_left h2 (by positivity)))
  exact ⟨_, γ, γ', γ'', a, b, ha, hb, h, h3, h4, h5, h6, rfl⟩

end Chords

/-! ## The layer near the lower face costs `O(1)` -/

section Layer

variable {g : Form3D} {Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {x₀ z : E3} {r₀ R r c₀ C M d η : ℝ}
  {f : E3 → ℝ}

/-- Vanishing data on the cone make the chord integrals vanish there. -/
lemma chordIntegral_eq_zero {κ : ℝ} {v : E3} (hz : z ∈ lensCap x₀ d r η)
    (hcone : InCapCone x₀ d r η κ z v)
    (hI : ∀ (γ γ' γ'' : ℝ → E3) (a b s : ℝ), a < b → ShellGeodesicOn g Dg γ γ' γ'' r₀ R a b →
      ‖γ a‖ = R → ‖γ b‖ = R → s ∈ Icc a b → γ s ∈ lensCap x₀ d r η →
      InCapCone x₀ d r η κ (γ s) (γ' s) →
      ∫ t in a..b, (lensCap x₀ d r η).indicator f (γ t) = 0) :
    chordIntegral g Dg r₀ R ((lensCap x₀ d r η).indicator f) z v = 0 := by
  rw [chordIntegral]
  split_ifs with h
  · obtain ⟨γ, γ', γ'', a, b, ha, hb, hγ, h0, h1, h2, h3, h4⟩ := h.choose_spec
    rw [h4]
    refine hI γ γ' γ'' a b 0 (ha.trans hb) hγ h2 h3 ⟨ha.le, hb.le⟩ ?_ ?_
    · rwa [h0]
    · rwa [h0, h1]
  · rfl

/-- **The lower face costs `O(1)`.** With vanishing data on the cone, the weighted form of the
truncated function is bounded by a constant that does not depend on `h`: only launches with
`D(z) ≤ S² h / (2 κ)` contribute, and there `e^{2 D / h} ≤ e^{S² / κ}`. -/
theorem abs_capForm_le (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M) (hd : 0 ≤ d) (hx : ‖x₀‖ = r)
    (hrR : r ≤ R) (hconv : 3 / (2 * c₀) * M * ((1 + d) * R) < 1)
    (hg : CollarMetricBounds g Dg r₀ R c₀ C M) {W : ℝ → E3 → Dir → ℝ} {S B h m : ℝ} (hh : 0 < h)
    (hW : ∀ h z w, |W h z w| ≤ B)
    (hWs : ∀ z ∈ lensCap x₀ d r η, ∀ w, W h z w ≠ 0 →
      inner ℝ (z + d • x₀) (launch g z w) ^ 2 ≤ S ^ 2 * h)
    (hm : ∀ z, |(lensCap x₀ d r η).indicator f z| ≤ m)
    (hI : ∀ (γ γ' γ'' : ℝ → E3) (a b s : ℝ), a < b → ShellGeodesicOn g Dg γ γ' γ'' r₀ R a b →
      ‖γ a‖ = R → ‖γ b‖ = R → s ∈ Icc a b → γ s ∈ lensCap x₀ d r η →
      InCapCone x₀ d r η (convexConst c₀ C M ((1 + d) * R)) (γ s) (γ' s) →
      ∫ t in a..b, (lensCap x₀ d r η).indicator f (γ t) = 0) :
    |capForm g Dg r₀ R x₀ d r η W h ((lensCap x₀ d r η).indicator f)| ≤
      ∫ z, (Metric.closedBall (0 : E3) r).indicator (fun _ =>
        Real.exp (S ^ 2 / convexConst c₀ C M ((1 + d) * R)) * m *
          (B * (m * (2 * ((1 + d) * R / √(convexConst c₀ C M ((1 + d) * R))))) *
            ((volume : Measure E3).toSphere.real univ))) z := by
  set κ := convexConst c₀ C M ((1 + d) * R) with hκdef
  have hκ : 0 < κ := div_pos (by linarith) hC
  have hR : 0 ≤ R := (norm_nonneg x₀).trans (hx.le.trans hrR)
  have hm0 : 0 ≤ m := (abs_nonneg _).trans (hm 0)
  have hB : 0 ≤ B := (abs_nonneg _).trans
    (hW 0 0 ⟨EuclideanSpace.single 0 1, by simp⟩)
  rw [capForm, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le
    ((integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).2
      (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne)) (ae_of_all _ fun z => ?_)
  by_cases hz : z ∈ lensCap x₀ d r η
  swap
  · rw [indicator_of_notMem hz, mul_zero, zero_mul, norm_zero]
    exact indicator_nonneg (fun _ _ => by positivity) _
  rw [indicator_of_mem (show z ∈ Metric.closedBall (0 : E3) r by simpa using hz.1)]
  rcases lt_or_ge (S ^ 2 * h) (2 * κ * capDepth x₀ d r η z) with h1 | h1
  · -- above the layer the data vanish
    have h2 : ∀ w : Dir, W h z w * chordIntegral g Dg r₀ R ((lensCap x₀ d r η).indicator f) z
        (launch g z w) = 0 := fun w => by
      by_cases hw : W h z w = 0
      · rw [hw, zero_mul]
      · rw [chordIntegral_eq_zero hz (lt_of_le_of_lt (hWs z hz w hw) h1) hI, mul_zero]
    simp only [h2, integral_zero, mul_zero, norm_zero]
    positivity
  · -- in the layer the weight is bounded
    rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have h2 : 2 * capDepth x₀ d r η z / h ≤ S ^ 2 / κ := by
      rw [div_le_div_iff₀ hh hκ]; linarith
    have h3 : ‖∫ w : Dir, W h z w * chordIntegral g Dg r₀ R ((lensCap x₀ d r η).indicator f) z
        (launch g z w) ∂(volume : Measure E3).toSphere‖ ≤
        B * (m * (2 * ((1 + d) * R / √κ))) * (volume : Measure E3).toSphere.real univ := by
      refine norm_integral_le_of_norm_le_const (ae_of_all _ fun w => ?_)
      rw [norm_mul]
      exact mul_le_mul (hW h z w)
        (abs_chordIntegral_le hc₀ hC hM hd hx hrR hconv hg hm) (norm_nonneg _) hB
    exact mul_le_mul (mul_le_mul (Real.exp_le_exp.2 h2) (hm z) (abs_nonneg _)
      (Real.exp_pos _).le) h3 (norm_nonneg _) (by positivity)

end Layer

/-! ## Test functions damped by the weight -/

section Weight

variable {x₀ : E3} {d r η : ℝ}

lemma contDiff_capDepth : ContDiff ℝ ∞ (capDepth x₀ d r η) := by
  unfold capDepth
  exact (((contDiff_id.add contDiff_const).norm_sq ℝ).sub contDiff_const).div_const 2

lemma hasFDerivAt_capDepth (z : E3) :
    HasFDerivAt (capDepth x₀ d r η) (innerSL ℝ (z + d • x₀)) z := by
  have h1 := (((hasFDerivAt_id (𝕜 := ℝ) z).add_const (d • x₀)).norm_sq.sub_const
    (((1 + d) * r - η) ^ 2)).mul_const (1 / 2 : ℝ)
  refine (h1.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
  · ext w; simp
  · simp [capDepth]; ring

/-- For `ψ` supported in `{D ≥ δ}`, the `H¹` norm of `e^{-D/h} ψ` is at most
`e^{-δ/h}` times a polynomial in `1 / h`. -/
theorem sobolev_damped_le {ψ : E3 → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hs : HasCompactSupport ψ) {δ h : ℝ}
    (hh : 0 < h) (hδ : ∀ z ∈ tsupport ψ, δ ≤ capDepth x₀ d r η z) :
    (∫ z, (Real.exp (-capDepth x₀ d r η z / h) * ψ z) ^ 2) +
        ∫ z, ‖fderiv ℝ (fun z => Real.exp (-capDepth x₀ d r η z / h) * ψ z) z‖ ^ 2 ≤
      Real.exp (-δ / h) ^ 2 * ((∫ z, ψ z ^ 2) + 2 * (∫ z, ‖fderiv ℝ ψ z‖ ^ 2) +
        2 * (∫ z, (ψ z * ‖z + d • x₀‖) ^ 2) * (1 / h) ^ 2) := by
  have hψc := hψ.continuous
  have hψ'c : Continuous (fderiv ℝ ψ) := hψ.continuous_fderiv (by simp)
  have i1 : Integrable fun z => ψ z ^ 2 := by
    refine (by fun_prop : Continuous fun z => ψ z ^ 2)
      |>.integrable_of_hasCompactSupport (hs.comp_left (g := fun x : ℝ => x ^ 2) ?_)
    simp
  have i2 : Integrable fun z => ‖fderiv ℝ ψ z‖ ^ 2 := by
    refine (by fun_prop : Continuous fun z => ‖fderiv ℝ ψ z‖ ^ 2)
      |>.integrable_of_hasCompactSupport ((hs.fderiv ℝ).comp_left (g := fun x => ‖x‖ ^ 2) ?_)
    simp
  have i3 : Integrable fun z => (ψ z * ‖z + d • x₀‖) ^ 2 := by
    refine (by fun_prop : Continuous fun z => (ψ z * ‖z + d • x₀‖) ^ 2)
      |>.integrable_of_hasCompactSupport (hs.mono' fun z hz => subset_tsupport _ fun h0 => hz ?_)
    simp [h0]
  -- pointwise bounds
  have hexp : ∀ z ∈ tsupport ψ, Real.exp (-capDepth x₀ d r η z / h) ≤ Real.exp (-δ / h) :=
    fun z hz => Real.exp_le_exp.2 (by have := hδ z hz; gcongr)
  have p1 : ∀ z, (Real.exp (-capDepth x₀ d r η z / h) * ψ z) ^ 2 ≤
      Real.exp (-δ / h) ^ 2 * ψ z ^ 2 := fun z => by
    rw [mul_pow]
    by_cases hz : z ∈ tsupport ψ
    · have := pow_le_pow_left₀ (Real.exp_pos _).le (hexp z hz) 2
      gcongr
    · simp [image_eq_zero_of_notMem_tsupport hz]
  have p2 : ∀ z, ‖fderiv ℝ (fun z => Real.exp (-capDepth x₀ d r η z / h) * ψ z) z‖ ^ 2 ≤
      Real.exp (-δ / h) ^ 2 * (2 * ‖fderiv ℝ ψ z‖ ^ 2 +
        2 * (ψ z * ‖z + d • x₀‖) ^ 2 * (1 / h) ^ 2) := fun z => by
    have e1 : HasFDerivAt (fun z => Real.exp (-capDepth x₀ d r η z / h))
        (Real.exp (-capDepth x₀ d r η z / h) • ((-1 / h) • innerSL ℝ (z + d • x₀))) z := by
      refine HasFDerivAt.exp ?_
      refine ((hasFDerivAt_capDepth (r := r) (η := η) z).const_mul (-1 / h)).congr_of_eventuallyEq
        (Eventually.of_forall fun y => ?_)
      ring
    have e2 := (e1.mul (hψ.differentiable (by simp) z).hasFDerivAt).fderiv
    have e3 : fderiv ℝ (fun z => Real.exp (-capDepth x₀ d r η z / h) * ψ z) z =
        Real.exp (-capDepth x₀ d r η z / h) •
          (fderiv ℝ ψ z + (ψ z * (-1 / h)) • innerSL ℝ (z + d • x₀)) := by
      refine e2.trans ?_
      ext w; simp; ring
    rw [e3, norm_smul, mul_pow, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    by_cases hz : z ∈ tsupport ψ
    · have h1 := pow_le_pow_left₀ (Real.exp_pos _).le (hexp z hz) 2
      have h2 : ‖fderiv ℝ ψ z + (ψ z * (-1 / h)) • innerSL ℝ (z + d • x₀)‖ ≤
          ‖fderiv ℝ ψ z‖ + |ψ z| * ‖z + d • x₀‖ * (1 / h) := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, innerSL_apply_norm, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_div,
          abs_neg, abs_one, abs_of_pos hh]
        linarith
      have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
      refine mul_le_mul h1 (h3.trans ?_) (by positivity) (by positivity)
      have h4 : (ψ z * ‖z + d • x₀‖) ^ 2 * (1 / h) ^ 2 =
          (|ψ z| * ‖z + d • x₀‖ * (1 / h)) ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, sq_abs, ← mul_pow, ← mul_pow, mul_pow]
      nlinarith [sq_nonneg (‖fderiv ℝ ψ z‖ - |ψ z| * ‖z + d • x₀‖ * (1 / h))]
    · rw [image_eq_zero_of_notMem_tsupport hz,
        image_eq_zero_of_notMem_tsupport fun h' => hz (tsupport_fderiv_subset ℝ h')]
      simp
  have q1 := integral_mono_of_nonneg (ae_of_all _ fun z => by positivity) (i1.const_mul _)
    (ae_of_all _ p1)
  have q2 := integral_mono_of_nonneg (ae_of_all _ fun z => by positivity)
    (((i2.const_mul 2).add ((i3.const_mul 2).mul_const ((1 / h) ^ 2))).const_mul _)
    (ae_of_all _ p2)
  simp only [Pi.add_apply] at q2
  rw [integral_const_mul] at q1 q2
  rw [integral_add (i2.const_mul 2) ((i3.const_mul 2).mul_const _), integral_const_mul,
    integral_mul_const, integral_const_mul] at q2
  linarith

/-- Exponentials beat polynomials, in the form used below. -/
lemma nonpos_of_forall_le_exp {X c Q δ A₁ A₂ h₀ : ℝ} (k : ℕ) (hc : 0 < c) (hδ : 0 < δ)
    (hh₀ : 0 < h₀) (H : ∀ h ∈ Ioo 0 h₀, c * h ^ k * X ≤
      Real.exp (-δ / h) ^ 2 * (A₁ + A₂ * (1 / h) ^ 2) * Q) : X ≤ 0 := by
  have t1 : ∀ n : ℕ, Tendsto (fun t : ℝ => t ^ n * Real.exp (-(2 * δ) * t)) atTop (𝓝 0) :=
    fun n => by
      have h1 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp
        (tendsto_id.const_mul_atTop (by positivity : 0 < 2 * δ))).const_mul (((2 * δ) ^ n)⁻¹)
      rw [mul_zero] at h1
      refine h1.congr fun t => ?_
      simp only [Function.comp, id, mul_pow, neg_mul]
      field_simp
  have t2 : Tendsto (fun t : ℝ => (A₁ * (t ^ k * Real.exp (-(2 * δ) * t)) +
      A₂ * (t ^ (k + 2) * Real.exp (-(2 * δ) * t))) * Q / c) atTop (𝓝 0) := by
    have := ((((t1 k).const_mul A₁).add ((t1 (k + 2)).const_mul A₂)).mul_const Q).div_const c
    simpa using this
  refine ge_of_tendsto t2 ?_
  filter_upwards [eventually_gt_atTop (1 / h₀), eventually_gt_atTop 0] with t ht ht0
  have h1 := H (1 / t) ⟨by positivity, by rw [div_lt_comm₀ ht0 hh₀]; exact ht⟩
  rw [le_div_iff₀ hc]
  have h2 : Real.exp (-δ / (1 / t)) ^ 2 = Real.exp (-(2 * δ) * t) := by
    rw [← Real.exp_nat_mul]; congr 1; field_simp; push_cast; ring
  rw [h2, one_div_one_div] at h1
  have h3 := mul_le_mul_of_nonneg_left h1 (pow_nonneg ht0.le k)
  have h4 : t ^ k * (c * (1 / t) ^ k * X) = X * c := by
    have : t ^ k * (1 / t) ^ k = 1 := by rw [← mul_pow, mul_one_div_cancel ht0.ne', one_pow]
    linear_combination (c * X) * this
  rw [h4] at h3
  refine h3.trans (le_of_eq ?_)
  ring

end Weight

/-! ## Injectivity on the cap -/

section Main

variable {g : Form3D} {Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {x₀ : E3} {r₀ R r c₀ C M d η : ℝ}

lemma measurableSet_lensCap : MeasurableSet (lensCap x₀ d r η) :=
  ((isClosed_le continuous_norm continuous_const).measurableSet (s := {z : E3 | ‖z‖ ≤ r})).inter
    ((isOpen_lt continuous_const (by fun_prop : Continuous fun z : E3 => ‖z + d • x₀‖)
      ).measurableSet (s := {z : E3 | (1 + d) * r - η < ‖z + d • x₀‖}))

/-- **Carleman argument.** `LensCapCoercivity` gives `LensCapInjectivity`. -/
theorem lensCapInjectivity_of_coercivity (hr₀ : 0 < r₀) (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M)
    (hg : CollarMetricBounds g Dg r₀ R c₀ C M) (hd : 0 ≤ d) (hx : ‖x₀‖ = r) (hrR : r ≤ R)
    (hη : η ≤ r - r₀) (hconv : 3 / (2 * c₀) * M * ((1 + d) * R) < 1)
    (hco : LensCapCoercivity g Dg r₀ R x₀ d r η) (𝓕 : Set (E3 → ℝ)) :
    LensCapInjectivity g Dg r₀ R (convexConst c₀ C M ((1 + d) * R)) 𝓕 x₀ d r η := by
  intro f _ hfc _ hI
  obtain ⟨S, B, h₀, c, k, W, hh₀, hc, hW, hWs, hco⟩ := hco
  have hr : 0 ≤ r := hx ▸ norm_nonneg _
  have hη' : η ≤ (1 + d) * r := by nlinarith [mul_nonneg hd hr]
  have hsub := lensCap_subset_shell (r₀ := r₀) hd hx hrR hη
  set F := (lensCap x₀ d r η).indicator f with hF
  -- `F` is bounded and measurable
  have hsc : IsCompact (outerShell3D r₀ R) :=
    (isCompact_closedBall (0 : E3) R).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)) fun z hz => by simpa using hz.2
  obtain ⟨m, hm⟩ := hsc.exists_bound_of_continuousOn hfc
  have hFm : ∀ z, |F z| ≤ max m 0 := fun z => by
    by_cases hz : z ∈ lensCap x₀ d r η
    · rw [hF, indicator_of_mem hz]; exact (hm z (hsub hz)).trans (le_max_left _ _)
    · rw [hF, indicator_of_notMem hz, abs_zero]; exact le_max_right _ _
  have hFme : Measurable F := by
    classical
    rw [hF, ← piecewise_eq_indicator]
    exact (hfc.mono hsub).measurable_piecewise continuousOn_const measurableSet_lensCap
  have hFi : Integrable F := by
    refine ((integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).2
      (integrableOn_const (C := max m 0) (isCompact_closedBall (0 : E3) r).measure_lt_top.ne)).mono'
      hFme.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    by_cases hz : z ∈ lensCap x₀ d r η
    · rw [indicator_of_mem (show z ∈ Metric.closedBall (0 : E3) r by simpa using hz.1)]
      exact hFm z
    · rw [hF, indicator_of_notMem hz, norm_zero]
      exact indicator_nonneg (fun _ _ => le_max_right _ _) _
  have hbd := fun h (hh : h ∈ Ioo 0 h₀) =>
    abs_capForm_le (f := f) hc₀ hC hM
    hd hx hrR hconv hg hh.1 hW (hWs h hh) hFm hI
  set Q := ∫ z, (Metric.closedBall (0 : E3) r).indicator (fun _ =>
        Real.exp (S ^ 2 / convexConst c₀ C M ((1 + d) * R)) * max m 0 *
          (B * (max m 0 * (2 * ((1 + d) * R / √(convexConst c₀ C M ((1 + d) * R))))) *
            ((volume : Measure E3).toSphere.real univ))) z
  -- all test integrals above the lower face vanish
  set U : Set E3 := {z | 0 < capDepth x₀ d r η z}
  have hUo : IsOpen U := isOpen_lt continuous_const contDiff_capDepth.continuous
  have htest : ∀ ψ : E3 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
      ∫ z, ψ z • F z = 0 := by
    intro ψ hψ hψs hψU
    obtain ⟨δ, hδ, hδ'⟩ : ∃ δ, 0 < δ ∧ ∀ z ∈ tsupport ψ, δ ≤ capDepth x₀ d r η z := by
      rcases (tsupport ψ).eq_empty_or_nonempty with h | h
      · exact ⟨1, one_pos, by simp [h]⟩
      · obtain ⟨z, hz, hz'⟩ := hψs.isCompact.exists_isMinOn h
          contDiff_capDepth.continuous.continuousOn
        exact ⟨_, hψU hz, fun y hy => hz' hy⟩
    have h1 := nonpos_of_forall_le_exp (X := (∫ z, ψ z • F z) ^ 2) (Q := Q)
      (A₁ := (∫ z, ψ z ^ 2) + 2 * (∫ z, ‖fderiv ℝ ψ z‖ ^ 2))
      (A₂ := 2 * (∫ z, (ψ z * ‖z + d • x₀‖) ^ 2)) k hc hδ hh₀ fun h hh => by
        have h2 := hco h hh F hFme ⟨_, hFm⟩ (fun z hz => indicator_of_notMem hz f)
          (fun z => Real.exp (-capDepth x₀ d r η z / h) * ψ z)
          ((contDiff_capDepth.neg.div_const h).exp.mul hψ) (hψs.mul_left)
        have h3 : ∀ z, Real.exp (capDepth x₀ d r η z / h) * F z *
            (Real.exp (-capDepth x₀ d r η z / h) * ψ z) = ψ z • F z := fun z => by
          have : Real.exp (capDepth x₀ d r η z / h) * Real.exp (-capDepth x₀ d r η z / h) = 1 := by
            rw [← Real.exp_add, neg_div, add_neg_cancel, Real.exp_zero]
          rw [smul_eq_mul]; linear_combination (F z * ψ z) * this
        simp only [h3] at h2
        have hN := sobolev_damped_le hψ hψs hh.1 hδ'
        refine h2.trans ((mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hbd h hh)) ?_).trans
          (mul_le_mul_of_nonneg_right hN ?_))
        · exact add_nonneg (integral_nonneg fun _ => by positivity)
            (integral_nonneg fun _ => by positivity)
        · exact (abs_nonneg _).trans (hbd h hh)
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h1 (sq_nonneg _))
  have hae := hUo.ae_eq_zero_of_integral_contDiff_smul_eq_zero (f := F) (μ := volume)
    (hFi.locallyIntegrable.locallyIntegrableOn U) htest
  -- `f` is continuous, so it vanishes everywhere on the open part of the cap
  have hsq : ∀ z ∈ U, (1 + d) * r - η < ‖z + d • x₀‖ := fun z hz => by
    refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
    have : 0 < capDepth x₀ d r η z := hz
    rw [capDepth] at this; linarith
  have hVs : U ∩ Metric.ball 0 r ⊆ lensCap x₀ d r η := fun z hz =>
    ⟨(mem_ball_zero_iff.1 hz.2).le, hsq z hz.1⟩
  have hVo : IsOpen (U ∩ Metric.ball (0 : E3) r) := hUo.inter Metric.isOpen_ball
  have hV : EqOn f 0 (U ∩ Metric.ball 0 r) := by
    refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ hVo (hfc.mono (hVs.trans hsub))
      continuousOn_const
    refine (ae_restrict_iff' hVo.measurableSet).2 (hae.mono fun z hz hzV => ?_)
    rw [← indicator_of_mem (hVs hzV) f]
    exact hz hzV.1
  -- and on the outer face by continuity
  intro z hz
  have hzU : z ∈ U := by
    have := pow_lt_pow_left₀ hz.2 (by linarith) two_ne_zero
    change 0 < capDepth x₀ d r η z
    rw [capDepth]; linarith
  have hz0 : 0 < ‖z‖ := hr₀.trans_le (hsub hz).1
  have hc1 : Tendsto (fun s : ℝ => s • z) (𝓝[<] 1) (𝓝 z) := by
    have : Tendsto (fun s : ℝ => s • z) (𝓝 1) (𝓝 ((1 : ℝ) • z)) :=
      (continuous_id.smul continuous_const).tendsto 1
    rw [one_smul] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ s in 𝓝[<] (1 : ℝ), s • z ∈ U ∩ Metric.ball 0 r := by
    filter_upwards [hc1.eventually (hUo.mem_nhds hzU), self_mem_nhdsWithin,
      nhdsWithin_le_nhds (lt_mem_nhds one_pos)] with s hs hs1 hs0
    refine ⟨hs, mem_ball_zero_iff.2 ?_⟩
    rw [norm_smul, Real.norm_of_nonneg (le_of_lt hs0)]
    have hs1' : s < 1 := hs1
    nlinarith [hz.1]
  have hc2 : Tendsto (fun s : ℝ => f (s • z)) (𝓝[<] 1) (𝓝 (f z)) :=
    (hfc z (hsub hz)).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨hc1, hev.mono fun s hs => hsub (hVs hs)⟩)
  exact tendsto_nhds_unique hc2 (tendsto_const_nhds.congr' (hev.mono fun s hs => (hV hs).symm))

/-- **Shell X-ray injectivity from the coercivity estimate on lens caps.** If every point of the
shell above `S_{r₀}` has some cap with `LensCapCoercivity`, a continuous function on the shell with
vanishing integrals over all chords is zero. Caps and constants may depend on the point. -/
theorem shell_xray_injective_of_coercivity (hr₀ : 0 < r₀) (hrR : r₀ < R) (hc₀ : 0 < c₀)
    (hC : 0 < C) (hM : 0 ≤ M) (hg : CollarMetricBounds g Dg r₀ R c₀ C M)
    (hcap : ∀ x₀ : E3, r₀ < ‖x₀‖ → ‖x₀‖ ≤ R → ∃ d η : ℝ, 0 ≤ d ∧ 0 < η ∧ η ≤ ‖x₀‖ - r₀ ∧
      3 / (2 * c₀) * M * ((1 + d) * R) < 1 ∧ LensCapCoercivity g Dg r₀ R x₀ d ‖x₀‖ η)
    {f : E3 → ℝ} (hfc : ContinuousOn f (outerShell3D r₀ R))
    (hI : ShellXRayVanishes g Dg r₀ R f) : ∀ z ∈ outerShell3D r₀ R, f z = 0 := by
  refine shell_xray_injective_of_lensCap (𝓕 := univ) hr₀ hrR hc₀ hC hM hg (fun x₀ h1 h2 => ?_)
    (mem_univ f) hfc hI
  obtain ⟨d, η, hd, hη, hη', hconv, hco⟩ := hcap x₀ h1 h2
  exact ⟨d, η, hd, hη, hη', hconv,
    lensCapInjectivity_of_coercivity hr₀ hc₀ hC hM hg hd rfl h2 hη' hconv hco univ⟩

end Main

end MathlibExt.Analysis.Scattering.LensCapCarlemanInjectivity3D
