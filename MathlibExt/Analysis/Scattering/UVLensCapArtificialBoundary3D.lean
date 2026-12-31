/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D

/-!
# Lens caps with an artificial boundary in the outer shell (BR-11c)

For `x₀` on a sphere `S_r` of the shell `r₀ ≤ ‖z‖ ≤ R` and an offset `d ≥ 0`, the lens cap
`lensCap x₀ d r η = {‖z‖ ≤ r, ‖z + d x₀‖ > (1 + d) r - η}` is the region of the local step in
Uhlmann–Vasy's theorem on the geodesic X-ray transform. Its lower face `‖z + d x₀‖ = (1 + d) r - η`
is an ARTIFICIAL boundary: nothing is known about the function below it. This file proves which
geodesics never see that face, and what a local result on one cap gives for the whole shell.

## Main results

Write `D = capDepth x₀ d r η` for the depth `(‖z + d x₀‖² - ((1 + d) r - η)²) / 2` and
`κ = convexConst c₀ C M ((1 + d) R)`, which is positive when `3 / (2 c₀) M (1 + d) R < 1`.

* `ball_subset_lensCap`, `lensCap_subset_ball`, `lensCap_subset_shell`: the cap contains a
  neighbourhood of `x₀` in the ball of radius `r`, is small when `η` is small and `d > 0`, and lies
  in the shell when `η ≤ r - r₀`.
* `capDepth_ge`: along every unit-speed geodesic of the shell the depth lies above the parabola with
  curvature `κ` read from any time (convexity of `‖γ + d x₀‖²`).
* `capDepth_pos_of_cone`, `mem_lensCap_of_cone`: if `⟪z + d x₀, v⟫² < 2 κ D(z)` at ONE time, the
  geodesic stays strictly above the artificial boundary at ALL times.
* `integral_indicator_lensCap`: for `f = 0` outside radius `r`, the integrals of `f` and of its
  truncation to the cap agree along these geodesics.
* `exists_shell_chord_of_cone`: such launches exist as geodesics, stay in the shell, and reach `S_R`
  in both directions, without tangency to a sphere about the origin.
* `exists_line_leaving_lensCap`: **a slope cut-off that does not shrink towards the artificial
  boundary fails.** For every `s > 0` some straight line launched in the cap with slope `s` goes
  below the artificial boundary while inside the ball of radius `r`.
  `exists_capDepth_nonpos_of_not_cone` shows that for lines the cone condition is exact.
* `shell_xray_injective_of_lensCap`: if at every `x₀` SOME cap has `LensCapInjectivity`, the X-ray
  transform of the shell is injective on the class. The size of the cap may depend on `x₀` in any
  way; compactness of the spheres does the rest (`OuterShellLocalToGlobalLayerPeeling3D`). This is
  the layer-stripping corollary of Uhlmann–Vasy (Section 1), for spheres.

## What this means for the local step, and what is not proved

`LensCapInjectivity` is a HYPOTHESIS. It is proved here only for nonnegative functions
(`lensCapInjectivity_nonneg`), which is elementary and only shows that the definitions fit together.
The globalisation needs no uniform constants, but the local step does have to deal with the
artificial boundary: the admissible slopes at `z` are of size `√(D(z))` and shrink to `0` at the
lower face. A normal operator on the cap with one unscaled slope cut-off `|s| ≤ S` uses rays that
leave through the lower face, so the data do not control it. Uhlmann and Vasy let the slope cut-off
scale with the depth and conjugate by an exponential weight that degenerates at the artificial
boundary. Frozen front-face models, in which the slope variable is already the scaled one, are
consistent with that choice, but the comparison of such a model with the operator on the cap, in
scattering variables and down to the lower face, is not in this file.

The conditions of `CollarMetricBounds` on the whole ball only ask that `g` extends to a symmetric
`C¹` family of forms below radius `r₀`. The values there play no role: all chords stay in the shell.

The depth uses squared norms, so it is `ρ + η` times a positive factor for the defining function
`ρ = ‖z + d x₀‖ - (1 + d) r`. Geodesics are those of `ShellGeodesicOn`, on any time interval.

## References

No mathematical novelty is claimed.

* G. Uhlmann, A. Vasy, *The inverse problem for the local geodesic ray transform*,
  Invent. Math. 205 (2016), 83–120 (arXiv:1210.2084). The cap, the cone and
  the layer-stripping corollary are in Section 1, the normal operator with its cut-off in Section 3.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D hiding E3
open MathlibExt.Analysis.Scattering.CurvedGrazingGeodesicExistencePicard3D
open MathlibExt.Analysis.Scattering.OuterShellLocalToGlobalLayerPeeling3D
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D

noncomputable section

namespace MathlibExt.Analysis.Scattering.UVLensCapArtificialBoundary3D

/-! ## The cap -/

/-- The lens cap at `x₀` (`‖x₀‖ = r`): the part of the ball of radius `r` outside the ball of
radius `(1 + d) r - η` about `-d x₀`. Its lower face `‖z + d x₀‖ = (1 + d) r - η` is the
artificial boundary. For `d = 0` it is the full collar `r - η < ‖z‖ ≤ r`. -/
def lensCap (x₀ : E3) (d r η : ℝ) : Set E3 := {z | ‖z‖ ≤ r ∧ (1 + d) * r - η < ‖z + d • x₀‖}

/-- The depth above the artificial boundary, `(‖z + d x₀‖² - ((1 + d) r - η)²) / 2`. -/
def capDepth (x₀ : E3) (d r η : ℝ) (z : E3) : ℝ :=
  (‖z + d • x₀‖ ^ 2 - ((1 + d) * r - η) ^ 2) / 2

/-- **The admissible launch cone** at `z`: the speed towards the artificial boundary is small
compared with the square root of the depth, `⟪z + d x₀, v⟫² < 2 κ capDepth z`. -/
def InCapCone (x₀ : E3) (d r η κ : ℝ) (z v : E3) : Prop :=
  inner ℝ (z + d • x₀) v ^ 2 < 2 * κ * capDepth x₀ d r η z

section Cap

variable {x₀ z v : E3} {d r η κ : ℝ}

lemma norm_offset (hd : 0 ≤ d) (hx : ‖x₀‖ = r) : ‖d • x₀‖ = d * r := by
  rw [norm_smul, Real.norm_of_nonneg hd, hx]

/-- Positive depth forces `‖z‖ > r - η`, whatever `‖z‖ ≤ r` or not. -/
theorem norm_gt_of_capDepth_pos (hd : 0 ≤ d) (hx : ‖x₀‖ = r)
    (hz : 0 < capDepth x₀ d r η z) : r - η < ‖z‖ := by
  have h1 : ((1 + d) * r - η) ^ 2 < ‖z + d • x₀‖ ^ 2 := by rw [capDepth] at hz; linarith
  have h2 : (1 + d) * r - η < ‖z + d • x₀‖ := lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) h1
  have h3 := norm_add_le z (d • x₀)
  rw [norm_offset hd hx] at h3
  linarith

/-- For `η ≤ (1 + d) r` the cap is the set of positive depth in the ball of radius `r`. -/
theorem mem_lensCap_iff (hη : η ≤ (1 + d) * r) :
    z ∈ lensCap x₀ d r η ↔ ‖z‖ ≤ r ∧ 0 < capDepth x₀ d r η z := by
  refine and_congr_right fun _ => ?_
  rw [capDepth, div_pos_iff_of_pos_right two_pos, sub_pos,
    pow_lt_pow_iff_left₀ (by linarith) (norm_nonneg _) two_ne_zero]

/-- The cap lies in the shell once `η ≤ r - r₀`. -/
theorem lensCap_subset_shell {r₀ R : ℝ} (hd : 0 ≤ d) (hx : ‖x₀‖ = r) (hrR : r ≤ R)
    (hη : η ≤ r - r₀) : lensCap x₀ d r η ⊆ outerShell3D r₀ R := by
  intro z hz
  have h3 := norm_add_le z (d • x₀)
  rw [norm_offset hd hx] at h3
  exact ⟨by linarith [hz.2], hz.1.trans hrR⟩

/-- The cap contains the part of `ball x₀ η` in the ball of radius `r`. -/
theorem ball_subset_lensCap (hd : 0 ≤ d) (hx : ‖x₀‖ = r) (hz : z ∈ Metric.ball x₀ η)
    (hzr : ‖z‖ ≤ r) : z ∈ lensCap x₀ d r η := by
  refine ⟨hzr, ?_⟩
  have h1 : ‖(1 + d) • x₀‖ = (1 + d) * r := norm_offset (by linarith) hx
  have h2 : (1 + d) • x₀ = (z + d • x₀) - (z - x₀) := by rw [add_smul, one_smul]; abel
  have h3 := norm_sub_le (z + d • x₀) (z - x₀)
  rw [← h2, h1] at h3
  rw [mem_ball_iff_norm] at hz
  linarith

/-- For `d > 0` the cap is small: it lies in the ball of radius `√(2 (1 + d) r η / d)` about
`x₀`. -/
theorem lensCap_subset_ball (hd : 0 < d) (hx : ‖x₀‖ = r) (hη : η ≤ (1 + d) * r)
    (hz : z ∈ lensCap x₀ d r η) : d * ‖z - x₀‖ ^ 2 < 2 * (1 + d) * r * η := by
  have h1 : ((1 + d) * r - η) ^ 2 < ‖z + d • x₀‖ ^ 2 :=
    pow_lt_pow_left₀ hz.2 (by linarith) two_ne_zero
  have h2 : ‖z + d • x₀‖ ^ 2 = ‖z‖ ^ 2 + 2 * d * inner ℝ z x₀ + d ^ 2 * r ^ 2 := by
    rw [norm_add_sq_real, inner_smul_right, norm_offset hd.le hx]; ring
  have h3 : ‖z - x₀‖ ^ 2 = ‖z‖ ^ 2 - 2 * inner ℝ z x₀ + r ^ 2 := by rw [norm_sub_sq_real, hx]
  have h4 : ‖z‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hz.1 2
  rw [h2] at h1
  rw [h3]
  nlinarith [sq_nonneg η, mul_le_mul_of_nonneg_left h4 (by linarith : 0 ≤ 1 + d)]

lemma InCapCone.capDepth_pos (hκ : 0 < κ) (h : InCapCone x₀ d r η κ z v) :
    0 < capDepth x₀ d r η z := by
  have h1 := (sq_nonneg _).trans_lt h
  exact pos_of_mul_pos_right h1 (by linarith)

lemma InCapCone.neg (h : InCapCone x₀ d r η κ z v) : InCapCone x₀ d r η κ z (-v) := by
  rw [InCapCone, inner_neg_right, neg_sq]; exact h

/-- Directions tangent to the level sets of the depth are always admissible. -/
lemma inCapCone_of_tangent (hκ : 0 < κ) (hz : 0 < capDepth x₀ d r η z)
    (hv : inner ℝ (z + d • x₀) v = 0) : InCapCone x₀ d r η κ z v := by
  rw [InCapCone, hv, zero_pow two_ne_zero]
  exact mul_pos (by linarith) hz

end Cap

/-! ## The depth is uniformly convex along geodesics -/

section Geodesics

variable {g : Form3D} {Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {γ γ' γ'' : ℝ → E3} {x₀ : E3}
  {r₀ R r c₀ C M K a b d η : ℝ}

/-- A function with `φ'' ≥ κ` lies above its second-order Taylor parabola of curvature `κ`. -/
lemma taylor_ge {φ φ' φ'' : ℝ → ℝ} {κ : ℝ}
    (h1 : ∀ t ∈ Icc a b, HasDerivWithinAt φ (φ' t) (Icc a b) t)
    (h2 : ∀ t ∈ Icc a b, HasDerivWithinAt φ' (φ'' t) (Icc a b) t)
    (h3 : ∀ t ∈ Icc a b, κ ≤ φ'' t) {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    φ s + φ' s * (t - s) + κ / 2 * (t - s) ^ 2 ≤ φ t := by
  have hd : ∀ u ∈ Icc a b, HasDerivWithinAt
      (fun u => φ u - φ' s * (u - s) - κ / 2 * (u - s) ^ 2)
      (φ' u - φ' s - κ * (u - s)) (Icc a b) u := fun u hu => by
    have h4 : HasDerivAt (fun u : ℝ => φ' s * (u - s)) (φ' s) u := by
      simpa using ((hasDerivAt_id u).sub_const s).const_mul (φ' s)
    have h5 : HasDerivAt (fun u : ℝ => κ / 2 * (u - s) ^ 2) (κ * (u - s)) u := by
      refine ((((hasDerivAt_id u).sub_const s).pow 2).const_mul _).congr_deriv ?_
      simp only [id, Nat.cast_ofNat]; ring
    exact ((h1 u hu).fun_sub h4.hasDerivWithinAt).fun_sub h5.hasDerivWithinAt
  rcases le_total s t with hst | hst
  · have h6 := growth_of_deriv_ge (a := s) (b := b) (κ := 0)
      (fun u hu => (hd u ⟨hs.1.trans hu.1, hu.2⟩).mono (Icc_subset_Icc_left hs.1))
      (fun u hu => by
        have := growth_of_deriv_ge h2 h3 hs ⟨hs.1.trans hu.1, hu.2⟩ hu.1
        linarith) ⟨le_rfl, hs.2⟩ ⟨hst, ht.2⟩ hst
    simp only [zero_mul, sub_self, mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow] at h6
    linarith
  · have h6 := growth_of_deriv_ge (a := a) (b := s) (κ := 0)
      (fun u hu => ((hd u ⟨hu.1, hu.2.trans hs.2⟩).mono (Icc_subset_Icc_right hs.2)).fun_neg)
      (fun u hu => by
        have := growth_of_deriv_ge h2 h3 ⟨hu.1, hu.2.trans hs.2⟩ hs hu.2
        linarith) ⟨ht.1, hst⟩ ⟨hs.1, le_rfl⟩ hst
    simp only [zero_mul, sub_self, mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow] at h6
    linarith

/-- **Convexity from an off-centre point.** For a unit-speed shell geodesic and any `p` with
`‖γ t + p‖ ≤ ρ`, the function `‖γ + p‖² / 2` has second derivative at least
`convexConst c₀ C M ρ = (1 - 3 / (2 c₀) M ρ) / C`. -/
theorem second_deriv_ge_offset (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M) {ρ : ℝ}
    (hconv : 3 / (2 * c₀) * M * ρ < 1) (hg : CollarMetricBounds g Dg r₀ R c₀ C M)
    (h : ShellGeodesicOn g Dg γ γ' γ'' r₀ R a b) {t : ℝ} (ht : t ∈ Icc a b) {p : E3}
    (hp : ‖γ t + p‖ ≤ ρ) :
    convexConst c₀ C M ρ ≤ ‖γ' t‖ ^ 2 + inner ℝ (γ t + p) (γ'' t) := by
  have h1 := hg.lower _ (h.in_shell t ht) (γ'' t)
  have h2 := h.ode t ht (γ'' t)
  have h3 := koszul_bound (hg.deriv_bd _ (h.in_shell t ht)) (γ' t) (γ'' t)
  have h4 : ‖γ'' t‖ ≤ 3 / (2 * c₀) * M * ‖γ' t‖ ^ 2 := by
    have h5 : c₀ * ‖γ'' t‖ ^ 2 ≤ 3 / 2 * M * ‖γ' t‖ ^ 2 * ‖γ'' t‖ := by
      linarith [(abs_le.1 h3).1]
    have h6 : 3 / (2 * c₀) * M * ‖γ' t‖ ^ 2 = 3 / 2 * M * ‖γ' t‖ ^ 2 / c₀ := by field_simp
    rw [h6, le_div_iff₀ hc₀]
    rcases (norm_nonneg (γ'' t)).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul]; positivity
    · nlinarith
  have h5 : 1 / C ≤ ‖γ' t‖ ^ 2 := by
    have h6 := hg.upper _ (h.in_shell t ht) (γ' t)
    rw [h.unit t ht] at h6
    rw [div_le_iff₀ hC]; linarith
  have h7 : -(ρ * (3 / (2 * c₀) * M * ‖γ' t‖ ^ 2)) ≤ inner ℝ (γ t + p) (γ'' t) := by
    refine (neg_le_neg ?_).trans (neg_le_of_abs_le (abs_real_inner_le_norm (γ t + p) (γ'' t)))
    exact mul_le_mul hp h4 (norm_nonneg _) ((norm_nonneg _).trans hp)
  calc convexConst c₀ C M ρ = (1 - 3 / (2 * c₀) * M * ρ) * (1 / C) := by
        rw [convexConst]; ring
    _ ≤ (1 - 3 / (2 * c₀) * M * ρ) * ‖γ' t‖ ^ 2 :=
        mul_le_mul_of_nonneg_left h5 (by linarith)
    _ ≤ _ := by linarith

lemma norm_add_offset_le (hd : 0 ≤ d) (hx : ‖x₀‖ = r) (hrR : r ≤ R) {z : E3} (hz : ‖z‖ ≤ R) :
    ‖z + d • x₀‖ ≤ (1 + d) * R := by
  have h3 := norm_add_le z (d • x₀)
  rw [norm_offset hd hx] at h3
  nlinarith

/-- **The depth lies above a parabola along every shell geodesic**, read from any time `s`. -/
theorem capDepth_ge (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M) (hd : 0 ≤ d) (hx : ‖x₀‖ = r)
    (hrR : r ≤ R) (hconv : 3 / (2 * c₀) * M * ((1 + d) * R) < 1)
    (hg : CollarMetricBounds g Dg r₀ R c₀ C M) (h : ShellGeodesicOn g Dg γ γ' γ'' r₀ R a b)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    capDepth x₀ d r η (γ s) + inner ℝ (γ s + d • x₀) (γ' s) * (t - s)
      + convexConst c₀ C M ((1 + d) * R) / 2 * (t - s) ^ 2 ≤ capDepth x₀ d r η (γ t) := by
  refine taylor_ge (φ := fun u => capDepth x₀ d r η (γ u))
    (φ' := fun u => inner ℝ (γ u + d • x₀) (γ' u))
    (φ'' := fun u => ‖γ' u‖ ^ 2 + inner ℝ (γ u + d • x₀) (γ'' u)) (fun u hu => ?_)
    (fun u hu => ?_) (fun u hu => ?_) hs ht
  · have h1 := ((((h.hasDeriv_γ u hu).add_const (d • x₀)).norm_sq).sub_const
      (((1 + d) * r - η) ^ 2)).div_const 2
    refine h1.congr_deriv ?_
    ring
  · have h1 := ((h.hasDeriv_γ u hu).add_const (d • x₀)).inner ℝ (h.hasDeriv_γ' u hu)
    refine h1.congr_deriv ?_
    rw [real_inner_self_eq_norm_sq]; ring
  · exact second_deriv_ge_offset hc₀ hC hM hconv hg h hu
      (norm_add_offset_le hd hx hrR (h.in_shell u hu).2)

/-- **The artificial boundary is never reached from the admissible cone.** If a shell geodesic is
in the cone at ONE time, its depth is positive at EVERY time of its interval. -/
theorem capDepth_pos_of_cone (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M) (hd : 0 ≤ d)
    (hx : ‖x₀‖ = r) (hrR : r ≤ R) (hconv : 3 / (2 * c₀) * M * ((1 + d) * R) < 1)
    (hg : CollarMetricBounds g Dg r₀ R c₀ C M) (h : ShellGeodesicOn g Dg γ γ' γ'' r₀ R a b)
    {s t : ℝ} (hs : s ∈ Icc a b)
    (hcone : InCapCone x₀ d r η (convexConst c₀ C M ((1 + d) * R)) (γ s) (γ' s))
    (ht : t ∈ Icc a b) : 0 < capDepth x₀ d r η (γ t) := by
  have hκ : 0 < convexConst c₀ C M ((1 + d) * R) := div_pos (by linarith) hC
  refine lt_of_lt_of_le ?_ (capDepth_ge hc₀ hC hM hd hx hrR hconv hg h hs ht)
  rw [InCapCone] at hcone
  set κ := convexConst c₀ C M ((1 + d) * R)
  set p := inner ℝ (γ s + d • x₀) (γ' s)
  have h1 : 0 ≤ (κ * (t - s) + p) ^ 2 := sq_nonneg _
  have h2 : 0 < 2 * κ * (capDepth x₀ d r η (γ s) + p * (t - s) + κ / 2 * (t - s) ^ 2) := by
    nlinarith
  exact pos_of_mul_pos_right h2 (by linarith)

/-- Hence, while it is in the ball of radius `r`, such a geodesic is in the cap. -/
theorem mem_lensCap_of_cone (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M) (hd : 0 ≤ d)
    (hx : ‖x₀‖ = r) (hrR : r ≤ R) (hη : η ≤ (1 + d) * r)
    (hconv : 3 / (2 * c₀) * M * ((1 + d) * R) < 1)
    (hg : CollarMetricBounds g Dg r₀ R c₀ C M) (h : ShellGeodesicOn g Dg γ γ' γ'' r₀ R a b)
    {s t : ℝ} (hs : s ∈ Icc a b)
    (hcone : InCapCone x₀ d r η (convexConst c₀ C M ((1 + d) * R)) (γ s) (γ' s))
    (ht : t ∈ Icc a b) (htr : ‖γ t‖ ≤ r) : γ t ∈ lensCap x₀ d r η :=
  (mem_lensCap_iff hη).2 ⟨htr, capDepth_pos_of_cone hc₀ hC hM hd hx hrR hconv hg h hs hcone ht⟩

/-- **The data of the truncated function.** If `f` vanishes on the shell outside radius `r`, then
along every shell geodesic with one admissible launch, truncating `f` to the cap changes nothing. -/
theorem integral_indicator_lensCap (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M) (hd : 0 ≤ d)
    (hx : ‖x₀‖ = r) (hrR : r ≤ R) (hη : η ≤ (1 + d) * r) (hab : a ≤ b)
    (hconv : 3 / (2 * c₀) * M * ((1 + d) * R) < 1)
    (hg : CollarMetricBounds g Dg r₀ R c₀ C M) (h : ShellGeodesicOn g Dg γ γ' γ'' r₀ R a b)
    {s : ℝ} (hs : s ∈ Icc a b)
    (hcone : InCapCone x₀ d r η (convexConst c₀ C M ((1 + d) * R)) (γ s) (γ' s))
    {f : E3 → ℝ} (hf : ∀ z ∈ outerShell3D r₀ R, r < ‖z‖ → f z = 0) :
    ∫ t in a..b, (lensCap x₀ d r η).indicator f (γ t) = ∫ t in a..b, f (γ t) := by
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le hab] at ht
  rcases le_or_gt ‖γ t‖ r with h1 | h1
  · exact indicator_of_mem (mem_lensCap_of_cone hc₀ hC hM hd hx hrR hη hconv hg h hs hcone ht h1) f
  · have h2 : γ t ∉ lensCap x₀ d r η := fun h2 => absurd h2.1 (not_le.2 h1)
    rw [indicator_of_notMem h2, hf _ (h.in_shell t ht) h1]

/-! ## Existence: admissible launches give chords of the shell -/

/-- First exit through the outer sphere, for a curve that cannot leave a good region otherwise. -/
lemma exists_first_exit {α : ℝ → E3 × E3} {T V : ℝ}
    (hc : ContinuousOn α (Icc 0 T)) (h0 : r₀ < ‖(α 0).1‖ ∧ ‖(α 0).1‖ < R ∧ ‖(α 0).2‖ < V)
    (hgood : ∀ b ∈ Icc 0 T, (∀ t ∈ Icc 0 b, (α t).1 ∈ outerShell3D r₀ R ∧ ‖(α t).2‖ ≤ V) →
      r₀ < ‖(α b).1‖ ∧ ‖(α b).2‖ < V)
    (hbad : ¬ ∀ t ∈ Icc 0 T, (α t).1 ∈ outerShell3D r₀ R ∧ ‖(α t).2‖ ≤ V) :
    ∃ t₁ ∈ Ioc 0 T, (∀ t ∈ Icc 0 t₁, (α t).1 ∈ outerShell3D r₀ R ∧ ‖(α t).2‖ ≤ V) ∧
      ‖(α t₁).1‖ = R := by
  set Z : Set (E3 × E3) := {z | R ≤ ‖z.1‖ ∨ V ≤ ‖z.2‖ ∨ ‖z.1‖ ≤ r₀} with hZ
  have hZc : IsClosed Z :=
    (isClosed_le continuous_const (continuous_norm.comp continuous_fst)).union
      ((isClosed_le continuous_const (continuous_norm.comp continuous_snd)).union
        (isClosed_le (continuous_norm.comp continuous_fst) continuous_const))
  set H := Icc 0 T ∩ α ⁻¹' Z with hH
  have hHc : IsClosed H := hc.preimage_isClosed_of_isClosed isClosed_Icc hZc
  have hout : ∀ t ∈ Icc 0 T, t ∉ H → (α t).1 ∈ outerShell3D r₀ R ∧ ‖(α t).2‖ ≤ V := by
    intro t ht hn
    simp only [hH, mem_inter_iff, mem_preimage, hZ, mem_ofPred_eq, not_and, not_or, not_le] at hn
    obtain ⟨h1, h2, h3⟩ := hn ht
    exact ⟨⟨h3.le, h1.le⟩, h2.le⟩
  have hne : H.Nonempty := by
    by_contra hE
    rw [not_nonempty_iff_eq_empty] at hE
    exact hbad fun t ht => hout t ht (hE ▸ notMem_empty t)
  have hbdd : BddBelow H := ⟨0, fun t ht => ht.1.1⟩
  have hmem : sInf H ∈ H := hHc.csInf_mem hne hbdd
  set t₁ := sInf H
  have hpos : 0 < t₁ := by
    rcases hmem.1.1.lt_or_eq with h | h
    · exact h
    · exfalso
      have h1 := hmem.2
      rw [← h] at h1
      rcases h1 with h1 | h1 | h1
      · exact absurd h1 (not_le.2 h0.2.1)
      · exact absurd h1 (not_le.2 h0.2.2)
      · exact absurd h1 (not_le.2 h0.1)
  have hbefore : ∀ t ∈ Ico 0 t₁, (α t).1 ∈ outerShell3D r₀ R ∧ ‖(α t).2‖ ≤ V := fun t ht =>
    hout t ⟨ht.1, ht.2.le.trans hmem.1.2⟩ fun h => absurd (csInf_le hbdd h) (not_le.2 ht.2)
  have hSg : IsClosed {z : E3 × E3 | (r₀ ≤ ‖z.1‖ ∧ ‖z.1‖ ≤ R) ∧ ‖z.2‖ ≤ V} :=
    ((isClosed_le continuous_const (continuous_norm.comp continuous_fst)).inter
      (isClosed_le (continuous_norm.comp continuous_fst) continuous_const)).inter
        (isClosed_le (continuous_norm.comp continuous_snd) continuous_const)
  have hend : (α t₁).1 ∈ outerShell3D r₀ R ∧ ‖(α t₁).2‖ ≤ V := by
    have hcw : ContinuousWithinAt α (Ico 0 t₁) t₁ :=
      (hc t₁ hmem.1).mono fun t ht => ⟨ht.1, ht.2.le.trans hmem.1.2⟩
    have hcl : t₁ ∈ closure (Ico 0 t₁) := by
      rw [closure_Ico hpos.ne]; exact ⟨hpos.le, le_rfl⟩
    refine hSg.closure_subset_iff.2 ?_ (hcw.mem_closure_image hcl)
    rintro _ ⟨t, ht, rfl⟩
    exact hbefore t ht
  have hG : ∀ t ∈ Icc 0 t₁, (α t).1 ∈ outerShell3D r₀ R ∧ ‖(α t).2‖ ≤ V := fun t ht => by
    rcases ht.2.lt_or_eq with h | h
    · exact hbefore t ⟨ht.1, h⟩
    · rw [h]; exact hend
  have h2 := hgood t₁ hmem.1 hG
  refine ⟨t₁, ⟨hpos, hmem.1.2⟩, hG, ?_⟩
  rcases hmem.2 with h | h | h
  · exact le_antisymm hend.1.2 h
  · exact absurd h (not_le.2 h2.2)
  · exact absurd h (not_le.2 h2.1)

/-- The forward half of `exists_shell_chord_of_cone`, for a curve solving the geodesic equation as
long as it stays in the shell with speed at most `V`. -/
lemma forward_exit_of_cone (hR : 0 < R) (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M) (hd : 0 ≤ d)
    (hx : ‖x₀‖ = r) (hrR : r ≤ R) (hη : η ≤ r - r₀)
    (hconv : 3 / (2 * c₀) * M * ((1 + d) * R) < 1)
    (hg : CollarMetricBounds g Dg r₀ R c₀ C M) {α : ℝ → E3 × E3} {T V : ℝ} (hT : 0 ≤ T)
    (hV0 : 0 ≤ V) (hV : 1 < c₀ * V ^ 2) (hc : ContinuousOn α (Icc 0 T))
    (hα : ∀ t ∈ Icc 0 T, (α t).1 ∈ outerShell3D r₀ R → ‖(α t).2‖ ≤ V →
      HasDerivWithinAt (fun s => (α s).1) (α t).2 (Icc 0 T) t ∧
        HasDerivWithinAt (fun s => (α s).2) (christoffel g Dg (α t).1 (α t).2) (Icc 0 T) t)
    (hzR : ‖(α 0).1‖ < R) (hunit : g (α 0).1 (α 0).2 (α 0).2 = 1)
    (hcone : InCapCone x₀ d r η (convexConst c₀ C M ((1 + d) * R)) (α 0).1 (α 0).2)
    (hTl : 2 * (|inner ℝ ((α 0).1 + d • x₀) (α 0).2| + ((1 + d) * R) ^ 2
      + convexConst c₀ C M ((1 + d) * R)) ≤ convexConst c₀ C M ((1 + d) * R) * T) :
    ∃ t₁ ∈ Ioc 0 T, (∀ t ∈ Icc 0 t₁, (α t).1 ∈ outerShell3D r₀ R ∧ ‖(α t).2‖ ≤ V) ∧
      ‖(α t₁).1‖ = R := by
  have hκ : 0 < convexConst c₀ C M ((1 + d) * R) := div_pos (by linarith) hC
  have hz0 : r₀ < ‖(α 0).1‖ := by
    linarith [norm_gt_of_capDepth_pos hd hx (hcone.capDepth_pos hκ)]
  have hsmall : ∀ {x v : E3}, x ∈ outerShell3D r₀ R → g x v v = 1 → ‖v‖ < V := by
    intro x v hxs hu
    have h1 := hg.lower _ hxs v
    rw [hu] at h1
    refine lt_of_pow_lt_pow_left₀ 2 hV0 ?_
    by_contra hcon
    nlinarith [not_lt.1 hcon]
  have hgeo : ∀ b ∈ Icc 0 T, (∀ t ∈ Icc 0 b, (α t).1 ∈ outerShell3D r₀ R ∧ ‖(α t).2‖ ≤ V) →
      ShellGeodesicOn g Dg (fun t => (α t).1) (fun t => (α t).2)
        (fun t => christoffel g Dg (α t).1 (α t).2) r₀ R 0 b := by
    intro b hb hG
    have hsub : Icc 0 b ⊆ Icc 0 T := Icc_subset_Icc_right hb.2
    have h1 := fun t (ht : t ∈ Icc 0 b) => ((hα t (hsub ht) (hG t ht).1 (hG t ht).2).1).mono hsub
    have h2 := fun t (ht : t ∈ Icc 0 b) => ((hα t (hsub ht) (hG t ht).1 (hG t ht).2).2).mono hsub
    have h3 : ∀ t ∈ Icc 0 b, ∀ w : E3, g (α t).1 (christoffel g Dg (α t).1 (α t).2) w
        + koszulForm Dg (α t).1 (α t).2 w = 0 := fun t ht w =>
      christoffel_spec hR hg.deriv hc₀ (shell_subset_ball (hG t ht).1)
        (hg.lower _ (hG t ht).1) _ w
    refine ⟨fun t ht => (hG t ht).1, h1, h2, h3, fun t ht => ?_⟩
    exact (speed_const_Icc hg (fun t ht => (hG t ht).1) h1 h2 h3 ⟨le_rfl, hb.1⟩ ht).trans hunit
  refine exists_first_exit hc ⟨hz0, hzR, hsmall ⟨hz0.le, hzR.le⟩ hunit⟩ (fun b hb hG => ?_)
    fun hG => ?_
  · have h := hgeo b hb hG
    have hbm : b ∈ Icc 0 b := ⟨hb.1, le_rfl⟩
    have h1 := capDepth_pos_of_cone hc₀ hC hM hd hx hrR hconv hg h ⟨le_rfl, hb.1⟩ hcone hbm
    exact ⟨by linarith [norm_gt_of_capDepth_pos hd hx h1],
      hsmall (hG b hbm).1 (h.unit b hbm)⟩
  · have h := hgeo T ⟨hT, le_rfl⟩ hG
    have hTm : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
    have h1 := capDepth_ge (η := η) hc₀ hC hM hd hx hrR hconv hg h ⟨le_rfl, hT⟩ hTm
    have h2 := hcone.capDepth_pos hκ
    have h3 := pow_le_pow_left₀ (norm_nonneg _)
      (norm_add_offset_le hd hx hrR (hG T hTm).1.2) 2
    have h4 : capDepth x₀ d r η (α T).1 ≤ ((1 + d) * R) ^ 2 / 2 := by
      rw [capDepth]; linarith [sq_nonneg ((1 + d) * r - η)]
    have h5 := neg_abs_le (inner ℝ ((α 0).1 + d • x₀) (α 0).2)
    simp only [sub_zero] at h1
    set κ := convexConst c₀ C M ((1 + d) * R)
    set p := inner ℝ ((α 0).1 + d • x₀) (α 0).2
    set W := ((1 + d) * R) ^ 2
    have hW : 0 ≤ W := sq_nonneg _
    have hT2 : 2 ≤ T := by
      by_contra hcon
      nlinarith [abs_nonneg p, not_le.1 hcon]
    have h6 : T * (W + κ) ≤ p * T + κ / 2 * T ^ 2 := by nlinarith
    nlinarith

/-- **Admissible launches are chords of the shell.** From every `z` with `‖z‖ < R` and every
`g`-unit `v` in the cone, the geodesic exists, stays in `r₀ ≤ ‖x‖ ≤ R`, and reaches the outer sphere
`S_R` in BOTH time directions. No tangency to a sphere about the origin is needed. -/
theorem exists_shell_chord_of_cone (hR : 0 < R) (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M)
    (hK0 : 0 ≤ K) (hd : 0 ≤ d) (hx : ‖x₀‖ = r) (hrR : r ≤ R) (hη : η ≤ r - r₀)
    (hconv : 3 / (2 * c₀) * M * ((1 + d) * R) < 1)
    (hg : CollarMetricBounds g Dg r₀ R c₀ C M) (hK : DerivLipschitz Dg R K) {z v : E3}
    (hzR : ‖z‖ < R) (hunit : g z v v = 1)
    (hcone : InCapCone x₀ d r η (convexConst c₀ C M ((1 + d) * R)) z v) :
    ∃ (γ γ' γ'' : ℝ → E3) (a b : ℝ), a < 0 ∧ 0 < b ∧
      ShellGeodesicOn g Dg γ γ' γ'' r₀ R a b ∧ γ 0 = z ∧ γ' 0 = v ∧ ‖γ a‖ = R ∧ ‖γ b‖ = R := by
  have hκ : 0 < convexConst c₀ C M ((1 + d) * R) := div_pos (by linarith) hC
  have hneg : ∀ x ∈ outerShell3D r₀ R, ∀ v : E3,
      christoffel g Dg x (-v) = christoffel g Dg x v := fun x hxs v =>
    eq_of_coercive hc₀ (hg.lower x hxs) fun w => by
      have h1 := christoffel_spec hR hg.deriv hc₀ (shell_subset_ball hxs) (hg.lower x hxs) (-v) w
      have h2 := christoffel_spec hR hg.deriv hc₀ (shell_subset_ball hxs) (hg.lower x hxs) v w
      rw [koszulForm_neg (Dg_sub_left hR hg.deriv (shell_subset_ball hxs))
        (Dg_sub_right hR hg.deriv (shell_subset_ball hxs))] at h1
      linarith
  set V := √(2 / c₀) with hVdef
  have hV0 : 0 ≤ V := Real.sqrt_nonneg _
  have hV : 1 < c₀ * V ^ 2 := by
    rw [hVdef, Real.sq_sqrt (by positivity), mul_div_cancel₀ _ hc₀.ne']; norm_num
  set S : Set (E3 × E3) := outerShell3D r₀ R ×ˢ Metric.closedBall (0 : E3) V
  set F : E3 × E3 → E3 × E3 := fun p => (p.2, christoffel g Dg p.1 p.2) with hFdef
  obtain ⟨L, hFl⟩ := flow_lipschitz hR hc₀ hM hK0 hg hK V hV0
  have hFb : ∀ p ∈ S, ‖F p‖ ≤ max V ((3 / 2) * M * V ^ 2 / c₀) := by
    intro p hp
    have hv := mem_closedBall_zero_iff.1 hp.2
    refine norm_prod_le_iff.2 ⟨hv.trans (le_max_left _ _), ?_⟩
    refine (norm_christoffel_le hR hg.deriv hc₀ hM hg.deriv_bd (shell_subset_ball hp.1) hp.1
      (hg.lower _ hp.1) p.2).trans ((?_ : _ ≤ (3 / 2) * M * V ^ 2 / c₀).trans (le_max_right _ _))
    gcongr
  obtain ⟨G, hGF, ⟨KG, hGl⟩, ⟨MG, hGb⟩⟩ := exists_lipschitz_bounded_extension hFl hFb
  set κ := convexConst c₀ C M ((1 + d) * R) with hκdef
  set T := 2 * (|inner ℝ (z + d • x₀) v| + ((1 + d) * R) ^ 2 + κ) / κ with hTdef
  have hT : 0 ≤ T := by positivity
  have hTl : 2 * (|inner ℝ (z + d • x₀) v| + ((1 + d) * R) ^ 2 + κ) ≤ κ * T := by
    rw [hTdef, mul_div_cancel₀ _ hκ.ne']
  obtain ⟨α, hα0, hαd⟩ := exists_solution_Icc_of_lipschitz_bounded hGl hGb (z, v) hT
  have hαc : ContinuousOn α (Icc (-T) T) := fun t ht => (hαd t ht).continuousWithinAt
  have hαF : ∀ t ∈ Icc (-T) T, α t ∈ S → HasDerivWithinAt α (F (α t)) (Icc (-T) T) t :=
    fun t ht hS => by
      rw [show F (α t) = G (α t) from hGF hS]; exact hαd t ht
  have hsub : Icc 0 T ⊆ Icc (-T) T := Icc_subset_Icc_left (by linarith)
  have hmemS : ∀ {x v : E3}, x ∈ outerShell3D r₀ R → ‖v‖ ≤ V → (x, v) ∈ S := fun hx hv =>
    ⟨hx, mem_closedBall_zero_iff.2 hv⟩
  obtain ⟨b, hb, hbG, hbR⟩ := forward_exit_of_cone hR hc₀ hC hM hd hx hrR hη hconv hg
    (α := α) (T := T) hT hV0 hV (hαc.mono hsub)
    (fun t ht hx hv => hasDerivWithinAt_prod_parts
      ((hαF t (hsub ht) (hmemS hx hv)).mono hsub))
    (by rw [hα0]; exact hzR) (by rw [hα0]; exact hunit) (by rw [hα0]; exact hcone)
    (by rw [hα0]; exact hTl)
  have hm : MapsTo (fun t : ℝ => -t) (Icc 0 T) (Icc (-T) T) := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hβc : ContinuousOn (fun t => α (-t)) (Icc 0 T) := hαc.comp continuous_neg.continuousOn hm
  obtain ⟨a, ha, haG, haR⟩ := forward_exit_of_cone hR hc₀ hC hM hd hx hrR hη hconv hg
    (α := fun t => ((α (-t)).1, -(α (-t)).2)) (T := T) hT hV0 hV
    ((continuous_fst.comp_continuousOn hβc).prodMk (continuous_snd.comp_continuousOn hβc).neg)
    (fun t ht hx hv => by
      have hS : α (-t) ∈ S := hmemS hx (by simpa using hv)
      have h1 := (hαF (-t) (hm ht) hS).scomp t (hasDerivWithinAt_neg (x := t) (s := Icc 0 T)) hm
      have h2 : HasDerivWithinAt (fun s => α (-s)) (-(F (α (-t)))) (Icc 0 T) t := by
        rw [show -(F (α (-t))) = (-1 : ℝ) • F (α (-t)) by simp]
        exact h1
      obtain ⟨d1, d2⟩ := hasDerivWithinAt_prod_parts h2
      refine ⟨d1, ?_⟩
      have d3 := d2.neg
      simp only [neg_neg, hFdef] at d3
      dsimp only
      rw [hneg _ hx]
      exact d3)
    (by simpa [hα0] using hzR) (by simpa [hα0] using hunit) (by simpa [hα0] using hcone.neg)
    (by simpa [hα0] using hTl)
  have hI : Icc (-a) b ⊆ Icc (-T) T := Icc_subset_Icc (by linarith [ha.2]) hb.2
  have hinS : ∀ t ∈ Icc (-a) b, (α t).1 ∈ outerShell3D r₀ R ∧ ‖(α t).2‖ ≤ V := by
    intro t ht
    rcases le_or_gt 0 t with h | h
    · exact hbG t ⟨h, ht.2⟩
    · have h1 := haG (-t) ⟨by linarith, by linarith [ht.1]⟩
      simpa using h1
  have hd1 := fun t (ht : t ∈ Icc (-a) b) => hasDerivWithinAt_prod_parts
    ((hαF t (hI ht) (hmemS (hinS t ht).1 (hinS t ht).2)).mono hI)
  have hode : ∀ t ∈ Icc (-a) b, ∀ w : E3, g (α t).1 (christoffel g Dg (α t).1 (α t).2) w
      + koszulForm Dg (α t).1 (α t).2 w = 0 := fun t ht w =>
    christoffel_spec hR hg.deriv hc₀ (shell_subset_ball (hinS t ht).1)
      (hg.lower _ (hinS t ht).1) _ w
  have h0 : (0 : ℝ) ∈ Icc (-a) b := ⟨by linarith [ha.1], hb.1.le⟩
  refine ⟨fun t => (α t).1, fun t => (α t).2, fun t => christoffel g Dg (α t).1 (α t).2, -a, b,
    by linarith [ha.1], hb.1, ⟨fun t ht => (hinS t ht).1, fun t ht => (hd1 t ht).1,
      fun t ht => (hd1 t ht).2, hode, fun t ht => ?_⟩, by simp [hα0], by simp [hα0], haR, hbR⟩
  rw [speed_const_Icc hg (fun t ht => (hinS t ht).1) (fun t ht => (hd1 t ht).1)
    (fun t ht => (hd1 t ht).2) hode h0 ht, hα0]
  exact hunit

end Geodesics

/-! ## A fixed slope cut-off does not work -/

/-- In three dimensions two vectors have a common normal of `g`-length one. -/
lemma exists_unit_orthogonal {B : E3 →L[ℝ] E3 →L[ℝ] ℝ} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hB : ∀ w, c₀ * ‖w‖ ^ 2 ≤ B w w) (x y : E3) :
    ∃ v : E3, B v v = 1 ∧ inner ℝ x v = 0 ∧ inner ℝ y v = 0 := by
  let L : E3 →ₗ[ℝ] ℝ × ℝ := (innerₛₗ ℝ x).prod (innerₛₗ ℝ y)
  have h1 : LinearMap.ker L ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simp)
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h1
  have h2 : inner ℝ x w = 0 ∧ inner ℝ y w = 0 := by
    have h3 : L w = 0 := hw
    exact ⟨congrArg Prod.fst h3, congrArg Prod.snd h3⟩
  have h4 : 0 < B w w := lt_of_lt_of_le (by positivity) (hB w)
  refine ⟨(√(B w w))⁻¹ • w, ?_, by rw [inner_smul_right, h2.1, mul_zero],
    by rw [inner_smul_right, h2.2, mul_zero]⟩
  rw [map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
    Real.mul_self_sqrt h4.le, inv_mul_cancel₀ h4.ne']

/-- **No positive slope is safe on the whole cap**, already for straight lines. For every `s > 0`
there are a point `z` of the cap and a unit vector `e ⊥ x₀` such that the line from `z` with
velocity `e - s x₀ / r` (slope `s` against the axis of the cap) is, at some later time, below the
artificial boundary while still strictly inside the ball of radius `r`. So a normal operator that
integrates over all slopes `|s| ≤ S` at every point of the cap uses rays that leave the cap through
its lower face, for every `S > 0`. -/
theorem exists_line_leaving_lensCap {x₀ : E3} {d r η : ℝ} (hd : 0 ≤ d) (hx : ‖x₀‖ = r)
    (hη : 0 < η) (hηr : η < r) {s : ℝ} (hs : 0 < s) :
    ∃ z ∈ lensCap x₀ d r η, ∃ e : E3, ‖e‖ = 1 ∧ inner ℝ x₀ e = 0 ∧ ∃ t : ℝ, 0 < t ∧
      ‖z + t • (e - (s / r) • x₀)‖ < r ∧ capDepth x₀ d r η (z + t • (e - (s / r) • x₀)) < 0 := by
  have hr : 0 < r := hη.trans hηr
  obtain ⟨e, he, hxe, -⟩ := exists_unit_orthogonal (B := innerSL ℝ) one_pos
    (fun w => by rw [innerSL_apply_apply, real_inner_self_eq_norm_sq, one_mul]) x₀ x₀
  have he1 : ‖e‖ = 1 := by
    rw [innerSL_apply_apply, real_inner_self_eq_norm_sq] at he
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 he
  -- Pythagoras in the plane of `x₀` and `e`
  have pyth : ∀ p τ : ℝ, ‖(p / r) • x₀ + τ • e‖ ^ 2 = p ^ 2 + τ ^ 2 := fun p τ => by
    rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right, hxe, he1, hx,
      mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    field_simp
    simp
  set A := (1 + d) * r - η with hA
  have hA0 : r - η ≤ A := by rw [hA]; nlinarith
  have hB0 : 0 < r - η := by linarith
  have hA1 : 0 < A := hB0.trans_le hA0
  obtain ⟨τ, hτ, hτ1, hτ2⟩ : ∃ τ > 0, τ * (1 + s ^ 2) ≤ A * s ∧
      τ * (4 * A * s) ≤ η ^ 2 := by
    refine ⟨min (A * s / (1 + s ^ 2)) (η ^ 2 / (4 * A * s)), by positivity, ?_, ?_⟩
    · exact (le_div_iff₀ (by positivity)).1 (min_le_left _ _)
    · exact (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  -- the point of the line at signed time `σ` after it crosses the axis on the lower face
  have pos : ∀ σ : ℝ, ((r - η - σ * s) / r) • x₀ + σ • e
      = ((r - η + τ * s) / r) • x₀ + (-τ) • e + (σ + τ) • (e - (s / r) • x₀) := fun σ => by
    module
  have off : ∀ p σ : ℝ, (p / r) • x₀ + σ • e + d • x₀ = ((p + d * r) / r) • x₀ + σ • e :=
    fun p σ => by
      rw [show (p + d * r) / r = p / r + d by field_simp]
      module
  have hτs : 0 < τ * s := mul_pos hτ hs
  have hτ3 : τ ^ 2 * (1 + s ^ 2) ≤ τ * s * A := by nlinarith
  have hnorm : ∀ p : ℝ, p ^ 2 + τ ^ 2 < r ^ 2 → ∀ σ, σ ^ 2 = τ ^ 2 →
      ‖(p / r) • x₀ + σ • e‖ < r := fun p hp σ hσ => by
    refine lt_of_pow_lt_pow_left₀ 2 hr.le ?_
    rw [pyth, hσ]; exact hp
  refine ⟨((r - η + τ * s) / r) • x₀ + (-τ) • e, ⟨(hnorm _ ?_ _ (neg_sq τ)).le, ?_⟩, e, he1, hxe,
    τ + τ, by linarith, ?_, ?_⟩
  · nlinarith
  · refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
    rw [off, pyth, show r - η + τ * s + d * r = A + τ * s by rw [hA]; ring, ← hA]
    nlinarith [sq_nonneg τ]
  · rw [← pos]
    refine hnorm _ ?_ _ rfl
    nlinarith
  · rw [← pos, capDepth, off, pyth, show r - η - τ * s + d * r = A - τ * s by rw [hA]; ring, ← hA]
    nlinarith

/-- For straight lines the cone condition is exact: with `κ = 1` (Euclidean metric, unit speed), a
line launched at `z` outside the cone has nonpositive depth at some time. -/
theorem exists_capDepth_nonpos_of_not_cone {x₀ z v : E3} {d r η : ℝ} (hv : ‖v‖ = 1)
    (h : ¬ InCapCone x₀ d r η 1 z v) : ∃ t : ℝ, capDepth x₀ d r η (z + t • v) ≤ 0 := by
  refine ⟨-inner ℝ (z + d • x₀) v, ?_⟩
  rw [InCapCone, not_lt, capDepth] at h
  rw [capDepth, add_right_comm, norm_add_sq_real, inner_smul_right, norm_smul, hv, mul_one,
    Real.norm_eq_abs, sq_abs]
  linarith

/-! ## From lens caps to the shell -/

/-- `f` integrates to zero over every unit-speed chord of the shell. -/
def ShellXRayVanishes (g : Form3D) (Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ) (r₀ R : ℝ) (f : E3 → ℝ) :
    Prop :=
  ∀ (γ γ' γ'' : ℝ → E3) (a b : ℝ), a < b → ShellGeodesicOn g Dg γ γ' γ'' r₀ R a b →
    ‖γ a‖ = R → ‖γ b‖ = R → ∫ t in a..b, f (γ t) = 0

/-- **The local hypothesis: injectivity on one lens cap.** For `f ∈ 𝓕`, continuous on the shell and
zero outside radius `r`: if the TRUNCATED function `1_cap f` integrates to zero over the chords that
are in the admissible cone at some time in the cap, then `f = 0` on the cap.

This is not proved here, except for `f ≥ 0`. For SMOOTH `g` and thin caps it is what the proof of
Uhlmann–Vasy's main theorem gives for this defining function; the theorem itself says that some
defining function works. For metrics that are only `C^{1,1}`, as allowed here, it is not known from
their work. -/
def LensCapInjectivity (g : Form3D) (Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ) (r₀ R κ : ℝ)
    (𝓕 : Set (E3 → ℝ)) (x₀ : E3) (d r η : ℝ) : Prop :=
  ∀ f ∈ 𝓕, ContinuousOn f (outerShell3D r₀ R) → (∀ z ∈ outerShell3D r₀ R, r < ‖z‖ → f z = 0) →
    (∀ (γ γ' γ'' : ℝ → E3) (a b s : ℝ), a < b → ShellGeodesicOn g Dg γ γ' γ'' r₀ R a b →
      ‖γ a‖ = R → ‖γ b‖ = R → s ∈ Icc a b → γ s ∈ lensCap x₀ d r η →
      InCapCone x₀ d r η κ (γ s) (γ' s) →
      ∫ t in a..b, (lensCap x₀ d r η).indicator f (γ t) = 0) →
    ∀ z ∈ lensCap x₀ d r η, f z = 0

/-- Vanishing on one cap at each point of `S_r`, of a size that may depend on the point, is the
local step of the layer-peeling theorem. No uniformity is needed. -/
theorem isLocalVanishingStep_of_lensCap {f : E3 → ℝ} {r₀ R r : ℝ}
    (h : (∀ z ∈ outerShell3D r₀ R, r < ‖z‖ → f z = 0) → ∀ x₀ : E3, ‖x₀‖ = r →
      ∃ d η : ℝ, 0 ≤ d ∧ 0 < η ∧ ∀ z ∈ lensCap x₀ d r η, z ∈ outerShell3D r₀ R → f z = 0) :
    IsLocalVanishingStep f r₀ R r := by
  intro hout x₀ hx
  have hx' : ‖x₀‖ = r := by simpa using hx
  obtain ⟨d, η, hd, hη, hz⟩ := h hout x₀ hx'
  refine ⟨η, hη, fun z hzm => ?_⟩
  rcases le_or_gt ‖z‖ r with h1 | h1
  · exact hz z (ball_subset_lensCap hd hx' hzm.1 h1) hzm.2
  · exact hout z hzm.2 h1

section Reduction

variable {g : Form3D} {Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {r₀ R c₀ C M K : ℝ} {𝓕 : Set (E3 → ℝ)}

/-- **Lens-cap injectivity gives injectivity on the shell.** Suppose that at every `x₀` with
`r₀ < ‖x₀‖ ≤ R` SOME lens cap (offset `d` and depth `η` depending on `x₀`) has the injectivity
property for the class `𝓕`. Then a continuous `f ∈ 𝓕` whose integrals over the chords of the shell
vanish is zero on the shell. Nothing is assumed below radius `r₀`. -/
theorem shell_xray_injective_of_lensCap (hr₀ : 0 < r₀) (hrR : r₀ < R) (hc₀ : 0 < c₀) (hC : 0 < C)
    (hM : 0 ≤ M) (hg : CollarMetricBounds g Dg r₀ R c₀ C M)
    (hcap : ∀ x₀ : E3, r₀ < ‖x₀‖ → ‖x₀‖ ≤ R → ∃ d η : ℝ, 0 ≤ d ∧ 0 < η ∧ η ≤ ‖x₀‖ - r₀ ∧
      3 / (2 * c₀) * M * ((1 + d) * R) < 1 ∧
      LensCapInjectivity g Dg r₀ R (convexConst c₀ C M ((1 + d) * R)) 𝓕 x₀ d ‖x₀‖ η)
    {f : E3 → ℝ} (hf : f ∈ 𝓕) (hfc : ContinuousOn f (outerShell3D r₀ R))
    (hI : ShellXRayVanishes g Dg r₀ R f) : ∀ z ∈ outerShell3D r₀ R, f z = 0 := by
  refine outer_shell_vanishing_of_continuousOn_3D hr₀ hrR hfc fun r hr => ?_
  refine isLocalVanishingStep_of_lensCap fun hout x₀ hx => ?_
  subst hx
  obtain ⟨d, η, hd, hη, hη', hconv, hinj⟩ := hcap x₀ hr.1 hr.2
  refine ⟨d, η, hd, hη, fun z hz _ => hinj f hf hfc hout ?_ z hz⟩
  intro γ γ' γ'' a b s hab h ha hb hs _ hcone
  rw [integral_indicator_lensCap hc₀ hC hM hd rfl hr.2
    (by nlinarith [mul_nonneg hd (norm_nonneg x₀)]) hab.le hconv hg h hs hcone hout]
  exact hI γ γ' γ'' a b hab h ha hb

/-- A strict convexity condition leaves room for a positive offset. -/
theorem exists_offset (hR : 0 < R) (hc₀ : 0 < c₀) (hM : 0 ≤ M)
    (hconv : 3 / (2 * c₀) * M * R < 1) : ∃ d : ℝ, 0 < d ∧ 3 / (2 * c₀) * M * ((1 + d) * R) < 1 := by
  set q := 3 / (2 * c₀) * M * R with hq
  have hq0 : 0 ≤ q := by positivity
  refine ⟨(1 - q) / 2, by linarith, ?_⟩
  rw [show 3 / (2 * c₀) * M * ((1 + (1 - q) / 2) * R) = q * (1 + (1 - q) / 2) by rw [hq]; ring]
  nlinarith

/-- Functions that are nonnegative on the shell. -/
def nonnegFunctions (r₀ R : ℝ) : Set (E3 → ℝ) := {f | ∀ z ∈ outerShell3D r₀ R, 0 ≤ f z}

/-- **The local hypothesis can be met**: it holds for nonnegative functions, for every metric
satisfying the bounds and every cap. The proof is elementary (one admissible chord through each
point), so this only tests the definitions; the functions of both signs are the actual problem. -/
theorem lensCapInjectivity_nonneg (hr₀ : 0 < r₀) (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M)
    (hK0 : 0 ≤ K) (hg : CollarMetricBounds g Dg r₀ R c₀ C M) (hK : DerivLipschitz Dg R K)
    {x₀ : E3} {d r η : ℝ} (hd : 0 ≤ d) (hx : ‖x₀‖ = r) (hrR : r ≤ R) (hr : r₀ < r)
    (hη : η ≤ r - r₀) (hconv : 3 / (2 * c₀) * M * ((1 + d) * R) < 1) :
    LensCapInjectivity g Dg r₀ R (convexConst c₀ C M ((1 + d) * R)) (nonnegFunctions r₀ R)
      x₀ d r η := by
  intro f hf hfc hout hI
  have hκ : 0 < convexConst c₀ C M ((1 + d) * R) := div_pos (by linarith) hC
  have hη' : η ≤ (1 + d) * r := by nlinarith
  have hsub := lensCap_subset_shell hd hx hrR hη
  -- points strictly inside the outer sphere
  have key : ∀ z ∈ lensCap x₀ d r η, ‖z‖ < R → f z = 0 := by
    intro z hz hzR
    obtain ⟨v, hv, hzv, hxv⟩ := exists_unit_orthogonal hc₀ (hg.lower z (hsub hz)) z x₀
    have hcone : InCapCone x₀ d r η (convexConst c₀ C M ((1 + d) * R)) z v :=
      inCapCone_of_tangent hκ ((mem_lensCap_iff hη').1 hz).2
        (by rw [inner_add_left, inner_smul_left, hzv, hxv]; simp)
    obtain ⟨γ, γ', γ'', a, b, ha, hb, h, h0, h0', hRa, hRb⟩ := exists_shell_chord_of_cone
      (by linarith) hc₀ hC hM hK0 hd hx hrR hη hconv hg hK hzR hv hcone
    have h0m : (0 : ℝ) ∈ Icc a b := ⟨ha.le, hb.le⟩
    have h1 := hI γ γ' γ'' a b 0 (ha.trans hb) h hRa hRb h0m (by rwa [h0]) (by rwa [h0, h0'])
    rw [integral_indicator_lensCap hc₀ hC hM hd hx hrR hη' (ha.trans hb).le hconv hg h h0m
      (by rwa [h0, h0']) hout] at h1
    by_contra hne
    have hpos : 0 < f z := lt_of_le_of_ne (hf z (hsub hz)) (Ne.symm hne)
    refine absurd h1 (ne_of_gt (intervalIntegral.integral_pos (ha.trans hb)
      (hfc.comp (HasDerivWithinAt.continuousOn h.hasDeriv_γ) h.in_shell)
      (fun t ht => hf _ (h.in_shell t (Ioc_subset_Icc_self ht))) ⟨0, h0m, by rwa [h0]⟩))
  intro z hz
  rcases (hsub hz).2.lt_or_eq with hzR | hzR
  · exact key z hz hzR
  -- on the outer sphere: approach `z` radially from inside
  have hpath : Tendsto (fun ε : ℝ => (1 - ε) • z) (𝓝[>] 0) (𝓝 z) :=
    ((show Continuous fun ε : ℝ => (1 - ε) • z by fun_prop).tendsto' 0 z (by simp)).mono_left
      nhdsWithin_le_nhds
  have hlow : ∀ᶠ ε : ℝ in 𝓝[>] 0, (1 + d) * r - η < ‖(1 - ε) • z + d • x₀‖ :=
    ((hpath.add_const (d • x₀)).norm).eventually (lt_mem_nhds hz.2)
  have hin : ∀ᶠ ε : ℝ in 𝓝[>] 0, (1 - ε) • z ∈ lensCap x₀ d r η ∧ ‖(1 - ε) • z‖ < R := by
    filter_upwards [hlow, Ioo_mem_nhdsGT one_pos] with ε h1 h2
    have h3 : ‖(1 - ε) • z‖ < ‖z‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith [h2.2])]
      nlinarith [h2.1, (hr₀.trans_le (hsub hz).1)]
    exact ⟨⟨h3.le.trans hz.1, h1⟩, h3.trans_le hzR.le⟩
  have h1 : Tendsto (fun ε : ℝ => f ((1 - ε) • z)) (𝓝[>] 0) (𝓝 (f z)) :=
    (hfc z (hsub hz)).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hpath, hin.mono fun ε h => hsub h.1⟩)
  exact tendsto_nhds_unique h1
    (tendsto_const_nhds.congr' (hin.mono fun ε h => (key _ h.1 h.2).symm))

/-- The reduction applied to nonnegative functions: a check that its hypotheses are consistent. -/
theorem shell_xray_injective_nonneg (hr₀ : 0 < r₀) (hrR : r₀ < R) (hc₀ : 0 < c₀) (hC : 0 < C)
    (hM : 0 ≤ M) (hK0 : 0 ≤ K) (hconv : 3 / (2 * c₀) * M * R < 1)
    (hg : CollarMetricBounds g Dg r₀ R c₀ C M) (hK : DerivLipschitz Dg R K) {f : E3 → ℝ}
    (hf : ∀ z ∈ outerShell3D r₀ R, 0 ≤ f z) (hfc : ContinuousOn f (outerShell3D r₀ R))
    (hI : ShellXRayVanishes g Dg r₀ R f) : ∀ z ∈ outerShell3D r₀ R, f z = 0 := by
  obtain ⟨d, hd, hconv'⟩ := exists_offset (hr₀.trans hrR) hc₀ hM hconv
  refine shell_xray_injective_of_lensCap hr₀ hrR hc₀ hC hM hg (𝓕 := nonnegFunctions r₀ R)
    (fun x₀ h1 h2 => ⟨d, ‖x₀‖ - r₀, hd.le, by linarith, le_rfl, hconv', ?_⟩) hf hfc hI
  exact lensCapInjectivity_nonneg hr₀ hc₀ hC hM hK0 hg hK hd.le rfl h2 h1 le_rfl hconv'

end Reduction

end MathlibExt.Analysis.Scattering.UVLensCapArtificialBoundary3D
