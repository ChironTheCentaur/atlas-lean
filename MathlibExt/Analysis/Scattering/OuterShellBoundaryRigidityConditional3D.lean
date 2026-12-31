/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D
public import MathlibExt.Analysis.Scattering.CurvedGrazingGeodesicExistencePicard3D
public import MathlibExt.Analysis.Scattering.OuterShellLocalToGlobalLayerPeeling3D

/-!
# Conditional lens rigidity of the outer shell in 3D (NC-17a)

Two metrics on the shell `r₀ ≤ ‖z‖ ≤ R` that satisfy a convexity condition, share the radial gauge
`(g₂ - g₁)(z, ·) = 0` and have the same lens data for chords of the shell are equal there,
**provided** the linearised problem for the known metric is Hölder stable in thin collars. Nothing
is assumed in the core `‖z‖ < r₀`, and the difference of the metrics is not assumed small.

## Main results

* `sameCollarTravelTimes_of_lens`: lens data on `S_R`, with `g₂ = g₁` for `‖z‖ ≥ r_c`, gives equal
  travel times for short rays between points of `S_{r_c}`. Uses existence of two-sided grazing
  geodesics, uniqueness of geodesics (`ShellGeodesicOn.unique`) and radial convexity.
* `collar_interpolation_order`: `‖Dh‖_∞ ≤ A ‖h‖_∞ ^ ((k - 1) / k)` from a `C^k` bound.
* `conditional_outer_shell_rigidity_3D`: the rigidity theorem; no hypothesis below `r₀`.
* `conditional_outer_shell_rigidity_pullback_3D`: the same up to a diffeomorphism fixing `S_R`;
  `exists_diffeo_conditional_rigidity_conformal_3D` also constructs the diffeomorphism when the
  known metric is radial and conformal (this one does have hypotheses in the core).
* `euclid_linearCollarHolderStability_nonneg`: the stability hypothesis is a theorem for nonnegative
  perturbations of the Euclidean metric, with `α = k / (k + 1)`;
  `euclid_outer_shell_rigidity_of_ge_3D` is the resulting unconditional rigidity statement, which
  shows that the hypothesis can be met but is weaker than a direct length comparison.

## What is assumed

`LinearCollarHolderStability g₁ …` is a statement about the known metric `g₁` alone: in collars of
depth `δ`, every radial-gauge tensor `h` with a `C^k` bound satisfies `‖h‖_∞ ≤ K₀ B ^ α`, where `B`
bounds its normalised `g₁`-ray integrals and `K₀` does not depend on `δ`. It is not proved here for
any metric. When the radial lines are normal geodesics of `g₁`, so that the radial gauge is the
normal gauge, it has the shape of the linear estimate behind the theorems of Uhlmann–Vasy and
Stefanov–Uhlmann–Vasy, but it is stronger: their estimates carry an exponential weight that
degenerates at the inner edge of the collar, while this one is in the sup norm up to that edge with
`K₀` independent of `δ`. For other `g₁` even that link is not established. Heuristically `α < 1` is
unavoidable, since a perturbation concentrated near the inner edge of the collar is seen only by
short stretches of rays. The condition `k ≤ 2 (k - 1) α` then forces `k ≥ 3`.

Two further hypotheses are not derived here:

* agreement of the `k`-jets of `g₁, g₂` on `S_R` (part of `HasShellExtension`). The jet theorem of
  `NonRadialNonlinearJetRigidity3D` is not used, since its geodesics have equal exit times on both
  sides, which generic metrics do not provide;
* the radial gauge `(g₂ - g₁)(z, ·) = 0`. The direction `z` is the Euclidean radial one. This is the
  normal gauge of Stefanov–Uhlmann–Vasy only when the radial lines are normal geodesics of `g₁`. A
  diffeomorphism achieving it is constructed only for a radial conformal known metric.

The data are lens data (endpoints, directions and lengths of chords that stay in the shell), not
boundary distances.

## References

No mathematical novelty is claimed. The scheme is that of Stefanov, Uhlmann and Vasy.

* P. Stefanov, G. Uhlmann, *Rigidity for metrics with the same lengths of geodesics*,
  Math. Res. Lett. 5 (1998), 83–96.
* G. Uhlmann, A. Vasy, *The inverse problem for the local geodesic ray transform*,
  Invent. Math. 205 (2016), 83–120.
* P. Stefanov, G. Uhlmann, A. Vasy, *Boundary rigidity with partial data*,
  J. Amer. Math. Soc. 29 (2016), 299–332.
* P. Stefanov, G. Uhlmann, A. Vasy, *Local and global boundary rigidity and the geodesic X-ray
  transform in the normal gauge*, Ann. of Math. 194 (2021), 1–95.
* M. Gromov, *Filling Riemannian manifolds*, J. Differential Geom. 18 (1983), 1–147 (rigidity of
  flat domains from all boundary distances).

The interpolation inequality `collar_interpolation_order` is the standard Landau–Kolmogorov one.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D
open MathlibExt.Analysis.Scattering.BoundaryNormalSolenoidalGauge3D
open MathlibExt.Analysis.Scattering.OuterShellSemigeodesicGauge3D
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D
open MathlibExt.Analysis.Scattering.CurvedGrazingGeodesicExistencePicard3D
open MathlibExt.Analysis.Scattering.OuterShellLocalToGlobalLayerPeeling3D

noncomputable section

namespace MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D

/-- Euclidean three-space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-! ## Unit-speed geodesics on an arbitrary time interval -/

/-- A unit-speed `g`-geodesic on `[a, b]` staying in the shell `r₀ ≤ ‖x‖ ≤ R`. -/
structure ShellGeodesicOn (g : Form3D) (Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ)
    (γ γ' γ'' : ℝ → E3) (r₀ R a b : ℝ) : Prop where
  in_shell : ∀ t ∈ Icc a b, γ t ∈ outerShell3D r₀ R
  hasDeriv_γ : ∀ t ∈ Icc a b, HasDerivWithinAt γ (γ' t) (Icc a b) t
  hasDeriv_γ' : ∀ t ∈ Icc a b, HasDerivWithinAt γ' (γ'' t) (Icc a b) t
  ode : ∀ t ∈ Icc a b, ∀ w : E3, g (γ t) (γ'' t) w + koszulForm Dg (γ t) (γ' t) w = 0
  unit : ∀ t ∈ Icc a b, g (γ t) (γ' t) (γ' t) = 1

section Geodesics

variable {g : Form3D} {Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {γ γ' γ'' : ℝ → E3}
  {r₀ R c₀ C M K a b : ℝ}

lemma ofUnit {τ : ℝ} (h : IsUnitShellGeodesic3D g Dg γ γ' γ'' r₀ R τ) :
    ShellGeodesicOn g Dg γ γ' γ'' r₀ R (-τ) τ :=
  ⟨h.in_shell, h.hasDeriv_γ, h.hasDeriv_γ', h.ode, h.unit⟩

lemma ShellGeodesicOn.toUnit {τ : ℝ} (hτ : 0 < τ)
    (h : ShellGeodesicOn g Dg γ γ' γ'' r₀ R (-τ) τ) :
    IsUnitShellGeodesic3D g Dg γ γ' γ'' r₀ R τ :=
  ⟨hτ, h.in_shell, h.hasDeriv_γ, h.hasDeriv_γ', h.ode, h.unit⟩

lemma ShellGeodesicOn.mono (h : ShellGeodesicOn g Dg γ γ' γ'' r₀ R a b) {a' b' : ℝ}
    (ha : a ≤ a') (hb : b' ≤ b) : ShellGeodesicOn g Dg γ γ' γ'' r₀ R a' b' := by
  have hs : Icc a' b' ⊆ Icc a b := Icc_subset_Icc ha hb
  exact ⟨fun t ht => h.in_shell t (hs ht), fun t ht => (h.hasDeriv_γ t (hs ht)).mono hs,
    fun t ht => (h.hasDeriv_γ' t (hs ht)).mono hs, fun t ht => h.ode t (hs ht),
    fun t ht => h.unit t (hs ht)⟩

lemma ShellGeodesicOn.shift (h : ShellGeodesicOn g Dg γ γ' γ'' r₀ R a b) (s : ℝ) {a' b' : ℝ}
    (ha : a' + s = a) (hb : b' + s = b) :
    ShellGeodesicOn g Dg (fun t => γ (t + s)) (fun t => γ' (t + s)) (fun t => γ'' (t + s))
      r₀ R a' b' := by
  have hm : MapsTo (fun t : ℝ => t + s) (Icc a' b') (Icc a b) := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hd : ∀ t, HasDerivWithinAt (fun t : ℝ => t + s) 1 (Icc a' b') t := fun t =>
    ((hasDerivAt_id t).add_const s).hasDerivWithinAt
  refine ⟨fun t ht => h.in_shell _ (hm ht), fun t ht => ?_, fun t ht => ?_,
    fun t ht => h.ode _ (hm ht), fun t ht => h.unit _ (hm ht)⟩
  · have h1 := (h.hasDeriv_γ _ (hm ht)).scomp t (hd t) hm
    rw [one_smul] at h1
    exact h1
  · have h1 := (h.hasDeriv_γ' _ (hm ht)).scomp t (hd t) hm
    rw [one_smul] at h1
    exact h1

lemma ShellGeodesicOn.second_deriv_ge (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M)
    (hconv : 3 / (2 * c₀) * M * R < 1) (hg : CollarMetricBounds g Dg r₀ R c₀ C M)
    (h : ShellGeodesicOn g Dg γ γ' γ'' r₀ R a b) (hab : a < b) {t : ℝ} (ht : t ∈ Icc a b) :
    convexConst c₀ C M R ≤ ‖γ' t‖ ^ 2 + inner ℝ (γ t) (γ'' t) := by
  have h1 := (h.shift ((a + b) / 2) (a' := -((b - a) / 2)) (b' := (b - a) / 2)
    (by ring) (by ring)).toUnit (by linarith)
  have h2 := h1.second_deriv_ge hc₀ hC hM hconv hg (t := t - (a + b) / 2)
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  simpa using h2

lemma ShellGeodesicOn.hasDeriv_inner (h : ShellGeodesicOn g Dg γ γ' γ'' r₀ R a b) {t : ℝ}
    (ht : t ∈ Icc a b) : HasDerivWithinAt (fun s => inner ℝ (γ s) (γ' s))
      (‖γ' t‖ ^ 2 + inner ℝ (γ t) (γ'' t)) (Icc a b) t := by
  have h2 := (h.hasDeriv_γ t ht).inner ℝ (h.hasDeriv_γ' t ht)
  convert h2 using 1
  rw [real_inner_self_eq_norm_sq]; ring

/-- A function whose derivative on `[a, b]` is at least `κ` grows at least like `κ t`. -/
lemma growth_of_deriv_ge {φ φ' : ℝ → ℝ} {κ : ℝ}
    (hφ : ∀ t ∈ Icc a b, HasDerivWithinAt φ (φ' t) (Icc a b) t) (hκ : ∀ t ∈ Icc a b, κ ≤ φ' t)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
    κ * (t - s) ≤ φ t - φ s := by
  have hi : ∀ x ∈ interior (Icc a b), HasDerivAt φ (φ' x) x := fun x hx =>
    (hφ x (interior_subset hx)).hasDerivAt (mem_interior_iff_mem_nhds.1 hx)
  exact (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv (HasDerivWithinAt.continuousOn hφ)
    (fun x hx => (hi x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => by rw [(hi x hx).deriv]; exact hκ x (interior_subset hx)) s hs t ht hst

lemma ShellGeodesicOn.inner_growth (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M)
    (hconv : 3 / (2 * c₀) * M * R < 1) (hg : CollarMetricBounds g Dg r₀ R c₀ C M)
    (h : ShellGeodesicOn g Dg γ γ' γ'' r₀ R a b) {s t : ℝ} (hs : s ∈ Icc a b)
    (ht : t ∈ Icc a b) (hst : s ≤ t) :
    convexConst c₀ C M R * (t - s) ≤ inner ℝ (γ t) (γ' t) - inner ℝ (γ s) (γ' s) := by
  rcases hst.eq_or_lt with rfl | hlt
  · simp
  · exact growth_of_deriv_ge (fun u hu => h.hasDeriv_inner hu)
      (fun u hu => h.second_deriv_ge hc₀ hC hM hconv hg (hs.1.trans_lt (hlt.trans_le ht.2)) hu)
      hs ht hst

/-- Uniform convexity of `‖γ‖²`, read from an earlier time. -/
lemma ShellGeodesicOn.norm_sq_ge_right (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M)
    (hconv : 3 / (2 * c₀) * M * R < 1) (hg : CollarMetricBounds g Dg r₀ R c₀ C M)
    (h : ShellGeodesicOn g Dg γ γ' γ'' r₀ R a b) {s t : ℝ} (hs : s ∈ Icc a b)
    (ht : t ∈ Icc a b) (hst : s ≤ t) :
    ‖γ s‖ ^ 2 + 2 * inner ℝ (γ s) (γ' s) * (t - s) + convexConst c₀ C M R * (t - s) ^ 2
      ≤ ‖γ t‖ ^ 2 := by
  have h' := h.mono hs.1 le_rfl
  have h1 := growth_of_deriv_ge (a := s) (b := b) (κ := 0) (s := s) (t := t)
    (φ := fun u => ‖γ u‖ ^ 2 - 2 * inner ℝ (γ s) (γ' s) * (u - s)
      - convexConst c₀ C M R * (u - s) ^ 2)
    (φ' := fun u => 2 * inner ℝ (γ u) (γ' u) - 2 * inner ℝ (γ s) (γ' s)
      - 2 * convexConst c₀ C M R * (u - s)) (fun u hu => by
      have h2 := (h'.hasDeriv_γ u hu).norm_sq
      have h3 : HasDerivAt (fun u : ℝ => 2 * inner ℝ (γ s) (γ' s) * (u - s))
          (2 * inner ℝ (γ s) (γ' s)) u := by
        simpa using ((hasDerivAt_id u).sub_const s).const_mul (2 * inner ℝ (γ s) (γ' s))
      have h4 : HasDerivAt (fun u : ℝ => convexConst c₀ C M R * (u - s) ^ 2)
          (2 * convexConst c₀ C M R * (u - s)) u := by
        refine ((((hasDerivAt_id u).sub_const s).pow 2).const_mul _).congr_deriv ?_
        simp only [id, Nat.cast_ofNat]; ring
      exact (h2.fun_sub h3.hasDerivWithinAt).fun_sub h4.hasDerivWithinAt)
    (fun u hu => by
      have := h.inner_growth hc₀ hC hM hconv hg hs ⟨hs.1.trans hu.1, hu.2⟩ hu.1
      linarith) ⟨le_rfl, hs.2⟩ ⟨hst, ht.2⟩ hst
  simp only [zero_mul, sub_self, mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow] at h1
  linarith

/-- Uniform convexity of `‖γ‖²`, read from a later time. -/
lemma ShellGeodesicOn.norm_sq_ge_left (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M)
    (hconv : 3 / (2 * c₀) * M * R < 1) (hg : CollarMetricBounds g Dg r₀ R c₀ C M)
    (h : ShellGeodesicOn g Dg γ γ' γ'' r₀ R a b) {s t : ℝ} (hs : s ∈ Icc a b)
    (ht : t ∈ Icc a b) (hst : s ≤ t) :
    ‖γ t‖ ^ 2 - 2 * inner ℝ (γ t) (γ' t) * (t - s) + convexConst c₀ C M R * (t - s) ^ 2
      ≤ ‖γ s‖ ^ 2 := by
  have h' := h.mono le_rfl ht.2
  have h1 := growth_of_deriv_ge (a := a) (b := t) (κ := 0) (s := s) (t := t)
    (φ := fun u => -(‖γ u‖ ^ 2 - 2 * inner ℝ (γ t) (γ' t) * (u - t)
      - convexConst c₀ C M R * (u - t) ^ 2))
    (φ' := fun u => -(2 * inner ℝ (γ u) (γ' u) - 2 * inner ℝ (γ t) (γ' t)
      - 2 * convexConst c₀ C M R * (u - t))) (fun u hu => by
      have h2 := (h'.hasDeriv_γ u hu).norm_sq
      have h3 : HasDerivAt (fun u : ℝ => 2 * inner ℝ (γ t) (γ' t) * (u - t))
          (2 * inner ℝ (γ t) (γ' t)) u := by
        simpa using ((hasDerivAt_id u).sub_const t).const_mul (2 * inner ℝ (γ t) (γ' t))
      have h4 : HasDerivAt (fun u : ℝ => convexConst c₀ C M R * (u - t) ^ 2)
          (2 * convexConst c₀ C M R * (u - t)) u := by
        refine ((((hasDerivAt_id u).sub_const t).pow 2).const_mul _).congr_deriv ?_
        simp only [id, Nat.cast_ofNat]; ring
      exact ((h2.fun_sub h3.hasDerivWithinAt).fun_sub h4.hasDerivWithinAt).fun_neg)
    (fun u hu => by
      have := h.inner_growth hc₀ hC hM hconv hg ⟨hu.1, hu.2.trans ht.2⟩ ht hu.2
      linarith) ⟨hs.1, hst⟩ ⟨ht.1, le_rfl⟩ hst
  simp only [zero_mul, sub_self, mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow] at h1
  nlinarith

/-- Strictly between two times at which `‖γ‖ ≤ r`, a geodesic is strictly inside. -/
lemma ShellGeodesicOn.norm_lt_of_endpoints (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M)
    (hconv : 3 / (2 * c₀) * M * R < 1) (hg : CollarMetricBounds g Dg r₀ R c₀ C M)
    (h : ShellGeodesicOn g Dg γ γ' γ'' r₀ R a b) {r : ℝ} (ha : ‖γ a‖ ≤ r) (hb : ‖γ b‖ ≤ r)
    {t : ℝ} (ht : t ∈ Ioo a b) : ‖γ t‖ < r := by
  have hκ : 0 < convexConst c₀ C M R := div_pos (by linarith) hC
  have ht' : t ∈ Icc a b := Ioo_subset_Icc_self ht
  have hab : a ≤ b := (ht.1.trans ht.2).le
  have hr0 : 0 ≤ r := (norm_nonneg _).trans ha
  refine lt_of_pow_lt_pow_left₀ 2 hr0 ?_
  rcases le_total 0 (inner ℝ (γ t) (γ' t)) with h0 | h0
  · have h1 := h.norm_sq_ge_right hc₀ hC hM hconv hg ht' ⟨hab, le_rfl⟩ ht.2.le
    have h2 : 0 < convexConst c₀ C M R * (b - t) ^ 2 :=
      mul_pos hκ (pow_pos (sub_pos.2 ht.2) 2)
    have h3 : 0 ≤ 2 * inner ℝ (γ t) (γ' t) * (b - t) :=
      mul_nonneg (by linarith) (sub_pos.2 ht.2).le
    have h4 : ‖γ b‖ ^ 2 ≤ r ^ 2 := by gcongr
    linarith
  · have h1 := h.norm_sq_ge_left hc₀ hC hM hconv hg ⟨le_rfl, hab⟩ ht' ht.1.le
    have h2 : 0 < convexConst c₀ C M R * (t - a) ^ 2 :=
      mul_pos hκ (pow_pos (sub_pos.2 ht.1) 2)
    have h3 : 0 ≤ -(2 * inner ℝ (γ t) (γ' t) * (t - a)) := by
      rw [← neg_mul]; exact mul_nonneg (by linarith) (sub_pos.2 ht.1).le
    have h4 : ‖γ a‖ ^ 2 ≤ r ^ 2 := by gcongr
    linarith

/-- A chord of a sphere touches a smaller sphere at an interior time. -/
lemma ShellGeodesicOn.exists_tangency (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M)
    (hconv : 3 / (2 * c₀) * M * R < 1) (hg : CollarMetricBounds g Dg r₀ R c₀ C M)
    (h : ShellGeodesicOn g Dg γ γ' γ'' r₀ R a b) (hab : a < b) (he : ‖γ a‖ = ‖γ b‖) :
    ∃ t ∈ Ioo a b, inner ℝ (γ t) (γ' t) = 0 := by
  have hκ : 0 < convexConst c₀ C M R := div_pos (by linarith) hC
  have hla : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hlb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have h0 : 0 < convexConst c₀ C M R * (b - a) ^ 2 := mul_pos hκ (pow_pos (sub_pos.2 hab) 2)
  have h1 := h.norm_sq_ge_right hc₀ hC hM hconv hg hla hlb hab.le
  have h2 := h.norm_sq_ge_left hc₀ hC hM hconv hg hla hlb hab.le
  rw [he] at h1 h2
  have hba := sub_pos.2 hab
  have h3 : inner ℝ (γ a) (γ' a) < 0 := by
    by_contra hcon
    have := mul_nonneg (not_lt.1 hcon) hba.le
    linarith
  have h4 : 0 < inner ℝ (γ b) (γ' b) := by
    by_contra hcon
    have := mul_nonneg (neg_nonneg.2 (not_lt.1 hcon)) hba.le
    linarith
  exact intermediate_value_Ioo hab.le
    (HasDerivWithinAt.continuousOn fun t ht => h.hasDeriv_inner ht) ⟨h3, h4⟩

/-- Along a solution of the geodesic equation the speed is constant. -/
lemma speed_const_Icc (hg : CollarMetricBounds g Dg r₀ R c₀ C M)
    (hin : ∀ t ∈ Icc a b, γ t ∈ outerShell3D r₀ R)
    (hγ : ∀ t ∈ Icc a b, HasDerivWithinAt γ (γ' t) (Icc a b) t)
    (hγ' : ∀ t ∈ Icc a b, HasDerivWithinAt γ' (γ'' t) (Icc a b) t)
    (hode : ∀ t ∈ Icc a b, ∀ w : E3, g (γ t) (γ'' t) w + koszulForm Dg (γ t) (γ' t) w = 0)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    g (γ t) (γ' t) (γ' t) = g (γ s) (γ' s) (γ' s) := by
  have hmaps : MapsTo γ (Icc a b) (Metric.closedBall 0 R) := fun u hu =>
    shell_subset_ball (hin u hu)
  have hd0 : ∀ u ∈ Icc a b,
      HasDerivWithinAt (fun u => g (γ u) (γ' u) (γ' u)) 0 (Icc a b) u := by
    intro u hu
    have hd := hasDerivWithinAt_speed (u' := γ'') hu hg.cont hg.deriv hmaps (hγ u hu) (hγ' u hu)
    have hz : Dg (γ u) (γ' u) (γ' u) (γ' u) + g (γ u) (γ'' u) (γ' u) +
        g (γ u) (γ' u) (γ'' u) = 0 := by
      have h := hode u hu (γ' u)
      rw [hg.symm _ (hmaps hu) (γ' u) (γ'' u)]
      simp only [koszulForm] at h
      linarith
    rwa [hz] at hd
  have h1 := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hd0
    (fun _ _ => by simp) hs ht
  rw [zero_mul] at h1
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h1)

/-- The metric is Lipschitz on the shell, in operator norm. -/
lemma metric_norm_lipschitz (hR : 0 < R) (hg : CollarMetricBounds g Dg r₀ R c₀ C M)
    (hK : DerivLipschitz Dg R K) (hK0 : 0 ≤ K) (hM : 0 ≤ M) {x y : E3}
    (hx : x ∈ outerShell3D r₀ R) (hy : y ∈ outerShell3D r₀ R) :
    ‖g x - g y‖ ≤ (M + 2 * R * K) * ‖x - y‖ := by
  refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun u v => ?_
  rw [_root_.sub_apply, _root_.sub_apply, Real.norm_eq_abs]
  exact metric_lipschitz hg hK hK0 hy (shell_subset_ball hx) u v

/-- The geodesic field `(x, v) ↦ (v, Γ(x, v))` is Lipschitz over the shell and bounded speeds. -/
lemma flow_lipschitz (hR : 0 < R) (hc₀ : 0 < c₀) (hM : 0 ≤ M) (hK0 : 0 ≤ K)
    (hg : CollarMetricBounds g Dg r₀ R c₀ C M) (hK : DerivLipschitz Dg R K) (V : ℝ)
    (_hV : 0 ≤ V) :
    ∃ L : NNReal, LipschitzOnWith L (fun p : E3 × E3 => (p.2, christoffel g Dg p.1 p.2))
      (outerShell3D r₀ R ×ˢ Metric.closedBall (0 : E3) V) := by
  set LΓ := ((3 / 2 * K * V ^ 2 + 3 * M * V)
    + (M + 2 * R * K) * ((3 / 2) * M * V ^ 2 / c₀)) / c₀
  refine ⟨Real.toNNReal (max 1 LΓ), LipschitzOnWith.of_dist_le_mul fun p hp q hq => ?_⟩
  rw [Real.coe_toNNReal _ (le_max_of_le_left zero_le_one)]
  have h1 : dist (christoffel g Dg p.1 p.2) (christoffel g Dg q.1 q.2) ≤ LΓ * dist p q :=
    dist_christoffel_le (K := outerShell3D r₀ R) hR hg.deriv (fun x hx => shell_subset_ball hx)
      hc₀ hg.lower (by positivity) hM hK0
      (fun x hx y hy => metric_norm_lipschitz hR hg hK hK0 hM hx hy) hg.deriv_bd
      (fun x hx y hy u v w => hK y (shell_subset_ball hy) x (shell_subset_ball hx) u v w) hp hq
  have h2 : dist p.2 q.2 ≤ dist p q := by rw [Prod.dist_eq]; exact le_max_right _ _
  rw [Prod.dist_eq]
  refine max_le ?_ ?_
  · exact h2.trans (le_mul_of_one_le_left dist_nonneg (le_max_left _ _))
  · exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)

/-- **Uniqueness of geodesics.** Two unit-speed geodesics in the shell with the same position and
velocity at one time coincide, together with their velocities. -/
theorem ShellGeodesicOn.unique (hR : 0 < R) (hc₀ : 0 < c₀) (hM : 0 ≤ M) (hK0 : 0 ≤ K)
    (hg : CollarMetricBounds g Dg r₀ R c₀ C M) (hK : DerivLipschitz Dg R K)
    {η η' η'' : ℝ → E3} (h : ShellGeodesicOn g Dg γ γ' γ'' r₀ R a b)
    (hη : ShellGeodesicOn g Dg η η' η'' r₀ R a b) {c : ℝ} (hc : c ∈ Icc a b)
    (h0 : γ c = η c) (h1 : γ' c = η' c) {t : ℝ} (ht : t ∈ Icc a b) :
    γ t = η t ∧ γ' t = η' t := by
  obtain ⟨L, hL⟩ := flow_lipschitz hR hc₀ hM hK0 hg hK (1 / √c₀) (by positivity)
  set S := outerShell3D r₀ R ×ˢ Metric.closedBall (0 : E3) (1 / √c₀)
  have speed : ∀ {x v : E3}, x ∈ outerShell3D r₀ R → g x v v = 1 → (x, v) ∈ S := by
    intro x v hx hu
    refine ⟨hx, mem_closedBall_zero_iff.2 ?_⟩
    have h1 := hg.lower _ hx v
    rw [hu] at h1
    rw [le_div_iff₀ (Real.sqrt_pos.2 hc₀)]
    refine le_of_sq_le_sq ?_ zero_le_one
    rw [mul_pow, Real.sq_sqrt hc₀.le]; linarith
  have der : ∀ {ζ ζ' ζ'' : ℝ → E3}, ShellGeodesicOn g Dg ζ ζ' ζ'' r₀ R a b → ∀ t ∈ Icc a b,
      HasDerivWithinAt (fun t => (ζ t, ζ' t)) (ζ' t, christoffel g Dg (ζ t) (ζ' t))
        (Icc a b) t := by
    intro ζ ζ' ζ'' hζ t ht
    have h2 : ζ'' t = christoffel g Dg (ζ t) (ζ' t) := by
      have hx := hζ.in_shell t ht
      refine eq_of_coercive hc₀ (hg.lower _ hx) fun w => ?_
      have h3 := hζ.ode t ht w
      have h4 := christoffel_spec hR hg.deriv hc₀ (shell_subset_ball hx) (hg.lower _ hx) (ζ' t) w
      linarith
    rw [← h2]
    exact (hζ.hasDeriv_γ t ht).prodMk (hζ.hasDeriv_γ' t ht)
  have cont : ∀ {ζ ζ' ζ'' : ℝ → E3}, ShellGeodesicOn g Dg ζ ζ' ζ'' r₀ R a b →
      ContinuousOn (fun t => (ζ t, ζ' t)) (Icc a b) := fun hζ =>
    HasDerivWithinAt.continuousOn (der hζ)
  have hini : (fun t => (γ t, γ' t)) c = (fun t => (η t, η' t)) c := by simp [h0, h1]
  have key : (fun t => (γ t, γ' t)) t = (fun t => (η t, η' t)) t := by
    rcases le_total c t with hct | hct
    · have hs : Icc c b ⊆ Icc a b := Icc_subset_Icc_left hc.1
      have hs' : Ico c b ⊆ Icc a b := Ico_subset_Icc_self.trans hs
      have dr : ∀ {ζ ζ' ζ'' : ℝ → E3}, ShellGeodesicOn g Dg ζ ζ' ζ'' r₀ R a b → ∀ t ∈ Ico c b,
          HasDerivWithinAt (fun t => (ζ t, ζ' t)) (ζ' t, christoffel g Dg (ζ t) (ζ' t))
            (Ici t) t := fun hζ t ht =>
        ((der hζ t (hs' ht)).mono (Icc_subset_Icc_left (hc.1.trans ht.1))).mono_of_mem_nhdsWithin
          (Icc_mem_nhdsGE ht.2)
      exact ODE_solution_unique_of_mem_Icc_right (K := L) (s := fun _ => S)
        (v := fun _ p => (p.2, christoffel g Dg p.1 p.2)) (fun _ _ => hL)
        ((cont h).mono hs) (dr h) (fun t ht => speed (h.in_shell t (hs' ht)) (h.unit t (hs' ht)))
        ((cont hη).mono hs) (dr hη)
        (fun t ht => speed (hη.in_shell t (hs' ht)) (hη.unit t (hs' ht))) hini ⟨hct, ht.2⟩
    · have hs : Icc a c ⊆ Icc a b := Icc_subset_Icc_right hc.2
      have hs' : Ioc a c ⊆ Icc a b := Ioc_subset_Icc_self.trans hs
      have dl : ∀ {ζ ζ' ζ'' : ℝ → E3}, ShellGeodesicOn g Dg ζ ζ' ζ'' r₀ R a b → ∀ t ∈ Ioc a c,
          HasDerivWithinAt (fun t => (ζ t, ζ' t)) (ζ' t, christoffel g Dg (ζ t) (ζ' t))
            (Iic t) t := fun hζ t ht =>
        ((der hζ t (hs' ht)).mono (Icc_subset_Icc_right (ht.2.trans hc.2))).mono_of_mem_nhdsWithin
          (Icc_mem_nhdsLE ht.1)
      exact ODE_solution_unique_of_mem_Icc_left (K := L) (s := fun _ => S)
        (v := fun _ p => (p.2, christoffel g Dg p.1 p.2)) (fun _ _ => hL)
        ((cont h).mono hs) (dl h) (fun t ht => speed (h.in_shell t (hs' ht)) (h.unit t (hs' ht)))
        ((cont hη).mono hs) (dl hη)
        (fun t ht => speed (hη.in_shell t (hs' ht)) (hη.unit t (hs' ht))) hini ⟨ht.1, hct⟩
  exact Prod.mk.inj key

end Geodesics

/-! ## From lens data on the outer sphere to travel times on inner spheres -/

/-- **Equal lens data on `S_R`, for chords of the shell.** For every unit-speed `g₁`-geodesic on
`[-T, T]` in the shell `r₀ ≤ ‖x‖ ≤ R` with both endpoints on `S_R`, there is a unit-speed
`g₂`-geodesic in the shell with the same duration, the same endpoints and the same velocities at
the endpoints. Nothing is asked about geodesics that enter the core `‖x‖ < r₀`.

That the `g₂`-geodesic stays in the shell is part of this assumption and is not visible in boundary
data, so this is slightly more than equality of lens maps. The proofs use it only for shallow
chords. -/
def SameShellLensData (g₁ g₂ : Form3D) (Dg₁ Dg₂ : E3 → E3 → E3 → E3 →L[ℝ] ℝ)
    (r₀ R : ℝ) : Prop :=
  ∀ (γ γ' γ'' : ℝ → E3) (T : ℝ), IsUnitShellGeodesic3D g₁ Dg₁ γ γ' γ'' r₀ R T →
    ‖γ (-T)‖ = R → ‖γ T‖ = R →
    ∃ η η' η'' : ℝ → E3, IsUnitShellGeodesic3D g₂ Dg₂ η η' η'' r₀ R T ∧
      γ (-T) = η (-T) ∧ γ' (-T) = η' (-T) ∧ γ T = η T ∧ γ' T = η' T

section Lens

variable {g₁ g₂ : Form3D} {Dg₁ Dg₂ : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {r₀ r_c R c₀ C M K δ : ℝ}

/-- Bounds on a ball restrict to a smaller concentric ball. -/
lemma collarBounds_mono {g : Form3D} {Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ}
    (hg : CollarMetricBounds g Dg r₀ R c₀ C M) (hr : r_c ≤ R) :
    CollarMetricBounds g Dg r₀ r_c c₀ C M := by
  have hb : Metric.closedBall (0 : E3) r_c ⊆ Metric.closedBall 0 R :=
    Metric.closedBall_subset_closedBall hr
  have hs : outerShell3D r₀ r_c ⊆ outerShell3D r₀ R := fun x hx => ⟨hx.1, hx.2.trans hr⟩
  exact ⟨fun x hx => hg.symm x (hb hx), hg.cont.mono hb,
    fun x hx a b => (hg.deriv x (hb hx) a b).mono hb, fun x hx => hg.lower x (hs hx),
    fun x hx => hg.upper x (hs hx), fun x hx => hg.deriv_bd x (hs hx)⟩

lemma derivLipschitz_mono {Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ}
    (hK : DerivLipschitz Dg R K) (hr : r_c ≤ R) : DerivLipschitz Dg r_c K :=
  fun x hx y hy => hK x (Metric.closedBall_subset_closedBall hr hx) y
    (Metric.closedBall_subset_closedBall hr hy)

lemma hasFDerivAt_apply₂_zero {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F →L[ℝ] G →L[ℝ] ℝ} {x : E}
    (h : HasFDerivAt f (0 : E →L[ℝ] F →L[ℝ] G →L[ℝ] ℝ) x) (a : F) (b : G) :
    HasFDerivAt (fun z => f z a b) (0 : E →L[ℝ] ℝ) x := by
  have h1 := (h.clm_apply (hasFDerivAt_const a x)).clm_apply (hasFDerivAt_const b x)
  refine h1.congr_fderiv ?_
  ext v
  simp

/-- Where the metrics agree to first order from outside, their derivative fields agree. -/
lemma deriv_eq_of_eq_outside (hr : 0 < r_c) (hR : 0 < R)
    (hg₁ : CollarMetricBounds g₁ Dg₁ r₀ R c₀ C M) (hg₂ : CollarMetricBounds g₂ Dg₂ r₀ R c₀ C M)
    (hh : ContDiff ℝ 2 fun z => g₂ z - g₁ z) (hvan : ∀ z, r_c ≤ ‖z‖ → g₂ z = g₁ z)
    {x : E3} (hx : r_c ≤ ‖x‖) (hxR : ‖x‖ ≤ R) (a b : E3) : Dg₂ x a b = Dg₁ x a b := by
  have hxb : x ∈ Metric.closedBall (0 : E3) R := by simpa using hxR
  have h0 : fderiv ℝ (fun z => g₂ z - g₁ z) x = 0 :=
    fderiv_eq_zero_of_vanishing hh hr (fun z hz => sub_eq_zero.2 (hvan z hz)) hx
  have h1 : HasFDerivAt (fun z => g₂ z - g₁ z) (0 : E3 →L[ℝ] E3 →L[ℝ] E3 →L[ℝ] ℝ) x := by
    have h' : DifferentiableAt ℝ (fun z => g₂ z - g₁ z) x := hh.differentiable (by norm_num) x
    have h'' := h'.hasFDerivAt
    rwa [h0] at h''
  have h2 : HasFDerivAt (fun z => (g₂ z - g₁ z) a b) (0 : E3 →L[ℝ] ℝ) x :=
    hasFDerivAt_apply₂_zero h1 a b
  have h4 := (hg₁.deriv x hxb a b).fun_add h2.hasFDerivWithinAt
  rw [add_zero] at h4
  refine (uniqueDiff_ball hR hxb).eq (hg₂.deriv x hxb a b) (h4.congr (fun y _ => ?_) ?_) <;>
  · simp only [_root_.sub_apply]; ring

/-- A `g₁`-geodesic that stays where the two metrics agree is a `g₂`-geodesic. -/
lemma ShellGeodesicOn.transfer (hr : 0 < r_c) (hR : 0 < R)
    (hg₁ : CollarMetricBounds g₁ Dg₁ r₀ R c₀ C M) (hg₂ : CollarMetricBounds g₂ Dg₂ r₀ R c₀ C M)
    (hh : ContDiff ℝ 2 fun z => g₂ z - g₁ z) (hvan : ∀ z, r_c ≤ ‖z‖ → g₂ z = g₁ z)
    {γ γ' γ'' : ℝ → E3} {a b : ℝ} (h : ShellGeodesicOn g₁ Dg₁ γ γ' γ'' r₀ R a b)
    (hout : ∀ t ∈ Icc a b, r_c ≤ ‖γ t‖) : ShellGeodesicOn g₂ Dg₂ γ γ' γ'' r₀ R a b := by
  refine ⟨h.in_shell, h.hasDeriv_γ, h.hasDeriv_γ', fun t ht w => ?_, fun t ht => ?_⟩
  · have hD := fun a b => deriv_eq_of_eq_outside hr hR hg₁ hg₂ hh hvan (hout t ht)
      (h.in_shell t ht).2 a b
    rw [hvan _ (hout t ht), koszulForm, hD, hD]
    exact h.ode t ht w
  · rw [hvan _ (hout t ht)]; exact h.unit t ht

/-- **Layer stripping of the data.** If the metrics agree for `‖z‖ ≥ r_c` and have the same lens
data on `S_R`, then short collar rays at the inner radius `r_c` have the same travel times.

A `g₁`-ray between two points of `S_{r_c}` is extended outwards to a chord of `S_R`, whose exit
times from the touching point differ in general. The `g₂`-chord with the same lens data coincides
with it outside `S_{r_c}` by uniqueness of geodesics, and stays inside `S_{r_c}` in between by
convexity. -/
theorem sameCollarTravelTimes_of_lens (hr₀ : 0 < r₀) (hrc : r₀ < r_c) (hrR : r_c ≤ R)
    (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M) (hK0 : 0 ≤ K)
    (hconv : 3 / (2 * c₀) * M * R < 1)
    (hg₁ : CollarMetricBounds g₁ Dg₁ r₀ R c₀ C M) (hg₂ : CollarMetricBounds g₂ Dg₂ r₀ R c₀ C M)
    (hK₁ : DerivLipschitz Dg₁ R K) (hK₂ : DerivLipschitz Dg₂ R K)
    (hh : ContDiff ℝ 2 fun z => g₂ z - g₁ z) (hvan : ∀ z, r_c ≤ ‖z‖ → g₂ z = g₁ z)
    (hlens : SameShellLensData g₁ g₂ Dg₁ Dg₂ r₀ R) (hδ : δ < r_c - r₀) :
    SameCollarTravelTimes g₁ g₂ Dg₁ Dg₂ r₀ r_c δ := by
  intro γ γ' γ'' τ hγ
  have hR : 0 < R := by linarith
  have hr : 0 < r_c := by linarith
  have hτ := hγ.hτ
  have hκ : 0 < convexConst c₀ C M R := div_pos (by linarith) hC
  -- the ray as a geodesic of the large shell
  have hG : ShellGeodesicOn g₁ Dg₁ γ γ' γ'' r₀ R (-τ) τ :=
    ⟨fun t ht => ⟨(hγ.in_shell t ht).1, (hγ.in_shell t ht).2.trans hrR⟩, hγ.hasDeriv_γ,
      hγ.hasDeriv_γ', hγ.ode, hγ.unit⟩
  have hin : ∀ t ∈ Ioo (-τ) τ, ‖γ t‖ < r_c := fun t ht =>
    hG.norm_lt_of_endpoints hc₀ hC hM hconv hg₁ hγ.bdry_neg.le hγ.bdry_pos.le ht
  -- the touching point and the maximal chord through it
  obtain ⟨u, hu, hu0⟩ := hG.exists_tangency hc₀ hC hM hconv hg₁ (by linarith)
    (hγ.bdry_neg.trans hγ.bdry_pos.symm)
  have hu' : u ∈ Icc (-τ) τ := Ioo_subset_Icc_self hu
  have hx₀ : r₀ < ‖γ u‖ ∧ ‖γ u‖ < R :=
    ⟨by linarith [hγ.in_collar u hu'], (hin u hu).trans_le hrR⟩
  obtain ⟨β, β', β'', tm, tp, hβ, hβ0, hβ0'⟩ := exists_twoSided_grazing_geodesic_3D
    (Lg := M + 2 * R * K) (L := K) hR hc₀ hC hM (by positivity) hK0 hconv hg₁.symm hg₁.cont
    hg₁.deriv hg₁.lower hg₁.upper hg₁.deriv_bd
    (fun x hx y hy => metric_norm_lipschitz hR hg₁ hK₁ hK0 hM hx hy)
    (fun x hx y hy a b d => hK₁ y (shell_subset_ball hy) x (shell_subset_ball hx) a b d)
    hx₀ hu0 (hγ.unit u hu')
  have htm := hβ.htm
  have htp := hβ.htp
  have h0β : (0 : ℝ) ∈ Icc (-tm) tp := ⟨by linarith, htp.le⟩
  have hB : ShellGeodesicOn g₁ Dg₁ β β' β'' r₀ R (-tm) tp :=
    ⟨hβ.in_shell, hβ.hasDeriv_γ, hβ.hasDeriv_γ', hβ.ode, fun t ht => by
      rw [speed_const_Icc hg₁ hβ.in_shell hβ.hasDeriv_γ hβ.hasDeriv_γ' hβ.ode h0β ht, hβ0, hβ0']
      exact hγ.unit u hu'⟩
  -- the recentred ray
  have hS : ShellGeodesicOn g₁ Dg₁ (fun t => γ (t + u)) (fun t => γ' (t + u))
      (fun t => γ'' (t + u)) r₀ R (-(τ + u)) (τ - u) := hG.shift u (by ring) (by ring)
  have hp : 0 < τ + u := by linarith [hu.1]
  have hq : 0 < τ - u := by linarith [hu.2]
  have hov : ∀ t, -(τ + u) ≤ t → -tm ≤ t → t ≤ τ - u → t ≤ tp →
      β t = γ (t + u) ∧ β' t = γ' (t + u) := by
    intro t h1 h2 h3 h4
    have ha : -(τ + u) ≤ max (-(τ + u)) (-tm) := le_max_left _ _
    have ha' : -tm ≤ max (-(τ + u)) (-tm) := le_max_right _ _
    have hb : min (τ - u) tp ≤ τ - u := min_le_left _ _
    have hb' : min (τ - u) tp ≤ tp := min_le_right _ _
    exact (hB.mono ha' hb').unique hR hc₀ hM hK0 hg₁ hK₁ (hS.mono ha hb) (c := 0)
      ⟨max_le (by linarith) (by linarith), le_min hq.le htp.le⟩ (by simp [hβ0])
      (by simp [hβ0']) ⟨max_le h1 h2, le_min h3 h4⟩
  have hqtp : τ - u ≤ tp := by
    by_contra hcon
    have hcon := not_le.1 hcon
    have h1 := (hov tp (by linarith) (by linarith) hcon.le le_rfl).1
    have h2 := hin (tp + u) ⟨by linarith, by linarith⟩
    rw [← h1, hβ.bdry_pos] at h2
    linarith
  have hptm : τ + u ≤ tm := by
    by_contra hcon
    have hcon := not_le.1 hcon
    have h1 := (hov (-tm) (by linarith) le_rfl (by linarith) (by linarith)).1
    have h2 := hin (-tm + u) ⟨by linarith, by linarith⟩
    rw [← h1, hβ.bdry_neg] at h2
    linarith
  obtain ⟨hq1, hq2⟩ := hov (τ - u) (by linarith) (by linarith) le_rfl hqtp
  obtain ⟨hp1, hp2⟩ := hov (-(τ + u)) le_rfl (by linarith) (by linarith) (by linarith)
  rw [show τ - u + u = τ by ring] at hq1 hq2
  rw [show -(τ + u) + u = -τ by ring] at hp1 hp2
  -- outside the ray's time interval the chord stays outside `S_{r_c}`
  have hb0 : inner ℝ (β 0) (β' 0) = 0 := hβ.tan_zero
  have hmq : τ - u ∈ Icc (-tm) tp := ⟨by linarith, hqtp⟩
  have hmp : -(τ + u) ∈ Icc (-tm) tp := ⟨by linarith, by linarith⟩
  have hout₁ : ∀ t ∈ Icc (τ - u) tp, r_c ≤ ‖β t‖ := by
    intro t ht
    have ht' : t ∈ Icc (-tm) tp := ⟨by linarith [ht.1], ht.2⟩
    have h1 := hB.inner_growth hc₀ hC hM hconv hg₁ h0β hmq hq.le
    have h2 := hB.norm_sq_ge_right hc₀ hC hM hconv hg₁ hmq ht' ht.1
    have h3 : 0 ≤ inner ℝ (β (τ - u)) (β' (τ - u)) := by
      have := mul_nonneg hκ.le (sub_nonneg.2 hq.le); linarith
    have h4 := mul_nonneg h3 (sub_nonneg.2 ht.1)
    have h5 := mul_nonneg hκ.le (sq_nonneg (t - (τ - u)))
    rw [hq1, hγ.bdry_pos] at h2
    rw [hq1] at h4
    exact le_of_sq_le_sq (by linarith) (norm_nonneg _)
  have hout₂ : ∀ t ∈ Icc (-tm) (-(τ + u)), r_c ≤ ‖β t‖ := by
    intro t ht
    have ht' : t ∈ Icc (-tm) tp := ⟨ht.1, by linarith [ht.2]⟩
    have h1 := hB.inner_growth hc₀ hC hM hconv hg₁ hmp h0β (by linarith)
    have h2 := hB.norm_sq_ge_left hc₀ hC hM hconv hg₁ ht' hmp ht.2
    have h3 : inner ℝ (β (-(τ + u))) (β' (-(τ + u))) ≤ 0 := by
      have := mul_nonneg hκ.le (show (0 : ℝ) ≤ 0 - -(τ + u) by linarith); linarith
    have h4 := mul_nonneg (neg_nonneg.2 h3) (sub_nonneg.2 ht.2)
    have h5 := mul_nonneg hκ.le (sq_nonneg (-(τ + u) - t))
    rw [hp1, hγ.bdry_neg] at h2
    rw [hp1] at h4
    exact le_of_sq_le_sq (by linarith) (norm_nonneg _)
  -- the `g₂`-chord with the same lens data
  have hT : 0 < (tm + tp) / 2 := by linarith
  have hcen := (hB.shift ((tp - tm) / 2) (a' := -((tm + tp) / 2)) (b' := (tm + tp) / 2)
    (by ring) (by ring)).toUnit hT
  have he1 : -((tm + tp) / 2) + (tp - tm) / 2 = -tm := by ring
  have he2 : (tm + tp) / 2 + (tp - tm) / 2 = tp := by ring
  obtain ⟨η, η', η'', hη, hη1, hη2, hη3, hη4⟩ := hlens _ _ _ _ hcen
    (by simp only [he1]; exact hβ.bdry_neg) (by simp only [he2]; exact hβ.bdry_pos)
  simp only [he1, he2] at hη1 hη2 hη3 hη4
  have hE : ShellGeodesicOn g₂ Dg₂ (fun t => η (t + (tm - tp) / 2))
      (fun t => η' (t + (tm - tp) / 2)) (fun t => η'' (t + (tm - tp) / 2)) r₀ R (-tm) tp :=
    (ofUnit hη).shift _ (by ring) (by ring)
  have e1 := (((hB.mono hmq.1 le_rfl).transfer hr hR hg₁ hg₂ hh hvan hout₁).unique hR hc₀ hM hK0
    hg₂ hK₂ (hE.mono hmq.1 le_rfl) (c := tp) ⟨hqtp, le_rfl⟩
    (by rw [hη3]; congr 1; ring) (by rw [hη4]; congr 1; ring) (t := τ - u) ⟨le_rfl, hqtp⟩).1
  have e2 := (((hB.mono le_rfl hmp.2).transfer hr hR hg₁ hg₂ hh hvan hout₂).unique hR hc₀ hM hK0
    hg₂ hK₂ (hE.mono le_rfl hmp.2) (c := -tm) ⟨le_rfl, hmp.1⟩
    (by rw [hη1]; congr 1; ring) (by rw [hη2]; congr 1; ring) (t := -(τ + u))
    ⟨hmp.1, le_rfl⟩).1
  rw [hq1] at e1
  rw [hp1] at e2
  -- its middle part
  have hF := (hE.mono hmp.1 hmq.2).shift (-u) (a' := -τ) (b' := τ) (by ring) (by ring)
  have f1 : γ τ = η (τ + -u + (tm - tp) / 2) := by rw [e1]; congr 1
  have f2 : γ (-τ) = η (-τ + -u + (tm - tp) / 2) := by rw [e2]; congr 1; ring
  refine ⟨_, _, _, ⟨hτ, fun t ht => ⟨(hF.in_shell t ht).1, ?_⟩, hF.hasDeriv_γ, hF.hasDeriv_γ',
    hF.ode, hF.unit⟩, f2, f1⟩
  rcases ht.1.eq_or_lt with h1 | h1
  · rw [← h1, ← f2]; exact hγ.bdry_neg.le
  rcases ht.2.eq_or_lt with h2 | h2
  · rw [h2, ← f1]; exact hγ.bdry_pos.le
  · exact (hF.norm_lt_of_endpoints hc₀ hC hM hconv hg₂ (by rw [← f2]; exact hγ.bdry_neg.le)
      (by rw [← f1]; exact hγ.bdry_pos.le) ⟨h1, h2⟩).le

end Lens

/-! ## Interpolation of the first derivative at every order -/

/-- **One-sided Landau–Kolmogorov interpolation.** If `h ∈ C^k` vanishes for `‖z‖ ≥ r_c` and `‖D^k
h‖ ≤ Λ`, `‖h‖ ≤ H` for `‖z‖ ≥ ρ`, then `‖Dh‖ ≤ A H ^ ((k - 1) / k)` there, with `A` depending only
on `k` and `Λ`. This is a standard inequality; the proof iterates `collar_landau_interpolation`, the
case `k = 2`. -/
theorem collar_interpolation_order {k : ℕ} (hk : 1 ≤ k) (Λ : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] (h : E3 → F)
      (ρ r_c : ℝ), ContDiff ℝ k h → 0 < r_c → (∀ z, r_c ≤ ‖z‖ → h z = 0) →
      (∀ z, ρ ≤ ‖z‖ → ‖iteratedFDeriv ℝ k h z‖ ≤ Λ) →
      ∀ H : ℝ, (∀ z, ρ ≤ ‖z‖ → ‖h z‖ ≤ H) →
        ∀ z, ρ ≤ ‖z‖ → ‖fderiv ℝ h z‖ ≤ A * H ^ (((k : ℝ) - 1) / k) := by
  induction k, hk using Nat.le_induction with
  | base =>
    refine ⟨|Λ| + 1, by positivity, fun F _ _ h ρ r_c _ _ _ hΛ H _ z hz => ?_⟩
    have h1 := hΛ z hz
    rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero] at h1
    simp only [Nat.cast_one, sub_self, zero_div, Real.rpow_zero, mul_one]
    linarith [le_abs_self Λ]
  | succ k hk ih =>
    obtain ⟨A, hA, ih⟩ := ih
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    refine ⟨(4 * A) ^ ((k : ℝ) / (k + 1)), by positivity, ?_⟩
    intro F _ _ h ρ r_c hh hr hvan hΛ H hH z hz
    have hh2 : ContDiff ℝ 2 h := hh.of_le (by exact_mod_cast Nat.succ_le_succ hk)
    have hDc : ContDiff ℝ k (fderiv ℝ h) := hh.fderiv_right (by push_cast; exact le_rfl)
    have hD0 : ∀ z, r_c ≤ ‖z‖ → fderiv ℝ h z = 0 := fun z hz =>
      fderiv_eq_zero_of_vanishing hh2 hr hvan hz
    have hH0 : 0 ≤ H := (norm_nonneg _).trans (hH z hz)
    rw [show ((k + 1 : ℕ) : ℝ) - 1 = k by push_cast; ring,
      show ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 by push_cast; ring]
    rcases le_total r_c ‖z‖ with hz' | hz'
    · rw [hD0 z hz', norm_zero]; positivity
    -- the maximum of `‖Dh‖`
    have hcpt : IsCompact (Metric.closedBall (0 : E3) r_c ∩ {z | ρ ≤ ‖z‖}) :=
      (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
    obtain ⟨z₀, hz₀, hmax⟩ := hcpt.exists_isMaxOn ⟨z, by simpa using hz', hz⟩
      hDc.continuous.norm.continuousOn
    set a := ‖fderiv ℝ h z₀‖ with ha
    have hza : ‖fderiv ℝ h z‖ ≤ a := hmax ⟨by simpa using hz', hz⟩
    refine hza.trans ?_
    have ha0 : 0 ≤ a := norm_nonneg _
    rcases ha0.eq_or_lt with h0 | h0
    · rw [← h0]; positivity
    have hall : ∀ w, ρ ≤ ‖w‖ → ‖fderiv ℝ h w‖ ≤ a := by
      intro w hw
      rcases le_total ‖w‖ r_c with h1 | h1
      · exact hmax ⟨by simpa using h1, hw⟩
      · rw [hD0 w h1, norm_zero]; exact ha0
    have h2 := ih (E3 →L[ℝ] F) (fderiv ℝ h) ρ r_c hDc hr hD0
      (fun w hw => by rw [norm_iteratedFDeriv_fderiv]; exact hΛ w hw) a hall
    have hpos : 0 < A * a ^ (((k : ℝ) - 1) / k) := by positivity
    have h3 : a ≤ 2 * √(A * a ^ (((k : ℝ) - 1) / k) * H) :=
      collar_landau_interpolation hh2 hpos h2 hH hz₀.2
    have h4 : a ^ 2 ≤ 4 * (A * a ^ (((k : ℝ) - 1) / k) * H) := by
      calc a ^ 2 ≤ (2 * √(A * a ^ (((k : ℝ) - 1) / k) * H)) ^ 2 := by gcongr
        _ = _ := by rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    have h5 : a ^ (((k : ℝ) + 1) / k) ≤ 4 * A * H := by
      have h6 : a ^ (((k : ℝ) + 1) / k) * a ^ (((k : ℝ) - 1) / k) = a ^ 2 := by
        rw [← Real.rpow_add h0, ← Real.rpow_natCast]
        congr 1; field_simp; push_cast; ring
      have h7 : 0 < a ^ (((k : ℝ) - 1) / k) := by positivity
      refine le_of_mul_le_mul_right ?_ h7
      rw [h6]; linarith
    calc a = (a ^ (((k : ℝ) + 1) / k)) ^ ((k : ℝ) / (k + 1)) := by
          rw [← Real.rpow_mul ha0, div_mul_div_cancel₀' (by positivity), div_self (by positivity),
            Real.rpow_one]
      _ ≤ (4 * A * H) ^ ((k : ℝ) / (k + 1)) := by gcongr
      _ = _ := Real.mul_rpow (by positivity) hH0

/-! ## The linear stability hypothesis -/

/-- Perturbations of class `C^k` in the radial gauge at radius `r_c`: `h` is `C^k` on `ℝ³`,
vanishes for `‖z‖ ≥ r_c`, and on the shell it is symmetric and has zero radial part `h_z(z, ·) = 0`;
`‖D^k h‖ ≤ Λ` for `‖z‖ ≥ r₀`. The values of `h` in the core are unrestricted.

The gauge refers to the Euclidean radial direction `z`. It is the normal gauge of a metric `g₁`
(that of Stefanov–Uhlmann–Vasy) only when the radial lines are normal geodesics of `g₁`. -/
structure IsRadialGaugeTensor (h : Form3D) (r₀ r_c : ℝ) (k : ℕ) (Λ : ℝ) : Prop where
  contDiff : ContDiff ℝ k h
  vanish : ∀ z, r_c ≤ ‖z‖ → h z = 0
  symm : ∀ z ∈ outerShell3D r₀ r_c, ∀ u w : E3, h z u w = h z w u
  gauge : ∀ z ∈ outerShell3D r₀ r_c, ∀ w : E3, h z z w = 0
  bound : ∀ z, r₀ ≤ ‖z‖ → ‖iteratedFDeriv ℝ k h z‖ ≤ Λ

/-- **The hypothesis: Hölder stability of the linearised problem for the metric `g₁`.** At every
radius `r_c ∈ (r₀, R]` and for every `Λ` there are `K₀` and `δ₁ > 0` such that, in collars of depth
`δ ≤ δ₁`, every radial-gauge `h ∈ 𝓗` with `C^k` bound `Λ` whose `g₁`-ray integrals are at most `B τ`
satisfies `‖h‖_{L^∞(collar)} ≤ K₀ B ^ α`. The constant does not depend on `δ`.

As written it mentions only the known metric `g₁`. But the class `𝓗` is the caller's choice.
`exists_next_layer` and `outer_shell_rigidity_of_extension` ask only that `𝓗` contain the
difference `g₂ - g₁`; `conditional_outer_shell_rigidity_3D` asks that it contain every `h` equal
to `g₂ - g₁` on the shell. With `𝓗 = {h | h = g₂ - g₁ on the shell}`, which meets both, it is an
assumption about the given difference, as in `LinearCollarStability` of
`NonlinearPseudolinearizationCollar3D`. For `𝓗 = Set.univ` it is NOT proved in this library for
any metric. -/
def LinearCollarHolderStability (g₁ : Form3D) (Dg₁ : E3 → E3 → E3 → E3 →L[ℝ] ℝ)
    (r₀ R : ℝ) (k : ℕ) (α : ℝ) (𝓗 : Set Form3D) : Prop :=
  ∀ r_c ∈ Ioc r₀ R, ∀ Λ : ℝ, ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ δ, 0 < δ → δ ≤ δ₁ →
    ∀ h ∈ 𝓗, IsRadialGaugeTensor h r₀ r_c k Λ → ∀ B : ℝ, 0 ≤ B →
      (∀ (γ γ' γ'' : ℝ → E3) (τ : ℝ), IsCollarRay3D g₁ Dg₁ γ γ' γ'' r₀ r_c δ τ →
        |∫ t in (-τ)..τ, h (γ t) (γ' t) (γ' t)| ≤ B * τ) →
      ∀ z, r_c - δ ≤ ‖z‖ → ‖z‖ ≤ r_c → ‖h z‖ ≤ K₀ * B ^ α

/-! ## The conditional rigidity theorem -/

/-- A continuous function that vanishes for `‖z‖ > r > 0` vanishes for `‖z‖ = r`. -/
lemma eq_zero_of_vanishing_outside {F : Type*} [NormedAddCommGroup F] {h : E3 → F}
    (hc : Continuous h) {r : ℝ} (hr : 0 < r) (hv : ∀ z, r < ‖z‖ → h z = 0) {z : E3}
    (hz : r ≤ ‖z‖) : h z = 0 := by
  have hlim : Tendsto (fun s : ℝ => h ((1 + s) • z)) (𝓝[>] 0) (𝓝 (h z)) := by
    have h1 : Continuous fun s : ℝ => h ((1 + s) • z) := by fun_prop
    simpa using (h1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : (0 : ℝ) < s := hs
  refine (hv _ ?_).symm
  rw [norm_smul, Real.norm_of_nonneg (by linarith)]
  nlinarith

/-- Derivative bounds of a `C^k` field that vanishes outside a ball. -/
lemma exists_deriv_bounds {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {h : E3 → F}
    {k : ℕ} (hk : 2 ≤ k) (hreg : ContDiff ℝ k h) {R : ℝ} (hout : ∀ z, R ≤ ‖z‖ → h z = 0) :
    ∃ Λ M₂ : ℝ, (∀ z, ‖iteratedFDeriv ℝ k h z‖ ≤ Λ) ∧ ∀ z, norm₂ h z ≤ M₂ := by
  have hreg2 : ContDiff ℝ 2 h := hreg.of_le (by exact_mod_cast hk)
  have hcs : HasCompactSupport h := HasCompactSupport.intro (isCompact_closedBall (0 : E3) R)
    fun z hz => hout z (by
      have h1 : ¬ ‖z‖ ≤ R := fun h => hz (by simpa using h)
      exact (not_le.1 h1).le)
  obtain ⟨Λ, hΛ⟩ := (hreg.continuous_iteratedFDeriv le_rfl).bounded_above_of_compact_support
    (hcs.iteratedFDeriv k)
  have hd1 : ContDiff ℝ 1 (fderiv ℝ h) := hreg2.fderiv_right (m := 1) (by norm_num)
  obtain ⟨M₂, hM₂⟩ := (hd1.continuous_fderiv (by norm_num)).bounded_above_of_compact_support
    ((hcs.fderiv ℝ).fderiv ℝ)
  exact ⟨Λ, M₂, hΛ, hM₂⟩

/-- **One layer.** Under the hypotheses of the rigidity theorem, if the metrics agree for
`‖z‖ ≥ r`, `r₀ < r ≤ R`, then they agree for `‖z‖ ≥ r - δ` for some `δ > 0`. -/
theorem exists_next_layer {g₁ g₂ : Form3D}
    {Dg₁ Dg₂ : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {r₀ R c₀ C M K α r : ℝ} {k : ℕ} {𝓗 : Set Form3D}
    (hr₀ : 0 < r₀) (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M) (hK0 : 0 ≤ K)
    (hconv : 3 / (2 * c₀) * M * R < 1) (hk : 2 ≤ k) (hα : 0 < α)
    (hαk : (k : ℝ) ≤ 2 * (k - 1) * α)
    (hg₁ : CollarMetricBounds g₁ Dg₁ r₀ R c₀ C M) (hg₂ : CollarMetricBounds g₂ Dg₂ r₀ R c₀ C M)
    (hK₁ : DerivLipschitz Dg₁ R K) (hK₂ : DerivLipschitz Dg₂ R K)
    (hreg : ContDiff ℝ k fun z => g₂ z - g₁ z)
    (hgauge : ∀ z ∈ outerShell3D r₀ R, ∀ w : E3, (g₂ z - g₁ z) z w = 0)
    (h𝓗 : (fun z => g₂ z - g₁ z) ∈ 𝓗)
    (hlens : SameShellLensData g₁ g₂ Dg₁ Dg₂ r₀ R)
    (hstab : LinearCollarHolderStability g₁ Dg₁ r₀ R k α 𝓗) (hr : r ∈ Ioc r₀ R)
    (hvan : ∀ z, r ≤ ‖z‖ → g₂ z = g₁ z) :
    ∃ δ > 0, ∀ z, r - δ ≤ ‖z‖ → g₂ z = g₁ z := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hreg2 : ContDiff ℝ 2 fun z => g₂ z - g₁ z := hreg.of_le (by exact_mod_cast hk)
  have hr0 : 0 < r := hr₀.trans hr.1
  have hvan0 : ∀ z, r ≤ ‖z‖ → g₂ z - g₁ z = 0 := fun z hz => sub_eq_zero.2 (hvan z hz)
  obtain ⟨Λ, M₂, hΛ, hM₂⟩ := exists_deriv_bounds hk hreg hvan0
  obtain ⟨A, hA, hint⟩ := collar_interpolation_order (k := k) (by omega) Λ
  have hsub : ∀ z ∈ outerShell3D r₀ r, z ∈ outerShell3D r₀ R := fun z hz =>
    ⟨hz.1, hz.2.trans hr.2⟩
  have hN : IsRadialGaugeTensor (fun z => g₂ z - g₁ z) r₀ r k Λ := by
    refine ⟨hreg, hvan0, fun z hz u w => ?_, fun z hz => hgauge z (hsub z hz), fun z _ => hΛ z⟩
    have hb := shell_subset_ball (hsub z hz)
    rw [_root_.sub_apply, _root_.sub_apply, _root_.sub_apply, _root_.sub_apply,
      hg₁.symm z hb, hg₂.symm z hb]
  obtain ⟨K₀, hK₀, δ₁, hδ₁, hst⟩ := hstab r hr Λ
  have hconv' : 3 / (2 * c₀) * M * r < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hr.2 (by positivity)) hconv
  have hθα : 1 ≤ 2 * (((k : ℝ) - 1) / k) * α := by
    rw [mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ hk0, one_mul]; exact hαk
  obtain ⟨δ₀, hδ₀, -, habs⟩ := nonlinear_collar_absorption_holder_3D (M₂ := M₂) (A := A)
    (θ := ((k : ℝ) - 1) / k) (α := α) (K₀ := K₀) hr.1 hr0 hc₀ hC hM hM hK0 hconv' hA.le
    (div_pos hk1 hk0) (by rw [div_le_one hk0]; linarith) hα hθα hK₀
  obtain ⟨δ, hδ, h1, h2, h3⟩ : ∃ δ > 0, δ ≤ δ₀ ∧ δ ≤ δ₁ ∧ δ < r - r₀ := by
    have h := hr.1
    refine ⟨min (min δ₀ δ₁) ((r - r₀) / 2), lt_min (lt_min hδ₀ hδ₁) (by linarith),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans_lt (by linarith)⟩
  have htt := sameCollarTravelTimes_of_lens hr₀ hr.1 hr.2 hc₀ hC hM hK0 hconv hg₁ hg₂ hK₁ hK₂
    hreg2 hvan hlens h3
  refine ⟨δ, hδ, habs δ hδ h1 g₁ g₂ Dg₁ Dg₂ (collarBounds_mono hg₁ hr.2)
    (collarBounds_mono hg₂ hr.2) (derivLipschitz_mono hK₂ hr.2) hreg2 hvan (fun z _ => hM₂ z) htt
    ?_ ?_⟩
  · intro H hH z hz
    exact hint _ (fun z => g₂ z - g₁ z) (r - δ) r hreg hr0 hvan0 (fun z _ => hΛ z) H hH z hz
  · intro B hB hray z hz hz'
    exact hst δ hδ h2 (fun z => g₂ z - g₁ z) h𝓗 hN B hB hray z hz hz'

/-- **Conditional lens rigidity of the outer shell, for metrics given on the whole ball.** The
coefficients in the core `‖z‖ < r₀` enter only through their smoothness; see
`conditional_outer_shell_rigidity_3D` for the version without any hypothesis there. -/
theorem outer_shell_rigidity_of_extension {g₁ g₂ : Form3D}
    {Dg₁ Dg₂ : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {r₀ R c₀ C M K α : ℝ} {k : ℕ} {𝓗 : Set Form3D}
    (hr₀ : 0 < r₀) (hrR : r₀ < R) (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M) (hK0 : 0 ≤ K)
    (hconv : 3 / (2 * c₀) * M * R < 1) (hk : 2 ≤ k) (hα : 0 < α)
    (hαk : (k : ℝ) ≤ 2 * (k - 1) * α)
    (hg₁ : CollarMetricBounds g₁ Dg₁ r₀ R c₀ C M) (hg₂ : CollarMetricBounds g₂ Dg₂ r₀ R c₀ C M)
    (hK₁ : DerivLipschitz Dg₁ R K) (hK₂ : DerivLipschitz Dg₂ R K)
    (hreg : ContDiff ℝ k fun z => g₂ z - g₁ z) (hout : ∀ z, R ≤ ‖z‖ → g₂ z = g₁ z)
    (hgauge : ∀ z ∈ outerShell3D r₀ R, ∀ w : E3, (g₂ z - g₁ z) z w = 0)
    (h𝓗 : (fun z => g₂ z - g₁ z) ∈ 𝓗)
    (hlens : SameShellLensData g₁ g₂ Dg₁ Dg₂ r₀ R)
    (hstab : LinearCollarHolderStability g₁ Dg₁ r₀ R k α 𝓗) :
    ∀ z ∈ outerShell3D r₀ R, g₂ z = g₁ z := by
  have hmain := outer_shell_vanishing_of_continuousOn_3D (h := fun z => g₂ z - g₁ z) hr₀ hrR
    hreg.continuous.continuousOn ?_
  · exact fun z hz => sub_eq_zero.1 (hmain z hz)
  intro r hr hprev x₀ hx₀
  have hvan : ∀ z, r ≤ ‖z‖ → g₂ z = g₁ z := fun z hz => sub_eq_zero.1 <|
    eq_zero_of_vanishing_outside (h := fun z => g₂ z - g₁ z) hreg.continuous (hr₀.trans hr.1)
      (fun z hz => by
        rcases le_total ‖z‖ R with h1 | h1
        · exact hprev z ⟨(hr.1.trans hz).le, h1⟩ hz
        · exact sub_eq_zero.2 (hout z h1)) hz
  obtain ⟨δ, hδ, hfin⟩ := exists_next_layer hr₀ hc₀ hC hM hK0 hconv hk hα hαk hg₁ hg₂ hK₁ hK₂
    hreg hgauge h𝓗 hlens hstab hr hvan
  refine ⟨δ, hδ, fun z hz => sub_eq_zero.2 (hfin z ?_)⟩
  have h1 := norm_sub_norm_le x₀ z
  have h2 : ‖x₀‖ = r := by simpa using hx₀
  have h3 : ‖z - x₀‖ < δ := by simpa [dist_eq_norm] using hz.1
  rw [norm_sub_rev] at h1
  linarith

/-! ## Nothing is assumed in the core -/

/-- The coefficients of `g₁, g₂` **on the shell** extend to coefficients on `ℝ³` with the stated
bounds, and the extensions can be chosen equal for `‖z‖ ≥ R` with a difference of class `C^k`. This
encodes regularity of `g₁, g₂` on the closed shell and agreement of their `k`-jets on `S_R`. The
values of `g₁, g₂` in the core `‖z‖ < r₀` do not occur, and the extension need not be positive or
free of trapping there. -/
def HasShellExtension (g₁ g₂ : Form3D) (Dg₁ Dg₂ : E3 → E3 → E3 → E3 →L[ℝ] ℝ)
    (r₀ R c₀ C M K : ℝ) (k : ℕ) : Prop :=
  ∃ (G₁ G₂ : Form3D) (DG₁ DG₂ : E3 → E3 → E3 → E3 →L[ℝ] ℝ),
    (∀ z ∈ outerShell3D r₀ R, G₁ z = g₁ z ∧ G₂ z = g₂ z ∧ DG₁ z = Dg₁ z ∧ DG₂ z = Dg₂ z) ∧
    CollarMetricBounds G₁ DG₁ r₀ R c₀ C M ∧ CollarMetricBounds G₂ DG₂ r₀ R c₀ C M ∧
    DerivLipschitz DG₁ R K ∧ DerivLipschitz DG₂ R K ∧
    (ContDiff ℝ k fun z => G₂ z - G₁ z) ∧ ∀ z, R ≤ ‖z‖ → G₂ z = G₁ z

/-- Geodesics of the shell only see the metric on the shell. -/
lemma unitShellGeodesic_congr {g G : Form3D} {Dg DG : E3 → E3 → E3 → E3 →L[ℝ] ℝ}
    {γ γ' γ'' : ℝ → E3} {r₀ R T : ℝ}
    (he : ∀ z ∈ outerShell3D r₀ R, G z = g z ∧ DG z = Dg z)
    (h : IsUnitShellGeodesic3D g Dg γ γ' γ'' r₀ R T) :
    IsUnitShellGeodesic3D G DG γ γ' γ'' r₀ R T := by
  refine ⟨h.hτ, h.in_shell, h.hasDeriv_γ, h.hasDeriv_γ', fun t ht w => ?_, fun t ht => ?_⟩
  · obtain ⟨h1, h2⟩ := he _ (h.in_shell t ht)
    rw [h1, koszulForm, h2]; exact h.ode t ht w
  · rw [(he _ (h.in_shell t ht)).1]; exact h.unit t ht

/-- **Conditional lens rigidity of the outer shell (NC-17a).** Let `g₁, g₂` be Riemannian metrics on
the shell `r₀ ≤ ‖z‖ ≤ R`, not necessarily radial or conformal, satisfying the convexity condition
`(3 / (2 c₀)) M R < 1`, with matching `k`-jets on `S_R` (`hext`), in a common radial gauge
`(g₂ - g₁)(z, ·) = 0` (`hgauge`) and with the same lens data for chords of the shell (`hlens`). If
the linearised problem for `g₁` is Hölder stable with exponent `α ≥ k / (2 (k - 1))` (`hstab`), then
`g₂ = g₁` on the whole shell.

No smallness of `g₂ - g₁` is assumed, and nothing is assumed about the metrics in the core
`‖z‖ < r₀`. The theorem is conditional: `hstab` with `𝓗 = Set.univ` is a linear stability estimate
which this library does not prove, and which is stronger than the weighted estimates of
Stefanov–Uhlmann–Vasy; see the module docstring. The radial gauge is their normal gauge when the
radial lines are normal geodesics of `g₁`. -/
theorem conditional_outer_shell_rigidity_3D {g₁ g₂ : Form3D}
    {Dg₁ Dg₂ : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {r₀ R c₀ C M K α : ℝ} {k : ℕ} {𝓗 : Set Form3D}
    (hr₀ : 0 < r₀) (hrR : r₀ < R) (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M) (hK0 : 0 ≤ K)
    (hconv : 3 / (2 * c₀) * M * R < 1) (hk : 2 ≤ k) (hα : 0 < α)
    (hαk : (k : ℝ) ≤ 2 * (k - 1) * α)
    (hext : HasShellExtension g₁ g₂ Dg₁ Dg₂ r₀ R c₀ C M K k)
    (hgauge : ∀ z ∈ outerShell3D r₀ R, ∀ w : E3, (g₂ z - g₁ z) z w = 0)
    (h𝓗 : ∀ h : Form3D, (∀ z ∈ outerShell3D r₀ R, h z = g₂ z - g₁ z) → h ∈ 𝓗)
    (hlens : SameShellLensData g₁ g₂ Dg₁ Dg₂ r₀ R)
    (hstab : LinearCollarHolderStability g₁ Dg₁ r₀ R k α 𝓗) :
    ∀ z ∈ outerShell3D r₀ R, g₂ z = g₁ z := by
  obtain ⟨G₁, G₂, DG₁, DG₂, he, hG₁, hG₂, hL₁, hL₂, hreg, hout⟩ := hext
  have key := outer_shell_rigidity_of_extension (𝓗 := 𝓗) (α := α) hr₀ hrR hc₀ hC hM hK0 hconv hk
    hα hαk hG₁ hG₂ hL₁ hL₂ hreg hout
    (fun z hz w => by rw [(he z hz).1, (he z hz).2.1]; exact hgauge z hz w)
    (h𝓗 _ fun z hz => by rw [(he z hz).1, (he z hz).2.1])
    (fun γ γ' γ'' T hγ h1 h2 => by
      obtain ⟨η, η', η'', hη, h3⟩ := hlens γ γ' γ'' T
        (unitShellGeodesic_congr (fun z hz => ⟨(he z hz).1.symm, (he z hz).2.2.1.symm⟩) hγ) h1 h2
      exact ⟨η, η', η'',
        unitShellGeodesic_congr (fun z hz => ⟨(he z hz).2.1, (he z hz).2.2.2⟩) hη, h3⟩)
    (fun r_c hr Λ => by
      obtain ⟨K₀, hK₀, δ₁, hδ₁, hst⟩ := hstab r_c hr Λ
      refine ⟨K₀, hK₀, δ₁, hδ₁, fun δ hδ hδ' h hh hN B hB hray => hst δ hδ hδ' h hh hN B hB ?_⟩
      intro γ γ' γ'' τ hγ
      have he' : ∀ z ∈ outerShell3D r₀ r_c, G₁ z = g₁ z ∧ DG₁ z = Dg₁ z := fun z hz =>
        have hz' : z ∈ outerShell3D r₀ R := ⟨hz.1, hz.2.trans hr.2⟩
        ⟨(he z hz').1, (he z hz').2.2.1⟩
      exact hray γ γ' γ'' τ ⟨unitShellGeodesic_congr he' hγ.toIsUnitShellGeodesic3D,
        hγ.in_collar, hγ.bdry_pos, hγ.bdry_neg⟩)
  intro z hz
  rw [← (he z hz).1, ← (he z hz).2.1]
  exact key z hz

/-! ## Up to a boundary-fixing diffeomorphism -/

/-- **Conditional rigidity up to a diffeomorphism.** The same statement for `ψ^* g`, where `ψ` fixes
the sphere `S_R` pointwise and puts `g` in the gauge of `g₁`: on the shell `ψ` is an isometry from
`g₁` to `g`. The hypotheses on the second metric are hypotheses on `ψ^* g`. -/
theorem conditional_outer_shell_rigidity_pullback_3D {g₁ g : Form3D} {ψ : E3 → E3}
    {Dψ : E3 → E3 →L[ℝ] E3} {Dg₁ Dg₂ : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {r₀ R c₀ C M K α : ℝ}
    {k : ℕ} (hr₀ : 0 < r₀) (hrR : r₀ < R) (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M) (hK0 : 0 ≤ K)
    (hconv : 3 / (2 * c₀) * M * R < 1) (hk : 2 ≤ k) (hα : 0 < α)
    (hαk : (k : ℝ) ≤ 2 * (k - 1) * α)
    (hext : HasShellExtension g₁ (pullbackMetric ψ Dψ g) Dg₁ Dg₂ r₀ R c₀ C M K k)
    (hgauge : ∀ z ∈ outerShell3D r₀ R, ∀ w : E3, (pullbackMetric ψ Dψ g z - g₁ z) z w = 0)
    (hlens : SameShellLensData g₁ (pullbackMetric ψ Dψ g) Dg₁ Dg₂ r₀ R)
    (hstab : LinearCollarHolderStability g₁ Dg₁ r₀ R k α Set.univ) :
    ∀ z ∈ outerShell3D r₀ R, ∀ u w : E3, g (ψ z) (Dψ z u) (Dψ z w) = g₁ z u w := by
  intro z hz u w
  have h := conditional_outer_shell_rigidity_3D hr₀ hrR hc₀ hC hM hK0 hconv hk hα hαk hext hgauge
    (fun _ _ => mem_univ _) hlens hstab z hz
  rw [← pullbackMetric_apply, h]

/-! ## The stability hypothesis holds for nonnegative perturbations of the Euclidean metric -/

/-- The Euclidean metric. -/
def euclid3D : Form3D := fun _ => innerSL ℝ

/-- Perturbations that are nonnegative on the shell. -/
def nonnegTensors (r₀ R : ℝ) : Set Form3D :=
  {h | ∀ z ∈ outerShell3D r₀ R, ∀ v : E3, 0 ≤ h z v v}

/-- A symmetric nonnegative form is controlled by its quadratic form. -/
lemma norm_le_of_quadratic_le {T : E3 →L[ℝ] E3 →L[ℝ] ℝ} (hs : ∀ u w, T u w = T w u)
    (hp : ∀ v, 0 ≤ T v v) {N : ℝ} (hN : 0 ≤ N) (hq : ∀ v, T v v ≤ N * ‖v‖ ^ 2) : ‖T‖ ≤ N := by
  refine ContinuousLinearMap.opNorm_le_bound₂ _ hN fun u w => ?_
  -- normalise and polarise
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  have hu' : 0 < ‖u‖ := norm_pos_iff.2 hu
  have hw' : 0 < ‖w‖ := norm_pos_iff.2 hw
  have e : ∀ c : ℝ, 0 ≤ T u u + 2 * c * T u w + c ^ 2 * T w w := fun c => by
    have h1 := hp (u + c • w)
    simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul] at h1
    rw [hs w u] at h1
    linarith
  have h1 := e (‖u‖ / ‖w‖)
  have h2 := e (-(‖u‖ / ‖w‖))
  have h3 : (‖u‖ / ‖w‖) ^ 2 * T w w ≤ N * ‖u‖ ^ 2 := by
    calc _ ≤ (‖u‖ / ‖w‖) ^ 2 * (N * ‖w‖ ^ 2) := by gcongr; exact hq w
      _ = _ := by field_simp
  have h4 := hq u
  have h5 : ‖u‖ / ‖w‖ * |T u w| ≤ N * ‖u‖ ^ 2 := by
    rcases abs_cases (T u w) with ⟨h6, -⟩ | ⟨h6, -⟩ <;> rw [h6] <;> nlinarith
  rw [Real.norm_eq_abs]
  have h6 : |T u w| = ‖w‖ / ‖u‖ * (‖u‖ / ‖w‖ * |T u w|) := by field_simp
  rw [h6]
  calc _ ≤ ‖w‖ / ‖u‖ * (N * ‖u‖ ^ 2) := by gcongr
    _ = _ := by field_simp

/-- A symmetric nonnegative form with `T(z, ·) = 0` has a unit direction orthogonal to `z` in which
it is at least half its norm. -/
lemma exists_tangential_direction {T : E3 →L[ℝ] E3 →L[ℝ] ℝ} (hs : ∀ u w, T u w = T w u)
    (hp : ∀ v, 0 ≤ T v v) {z : E3} (hz : z ≠ 0) (hg : ∀ w, T z w = 0) (hT : 0 < ‖T‖) :
    ∃ e : E3, ‖e‖ = 1 ∧ inner ℝ z e = 0 ∧ ‖T‖ / 2 ≤ T e e := by
  obtain ⟨v, hv⟩ : ∃ v, ‖T‖ / 2 * ‖v‖ ^ 2 < T v v := by
    by_contra hcon
    push Not at hcon
    linarith [norm_le_of_quadratic_le hs hp (by positivity) hcon]
  set c := inner ℝ z v / ‖z‖ ^ 2 with hc
  set p := v - c • z with hp'
  have hzn : ‖z‖ ^ 2 ≠ 0 := by positivity
  have ho : inner ℝ z p = 0 := by
    rw [hp', inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hc,
      div_mul_cancel₀ _ hzn, sub_self]
  have hTp : T p p = T v v := by
    have h1 : T v z = 0 := by rw [hs, hg]
    simp only [hp', map_sub, map_smul, _root_.sub_apply, _root_.smul_apply, hg, h1, smul_eq_mul]
    ring
  have hpv : ‖p‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    have h1 : v = p + c • z := by rw [hp']; abel
    have h2 : ‖v‖ ^ 2 = ‖p‖ ^ 2 + ‖c • z‖ ^ 2 := by
      rw [h1, norm_add_sq_real, inner_smul_right, real_inner_comm, ho]; ring
    rw [h2]; linarith [sq_nonneg ‖c • z‖]
  have h3 : ‖T‖ / 2 * ‖p‖ ^ 2 < T p p := by
    rw [hTp]; exact lt_of_le_of_lt (by gcongr) hv
  have hp0 : 0 < ‖p‖ := by
    refine norm_pos_iff.2 fun h => ?_
    rw [h] at h3; simp at h3
  refine ⟨‖p‖⁻¹ • p, ?_, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hp0.ne']
  · rw [inner_smul_right, ho, mul_zero]
  · simp only [map_smul, _root_.smul_apply, smul_eq_mul]
    rw [← mul_assoc, ← sq, inv_pow, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    exact h3.le

/-- The straight chord `t ↦ z + t e`, tangent at `z`, is a collar ray of the Euclidean metric. -/
lemma euclid_chord_isCollarRay {r₀ r_c δ : ℝ} {z e : E3} (he : ‖e‖ = 1) (ho : inner ℝ z e = 0)
    (hr₀ : r₀ ≤ r_c - δ) (hz : r_c - δ ≤ ‖z‖) (hz' : ‖z‖ < r_c) :
    IsCollarRay3D euclid3D (fun _ _ _ => 0) (fun t => z + t • e) (fun _ => e) (fun _ => 0)
      r₀ r_c δ (√(r_c ^ 2 - ‖z‖ ^ 2)) := by
  have hz0 := norm_nonneg z
  have hrc : 0 ≤ r_c := hz0.trans hz'.le
  have hpos : 0 < r_c ^ 2 - ‖z‖ ^ 2 := by nlinarith
  have hn : ∀ t : ℝ, ‖z + t • e‖ ^ 2 = ‖z‖ ^ 2 + t ^ 2 := fun t => by
    rw [norm_add_sq_real, inner_smul_right, ho, norm_smul, he, Real.norm_eq_abs, mul_one, sq_abs]
    ring
  have hlo : ∀ t : ℝ, ‖z‖ ≤ ‖z + t • e‖ := fun t =>
    le_of_sq_le_sq (by rw [hn]; linarith [sq_nonneg t]) (norm_nonneg _)
  have hhi : ∀ t ∈ Icc (-√(r_c ^ 2 - ‖z‖ ^ 2)) (√(r_c ^ 2 - ‖z‖ ^ 2)), ‖z + t • e‖ ≤ r_c :=
    fun t ht => le_of_sq_le_sq (by
      have h1 := sq_le_sq' ht.1 ht.2
      rw [Real.sq_sqrt hpos.le] at h1
      rw [hn]; linarith) hrc
  have hend : ∀ t : ℝ, t ^ 2 = r_c ^ 2 - ‖z‖ ^ 2 → ‖z + t • e‖ = r_c := fun t ht => by
    rw [← sq_eq_sq₀ (norm_nonneg _) hrc, hn, ht]; ring
  refine ⟨⟨Real.sqrt_pos.2 hpos, fun t ht => ⟨hr₀.trans (hz.trans (hlo t)), hhi t ht⟩,
    fun t _ => ?_, fun t _ => hasDerivWithinAt_const _ _ _, fun t _ w => ?_, fun t _ => ?_⟩,
    fun t _ => hz.trans (hlo t), hend _ (Real.sq_sqrt hpos.le),
    hend _ (by rw [neg_sq, Real.sq_sqrt hpos.le])⟩
  · have h1 := ((hasDerivAt_id t).smul_const e).const_add z
    rw [one_smul] at h1
    exact h1.hasDerivWithinAt
  · simp [koszulForm]
  · rw [euclid3D, innerSL_apply_apply, real_inner_self_eq_norm_sq, he, one_pow]

lemma continuous_norm_field {F : Type*} [NormedAddCommGroup F] {h : E3 → F}
    (hh : Continuous h) : Continuous fun z => ‖h z‖ := hh.norm

lemma form_norm_eq_zero {T : E3 →L[ℝ] E3 →L[ℝ] ℝ} (hT : T = 0) : ‖T‖ = 0 := by
  rw [hT]; exact ContinuousLinearMap.opNorm_zero

/-- Mean value bound along a unit direction. -/
lemma field_lipschitz_along {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {h : E3 → F}
    (hh : Differentiable ℝ h) {z e : E3} (he : ‖e‖ = 1) {D τ : ℝ} (hτ : 0 ≤ τ)
    (hD : ∀ s ∈ Icc (-τ) τ, norm₁ h (z + s • e) ≤ D) {t : ℝ} (ht : t ∈ Icc (-τ) τ) :
    ‖h (z + t • e) - h z‖ ≤ D * |t| := by
  have hline : ∀ s : ℝ, HasDerivAt (fun s : ℝ => z + s • e) e s := fun s => by
    have h1 := ((hasDerivAt_id s).smul_const e).const_add z
    rwa [one_smul] at h1
  have h1 := (convex_Icc (-τ) τ).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t : ℝ => h (z + t • e)) (C := D) (f' := fun t => fderiv ℝ h (z + t • e) e)
    (fun s _ => ((hh _).hasFDerivAt.comp_hasDerivAt s (hline s)).hasDerivWithinAt)
    (fun s hs => (norm_fderiv_apply_le h _ e).trans (by rw [he, mul_one]; exact hD s hs))
    (show (0 : ℝ) ∈ Icc (-τ) τ from ⟨by linarith, hτ⟩) ht
  rwa [sub_zero, Real.norm_eq_abs, zero_smul, add_zero] at h1

/-- **The stability hypothesis is a theorem for nonnegative perturbations of the Euclidean metric**,
with exponent `α = k / (k + 1)`. If the integral of `h ≥ 0` over a chord is small, then so is `h` at
the touching point, since `h` cannot drop faster than its derivative allows. -/
theorem euclid_linearCollarHolderStability_nonneg {r₀ R : ℝ} (hr₀ : 0 < r₀) {k : ℕ}
    (hk : 1 ≤ k) :
    LinearCollarHolderStability euclid3D (fun _ _ _ => 0) r₀ R k ((k : ℝ) / (k + 1))
      (nonnegTensors r₀ R) := by
  intro r_c hrc Λ
  have hr : 0 < r_c := hr₀.trans hrc.1
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨A, hA, hint⟩ := collar_interpolation_order hk Λ
  refine ⟨(8 * A * r_c) ^ ((k : ℝ) / (k + 1)), by positivity, (r_c - r₀) / 2,
    by linarith [hrc.1], ?_⟩
  intro δ hδ hδ' h hh hN B hB hray z hz hz'
  have hcol : r₀ ≤ r_c - δ := by linarith [hrc.1]
  -- the maximum of `‖h‖` in the collar
  have hcpt : IsCompact (Metric.closedBall (0 : E3) r_c ∩ {z | r_c - δ ≤ ‖z‖}) :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  obtain ⟨z₀, hz₀, hmax⟩ := hcpt.exists_isMaxOn ⟨z, by simpa using hz', hz⟩
    (continuous_norm_field hN.contDiff.continuous).continuousOn
  set H := ‖h z₀‖ with hH
  have hzH : ‖h z‖ ≤ H := hmax ⟨by simpa using hz', hz⟩
  refine hzH.trans ?_
  have hz₀r : ‖z₀‖ ≤ r_c := by simpa using hz₀.1
  rcases (norm_nonneg (h z₀)).eq_or_lt with h0 | h0
  · rw [hH, ← h0]; positivity
  have hz₀lt : ‖z₀‖ < r_c := lt_of_le_of_ne hz₀r fun he => by
    exact h0.ne' (form_norm_eq_zero (hN.vanish z₀ he.ge))
  have hall : ∀ w, r_c - δ ≤ ‖w‖ → ‖h w‖ ≤ H := by
    intro w hw
    rcases le_total ‖w‖ r_c with h1 | h1
    · exact hmax ⟨by simpa using h1, hw⟩
    · exact (form_norm_eq_zero (hN.vanish w h1)).trans_le h0.le
  set D := A * H ^ (((k : ℝ) - 1) / k) with hD
  have hD0 : 0 < D := by positivity
  have hDh : ∀ w, r_c - δ ≤ ‖w‖ → norm₁ h w ≤ D :=
    hint _ h (r_c - δ) r_c hN.contDiff hr hN.vanish
      (fun w hw => hN.bound w (hcol.trans hw)) H hall
  -- the chord
  have hshell : z₀ ∈ outerShell3D r₀ r_c := ⟨hcol.trans hz₀.2, hz₀r⟩
  have hmem : ∀ w ∈ outerShell3D r₀ r_c, ∀ v, 0 ≤ h w v v := fun w hw =>
    hh w ⟨hw.1, hw.2.trans hrc.2⟩
  have hz₀0 : z₀ ≠ 0 := norm_pos_iff.1 (hr₀.trans_le hshell.1)
  obtain ⟨e, he, ho, hTe⟩ := exists_tangential_direction (hN.symm z₀ hshell) (hmem z₀ hshell)
    hz₀0 (hN.gauge z₀ hshell) h0
  have hγ := euclid_chord_isCollarRay (r₀ := r₀) (δ := δ) he ho hcol hz₀.2 hz₀lt
  set τ := √(r_c ^ 2 - ‖z₀‖ ^ 2) with hτdef
  have hτ : 0 < τ := hγ.hτ
  have hτr : τ ≤ r_c := by
    rw [hτdef]; exact Real.sqrt_le_iff.2 ⟨hr.le, by linarith [sq_nonneg ‖z₀‖]⟩
  set f : ℝ → ℝ := fun t => h (z₀ + t • e) e e with hf
  have hfc : Continuous f :=
    (((hN.contDiff.continuous.comp (by fun_prop : Continuous fun t : ℝ => z₀ + t • e)).clm_apply
      continuous_const).clm_apply continuous_const)
  have hdiff : Differentiable ℝ h := hN.contDiff.differentiable (by
    exact_mod_cast (by omega : k ≠ 0))
  have hlip : ∀ t ∈ Icc (-τ) τ, |f t - f 0| ≤ D * |t| := by
    intro t ht
    have h1 := field_lipschitz_along hdiff he hτ.le (fun s hs => hDh _ (hγ.in_collar s hs)) ht
    refine le_trans ?_ h1
    have h2 := (h (z₀ + t • e) - h z₀).le_opNorm₂ e e
    rw [he, mul_one, mul_one, Real.norm_eq_abs, _root_.sub_apply, _root_.sub_apply] at h2
    simpa only [hf, zero_smul, add_zero] using h2
  have hf0 : H / 2 ≤ f 0 := by simpa [hf] using hTe
  have hfτ : f τ = 0 := by
    have h1 := hN.vanish _ hγ.bdry_pos.ge
    simp only [hf]; rw [h1]; rfl
  set s := H / (4 * D) with hs
  have hs0 : 0 < s := by positivity
  have hsτ : s ≤ τ := by
    have h1 := hlip τ ⟨by linarith, le_rfl⟩
    rw [hfτ, zero_sub, abs_neg, abs_of_pos hτ] at h1
    have h2 := (le_abs_self _).trans h1
    rw [hs, div_le_iff₀ (by positivity)]
    nlinarith
  have hflow : ∀ t ∈ Icc (-s) s, H / 4 ≤ f t := by
    intro t ht
    have h1 := (abs_le.1 (hlip t ⟨by linarith [ht.1], ht.2.trans hsτ⟩)).1
    have h2 : D * |t| ≤ H / 4 := by
      calc D * |t| ≤ D * s := by gcongr; exact abs_le.2 ht
        _ = _ := by rw [hs]; field_simp
    linarith
  have hIlow : H / 4 * (2 * s) ≤ ∫ t in (-τ)..τ, f t := by
    calc H / 4 * (2 * s) = ∫ _ in (-s)..s, H / 4 := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      _ ≤ ∫ t in (-s)..s, f t := intervalIntegral.integral_mono_on (by linarith)
          intervalIntegrable_const (hfc.intervalIntegrable _ _) hflow
      _ ≤ ∫ t in (-τ)..τ, f t := by
          refine intervalIntegral.integral_mono_interval (by linarith) (by linarith) hsτ ?_
            (hfc.intervalIntegrable _ _)
          refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht => ?_)
          exact hmem _ (hγ.in_shell t (Ioc_subset_Icc_self ht)) e
  have hdata : ∫ t in (-τ)..τ, f t ≤ B * τ := (le_abs_self _).trans (hray _ _ _ τ hγ)
  have h1 : H ^ 2 ≤ 8 * D * (B * r_c) := by
    have h2 : H / 4 * (2 * s) = H ^ 2 / (8 * D) := by rw [hs]; field_simp; ring
    have h3 : H ^ 2 / (8 * D) ≤ B * r_c := by
      rw [← h2]; exact hIlow.trans (hdata.trans (by gcongr))
    rwa [div_le_iff₀ (by positivity), mul_comm] at h3
  have h5 : H ^ (((k : ℝ) + 1) / k) ≤ 8 * A * r_c * B := by
    have h6 : H ^ (((k : ℝ) + 1) / k) * H ^ (((k : ℝ) - 1) / k) = H ^ 2 := by
      rw [← Real.rpow_add h0, ← Real.rpow_natCast]
      congr 1; field_simp; push_cast; ring
    have h7 : 0 < H ^ (((k : ℝ) - 1) / k) := by positivity
    refine le_of_mul_le_mul_right ?_ h7
    rw [h6]
    calc _ ≤ _ := h1
      _ = _ := by rw [hD]; ring
  calc H = (H ^ (((k : ℝ) + 1) / k)) ^ ((k : ℝ) / (k + 1)) := by
        rw [← Real.rpow_mul h0.le, div_mul_div_cancel₀' (by positivity), div_self (by positivity),
          Real.rpow_one]
    _ ≤ (8 * A * r_c * B) ^ ((k : ℝ) / (k + 1)) := by gcongr
    _ = _ := Real.mul_rpow (by positivity) hB

/-- **An unconditional case.** A metric on the shell that is at least the Euclidean one, has the
Euclidean radial part `g₂(z, ·) = ⟪z, ·⟫`, the same `k`-jet on `S_R` (`k ≥ 3`) and the same lens
data, is Euclidean. The stability hypothesis is discharged by
`euclid_linearCollarHolderStability_nonneg`.

This shows that the hypotheses of the conditional theorem can be met. It is not a sharp result: the
conclusion also follows from a direct length comparison, which needs only `g₂ ≥ euclid` and equal
endpoints and lengths. The `g₂`-geodesic `η` matching a Euclidean chord of length `2T` has Euclidean
length at most `2T`, so it is that chord and `g₂` is Euclidean along it; the chords through a point
fill an open cone of directions. For all boundary distances, and without `g₂ ≥ euclid`, rigidity of
flat domains is due to Gromov (1983). -/
theorem euclid_outer_shell_rigidity_of_ge_3D {g₂ : Form3D} {Dg₂ : E3 → E3 → E3 → E3 →L[ℝ] ℝ}
    {r₀ R c₀ C M K : ℝ} {k : ℕ} (hr₀ : 0 < r₀) (hrR : r₀ < R) (hc₀ : 0 < c₀) (hC : 0 < C)
    (hM : 0 ≤ M) (hK0 : 0 ≤ K) (hconv : 3 / (2 * c₀) * M * R < 1) (hk : 3 ≤ k)
    (hext : HasShellExtension euclid3D g₂ (fun _ _ _ => 0) Dg₂ r₀ R c₀ C M K k)
    (hgauge : ∀ z ∈ outerShell3D r₀ R, ∀ w : E3, g₂ z z w = inner ℝ z w)
    (hge : ∀ z ∈ outerShell3D r₀ R, ∀ v : E3, ‖v‖ ^ 2 ≤ g₂ z v v)
    (hlens : SameShellLensData euclid3D g₂ (fun _ _ _ => 0) Dg₂ r₀ R) :
    ∀ z ∈ outerShell3D r₀ R, ∀ u w : E3, g₂ z u w = inner ℝ u w := by
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have key := conditional_outer_shell_rigidity_3D (α := (k : ℝ) / (k + 1))
    (𝓗 := nonnegTensors r₀ R) hr₀ hrR hc₀ hC hM hK0 hconv (by omega) (by positivity)
    (by
      rw [mul_div_assoc', le_div_iff₀ (by positivity)]
      nlinarith) hext
    (fun z hz w => by
      rw [_root_.sub_apply, _root_.sub_apply, hgauge z hz w, euclid3D, innerSL_apply_apply,
        sub_self])
    (fun h hh z hz v => by
      rw [hh z hz, _root_.sub_apply, _root_.sub_apply, euclid3D, innerSL_apply_apply,
        real_inner_self_eq_norm_sq]
      exact sub_nonneg.2 (hge z hz v)) hlens
    (euclid_linearCollarHolderStability_nonneg hr₀ (by omega))
  intro z hz u w
  rw [key z hz, euclid3D, innerSL_apply_apply]

/-! ## Non-vacuity -/

/-- The hypotheses on the pair of metrics hold for the Euclidean metric against itself. -/
theorem euclid_hypotheses {r₀ R : ℝ} (k : ℕ) :
    HasShellExtension euclid3D euclid3D (fun _ _ _ => 0) (fun _ _ _ => 0) r₀ R 1 1 0 0 k ∧
      SameShellLensData euclid3D euclid3D (fun _ _ _ => 0) (fun _ _ _ => 0) r₀ R := by
  have hb : CollarMetricBounds euclid3D (fun _ _ _ => 0) r₀ R 1 1 0 := by
    refine ⟨fun x _ u w => ?_, continuousOn_const, fun x _ a b => hasFDerivWithinAt_const _ _ _,
      fun x _ w => ?_, fun x _ w => ?_, fun x _ u v w => by simp⟩
    · rw [euclid3D, innerSL_apply_apply, innerSL_apply_apply, real_inner_comm]
    · rw [euclid3D, innerSL_apply_apply, real_inner_self_eq_norm_sq, one_mul]
    · rw [euclid3D, innerSL_apply_apply, real_inner_self_eq_norm_sq, one_mul]
  have hl : DerivLipschitz (fun _ _ _ => 0) R 0 := fun x _ y _ a b d => by simp
  refine ⟨⟨euclid3D, euclid3D, fun _ _ _ => 0, fun _ _ _ => 0, fun _ _ => ⟨rfl, rfl, rfl, rfl⟩,
    hb, hb, hl, hl, ?_, fun _ _ => rfl⟩,
    fun γ γ' γ'' T hγ _ _ => ⟨γ, γ', γ'', hγ, rfl, rfl, rfl, rfl⟩⟩
  have h0 : (fun z => euclid3D z - euclid3D z) = fun _ => 0 := funext fun z => by
    ext u w; exact sub_self (euclid3D z u w)
  rw [h0]; exact contDiff_const

section TangentialBump

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The inner product as a real bilinear form. -/
def innerForm (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] : V →L[ℝ] V →L[ℝ] ℝ :=
  innerSL ℝ

lemma innerForm_apply (u w : V) : innerForm V u w = inner ℝ u w := innerSL_apply_apply ℝ u w

/-- The tensor `χ(z) (‖z‖² I - z ⊗ z)`: for `χ ≥ 0` it is nonnegative, with zero radial part. -/
def tangentialBump (χ : V → ℝ) (z : V) : V →L[ℝ] V →L[ℝ] ℝ :=
  χ z • (‖z‖ ^ 2 • innerForm V - (innerForm V z).smulRight (innerForm V z))

lemma tangentialBump_apply (χ : V → ℝ) (z u w : V) :
    tangentialBump χ z u w = χ z * (‖z‖ ^ 2 * inner ℝ u w - inner ℝ z u * inner ℝ z w) := by
  simp only [tangentialBump, _root_.smul_apply, _root_.sub_apply,
    ContinuousLinearMap.smulRight_apply, innerForm_apply, smul_eq_mul]

lemma tangentialBump_eq_zero {χ : V → ℝ} {z : V} (h : χ z = 0) : tangentialBump χ z = 0 := by
  ext u w
  rw [tangentialBump_apply, h, zero_mul]
  rfl

lemma contDiff_smul_sub {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {χ a : V → ℝ}
    {S : V → F} {k : ℕ} (hχ : ContDiff ℝ k χ) (ha : ContDiff ℝ k a) (hS : ContDiff ℝ k S) (T : F) :
    ContDiff ℝ k fun z => χ z • (a z • T - S z) :=
  hχ.fun_smul ((ha.fun_smul contDiff_const).sub hS)

lemma contDiff_tangentialBump {χ : V → ℝ} {k : ℕ} (h1 : ContDiff ℝ k χ) :
    ContDiff ℝ k (tangentialBump χ) := by
  have h2 : ContDiff ℝ k (fun z : V => ‖z‖ ^ 2) := contDiff_norm_sq ℝ
  have h3 : ContDiff ℝ k (fun z : V => innerForm V z) := (innerForm V).contDiff
  exact contDiff_smul_sub h1 h2 (h3.smulRight h3) (innerForm V)

end TangentialBump

/-- The class for which the stability hypothesis is proved contains nonzero perturbations at every
radius: `euclid_linearCollarHolderStability_nonneg` is not a statement about `h = 0`. -/
theorem exists_nonzero_nonneg_gauge_tensor {r₀ R r_c : ℝ} (hr₀ : 0 < r₀) (hr : r₀ < r_c) (k : ℕ)
    (hk : 2 ≤ k) : ∃ h ∈ nonnegTensors r₀ R, (∃ Λ, IsRadialGaugeTensor h r₀ r_c k Λ) ∧
      ∃ z ∈ outerShell3D r₀ r_c, h z ≠ 0 := by
  let χ : ContDiffBump (0 : E3) := ⟨r₀, r_c, hr₀, hr⟩
  have hχ0 : ∀ z : E3, r_c ≤ ‖z‖ → χ z = 0 := fun z hz =>
    χ.zero_of_le_dist (by simpa [dist_zero_right] using hz)
  have hreg : ContDiff ℝ k (tangentialBump χ) := contDiff_tangentialBump χ.contDiff
  have hvan : ∀ z, r_c ≤ ‖z‖ → tangentialBump χ z = 0 := fun z hz =>
    tangentialBump_eq_zero (hχ0 z hz)
  obtain ⟨Λ, -, hΛ, -⟩ := exists_deriv_bounds hk hreg hvan
  refine ⟨tangentialBump χ, fun z _ v => ?_, ⟨Λ, hreg, hvan, fun z _ u w => ?_, fun z _ w => ?_,
    fun z _ => hΛ z⟩, EuclideanSpace.single 0 r₀, ⟨?_, ?_⟩, fun h0 => ?_⟩
  · rw [tangentialBump_apply, real_inner_self_eq_norm_sq]
    refine mul_nonneg χ.nonneg (sub_nonneg.2 ?_)
    have h1 := abs_real_inner_le_norm z v
    calc inner ℝ z v * inner ℝ z v = |inner ℝ z v| ^ 2 := by rw [sq_abs, sq]
      _ ≤ (‖z‖ * ‖v‖) ^ 2 := by gcongr
      _ = _ := by ring
  · rw [tangentialBump_apply, tangentialBump_apply, real_inner_comm u w]; ring
  · rw [tangentialBump_apply, real_inner_self_eq_norm_sq]; ring
  · simp [abs_of_pos hr₀]
  · simp [abs_of_pos hr₀, hr.le]
  · have h1 := tangentialBump_apply χ (EuclideanSpace.single 0 r₀) (EuclideanSpace.single 1 1)
      (EuclideanSpace.single 1 1)
    have h2 : χ (EuclideanSpace.single 0 r₀) = 1 :=
      χ.one_of_mem_closedBall (by simp [χ, abs_of_pos hr₀])
    rw [h0, h2] at h1
    have h3 : (0 : ℝ) = r₀ ^ 2 := by
      simpa [EuclideanSpace.inner_single_left, abs_of_pos hr₀] using h1
    exact (pow_pos hr₀ 2).ne h3

/-! ## Supplying the gauge: a radial conformal reference metric -/

/-- **Supplying the gauge.** For a radial conformal reference `n(‖z‖)² I`, the gauge map of
`exists_exact_outer_shell_semigeodesic_diffeo_3D` supplies `ψ` fixing `S_R` pointwise, and the
gauge hypothesis is discharged. That map is built from an assumed boundary-normal exponential map:
`hExp` and the near-identity bound `hDF` are hypotheses on `g`, besides those on `ψ^* g`. Despite
the name, `ψ` is not shown to be a diffeomorphism (see that theorem's docstring).

This version is NOT free of core hypotheses: that construction asks `g` to be positive definite on
the whole ball and uses the boundary-normal map down to radius `r₀ / 2`. -/
theorem exists_diffeo_conditional_rigidity_conformal_3D {n : ℝ → ℝ} {r₀ R c₁ θ : ℝ} {g : Form3D}
    {Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {Φ : E3 × ℝ → E3} {DΦ : E3 × ℝ → (E3 × ℝ) →L[ℝ] E3}
    {Φ_t Φ_tt : E3 → ℝ → E3} {DΦ_t : E3 × ℝ → (E3 × ℝ) →L[ℝ] E3}
    (hr₀ : 0 < r₀) (hrR : r₀ < R) (hc₁ : 0 < c₁) (hθ : 0 ≤ θ) (hθ1 : θ < 1)
    (hn : ContinuousOn n (Icc (r₀ / 2) R)) (hn0 : ∀ r ∈ Icc (r₀ / 2) R, 0 < n r)
    (hg_symm : ∀ z ∈ Metric.closedBall (0 : E3) R, ∀ u w : E3, g z u w = g z w u)
    (hg_lo : ∀ z ∈ Metric.closedBall (0 : E3) R, ∀ w : E3, c₁ * ‖w‖ ^ 2 ≤ g z w w)
    (hg_c : ContinuousOn g (Metric.closedBall 0 R))
    (hg_d : ∀ z ∈ Metric.closedBall (0 : E3) R, ∀ u w : E3,
      HasFDerivWithinAt (fun p => g p u w) (Dg z u w) (Metric.closedBall 0 R) z)
    (hExp : IsBoundaryNormalExpMap3D g Dg R (radialTravelTime n R (r₀ / 2)) Φ DΦ Φ_t Φ_tt DΦ_t)
    (hDF : ∀ z ∈ outerShell3D (r₀ / 2) R,
      ‖smoothRadialStepCutoff (r₀ / 2) r₀ ‖z‖ •
          (semigeodesicMapDeriv3D n R DΦ z - ContinuousLinearMap.id ℝ E3) +
        (smoothRadialStepCutoffDeriv (r₀ / 2) r₀ ‖z‖ •
          innerSL ℝ (‖z‖⁻¹ • z)).smulRight (semigeodesicMap3D n R Φ z - z)‖ ≤ θ) :
    ∃ (ψ ψInv : E3 → E3) (Dψ : E3 → E3 →L[ℝ] E3),
      (∀ z ∈ Metric.closedBall (0 : E3) R, HasFDerivWithinAt ψ (Dψ z) (Metric.closedBall 0 R) z) ∧
      (∀ x ∈ Metric.sphere (0 : E3) R, ψ x = x ∧ ψInv x = x) ∧
      ∀ (Dg₁ Dg₂ : E3 → E3 → E3 → E3 →L[ℝ] ℝ) (c₀ C M K α : ℝ) (k : ℕ), 0 < c₀ → 0 < C → 0 ≤ M →
        0 ≤ K → 3 / (2 * c₀) * M * R < 1 → 2 ≤ k → 0 < α → (k : ℝ) ≤ 2 * (k - 1) * α →
        HasShellExtension (conformalMetric n) (pullbackMetric ψ Dψ g) Dg₁ Dg₂ r₀ R c₀ C M K k →
        SameShellLensData (conformalMetric n) (pullbackMetric ψ Dψ g) Dg₁ Dg₂ r₀ R →
        LinearCollarHolderStability (conformalMetric n) Dg₁ r₀ R k α Set.univ →
        ∀ z ∈ outerShell3D r₀ R, ∀ u w : E3,
          g (ψ z) (Dψ z u) (Dψ z w) = conformalMetric n z u w := by
  obtain ⟨ψ, ψInv, Dψ, hψ, -, hfix, -, -, hrad⟩ :=
    exists_exact_outer_shell_semigeodesic_diffeo_3D hr₀ hrR hc₁ hθ hθ1 hn hn0 hg_symm hg_lo hg_c
      hg_d hExp hDF
  refine ⟨ψ, ψInv, Dψ, fun z hz => (hψ z hz).2, hfix, ?_⟩
  intro Dg₁ Dg₂ c₀ C M K α k hc₀ hC hM hK0 hconv hk hα hαk hext hlens hstab
  exact conditional_outer_shell_rigidity_pullback_3D hr₀ hrR hc₀ hC hM hK0 hconv hk hα hαk hext
    hrad hlens hstab

end MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
