/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D
public import MathlibExt.Analysis.Scattering.CurvedGrazingGeodesicExistencePicard3D
public import MathlibExt.Analysis.Scattering.OuterShellLocalToGlobalLayerPeeling3D

/-! # TODO -/

@[expose] public section

open MeasureTheory Set Filter Topology
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D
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
the endpoints. Nothing is asked about geodesics that enter the core `‖x‖ < r₀`. -/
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

end MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
