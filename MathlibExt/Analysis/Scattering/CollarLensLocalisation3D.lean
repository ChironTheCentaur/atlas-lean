/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.NonlinearLensInvariance3D
public import MathlibExt.Analysis.Scattering.GaugedLensAdmissible3D
public import MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Collar chords stay in the collar (nonlinear rigidity, rung L-B5, part a)

Along a unit geodesic `θ` write `f = ‖θ‖²` and `h = f' = 2⟪θ, θ'⟫`, so that
`h' = 2 (‖θ'‖² + ⟪θ, θ''⟫)`.

* `CollarMargin g Dg ρ R κ B`: quantitative strict convexity of the spheres `S_r`, `ρ ≤ r ≤ R`:
  `κ - B |⟪z, v⟫| ≤ ‖v‖² + ⟪z, a⟫` for unit `v` and the geodesic acceleration `a`.
  Along a unit geodesic of the shell it gives `h' ≥ 2κ - B |h|`.
* `CollarUpper g Dg ρ R A`: `‖v‖² + ⟪z, a⟫ ≤ A`, so `h' ≤ 2A`.

Two one-dimensional lemmas:

* `entry_slope`: if `h' ≤ 2A`, `f ≥ m` on `[a, b]` and `f a ≤ f b`, then
  `h a ≥ -√(4A (f a - m))` (a chord that dips at most to `m` enters at a shallow angle).
* `dip_bound`: if `h' ≥ 2κ - B|h|` on `[a, b]`, `h a ≥ -δ` and `Bδ ≤ κ`, then
  `f ≥ f a - δ² / (2κ)` on `[a, b]` (barrier `h ≥ -δ`, then `f - min(h, 0)² / (2κ)` is
  nondecreasing).

Geometric forms: `geodesicOn_entry_slope`, `geodesicOn_dip_bound`, and `collar_dip`: a unit
geodesic `θ` of the carried metric `G` (with a margin on `[ρ₁, R]`) that starts on `S_τ` with
the data of a unit `g₁`-chord `γ` of `[τ - c, R]` stays strictly outside `S_ρ₁` as long as it stays
in the shell, under the explicit depth condition `B δ ≤ κ`, `δ² < 2κ (τ² - ρ₁²)`,
`δ² = 4A (τ² - (τ - c)²)`.

Plan and review: `herglotz-d1/br-nl/lb5/STATEMENT_LB5.md`, `REVIEW_LB5_STATEMENT.md`.
No novelty is claimed: this is the localisation of lens data near a strictly convex foliation
(P. Stefanov, G. Uhlmann, A. Vasy, Ann. of Math. 194 (2021), arXiv:1702.03638).
-/

@[expose] public section

noncomputable section

open Set Filter Topology Asymptotics
open MathlibExt.Analysis.Scattering.NonlinearLayerStripping3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D
open MathlibExt.Analysis.Scattering.NonlinearBoundaryRigiditySkeleton3D
open MathlibExt.Analysis.Scattering.NonlinearLensInvariance3D
open MathlibExt.Analysis.Scattering.GaugedLensAdmissible3D
open MathlibExt.Analysis.Scattering.LensBoundaryDetermination3D
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D

namespace MathlibExt.Analysis.Scattering.CollarLensLocalisation3D

/-- Euclidean three-space. -/
local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-! ### One-dimensional lemmas -/

section OneDim

variable {f h h' : ℝ → ℝ} {a b : ℝ}

private lemma hasDerivAt_of_Icc (hf : ∀ t ∈ Icc a b, HasDerivWithinAt f (h t) (Icc a b) t)
    {t : ℝ} (ht : t ∈ Ioo a b) : HasDerivAt f (h t) t :=
  (hf t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

private lemma monotoneOn_Icc (hf : ∀ t ∈ Icc a b, HasDerivWithinAt f (h t) (Icc a b) t)
    (h0 : ∀ t ∈ Ioo a b, 0 ≤ h t) : MonotoneOn f (Icc a b) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := h) (convex_Icc a b)
    (fun t ht => (hf t ht).continuousWithinAt) (fun t ht => ?_) (fun t ht => ?_)
  · rw [interior_Icc] at ht
    exact (hasDerivAt_of_Icc hf ht).hasDerivWithinAt
  · rw [interior_Icc] at ht
    exact h0 t ht

/-- **Entry slope.** If `f'' ≤ 2A`, `f ≥ m` on `[a, b]` and `f a ≤ f b`, then
`f' a ≥ -√(4A (f a - m))`. -/
theorem entry_slope {A m : ℝ} (hab : a < b) (hA : 0 < A)
    (hf : ∀ t ∈ Icc a b, HasDerivWithinAt f (h t) (Icc a b) t)
    (hh : ∀ t ∈ Icc a b, HasDerivWithinAt h (h' t) (Icc a b) t)
    (hup : ∀ t ∈ Icc a b, h' t ≤ 2 * A) (hm : ∀ t ∈ Icc a b, m ≤ f t) (hend : f a ≤ f b) :
    -Real.sqrt (4 * A * (f a - m)) ≤ h a := by
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  -- the Taylor gap `q t = f a + h a (t - a) + A (t - a)² - f t` is nonnegative
  have hq' : ∀ t ∈ Icc a b, HasDerivWithinAt (fun s => h a + 2 * A * (s - a) - h s)
      (2 * A - h' t) (Icc a b) t := fun t ht => by
    have h1 := ((((hasDerivAt_id t).sub_const a).const_mul (2 * A)).const_add
      (h a)).hasDerivWithinAt (s := Icc a b)
    convert h1.sub (hh t ht) using 1
    · ext s; simp
    · simp
  have hmono1 := monotoneOn_Icc hq' fun t ht => by
    linarith [hup t (Ioo_subset_Icc_self ht)]
  have hq : ∀ t ∈ Icc a b, HasDerivWithinAt (fun s => f a + h a * (s - a) + A * (s - a) ^ 2 - f s)
      (h a + 2 * A * (t - a) - h t) (Icc a b) t := fun t ht => by
    have h1 := ((hasDerivAt_id t).sub_const a).const_mul (h a)
    have h2 := (((hasDerivAt_id t).sub_const a).pow 2).const_mul A
    have h3 := ((h1.const_add (f a)).add h2).hasDerivWithinAt (s := Icc a b)
    convert h3.sub (hf t ht) using 1
    · ext s; simp
    · simp only [id_eq, Nat.cast_ofNat]
      ring
  have hmono2 := monotoneOn_Icc hq fun t ht => by
    have := hmono1 ha (Ioo_subset_Icc_self ht) ht.1.le
    simp only [sub_self, mul_zero, add_zero] at this
    linarith
  have taylor : ∀ t ∈ Icc a b, f t ≤ f a + h a * (t - a) + A * (t - a) ^ 2 := fun t ht => by
    have := hmono2 ha ht ht.1
    simp only [sub_self, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow] at this
    linarith
  set s := -h a with hs
  rcases le_or_gt s 0 with hs0 | hs0
  · linarith [Real.sqrt_nonneg (4 * A * (f a - m))]
  have hsq : s ≤ Real.sqrt (4 * A * (f a - m)) := by
    rcases le_or_gt (a + s / (2 * A)) b with hle | hgt
    · have hpos := div_pos hs0 (by positivity : 0 < 2 * A)
      have ht : a + s / (2 * A) ∈ Icc a b := ⟨by linarith, hle⟩
      have h1 := taylor _ ht
      have h2 := hm _ ht
      have key : f a + h a * (a + s / (2 * A) - a) + A * (a + s / (2 * A) - a) ^ 2 =
          f a - s ^ 2 / (4 * A) := by
        rw [hs]; field_simp; ring
      rw [key] at h1
      have h3 : s ^ 2 ≤ 4 * A * (f a - m) := by
        have : s ^ 2 / (4 * A) ≤ f a - m := by linarith
        rwa [div_le_iff₀ (by positivity), mul_comm] at this
      exact Real.le_sqrt_of_sq_le h3
    · exfalso
      have hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
      have h1 := taylor b hb
      have hba : 0 < b - a := sub_pos.2 hab
      have hlt : A * (b - a) < s / 2 := by
        have : b - a < s / (2 * A) := by linarith
        rw [lt_div_iff₀ (by positivity)] at this
        linarith
      have : f b < f a := by
        have : h a * (b - a) + A * (b - a) ^ 2 = -(b - a) * (s - A * (b - a)) := by
          rw [hs]; ring
        have hpos : 0 < (b - a) * (s - A * (b - a)) := mul_pos hba (by linarith)
        linarith
      linarith
  linarith

/-- `x ↦ (min x 0)²` is differentiable with derivative `2 min x 0`. -/
lemma hasDerivAt_minSq (x : ℝ) : HasDerivAt (fun y : ℝ => (min y 0) ^ 2) (2 * min x 0) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hev : (fun y : ℝ => (min y 0) ^ 2) =ᶠ[𝓝 x] fun y => y ^ 2 :=
      (eventually_lt_nhds hx).mono fun y hy => by simp only [min_eq_left hy.le]
    rw [min_eq_left hx.le]
    simpa using (hasDerivAt_pow 2 x).congr_of_eventuallyEq hev
  · rw [hasDerivAt_iff_isLittleO]
    simp only [le_refl, min_eq_left, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      sub_zero, mul_zero, smul_zero]
    refine IsBigO.trans_isLittleO (g := fun y : ℝ => y ^ 2) ?_ (isLittleO_pow_id (by norm_num))
    refine IsBigO.of_bound 1 (Eventually.of_forall fun y => ?_)
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_pow]
    rcases le_total y 0 with hy | hy
    · rw [min_eq_left hy]
    · rw [min_eq_right hy, abs_zero]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]; positivity
  · have hev : (fun y : ℝ => (min y 0) ^ 2) =ᶠ[𝓝 x] fun _ => 0 :=
      (eventually_gt_nhds hx).mono fun y hy => by simp [min_eq_right hy.le]
    rw [min_eq_right hx.le, mul_zero]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev

/-- **Dip bound.** If `f'' ≥ 2κ - B |f'|` on `[a, b]`, `f' a ≥ -δ` and `Bδ ≤ κ`, then
`f' ≥ -δ` and `f ≥ f a - δ² / (2κ)` on `[a, b]`. -/
theorem dip_bound {κ B δ : ℝ} (hab : a ≤ b) (hκ : 0 < κ) (hB : 0 ≤ B) (hδ : 0 ≤ δ)
    (hBδ : B * δ ≤ κ)
    (hf : ∀ t ∈ Icc a b, HasDerivWithinAt f (h t) (Icc a b) t)
    (hh : ∀ t ∈ Icc a b, HasDerivWithinAt h (h' t) (Icc a b) t)
    (hlow : ∀ t ∈ Icc a b, 2 * κ - B * |h t| ≤ h' t) (ha : -δ ≤ h a) :
    (∀ t ∈ Icc a b, -δ ≤ h t) ∧ ∀ t ∈ Icc a b, f a - δ ^ 2 / (2 * κ) ≤ f t := by
  have hIci : ∀ x ∈ Ico a b, Icc a b ∈ 𝓝[Ici x] x := fun x hx =>
    mem_of_superset (Icc_mem_nhdsGE hx.2) (Icc_subset_Icc_left hx.1)
  have hbar : ∀ t ∈ Icc a b, -δ ≤ h t := by
    have key := image_le_of_deriv_right_lt_deriv_boundary' (f := fun t => -h t)
      (f' := fun t => -h' t) (a := a) (b := b) (B := fun _ => δ) (B' := fun _ => 0)
      (fun t ht => (hh t ht).continuousWithinAt.neg)
      (fun x hx => ((hh x (Ico_subset_Icc_self hx)).mono_of_mem_nhdsWithin (hIci x hx)).neg)
      (by linarith) continuousOn_const (fun x _ => hasDerivWithinAt_const _ _ _)
      (fun x hx hx' => by
        have hl := hlow x (Ico_subset_Icc_self hx)
        have : |h x| = δ := by rw [show h x = -δ by linarith, abs_neg, abs_of_nonneg hδ]
        rw [this] at hl
        linarith)
    intro t ht
    have := key ht
    linarith
  refine ⟨hbar, ?_⟩
  set Φ : ℝ → ℝ := fun t => f t - (min (h t) 0) ^ 2 / (2 * κ) with hΦ
  have hΦd : ∀ t ∈ Icc a b, HasDerivWithinAt Φ (h t - 2 * min (h t) 0 * h' t / (2 * κ))
      (Icc a b) t := fun t ht => by
    have h1 := ((hasDerivAt_minSq (h t)).comp_hasDerivWithinAt t (hh t ht)).div_const (2 * κ)
    exact (hf t ht).sub (by simpa [mul_assoc] using h1)
  have hmono := monotoneOn_Icc hΦd fun t ht => by
    have htI := Ioo_subset_Icc_self ht
    rcases le_or_gt 0 (h t) with h0 | h0
    · rw [min_eq_right h0]; simp [h0]
    · rw [min_eq_left h0.le]
      have habs : |h t| ≤ δ := by rw [abs_of_neg h0]; linarith [hbar t htI]
      have hl : κ ≤ h' t := by
        have := hlow t htI
        nlinarith [mul_le_mul_of_nonneg_left habs hB]
      have : h t * h' t ≤ h t * κ := mul_le_mul_of_nonpos_left hl h0.le
      rw [show 2 * h t * h' t / (2 * κ) = h t * h' t / κ by field_simp]
      rw [sub_nonneg, div_le_iff₀ hκ]
      linarith
  have haI : a ∈ Icc a b := ⟨le_rfl, hab⟩
  intro t ht
  have h1 := hmono haI ht ht.1
  simp only [hΦ] at h1
  have h2 : (min (h a) 0) ^ 2 ≤ δ ^ 2 := by
    have := min_le_right (h a) 0
    have : -δ ≤ min (h a) 0 := le_min ha (by linarith)
    nlinarith
  have h3 : (min (h a) 0) ^ 2 / (2 * κ) ≤ δ ^ 2 / (2 * κ) :=
    div_le_div_of_nonneg_right h2 (by positivity)
  have h4 : 0 ≤ (min (h t) 0) ^ 2 / (2 * κ) := by positivity
  linarith

end OneDim

/-! ### Geometric forms -/

/-- Quantitative strict convexity of the spheres `S_r`, `ρ ≤ r ≤ R`, for `(g, Dg)`. -/
def CollarMargin (g : Form3D) (Dg : DForm3D) (ρ R κ B : ℝ) : Prop :=
  ∀ z v a : 𝔼, ρ ≤ ‖z‖ → ‖z‖ ≤ R → g z v v = 1 → (∀ w, g z a w + koszulForm Dg z v w = 0) →
    κ - B * |inner ℝ z v| ≤ ‖v‖ ^ 2 + inner ℝ z a

/-- Upper bound `‖v‖² + ⟪z, a⟫ ≤ A` on `ρ ≤ ‖z‖ ≤ R` for unit `v`. -/
def CollarUpper (g : Form3D) (Dg : DForm3D) (ρ R A : ℝ) : Prop :=
  ∀ z v a : 𝔼, ρ ≤ ‖z‖ → ‖z‖ ≤ R → g z v v = 1 → (∀ w, g z a w + koszulForm Dg z v w = 0) →
    ‖v‖ ^ 2 + inner ℝ z a ≤ A

section Geometric

variable {g : Form3D} {Dg : DForm3D} {θ θ' θ'' : ℝ → 𝔼} {a b ρ R : ℝ}

lemma geodesicOn_hasDeriv_normSq (hθ : GeodesicOn g Dg θ θ' θ'' a b) {t : ℝ}
    (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun s => ‖θ s‖ ^ 2) (2 * inner ℝ (θ t) (θ' t)) (Icc a b) t :=
  (hθ.hasDeriv_γ t ht).norm_sq

lemma geodesicOn_hasDeriv_inner (hθ : GeodesicOn g Dg θ θ' θ'' a b) {t : ℝ}
    (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun s => 2 * inner ℝ (θ s) (θ' s))
      (2 * (inner ℝ (θ t) (θ'' t) + ‖θ' t‖ ^ 2)) (Icc a b) t := by
  have := ((hθ.hasDeriv_γ t ht).inner ℝ (hθ.hasDeriv_γ' t ht)).const_mul 2
  rwa [real_inner_self_eq_norm_sq] at this

/-- **Dip bound along a geodesic.** -/
theorem geodesicOn_dip_bound {κ B δ : ℝ} (hθ : GeodesicOn g Dg θ θ' θ'' a b) (hab : a ≤ b)
    (hshell : ∀ t ∈ Icc a b, ρ ≤ ‖θ t‖ ∧ ‖θ t‖ ≤ R) (hM : CollarMargin g Dg ρ R κ B)
    (hκ : 0 < κ) (hB : 0 ≤ B) (hδ : 0 ≤ δ) (hBδ : B * δ ≤ κ)
    (ha : -δ ≤ 2 * inner ℝ (θ a) (θ' a)) :
    ∀ t ∈ Icc a b, ‖θ a‖ ^ 2 - δ ^ 2 / (2 * κ) ≤ ‖θ t‖ ^ 2 := by
  refine (CollarLensLocalisation3D.dip_bound (f := fun s => ‖θ s‖ ^ 2) hab hκ hB hδ hBδ
    (fun t ht => geodesicOn_hasDeriv_normSq hθ ht) (fun t ht => geodesicOn_hasDeriv_inner hθ ht)
    (fun t ht => ?_)
    ha).2
  have hm := hM (θ t) (θ' t) (θ'' t) (hshell t ht).1 (hshell t ht).2 (hθ.unit t ht)
    (hθ.ode t ht)
  rw [abs_mul, abs_two]
  linarith

/-- **Entry slope along a geodesic.** -/
theorem geodesicOn_entry_slope {A : ℝ} (hθ : GeodesicOn g Dg θ θ' θ'' a b) (hab : a < b)
    (hA : 0 < A) (hρ : 0 ≤ ρ) (hshell : ∀ t ∈ Icc a b, ρ ≤ ‖θ t‖ ∧ ‖θ t‖ ≤ R)
    (hU : CollarUpper g Dg ρ R A) (hend : ‖θ a‖ ≤ ‖θ b‖) :
    -Real.sqrt (4 * A * (‖θ a‖ ^ 2 - ρ ^ 2)) ≤ 2 * inner ℝ (θ a) (θ' a) := by
  refine CollarLensLocalisation3D.entry_slope (f := fun s => ‖θ s‖ ^ 2) hab hA
    (fun t ht => geodesicOn_hasDeriv_normSq hθ ht) (fun t ht => geodesicOn_hasDeriv_inner hθ ht)
    (fun t ht => ?_)
    (fun t ht => ?_) ?_
  · have hu := hU (θ t) (θ' t) (θ'' t) (hshell t ht).1 (hshell t ht).2 (hθ.unit t ht)
      (hθ.ode t ht)
    linarith
  · have := (hshell t ht).1
    nlinarith
  · have := norm_nonneg (θ a)
    nlinarith

end Geometric

/-- The squared entry depth `δ² = 4A (τ² - (τ - c)²)` of a chord of `[τ - c, R]`. -/
def dipSq (A τ c : ℝ) : ℝ := 4 * A * (τ ^ 2 - (τ - c) ^ 2)

/-- **L-B5a: a collar chord's `G`-continuation stays outside `S_ρ₁`.** `γ` is a unit
`(g₁, Dg₁)`-geodesic of `[τ - c, R]` on `[a, b']` starting on `S_τ` (and returning outward), `θ`
is a unit `(G, DG)`-geodesic of the shell `[ρ₁, R]` on `[a, b]` with the same point and velocity
at `a`. With the margin of `G` on `[ρ₁, R]`, the upper bound of `g₁` on `[τ - c, R]` and the depth
condition `B √(dipSq) ≤ κ`, `dipSq < 2κ (τ² - ρ₁²)`, `θ` never reaches `S_ρ₁`. -/
theorem collar_dip {g₁ G : Form3D} {Dg₁ DG : DForm3D} {γ γ' γ'' θ θ' θ'' : ℝ → 𝔼}
    {a b b' ρ₁ τ c R κ B A : ℝ} (hγ : GeodesicOn g₁ Dg₁ γ γ' γ'' a b') (hab' : a < b')
    (hθ : GeodesicOn G DG θ θ' θ'' a b) (hab : a ≤ b)
    (hγs : ∀ t ∈ Icc a b', τ - c ≤ ‖γ t‖ ∧ ‖γ t‖ ≤ R)
    (hθs : ∀ t ∈ Icc a b, ρ₁ ≤ ‖θ t‖ ∧ ‖θ t‖ ≤ R)
    (hγa : ‖γ a‖ = τ) (hγb : τ ≤ ‖γ b'‖) (h0 : θ a = γ a) (h0' : θ' a = γ' a)
    (hM : CollarMargin G DG ρ₁ R κ B) (hU : CollarUpper g₁ Dg₁ (τ - c) R A)
    (hκ : 0 < κ) (hB : 0 ≤ B) (hA : 0 < A) (hc0 : 0 ≤ c) (hc : 0 ≤ τ - c)
    (hdepth : B * Real.sqrt (dipSq A τ c) ≤ κ) (hdepth' : dipSq A τ c < 2 * κ * (τ ^ 2 - ρ₁ ^ 2)) :
    ∀ t ∈ Icc a b, ρ₁ < ‖θ t‖ := by
  have hent := geodesicOn_entry_slope hγ hab' hA hc hγs hU (hγa ▸ hγb)
  rw [hγa] at hent
  have hds : 0 ≤ dipSq A τ c := by
    unfold dipSq
    have : (τ - c) ^ 2 ≤ τ ^ 2 := by nlinarith
    nlinarith
  have hdip := geodesicOn_dip_bound hθ hab hθs hM hκ hB (Real.sqrt_nonneg _) hdepth (by
    rw [h0, h0']; unfold dipSq; exact hent)
  intro t ht
  have h1 := hdip t ht
  rw [h0, hγa, Real.sq_sqrt hds] at h1
  have h2 : dipSq A τ c / (2 * κ) < τ ^ 2 - ρ₁ ^ 2 := by
    rw [div_lt_iff₀ (by positivity)]; linarith
  have h3 : ρ₁ ^ 2 < ‖θ t‖ ^ 2 := by linarith
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) h3

/-! ### Part b: assembly -/

/-- Strict convexity of the sphere through `p` at `p` for `(g, Dg)` (the body of #1734's
`ConvexAt`, restated here with its body exposed). -/
def SphereConvexAt (g : Form3D) (Dg : DForm3D) (p : 𝔼) : Prop :=
  ∀ v a : 𝔼, inner ℝ p v = 0 → g p v v = 1 →
    (∀ w, g p a w + koszulForm Dg p v w = 0) → 0 < ‖v‖ ^ 2 + inner ℝ p a

section Transversal

variable {g : Form3D} {Dg : DForm3D} {θ θ' θ'' : ℝ → 𝔼} {a b R : ℝ}

theorem geodesicOn_mono (hθ : GeodesicOn g Dg θ θ' θ'' a b) {a' b' : ℝ} (ha : a ≤ a')
    (hb : b' ≤ b) : GeodesicOn g Dg θ θ' θ'' a' b' := by
  have hs : Icc a' b' ⊆ Icc a b := Icc_subset_Icc ha hb
  exact ⟨fun t ht => (hθ.hasDeriv_γ t (hs ht)).mono hs,
    fun t ht => (hθ.hasDeriv_γ' t (hs ht)).mono hs, fun t ht => hθ.ode t (hs ht),
    fun t ht => hθ.unit t (hs ht)⟩

/-- A unit geodesic of the closed ball that starts on a strictly convex `S_R` points strictly
inward. -/
theorem geodesicOn_start_inward (hθ : GeodesicOn g Dg θ θ' θ'' a b) (hab : a < b)
    (hball : ∀ t ∈ Icc a b, ‖θ t‖ ≤ R) (hp : ‖θ a‖ = R) (hconv : SphereConvexAt g Dg (θ a)) :
    inner ℝ (θ' a) (θ a) < 0 := by
  have hmem : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hle : ∀ t ∈ Icc a b, ‖θ t‖ ^ 2 ≤ R ^ 2 := fun t ht => by
    have := hball t ht; have := norm_nonneg (θ t); nlinarith
  have hnonpos : inner ℝ (θ' a) (θ a) ≤ 0 := by
    have hmax : IsLocalMaxOn (fun s => ‖θ s‖ ^ 2) (Icc a b) a :=
      Filter.eventually_of_mem self_mem_nhdsWithin fun t ht => by simpa [hp] using hle t ht
    have hcone : (b - a) ∈ posTangentConeAt (Icc a b) a :=
      sub_mem_posTangentConeAt_of_segment_subset ((convex_Icc _ _).segment_subset hmem
        ⟨hab.le, le_rfl⟩)
    have := hmax.hasFDerivWithinAt_nonpos (geodesicOn_hasDeriv_normSq hθ hmem).hasFDerivWithinAt
      hcone
    simp at this
    rw [real_inner_comm]
    nlinarith
  rcases hnonpos.lt_or_eq with hlt | h0
  · exact hlt
  exfalso
  have hD : 0 < 2 * (inner ℝ (θ a) (θ'' a) + ‖θ' a‖ ^ 2) := by
    have := hconv (θ' a) (θ'' a) (by rw [real_inner_comm]; exact h0) (hθ.unit a hmem)
      (hθ.ode a hmem)
    linarith
  obtain ⟨t, ht, hgt⟩ := exists_gt_of_hasDerivWithinAt_left hab hD
    (geodesicOn_hasDeriv_inner hθ hmem)
  have hval : 2 * inner ℝ (θ a) (θ' a) = 0 := by rw [real_inner_comm, h0, mul_zero]
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc le_rfl ht.2
  have hinc : ‖θ a‖ ^ 2 < ‖θ t‖ ^ 2 := by
    have hcont : ContinuousOn (fun s => ‖θ s‖ ^ 2) (Icc a t) := fun s hs =>
      ((geodesicOn_hasDeriv_normSq hθ (hsub hs)).continuousWithinAt).mono hsub
    have hder : ∀ ξ ∈ Ioo a t, HasDerivAt (fun s => ‖θ s‖ ^ 2) (2 * inner ℝ (θ ξ) (θ' ξ)) ξ :=
      fun ξ hξ => (geodesicOn_hasDeriv_normSq hθ (hsub (Ioo_subset_Icc_self hξ))).hasDerivAt
        (Icc_mem_nhds (by linarith [hξ.1]) (by linarith [hξ.2, ht.2]))
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope _ _ ht.1 hcont hder
    have h := hgt ξ ⟨hξ.1, hξ.2.le⟩
    beta_reduce at h
    rw [hval] at h
    rw [hslope] at h
    have := (div_pos_iff_of_pos_right (sub_pos.2 ht.1)).1 h
    linarith
  have := hle t ⟨ht.1.le, ht.2⟩
  rw [hp] at hinc
  linarith

/-- A unit geodesic of the closed ball that ends on a strictly convex `S_R` points strictly
outward. -/
theorem geodesicOn_end_outward (hθ : GeodesicOn g Dg θ θ' θ'' a b) (hab : a < b)
    (hball : ∀ t ∈ Icc a b, ‖θ t‖ ≤ R) (hp : ‖θ b‖ = R) (hconv : SphereConvexAt g Dg (θ b)) :
    0 < inner ℝ (θ' b) (θ b) := by
  have hmem : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have hle : ∀ t ∈ Icc a b, ‖θ t‖ ^ 2 ≤ R ^ 2 := fun t ht => by
    have := hball t ht; have := norm_nonneg (θ t); nlinarith
  have hnonneg : 0 ≤ inner ℝ (θ' b) (θ b) := by
    have hmax : IsLocalMaxOn (fun s => ‖θ s‖ ^ 2) (Icc a b) b :=
      Filter.eventually_of_mem self_mem_nhdsWithin fun t ht => by simpa [hp] using hle t ht
    have hcone : (a - b) ∈ posTangentConeAt (Icc a b) b :=
      sub_mem_posTangentConeAt_of_segment_subset ((convex_Icc _ _).segment_subset hmem
        ⟨le_rfl, hab.le⟩)
    have := hmax.hasFDerivWithinAt_nonpos (geodesicOn_hasDeriv_normSq hθ hmem).hasFDerivWithinAt
      hcone
    simp at this
    rw [real_inner_comm]
    nlinarith
  rcases hnonneg.lt_or_eq with hlt | h0
  · exact hlt
  exfalso
  have hD : 0 < 2 * (inner ℝ (θ b) (θ'' b) + ‖θ' b‖ ^ 2) := by
    have := hconv (θ' b) (θ'' b) (by rw [real_inner_comm]; exact h0.symm) (hθ.unit b hmem)
      (hθ.ode b hmem)
    linarith
  obtain ⟨t, ht, hlt⟩ := exists_lt_of_hasDerivWithinAt_right hab hD
    (geodesicOn_hasDeriv_inner hθ hmem)
  have hval : 2 * inner ℝ (θ b) (θ' b) = 0 := by rw [real_inner_comm, ← h0, mul_zero]
  have hsub : Icc t b ⊆ Icc a b := Icc_subset_Icc ht.1 le_rfl
  have hdec : ‖θ b‖ ^ 2 < ‖θ t‖ ^ 2 := by
    have hcont : ContinuousOn (fun s => ‖θ s‖ ^ 2) (Icc t b) := fun s hs =>
      ((geodesicOn_hasDeriv_normSq hθ (hsub hs)).continuousWithinAt).mono hsub
    have hder : ∀ ξ ∈ Ioo t b, HasDerivAt (fun s => ‖θ s‖ ^ 2) (2 * inner ℝ (θ ξ) (θ' ξ)) ξ :=
      fun ξ hξ => (geodesicOn_hasDeriv_normSq hθ (hsub (Ioo_subset_Icc_self hξ))).hasDerivAt
        (Icc_mem_nhds (by linarith [hξ.1, ht.1]) (by linarith [hξ.2]))
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope _ _ ht.2 hcont hder
    have h := hlt ξ ⟨hξ.1.le, hξ.2⟩
    beta_reduce at h hslope
    rw [hval, hslope, div_lt_iff₀ (sub_pos.2 ht.2), zero_mul] at h
    linarith
  have := hle t ⟨ht.1, ht.2.le⟩
  rw [hp] at hdec
  linarith

/-- No interior touching: a unit geodesic of the closed ball meets a strictly convex `S_R` only
at the ends of its interval. -/
theorem geodesicOn_no_interior_touch (hθ : GeodesicOn g Dg θ θ' θ'' a b)
    (hball : ∀ t ∈ Icc a b, ‖θ t‖ ≤ R) {t : ℝ} (ht : t ∈ Ioo a b) (hp : ‖θ t‖ = R)
    (hconv : SphereConvexAt g Dg (θ t)) : False := by
  have h1 := geodesicOn_start_inward (geodesicOn_mono hθ ht.1.le le_rfl) ht.2
    (fun s hs => hball s ⟨by linarith [hs.1, ht.1], hs.2⟩) hp hconv
  have h2 := geodesicOn_end_outward (geodesicOn_mono hθ le_rfl ht.2.le) ht.1
    (fun s hs => hball s ⟨hs.1, by linarith [hs.2, ht.2]⟩) hp hconv
  linarith

end Transversal

/-! ### The named ODE inputs -/

/-- **(U) Uniqueness.** Two unit geodesics on `[a, b]` in `S` with the same point and velocity at
`a` agree on `[a, b]`, with their velocities (Picard–Lindelöf). -/
def GeodesicUniqueIn (g : Form3D) (Dg : DForm3D) (S : Set 𝔼) : Prop :=
  ∀ (θ₁ θ₁' θ₁'' θ₂ θ₂' θ₂'' : ℝ → 𝔼) (a b : ℝ), GeodesicOn g Dg θ₁ θ₁' θ₁'' a b →
    GeodesicOn g Dg θ₂ θ₂' θ₂'' a b → (∀ t ∈ Icc a b, θ₁ t ∈ S ∧ θ₂ t ∈ S) →
    θ₁ a = θ₂ a → θ₁' a = θ₂' a → ∀ t ∈ Icc a b, θ₁ t = θ₂ t ∧ θ₁' t = θ₂' t

/-- **(E) Continuation in the shell.** From `p ∈ S_R` with a unit, strictly inward `v`, a unit
geodesic runs in the shell `[ρ, R]` on `[s₀, b]`, `b ≤ s₀ + L`, and either lasts the whole time `L`
or ends on `S_ρ` or on `S_R`. -/
def GeodesicContinues (G : Form3D) (DG : DForm3D) (ρ R : ℝ) : Prop :=
  ∀ (p v : 𝔼) (s₀ L : ℝ), ‖p‖ = R → G p v v = 1 → inner ℝ v p < 0 → 0 < L →
    ∃ (θ θ' θ'' : ℝ → 𝔼) (b : ℝ), s₀ < b ∧ b ≤ s₀ + L ∧ GeodesicOn G DG θ θ' θ'' s₀ b ∧
      θ s₀ = p ∧ θ' s₀ = v ∧ (∀ t ∈ Icc s₀ b, ρ ≤ ‖θ t‖ ∧ ‖θ t‖ ≤ R) ∧
      (b = s₀ + L ∨ ‖θ b‖ = ρ ∨ ‖θ b‖ = R)

/-- **(P) Push-forward by `Ψ` on the shell.** `Ψ ∘ θ` is a unit `g₂`-geodesic of the closed ball,
with velocity `DΨ θ'`, for every unit `G`-geodesic `θ` of the shell `[ρ, R]`. -/
def PushesGeodesics (Ψ : 𝔼 → 𝔼) (G : Form3D) (DG : DForm3D) (g₂ : Form3D) (Dg₂ : DForm3D)
    (ρ R : ℝ) : Prop :=
  ∀ (θ θ' θ'' : ℝ → 𝔼) (a b : ℝ), GeodesicOn G DG θ θ' θ'' a b →
    (∀ t ∈ Icc a b, ρ ≤ ‖θ t‖ ∧ ‖θ t‖ ≤ R) →
    ∃ ζ'' : ℝ → 𝔼, GeodesicOn g₂ Dg₂ (fun t => Ψ (θ t)) (fun t => fderiv ℝ Ψ (θ t) (θ' t)) ζ''
      a b ∧ ∀ t ∈ Icc a b, ‖Ψ (θ t)‖ ≤ R

section Uniqueness

/-- **(U) from collar bounds.** Under `CollarMetricBounds` on `[r₀, R]` (`c₀`-coercive, `Dg` true
and `M`-bounded) and a `K`-Lipschitz `Dg`, unit geodesics in the shell are unique
(`ShellGeodesicOn.unique`). -/
theorem geodesicUniqueIn_shell {g : Form3D} {Dg : DForm3D} {r₀ R c₀ C M K : ℝ} (hR : 0 < R)
    (hc₀ : 0 < c₀) (hM : 0 ≤ M) (hK0 : 0 ≤ K) (hg : CollarMetricBounds g Dg r₀ R c₀ C M)
    (hK : DerivLipschitz Dg R K) : GeodesicUniqueIn g Dg (outerShell3D r₀ R) := by
  intro θ₁ θ₁' θ₁'' θ₂ θ₂' θ₂'' a b h₁ h₂ hS h0 h1 t ht
  have hab : a ≤ b := ht.1.trans ht.2
  exact OuterShellBoundaryRigidityConditional3D.ShellGeodesicOn.unique hR hc₀ hM hK0 hg hK
    ⟨fun t ht => (hS t ht).1, h₁.hasDeriv_γ, h₁.hasDeriv_γ', h₁.ode, h₁.unit⟩
    ⟨fun t ht => (hS t ht).2, h₂.hasDeriv_γ, h₂.hasDeriv_γ', h₂.ode, h₂.unit⟩
    ⟨le_rfl, hab⟩ h0 h1 ht

/-- The closed ball is the shell `[0, R]`. -/
theorem outerShell3D_zero (R : ℝ) : outerShell3D 0 R = Metric.closedBall (0 : 𝔼) R := by
  ext z; simp [outerShell3D]

end Uniqueness

section PointwiseFlow

open CurvedGrazingGeodesicExistencePicard3D Metric

variable {g : Form3D} {Dg : DForm3D}

/-! Pointwise versions of the closed-ball lemmas of `CurvedGrazingGeodesicExistencePicard3D`:
only the true derivative at the point is used, so the metric need only be defined near the
shell. -/

theorem dg_add_right_at {x : 𝔼} (hd : ∀ a b : 𝔼, HasFDerivAt (fun y => g y a b) (Dg x a b) x)
    (a b c : 𝔼) : Dg x a (b + c) = Dg x a b + Dg x a c :=
  (hd a (b + c)).unique (((hd a b).add (hd a c)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y => by simp))

theorem dg_smul_right_at {x : 𝔼} (hd : ∀ a b : 𝔼, HasFDerivAt (fun y => g y a b) (Dg x a b) x)
    (a b : 𝔼) (s : ℝ) : Dg x a (s • b) = s • Dg x a b :=
  (hd a (s • b)).unique (((hd a b).const_mul s).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y => by simp))

theorem dg_add_left_at {x : 𝔼} (hd : ∀ a b : 𝔼, HasFDerivAt (fun y => g y a b) (Dg x a b) x)
    (a a' b : 𝔼) : Dg x (a + a') b = Dg x a b + Dg x a' b :=
  (hd (a + a') b).unique (((hd a b).add (hd a' b)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y => by simp))

theorem dg_sub_left_at {x : 𝔼} (hd : ∀ a b : 𝔼, HasFDerivAt (fun y => g y a b) (Dg x a b) x)
    (a a' b : 𝔼) : Dg x (a - a') b = Dg x a b - Dg x a' b := by
  rw [eq_sub_iff_add_eq, ← dg_add_left_at hd, sub_add_cancel]

theorem dg_sub_right_at {x : 𝔼} (hd : ∀ a b : 𝔼, HasFDerivAt (fun y => g y a b) (Dg x a b) x)
    (a b b' : 𝔼) : Dg x a (b - b') = Dg x a b - Dg x a b' := by
  rw [eq_sub_iff_add_eq, ← dg_add_right_at hd, sub_add_cancel]

theorem isLinearMap_koszulForm_at {x : 𝔼}
    (hd : ∀ a b : 𝔼, HasFDerivAt (fun y => g y a b) (Dg x a b) x) (v : 𝔼) :
    IsLinearMap ℝ (koszulForm Dg x v) := by
  refine ⟨fun w w' => ?_, fun s w => ?_⟩
  · simp only [koszulForm, dg_add_right_at hd, add_apply, map_add]; ring
  · simp only [koszulForm, dg_smul_right_at hd, smul_apply, map_smul,
      smul_eq_mul]; ring

theorem christoffel_spec_at {c₀ : ℝ} {x : 𝔼}
    (hd : ∀ a b : 𝔼, HasFDerivAt (fun y => g y a b) (Dg x a b) x) (hc₀ : 0 < c₀)
    (hco : ∀ w, c₀ * ‖w‖ ^ 2 ≤ g x w w) (v w : 𝔼) :
    g x (christoffel g Dg x v) w + koszulForm Dg x v w = 0 := by
  rw [christoffel, solveLM_spec (isCoercive_of_lower hc₀ hco), neg_apply,
    koszulCLM_apply (isLinearMap_koszulForm_at hd v)]
  ring

theorem norm_christoffel_le_at {K : Set 𝔼} {c₀ M : ℝ} {x : 𝔼}
    (hd : ∀ a b : 𝔼, HasFDerivAt (fun y => g y a b) (Dg x a b) x) (hc₀ : 0 < c₀) (hM0 : 0 ≤ M)
    (hM : ∀ x ∈ K, ∀ u v w : 𝔼, |Dg x u v w| ≤ M * ‖u‖ * ‖v‖ * ‖w‖) (hxK : x ∈ K)
    (hco : ∀ w, c₀ * ‖w‖ ^ 2 ≤ g x w w) (v : 𝔼) :
    ‖christoffel g Dg x v‖ ≤ (3 / 2) * M * ‖v‖ ^ 2 / c₀ := by
  have hlin := isLinearMap_koszulForm_at hd v
  refine (norm_le_of_coercive_solution hc₀ hco (ℓ := -koszulCLM Dg x v)
    (fun w => solveLM_spec (isCoercive_of_lower hc₀ hco) _ w)).trans ?_
  gcongr
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  rw [neg_apply, norm_neg, koszulCLM_apply hlin, Real.norm_eq_abs]
  exact abs_koszulForm_le hM hxK v w

theorem dist_christoffel_le_at {K : Set 𝔼} {c₀ : ℝ}
    (hg_d : ∀ x ∈ K, ∀ a b : 𝔼, HasFDerivAt (fun y => g y a b) (Dg x a b) x) (hc₀ : 0 < c₀)
    (hco : ∀ x ∈ K, ∀ w, c₀ * ‖w‖ ^ 2 ≤ g x w w)
    {Lg M L V : ℝ} (hLg : 0 ≤ Lg) (hM0 : 0 ≤ M) (hLn : 0 ≤ L)
    (hg_lip : ∀ x ∈ K, ∀ y ∈ K, ‖g x - g y‖ ≤ Lg * ‖x - y‖)
    (hM : ∀ x ∈ K, ∀ u v w : 𝔼, |Dg x u v w| ≤ M * ‖u‖ * ‖v‖ * ‖w‖)
    (hL : ∀ x ∈ K, ∀ y ∈ K, ∀ u v w : 𝔼,
      |Dg x u v w - Dg y u v w| ≤ L * ‖x - y‖ * ‖u‖ * ‖v‖ * ‖w‖)
    {p q : 𝔼 × 𝔼} (hp : p ∈ K ×ˢ closedBall (0 : 𝔼) V) (hq : q ∈ K ×ˢ closedBall (0 : 𝔼) V) :
    dist (christoffel g Dg p.1 p.2) (christoffel g Dg q.1 q.2) ≤
      ((3 / 2 * L * V ^ 2 + 3 * M * V) + Lg * ((3 / 2) * M * V ^ 2 / c₀)) / c₀ * dist p q := by
  have hsl : ∀ x ∈ K, ∀ a a' b : 𝔼, Dg x (a - a') b = Dg x a b - Dg x a' b :=
    fun x hx => dg_sub_left_at (hg_d x hx)
  have hsr : ∀ x ∈ K, ∀ a b b' : 𝔼, Dg x a (b - b') = Dg x a b - Dg x a b' :=
    fun x hx => dg_sub_right_at (hg_d x hx)
  have hV : 0 ≤ V := (norm_nonneg _).trans (mem_closedBall_zero_iff.1 hp.2)
  refine dist_solution_le (B := fun p : 𝔼 × 𝔼 => g p.1)
    (ℓ := fun p : 𝔼 × 𝔼 => -koszulCLM Dg p.1 p.2)
    (u := fun p : 𝔼 × 𝔼 => christoffel g Dg p.1 p.2) (S := K ×ˢ closedBall (0 : 𝔼) V)
    hc₀ (fun p hp => hco p.1 hp.1)
    (fun p hp w => solveLM_spec (isCoercive_of_lower hc₀ (hco p.1 hp.1)) _ w)
    (fun p hp q hq => ?_) (fun p hp q hq => ?_) (fun p hp => ?_) hp hq
  · exact (hg_lip _ hp.1 _ hq.1).trans (mul_le_mul_of_nonneg_left
      (by rw [← dist_eq_norm]; exact (Prod.dist_eq (x := p) (y := q) ▸ le_max_left _ _)) hLg)
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
    rw [sub_apply, neg_apply,
      neg_apply, koszulCLM_apply (isLinearMap_koszulForm_at (hg_d _ hp.1) _),
      koszulCLM_apply (isLinearMap_koszulForm_at (hg_d _ hq.1) _), Real.norm_eq_abs,
      show -koszulForm Dg p.1 p.2 w - -koszulForm Dg q.1 q.2 w =
        -(koszulForm Dg p.1 p.2 w - koszulForm Dg q.1 q.2 w) by ring, abs_neg]
    refine (abs_koszulForm_sub_le hsl hsr hM hL hM0 hLn hp.1 hq.1
      (mem_closedBall_zero_iff.1 hp.2) (mem_closedBall_zero_iff.1 hq.2) w).trans ?_
    have h1 : ‖p.1 - q.1‖ ≤ dist p q := by
      rw [← dist_eq_norm]; exact (Prod.dist_eq (x := p) (y := q) ▸ le_max_left _ _)
    have h2 : ‖p.2 - q.2‖ ≤ dist p q := by
      rw [← dist_eq_norm]; exact (Prod.dist_eq (x := p) (y := q) ▸ le_max_right _ _)
    have hw := norm_nonneg w
    have : (3 / 2) * L * V ^ 2 * ‖p.1 - q.1‖ + 3 * M * V * ‖p.2 - q.2‖ ≤
        (3 / 2 * L * V ^ 2 + 3 * M * V) * dist p q := by
      have a1 : 0 ≤ (3 / 2) * L * V ^ 2 := by positivity
      have a2 : 0 ≤ 3 * M * V := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h1 a1, mul_le_mul_of_nonneg_left h2 a2]
    exact mul_le_mul_of_nonneg_right this hw
  · refine (norm_christoffel_le_at (hg_d _ hp.1) hc₀ hM0 hM hp.1 (hco p.1 hp.1) p.2).trans ?_
    have := mem_closedBall_zero_iff.1 hp.2
    gcongr


theorem hasDerivWithinAt_speed_at {s : Set ℝ} {γ γ' u u' : ℝ → 𝔼} {t : ℝ} {Ω : Set 𝔼}
    (ht : t ∈ s) (hg_c : ContinuousOn g Ω)
    (hg_d : ∀ x ∈ Ω, ∀ a b : 𝔼, HasFDerivAt (fun y => g y a b) (Dg x a b) x)
    (hmaps : MapsTo γ s Ω)
    (hγ : HasDerivWithinAt γ (γ' t) s t) (hu : HasDerivWithinAt u (u' t) s t) :
    HasDerivWithinAt (fun r => g (γ r) (u r) (u r))
      (Dg (γ t) (u t) (u t) (γ' t) + g (γ t) (u' t) (u t) + g (γ t) (u t) (u' t)) s t := by
  have h1 : HasDerivWithinAt (fun r => g (γ r) (u t) (u t))
      (Dg (γ t) (u t) (u t) (γ' t)) s t :=
    (hg_d (γ t) (hmaps ht) (u t) (u t)).comp_hasDerivWithinAt t hγ
  have hg_cont : ContinuousWithinAt (fun r => g (γ r)) s t :=
    (hg_c (γ t) (hmaps ht)).comp hγ.continuousWithinAt hmaps
  have hu_cont : ContinuousWithinAt u s t := hu.continuousWithinAt
  have hsub : 𝓝[s \ {t}] t ≤ 𝓝[s] t := nhdsWithin_mono t Set.sdiff_subset
  have hsl := hasDerivWithinAt_iff_tendsto_slope.1 hu
  have h2 : Tendsto (fun r => (r - t)⁻¹ * g (γ r) (u r - u t) (u t))
      (𝓝[s \ {t}] t) (𝓝 (g (γ t) (u' t) (u t))) := by
    have hgu : Tendsto (fun r => g (γ r) (slope u t r) (u t))
        (𝓝[s \ {t}] t) (𝓝 (g (γ t) (u' t) (u t))) := by
      have h1_t : Tendsto (fun r => g (γ r) (slope u t r))
          (𝓝[s \ {t}] t) (𝓝 (g (γ t) (u' t))) :=
        ((isBoundedBilinearMap_apply (𝕜 := ℝ) (F := 𝔼 →L[ℝ] ℝ)).continuous.tendsto _).comp
          ((hg_cont.tendsto.mono_left hsub).prodMk_nhds hsl)
      exact ((isBoundedBilinearMap_apply (𝕜 := ℝ) (F := ℝ)).continuous.tendsto _).comp
        (h1_t.prodMk_nhds tendsto_const_nhds)
    refine hgu.congr fun r => ?_
    simp [slope_def_module, map_smul, smul_eq_mul]
  have h3 : Tendsto (fun r => (r - t)⁻¹ * g (γ r) (u r) (u r - u t))
      (𝓝[s \ {t}] t) (𝓝 (g (γ t) (u t) (u' t))) := by
    have hgw : Tendsto (fun r => g (γ r) (u r) (slope u t r))
        (𝓝[s \ {t}] t) (𝓝 (g (γ t) (u t) (u' t))) := by
      have h1_t : Tendsto (fun r => g (γ r) (u r)) (𝓝[s \ {t}] t) (𝓝 (g (γ t) (u t))) :=
        ((isBoundedBilinearMap_apply (𝕜 := ℝ) (F := 𝔼 →L[ℝ] ℝ)).continuous.tendsto _).comp
          ((hg_cont.tendsto.mono_left hsub).prodMk_nhds (hu_cont.tendsto.mono_left hsub))
      exact ((isBoundedBilinearMap_apply (𝕜 := ℝ) (F := ℝ)).continuous.tendsto _).comp
        (h1_t.prodMk_nhds hsl)
    refine hgw.congr fun r => ?_
    simp [slope_def_module, map_smul, smul_eq_mul]
  rw [hasDerivWithinAt_iff_tendsto_slope]
  refine (((hasDerivWithinAt_iff_tendsto_slope.1 h1).add h2).add h3).congr fun r => ?_
  simp only [slope_def_field, map_sub, sub_apply]; ring

end PointwiseFlow

section Continuation

open CurvedGrazingGeodesicExistencePicard3D Metric

/-- **(E) from shell bounds (Picard–Lindelöf).** For a metric `G` that is symmetric, continuous
and has its true derivative field at the points of the shell `[ρ, R]` (nothing is asked inside
`ρ`), `c₀`-coercive there, with `DG` bounded and `G`, `DG` Lipschitz there, a unit inward vector
at `p ∈ S_R` launches a unit geodesic that stays in the shell until time `L` or until it first
meets `S_ρ` or `S_R` again. -/
theorem geodesicContinues_of_bounds {G : Form3D} {DG : DForm3D} {ρ R c₀ M Lg L : ℝ}
    (hR : 0 < R) (hρR : ρ < R) (hc₀ : 0 < c₀) (hM0 : 0 ≤ M) (hLg : 0 ≤ Lg) (hL0 : 0 ≤ L)
    (hg_symm : ∀ x ∈ outerShell3D ρ R, ∀ u w : 𝔼, G x u w = G x w u)
    (hg_c : ContinuousOn G (outerShell3D ρ R))
    (hg_d : ∀ x ∈ outerShell3D ρ R, ∀ a b : 𝔼, HasFDerivAt (fun y => G y a b) (DG x a b) x)
    (hg_lo : ∀ x ∈ outerShell3D ρ R, ∀ w : 𝔼, c₀ * ‖w‖ ^ 2 ≤ G x w w)
    (hDg_bd : ∀ x ∈ outerShell3D ρ R, ∀ u v w : 𝔼, |DG x u v w| ≤ M * ‖u‖ * ‖v‖ * ‖w‖)
    (hg_lip : ∀ x ∈ outerShell3D ρ R, ∀ y ∈ outerShell3D ρ R, ‖G x - G y‖ ≤ Lg * ‖x - y‖)
    (hDg_lip : ∀ x ∈ outerShell3D ρ R, ∀ y ∈ outerShell3D ρ R, ∀ u v w : 𝔼,
      |DG x u v w - DG y u v w| ≤ L * ‖x - y‖ * ‖u‖ * ‖v‖ * ‖w‖) :
    GeodesicContinues G DG ρ R := by
  intro p v s₀ T hp hu hin hT
  set K := outerShell3D ρ R with hKdef
  set Γ := christoffel G DG with hΓdef
  have hΓ : ∀ x ∈ K, ∀ v w : 𝔼, G x (Γ x v) w + koszulForm DG x v w = 0 := fun x hx v w =>
    christoffel_spec_at (hg_d x hx) hc₀ (hg_lo x hx) v w
  have hΓ_bd : ∀ x ∈ K, ∀ v : 𝔼, ‖Γ x v‖ ≤ (3 / 2) * M * ‖v‖ ^ 2 / c₀ := fun x hx v =>
    norm_christoffel_le_at (hg_d x hx) hc₀ hM0 hDg_bd hx (hg_lo x hx) v
  set V := Real.sqrt (2 / c₀) with hVdef
  have hV0 : 0 ≤ V := Real.sqrt_nonneg _
  have hV2 : V ^ 2 = 2 / c₀ := Real.sq_sqrt (by positivity)
  have hspeed : ∀ {x u : 𝔼}, x ∈ K → G x u u = 1 → ‖u‖ < V := by
    intro x u hx h1
    have h2 := hg_lo x hx u
    rw [h1] at h2
    have : ‖u‖ ^ 2 < V ^ 2 := by
      rw [hV2, lt_div_iff₀ hc₀]; nlinarith
    exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hV0 two_ne_zero).1 this
  set S : Set (𝔼 × 𝔼) := K ×ˢ closedBall (0 : 𝔼) V with hSdef
  have hSc : IsClosed S := by
    refine IsClosed.prod ?_ isClosed_closedBall
    exact (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  set F : 𝔼 × 𝔼 → 𝔼 × 𝔼 := fun q => (q.2, Γ q.1 q.2) with hFdef
  set LΓ := ((3 / 2 * L * V ^ 2 + 3 * M * V) + Lg * ((3 / 2) * M * V ^ 2 / c₀)) / c₀
  have hΓl : ∀ q ∈ S, ∀ q' ∈ S, dist (Γ q.1 q.2) (Γ q'.1 q'.2) ≤ LΓ * dist q q' :=
    fun q hq q' hq' => dist_christoffel_le_at hg_d hc₀ hg_lo hLg hM0 hL0 hg_lip hDg_bd hDg_lip
      hq hq'
  have hFl : LipschitzOnWith (Real.toNNReal (max 1 LΓ)) F S := by
    refine LipschitzOnWith.of_dist_le_mul fun q hq q' hq' => ?_
    rw [Real.coe_toNNReal _ (le_max_of_le_left zero_le_one), Prod.dist_eq]
    refine max_le ?_ ?_
    · exact (Prod.dist_eq (x := q) (y := q') ▸ le_max_right _ _ : dist q.2 q'.2 ≤ dist q q').trans
        (le_mul_of_one_le_left dist_nonneg (le_max_left _ _))
    · exact (hΓl q hq q' hq').trans (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)
  have hFb : ∀ q ∈ S, ‖F q‖ ≤ max V ((3 / 2) * M * V ^ 2 / c₀) := by
    intro q hq
    have hv := mem_closedBall_zero_iff.1 hq.2
    refine (norm_prod_le_iff.2 ⟨hv.trans (le_max_left _ _), ?_⟩)
    refine (hΓ_bd q.1 hq.1 q.2).trans ((?_ : _ ≤ (3 / 2) * M * V ^ 2 / c₀).trans
      (le_max_right _ _))
    gcongr
  obtain ⟨G', hGF, ⟨KG, hGl⟩, ⟨MG, hGb⟩⟩ := exists_lipschitz_bounded_extension hFl hFb
  -- Picard–Lindelöf on `[s₀, s₀ + T]`
  set I := Icc s₀ (s₀ + T) with hIdef
  have hMG0 : 0 ≤ MG := (norm_nonneg _).trans (hGb (p, v))
  have hPL : IsPicardLindelof (fun _ => G') (tmin := s₀) (tmax := s₀ + T)
      ⟨s₀, by constructor <;> linarith⟩ (p, v) ⟨MG * T, mul_nonneg hMG0 hT.le⟩ 0 ⟨MG, hMG0⟩ KG :=
    { lipschitzOnWith := fun _ _ => hGl.lipschitzOnWith
      continuousOn := fun _ _ => continuousOn_const
      norm_le := fun _ _ x _ => hGb x
      mul_max_le := by
        change MG * max (s₀ + T - s₀) (s₀ - s₀) ≤ MG * T - 0
        rw [max_eq_left (by linarith)]; simp }
  obtain ⟨α, hα0, hαd⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  change α s₀ = (p, v) at hα0
  have hαc : ContinuousOn α I := fun t ht => (hαd t ht).continuousWithinAt
  have hαF : ∀ t ∈ I, α t ∈ S → HasDerivWithinAt α (F (α t)) I t :=
    fun t ht hS => (hGF hS) ▸ hαd t ht
  have hs₀I : s₀ ∈ I := ⟨le_rfl, by linarith⟩
  have hpK : p ∈ K := ⟨by rw [hp]; exact hρR.le, hp.le⟩
  have hvV : ‖v‖ < V := hspeed hpK hu
  have hS0 : α s₀ ∈ S := by rw [hα0]; exact ⟨hpK, mem_closedBall_zero_iff.2 hvV.le⟩
  -- near `s₀`: inside `ρ`, slower than `V` (continuity), inside `R` (inward start)
  set O : Set (𝔼 × 𝔼) := {q | ρ < ‖q.1‖ ∧ ‖q.2‖ < V} with hOdef
  have hOo : IsOpen O := (isOpen_lt continuous_const (continuous_norm.comp continuous_fst)).inter
    (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const)
  have hO0 : α s₀ ∈ O := by rw [hα0]; exact ⟨by rw [hp]; exact hρR, hvV⟩
  obtain ⟨ε, hε, hεO⟩ := Metric.mem_nhdsWithin_iff.1
    ((hαc s₀ hs₀I).preimage_mem_nhdsWithin (hOo.mem_nhds hO0))
  have hnd : HasDerivWithinAt (fun t => -‖(α t).1‖ ^ 2) (-(2 * inner ℝ (α s₀).1 (α s₀).2)) I s₀ :=
    ((hasDerivWithinAt_prod_parts (hαF s₀ hs₀I hS0)).1.norm_sq).neg
  have hD : 0 < -(2 * inner ℝ (α s₀).1 (α s₀).2) := by
    rw [hα0, real_inner_comm]; linarith
  obtain ⟨t₁, ht₁, ht₁R⟩ := exists_gt_of_hasDerivWithinAt_left (by linarith) hD hnd
  set s₁ := s₀ + min (ε / 2) (t₁ - s₀) with hs₁
  have hδ : 0 < min (ε / 2) (t₁ - s₀) := lt_min (half_pos hε) (sub_pos.2 ht₁.1)
  have hs₁t : s₁ ≤ t₁ := by linarith [min_le_right (ε / 2) (t₁ - s₀)]
  have hnear : ∀ t ∈ Icc s₀ s₁, α t ∈ O ∧ ‖(α t).1‖ ≤ R := by
    intro t ht
    refine ⟨hεO ⟨?_, ht.1, by linarith [ht₁.2, ht.2, hs₁t]⟩, ?_⟩
    · rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [ht.1, ht.2, min_le_left (ε / 2) (t₁ - s₀)]
    · rcases eq_or_lt_of_le ht.1 with h | h
      · rw [← h, hα0]; exact hp.le
      · have := ht₁R t ⟨h, ht.2.trans hs₁t⟩
        rw [hα0, hp] at this
        have h2 : ‖(α t).1‖ ^ 2 ≤ R ^ 2 := by linarith
        exact (pow_le_pow_iff_left₀ (norm_nonneg _) hR.le two_ne_zero).1 h2
  -- the closing step: good on `[s₀, b)` gives a unit geodesic on `[s₀, b]`
  have close : ∀ b, s₀ < b → b ≤ s₀ + T → (∀ t ∈ Ico s₀ b, α t ∈ S) →
      (∀ t ∈ Icc s₀ b, α t ∈ S) ∧ GeodesicOn G DG (fun t => (α t).1) (fun t => (α t).2)
        (fun t => Γ (α t).1 (α t).2) s₀ b := by
    intro b hb hbT hgood
    have hsub : Icc s₀ b ⊆ I := Icc_subset_Icc le_rfl hbT
    have hall : ∀ t ∈ Icc s₀ b, α t ∈ S := by
      have hC : IsClosed (Icc s₀ b ∩ α ⁻¹' S) :=
        (hαc.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc hSc
      have : closure (Ico s₀ b) ⊆ Icc s₀ b ∩ α ⁻¹' S :=
        closure_minimal (fun t ht => ⟨Ico_subset_Icc_self ht, hgood t ht⟩) hC
      rw [closure_Ico hb.ne] at this
      exact fun t ht => (this ht).2
    have hd : ∀ t ∈ Icc s₀ b, HasDerivWithinAt α (F (α t)) (Icc s₀ b) t :=
      fun t ht => (hαF t (hsub ht) (hall t ht)).mono hsub
    have hγd : ∀ t ∈ Icc s₀ b, HasDerivWithinAt (fun r => (α r).1) (α t).2 (Icc s₀ b) t :=
      fun t ht => (hasDerivWithinAt_prod_parts (hd t ht)).1
    have hγ'd : ∀ t ∈ Icc s₀ b, HasDerivWithinAt (fun r => (α r).2) (Γ (α t).1 (α t).2)
        (Icc s₀ b) t := fun t ht => (hasDerivWithinAt_prod_parts (hd t ht)).2
    have hmaps : MapsTo (fun r => (α r).1) (Icc s₀ b) K := fun t ht => (hall t ht).1
    have hd0 : ∀ t ∈ Icc s₀ b, HasDerivWithinAt (fun r => G (α r).1 (α r).2 (α r).2) 0
        (Icc s₀ b) t := by
      intro t ht
      have h1 := hasDerivWithinAt_speed_at (γ' := fun r => (α r).2)
        (u' := fun r => Γ (α r).1 (α r).2) ht hg_c hg_d hmaps
        (hγd t ht) (hγ'd t ht)
      have hz : DG (α t).1 (α t).2 (α t).2 (α t).2 + G (α t).1 (Γ (α t).1 (α t).2) (α t).2 +
          G (α t).1 (α t).2 (Γ (α t).1 (α t).2) = 0 := by
        have h := hΓ _ (hall t ht).1 (α t).2 (α t).2
        rw [hg_symm _ (hmaps ht) (α t).2 (Γ (α t).1 (α t).2)]
        simp only [koszulForm] at h
        linarith
      rwa [hz] at h1
    have hconst : ∀ t ∈ Icc s₀ b, G (α t).1 (α t).2 (α t).2 = G (α s₀).1 (α s₀).2 (α s₀).2 :=
      constant_of_has_deriv_right_zero (fun t ht => (hd0 t ht).continuousWithinAt)
        (fun t ht => ((hd0 t (Ico_subset_Icc_self ht)).mono
          (Icc_subset_Icc ht.1 le_rfl)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE ht.2))
    refine ⟨hall, hγd, hγ'd, fun t ht w => hΓ _ (hall t ht).1 _ w, fun t ht => ?_⟩
    rw [hconst t ht, hα0]; exact hu
  set Z : Set (𝔼 × 𝔼) := {q | R ≤ ‖q.1‖ ∨ V ≤ ‖q.2‖ ∨ ‖q.1‖ ≤ ρ} with hZ
  have hZc : IsClosed Z :=
    (isClosed_le continuous_const (continuous_norm.comp continuous_fst)).union
      ((isClosed_le continuous_const (continuous_norm.comp continuous_snd)).union
        (isClosed_le (continuous_norm.comp continuous_fst) continuous_const))
  have hs₁T : s₁ ≤ s₀ + T := hs₁t.trans ht₁.2
  set H := Icc s₁ (s₀ + T) ∩ α ⁻¹' Z with hH
  have hHc : IsClosed H :=
    (hαc.mono (Icc_subset_Icc (by linarith) le_rfl)).preimage_isClosed_of_isClosed isClosed_Icc hZc
  have hOS : ∀ {q : 𝔼 × 𝔼}, q ∈ O → ‖q.1‖ ≤ R → q ∈ S := fun hq hR' =>
    ⟨⟨hq.1.le, hR'⟩, mem_closedBall_zero_iff.2 hq.2.le⟩
  have hnotZ : ∀ {q : 𝔼 × 𝔼}, q ∉ Z → q ∈ S := by
    intro q hq
    simp only [hZ, mem_ofPred_eq, not_or, not_le] at hq
    exact ⟨⟨hq.2.2.le, hq.1.le⟩, mem_closedBall_zero_iff.2 hq.2.1.le⟩
  have hs₀s₁ : s₀ < s₁ := by linarith
  have hsh : ∀ q ∈ S, ρ ≤ ‖q.1‖ ∧ ‖q.1‖ ≤ R := fun q hq => hq.1
  by_cases hne : H.Nonempty
  · set b := sInf H with hbdef
    have hbH : b ∈ H := hHc.csInf_mem hne ⟨s₁, fun t ht => ht.1.1⟩
    have hgood : ∀ t ∈ Ico s₀ b, α t ∈ S := by
      intro t ht
      by_cases h : t ≤ s₁
      · exact hOS (hnear t ⟨ht.1, h⟩).1 (hnear t ⟨ht.1, h⟩).2
      · refine hnotZ fun hz => ?_
        have : b ≤ t := csInf_le ⟨s₁, fun r hr => hr.1.1⟩
          ⟨⟨(not_le.1 h).le, ht.2.le.trans hbH.1.2⟩, hz⟩
        linarith [ht.2]
    obtain ⟨hall, hgeo⟩ := close b (by linarith [hbH.1.1]) hbH.1.2 hgood
    refine ⟨_, _, _, b, by linarith [hbH.1.1], hbH.1.2, hgeo, by simp [hα0], by simp [hα0],
      fun t ht => hsh _ (hall t ht), Or.inr ?_⟩
    have hbS := hall b ⟨by linarith [hbH.1.1], le_rfl⟩
    have hvb : ‖(α b).2‖ < V := hspeed hbS.1 (hgeo.unit b ⟨by linarith [hbH.1.1], le_rfl⟩)
    rcases hbH.2 with h | h | h
    · exact Or.inr (le_antisymm hbS.1.2 h)
    · exact absurd h (not_le.2 hvb)
    · exact Or.inl (le_antisymm h hbS.1.1)
  · have hgood : ∀ t ∈ Ico s₀ (s₀ + T), α t ∈ S := by
      intro t ht
      by_cases h : t ≤ s₁
      · exact hOS (hnear t ⟨ht.1, h⟩).1 (hnear t ⟨ht.1, h⟩).2
      · exact hnotZ fun hz => hne ⟨t, ⟨(not_le.1 h).le, ht.2.le⟩, hz⟩
    obtain ⟨hall, hgeo⟩ := close (s₀ + T) (by linarith) le_rfl hgood
    exact ⟨_, _, _, s₀ + T, by linarith, le_rfl, hgeo, by simp [hα0], by simp [hα0],
      fun t ht => hsh _ (hall t ht), Or.inl rfl⟩

end Continuation

/-- `DG` is the true derivative field of `G` at the points of `s` (the body of the skeleton's
`IsDerivFieldOn`: the carried metric is smooth only near the shell). -/
def HasDerivFieldOn (G : Form3D) (DG : DForm3D) (s : Set 𝔼) : Prop :=
  ∀ x ∈ s, ∀ a b : 𝔼, HasFDerivAt (fun y => G y a b) (DG x a b) x

section Pushforward

variable {Ψ : 𝔼 → 𝔼} {g₂ G : Form3D} {Dg₂ DG : DForm3D}

/-- The derivative of `y ↦ (φ^* M)(y)(a, b)` at a point where `φ` is `C²`. -/
theorem hasFDerivAt_pull_apply_at {φ : 𝔼 → 𝔼} {M : Form3D} {x : 𝔼} (hφ : ContDiffAt ℝ 2 φ x)
    (hM : DifferentiableAt ℝ M (φ x)) (a b : 𝔼) :
    HasFDerivAt (fun y => pull φ M y a b)
      ((((fderiv ℝ M (φ x)).flip (fderiv ℝ φ x a)).flip (fderiv ℝ φ x b)).comp (fderiv ℝ φ x)
        + ((M (φ x)).flip (fderiv ℝ φ x b)).comp ((fderiv ℝ (fderiv ℝ φ) x).flip a)
        + (M (φ x) (fderiv ℝ φ x a)).comp ((fderiv ℝ (fderiv ℝ φ) x).flip b)) x := by
  have h1 : HasFDerivAt φ (fderiv ℝ φ x) x := (hφ.differentiableAt (by norm_num)).hasFDerivAt
  have h2 : HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) x) x :=
    ((hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hMφ : HasFDerivAt (fun y => M (φ y)) ((fderiv ℝ M (φ x)).comp (fderiv ℝ φ x)) x :=
    hM.hasFDerivAt.comp x h1
  have ha : HasFDerivAt (fun y => fderiv ℝ φ y a) ((fderiv ℝ (fderiv ℝ φ) x).flip a) x :=
    h2.clm_apply (hasFDerivAt_const a x) |>.congr_fderiv (by ext; simp)
  have hb : HasFDerivAt (fun y => fderiv ℝ φ y b) ((fderiv ℝ (fderiv ℝ φ) x).flip b) x :=
    h2.clm_apply (hasFDerivAt_const b x) |>.congr_fderiv (by ext; simp)
  refine ((hMφ.clm_apply ha).clm_apply hb).congr_fderiv ?_
  ext d
  simp
  ring

/-- The derivative field of `G` at a point of the closed ball near which (inside the ball)
`G = Ψ^* g₂`: one-sided at `S_R` (uniqueness of derivatives on the convex closed ball). -/
theorem derivField_pull_local {R : ℝ} (hR : 0 < R) {x : 𝔼} (hx : ‖x‖ ≤ R)
    (hΨ : ContDiffAt ℝ 2 Ψ x) (hg₂d : Differentiable ℝ g₂)
    (hg₂ : IsDerivField g₂ Dg₂) (hGd : ∀ a b : 𝔼, HasFDerivAt (fun y => G y a b) (DG x a b) x)
    (hloc : ∀ᶠ y in 𝓝[Metric.closedBall 0 R] x, G y = pull Ψ g₂ y) (a b d : 𝔼) :
    DG x a b d = Dg₂ (Ψ x) (fderiv ℝ Ψ x a) (fderiv ℝ Ψ x b) (fderiv ℝ Ψ x d)
      + g₂ (Ψ x) (fderiv ℝ (fderiv ℝ Ψ) x d a) (fderiv ℝ Ψ x b)
      + g₂ (Ψ x) (fderiv ℝ Ψ x a) (fderiv ℝ (fderiv ℝ Ψ) x d b) := by
  have hxB : x ∈ Metric.closedBall (0 : 𝔼) R := mem_closedBall_zero_iff.2 hx
  have hU : UniqueDiffWithinAt ℝ (Metric.closedBall (0 : 𝔼) R) x :=
    uniqueDiffOn_convex (convex_closedBall 0 R)
      (by rw [interior_closedBall _ hR.ne']; exact ⟨0, Metric.mem_ball_self hR⟩) x hxB
  have hG' : HasFDerivWithinAt (fun y => pull Ψ g₂ y a b) (DG x a b)
      (Metric.closedBall 0 R) x :=
    (hGd a b).hasFDerivWithinAt.congr_of_eventuallyEq
      (hloc.mono fun y hy => by beta_reduce; rw [hy]) (by rw [hloc.self_of_nhdsWithin hxB])
  have h1 := hU.eq hG' (hasFDerivAt_pull_apply_at hΨ (hg₂d (Ψ x)) a b).hasFDerivWithinAt
  have hM' : ∀ y a b, Dg₂ y a b = ((fderiv ℝ g₂ y).flip a).flip b := fun y a b =>
    (hg₂ y a b).unique (hasDerivField_fderiv hg₂d y a b)
  rw [h1, hM']
  simp

/-- **(P) from a local identification.** If `Ψ` is `C²` on an open `U ⊇` shell `[ρ, R]`,
`G = Ψ^* g₂` on the closed ball near every point of the shell (one-sided at `S_R`), `DG` is the
true derivative field of `G` on the shell, `DΨ` is onto there and `Ψ` maps the shell into the
closed ball, then `Ψ` pushes unit `G`-geodesics of the shell to unit `g₂`-geodesics (`g₂`
symmetric, with its true derivative field). -/
theorem pushesGeodesics_of_local {ρ R : ℝ} (hR : 0 < R) {U : Set 𝔼} (hUo : IsOpen U)
    (hsU : outerShell3D ρ R ⊆ U) (hΨ : ContDiffOn ℝ 2 Ψ U) (hg₂d : Differentiable ℝ g₂)
    (hg₂ : IsDerivField g₂ Dg₂) (hg₂s : IsSymmForm g₂)
    (hGd : HasDerivFieldOn G DG (outerShell3D ρ R))
    (hloc : ∀ x : 𝔼, ρ ≤ ‖x‖ → ‖x‖ ≤ R →
      ∀ᶠ y in 𝓝[Metric.closedBall 0 R] x, G y = pull Ψ g₂ y)
    (hsurj : ∀ x : 𝔼, ρ ≤ ‖x‖ → ‖x‖ ≤ R → ∀ w, ∃ u, fderiv ℝ Ψ x u = w)
    (hmaps : ∀ x : 𝔼, ρ ≤ ‖x‖ → ‖x‖ ≤ R → ‖Ψ x‖ ≤ R) :
    PushesGeodesics Ψ G DG g₂ Dg₂ ρ R := by
  intro θ θ' θ'' a b h hs
  have hca : ∀ t ∈ Icc a b, ContDiffAt ℝ 2 Ψ (θ t) := fun t ht =>
    hΨ.contDiffAt (hUo.mem_nhds (hsU ⟨(hs t ht).1, (hs t ht).2⟩))
  have h1 : ∀ t ∈ Icc a b, HasFDerivAt Ψ (fderiv ℝ Ψ (θ t)) (θ t) := fun t ht =>
    ((hca t ht).differentiableAt (by norm_num)).hasFDerivAt
  have h2 : ∀ t ∈ Icc a b,
      HasFDerivAt (fderiv ℝ Ψ) (fderiv ℝ (fderiv ℝ Ψ) (θ t)) (θ t) := fun t ht =>
    (((hca t ht).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hs2 : ∀ t ∈ Icc a b, ∀ v w, fderiv ℝ (fderiv ℝ Ψ) (θ t) v w =
      fderiv ℝ (fderiv ℝ Ψ) (θ t) w v :=
    fun t ht v w => ((hca t ht).isSymmSndFDerivAt (by simp)) v w
  have hB : ∀ t ∈ Icc a b, θ t ∈ Metric.closedBall (0 : 𝔼) R := fun t ht =>
    mem_closedBall_zero_iff.2 (hs t ht).2
  refine ⟨fun t => fderiv ℝ (fderiv ℝ Ψ) (θ t) (θ' t) (θ' t) + fderiv ℝ Ψ (θ t) (θ'' t),
    ⟨fun t ht => (h1 t ht).comp_hasDerivWithinAt t (h.hasDeriv_γ t ht),
    fun t ht => ?_, fun t ht w => ?_, fun t ht => ?_⟩, fun t ht => hmaps _ (hs t ht).1 (hs t ht).2⟩
  · exact ((h2 t ht).comp_hasDerivWithinAt t (h.hasDeriv_γ t ht)).clm_apply
      (h.hasDeriv_γ' t ht)
  · obtain ⟨u, rfl⟩ := hsurj (θ t) (hs t ht).1 (hs t ht).2 w
    have hl := hloc (θ t) (hs t ht).1 (hs t ht).2
    have hGθ : G (θ t) = pull Ψ g₂ (θ t) := hl.self_of_nhdsWithin (hB t ht)
    have ho := h.ode t ht u
    rw [hGθ] at ho
    simp only [koszulForm, pull_apply, derivField_pull_local hR (hs t ht).2 (hca t ht) hg₂d hg₂
      (hGd _ ⟨(hs t ht).1, (hs t ht).2⟩) hl] at ho
    simp only [koszulForm, map_add, _root_.add_apply]
    rw [hs2 t ht u (θ' t), hg₂s (Ψ (θ t)) (fderiv ℝ (fderiv ℝ Ψ) (θ t) (θ' t) u)] at ho
    linear_combination ho
  · have hGθ : G (θ t) = pull Ψ g₂ (θ t) :=
      (hloc (θ t) (hs t ht).1 (hs t ht).2).self_of_nhdsWithin (hB t ht)
    have hu := h.unit t ht
    rw [hGθ, pull_apply] at hu
    exact hu

end Pushforward

section Assembly

variable {g₁ g₂ G : Form3D} {Dg₁ Dg₂ DG : DForm3D}

/-- `G = g₁` on `‖z‖ ≥ τ` forces `DG = Dg₁` there (one-sided at `S_τ`). -/
theorem derivField_eq_of_out {τ : ℝ} (hτ : 0 < τ) (hG_out : ∀ z : 𝔼, τ ≤ ‖z‖ → G z = g₁ z)
    {z : 𝔼} (hGd : ∀ a b : 𝔼, HasFDerivAt (fun y => G y a b) (DG z a b) z)
    (hg₁d : IsDerivField g₁ Dg₁) (hz : τ ≤ ‖z‖) :
    DG z = Dg₁ z := by
  funext a b
  rcases hz.eq_or_lt with h | h
  · exact fderiv_eq_of_eqOn_exterior hτ h.symm (hGd a b) (hg₁d z a b)
      fun y hy => by rw [hG_out y hy]
  · have hev : (fun y => G y a b) =ᶠ[𝓝 z] fun y => g₁ y a b :=
      Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds h)
        fun y hy => by change G y a b = g₁ y a b; rw [hG_out y (le_of_lt hy)]
    exact (hGd a b).unique ((hg₁d z a b).congr_of_eventuallyEq hev)

theorem sphereConvexAt_of_boundary {g : Form3D} {Dg : DForm3D} {R : ℝ}
    (h : BoundaryStrictlyConvex g Dg R) {z : 𝔼} (hz : ‖z‖ = R) : SphereConvexAt g Dg z :=
  fun v a hv hu ho => h z v a hz hv hu ho

theorem sphereConvexAt_of_eq {p : 𝔼} (hc : SphereConvexAt g₁ Dg₁ p) (hG : G p = g₁ p)
    (hD : DG p = Dg₁ p) : SphereConvexAt G DG p := fun v a hv hu ho => by
  refine hc v a hv (by rwa [hG] at hu) fun w => ?_
  have := ho w
  simp only [koszulForm, hD, hG] at this ⊢
  exact this

theorem geodesicOn_transfer {τ : ℝ} (hτ : 0 < τ) (hG_out : ∀ z : 𝔼, τ ≤ ‖z‖ → G z = g₁ z)
    (hg₁d : IsDerivField g₁ Dg₁) {γ γ' γ'' : ℝ → 𝔼} {a b : ℝ}
    (hGd : ∀ t ∈ Icc a b, ∀ u w : 𝔼, HasFDerivAt (fun y => G y u w) (DG (γ t) u w) (γ t))
    (hγ : GeodesicOn g₁ Dg₁ γ γ' γ'' a b) (hout : ∀ t ∈ Icc a b, τ ≤ ‖γ t‖) :
    GeodesicOn G DG γ γ' γ'' a b := by
  refine ⟨hγ.hasDeriv_γ, hγ.hasDeriv_γ', fun t ht w => ?_, fun t ht => ?_⟩
  · have := hγ.ode t ht w
    simp only [koszulForm, derivField_eq_of_out hτ hG_out (hGd t ht) hg₁d (hout t ht),
      hG_out _ (hout t ht)] at this ⊢
    exact this
  · rw [hG_out _ (hout t ht)]; exact hγ.unit t ht

/-- **L-B5: lens data in collar form.** -/
theorem collar_lens_data {Ψ : 𝔼 → 𝔼} {ρ₁ τ c R κ B A c₀ c₂ : ℝ} (hτ : 0 < τ) (hρτ : ρ₁ < τ)
    (hτR : τ < R) (hc0 : 0 ≤ c) (hc : 0 ≤ τ - c)
    (hG_out : ∀ z : 𝔼, τ ≤ ‖z‖ → G z = g₁ z) (hGd : HasDerivFieldOn G DG (outerShell3D ρ₁ R))
    (hg₁d : IsDerivField g₁ Dg₁) (hg₁s : IsSymmForm g₁) (hg₁c : CoerciveOnBall g₁ c₀ R)
    (hg₂s : IsSymmForm g₂) (hg₂c : CoerciveOnBall g₂ c₂ R)
    (hconv₁ : BoundaryStrictlyConvex g₁ Dg₁ R) (hconv₂ : BoundaryStrictlyConvex g₂ Dg₂ R)
    (hM : CollarMargin G DG ρ₁ R κ B) (hU : CollarUpper g₁ Dg₁ (τ - c) R A)
    (hκ : 0 < κ) (hB : 0 ≤ B) (hA : 0 < A)
    (hdepth : B * Real.sqrt (dipSq A τ c) ≤ κ)
    (hdepth' : dipSq A τ c < 2 * κ * (τ ^ 2 - ρ₁ ^ 2))
    (hfix : ∀ z : 𝔼, ‖z‖ = R → Ψ z = z) (hΨd : ∀ z : 𝔼, ‖z‖ = R → DifferentiableAt ℝ Ψ z)
    (hpull : ∀ z : 𝔼, ‖z‖ = R → pull Ψ g₂ z = G z) (hinj : InjOn Ψ (outerShell3D ρ₁ R))
    (hlens : SameLensCovector g₁ g₂ Dg₁ Dg₂ (τ - c) R)
    (hE : GeodesicContinues G DG ρ₁ R) (hUG : GeodesicUniqueIn G DG (outerShell3D ρ₁ R))
    (hU₂ : GeodesicUniqueIn g₂ Dg₂ (Metric.closedBall 0 R))
    (hP : PushesGeodesics Ψ G DG g₂ Dg₂ ρ₁ R) :
    SameLensDataIn g₁ G Dg₁ DG (τ - c) ρ₁ R := by
  intro γ γ' γ'' T hγ hs hf
  obtain ⟨η, η', η'', hη, hs₂, hf₂, hcs, hcf⟩ := hlens γ γ' γ'' T hγ hs hf
  have hT := hγ.hτ
  have hR : 0 < R := by linarith
  have hmS : -T ∈ Icc (-T) T := ⟨le_rfl, by linarith⟩
  have hmE : T ∈ Icc (-T) T := ⟨by linarith, le_rfl⟩
  have hγg : GeodesicOn g₁ Dg₁ γ γ' γ'' (-T) T :=
    ⟨hγ.hasDeriv_γ, hγ.hasDeriv_γ', hγ.ode, hγ.unit⟩
  have hηg : GeodesicOn g₂ Dg₂ η η' η'' (-T) T :=
    ⟨hη.hasDeriv_γ, hη.hasDeriv_γ', hη.ode, hη.unit⟩
  have hγball : ∀ t ∈ Icc (-T) T, ‖γ t‖ ≤ R := fun t ht => (hγ.in_shell t ht).2
  have hηball : ∀ t ∈ Icc (-T) T, ‖η t‖ ≤ R := fun t ht => (hη.in_shell t ht).2
  have hGR : ∀ z : 𝔼, ‖z‖ = R → G z = g₁ z := fun z hz => hG_out z (by rw [hz]; exact hτR.le)
  have hDR : ∀ z : 𝔼, ‖z‖ = R → DG z = Dg₁ z := fun z hz =>
    derivField_eq_of_out hτ hG_out
    (hGd z ⟨by rw [hz]; linarith, hz.le⟩) hg₁d (by rw [hz]; exact hτR.le)
  -- the `G`-geodesic with `γ`'s data at `S_R`
  have hγin := geodesicOn_start_inward hγg (by linarith) hγball hs
    (sphereConvexAt_of_boundary hconv₁ hs)
  obtain ⟨θ, θ', θ'', b, hb0, hbL, hθ, hθ0, hθ0', hθs, hexit⟩ :=
    hE (γ (-T)) (γ' (-T)) (-T) (2 * T) hs (by rw [hGR _ hs]; exact hγ.unit _ hmS) hγin
      (by linarith)
  have hbT : b ≤ T := by linarith
  -- first entry time `t₀` of `γ` into `‖z‖ ≤ τ`
  have hγcont : ContinuousOn (fun t => ‖γ t‖) (Icc (-T) T) := fun t ht =>
    (hγ.hasDeriv_γ t ht).continuousWithinAt.norm
  set K : Set ℝ := (Icc (-T) T ∩ (fun t => ‖γ t‖) ⁻¹' Iic τ) ∪ {T} with hK
  have hKc : IsClosed K :=
    (hγcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic).union isClosed_singleton
  have hKne : K.Nonempty := ⟨T, Or.inr rfl⟩
  have hKbdd : BddBelow K := ⟨-T, fun t ht => by
    rcases ht with h | h
    · exact h.1.1
    · rw [Set.mem_singleton_iff.1 h]; linarith⟩
  set t₀ := sInf K with ht₀
  have ht₀K : t₀ ∈ K := hKc.csInf_mem hKne hKbdd
  have ht₀T : t₀ ≤ T := csInf_le hKbdd (Or.inr rfl)
  have ht₀m : -T ≤ t₀ := le_csInf hKne fun t ht => by
    rcases ht with h | h
    · exact h.1.1
    · rw [Set.mem_singleton_iff.1 h]; linarith
  have hbefore : ∀ t ∈ Icc (-T) T, t < t₀ → τ < ‖γ t‖ := fun t ht hlt => by
    by_contra hle
    exact absurd (csInf_le hKbdd (Or.inl ⟨ht, not_lt.1 hle⟩)) (not_le.2 hlt)
  have hat : τ ≤ ‖γ t₀‖ := by
    by_contra hlt
    replace hlt := not_le.1 hlt
    have hne : -T < t₀ := by
      rcases ht₀m.eq_or_lt with h | h
      · exfalso; rw [← h, hs] at hlt; linarith
      · exact h
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.1 (hγcont t₀ ⟨ht₀m, ht₀T⟩)
      (τ - ‖γ t₀‖) (by linarith)
    set x := t₀ - min (δ / 2) ((t₀ + T) / 2) with hx
    have hm1 : 0 < min (δ / 2) ((t₀ + T) / 2) := lt_min (by linarith) (by linarith)
    have hm2 := min_le_left (δ / 2) ((t₀ + T) / 2)
    have hm3 := min_le_right (δ / 2) ((t₀ + T) / 2)
    have hxI : x ∈ Icc (-T) T := ⟨by linarith, by linarith⟩
    have hd := hball hxI (by rw [Real.dist_eq, abs_of_neg (by linarith)]; linarith)
    rw [Real.dist_eq] at hd
    have := hbefore x hxI (by linarith)
    have := (abs_lt.1 hd).2
    linarith
  have hγout : ∀ t ∈ Icc (-T) t₀, τ ≤ ‖γ t‖ := fun t ht => by
    rcases ht.2.eq_or_lt with h | h
    · rw [h]; exact hat
    · exact (hbefore t ⟨ht.1, h.le.trans ht₀T⟩ h).le
  -- `θ = γ` up to `min b t₀`
  set m := min b t₀ with hm
  have hmb : m ≤ b := min_le_left _ _
  have hmt : m ≤ t₀ := min_le_right _ _
  have hagree : ∀ t ∈ Icc (-T) m, θ t = γ t ∧ θ' t = γ' t := by
    refine hUG θ θ' θ'' γ γ' γ'' (-T) m (geodesicOn_mono hθ le_rfl hmb)
      (geodesicOn_transfer hτ hG_out hg₁d (fun t ht => hGd _ ⟨hρτ.le.trans
        (hγout t ⟨ht.1, ht.2.trans hmt⟩), hγball t ⟨ht.1, (ht.2.trans hmt).trans ht₀T⟩⟩)
        (geodesicOn_mono hγg le_rfl (hmt.trans ht₀T))
        fun t ht => hγout t ⟨ht.1, ht.2.trans hmt⟩) (fun t ht => ⟨hθs t ⟨ht.1, ht.2.trans hmb⟩,
        ?_, (hγball t ⟨ht.1, (ht.2.trans hmt).trans ht₀T⟩)⟩) hθ0 hθ0'
    exact (le_of_lt hρτ).trans (hγout t ⟨ht.1, ht.2.trans hmt⟩)
  -- `θ` never reaches `S_ρ₁`
  have hpos : ∀ t ∈ Icc (-T) b, ρ₁ < ‖θ t‖ := by
    intro t ht
    by_cases hbt : b ≤ t₀
    · have hmb' : m = b := min_eq_left hbt
      rw [(hagree t ⟨ht.1, hmb' ▸ ht.2⟩).1]
      exact lt_of_lt_of_le hρτ (hγout t ⟨ht.1, ht.2.trans hbt⟩)
    · replace hbt := not_le.1 hbt
      have hmt' : m = t₀ := min_eq_right hbt.le
      have ht₀T' : t₀ < T := lt_of_lt_of_le hbt hbT
      have hτeq : ‖γ t₀‖ = τ := by
        rcases ht₀K with h | h
        · exact le_antisymm h.2 hat
        · exact absurd (Set.mem_singleton_iff.1 h) ht₀T'.ne
      have hag₀ := hagree t₀ ⟨ht₀m, hmt'.symm ▸ le_rfl⟩
      rcases le_total t t₀ with htt | htt
      · rw [(hagree t ⟨ht.1, hmt'.symm ▸ htt⟩).1]
        exact lt_of_lt_of_le hρτ (hγout t ⟨ht.1, htt⟩)
      · exact collar_dip (geodesicOn_mono hγg ht₀m le_rfl) ht₀T'
          (geodesicOn_mono hθ ht₀m le_rfl) hbt.le
          (fun s hs' => (hγ.in_shell s ⟨ht₀m.trans hs'.1, hs'.2⟩))
          (fun s hs' => hθs s ⟨ht₀m.trans hs'.1, hs'.2⟩) hτeq (by rw [hf]; exact hτR.le)
          hag₀.1 hag₀.2 hM hU hκ hB hA hc0 hc hdepth hdepth' t ⟨htt, ht.2⟩
  -- push forward and match with `η`
  obtain ⟨ζ'', hζ, hζball⟩ := hP θ θ' θ'' (-T) b hθ hθs
  have hθm : θ (-T) = γ (-T) := hθ0
  have hΨp : Ψ (γ (-T)) = γ (-T) := hfix _ hs
  have hw : fderiv ℝ Ψ (γ (-T)) (γ' (-T)) = η' (-T) := by
    have hpη : η (-T) = γ (-T) := hs₂.symm
    have hin₁ := geodesicOn_start_inward hζ hb0 hζball (by rw [hθm, hΨp, hs])
      (by rw [hθm, hΨp]; exact sphereConvexAt_of_boundary hconv₂ hs)
    simp only [hθm, hθ0', hΨp] at hin₁
    have hin₂ := geodesicOn_start_inward hηg (by linarith) hηball (by rw [hpη, hs])
      (by rw [hpη]; exact sphereConvexAt_of_boundary hconv₂ hs)
    rw [hpη] at hin₂
    have hu₁ := hζ.unit (-T) ⟨le_rfl, hb0.le⟩
    simp only [hθm, hθ0', hΨp] at hu₁
    have hu₂ := hη.unit (-T) hmS
    rw [hpη] at hu₂
    refine general_metric_boundary_normal_equal_initial_velocity_3D hg₂c.1 (hg₂s (γ (-T)))
      (hg₂c.2 _ hs.le) hin₁ hin₂ (by rw [hu₁, hu₂]) fun u hu => ?_
    have h1 := hcs u hu
    rw [hpη] at h1
    rw [← h1, ← hGR _ hs, ← hpull _ hs, pull_apply, hΨp,
      fderiv_eq_self_of_fix_sphere hR hfix hs (hΨd _ hs) hu]
  have hmatch := hU₂ (fun t => Ψ (θ t)) (fun t => fderiv ℝ Ψ (θ t) (θ' t)) ζ'' η η' η'' (-T) b
    hζ (geodesicOn_mono hηg le_rfl hbT) (fun t ht => ⟨by
      simpa [Metric.mem_closedBall, dist_zero_right] using hζball t ht, by
      simpa [Metric.mem_closedBall, dist_zero_right] using hηball t ⟨ht.1, ht.2.trans hbT⟩⟩)
    (by rw [hθm, hΨp, hs₂]) (by rw [hθm, hθ0', hw])
  -- the `G`-geodesic lasts exactly `2T`
  have hbeq : b = T := by
    by_contra hne
    have hlt : b < T := lt_of_le_of_ne hbT hne
    rcases hexit with h | h | h
    · exact hne (by linarith)
    · exact absurd h (hpos b ⟨hb0.le, le_rfl⟩).ne'
    · have hbI : b ∈ Icc (-T) b := ⟨hb0.le, le_rfl⟩
      have hηb : η b = θ b := by rw [← (hmatch b hbI).1, hfix _ h]
      exact geodesicOn_no_interior_touch hηg hηball ⟨hb0, hlt⟩ (by rw [hηb, h])
        (sphereConvexAt_of_boundary hconv₂ (by rw [hηb, h]))
  subst hbeq
  -- end point
  have hθT : θ b = γ b := by
    have h1 := (hmatch b hmE).1
    rw [← hf₂, ← hfix _ hf] at h1
    exact hinj ⟨(hθs b hmE).1, (hθs b hmE).2⟩ ⟨by rw [hf]; linarith, hf.le⟩ h1
  -- end velocity
  have hθ'T : θ' b = γ' b := by
    have hθR : ‖θ b‖ = R := by rw [hθT, hf]
    have hcG : SphereConvexAt G DG (θ b) := by
      rw [hθT]
      exact sphereConvexAt_of_eq (sphereConvexAt_of_boundary hconv₁ hf) (hGR _ hf) (hDR _ hf)
    have hout₁ := geodesicOn_end_outward hθ (by linarith) (fun t ht => (hθs t ht).2) hθR hcG
    have hout₂ := geodesicOn_end_outward hγg (by linarith) hγball hf
      (sphereConvexAt_of_boundary hconv₁ hf)
    rw [hθT] at hout₁
    have hu₁ := hθ.unit b hmE
    rw [hθT, hGR _ hf] at hu₁
    have key : -θ' b = -γ' b := by
      refine general_metric_boundary_normal_equal_initial_velocity_3D hg₁c.1 (hg₁s (γ b))
        (hg₁c.2 _ hf.le) (by rw [inner_neg_left]; linarith) (by rw [inner_neg_left]; linarith)
        (by simp only [map_neg, neg_apply, neg_neg]; rw [hu₁, hγ.unit _ hmE]) fun u hu => ?_
      simp only [map_neg, neg_apply, neg_inj]
      have h2 := (hmatch b hmE).2
      have h1 := hcf u hu
      rw [← hf₂] at h1
      rw [h1, ← h2, ← hGR _ hf, ← hpull _ hf, pull_apply, hθT, hfix _ hf,
        fderiv_eq_self_of_fix_sphere hR hfix hf (hΨd _ hf) hu]
    exact neg_inj.1 key
  exact ⟨θ, θ', θ'', ⟨hT, fun t ht => hθs t ht, hθ.hasDeriv_γ, hθ.hasDeriv_γ', hθ.ode,
    hθ.unit⟩, hθ0.symm, hθ0'.symm, hθT.symm, hθ'T.symm⟩

end Assembly

end MathlibExt.Analysis.Scattering.CollarLensLocalisation3D
