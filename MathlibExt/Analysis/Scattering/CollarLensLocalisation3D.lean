/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.NonlinearLensInvariance3D
public import MathlibExt.Analysis.Scattering.GaugedLensAdmissible3D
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

end MathlibExt.Analysis.Scattering.CollarLensLocalisation3D
