/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.LensEnergyComparison3D

/-!
# Sign step for the boundary jets from lens data (`BR-NL` rung `A1b-S`)

Step S of br-nl/a1/A1B_PAPER.md. Let `q = G - g₁`, `d z = R - ‖z‖`, `p₀ ∈ S_R` and `u` a unit
`g₁`-tangent at `p₀`. A bound `q z v v ≥ m d^k - C d^(k+1)` (`m > 0`) for `z` near `p₀` and `v`
near `u` is impossible (`sign_step_pos`), and so is the mirror bound (`sign_step_neg`):

* short `g₁`-chords near `(p₀, u)` exist (`ShortChords`), the covector lens data give the
  `G`-geodesic `η` with the same ends and time, and both stay close to `(p₀, u)`
  (`lens_chord_pair`, from `entry_velocity_close` and the acceleration bounds);
* rung E with every regularity hypothesis discharged from smoothness
  (`energy_comparison_smooth`, `lens_energy_signs`) gives `E_G(η) ≤ E_{g₁}(η)` and
  `E_{g₁}(γ) ≤ E_G(γ)`;
* a unit geodesic of a metric for which `S_R` is strictly convex does not stay on `S_R`
  (`geodesic_leaves_sphere`), so the defect integral is strictly positive
  (`defect_integral_pos`), a contradiction.

The uniform `C¹`, `C²` bounds of the coefficients (`exists_coef_bounds`) and the continuity of the
derivative terms (`continuousOn_fderiv_coef`) come from a basis expansion of `coef G p q`, since
triply nested continuous linear maps have no synthesized instances.

Classical (Stefanov–Uhlmann 2009; Lassas–Sharafutdinov–Uhlmann 2003; Stefanov–Uhlmann–Vasy,
Ann. of Math. 194 (2021)). Nothing here is new mathematics.
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.LensJetSign3D

open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D
open MathlibExt.Analysis.Scattering.LensBoundaryDetermination3D
open MathlibExt.Analysis.Scattering.LensEnergyComparison3D
open MathlibExt.Analysis.Scattering.NonlinearBoundaryRigiditySkeleton3D

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-- The standard basis vector `e i`. -/
noncomputable abbrev eb (i : Fin 3) : 𝔼 := EuclideanSpace.single i 1

lemma vec_expand (p : 𝔼) : p = ∑ i, p i • eb i := by
  have := (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr p
  simpa using this.symm

lemma coef_expand (G : Form3D) (p q : 𝔼) :
    coef G p q = fun y => ∑ i, ∑ j, (p i * q j) * coef G (eb i) (eb j) y := by
  funext y
  simp only [coef]
  conv_lhs => rw [vec_expand p, vec_expand q]
  simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

variable {G : Form3D} {U : Set 𝔼}

lemma coef_contDiffOn (hG : ContDiffOn ℝ ∞ G U) (p q : 𝔼) : ContDiffOn ℝ ∞ (coef G p q) U :=
  (hG.clm_apply contDiffOn_const).clm_apply contDiffOn_const

lemma coef_differentiableAt (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U) (p q : 𝔼) {x : 𝔼}
    (hx : x ∈ U) : DifferentiableAt ℝ (coef G p q) x :=
  ((coef_contDiffOn hG p q).differentiableOn (by simp) x hx).differentiableAt (hU.mem_nhds hx)

lemma fderiv_coef_contDiffOn (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U) (p q : 𝔼) :
    ContDiffOn ℝ ∞ (fderiv ℝ (coef G p q)) U :=
  (coef_contDiffOn hG p q).fderiv_of_isOpen hU (by simp)

lemma fderiv_coef_differentiableAt (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U) (p q : 𝔼) {x : 𝔼}
    (hx : x ∈ U) : DifferentiableAt ℝ (fderiv ℝ (coef G p q)) x :=
  ((fderiv_coef_contDiffOn hU hG p q).differentiableOn (by simp) x hx).differentiableAt
    (hU.mem_nhds hx)

lemma fderiv_coef_expand (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U) (p q : 𝔼) {x : 𝔼}
    (hx : x ∈ U) : fderiv ℝ (coef G p q) x =
      ∑ i, ∑ j, (p i * q j) • fderiv ℝ (coef G (eb i) (eb j)) x := by
  have h : HasFDerivAt (fun y => ∑ i, ∑ j, (p i * q j) * coef G (eb i) (eb j) y)
      (∑ i, ∑ j, (p i * q j) • fderiv ℝ (coef G (eb i) (eb j)) x) x :=
    HasFDerivAt.fun_sum fun i _ => HasFDerivAt.fun_sum fun j _ =>
      (coef_differentiableAt hU hG _ _ hx).hasFDerivAt.const_mul _
  rw [coef_expand]; exact h.fderiv

lemma fderiv2_coef_expand (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U) (p q : 𝔼) {x : 𝔼}
    (hx : x ∈ U) : fderiv ℝ (fderiv ℝ (coef G p q)) x =
      ∑ i, ∑ j, (p i * q j) • fderiv ℝ (fderiv ℝ (coef G (eb i) (eb j))) x := by
  have hev : fderiv ℝ (coef G p q) =ᶠ[𝓝 x]
      fun y => ∑ i, ∑ j, (p i * q j) • fderiv ℝ (coef G (eb i) (eb j)) y :=
    Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy => fderiv_coef_expand hU hG p q hy
  have h : HasFDerivAt (fun y => ∑ i, ∑ j, (p i * q j) • fderiv ℝ (coef G (eb i) (eb j)) y)
      (∑ i, ∑ j, (p i * q j) • fderiv ℝ (fderiv ℝ (coef G (eb i) (eb j))) x) x :=
    HasFDerivAt.fun_sum fun i _ => HasFDerivAt.fun_sum fun j _ =>
      by exact ((fderiv_coef_differentiableAt hU hG (eb i) (eb j) hx).hasFDerivAt.const_smul
        (p i * q j))
  rw [hev.fderiv_eq]; exact h.fderiv

lemma norm_expand_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (D : Fin 3 → Fin 3 → F) (p q : 𝔼) :
    ‖∑ i, ∑ j, (p i * q j) • D i j‖ ≤ (∑ i, ∑ j, ‖D i j‖) * ‖p‖ * ‖q‖ := by
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [norm_smul, Real.norm_eq_abs, abs_mul]
  have h1 := abs_coord_le p i
  have h2 := abs_coord_le q j
  have := norm_nonneg (D i j)
  have := abs_nonneg (p i)
  have := abs_nonneg (q j)
  have : |p i| * |q j| ≤ ‖p‖ * ‖q‖ := mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)
  nlinarith

/-- **Uniform `C¹` and `C²` bounds of the coefficients** on the closed ball. -/
lemma exists_coef_bounds (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U) {R : ℝ}
    (hRU : Metric.closedBall (0 : 𝔼) R ⊆ U) :
    ∃ M M₂ : ℝ, (∀ p q : 𝔼, ∀ x ∈ Metric.closedBall (0 : 𝔼) R,
      ‖fderiv ℝ (coef G p q) x‖ ≤ M * ‖p‖ * ‖q‖) ∧
      (∀ p q : 𝔼, ∀ x ∈ Metric.closedBall (0 : 𝔼) R,
      ‖fderiv ℝ (fderiv ℝ (coef G p q)) x‖ ≤ M₂ * ‖p‖ * ‖q‖) := by
  have hc1 : ContinuousOn (fun x => ∑ i, ∑ j, ‖fderiv ℝ (coef G (eb i) (eb j)) x‖)
      (Metric.closedBall (0 : 𝔼) R) :=
    continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      ((fderiv_coef_contDiffOn hU hG _ _).continuousOn.mono hRU).norm
  have hc2 : ContinuousOn (fun x => ∑ i, ∑ j, ‖fderiv ℝ (fderiv ℝ (coef G (eb i) (eb j))) x‖)
      (Metric.closedBall (0 : 𝔼) R) :=
    continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      (((fderiv_coef_contDiffOn hU hG _ _).continuousOn_fderiv_of_isOpen hU (by simp)).mono
        hRU).norm
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : 𝔼) R).exists_bound_of_continuousOn hc1
  obtain ⟨M₂, hM₂⟩ := (isCompact_closedBall (0 : 𝔼) R).exists_bound_of_continuousOn hc2
  refine ⟨M, M₂, fun p q x hx => ?_, fun p q x hx => ?_⟩
  · rw [fderiv_coef_expand hU hG p q (hRU hx)]
    have hb := norm_expand_le (F := 𝔼 →L[ℝ] ℝ)
      (fun i j => fderiv ℝ (coef G (eb i) (eb j)) x) p q
    have hS := (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans (hM x hx))
    exact hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hS (norm_nonneg p))
      (norm_nonneg q))
  · rw [fderiv2_coef_expand hU hG p q (hRU hx)]
    have hb := norm_expand_le (F := 𝔼 →L[ℝ] 𝔼 →L[ℝ] ℝ)
      (fun i j => fderiv ℝ (fderiv ℝ (coef G (eb i) (eb j))) x) p q
    have hS := (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans (hM₂ x hx))
    exact hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hS (norm_nonneg p))
      (norm_nonneg q))

/-- Continuity of `t ↦ D(coef G (a t) (b t))(η t)(c t)` along continuous curves. -/
lemma continuousOn_fderiv_coef (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U) {I : Set ℝ}
    {η a b c : ℝ → 𝔼} (hη : ContinuousOn η I) (hmaps : MapsTo η I U) (ha : ContinuousOn a I)
    (hb : ContinuousOn b I) (hc : ContinuousOn c I) :
    ContinuousOn (fun t => fderiv ℝ (coef G (a t) (b t)) (η t) (c t)) I := by
  have hcoord : ∀ (v : ℝ → 𝔼) (i : Fin 3), ContinuousOn v I → ContinuousOn (fun t => v t i) I :=
    fun v i hv => (EuclideanSpace.proj i : 𝔼 →L[ℝ] ℝ).continuous.comp_continuousOn hv
  have hcong : EqOn (fun t => fderiv ℝ (coef G (a t) (b t)) (η t) (c t))
      (fun t => ∑ i, ∑ j, (a t i * b t j) * fderiv ℝ (coef G (eb i) (eb j)) (η t) (c t)) I := by
    intro t ht
    simp only
    rw [fderiv_coef_expand hU hG _ _ (hmaps ht)]
    simp [smul_eq_mul]
  refine ContinuousOn.congr ?_ hcong
  refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_
  refine ((hcoord a i ha).mul (hcoord b j hb)).mul ?_
  exact (((fderiv_coef_contDiffOn hU hG _ _).continuousOn.comp hη hmaps)).clm_apply hc

/-- Speed bound of a unit geodesic from coercivity: `‖γ' t‖ ≤ B` once `1 / c₀ ≤ B²`. -/
lemma unit_speed_le {g : Form3D} {Dg : 𝔼 → 𝔼 → 𝔼 → 𝔼 →L[ℝ] ℝ} {γ γ' γ'' : ℝ → 𝔼} {r₀ R T c₀ B : ℝ}
    (hγ : IsUnitShellGeodesic3D g Dg γ γ' γ'' r₀ R T) (hc : CoerciveOnBall g c₀ R)
    (hB0 : 0 ≤ B) (hB : 1 / c₀ ≤ B ^ 2) {t : ℝ} (ht : t ∈ Icc (-T) T) : ‖γ' t‖ ≤ B := by
  have hv : c₀ * ‖γ' t‖ ^ 2 ≤ 1 := by
    have := hc.2 _ (hγ.in_shell t ht).2 (γ' t); rwa [hγ.unit t ht] at this
  have h1 : ‖γ' t‖ ^ 2 ≤ B ^ 2 := by
    refine le_trans ?_ hB; rw [le_div_iff₀ hc.1]; linarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hB0 two_ne_zero).1 h1

/-- **Energy comparison for a smooth metric** (`energy_comparison_unit` with every regularity
hypothesis discharged from `ContDiffOn ℝ ∞ G U`, `U` open around the closed ball). -/
theorem energy_comparison_smooth {G : Form3D} {DG : 𝔼 → 𝔼 → 𝔼 → 𝔼 →L[ℝ] ℝ} {η η' η'' γ γ' : ℝ → 𝔼}
    {r₀ R T c₀ M M₂ B : ℝ} (hU : IsOpen U) (hRU : Metric.closedBall (0 : 𝔼) R ⊆ U)
    (hG : ContDiffOn ℝ ∞ G U) (hsG : IsSymmForm G)
    (hdG : ∀ x ∈ U, ∀ a b : 𝔼, HasFDerivAt (fun y => G y a b) (DG x a b) x)
    (hco : CoerciveOnBall G c₀ R)
    (hM : ∀ p q : 𝔼, ∀ x ∈ Metric.closedBall (0 : 𝔼) R,
      ‖fderiv ℝ (coef G p q) x‖ ≤ M * ‖p‖ * ‖q‖)
    (hM₂ : ∀ p q : 𝔼, ∀ x ∈ Metric.closedBall (0 : 𝔼) R,
      ‖fderiv ℝ (fderiv ℝ (coef G p q)) x‖ ≤ M₂ * ‖p‖ * ‖q‖)
    (hη : IsUnitShellGeodesic3D G DG η η' η'' r₀ R T)
    (hγ : ∀ t ∈ Icc (-T) T, HasDerivWithinAt γ (γ' t) (Icc (-T) T) t)
    (hγ'c : ContinuousOn γ' (Icc (-T) T))
    (hγb : ∀ t ∈ Icc (-T) T, γ t ∈ Metric.closedBall (0 : 𝔼) R)
    (hB0 : 0 ≤ B) (hB : 1 / c₀ ≤ B ^ 2) (hγB : ∀ t ∈ Icc (-T) T, ‖γ' t‖ ≤ B)
    (hlo : γ (-T) = η (-T)) (hhi : γ T = η T)
    (hsmall : 4 * T ^ 2 * (36 * M ^ 2 * B ^ 2 / c₀ + 9 * M₂ * B ^ 2) ≤ c₀) :
    2 * T ≤ ∫ t in (-T)..T, G (γ t) (γ' t) (γ' t) := by
  have hT : -T ≤ T := by linarith [hη.hτ]
  have hηU : MapsTo η (Icc (-T) T) U := fun t ht => hRU (shell_subset_ball (hη.in_shell t ht))
  have hγU : MapsTo γ (Icc (-T) T) U := fun t ht => hRU (hγb t ht)
  have hηc : ContinuousOn η (Icc (-T) T) := fun t ht => (hη.hasDeriv_γ t ht).continuousWithinAt
  have hη'c : ContinuousOn η' (Icc (-T) T) := fun t ht =>
    (hη.hasDeriv_γ' t ht).continuousWithinAt
  have hγc : ContinuousOn γ (Icc (-T) T) := fun t ht => (hγ t ht).continuousWithinAt
  have hGc : ContinuousOn G U := hG.continuousOn
  have hd : ∀ t ∈ Icc (-T) T, ∀ a b : 𝔼, HasFDerivAt (coef G a b) (DG (η t) a b) (η t) :=
    fun t ht a b => hdG _ (hηU ht) a b
  have hγi : IntervalIntegrable (fun t => G (γ t) (γ' t) (γ' t)) volume (-T) T :=
    (((hGc.comp hγc hγU).clm_apply hγ'c).clm_apply hγ'c).intervalIntegrable_of_Icc hT
  have hDGc : ContinuousOn (fun t => fderiv ℝ (coef G (η' t) (η' t)) (η t) (γ t - η t))
      (Icc (-T) T) := continuousOn_fderiv_coef hU hG hηc hηU hη'c hη'c (hγc.sub hηc)
  have hDGi : IntervalIntegrable (fun t => DG (η t) (η' t) (η' t) (γ t - η t)) volume (-T) T :=
    (hDGc.congr fun t ht => by simp only [(hd t ht _ _).fderiv]).intervalIntegrable_of_Icc hT
  exact energy_comparison_unit hη (fun t _ a b => hsG _ a b) hd (hGc.comp hηc hηU)
    (fun p q x hx => coef_differentiableAt hU hG p q (hRU hx))
    (fun p q x hx => fderiv_coef_differentiableAt hU hG p q (hRU hx)) hco hM hM₂ hγ hγ'c hγb
    (fun t ht => ⟨unit_speed_le hη hco hB0 hB ht, hγB t ht⟩) hlo hhi hγi hDGi hsmall

/-- Unit-speed energy: `∫ g(γ)(γ', γ') = 2T`. -/
lemma unit_energy {g : Form3D} {Dg : 𝔼 → 𝔼 → 𝔼 → 𝔼 →L[ℝ] ℝ} {γ γ' γ'' : ℝ → 𝔼} {r₀ R T : ℝ}
    (hγ : IsUnitShellGeodesic3D g Dg γ γ' γ'' r₀ R T) :
    ∫ t in (-T)..T, g (γ t) (γ' t) (γ' t) = 2 * T := by
  have hT : -T ≤ T := by linarith [hγ.hτ]
  rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ))
      fun t ht => hγ.unit t (by rwa [uIcc_of_le hT] at ht),
    intervalIntegral.integral_const, smul_eq_mul, mul_one]
  ring

/-- **Signs of the lens energy** (rung A1b-S2): for a unit `g₁`-chord `γ` and a unit
`G`-geodesic `η` with the same end points and the same time `2T`, `T` small, the `G`-energy of `γ`
is at least its `g₁`-energy and the `g₁`-energy of `η` is at least its `G`-energy. -/
theorem lens_energy_signs {g₁ G : Form3D} {Dg₁ DG : 𝔼 → 𝔼 → 𝔼 → 𝔼 →L[ℝ] ℝ}
    {γ γ' γ'' η η' η'' : ℝ → 𝔼} {r₀ r₀' R T c₀ M M₂ B : ℝ}
    (hU : IsOpen U) (hRU : Metric.closedBall (0 : 𝔼) R ⊆ U)
    (hg₁ : ContDiffOn ℝ ∞ g₁ U) (hs₁ : IsSymmForm g₁)
    (hd₁ : ∀ x ∈ U, ∀ a b : 𝔼, HasFDerivAt (fun y => g₁ y a b) (Dg₁ x a b) x)
    (hc₁ : CoerciveOnBall g₁ c₀ R)
    (hM₁ : ∀ p q : 𝔼, ∀ x ∈ Metric.closedBall (0 : 𝔼) R,
      ‖fderiv ℝ (coef g₁ p q) x‖ ≤ M * ‖p‖ * ‖q‖)
    (hM₂₁ : ∀ p q : 𝔼, ∀ x ∈ Metric.closedBall (0 : 𝔼) R,
      ‖fderiv ℝ (fderiv ℝ (coef g₁ p q)) x‖ ≤ M₂ * ‖p‖ * ‖q‖)
    (hG : ContDiffOn ℝ ∞ G U) (hsG : IsSymmForm G)
    (hdG : ∀ x ∈ U, ∀ a b : 𝔼, HasFDerivAt (fun y => G y a b) (DG x a b) x)
    (hcG : CoerciveOnBall G c₀ R)
    (hMG : ∀ p q : 𝔼, ∀ x ∈ Metric.closedBall (0 : 𝔼) R,
      ‖fderiv ℝ (coef G p q) x‖ ≤ M * ‖p‖ * ‖q‖)
    (hM₂G : ∀ p q : 𝔼, ∀ x ∈ Metric.closedBall (0 : 𝔼) R,
      ‖fderiv ℝ (fderiv ℝ (coef G p q)) x‖ ≤ M₂ * ‖p‖ * ‖q‖)
    (hγ : IsUnitShellGeodesic3D g₁ Dg₁ γ γ' γ'' r₀ R T)
    (hη : IsUnitShellGeodesic3D G DG η η' η'' r₀' R T)
    (hl : γ (-T) = η (-T)) (hr : γ T = η T) (hB0 : 0 ≤ B) (hB : 1 / c₀ ≤ B ^ 2)
    (hsmall : 4 * T ^ 2 * (36 * M ^ 2 * B ^ 2 / c₀ + 9 * M₂ * B ^ 2) ≤ c₀) :
    ∫ t in (-T)..T, g₁ (γ t) (γ' t) (γ' t) ≤ ∫ t in (-T)..T, G (γ t) (γ' t) (γ' t) ∧
      ∫ t in (-T)..T, G (η t) (η' t) (η' t) ≤ ∫ t in (-T)..T, g₁ (η t) (η' t) (η' t) := by
  have hγc' : ContinuousOn γ' (Icc (-T) T) := fun t ht => (hγ.hasDeriv_γ' t ht).continuousWithinAt
  have hηc' : ContinuousOn η' (Icc (-T) T) := fun t ht => (hη.hasDeriv_γ' t ht).continuousWithinAt
  have h1 := energy_comparison_smooth hU hRU hG hsG hdG hcG hMG hM₂G hη hγ.hasDeriv_γ hγc'
    (fun t ht => shell_subset_ball (hγ.in_shell t ht)) hB0 hB
    (fun t ht => unit_speed_le hγ hc₁ hB0 hB ht) hl hr hsmall
  have h2 := energy_comparison_smooth hU hRU hg₁ hs₁ hd₁ hc₁ hM₁ hM₂₁ hγ hη.hasDeriv_γ hηc'
    (fun t ht => shell_subset_ball (hη.in_shell t ht)) hB0 hB
    (fun t ht => unit_speed_le hη hcG hB0 hB ht) hl.symm hr.symm hsmall
  rw [unit_energy hγ]
  rw [unit_energy hη]
  exact ⟨h1, h2⟩

/-- **A unit geodesic cannot stay on a strictly convex sphere**: some point of it lies strictly
inside. If `‖η‖ ≡ R`, then `⟪η, η'⟫ ≡ 0` and its derivative `‖η'‖² + ⟪η, η''⟫` vanishes at `0`,
against `BoundaryStrictlyConvex`. -/
lemma geodesic_leaves_sphere {G : Form3D} {DG : DForm3D} {η η' η'' : ℝ → 𝔼} {r₀ R T : ℝ}
    (hη : IsUnitShellGeodesic3D G DG η η' η'' r₀ R T) (hconv : BoundaryStrictlyConvex G DG R) :
    ∃ t ∈ Icc (-T) T, ‖η t‖ < R := by
  by_contra hcon
  push Not at hcon
  have hT := hη.hτ
  have heq : ∀ t ∈ Icc (-T) T, ‖η t‖ = R := fun t ht =>
    le_antisymm (hη.in_shell t ht).2 (hcon t ht)
  have hda : ∀ t ∈ Ioo (-T) T, HasDerivAt η (η' t) t := fun t ht =>
    (hη.hasDeriv_γ t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hdb : ∀ t ∈ Ioo (-T) T, HasDerivAt η' (η'' t) t := fun t ht =>
    (hη.hasDeriv_γ' t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hIoo : ∀ t ∈ Ioo (-T) T, inner ℝ (η t) (η' t) = 0 := by
    intro t ht
    have hd := (hda t ht).norm_sq
    have hev : (fun s => ‖η s‖ ^ 2) =ᶠ[𝓝 t] fun _ => R ^ 2 :=
      Filter.eventually_of_mem (Icc_mem_nhds ht.1 ht.2) fun s hs => by simp only [heq s hs]
    have hc := (hasDerivAt_const t (R ^ 2)).congr_of_eventuallyEq hev
    have := hd.unique hc
    linarith
  have h0 : (0 : ℝ) ∈ Ioo (-T) T := ⟨by linarith, hT⟩
  have hd2 := HasDerivAt.inner ℝ (hda 0 h0) (hdb 0 h0)
  have hev2 : (fun s => inner ℝ (η s) (η' s)) =ᶠ[𝓝 0] fun _ => (0 : ℝ) :=
    Filter.eventually_of_mem (Ioo_mem_nhds h0.1 h0.2) hIoo
  have hc2 := (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev2
  have hzero := hd2.unique hc2
  have h0' := Ioo_subset_Icc_self h0
  have hcv := hconv (η 0) (η' 0) (η'' 0) (heq 0 h0') (hIoo 0 h0) (hη.unit 0 h0') (hη.ode 0 h0')
  rw [real_inner_self_eq_norm_sq] at hzero
  linarith

/-- **Strict positivity of the defect integral** along a unit geodesic of a metric for which
`S_R` is strictly convex, once the integrand is at least `(m / 2) d^k` (`d = R - ‖ζ‖`). -/
lemma defect_integral_pos {h : Form3D} {Dh : DForm3D} {ζ ζ' ζ'' : ℝ → 𝔼} {r R T m : ℝ} {k : ℕ}
    (hζ : IsUnitShellGeodesic3D h Dh ζ ζ' ζ'' r R T) (hconv : BoundaryStrictlyConvex h Dh R)
    {Q : ℝ → ℝ} (hQc : ContinuousOn Q (Icc (-T) T)) (hm : 0 < m)
    (hQ : ∀ t ∈ Icc (-T) T, m / 2 * (R - ‖ζ t‖) ^ k ≤ Q t) :
    0 < ∫ t in (-T)..T, Q t := by
  have hT := hζ.hτ
  obtain ⟨t₀, ht₀, hlt⟩ := geodesic_leaves_sphere hζ hconv
  refine intervalIntegral.integral_pos (by linarith) hQc (fun t ht => ?_) ⟨t₀, ht₀, ?_⟩
  · have ht' := Ioc_subset_Icc_self ht
    have hd : 0 ≤ R - ‖ζ t‖ := by linarith [(hζ.in_shell t ht').2]
    exact le_trans (by positivity) (hQ t ht')
  · have hd : 0 < R - ‖ζ t₀‖ := by linarith
    exact lt_of_lt_of_le (by positivity) (hQ t₀ ht₀)

/-- `|Dg|` bound on the ball from the `C¹` bound of the coefficients. -/
lemma derivBound_of_coef {g : Form3D} {Dg : DForm3D} {M R : ℝ}
    (hRU : Metric.closedBall (0 : 𝔼) R ⊆ U)
    (hd : ∀ x ∈ U, ∀ a b : 𝔼, HasFDerivAt (fun y => g y a b) (Dg x a b) x)
    (hM : ∀ p q : 𝔼, ∀ x ∈ Metric.closedBall (0 : 𝔼) R,
      ‖fderiv ℝ (coef g p q) x‖ ≤ M * ‖p‖ * ‖q‖) : DerivBoundOnBall Dg M R := by
  intro z hz a b d
  have hzb : z ∈ Metric.closedBall (0 : 𝔼) R := by simpa using hz
  have e : Dg z a b = fderiv ℝ (coef g a b) z := ((hd z (hRU hzb) a b).fderiv).symm
  rw [e, ← Real.norm_eq_abs]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (hM a b z hzb) (norm_nonneg _))

/-- Closeness of `η` (same ends as `γ`) to the entry point and entry velocity of `γ`. -/
lemma chord_close {g₁ G : Form3D} {Dg₁ DG : DForm3D} {γ γ' γ'' η η' η'' : ℝ → 𝔼}
    {r₀ r₀' R T c₀ M B : ℝ} (p₀ u : 𝔼)
    (hγ : IsUnitShellGeodesic3D g₁ Dg₁ γ γ' γ'' r₀ R T)
    (hη : IsUnitShellGeodesic3D G DG η η' η'' r₀' R T)
    (hc₁ : CoerciveOnBall g₁ c₀ R) (hcG : CoerciveOnBall G c₀ R)
    (hM₁ : DerivBoundOnBall Dg₁ M R) (hMG : DerivBoundOnBall DG M R)
    (hl : γ (-T) = η (-T)) (hr : γ T = η T) (hB0 : 0 ≤ B) (hB : 1 / c₀ ≤ B ^ 2)
    {t : ℝ} (ht : t ∈ Icc (-T) T) :
    ‖η t - p₀‖ ≤ 2 * T * B + ‖γ (-T) - p₀‖ ∧
      ‖η' t - u‖ ≤ 6 * (3 * |M| / (2 * c₀ ^ 2)) * T + ‖γ' (-T) - u‖ := by
  set A := 3 * |M| / (2 * c₀ ^ 2)
  have hT := hη.hτ
  have hmv1 := norm_image_sub_le_of_norm_deriv_le_segment' hη.hasDeriv_γ
    (fun s hs => unit_speed_le hη hcG hB0 hB (Ico_subset_Icc_self hs)) t ht
  have hmv2 := norm_image_sub_le_of_norm_deriv_le_segment' hη.hasDeriv_γ'
    (fun s hs => (unit_geod_bounds hη hcG hMG (Ico_subset_Icc_self hs)).2) t ht
  have hent := entry_velocity_close hγ hη hc₁ hcG hM₁ hMG hl hr
  have hA : 0 ≤ A := by positivity
  have ht2 : t - -T ≤ 2 * T := by linarith [ht.2]
  constructor
  · calc ‖η t - p₀‖ = ‖(η t - η (-T)) + (γ (-T) - p₀)‖ := by rw [hl]; congr 1; abel
      _ ≤ ‖η t - η (-T)‖ + ‖γ (-T) - p₀‖ := norm_add_le _ _
      _ ≤ 2 * T * B + ‖γ (-T) - p₀‖ := by nlinarith
  · calc ‖η' t - u‖ = ‖(η' t - η' (-T)) + (η' (-T) - γ' (-T)) + (γ' (-T) - u)‖ := by
          congr 1; abel
      _ ≤ ‖η' t - η' (-T)‖ + ‖η' (-T) - γ' (-T)‖ + ‖γ' (-T) - u‖ :=
          (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
      _ ≤ 6 * A * T + ‖γ' (-T) - u‖ := by nlinarith

lemma ev_lt_of_continuous {f : ℝ → ℝ} (hf : Continuous f) (h0 : f 0 = 0) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), f ε < c := by
  have := hf.tendsto 0
  rw [h0] at this
  exact this.eventually (gt_mem_nhds hc)

/-- **A short lens pair near a boundary direction** (setup of the sign step): for `p₀ ∈ S_R`,
a unit `g₁`-tangent `u` and `ρ > 0` there are a unit `g₁`-chord `γ` and the unit `G`-geodesic
`η` given by the lens data, both `ρ`-close to `(p₀, u)` on `[-T, T]`, with
`E_{g₁}(γ) ≤ E_G(γ)` and `E_G(η) ≤ E_{g₁}(η)`. -/
theorem lens_chord_pair {g₁ G : Form3D} {Dg₁ DG : DForm3D} {r₀ R c₁ cG ρ T₀ : ℝ}
    (hU : IsOpen U) (hRU : Metric.closedBall (0 : 𝔼) R ⊆ U)
    (hg₁ : ContDiffOn ℝ ∞ g₁ U) (hs₁ : IsSymmForm g₁)
    (hd₁ : ∀ x ∈ U, ∀ a b : 𝔼, HasFDerivAt (fun y => g₁ y a b) (Dg₁ x a b) x)
    (hc₁ : CoerciveOnBall g₁ c₁ R)
    (hG : ContDiffOn ℝ ∞ G U) (hsG : IsSymmForm G)
    (hdG : ∀ x ∈ U, ∀ a b : 𝔼, HasFDerivAt (fun y => G y a b) (DG x a b) x)
    (hcG : CoerciveOnBall G cG R)
    (hT₀ : 0 < T₀) (hlens : SameLensCovectorShort g₁ G Dg₁ DG r₀ R T₀)
    (hshort : ShortChords g₁ Dg₁ r₀ R)
    {p₀ u : 𝔼} (hp₀ : ‖p₀‖ = R) (hu : inner ℝ u p₀ = 0) (hu1 : g₁ p₀ u u = 1) (hρ : 0 < ρ) :
    ∃ (γ γ' γ'' η η' η'' : ℝ → 𝔼) (T : ℝ), IsUnitShellGeodesic3D g₁ Dg₁ γ γ' γ'' r₀ R T ∧
      IsUnitShellGeodesic3D G DG η η' η'' 0 R T ∧
      (∫ t in (-T)..T, g₁ (γ t) (γ' t) (γ' t) ≤ ∫ t in (-T)..T, G (γ t) (γ' t) (γ' t)) ∧
      (∫ t in (-T)..T, G (η t) (η' t) (η' t) ≤ ∫ t in (-T)..T, g₁ (η t) (η' t) (η' t)) ∧
      ∀ t ∈ Icc (-T) T, ‖γ t - p₀‖ < ρ ∧ ‖γ' t - u‖ < ρ ∧ ‖η t - p₀‖ < ρ ∧ ‖η' t - u‖ < ρ := by
  obtain ⟨M1, M21, hM1, hM21⟩ := exists_coef_bounds hU hg₁ hRU
  obtain ⟨MG, M2G, hMG, hM2G⟩ := exists_coef_bounds hU hG hRU
  set M := max M1 MG
  set M₂ := max M21 M2G
  have hM1' : ∀ p q : 𝔼, ∀ x ∈ Metric.closedBall (0 : 𝔼) R,
      ‖fderiv ℝ (coef g₁ p q) x‖ ≤ M * ‖p‖ * ‖q‖ := fun p q x hx =>
    (hM1 p q x hx).trans (by gcongr; exact le_max_left _ _)
  have hMG' : ∀ p q : 𝔼, ∀ x ∈ Metric.closedBall (0 : 𝔼) R,
      ‖fderiv ℝ (coef G p q) x‖ ≤ M * ‖p‖ * ‖q‖ := fun p q x hx =>
    (hMG p q x hx).trans (by gcongr; exact le_max_right _ _)
  have hM21' : ∀ p q : 𝔼, ∀ x ∈ Metric.closedBall (0 : 𝔼) R,
      ‖fderiv ℝ (fderiv ℝ (coef g₁ p q)) x‖ ≤ M₂ * ‖p‖ * ‖q‖ := fun p q x hx =>
    (hM21 p q x hx).trans (by gcongr; exact le_max_left _ _)
  have hM2G' : ∀ p q : 𝔼, ∀ x ∈ Metric.closedBall (0 : 𝔼) R,
      ‖fderiv ℝ (fderiv ℝ (coef G p q)) x‖ ≤ M₂ * ‖p‖ * ‖q‖ := fun p q x hx =>
    (hM2G p q x hx).trans (by gcongr; exact le_max_right _ _)
  set c₀ := min c₁ cG
  have hc0 : 0 < c₀ := lt_min hc₁.1 hcG.1
  have hc₁' : CoerciveOnBall g₁ c₀ R := ⟨hc0, fun z hz v =>
    le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)) (hc₁.2 z hz v)⟩
  have hcG' : CoerciveOnBall G c₀ R := ⟨hc0, fun z hz v =>
    le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)) (hcG.2 z hz v)⟩
  set B := Real.sqrt (1 / c₀)
  have hB0 : 0 ≤ B := Real.sqrt_nonneg _
  have hB : 1 / c₀ ≤ B ^ 2 := (Real.sq_sqrt (by positivity)).ge
  have hDM₁ := derivBound_of_coef hRU hd₁ hM1'
  have hDMG := derivBound_of_coef hRU hdG hMG'
  set A := 3 * |M| / (2 * c₀ ^ 2)
  have hA : 0 ≤ A := by positivity
  set K := 36 * M ^ 2 * B ^ 2 / c₀ + 9 * M₂ * B ^ 2
  have key : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ (ε * (2 * B + 1) < ρ ∧ ε * (6 * A + 1) < ρ ∧
      4 * ε ^ 2 * |K| < c₀ ∧ ε < T₀) := by
    refine (eventually_mem_nhdsWithin.mono fun ε hε => hε).and ?_
    refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
    refine (ev_lt_of_continuous (by fun_prop) (by simp) hρ).and
      ((ev_lt_of_continuous (by fun_prop) (by simp) hρ).and
        ((ev_lt_of_continuous (by fun_prop) (by simp) hc0).and
          (ev_lt_of_continuous (f := fun ε : ℝ => ε) (by fun_prop) (by simp) hT₀)))
  obtain ⟨ε, hε0, h1, h2, h3, h4⟩ := key.exists
  obtain ⟨γ, γ', γ'', T, hγ, hγa, hγb, hzp, hup, hTε⟩ := hshort p₀ u hp₀ hu hu1 ε hε0
  obtain ⟨η, η', η'', hη, hl, hr, -, -⟩ := hlens γ γ' γ'' T (hTε.trans h4) hγ hγa hγb
  have hT0 := hγ.hτ
  have hsmall : 4 * T ^ 2 * K ≤ c₀ := by
    have hT2 : T ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ hT0.le hTε.le 2
    have hK1 : 4 * T ^ 2 * K ≤ 4 * T ^ 2 * |K| :=
      mul_le_mul_of_nonneg_left (le_abs_self K) (by positivity)
    have hK2 : 4 * T ^ 2 * |K| ≤ 4 * ε ^ 2 * |K| :=
      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg K)
    linarith
  obtain ⟨hs1, hs2⟩ := lens_energy_signs hU hRU hg₁ hs₁ hd₁ hc₁' hM1' hM21' hG hsG hdG hcG' hMG'
    hM2G' hγ hη hl hr hB0 hB hsmall
  refine ⟨γ, γ', γ'', η, η', η'', T, hγ, hη, hs1, hs2, fun t ht => ?_⟩
  obtain ⟨a1, a2⟩ := chord_close p₀ u hγ hη hc₁' hcG' hDM₁ hDMG hl hr hB0 hB ht
  obtain ⟨b1, b2⟩ := chord_close p₀ u hγ hγ hc₁' hc₁' hDM₁ hDM₁ rfl rfl hB0 hB ht
  have e1 : 2 * T * B ≤ 2 * ε * B :=
    mul_le_mul_of_nonneg_right (by linarith) hB0
  have e2 : 6 * A * T ≤ 6 * A * ε := mul_le_mul_of_nonneg_left hTε.le (by positivity)
  have f1 : ε * (2 * B + 1) = 2 * ε * B + ε := by ring
  have f2 : ε * (6 * A + 1) = 6 * A * ε + ε := by ring
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma depth_floor {m C d : ℝ} {k : ℕ} (hm : 0 < m) (hd0 : 0 ≤ d)
    (hd : d < m / (2 * (|C| + 1))) : m / 2 * d ^ k ≤ m * d ^ k - C * d ^ (k + 1) := by
  have hC1 : 0 < |C| + 1 := by positivity
  have hCd : C * d ≤ m / 2 := by
    have h1 : C * d ≤ |C| * d := mul_le_mul_of_nonneg_right (le_abs_self C) hd0
    have h2 : |C| * d ≤ (|C| + 1) * d := mul_le_mul_of_nonneg_right (by linarith) hd0
    have h3 : (|C| + 1) * d ≤ (|C| + 1) * (m / (2 * (|C| + 1))) :=
      mul_le_mul_of_nonneg_left hd.le hC1.le
    have h4 : (|C| + 1) * (m / (2 * (|C| + 1))) = m / 2 := by field_simp
    linarith
  have hdk : 0 ≤ d ^ k := by positivity
  have e : m * d ^ k - C * d ^ (k + 1) = d ^ k * (m - C * d) := by ring
  rw [e]
  nlinarith

lemma depth_le {z p₀ : 𝔼} {R : ℝ} (hp₀ : ‖p₀‖ = R) : R - ‖z‖ ≤ ‖z - p₀‖ := by
  rw [← hp₀, norm_sub_rev]; exact norm_sub_norm_le _ _

/-- **Sign step, positive case** (rung A1b-S): near a boundary direction `(p₀, u)` the defect
`q = G - g₁` cannot be bounded below by `m d^k - C d^(k+1)` with `m > 0`. Lens data give the
`G`-geodesic `η` along a short `g₁`-chord; `E_G(η) ≤ E_{g₁}(η)` (rung E), but `∫_η q > 0` since
`η` dips inside (convexity of `S_R` for `G`). -/
theorem sign_step_pos {g₁ G : Form3D} {Dg₁ DG : DForm3D} {r₀ R c₁ cG ρ m C T₀ : ℝ} {k : ℕ}
    (hU : IsOpen U) (hRU : Metric.closedBall (0 : 𝔼) R ⊆ U)
    (hg₁ : ContDiffOn ℝ ∞ g₁ U) (hs₁ : IsSymmForm g₁)
    (hd₁ : ∀ x ∈ U, ∀ a b : 𝔼, HasFDerivAt (fun y => g₁ y a b) (Dg₁ x a b) x)
    (hc₁ : CoerciveOnBall g₁ c₁ R)
    (hG : ContDiffOn ℝ ∞ G U) (hsG : IsSymmForm G)
    (hdG : ∀ x ∈ U, ∀ a b : 𝔼, HasFDerivAt (fun y => G y a b) (DG x a b) x)
    (hcG : CoerciveOnBall G cG R)
    (hT₀ : 0 < T₀) (hlens : SameLensCovectorShort g₁ G Dg₁ DG r₀ R T₀)
    (hshort : ShortChords g₁ Dg₁ r₀ R)
    (hconv : BoundaryStrictlyConvex G DG R)
    {p₀ u : 𝔼} (hp₀ : ‖p₀‖ = R) (hu : inner ℝ u p₀ = 0) (hu1 : g₁ p₀ u u = 1)
    (hm : 0 < m) (hρ : 0 < ρ)
    (hq : ∀ z : 𝔼, ‖z‖ ≤ R → ‖z - p₀‖ < ρ → ∀ v : 𝔼, ‖v - u‖ < ρ →
      m * (R - ‖z‖) ^ k - C * (R - ‖z‖) ^ (k + 1) ≤ G z v v - g₁ z v v) : False := by
  have hρ₁ : 0 < min ρ (m / (2 * (|C| + 1))) := lt_min hρ (by positivity)
  obtain ⟨γ, γ', γ'', η, η', η'', T, hγ, hη, -, hs2, hclose⟩ :=
    lens_chord_pair hU hRU hg₁ hs₁ hd₁ hc₁ hG hsG hdG hcG hT₀ hlens hshort hp₀ hu hu1 hρ₁
  have hT : -T ≤ T := by linarith [hη.hτ]
  have hηU : MapsTo η (Icc (-T) T) U := fun t ht => hRU (shell_subset_ball (hη.in_shell t ht))
  have hηc : ContinuousOn η (Icc (-T) T) := fun t ht => (hη.hasDeriv_γ t ht).continuousWithinAt
  have hη'c : ContinuousOn η' (Icc (-T) T) := fun t ht =>
    (hη.hasDeriv_γ' t ht).continuousWithinAt
  have hGc : ContinuousOn (fun t => G (η t) (η' t) (η' t)) (Icc (-T) T) :=
    ((hG.continuousOn.comp hηc hηU).clm_apply hη'c).clm_apply hη'c
  have hg₁c : ContinuousOn (fun t => g₁ (η t) (η' t) (η' t)) (Icc (-T) T) :=
    ((hg₁.continuousOn.comp hηc hηU).clm_apply hη'c).clm_apply hη'c
  have hpos := defect_integral_pos (k := k) hη hconv (hGc.sub hg₁c) hm fun t ht => by
    obtain ⟨-, -, h3, h4⟩ := hclose t ht
    have hb : ‖η t‖ ≤ R := (hη.in_shell t ht).2
    have hd := depth_le (z := η t) hp₀
    have := hq (η t) hb (lt_of_lt_of_le h3 (min_le_left _ _)) (η' t)
      (lt_of_lt_of_le h4 (min_le_left _ _))
    have hfl := depth_floor (k := k) (C := C) hm (by linarith)
      (lt_of_le_of_lt hd (lt_of_lt_of_le h3 (min_le_right _ _)))
    simp only [Pi.sub_apply]
    linarith
  simp only [Pi.sub_apply] at hpos
  rw [intervalIntegral.integral_sub (hGc.intervalIntegrable_of_Icc hT)
    (hg₁c.intervalIntegrable_of_Icc hT)] at hpos
  linarith

/-- **Sign step, negative case**: the mirror bound `q ≤ -(m d^k) + C d^(k+1)` is impossible
too, now along the `g₁`-chord `γ` (`E_{g₁}(γ) ≤ E_G(γ)`, convexity of `S_R` for `g₁`). -/
theorem sign_step_neg {g₁ G : Form3D} {Dg₁ DG : DForm3D} {r₀ R c₁ cG ρ m C T₀ : ℝ} {k : ℕ}
    (hU : IsOpen U) (hRU : Metric.closedBall (0 : 𝔼) R ⊆ U)
    (hg₁ : ContDiffOn ℝ ∞ g₁ U) (hs₁ : IsSymmForm g₁)
    (hd₁ : ∀ x ∈ U, ∀ a b : 𝔼, HasFDerivAt (fun y => g₁ y a b) (Dg₁ x a b) x)
    (hc₁ : CoerciveOnBall g₁ c₁ R)
    (hG : ContDiffOn ℝ ∞ G U) (hsG : IsSymmForm G)
    (hdG : ∀ x ∈ U, ∀ a b : 𝔼, HasFDerivAt (fun y => G y a b) (DG x a b) x)
    (hcG : CoerciveOnBall G cG R)
    (hT₀ : 0 < T₀) (hlens : SameLensCovectorShort g₁ G Dg₁ DG r₀ R T₀)
    (hshort : ShortChords g₁ Dg₁ r₀ R)
    (hconv₁ : BoundaryStrictlyConvex g₁ Dg₁ R)
    {p₀ u : 𝔼} (hp₀ : ‖p₀‖ = R) (hu : inner ℝ u p₀ = 0) (hu1 : g₁ p₀ u u = 1)
    (hm : 0 < m) (hρ : 0 < ρ)
    (hq : ∀ z : 𝔼, ‖z‖ ≤ R → ‖z - p₀‖ < ρ → ∀ v : 𝔼, ‖v - u‖ < ρ →
      G z v v - g₁ z v v ≤ -(m * (R - ‖z‖) ^ k) + C * (R - ‖z‖) ^ (k + 1)) : False := by
  have hρ₁ : 0 < min ρ (m / (2 * (|C| + 1))) := lt_min hρ (by positivity)
  obtain ⟨γ, γ', γ'', η, η', η'', T, hγ, hη, hs1, -, hclose⟩ :=
    lens_chord_pair hU hRU hg₁ hs₁ hd₁ hc₁ hG hsG hdG hcG hT₀ hlens hshort hp₀ hu hu1 hρ₁
  have hT : -T ≤ T := by linarith [hγ.hτ]
  have hγU : MapsTo γ (Icc (-T) T) U := fun t ht => hRU (shell_subset_ball (hγ.in_shell t ht))
  have hγc : ContinuousOn γ (Icc (-T) T) := fun t ht => (hγ.hasDeriv_γ t ht).continuousWithinAt
  have hγ'c : ContinuousOn γ' (Icc (-T) T) := fun t ht =>
    (hγ.hasDeriv_γ' t ht).continuousWithinAt
  have hGc : ContinuousOn (fun t => G (γ t) (γ' t) (γ' t)) (Icc (-T) T) :=
    ((hG.continuousOn.comp hγc hγU).clm_apply hγ'c).clm_apply hγ'c
  have hg₁c : ContinuousOn (fun t => g₁ (γ t) (γ' t) (γ' t)) (Icc (-T) T) :=
    ((hg₁.continuousOn.comp hγc hγU).clm_apply hγ'c).clm_apply hγ'c
  have hpos := defect_integral_pos (k := k) hγ hconv₁ (hg₁c.sub hGc) hm fun t ht => by
    obtain ⟨h1, h2, -, -⟩ := hclose t ht
    have hb : ‖γ t‖ ≤ R := (hγ.in_shell t ht).2
    have hd := depth_le (z := γ t) hp₀
    have := hq (γ t) hb (lt_of_lt_of_le h1 (min_le_left _ _)) (γ' t)
      (lt_of_lt_of_le h2 (min_le_left _ _))
    have hfl := depth_floor (k := k) (C := C) hm (by linarith)
      (lt_of_le_of_lt hd (lt_of_lt_of_le h1 (min_le_right _ _)))
    simp only [Pi.sub_apply]
    linarith
  simp only [Pi.sub_apply] at hpos
  rw [intervalIntegral.integral_sub (hg₁c.intervalIntegrable_of_Icc hT)
    (hGc.intervalIntegrable_of_Icc hT)] at hpos
  linarith

end MathlibExt.Analysis.Scattering.LensJetSign3D
