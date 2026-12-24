/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.BoxC2Dense3D

/-!
# Multiplication by a smooth cutoff on `H¹(Q_L)` (AH97b rung 2a)

For `χ ∈ C²` with `χ, ∇χ` bounded, the jet map `(u, g) ↦ (χ u, χ g + u ∇χ)` acts on
`H¹(Q_L) = H1Box3 L` (`cutH1`). It is Lipschitz (`dist_cutH1_le`), agrees with multiplication
on `C¹` functions (`cutH1_embH1`), preserves `H¹₀(Q_L)` (`cutH1_mem_H10Box3`), and sends ALL of
`H¹(Q_L)` into `H¹₀(Q_L)` when `χ` vanishes on `∂Q_L` (`cutH1_mem_H10Box3_of_vanishes`, via the
density of `C²` functions, `BoxC2Dense3D.boxC2Dense`).

The weak-gradient identity for `χ U` is the identity for `U` with the test `χ φ`.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.BoxCutoffMul3D

open MeasureTheory Filter Topology Real
open scoped RealInnerProductSpace
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.HabermanW13DtNLink3D
open MathlibExt.Analysis.Scattering.BoxC2Dense3D

local notation "E4" => EuclideanSpace ℝ (Fin 4)

/-! ## Section 1: the pointwise jet map -/

/-- The cutoff jet map at `x`: `(a₀, a₁, a₂, a₃) ↦ (χ a₀, χ aⱼ + ∂ⱼχ a₀)`. -/
noncomputable def cutVec (χ : R3 → ℝ) (x : R3) (a : E4) : E4 :=
  WithLp.toLp 2 (fun k : Fin 4 =>
    Fin.cases (χ x * a 0) (fun j : Fin 3 => χ x * a j.succ + gradVec χ x j * a 0) k)

@[simp] theorem cutVec_zero (χ : R3 → ℝ) (x : R3) (a : E4) :
    cutVec χ x a 0 = χ x * a 0 := rfl

@[simp] theorem cutVec_succ (χ : R3 → ℝ) (x : R3) (a : E4) (j : Fin 3) :
    cutVec χ x a j.succ = χ x * a j.succ + gradVec χ x j * a 0 := rfl

theorem cutVec_sub (χ : R3 → ℝ) (x : R3) (a b : E4) :
    cutVec χ x (a - b) = cutVec χ x a - cutVec χ x b := by
  ext k
  refine Fin.cases ?_ (fun j => ?_) k
  · simp only [cutVec_zero, PiLp.sub_apply]; ring
  · simp only [cutVec_succ, PiLp.sub_apply]; ring

theorem abs_apply_le_norm (a : E4) (k : Fin 4) : |a k| ≤ ‖a‖ := by
  have := PiLp.norm_apply_le a k
  rwa [Real.norm_eq_abs] at this

/-- The pointwise bound `‖cutVec χ x a‖ ≤ 4 M ‖a‖` when `|χ|, |∂ⱼχ| ≤ M`. -/
theorem norm_cutVec_le {χ : R3 → ℝ} {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ x, |χ x| ≤ M)
    (hMg : ∀ x j, |gradVec χ x j| ≤ M) (x : R3) (a : E4) :
    ‖cutVec χ x a‖ ≤ 4 * M * ‖a‖ := by
  have hcomp : ∀ k : Fin 4, |cutVec χ x a k| ≤ 2 * M * ‖a‖ := by
    intro k
    refine Fin.cases ?_ (fun j => ?_) k
    · rw [cutVec_zero, abs_mul]
      nlinarith [hM x, abs_apply_le_norm a 0, abs_nonneg (χ x), abs_nonneg (a 0), norm_nonneg a]
    · rw [cutVec_succ]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      nlinarith [hM x, hMg x j, abs_apply_le_norm a j.succ, abs_apply_le_norm a 0,
        abs_nonneg (χ x), abs_nonneg (a 0), abs_nonneg (a j.succ), abs_nonneg (gradVec χ x j),
        norm_nonneg a]
  have hB : 0 ≤ 2 * M * ‖a‖ := by positivity
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ k : Fin 4, ‖cutVec χ x a k‖ ^ 2 ≤ ∑ _k : Fin 4, (2 * M * ‖a‖) ^ 2 :=
    Finset.sum_le_sum fun k _ => by
      rw [Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hcomp k) 2
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  calc Real.sqrt (∑ k : Fin 4, ‖cutVec χ x a k‖ ^ 2) ≤ Real.sqrt ((4 : ℕ) * (2 * M * ‖a‖) ^ 2) :=
        Real.sqrt_le_sqrt hsum
    _ = 4 * M * ‖a‖ := by
        rw [show ((4 : ℕ) : ℝ) * (2 * M * ‖a‖) ^ 2 = (4 * M * ‖a‖) ^ 2 by push_cast; ring]
        exact Real.sqrt_sq (by positivity)

theorem continuous_cutVec {χ : R3 → ℝ} (hχ : ContDiff ℝ 1 χ) :
    Continuous (fun p : R3 × E4 => cutVec χ p.1 p.2) := by
  unfold cutVec
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)
  have hproj : ∀ i : Fin 4, Continuous fun p : R3 × E4 => p.2 i := fun i =>
    (EuclideanSpace.proj i : E4 →L[ℝ] ℝ).continuous.comp continuous_snd
  refine Fin.cases ?_ (fun j => ?_) k
  · simp only [Fin.cases_zero]
    exact (hχ.continuous.comp continuous_fst).mul (hproj 0)
  · simp only [Fin.cases_succ]
    exact ((hχ.continuous.comp continuous_fst).mul (hproj j.succ)).add
      (((continuous_gradVec_coord_h1 hχ j).comp continuous_fst).mul (hproj 0))

/-- Product rule for `gradVec`. -/
theorem gradVec_mul {χ g : R3 → ℝ} (hχ : ContDiff ℝ 1 χ) (hg : ContDiff ℝ 1 g) (x : R3)
    (j : Fin 3) :
    gradVec (fun y => χ y * g y) x j = χ x * gradVec g x j + gradVec χ x j * g x := by
  unfold gradVec
  rw [fderiv_fun_mul ((hχ.differentiable one_ne_zero) x) ((hg.differentiable one_ne_zero) x)]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

theorem cutVec_jet4 {χ g : R3 → ℝ} (hχ : ContDiff ℝ 1 χ) (hg : ContDiff ℝ 1 g) (x : R3) :
    cutVec χ x (jet4 g x) = jet4 (fun y => χ y * g y) x := by
  ext k
  refine Fin.cases ?_ (fun j => ?_) k
  · simp [cutVec, jet4]
  · simp only [cutVec_succ]
    simp only [jet4, WithLp.ofLp_toLp, Fin.cases_zero, Fin.cases_succ]
    rw [gradVec_mul hχ hg x j]

/-! ## Section 2: the cutoff on `L²(Q_L; ℝ⁴)` and on `H¹(Q_L)` -/

/-- Standing assumptions on the cutoff: `C²`, with `|χ|, |∂ⱼχ| ≤ M`. -/
structure IsCut (χ : R3 → ℝ) (M : ℝ) : Prop where
  smooth : ContDiff ℝ 2 χ
  nonneg : 0 ≤ M
  bound : ∀ x, |χ x| ≤ M
  gbound : ∀ x j, |gradVec χ x j| ≤ M

variable {L : ℝ} {χ : R3 → ℝ} {M : ℝ}

theorem IsCut.c1 (hc : IsCut χ M) : ContDiff ℝ 1 χ := hc.smooth.of_le (by norm_num)

theorem memLp_cut (hc : IsCut χ M) (U : H1Ambient L) :
    MemLp (fun x => cutVec χ x (U x)) 2 (μBox3 L) := by
  refine MemLp.of_le ((Lp.memLp U).const_smul (4 * M)) ?_ ?_
  · exact (continuous_cutVec hc.c1).comp_aestronglyMeasurable₂ aestronglyMeasurable_id
      (Lp.aestronglyMeasurable U)
  · refine Eventually.of_forall fun x => ?_
    rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [hc.nonneg])]
    exact norm_cutVec_le hc.nonneg hc.bound hc.gbound x (U x)

/-- The cutoff acting on ambient jets. -/
noncomputable def cutLp (hc : IsCut χ M) (U : H1Ambient L) : H1Ambient L :=
  (memLp_cut hc U).toLp _

theorem cutLp_ae (hc : IsCut χ M) (U : H1Ambient L) :
    ∀ᵐ x ∂(μBox3 L), cutLp hc U x = cutVec χ x (U x) :=
  (memLp_cut hc U).coeFn_toLp

theorem norm_cutLp_sub_le (hc : IsCut χ M) (U V : H1Ambient L) :
    ‖cutLp hc U - cutLp hc V‖ ≤ 4 * M * ‖U - V‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [Lp.coeFn_sub (cutLp hc U) (cutLp hc V), Lp.coeFn_sub U V, cutLp_ae hc U,
    cutLp_ae hc V] with x h1 h2 h3 h4
  rw [h1, h2, Pi.sub_apply, Pi.sub_apply, h3, h4, ← cutVec_sub]
  exact norm_cutVec_le hc.nonneg hc.bound hc.gbound x _

/-- `χ φ` is `C²` and vanishes on `∂Q_L` when `φ` does. -/
theorem vanishes_mul_left {φ : R3 → ℝ} (hb : VanishesBoxBdryR L φ) :
    VanishesBoxBdryR L (fun y => χ y * φ y) := fun j y hy => by
  obtain ⟨h1, h2⟩ := hb j y hy
  exact ⟨by simp [h1], by simp [h2]⟩

theorem vanishes_mul_right {φ : R3 → ℝ} (hb : VanishesBoxBdryR L χ) :
    VanishesBoxBdryR L (fun y => χ y * φ y) := fun j y hy => by
  obtain ⟨h1, h2⟩ := hb j y hy
  exact ⟨by simp [h1], by simp [h2]⟩

theorem cutLp_mem (hc : IsCut χ M) (U : H1Box3 L) : cutLp hc (U : H1Ambient L) ∈ H1Box3 L := by
  intro φ hφ hb j
  rw [inner_ibpTestLp_eq L _ φ (hφ.of_le (by norm_num)) j]
  have hχφ : ContDiff ℝ 2 (fun y => χ y * φ y) := hc.smooth.mul hφ
  have hU := weak_identity U _ hχφ (vanishes_mul_left hb) j
  rw [← hU]
  refine integral_congr_ae ?_
  filter_upwards [cutLp_ae hc (U : H1Ambient L)] with x hx
  simp only [BoxC2Dense3D.cmp, hx, cutVec_zero, cutVec_succ]
  rw [gradVec_mul hc.c1 (hφ.of_le (by norm_num)) x j]
  ring

/-- **The cutoff on `H¹(Q_L)`.** -/
noncomputable def cutH1 (hc : IsCut χ M) (U : H1Box3 L) : H1Box3 L :=
  ⟨cutLp hc (U : H1Ambient L), cutLp_mem hc U⟩

theorem cutH1_ae (hc : IsCut χ M) (U : H1Box3 L) :
    ∀ᵐ x ∂(μBox3 L), (cutH1 hc U : H1Ambient L) x = cutVec χ x ((U : H1Ambient L) x) :=
  cutLp_ae hc _

theorem dist_cutH1_le (hc : IsCut χ M) (U V : H1Box3 L) :
    dist (cutH1 hc U) (cutH1 hc V) ≤ 4 * M * dist U V := by
  rw [dist_eq_norm, dist_eq_norm, ← Submodule.norm_coe, ← Submodule.norm_coe, Submodule.coe_sub,
    Submodule.coe_sub]
  exact norm_cutLp_sub_le hc _ _

theorem continuous_cutH1 (hc : IsCut χ M) : Continuous (cutH1 hc : H1Box3 L → H1Box3 L) :=
  (LipschitzWith.of_dist_le' (dist_cutH1_le hc)).continuous

/-- On `C¹` functions the cutoff is multiplication by `χ`. -/
theorem cutH1_embH1 (hc : IsCut χ M) (hL : 0 < L) {g : R3 → ℝ} (hg : ContDiff ℝ 1 g) :
    cutH1 hc (embH1 L hL g hg) = embH1 L hL (fun y => χ y * g y) (hc.c1.mul hg) := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [cutH1_ae hc (embH1 L hL g hg),
    (memLp_two_μBox3_of_continuous L (continuous_jet4 hg)).coeFn_toLp,
    (memLp_two_μBox3_of_continuous L (continuous_jet4 (hc.c1.mul hg))).coeFn_toLp]
    with x h1 h2 h3
  change (cutH1 hc (embH1 L hL g hg) : H1Ambient L) x =
    ((memLp_two_μBox3_of_continuous L (continuous_jet4 (hc.c1.mul hg))).toLp _) x
  rw [h1, h3]
  change cutVec χ x (((memLp_two_μBox3_of_continuous L (continuous_jet4 hg)).toLp _) x) = _
  rw [h2, cutVec_jet4 hc.c1 hg]

/-! ## Section 3: zero traces -/

/-- The cutoff preserves `H¹₀(Q_L)`. -/
theorem cutH1_mem_H10Box3 (hc : IsCut χ M) (hL : 0 < L) {e : H1Box3 L}
    (he : e ∈ H10Box3 L hL) : cutH1 hc e ∈ H10Box3 L hL := by
  have hcl : e ∈ closure (h10Pre L hL : Set (H1Box3 L)) := by
    rwa [← Submodule.topologicalClosure_coe]
  rw [← SetLike.mem_coe, H10Box3, Submodule.topologicalClosure_coe]
  refine map_mem_closure (continuous_cutH1 hc) hcl ?_
  rintro _ ⟨g, hg, hb, rfl⟩
  refine ⟨fun y => χ y * g y, hc.smooth.mul hg, vanishes_mul_left hb, ?_⟩
  exact cutH1_embH1 hc hL _

/-- **A cutoff vanishing on `∂Q_L` sends `H¹(Q_L)` into `H¹₀(Q_L)`.** -/
theorem cutH1_mem_H10Box3_of_vanishes (hc : IsCut χ M) (hL : 0 < L)
    (hχb : VanishesBoxBdryR L χ) (U : H1Box3 L) : cutH1 hc U ∈ H10Box3 L hL := by
  have hU : U ∈ closure {u : H1Box3 L | ∃ (g : R3 → ℝ) (hg : ContDiff ℝ 2 g),
      u = embH1 L hL g (hg.of_le (by norm_num))} := (boxC2Dense L hL) U
  rw [← SetLike.mem_coe, H10Box3, Submodule.topologicalClosure_coe]
  refine map_mem_closure (continuous_cutH1 hc) hU ?_
  rintro _ ⟨g, hg, rfl⟩
  refine ⟨fun y => χ y * g y, hc.smooth.mul hg, vanishes_mul_right hχb, ?_⟩
  exact cutH1_embH1 hc hL _

end MathlibExt.Analysis.Scattering.BoxCutoffMul3D
