/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.NonlinearConvectionSchrodingerStability3D
public import MathlibExt.Analysis.Scattering.PartialDataSemilinearCalderon3D
public import MathlibExt.Analysis.Scattering.PartialDataSemilinearStability3D
public import MathlibExt.Analysis.Scattering.DisjointFaceSemilinearStability3D

/-!
# Track G Rung 2: Local Partial-Data (`Γ × Γ`) Quantitative `O((log(1/δ))⁻¹)` Stability for
3D Nonlinear Magnetic / Convection-Reaction Schrödinger Calderón

This module formalizes explicit **sharp single-logarithmic `O((log(1/δ))⁻¹)` interior `H⁻¹`
stability** and **full-box simultaneous inductive uniqueness** for the 3D nonlinear magnetic /
convection-reaction Schrödinger Calderón problem:
$$-\Delta u + \sum_{k=1}^N \big(u^k \langle A_k(x), \nabla u \rangle + q_{k+1}(x) u^{k+1}\big)
  = 0 \quad \text{in } Q_L = (-L/2, L/2)^3, \qquad u|_{\partial Q_L} = g,$$
from **local partial-data measurements `Γ × Γ` missing an entire face `x 0 = -L / 2`**, with:
- **ZERO** `C¹` / `div A_k = 0` / boundary-vanishing assumption on `A_k` or `q_{k+1}`
  (only `Continuous` bounded on `closedBox3 L`),
- **ZERO** gauge ambiguity (ALL 3 Cartesian components of `A_k` AND `q_{k+1}` are recovered
  simultaneously at every order `k ∈ Finset.Icc 1 N`),
- **ZERO** Complex Geometric Optics (CGOs) and **ZERO** quantitative Runge approximation.

## Method
1. **Partial-data higher-order linearization (`x0Shift L x := x 0 + L / 2`):**
   All `2^{k+1}` subset probes vanish on the inaccessible face `x 0 = -L / 2` and isolate the
   exact `(k + 1)`-th order pairing against `Ṽ = s^{k-1}(A_k - B_k)` and
   `Q̃ = (k + 1) s^{k-1}(q_{k+1} - p_{k+1}) + (k - 1) s^{k-2}(A_k - B_k)_0`.
2. **Two explicit face-vanishing harmonic exponential families (`linHarm` & `faceHarm`):**
   - **Family A** (`E_sin(ξ₀), E_lin, E_lin`) with an explicit 2D `90°`-rotation closure recovers
     the hybrid sine-Fourier transform `S_F(s^{k+1} V_1)`, `S_F(s^{k+1} V_2)`, and
     `S_F(F_A)` where `F_A = (k + 1)(s^k V_0 + s^{k+1} Q)`.
   - **Family C** (`E_sin(ξ₀), E_sin(α), E_lin`, `α = π / (2 L)`) with an explicit 4-configuration
     square-root-free rational parametrization recovers `S_F(F_C)` where
     `F_C = (k s^{k-1} sin(α s) + α s^k cos(α s)) V_0 + (k + 1) s^k sin(α s) Q`.
3. **Sharp `O((log(1/δ))⁻¹)` `H⁻¹` stability & dual Cramer unfolding:**
   The 2×2 determinant of `(F_A, F_C)` is `s^{2k} (sin(α s) - α s cos(α s))`, strictly positive
   (`sin t - t cos t ≥ t³ / 6` on `[0, π / 2]`) on every interior slab `x 0 ≥ -L / 2 + η`!
   Dual smooth cutoff test multipliers yield explicit sharp single-logarithmic `O((log(1/δ))⁻¹)`
   interior `H⁻¹` stability for all 3 components `(A_k - B_k)_j` and `q_{k+1} - p_{k+1}`, plus
   full-box `closedBox3 L` simultaneous inductive uniqueness and a concrete non-vacuous witness.
-/

@[expose] public section

open MeasureTheory Real Set Filter Topology
open scoped BigOperators RealInnerProductSpace _root_.InnerProductSpace
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D (b3)
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D (VanishesBoxBdryR)
open MathlibExt.Analysis.Scattering.WeakH1CalderonStability3D
open MathlibExt.Analysis.Scattering.MagneticSchrodingerCalderon3D
open MathlibExt.Analysis.Scattering.SemilinearCalderon3D
open MathlibExt.Analysis.Scattering.SemilinearPolynomialCalderon3D
open MathlibExt.Analysis.Scattering.PartialDataSemilinearCalderon3D
open MathlibExt.Analysis.Scattering.PartialDataSemilinearStability3D
open MathlibExt.Analysis.Scattering.DisjointFaceSemilinearStability3D
open MathlibExt.Analysis.Scattering.NonlinearConvectionSchrodingerStability3D

namespace MathlibExt.Analysis.Scattering.PartialDataNonlinearConvectionStability3D

/-! ### Section 1: Inaccessible-Face Predicate, `x0Shift`, & Partial-Data Multilinear Bound -/

/-- Boundary functions vanishing on the inaccessible face `x 0 = -L / 2` (so their boundary
support lies inside the 5-face accessible boundary `Γ = ∂Q_L \ {x 0 = -L / 2}`). -/
def VanishesInaccFace (L : ℝ) (g : R3 → ℝ) : Prop :=
  ∀ x : R3, x 0 = -L / 2 → g x = 0

/-- Linear harmonic shift vanishing on the inaccessible face `x 0 = -L / 2`. -/
noncomputable def x0Shift (L : ℝ) (x : R3) : ℝ := x 0 + L / 2

lemma x0Shift_vanishesInaccFace (L : ℝ) : VanishesInaccFace L (x0Shift L) := fun x hx => by
  unfold x0Shift; rw [hx]; ring

lemma contDiff_x0Shift (L : ℝ) : ContDiff ℝ 2 (x0Shift L) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.add contDiff_const

lemma laplacianR_x0Shift_eq_zero (L : ℝ) (x : R3) : laplacianR (x0Shift L) x = 0 :=
  laplacianR_x0_shift_eq_zero L x

lemma gradR3_x0Shift (L : ℝ) (x : R3) : gradR3 (x0Shift L) x = b3 0 := by
  ext j
  change fderiv ℝ (fun y : R3 => y 0 + L / 2) x (EuclideanSpace.single j (1 : ℝ)) = (b3 0) j
  have hfd : HasFDerivAt (fun y : R3 => y 0 + L / 2)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) x := by
    simpa using ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt (x := x)).add_const (L / 2)
  rw [hfd.fderiv]
  fin_cases j <;> simp [b3, EuclideanSpace.basisFun_apply]

lemma x0Shift_bounds_of_mem_closedBox3 {L : ℝ} {x : R3} (hx : x ∈ closedBox3 L) :
    0 ≤ x0Shift L x ∧ x0Shift L x ≤ L := by
  rcases hx with ⟨t, ht, rfl⟩
  have h0 : (boxCoordEquiv b3 t) 0 = t 0 := by
    rw [← sl_inner_b3 0, boxCoordEquiv_inner]
  have ⟨hl, hu⟩ := ht 0 (Set.mem_univ 0)
  unfold x0Shift; rw [h0]
  exact ⟨by linarith, by linarith⟩

/-- Generic `harmLiftC1Norm` and `‖embH1‖` bound for any `C²` harmonic function `f` from
pointwise value and gradient bounds on `closedBox3 L`. -/
lemma harm_norms_le_of_pointwise {L M₀ M₁ : ℝ} (hL : 0 < L) (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    {f : R3 → ℝ} (hf2 : ContDiff ℝ 2 f) (hharm : ∀ x ∈ closedBox3 L, laplacianR f x = 0)
    (hval : ∀ x ∈ closedBox3 L, |f x| ≤ M₀)
    (hgrad : ∀ x ∈ closedBox3 L, ‖gradR3 f x‖ ≤ M₁) :
    harmLiftC1Norm hL f hf2 ≤ (M₀ + M₁) * convVolConst L ∧
    ‖embH1 L hL f (hf2.of_le (by norm_num))‖ ≤ (M₀ + M₁) * convVolConst L := by
  have hf1 : ContDiff ℝ 1 f := hf2.of_le (by norm_num)
  have hV1 : 1 ≤ convVolConst L := one_le_convVolConst L
  have hval_L2 : ‖h1ValLp L (embH1 L hL f hf1)‖ ≤ M₀ * Real.sqrt (L ^ 3) := by
    have heq : h1ValLp L (embH1 L hL f hf1) =
        (memLp_two_μBox3_of_continuous L hf1.continuous).toLp f := by
      rw [Lp.ext_iff]
      filter_upwards [h1ValLp_embH1_coeFn L hL f hf1,
        (memLp_two_μBox3_of_continuous L hf1.continuous).coeFn_toLp] with x h1 h2
      rw [h1, h2]
    rw [heq]
    exact norm_toLp_continuous_le hL hM₀ hf1.continuous hval
  have hgrad_L2 : ‖h1GradLp L (embH1 L hL f hf1)‖ ≤ M₁ * Real.sqrt (L ^ 3) := by
    have hsq : ‖h1GradLp L (embH1 L hL f hf1)‖ ^ 2 ≤ (M₁ * Real.sqrt (L ^ 3)) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
      have heq : ∫ x, ⟪(h1GradLp L (embH1 L hL f hf1)) x,
            (h1GradLp L (embH1 L hL f hf1)) x⟫_ℝ ∂μBox3 L =
          ∫ x in boxSetND b3 L, ‖gradR3 f x‖ ^ 2 := by
        refine integral_congr_ae ?_
        filter_upwards [h1GradLp_embH1_coeFn L hL f hf1] with x hx
        rw [hx, real_inner_self_eq_norm_sq]; rfl
      rw [heq]
      have hcont_g : Continuous (fun x => ‖gradR3 f x‖ ^ 2) := by
        have hgc : Continuous (gradR3 f) := by
          unfold gradR3 gradVec
          refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
          exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).continuous.comp
            (hf1.continuous_fderiv one_ne_zero)
        exact hgc.norm.pow 2
      have hmono := setIntegral_mono_on
        (integrableOn_boxSetND_of_continuousR b3 L hcont_g)
        (integrableOn_boxSetND_of_continuousR b3 L continuous_const)
        (measurableSet_boxSetND b3 L)
        (fun x hx => pow_le_pow_left₀ (norm_nonneg _)
          (hgrad x (boxSetND_subset_closedBox3 L hx)) 2)
      refine hmono.trans_eq ?_
      rw [setIntegral_const, smul_eq_mul, Measure.real, volume_boxSetND b3 hL,
        ENNReal.toReal_ofReal (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
      ring
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have hsqrt_le : Real.sqrt (L ^ 3) ≤ convVolConst L := sqrt_cube_le_convVolConst L
  have hharm_H1 : weakHarmLiftH1 hL f hf2 = embH1 L hL f hf1 :=
    weakHarmLiftH1_eq_of_harmonic hL hf2 hharm
  have hharm_C : ∀ x ∈ closedBox3 L, weakHarmLiftC L f x = f x := fun x _ =>
    weakHarmLiftC_eq_of_harmonic hL hharm x
  constructor
  · unfold harmLiftC1Norm
    refine max_le ?_ ?_
    · rw [ContinuousMap.norm_le _ (by positivity)]
      intro ⟨x, hx⟩
      change |weakHarmLiftC L f x| ≤ (M₀ + M₁) * convVolConst L
      rw [hharm_C x hx]
      calc |f x| ≤ M₀ := hval x hx
        _ ≤ M₀ + M₁ := by linarith
        _ ≤ (M₀ + M₁) * convVolConst L := le_mul_of_one_le_right (by linarith) hV1
    · rw [hharm_H1]
      calc ‖h1GradLp L (embH1 L hL f hf1)‖ ≤ M₁ * Real.sqrt (L ^ 3) := hgrad_L2
        _ ≤ (M₀ + M₁) * convVolConst L :=
            mul_le_mul (by linarith) hsqrt_le (Real.sqrt_nonneg _) (by linarith)
  · have hsq := h1_norm_sq_eq L (embH1 L hL f hf1)
    simp only [h1ValNormSq, h1GradNormSq] at hsq
    have hsq_le : ‖embH1 L hL f hf1‖ ^ 2 ≤ ((M₀ + M₁) * convVolConst L) ^ 2 := by
      rw [hsq]
      have h1 : ‖h1ValLp L (embH1 L hL f hf1)‖ ^ 2 ≤ (M₀ * convVolConst L) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _)
          (hval_L2.trans (mul_le_mul_of_nonneg_left hsqrt_le hM₀)) 2
      have h2 : ‖h1GradLp L (embH1 L hL f hf1)‖ ^ 2 ≤ (M₁ * convVolConst L) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _)
          (hgrad_L2.trans (mul_le_mul_of_nonneg_left hsqrt_le hM₁)) 2
      have h3 : (M₀ * convVolConst L) ^ 2 + (M₁ * convVolConst L) ^ 2 ≤
          ((M₀ + M₁) * convVolConst L) ^ 2 := by
        have hcross : 0 ≤ 2 * M₀ * M₁ * (convVolConst L) ^ 2 := by positivity
        linarith
      linarith
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq_le

lemma harmLiftC1Norm_x0Shift_le {L : ℝ} (hL : 0 < L) :
    harmLiftC1Norm hL (x0Shift L) (contDiff_x0Shift L) ≤ (L + 1) * convVolConst L := by
  refine (harm_norms_le_of_pointwise hL hL.le zero_le_one (contDiff_x0Shift L)
    (fun x _ => laplacianR_x0Shift_eq_zero L x)
    (fun x hx => by
      have ⟨h0, h1⟩ := x0Shift_bounds_of_mem_closedBox3 hx
      rw [abs_of_nonneg h0]; exact h1)
    (fun x _ => by rw [gradR3_x0Shift, b3.orthonormal.1 0])).1

/-- Partial-data polarization atoms for order `k ≥ 1`: slots `0, 1` carry `g₁, g₂` and all
remaining `k - 1` slots carry `x0Shift L` (vanishing on the inaccessible face `x 0 = -L / 2`). -/
noncomputable def pdConvPolAtom (L : ℝ) (k : ℕ) (g₁ g₂ : R3 → ℝ)
    (i : Fin (k + 1)) (x : R3) : ℝ :=
  if i.val = 0 then g₁ x else if i.val = 1 then g₂ x else x0Shift L x

/-- Subset sum `∑_{i ∈ S} pdConvPolAtom L k g₁ g₂ i`. -/
noncomputable def pdConvPolSum (L : ℝ) (k : ℕ) (g₁ g₂ : R3 → ℝ)
    (S : Finset (Fin (k + 1))) (x : R3) : ℝ :=
  ∑ i ∈ S, pdConvPolAtom L k g₁ g₂ i x

lemma pdConvPolAtom_vanishesInaccFace {L : ℝ} {k : ℕ} {g₁ g₂ : R3 → ℝ}
    (hv₁ : VanishesInaccFace L g₁) (hv₂ : VanishesInaccFace L g₂) (i : Fin (k + 1)) :
    VanishesInaccFace L (pdConvPolAtom L k g₁ g₂ i) := fun x hx => by
  unfold pdConvPolAtom
  split_ifs
  · exact hv₁ x hx
  · exact hv₂ x hx
  · exact x0Shift_vanishesInaccFace L x hx

lemma pdConvPolSum_vanishesInaccFace {L : ℝ} {k : ℕ} {g₁ g₂ : R3 → ℝ}
    (hv₁ : VanishesInaccFace L g₁) (hv₂ : VanishesInaccFace L g₂) (S : Finset (Fin (k + 1))) :
    VanishesInaccFace L (pdConvPolSum L k g₁ g₂ S) := fun x hx => by
  unfold pdConvPolSum
  exact Finset.sum_eq_zero fun i _ => pdConvPolAtom_vanishesInaccFace hv₁ hv₂ i x hx

lemma contDiff_pdConvPolAtom {L : ℝ} {k : ℕ} {g₁ g₂ : R3 → ℝ}
    (hg₁ : ContDiff ℝ 2 g₁) (hg₂ : ContDiff ℝ 2 g₂) (i : Fin (k + 1)) :
    ContDiff ℝ 2 (pdConvPolAtom L k g₁ g₂ i) := by
  by_cases h0 : i.val = 0
  · have hfn : pdConvPolAtom L k g₁ g₂ i = g₁ := funext fun x => by simp [pdConvPolAtom, h0]
    rw [hfn]; exact hg₁
  · by_cases h1 : i.val = 1
    · have hfn : pdConvPolAtom L k g₁ g₂ i = g₂ :=
        funext fun x => by simp [pdConvPolAtom, h1]
      rw [hfn]; exact hg₂
    · have hfn : pdConvPolAtom L k g₁ g₂ i = x0Shift L :=
        funext fun x => by simp [pdConvPolAtom, h0, h1]
      rw [hfn]; exact contDiff_x0Shift L

lemma contDiff_pdConvPolSum {L : ℝ} {k : ℕ} {g₁ g₂ : R3 → ℝ}
    (hg₁ : ContDiff ℝ 2 g₁) (hg₂ : ContDiff ℝ 2 g₂) (S : Finset (Fin (k + 1))) :
    ContDiff ℝ 2 (pdConvPolSum L k g₁ g₂ S) := by
  unfold pdConvPolSum
  exact ContDiff.sum fun i _ => contDiff_pdConvPolAtom hg₁ hg₂ i

lemma laplacianR_pdConvPolSum_eq_zero {L : ℝ} {k : ℕ} {g₁ g₂ : R3 → ℝ}
    (hg₁ : ContDiff ℝ 2 g₁) (hg₂ : ContDiff ℝ 2 g₂)
    (hh₁ : ∀ x ∈ closedBox3 L, laplacianR g₁ x = 0)
    (hh₂ : ∀ x ∈ closedBox3 L, laplacianR g₂ x = 0)
    (S : Finset (Fin (k + 1))) {x : R3} (hx : x ∈ closedBox3 L) :
    laplacianR (pdConvPolSum L k g₁ g₂ S) x = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have hfn : pdConvPolSum L k g₁ g₂ ∅ = fun _ => (0 : ℝ) := funext fun _ => by
      simp [pdConvPolSum]
    rw [hfn]; unfold laplacianR dirDerivR; simp
  | @insert a S ha ih =>
    have hfn : pdConvPolSum L k g₁ g₂ (insert a S) =
        fun y => pdConvPolAtom L k g₁ g₂ a y + pdConvPolSum L k g₁ g₂ S y :=
      funext fun y => by simp [pdConvPolSum, Finset.sum_insert ha]
    rw [hfn, laplacianR_add (contDiff_pdConvPolAtom hg₁ hg₂ a) (contDiff_pdConvPolSum hg₁ hg₂ S)]
    have ha0 : laplacianR (pdConvPolAtom L k g₁ g₂ a) x = 0 := by
      by_cases h0 : a.val = 0
      · have he : pdConvPolAtom L k g₁ g₂ a = g₁ := funext fun y => by simp [pdConvPolAtom, h0]
        rw [he]; exact hh₁ x hx
      · by_cases h1 : a.val = 1
        · have he : pdConvPolAtom L k g₁ g₂ a = g₂ :=
            funext fun y => by simp [pdConvPolAtom, h1]
          rw [he]; exact hh₂ x hx
        · have he : pdConvPolAtom L k g₁ g₂ a = x0Shift L :=
            funext fun y => by simp [pdConvPolAtom, h0, h1]
          rw [he]; exact laplacianR_x0Shift_eq_zero L x
    rw [ha0, ih, add_zero]

lemma gradR3_pdConvPolAtom {L : ℝ} {k : ℕ} {g₁ g₂ : R3 → ℝ} (i : Fin (k + 1)) (x : R3) :
    gradR3 (pdConvPolAtom L k g₁ g₂ i) x =
      if i.val = 0 then gradR3 g₁ x else if i.val = 1 then gradR3 g₂ x else b3 0 := by
  by_cases h0 : i.val = 0
  · have hfn : pdConvPolAtom L k g₁ g₂ i = g₁ := funext fun y => by simp [pdConvPolAtom, h0]
    rw [hfn]; simp [h0]
  · by_cases h1 : i.val = 1
    · have hfn : pdConvPolAtom L k g₁ g₂ i = g₂ :=
        funext fun y => by simp [pdConvPolAtom, h1]
      rw [hfn]; simp [h1]
    · have hfn : pdConvPolAtom L k g₁ g₂ i = x0Shift L :=
        funext fun y => by simp [pdConvPolAtom, h0, h1]
      rw [hfn, gradR3_x0Shift]; simp [h0, h1]

lemma gradR3_pdConvPolSum {L : ℝ} {k : ℕ} {g₁ g₂ : R3 → ℝ}
    (hg₁ : ContDiff ℝ 2 g₁) (hg₂ : ContDiff ℝ 2 g₂) (S : Finset (Fin (k + 1))) (x : R3) :
    gradR3 (pdConvPolSum L k g₁ g₂ S) x =
      ∑ i ∈ S, gradR3 (pdConvPolAtom L k g₁ g₂ i) x := by
  ext j
  change fderiv ℝ (fun y => ∑ i ∈ S, pdConvPolAtom L k g₁ g₂ i y) x
      (EuclideanSpace.single j (1 : ℝ)) =
    (∑ i ∈ S, gradR3 (pdConvPolAtom L k g₁ g₂ i) x) j
  have hfd : HasFDerivAt (fun y => ∑ i ∈ S, pdConvPolAtom L k g₁ g₂ i y)
      (∑ i ∈ S, fderiv ℝ (pdConvPolAtom L k g₁ g₂ i) x) x :=
    HasFDerivAt.fun_sum fun i _ =>
      ((contDiff_pdConvPolAtom hg₁ hg₂ i).differentiable (by norm_num) x).hasFDerivAt
  rw [hfd.fderiv, sum_apply, WithLp.ofLp_sum, Finset.sum_apply]
  rfl

lemma harmLiftC1Norm_mul_pdConvPolSum_le {L B ε : ℝ} (hL : 0 < L) (hB1 : 1 ≤ B) (hε : 0 ≤ ε)
    {k : ℕ} {g₁ g₂ : R3 → ℝ} (hg₁ : ContDiff ℝ 2 g₁) (hg₂ : ContDiff ℝ 2 g₂)
    (hh₁ : ∀ x ∈ closedBox3 L, laplacianR g₁ x = 0)
    (hh₂ : ∀ x ∈ closedBox3 L, laplacianR g₂ x = 0)
    (hB₁ : harmLiftC1Norm hL g₁ hg₁ ≤ B) (hB₂ : harmLiftC1Norm hL g₂ hg₂ ≤ B)
    (hB₀ : harmLiftC1Norm hL (x0Shift L) (contDiff_x0Shift L) ≤ B)
    (S : Finset (Fin (k + 1))) :
    harmLiftC1Norm hL (fun x => ε * pdConvPolSum L k g₁ g₂ S x)
        (contDiff_const.mul (contDiff_pdConvPolSum hg₁ hg₂ S)) ≤
      ε * (((k : ℝ) + 1) * B) := by
  set fS : R3 → ℝ := fun x => ε * pdConvPolSum L k g₁ g₂ S x
  have hfS_cd : ContDiff ℝ 2 fS := contDiff_const.mul (contDiff_pdConvPolSum hg₁ hg₂ S)
  have hfS_harm : ∀ x ∈ closedBox3 L, laplacianR fS x = 0 := fun x hx => by
    dsimp only [fS]
    rw [laplacianR_const_mul ε (contDiff_pdConvPolSum hg₁ hg₂ S) x,
      laplacianR_pdConvPolSum_eq_zero hg₁ hg₂ hh₁ hh₂ S hx, mul_zero]
  have hB_nn : 0 ≤ B := by linarith
  have hcard : (S.card : ℝ) ≤ (k : ℝ) + 1 := by
    have h1 : S.card ≤ Fintype.card (Fin (k + 1)) := Finset.card_le_univ S
    rw [Fintype.card_fin] at h1
    exact_mod_cast h1
  have hatom_C : ∀ i : Fin (k + 1), ∀ x ∈ closedBox3 L,
      |pdConvPolAtom L k g₁ g₂ i x| ≤ B := fun i x hx => by
    unfold pdConvPolAtom
    split_ifs
    · rw [← weakHarmLiftC_eq_of_harmonic hL hh₁ x]
      exact (abs_weakHarmLiftC_le_harmLiftC1Norm hL hg₁ hx).trans hB₁
    · rw [← weakHarmLiftC_eq_of_harmonic hL hh₂ x]
      exact (abs_weakHarmLiftC_le_harmLiftC1Norm hL hg₂ hx).trans hB₂
    · rw [← weakHarmLiftC_eq_of_harmonic hL
          (fun y _ => laplacianR_x0Shift_eq_zero L y) x]
      exact (abs_weakHarmLiftC_le_harmLiftC1Norm hL (contDiff_x0Shift L) hx).trans hB₀
  have hatom_G : ∀ i : Fin (k + 1),
      ‖h1GradLp L (embH1 L hL (pdConvPolAtom L k g₁ g₂ i)
          ((contDiff_pdConvPolAtom hg₁ hg₂ i).of_le (by norm_num)))‖ ≤ B := fun i => by
    by_cases h0 : i.val = 0
    · have hfn : pdConvPolAtom L k g₁ g₂ i = g₁ := funext fun y => by simp [pdConvPolAtom, h0]
      have heq : embH1 L hL (pdConvPolAtom L k g₁ g₂ i)
          ((contDiff_pdConvPolAtom hg₁ hg₂ i).of_le (by norm_num)) =
          weakHarmLiftH1 hL g₁ hg₁ := by
        rw [weakHarmLiftH1_eq_of_harmonic hL hg₁ hh₁]; congr 1
      rw [heq]; exact (norm_h1GradLp_weakHarmLiftH1_le hL hg₁).trans hB₁
    · by_cases h1 : i.val = 1
      · have hfn : pdConvPolAtom L k g₁ g₂ i = g₂ :=
          funext fun y => by simp [pdConvPolAtom, h1]
        have heq : embH1 L hL (pdConvPolAtom L k g₁ g₂ i)
            ((contDiff_pdConvPolAtom hg₁ hg₂ i).of_le (by norm_num)) =
            weakHarmLiftH1 hL g₂ hg₂ := by
          rw [weakHarmLiftH1_eq_of_harmonic hL hg₂ hh₂]; congr 1
        rw [heq]; exact (norm_h1GradLp_weakHarmLiftH1_le hL hg₂).trans hB₂
      · have hfn : pdConvPolAtom L k g₁ g₂ i = x0Shift L :=
          funext fun y => by simp [pdConvPolAtom, h0, h1]
        have heq : embH1 L hL (pdConvPolAtom L k g₁ g₂ i)
            ((contDiff_pdConvPolAtom hg₁ hg₂ i).of_le (by norm_num)) =
            weakHarmLiftH1 hL (x0Shift L) (contDiff_x0Shift L) := by
          rw [weakHarmLiftH1_eq_of_harmonic hL (contDiff_x0Shift L)
            (fun y _ => laplacianR_x0Shift_eq_zero L y)]
          congr 1
        rw [heq]; exact (norm_h1GradLp_weakHarmLiftH1_le hL (contDiff_x0Shift L)).trans hB₀
  unfold harmLiftC1Norm
  refine max_le ?_ ?_
  · rw [ContinuousMap.norm_le _ (by positivity)]
    intro ⟨x, hx⟩
    change |weakHarmLiftC L fS x| ≤ ε * (((k : ℝ) + 1) * B)
    rw [weakHarmLiftC_eq_of_harmonic hL hfS_harm x]
    dsimp only [fS]
    rw [abs_mul, abs_of_nonneg hε]
    refine mul_le_mul_of_nonneg_left ?_ hε
    calc |pdConvPolSum L k g₁ g₂ S x|
        ≤ ∑ i ∈ S, |pdConvPolAtom L k g₁ g₂ i x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ S, B := Finset.sum_le_sum fun i _ => hatom_C i x hx
      _ = (S.card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((k : ℝ) + 1) * B := mul_le_mul_of_nonneg_right hcard hB_nn
  · rw [weakHarmLiftH1_eq_of_harmonic hL hfS_cd hfS_harm]
    have hgrad_eq : h1GradLp L (embH1 L hL fS (hfS_cd.of_le (by norm_num))) =
        ε • ∑ i ∈ S, h1GradLp L (embH1 L hL (pdConvPolAtom L k g₁ g₂ i)
          ((contDiff_pdConvPolAtom hg₁ hg₂ i).of_le (by norm_num))) := by
      have hGsum : ∀ᵐ x ∂μBox3 L,
          (∑ i ∈ S, h1GradLp L (embH1 L hL (pdConvPolAtom L k g₁ g₂ i)
            ((contDiff_pdConvPolAtom hg₁ hg₂ i).of_le (by norm_num)))) x =
          ∑ i ∈ S, gradR3 (pdConvPolAtom L k g₁ g₂ i) x := by
        have hae : ∀ i ∈ S, ∀ᵐ x ∂μBox3 L,
            (h1GradLp L (embH1 L hL (pdConvPolAtom L k g₁ g₂ i)
              ((contDiff_pdConvPolAtom hg₁ hg₂ i).of_le (by norm_num)))) x =
            gradR3 (pdConvPolAtom L k g₁ g₂ i) x := fun i _ =>
          h1GradLp_embH1_coeFn L hL _ _
        have hcoe : ∀ T : Finset (Fin (k + 1)),
            (∑ i ∈ T, h1GradLp L (embH1 L hL (pdConvPolAtom L k g₁ g₂ i)
              ((contDiff_pdConvPolAtom hg₁ hg₂ i).of_le (by norm_num)))) =ᵐ[μBox3 L]
            fun x => ∑ i ∈ T, (h1GradLp L (embH1 L hL (pdConvPolAtom L k g₁ g₂ i)
              ((contDiff_pdConvPolAtom hg₁ hg₂ i).of_le (by norm_num)))) x := fun T => by
          induction T using Finset.induction_on with
          | empty =>
            filter_upwards [Lp.coeFn_zero R3 2 (μBox3 L)] with x hx
            simpa using hx
          | @insert a T ha ih =>
            simp only [Finset.sum_insert ha]
            filter_upwards [Lp.coeFn_add (h1GradLp L (embH1 L hL (pdConvPolAtom L k g₁ g₂ a)
                ((contDiff_pdConvPolAtom hg₁ hg₂ a).of_le (by norm_num))))
              (∑ i ∈ T, h1GradLp L (embH1 L hL (pdConvPolAtom L k g₁ g₂ i)
                ((contDiff_pdConvPolAtom hg₁ hg₂ i).of_le (by norm_num)))), ih] with x h1 h2
            rw [h1, Pi.add_apply, h2]
        filter_upwards [hcoe S, (ae_ball_iff (Finset.countable_toSet S)).mpr hae] with x h1 h2
        rw [h1]
        exact Finset.sum_congr rfl fun i hi => h2 i hi
      rw [Lp.ext_iff]
      filter_upwards [h1GradLp_embH1_coeFn L hL fS (hfS_cd.of_le (by norm_num)),
        Lp.coeFn_smul ε (∑ i ∈ S, h1GradLp L (embH1 L hL (pdConvPolAtom L k g₁ g₂ i)
          ((contDiff_pdConvPolAtom hg₁ hg₂ i).of_le (by norm_num)))), hGsum] with x h1 h2 h3
      rw [h1, h2, Pi.smul_apply, h3]
      have hgrad_fS : gradR3 fS x = ε • gradR3 (pdConvPolSum L k g₁ g₂ S) x := by
        ext j
        change fderiv ℝ (fun y => ε * pdConvPolSum L k g₁ g₂ S y) x
            (EuclideanSpace.single j (1 : ℝ)) =
          ε * fderiv ℝ (pdConvPolSum L k g₁ g₂ S) x (EuclideanSpace.single j (1 : ℝ))
        have hfd := ((contDiff_pdConvPolSum (L := L) hg₁ hg₂ S).differentiable
          (by norm_num) x).hasFDerivAt.const_mul ε
        rw [hfd.fderiv]; rfl
      rw [show WithLp.toLp 2 (gradVec fS x) = gradR3 fS x from rfl, hgrad_fS,
        gradR3_pdConvPolSum hg₁ hg₂ S x]
    rw [hgrad_eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg hε]
    refine mul_le_mul_of_nonneg_left ?_ hε
    calc ‖∑ i ∈ S, h1GradLp L (embH1 L hL (pdConvPolAtom L k g₁ g₂ i)
            ((contDiff_pdConvPolAtom hg₁ hg₂ i).of_le (by norm_num)))‖
        ≤ ∑ i ∈ S, ‖h1GradLp L (embH1 L hL (pdConvPolAtom L k g₁ g₂ i)
            ((contDiff_pdConvPolAtom hg₁ hg₂ i).of_le (by norm_num)))‖ := norm_sum_le _ _
      _ ≤ ∑ _i ∈ S, B := Finset.sum_le_sum fun i _ => hatom_G i
      _ = (S.card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((k : ℝ) + 1) * B := mul_le_mul_of_nonneg_right hcard hB_nn

/-- Pointwise polarized inclusion-exclusion identity for `pdConvPolSum` with `x0Shift L`
background in slots `2..k`. Valid uniformly for ALL `k ≥ 1` (including `k = 1`, where
`((k - 1 : ℕ) : ℝ) = 0`)! -/
lemma pdConvPolSum_polarized_identities {L : ℝ} {k : ℕ} (hk1 : 1 ≤ k) (V : R3 → R3)
    (Q : R3 → ℝ) {g₁ g₂ : R3 → ℝ} (hg₁ : ContDiff ℝ 2 g₁) (hg₂ : ContDiff ℝ 2 g₂) (x : R3) :
    let s := x0Shift L x
    (∑ S : Finset (Fin (k + 1)), ((-1 : ℝ) ^ (k + 1 - S.card)) *
        ((pdConvPolSum L k g₁ g₂ S x) ^ k * ⟪V x, gradR3 (pdConvPolSum L k g₁ g₂ S) x⟫_ℝ +
          Q x * (pdConvPolSum L k g₁ g₂ S x) ^ (k + 1))) =
      (k.factorial : ℝ) *
        (s ^ (k - 1) * ⟪V x, g₂ x • gradR3 g₁ x + g₁ x • gradR3 g₂ x⟫_ℝ +
          (((k : ℝ) + 1) * s ^ (k - 1) * Q x +
            ((k - 1 : ℕ) : ℝ) * s ^ (k - 2) * V x 0) * g₁ x * g₂ x) := by
  intro s
  let a : Fin (k + 1) → ℝ := fun i => pdConvPolAtom L k g₁ g₂ i x
  let b : Fin (k + 1) → ℝ := fun i => ⟪V x, gradR3 (pdConvPolAtom L k g₁ g₂ i) x⟫_ℝ
  have h0 : (0 : Fin (k + 1)).val = 0 := rfl
  let i0 : Fin (k + 1) := ⟨0, by omega⟩
  let i1 : Fin (k + 1) := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by
    intro h; have hv := congrArg Fin.val h; dsimp [i0, i1] at hv; omega
  have ha0 : a i0 = g₁ x := by simp [a, i0, pdConvPolAtom]
  have ha1 : a i1 = g₂ x := by simp [a, i1, pdConvPolAtom]
  have ha_rest : ∀ i : Fin (k + 1), i ≠ i0 → i ≠ i1 → a i = s := fun i hne0 hne1 => by
    have hv0 : i.val ≠ 0 := fun h => hne0 (Fin.ext h)
    have hv1 : i.val ≠ 1 := fun h => hne1 (Fin.ext h)
    dsimp only [a, pdConvPolAtom, s]; simp [hv0, hv1]
  have hb0 : b i0 = ⟪V x, gradR3 g₁ x⟫_ℝ := by simp [b, i0, gradR3_pdConvPolAtom]
  have hb1 : b i1 = ⟪V x, gradR3 g₂ x⟫_ℝ := by simp [b, i1, gradR3_pdConvPolAtom]
  have hb_rest : ∀ i : Fin (k + 1), i ≠ i0 → i ≠ i1 → b i = V x 0 := fun i hne0 hne1 => by
    have hv0 : i.val ≠ 0 := fun h => hne0 (Fin.ext h)
    have hv1 : i.val ≠ 1 := fun h => hne1 (Fin.ext h)
    simp only [b, gradR3_pdConvPolAtom, hv0, hv1, ↓reduceIte]
    rw [real_inner_comm, sl_inner_b3 0]
  have hprod_all : ∏ i : Fin (k + 1), a i = s ^ (k - 1) * g₁ x * g₂ x := by
    rw [← Finset.mul_prod_erase Finset.univ a (Finset.mem_univ i0),
      ← Finset.mul_prod_erase (Finset.univ.erase i0) a
        (Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ i1⟩)]
    have hrest : ∏ i ∈ (Finset.univ.erase i0).erase i1, a i = s ^ (k - 1) := by
      have h1 : ∏ i ∈ (Finset.univ.erase i0).erase i1, a i =
          ∏ _i ∈ (Finset.univ.erase i0).erase i1, s :=
        Finset.prod_congr rfl fun i hi =>
          ha_rest i (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Finset.mem_erase.mp hi).1
      rw [h1, Finset.prod_const]
      congr 1
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ i1⟩),
        Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin]
      omega
    rw [ha0, ha1, hrest]; ring
  have hsum_vec : ∑ j : Fin (k + 1), b j * ∏ i ∈ Finset.univ.erase j, a i =
      s ^ (k - 1) * ⟪V x, g₂ x • gradR3 g₁ x + g₁ x • gradR3 g₂ x⟫_ℝ +
        ((k - 1 : ℕ) : ℝ) * s ^ (k - 2) * V x 0 * g₁ x * g₂ x := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0),
      ← Finset.add_sum_erase (Finset.univ.erase i0) _
        (Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ i1⟩)]
    have hp0 : ∏ i ∈ Finset.univ.erase i0, a i = s ^ (k - 1) * g₂ x := by
      rw [← Finset.mul_prod_erase (Finset.univ.erase i0) a
        (Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ i1⟩)]
      have hrest : ∏ i ∈ (Finset.univ.erase i0).erase i1, a i = s ^ (k - 1) := by
        have h1 : ∏ i ∈ (Finset.univ.erase i0).erase i1, a i =
            ∏ _i ∈ (Finset.univ.erase i0).erase i1, s :=
          Finset.prod_congr rfl fun i hi =>
            ha_rest i (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
              (Finset.mem_erase.mp hi).1
        rw [h1, Finset.prod_const]
        congr 1
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ i1⟩),
          Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin]
        omega
      rw [ha1, hrest]; ring
    have hp1 : ∏ i ∈ Finset.univ.erase i1, a i = s ^ (k - 1) * g₁ x := by
      rw [← Finset.mul_prod_erase (Finset.univ.erase i1) a
        (Finset.mem_erase.mpr ⟨hi01, Finset.mem_univ i0⟩)]
      have hrest : ∏ i ∈ (Finset.univ.erase i1).erase i0, a i = s ^ (k - 1) := by
        have h1 : ∏ i ∈ (Finset.univ.erase i1).erase i0, a i =
            ∏ _i ∈ (Finset.univ.erase i1).erase i0, s :=
          Finset.prod_congr rfl fun i hi =>
            ha_rest i (Finset.mem_erase.mp hi).1
              (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        rw [h1, Finset.prod_const]
        congr 1
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hi01, Finset.mem_univ i0⟩),
          Finset.card_erase_of_mem (Finset.mem_univ i1), Finset.card_univ, Fintype.card_fin]
        omega
      rw [ha0, hrest]; ring
    have hrest_sum : ∑ j ∈ (Finset.univ.erase i0).erase i1,
        b j * ∏ i ∈ Finset.univ.erase j, a i =
        ((k - 1 : ℕ) : ℝ) * s ^ (k - 2) * V x 0 * g₁ x * g₂ x := by
      have hterm : ∀ j ∈ (Finset.univ.erase i0).erase i1,
          b j * ∏ i ∈ Finset.univ.erase j, a i = s ^ (k - 2) * V x 0 * g₁ x * g₂ x := by
        intro j hj
        have hj1 : j ≠ i1 := (Finset.mem_erase.mp hj).1
        have hj0 : j ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        have hpj : ∏ i ∈ Finset.univ.erase j, a i = s ^ (k - 2) * g₁ x * g₂ x := by
          rw [← Finset.mul_prod_erase (Finset.univ.erase j) a
                (Finset.mem_erase.mpr ⟨hj0.symm, Finset.mem_univ i0⟩),
              ← Finset.mul_prod_erase ((Finset.univ.erase j).erase i0) a
                (Finset.mem_erase.mpr ⟨hi01.symm,
                  Finset.mem_erase.mpr ⟨hj1.symm, Finset.mem_univ i1⟩⟩)]
          have hr : ∏ i ∈ ((Finset.univ.erase j).erase i0).erase i1, a i = s ^ (k - 2) := by
            have h1 : ∏ i ∈ ((Finset.univ.erase j).erase i0).erase i1, a i =
                ∏ _i ∈ ((Finset.univ.erase j).erase i0).erase i1, s :=
              Finset.prod_congr rfl fun i hi =>
                ha_rest i (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
                  (Finset.mem_erase.mp hi).1
            rw [h1, Finset.prod_const]
            congr 1
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hi01.symm,
                  Finset.mem_erase.mpr ⟨hj1.symm, Finset.mem_univ i1⟩⟩),
              Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hj0.symm, Finset.mem_univ i0⟩),
              Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
            omega
          rw [ha0, ha1, hr]; ring
        rw [hb_rest j hj0 hj1, hpj]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      have hcard : ((Finset.univ.erase i0).erase i1).card = k - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ i1⟩),
          Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin]
        omega
      rw [hcard]; ring
    rw [hb0, hb1, hp0, hp1, hrest_sum, inner_add_right, real_inner_smul_right,
      real_inner_smul_right]
    ring
  have h1 := fin_inclusion_exclusion_pow_mul_sum k a b
  have h2 := fin_inclusion_exclusion_pow_mul_sum k a a
  have hsum_ab : ∑ S : Finset (Fin (k + 1)), (-1 : ℝ) ^ (k + 1 - S.card) *
      ((pdConvPolSum L k g₁ g₂ S x) ^ k * ⟪V x, gradR3 (pdConvPolSum L k g₁ g₂ S) x⟫_ℝ) =
      (k.factorial : ℝ) *
        (s ^ (k - 1) * ⟪V x, g₂ x • gradR3 g₁ x + g₁ x • gradR3 g₂ x⟫_ℝ +
          ((k - 1 : ℕ) : ℝ) * s ^ (k - 2) * V x 0 * g₁ x * g₂ x) := by
    have hpt : ∀ S : Finset (Fin (k + 1)),
        (-1 : ℝ) ^ (k + 1 - S.card) *
          ((pdConvPolSum L k g₁ g₂ S x) ^ k * ⟪V x, gradR3 (pdConvPolSum L k g₁ g₂ S) x⟫_ℝ) =
        (-1 : ℝ) ^ (k + 1 - S.card) * ((∑ i ∈ S, a i) ^ k * (∑ i ∈ S, b i)) := fun S => by
      congr 1; congr 1
      rw [gradR3_pdConvPolSum hg₁ hg₂ S x, inner_sum]
    simp_rw [hpt]; rw [h1, hsum_vec]
  have hsum_aa : ∑ S : Finset (Fin (k + 1)), (-1 : ℝ) ^ (k + 1 - S.card) *
      (Q x * (pdConvPolSum L k g₁ g₂ S x) ^ (k + 1)) =
      ((k + 1).factorial : ℝ) * Q x * (s ^ (k - 1) * g₁ x * g₂ x) := by
    have hpt : ∀ S : Finset (Fin (k + 1)),
        (-1 : ℝ) ^ (k + 1 - S.card) * (Q x * (pdConvPolSum L k g₁ g₂ S x) ^ (k + 1)) =
        Q x * ((-1 : ℝ) ^ (k + 1 - S.card) * ((∑ i ∈ S, a i) ^ k * (∑ i ∈ S, a i))) := fun S => by
      dsimp only [a, pdConvPolSum]; rw [pow_succ]; ring
    simp_rw [hpt]
    rw [← Finset.mul_sum, h2]
    have hprod_sum : ∑ j : Fin (k + 1), a j * ∏ i ∈ Finset.univ.erase j, a i =
        ((k : ℝ) + 1) * (s ^ (k - 1) * g₁ x * g₂ x) := by
      have ht : ∀ j : Fin (k + 1), a j * ∏ i ∈ Finset.univ.erase j, a i =
          s ^ (k - 1) * g₁ x * g₂ x := fun j => by
        rw [Finset.mul_prod_erase Finset.univ a (Finset.mem_univ j), hprod_all]
      simp_rw [ht]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
    rw [hprod_sum, Nat.factorial_succ]; push_cast; ring
  have hsplit : ∀ S : Finset (Fin (k + 1)),
      (-1 : ℝ) ^ (k + 1 - S.card) *
        ((pdConvPolSum L k g₁ g₂ S x) ^ k * ⟪V x, gradR3 (pdConvPolSum L k g₁ g₂ S) x⟫_ℝ +
          Q x * (pdConvPolSum L k g₁ g₂ S x) ^ (k + 1)) =
      (-1 : ℝ) ^ (k + 1 - S.card) *
        ((pdConvPolSum L k g₁ g₂ S x) ^ k * ⟪V x, gradR3 (pdConvPolSum L k g₁ g₂ S) x⟫_ℝ) +
      (-1 : ℝ) ^ (k + 1 - S.card) * (Q x * (pdConvPolSum L k g₁ g₂ S x) ^ (k + 1)) :=
    fun _ => by ring
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, hsum_ab, hsum_aa, Nat.factorial_succ]
  push_cast; ring

/-- **Partial-Data (`Γ × Γ`) Inductive Higher-Order Linearization Bound (`O(δ^{1/(k+2)})`):**
Using ONLY Dirichlet sources `g` and test functions `h` vanishing on the inaccessible face
`x 0 = -L / 2`, isolates the `(k + 1)`-th order pairing against
`Ṽ(x) := s^{k-1}(A_k - B_k)` and
`Q̃(x) := (k + 1) s^{k-1}(q_{k+1} - p_{k+1}) + (k - 1) s^{k-2} V_0`. -/
theorem pdConvSchrod_multilinear_bound_of_DtN
    {L M_A M_q δ B : ℝ} (hL : 0 < L) (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hB1 : 1 ≤ B) (N : ℕ) {k : ℕ} (hk : k ∈ Finset.Icc 1 N)
    {A B_vec : ℕ → R3 → R3}
    (hA_c : ∀ j ∈ Finset.Icc 1 N, Continuous (A j))
    (hA_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖A j x‖ ≤ M_A)
    (hB_c : ∀ j ∈ Finset.Icc 1 N, Continuous (B_vec j))
    (hB_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖B_vec j x‖ ≤ M_A)
    {q p : ℕ → R3 → ℝ}
    (hq_c : ∀ j ∈ Finset.Icc 1 N, Continuous (q (j + 1)))
    (hq_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q (j + 1) x| ≤ M_q)
    (hp_c : ∀ j ∈ Finset.Icc 1 N, Continuous (p (j + 1)))
    (hp_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |p (j + 1) x| ≤ M_q)
    (heqA : ∀ j, 1 ≤ j → j < k → ∀ x ∈ closedBox3 L, A j x = B_vec j x)
    (heqq : ∀ j, 1 ≤ j → j < k → ∀ x ∈ closedBox3 L, q (j + 1) x = p (j + 1) x)
    (hDtN : ∀ (g : R3 → ℝ) (hg : ContDiff ℝ 2 g)
      (_hv_g : VanishesInaccFace L g)
      (hsm : harmLiftC1Norm hL g hg ≤ convSchrodRadius L M_A M_q N)
      (h : R3 → ℝ) (hh : ContDiff ℝ 2 h) (_hv_h : VanishesInaccFace L h),
      |weakConvSchrodDtN hL hMA hMq N hA_c hA_b hq_c hq_b hg hsm
          (embH1 L hL h (hh.of_le (by norm_num))) -
        weakConvSchrodDtN hL hMA hMq N hB_c hB_b hp_c hp_b hg hsm
          (embH1 L hL h (hh.of_le (by norm_num)))| ≤
        δ * ‖embH1 L hL h (hh.of_le (by norm_num))‖)
    {g₁ g₂ h : R3 → ℝ} (hg₁ : ContDiff ℝ 2 g₁) (hg₂ : ContDiff ℝ 2 g₂) (hh : ContDiff ℝ 2 h)
    (hv₁ : VanishesInaccFace L g₁) (hv₂ : VanishesInaccFace L g₂) (hvh : VanishesInaccFace L h)
    (hh₁ : ∀ x ∈ closedBox3 L, laplacianR g₁ x = 0)
    (hh₂ : ∀ x ∈ closedBox3 L, laplacianR g₂ x = 0)
    (hhh : ∀ x ∈ closedBox3 L, laplacianR h x = 0)
    (hB₀ : harmLiftC1Norm hL (x0Shift L) (contDiff_x0Shift L) ≤ B)
    (hB₁ : harmLiftC1Norm hL g₁ hg₁ ≤ B) (hB₂ : harmLiftC1Norm hL g₂ hg₂ ≤ B) :
    let Vtilde : R3 → R3 := fun x => (x0Shift L x) ^ (k - 1) • (A k x - B_vec k x)
    let Qtilde : R3 → ℝ := fun x =>
      ((k : ℝ) + 1) * (x0Shift L x) ^ (k - 1) * (q (k + 1) x - p (k + 1) x) +
        ((k - 1 : ℕ) : ℝ) * (x0Shift L x) ^ (k - 2) * (A k x - B_vec k x) 0
    |∫ x in boxSetND b3 L,
        (⟪Vtilde x, g₂ x • gradR3 g₁ x + g₁ x • gradR3 g₂ x⟫_ℝ +
          Qtilde x * g₁ x * g₂ x) * h x| ≤
      convLinConst L M_A M_q N k * B ^ (k + 1) * δ ^ (1 / ((k : ℝ) + 2)) *
        ‖embH1 L hL h (hh.of_le (by norm_num))‖ := by
  intro Vtilde Qtilde
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  set R0 := convSchrodRadius L M_A M_q N
  have hR0_pos : 0 < R0 := convSchrodRadius_pos hMA hMq N
  have hB_pos : 0 < B := by linarith
  have hk2_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  set α : ℝ := 1 / ((k : ℝ) + 2)
  set ε : ℝ := (R0 / (((k : ℝ) + 1) * B)) * δ ^ α
  have hδα_pos : 0 < δ ^ α := Real.rpow_pos_of_pos hδ α
  have hδα_le1 : δ ^ α ≤ 1 := Real.rpow_le_one hδ.le hδ1 (by dsimp only [α]; positivity)
  have hε_pos : 0 < ε := by dsimp only [ε]; positivity
  set hEmb := embH1 L hL h (hh.of_le (by norm_num))
  have hhVal_le : ‖h1ValLp L hEmb‖ ≤ ‖hEmb‖ := by
    have hsq := h1_norm_sq_eq L hEmb
    simp only [h1ValNormSq, h1GradNormSq] at hsq
    nlinarith [norm_nonneg (h1ValLp L hEmb), norm_nonneg hEmb, sq_nonneg ‖h1GradLp L hEmb‖]
  let gS : Finset (Fin (k + 1)) → R3 → ℝ := fun S x => ε * pdConvPolSum L k g₁ g₂ S x
  have hgS_cd : ∀ S, ContDiff ℝ 2 (gS S) := fun S =>
    contDiff_const.mul (contDiff_pdConvPolSum hg₁ hg₂ S)
  have hgS_van : ∀ S, VanishesInaccFace L (gS S) := fun S x hx => by
    dsimp only [gS]; rw [pdConvPolSum_vanishesInaccFace hv₁ hv₂ S x hx, mul_zero]
  have hgS_harm : ∀ S, ∀ x ∈ closedBox3 L, laplacianR (gS S) x = 0 := fun S x hx => by
    dsimp only [gS]
    rw [laplacianR_const_mul ε (contDiff_pdConvPolSum hg₁ hg₂ S) x,
      laplacianR_pdConvPolSum_eq_zero hg₁ hg₂ hh₁ hh₂ S hx, mul_zero]
  have hgS_norm : ∀ S, harmLiftC1Norm hL (gS S) (hgS_cd S) ≤ ε * (((k : ℝ) + 1) * B) := fun S =>
    harmLiftC1Norm_mul_pdConvPolSum_le hL hB1 hε_pos.le hg₁ hg₂ hh₁ hh₂ hB₁ hB₂ hB₀ S
  have hgS_sm : ∀ S, harmLiftC1Norm hL (gS S) (hgS_cd S) ≤ R0 := fun S => by
    refine (hgS_norm S).trans ?_
    have hεB : ε * (((k : ℝ) + 1) * B) = R0 * δ ^ α := by
      dsimp only [ε]; field_simp [hk1_pos.ne', hB_pos.ne']
    rw [hεB]
    exact (mul_le_mul_of_nonneg_left hδα_le1 hR0_pos.le).trans_eq (mul_one _)
  let leadInt : Finset (Fin (k + 1)) → ℝ := fun S =>
    ∫ x in boxSetND b3 L,
      ((gS S x) ^ k * ⟪A k x - B_vec k x, gradR3 (gS S) x⟫_ℝ +
        (q (k + 1) x - p (k + 1) x) * (gS S x) ^ (k + 1)) * h x
  have hterm_bd : ∀ S : Finset (Fin (k + 1)),
      |leadInt S| ≤
        (δ + convRemConst L M_A M_q N k * (ε * (((k : ℝ) + 1) * B)) ^ (k + 2)) * ‖hEmb‖ := by
    intro S
    have hDtN_S := hDtN (gS S) (hgS_cd S) (hgS_van S) (hgS_sm S) h hh hvh
    rw [weakConvSchrodDtN_alessandrini hL hMA hMq N hA_c hA_b hB_c hB_b hq_c hq_b hp_c hp_b
      (hgS_cd S) (hgS_sm S) hh hhh] at hDtN_S
    have hL2_S := convSchrod_leading_diff_approx_L2 hL hMA hMq N hk hA_c hA_b hB_c hB_b
      hq_c hq_b hp_c hp_b heqA heqq (hgS_cd S) (hgS_sm S)
    set u0 := weakHarmLiftC L (gS S)
    have hu0_c : Continuous u0 := continuous_weakHarmLiftC hL (hgS_cd S)
    set G0 := h1GradLp L (weakHarmLiftH1 hL (gS S) (hgS_cd S))
    set leadV : R3 → R3 := fun x => (u0 x) ^ k • (A k x - B_vec k x)
    set leadR : R3 → ℝ := fun x => (q (k + 1) x - p (k + 1) x) * (u0 x) ^ (k + 1)
    have hleadV_c : Continuous leadV := (hu0_c.pow k).smul ((hA_c k hk).sub (hB_c k hk))
    have hleadR_c : Continuous leadR := ((hq_c k hk).sub (hp_c k hk)).mul (hu0_c.pow (k + 1))
    set leadLp : Lp ℝ 2 (μBox3 L) :=
      dotLp L leadV hleadV_c G0 + (memLp_two_μBox3_of_continuous L hleadR_c).toLp leadR
    set fA := weakConvSchrodSolF hL hMA hMq N hA_c hA_b hq_c hq_b (hgS_cd S) (hgS_sm S)
    set fB := weakConvSchrodSolF hL hMA hMq N hB_c hB_b hp_c hp_b (hgS_cd S) (hgS_sm S)
    have hlead_inner : ⟪leadLp, h1ValLp L hEmb⟫_ℝ = leadInt S := by
      rw [MeasureTheory.L2.inner_def]
      have hG0_eq : G0 = h1GradLp L (embH1 L hL (gS S) ((hgS_cd S).of_le (by norm_num))) := by
        dsimp only [G0]; rw [weakHarmLiftH1_eq_of_harmonic hL (hgS_cd S) (hgS_harm S)]
      have hG0_ae : ∀ᵐ x ∂μBox3 L, G0 x = gradR3 (gS S) x := by
        rw [hG0_eq]
        filter_upwards [h1GradLp_embH1_coeFn L hL (gS S) ((hgS_cd S).of_le (by norm_num))]
          with x hx
        exact hx
      have hsub_ae : ∀ᵐ x ∂μBox3 L, x ∈ closedBox3 L := by
        unfold μBox3
        rw [ae_restrict_iff' (measurableSet_boxSetND b3 L)]
        exact Filter.Eventually.of_forall fun x hx => boxSetND_subset_closedBox3 L hx
      have hlead_ae : ∀ᵐ x ∂μBox3 L,
          leadLp x = (gS S x) ^ k * ⟪A k x - B_vec k x, gradR3 (gS S) x⟫_ℝ +
            (q (k + 1) x - p (k + 1) x) * (gS S x) ^ (k + 1) := by
        filter_upwards [Lp.coeFn_add (dotLp L leadV hleadV_c G0)
            ((memLp_two_μBox3_of_continuous L hleadR_c).toLp leadR),
          dotLp_coeFn L hleadV_c G0,
          (memLp_two_μBox3_of_continuous L hleadR_c).coeFn_toLp,
          hG0_ae, hsub_ae] with x hadd hdot hto hG hx
        rw [hadd, Pi.add_apply, hdot, hto, hG]
        dsimp only [leadV, leadR, u0]
        rw [weakHarmLiftC_eq_of_harmonic hL (hgS_harm S) x, real_inner_smul_left]
      have hprod_ae : ∀ᵐ x ∂μBox3 L,
          ⟪leadLp x, (h1ValLp L hEmb) x⟫_ℝ =
          ((gS S x) ^ k * ⟪A k x - B_vec k x, gradR3 (gS S) x⟫_ℝ +
            (q (k + 1) x - p (k + 1) x) * (gS S x) ^ (k + 1)) * h x := by
        filter_upwards [hlead_ae,
          h1ValLp_embH1_coeFn L hL h (hh.of_le (by norm_num))] with x h1 h2
        rw [h1, h2, RCLike.inner_apply, conj_trivial]; ring
      exact integral_congr_ae hprod_ae
    have herr_inner : |⟪(fB - fA) - leadLp, h1ValLp L hEmb⟫_ℝ| ≤
        convRemConst L M_A M_q N k * (ε * (((k : ℝ) + 1) * B)) ^ (k + 2) * ‖hEmb‖ := by
      calc |⟪(fB - fA) - leadLp, h1ValLp L hEmb⟫_ℝ|
          ≤ ‖(fB - fA) - leadLp‖ * ‖h1ValLp L hEmb‖ := abs_real_inner_le_norm _ _
        _ ≤ (convRemConst L M_A M_q N k * harmLiftC1Norm hL (gS S) (hgS_cd S) ^ (k + 2)) *
              ‖hEmb‖ :=
            mul_le_mul hL2_S hhVal_le (norm_nonneg _)
              (mul_nonneg (convRemConst_nonneg hMA hMq N k)
                (pow_nonneg (harmLiftC1Norm_nonneg hL (gS S) (hgS_cd S)) _))
        _ ≤ (convRemConst L M_A M_q N k * (ε * (((k : ℝ) + 1) * B)) ^ (k + 2)) * ‖hEmb‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (harmLiftC1Norm_nonneg hL (gS S) (hgS_cd S))
                  (hgS_norm S) (k + 2))
                (convRemConst_nonneg hMA hMq N k))
              (norm_nonneg _)
    have htri : |leadInt S| ≤ |⟪fB - fA, h1ValLp L hEmb⟫_ℝ| +
        |⟪(fB - fA) - leadLp, h1ValLp L hEmb⟫_ℝ| := by
      rw [← hlead_inner]
      have hdecomp : ⟪leadLp, h1ValLp L hEmb⟫_ℝ =
          ⟪fB - fA, h1ValLp L hEmb⟫_ℝ - ⟪(fB - fA) - leadLp, h1ValLp L hEmb⟫_ℝ := by
        rw [inner_sub_left (fB - fA) leadLp]; ring
      rw [hdecomp]
      exact abs_sub _ _
    have hDtN_S' : |⟪fB - fA, h1ValLp L hEmb⟫_ℝ| ≤ δ * ‖hEmb‖ := hDtN_S
    linarith
  have hsum_eq : ∑ S : Finset (Fin (k + 1)), ((-1 : ℝ) ^ (k + 1 - S.card)) * leadInt S =
      ε ^ (k + 1) * (k.factorial : ℝ) *
        ∫ x in boxSetND b3 L,
          (⟪Vtilde x, g₂ x • gradR3 g₁ x + g₁ x • gradR3 g₂ x⟫_ℝ +
            Qtilde x * g₁ x * g₂ x) * h x := by
    have hcont_S : ∀ S : Finset (Fin (k + 1)), Continuous (fun x : R3 =>
        ((-1 : ℝ) ^ (k + 1 - S.card)) *
          (((gS S x) ^ k * ⟪A k x - B_vec k x, gradR3 (gS S) x⟫_ℝ +
            (q (k + 1) x - p (k + 1) x) * (gS S x) ^ (k + 1)) * h x)) := fun S => by
      have hgc : Continuous (gradR3 (gS S)) := by
        unfold gradR3 gradVec
        refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
        exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).continuous.comp
          ((hgS_cd S).continuous_fderiv (by norm_num))
      exact continuous_const.mul
        (((((hgS_cd S).continuous.pow k).mul (((hA_c k hk).sub (hB_c k hk)).inner hgc)).add
          (((hq_c k hk).sub (hp_c k hk)).mul ((hgS_cd S).continuous.pow (k + 1)))).mul
          hh.continuous)
    have hpull : ∀ S : Finset (Fin (k + 1)),
        ((-1 : ℝ) ^ (k + 1 - S.card)) * leadInt S =
          ∫ x in boxSetND b3 L,
            ((-1 : ℝ) ^ (k + 1 - S.card)) *
              (((gS S x) ^ k * ⟪A k x - B_vec k x, gradR3 (gS S) x⟫_ℝ +
                (q (k + 1) x - p (k + 1) x) * (gS S x) ^ (k + 1)) * h x) := fun S => by
      dsimp only [leadInt]; rw [← integral_const_mul]
    simp_rw [hpull]
    rw [← sl_integral_finset_sum Finset.univ
      (fun S _ => integrableOn_boxSetND_of_continuousR b3 L (hcont_S S)),
      ← integral_const_mul]
    refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
    have hgrad_gS : ∀ S, gradR3 (gS S) x = ε • gradR3 (pdConvPolSum L k g₁ g₂ S) x := fun S => by
      ext j
      change fderiv ℝ (fun y => ε * pdConvPolSum L k g₁ g₂ S y) x
          (EuclideanSpace.single j (1 : ℝ)) =
        ε * fderiv ℝ (pdConvPolSum L k g₁ g₂ S) x (EuclideanSpace.single j (1 : ℝ))
      have hfd := ((contDiff_pdConvPolSum (L := L) hg₁ hg₂ S).differentiable
        (by norm_num) x).hasFDerivAt.const_mul ε
      rw [hfd.fderiv]; rfl
    have hfac : ∀ S : Finset (Fin (k + 1)),
        ((-1 : ℝ) ^ (k + 1 - S.card)) *
          (((gS S x) ^ k * ⟪A k x - B_vec k x, gradR3 (gS S) x⟫_ℝ +
            (q (k + 1) x - p (k + 1) x) * (gS S x) ^ (k + 1)) * h x) =
        (ε ^ (k + 1) * h x) *
          (((-1 : ℝ) ^ (k + 1 - S.card)) *
            ((pdConvPolSum L k g₁ g₂ S x) ^ k *
                ⟪A k x - B_vec k x, gradR3 (pdConvPolSum L k g₁ g₂ S) x⟫_ℝ +
              (q (k + 1) x - p (k + 1) x) * (pdConvPolSum L k g₁ g₂ S x) ^ (k + 1))) := fun S => by
      dsimp only [gS]
      rw [hgrad_gS S, real_inner_smul_right, mul_pow, mul_pow, pow_succ]
      ring
    simp_rw [hfac]
    rw [← Finset.mul_sum,
      pdConvPolSum_polarized_identities hk1 (fun y => A k y - B_vec k y)
        (fun y => q (k + 1) y - p (k + 1) y) hg₁ hg₂ x]
    dsimp only [Vtilde, Qtilde]
    rw [real_inner_smul_left]
    ring
  have hsum_bd : |ε ^ (k + 1) * (k.factorial : ℝ) *
      ∫ x in boxSetND b3 L,
        (⟪Vtilde x, g₂ x • gradR3 g₁ x + g₁ x • gradR3 g₂ x⟫_ℝ +
          Qtilde x * g₁ x * g₂ x) * h x| ≤
      (2 : ℝ) ^ (k + 1) *
        (δ + convRemConst L M_A M_q N k * (ε * (((k : ℝ) + 1) * B)) ^ (k + 2)) * ‖hEmb‖ := by
    rw [← hsum_eq]
    calc |∑ S : Finset (Fin (k + 1)), ((-1 : ℝ) ^ (k + 1 - S.card)) * leadInt S|
        ≤ ∑ S : Finset (Fin (k + 1)), |((-1 : ℝ) ^ (k + 1 - S.card)) * leadInt S| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _S : Finset (Fin (k + 1)),
            (δ + convRemConst L M_A M_q N k * (ε * (((k : ℝ) + 1) * B)) ^ (k + 2)) * ‖hEmb‖ := by
          refine Finset.sum_le_sum fun S _ => ?_
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          exact hterm_bd S
      _ = (2 : ℝ) ^ (k + 1) *
            (δ + convRemConst L M_A M_q N k * (ε * (((k : ℝ) + 1) * B)) ^ (k + 2)) * ‖hEmb‖ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
            nsmul_eq_mul]
          push_cast; ring
  have hfac_ge1 : (1 : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hε_pow_pos : 0 < ε ^ (k + 1) := pow_pos hε_pos (k + 1)
  have habs_int : ε ^ (k + 1) *
      |∫ x in boxSetND b3 L,
        (⟪Vtilde x, g₂ x • gradR3 g₁ x + g₁ x • gradR3 g₂ x⟫_ℝ +
          Qtilde x * g₁ x * g₂ x) * h x| ≤
      (2 : ℝ) ^ (k + 1) *
        (δ + convRemConst L M_A M_q N k * (ε * (((k : ℝ) + 1) * B)) ^ (k + 2)) * ‖hEmb‖ := by
    have h1 : ε ^ (k + 1) * |∫ x in boxSetND b3 L,
        (⟪Vtilde x, g₂ x • gradR3 g₁ x + g₁ x • gradR3 g₂ x⟫_ℝ +
          Qtilde x * g₁ x * g₂ x) * h x| ≤
        ε ^ (k + 1) * (k.factorial : ℝ) * |∫ x in boxSetND b3 L,
        (⟪Vtilde x, g₂ x • gradR3 g₁ x + g₁ x • gradR3 g₂ x⟫_ℝ +
          Qtilde x * g₁ x * g₂ x) * h x| := by
      have hnn := mul_nonneg hε_pow_pos.le (abs_nonneg (∫ x in boxSetND b3 L,
        (⟪Vtilde x, g₂ x • gradR3 g₁ x + g₁ x • gradR3 g₂ x⟫_ℝ +
          Qtilde x * g₁ x * g₂ x) * h x))
      calc _ = (ε ^ (k + 1) * |∫ x in boxSetND b3 L,
            (⟪Vtilde x, g₂ x • gradR3 g₁ x + g₁ x • gradR3 g₂ x⟫_ℝ +
              Qtilde x * g₁ x * g₂ x) * h x|) * 1 := (mul_one _).symm
        _ ≤ _ * (k.factorial : ℝ) := mul_le_mul_of_nonneg_left hfac_ge1 hnn
        _ = _ := by ring
    have h2 : ε ^ (k + 1) * (k.factorial : ℝ) * |∫ x in boxSetND b3 L,
        (⟪Vtilde x, g₂ x • gradR3 g₁ x + g₁ x • gradR3 g₂ x⟫_ℝ +
          Qtilde x * g₁ x * g₂ x) * h x| =
        |ε ^ (k + 1) * (k.factorial : ℝ) * ∫ x in boxSetND b3 L,
        (⟪Vtilde x, g₂ x • gradR3 g₁ x + g₁ x • gradR3 g₂ x⟫_ℝ +
          Qtilde x * g₁ x * g₂ x) * h x| := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg hε_pow_pos.le (by positivity))]
    exact h1.trans (h2 ▸ hsum_bd)
  rw [← le_div_iff₀' hε_pow_pos] at habs_int
  refine habs_int.trans ?_
  have hεB : ε * (((k : ℝ) + 1) * B) = R0 * δ ^ α := by
    dsimp only [ε]; field_simp [hk1_pos.ne', hB_pos.ne']
  have hδ_pow1 : δ / (δ ^ α) ^ (k + 1) = δ ^ α := by
    rw [← Real.rpow_natCast (δ ^ α) (k + 1), ← Real.rpow_mul hδ.le,
      div_eq_iff (Real.rpow_pos_of_pos hδ _).ne', ← Real.rpow_add hδ]
    have hexp : α + α * ((k + 1 : ℕ) : ℝ) = 1 := by
      dsimp only [α]; push_cast; field_simp [hk2_pos.ne']; ring
    rw [hexp, Real.rpow_one]
  have hδ_pow2 : (δ ^ α) ^ (k + 2) / (δ ^ α) ^ (k + 1) = δ ^ α := by
    rw [pow_succ, mul_div_cancel_left₀ _ (pow_ne_zero _ hδα_pos.ne')]
  have halg : ((2 : ℝ) ^ (k + 1) *
        (δ + convRemConst L M_A M_q N k * (ε * (((k : ℝ) + 1) * B)) ^ (k + 2)) * ‖hEmb‖) /
        ε ^ (k + 1) =
      convLinConst L M_A M_q N k * B ^ (k + 1) * δ ^ α * ‖hEmb‖ := by
    rw [hεB]
    have hε_inv : (ε ^ (k + 1))⁻¹ =
        (R0⁻¹ * ((k : ℝ) + 1) * B) ^ (k + 1) / (δ ^ α) ^ (k + 1) := by
      dsimp only [ε]
      rw [mul_pow, mul_inv, ← inv_pow, ← div_eq_mul_inv]
      congr 1; congr 1; field_simp [hR0_pos.ne', hk1_pos.ne', hB_pos.ne']
    rw [div_eq_mul_inv, hε_inv]
    have hstep1 : (δ + convRemConst L M_A M_q N k * (R0 * δ ^ α) ^ (k + 2)) /
        (δ ^ α) ^ (k + 1) =
        (1 + convRemConst L M_A M_q N k * R0 ^ (k + 2)) * δ ^ α := by
      rw [mul_pow, add_div, hδ_pow1, mul_div_assoc, mul_div_assoc, hδ_pow2]; ring
    calc (2 : ℝ) ^ (k + 1) *
          (δ + convRemConst L M_A M_q N k * (R0 * δ ^ α) ^ (k + 2)) * ‖hEmb‖ *
          ((R0⁻¹ * ((k : ℝ) + 1) * B) ^ (k + 1) / (δ ^ α) ^ (k + 1))
        = (2 : ℝ) ^ (k + 1) * (R0⁻¹ * ((k : ℝ) + 1) * B) ^ (k + 1) *
            ((δ + convRemConst L M_A M_q N k * (R0 * δ ^ α) ^ (k + 2)) /
              (δ ^ α) ^ (k + 1)) * ‖hEmb‖ := by ring
      _ = (2 : ℝ) ^ (k + 1) * (R0⁻¹ * ((k : ℝ) + 1) * B) ^ (k + 1) *
            ((1 + convRemConst L M_A M_q N k * R0 ^ (k + 2)) * δ ^ α) * ‖hEmb‖ := by
            rw [hstep1]
      _ = convLinConst L M_A M_q N k * B ^ (k + 1) * δ ^ α * ‖hEmb‖ := by
            unfold convLinConst
            have hRpow : R0⁻¹ ^ (k + 1) * R0 ^ (k + 2) = R0 := by
              rw [show k + 2 = (k + 1) + 1 by omega, pow_succ R0 (k + 1), ← mul_assoc,
                ← mul_pow, inv_mul_cancel₀ hR0_pos.ne', one_pow, one_mul]
            have h1 : (R0⁻¹ * ((k : ℝ) + 1) * B) ^ (k + 1) =
                R0⁻¹ ^ (k + 1) * ((k : ℝ) + 1) ^ (k + 1) * B ^ (k + 1) := by
              rw [mul_pow, mul_pow]
            rw [h1]
            calc (2 : ℝ) ^ (k + 1) * (R0⁻¹ ^ (k + 1) * ((k : ℝ) + 1) ^ (k + 1) * B ^ (k + 1)) *
                  ((1 + convRemConst L M_A M_q N k * R0 ^ (k + 2)) * δ ^ α) * ‖hEmb‖
                = (2 : ℝ) ^ (k + 1) * ((k : ℝ) + 1) ^ (k + 1) *
                    (R0⁻¹ ^ (k + 1) +
                      convRemConst L M_A M_q N k * (R0⁻¹ ^ (k + 1) * R0 ^ (k + 2))) *
                    B ^ (k + 1) * δ ^ α * ‖hEmb‖ := by ring
              _ = _ := by rw [hRpow]
  rw [halg]

/-! ### Section 2: Face-Vanishing Harmonic Probes (`linHarm` & `faceHarm`) and Norm Bounds -/

/-- Linear-in-`x₀` cosine harmonic exponential vanishing on `x 0 = -L / 2`:
`linHarmCos L a' b' x = (x 0 + L / 2) * exp ⟪b', x⟫ * cos ⟪a', x⟫`. -/
noncomputable def linHarmCos (L : ℝ) (a' b' : R3) (x : R3) : ℝ :=
  x0Shift L x * harmCosExp a' b' x

/-- Linear-in-`x₀` sine harmonic exponential vanishing on `x 0 = -L / 2`:
`linHarmSin L a' b' x = (x 0 + L / 2) * exp ⟪b', x⟫ * sin ⟪a', x⟫`. -/
noncomputable def linHarmSin (L : ℝ) (a' b' : R3) (x : R3) : ℝ :=
  x0Shift L x * harmSinExp a' b' x

/-- Selector between `linHarmCos` (`false`) and `linHarmSin` (`true`). -/
noncomputable def linHarmPick (L : ℝ) (a' b' : R3) (p : Bool) (x : R3) : ℝ :=
  if p then linHarmSin L a' b' x else linHarmCos L a' b' x

/-- Selector between `faceHarmCos` (`false`) and `faceHarmSin` (`true`). -/
noncomputable def faceHarmPick (L a₀ : ℝ) (a' b' : R3) (p : Bool) (x : R3) : ℝ :=
  if p then faceHarmSin L a₀ a' b' x else faceHarmCos L a₀ a' b' x

lemma linHarmPick_vanishesInaccFace (L : ℝ) (a' b' : R3) (p : Bool) :
    VanishesInaccFace L (linHarmPick L a' b' p) := fun x hx => by
  cases p <;> simp [linHarmPick, linHarmCos, linHarmSin, x0Shift_vanishesInaccFace L x hx]

lemma faceHarmPick_vanishesInaccFace (L a₀ : ℝ) (a' b' : R3) (p : Bool) :
    VanishesInaccFace L (faceHarmPick L a₀ a' b' p) := fun x hx => by
  cases p
  · exact faceHarmCos_eq_zero_of_face L a₀ a' b' hx
  · exact faceHarmSin_eq_zero_of_face L a₀ a' b' hx

lemma contDiff_linHarmCos (L : ℝ) (a' b' : R3) : ContDiff ℝ 2 (linHarmCos L a' b') :=
  (contDiff_x0Shift L).mul (contDiff_harmCosExp a' b')

lemma contDiff_linHarmSin (L : ℝ) (a' b' : R3) : ContDiff ℝ 2 (linHarmSin L a' b') :=
  (contDiff_x0Shift L).mul (contDiff_harmSinExp a' b')

lemma contDiff_linHarmPick (L : ℝ) (a' b' : R3) (p : Bool) :
    ContDiff ℝ 2 (linHarmPick L a' b' p) := by
  cases p
  · exact contDiff_linHarmCos L a' b'
  · exact contDiff_linHarmSin L a' b'

lemma contDiff_faceHarmPick (L a₀ : ℝ) (a' b' : R3) (p : Bool) :
    ContDiff ℝ 2 (faceHarmPick L a₀ a' b' p) := by
  cases p
  · exact contDiff_faceHarmCos L a₀ a' b'
  · exact contDiff_faceHarmSin L a₀ a' b'

private lemma pd_dirDerivR_eq_gradR3 {f : R3 → ℝ} (j : Fin 3) (x : R3) :
    dirDerivR b3 j f x = gradR3 f x j := by
  simp [dirDerivR, gradR3, gradVec, b3, EuclideanSpace.basisFun_apply]

private lemma pd_gradR3_mul {f g : R3 → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (x : R3) :
    gradR3 (fun y => f y * g y) x = g x • gradR3 f x + f x • gradR3 g x := by
  ext j
  change fderiv ℝ (f * g) x (EuclideanSpace.single j (1 : ℝ)) =
    g x * gradR3 f x j + f x * gradR3 g x j
  have hfd := (hf.differentiable (by norm_num) x).hasFDerivAt.mul
    (hg.differentiable (by norm_num) x).hasFDerivAt
  rw [hfd.fderiv]
  change f x * gradR3 g x j + g x * gradR3 f x j = _; ring

lemma gradR3_linHarmCos (L : ℝ) (a' b' : R3) (x : R3) :
    gradR3 (linHarmCos L a' b') x =
      harmCosExp a' b' x • b3 0 + linHarmCos L a' b' x • b' - linHarmSin L a' b' x • a' := by
  change gradR3 (fun y => x0Shift L y * harmCosExp a' b' y) x = _
  rw [pd_gradR3_mul ((contDiff_x0Shift L).of_le (by norm_num))
      ((contDiff_harmCosExp a' b').of_le (by norm_num)) x,
    gradR3_x0Shift, gradR3_harmCosExp]
  unfold linHarmCos linHarmSin
  rw [smul_sub, smul_smul, smul_smul, add_sub_assoc]

lemma gradR3_linHarmSin (L : ℝ) (a' b' : R3) (x : R3) :
    gradR3 (linHarmSin L a' b') x =
      harmSinExp a' b' x • b3 0 + linHarmSin L a' b' x • b' + linHarmCos L a' b' x • a' := by
  change gradR3 (fun y => x0Shift L y * harmSinExp a' b' y) x = _
  rw [pd_gradR3_mul ((contDiff_x0Shift L).of_le (by norm_num))
      ((contDiff_harmSinExp a' b').of_le (by norm_num)) x,
    gradR3_x0Shift, gradR3_harmSinExp]
  unfold linHarmCos linHarmSin
  rw [smul_add, smul_smul, smul_smul, add_assoc]

lemma gradR3_faceHarmCos (L a₀ : ℝ) (a' b' : R3) (x : R3) :
    gradR3 (faceHarmCos L a₀ a' b') x =
      (a₀ * Real.cos (a₀ * x0Shift L x) * harmCosExp a' b' x) • b3 0 +
        faceHarmCos L a₀ a' b' x • b' - faceHarmSin L a₀ a' b' x • a' := by
  have hfun : faceHarmCos L a₀ a' b' =
      fun y => Real.sin (a₀ * x0Shift L y) * harmCosExp a' b' y := by
    ext y; unfold faceHarmCos harmCosExp x0Shift; ring
  have hs_cd : ContDiff ℝ 1 (fun y : R3 => Real.sin (a₀ * x0Shift L y)) :=
    Real.contDiff_sin.comp (contDiff_const.mul ((contDiff_x0Shift L).of_le (by norm_num)))
  have hgs : gradR3 (fun y : R3 => Real.sin (a₀ * x0Shift L y)) x =
      (a₀ * Real.cos (a₀ * x0Shift L x)) • b3 0 := by
    ext j
    change fderiv ℝ (Real.sin ∘ fun y : R3 => a₀ * (y 0 + L / 2)) x
        (EuclideanSpace.single j (1 : ℝ)) =
      (a₀ * Real.cos (a₀ * x0Shift L x)) * (b3 0) j
    have hlin : HasFDerivAt (fun y : R3 => a₀ * (y 0 + L / 2))
        (a₀ • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) x := by
      have h0 : HasFDerivAt (fun y : R3 => y 0 + L / 2)
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) x := by
        simpa using ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt (x := x)).add_const
          (L / 2)
      exact h0.const_mul a₀
    have hfd := (Real.hasDerivAt_sin (a₀ * (x 0 + L / 2))).comp_hasFDerivAt x hlin
    rw [hfd.fderiv]
    fin_cases j
    · simp [x0Shift, b3, EuclideanSpace.basisFun_apply]; ring
    · simp [x0Shift, b3, EuclideanSpace.basisFun_apply]
    · simp [x0Shift, b3, EuclideanSpace.basisFun_apply]
  rw [hfun, pd_gradR3_mul hs_cd ((contDiff_harmCosExp a' b').of_le (by norm_num)) x,
    hgs, gradR3_harmCosExp]
  have hfc : Real.sin (a₀ * x0Shift L x) * harmCosExp a' b' x = faceHarmCos L a₀ a' b' x := by
    unfold faceHarmCos harmCosExp x0Shift; ring
  have hfs : Real.sin (a₀ * x0Shift L x) * harmSinExp a' b' x = faceHarmSin L a₀ a' b' x := by
    unfold faceHarmSin harmSinExp x0Shift; ring
  dsimp only
  rw [smul_smul, smul_sub, smul_smul, smul_smul, hfc, hfs, add_sub_assoc,
    show harmCosExp a' b' x * (a₀ * Real.cos (a₀ * x0Shift L x)) =
      a₀ * Real.cos (a₀ * x0Shift L x) * harmCosExp a' b' x by ring]

lemma gradR3_faceHarmSin (L a₀ : ℝ) (a' b' : R3) (x : R3) :
    gradR3 (faceHarmSin L a₀ a' b') x =
      (a₀ * Real.cos (a₀ * x0Shift L x) * harmSinExp a' b' x) • b3 0 +
        faceHarmSin L a₀ a' b' x • b' + faceHarmCos L a₀ a' b' x • a' := by
  have hfun : faceHarmSin L a₀ a' b' =
      fun y => Real.sin (a₀ * x0Shift L y) * harmSinExp a' b' y := by
    ext y; unfold faceHarmSin harmSinExp x0Shift; ring
  have hs_cd : ContDiff ℝ 1 (fun y : R3 => Real.sin (a₀ * x0Shift L y)) :=
    Real.contDiff_sin.comp (contDiff_const.mul ((contDiff_x0Shift L).of_le (by norm_num)))
  have hgs : gradR3 (fun y : R3 => Real.sin (a₀ * x0Shift L y)) x =
      (a₀ * Real.cos (a₀ * x0Shift L x)) • b3 0 := by
    ext j
    change fderiv ℝ (Real.sin ∘ fun y : R3 => a₀ * (y 0 + L / 2)) x
        (EuclideanSpace.single j (1 : ℝ)) =
      (a₀ * Real.cos (a₀ * x0Shift L x)) * (b3 0) j
    have hlin : HasFDerivAt (fun y : R3 => a₀ * (y 0 + L / 2))
        (a₀ • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) x := by
      have h0 : HasFDerivAt (fun y : R3 => y 0 + L / 2)
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) x := by
        simpa using ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt (x := x)).add_const
          (L / 2)
      exact h0.const_mul a₀
    have hfd := (Real.hasDerivAt_sin (a₀ * (x 0 + L / 2))).comp_hasFDerivAt x hlin
    rw [hfd.fderiv]
    fin_cases j
    · simp [x0Shift, b3, EuclideanSpace.basisFun_apply]; ring
    · simp [x0Shift, b3, EuclideanSpace.basisFun_apply]
    · simp [x0Shift, b3, EuclideanSpace.basisFun_apply]
  rw [hfun, pd_gradR3_mul hs_cd ((contDiff_harmSinExp a' b').of_le (by norm_num)) x,
    hgs, gradR3_harmSinExp]
  have hfc : Real.sin (a₀ * x0Shift L x) * harmCosExp a' b' x = faceHarmCos L a₀ a' b' x := by
    unfold faceHarmCos harmCosExp x0Shift; ring
  have hfs : Real.sin (a₀ * x0Shift L x) * harmSinExp a' b' x = faceHarmSin L a₀ a' b' x := by
    unfold faceHarmSin harmSinExp x0Shift; ring
  dsimp only
  rw [smul_smul, smul_add, smul_smul, smul_smul, hfc, hfs, add_assoc,
    show harmSinExp a' b' x * (a₀ * Real.cos (a₀ * x0Shift L x)) =
      a₀ * Real.cos (a₀ * x0Shift L x) * harmSinExp a' b' x by ring]

lemma laplacianR_linHarmCos_eq_zero {L : ℝ} {a' b' : R3}
    (ha0 : a' 0 = 0) (hb0 : b' 0 = 0) (horth : ⟪a', b'⟫_ℝ = 0) (hnorm : ‖a'‖ = ‖b'‖) (x : R3) :
    laplacianR (linHarmCos L a' b') x = 0 := by
  have hd1 : ∀ j : Fin 3, dirDerivR b3 j (linHarmCos L a' b') = fun y =>
      (if j = 0 then harmCosExp a' b' y else 0) +
        b' j * linHarmCos L a' b' y - a' j * linHarmSin L a' b' y := fun j => funext fun y => by
    rw [pd_dirDerivR_eq_gradR3, gradR3_linHarmCos]
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    fin_cases j <;> simp [b3, EuclideanSpace.basisFun_apply] <;> ring
  have hd2 : ∀ j : Fin 3, dirDerivR b3 j (dirDerivR b3 j (linHarmCos L a' b')) x =
      (if j = 0 then (b' 0 * harmCosExp a' b' x - a' 0 * harmSinExp a' b' x) else 0) +
      b' j * ((if j = 0 then harmCosExp a' b' x else 0) +
        b' j * linHarmCos L a' b' x - a' j * linHarmSin L a' b' x) -
      a' j * ((if j = 0 then harmSinExp a' b' x else 0) +
        b' j * linHarmSin L a' b' x + a' j * linHarmCos L a' b' x) := fun j => by
    rw [hd1 j]
    have hsub : ∀ {u v : R3 → ℝ}, ContDiff ℝ 1 u → ContDiff ℝ 1 v →
        dirDerivR b3 j (fun y => u y - v y) x = dirDerivR b3 j u x - dirDerivR b3 j v x := by
      intro u v hu hv
      change fderiv ℝ (u - v) x (b3 j) = fderiv ℝ u x (b3 j) - fderiv ℝ v x (b3 j)
      have hfd := (hu.differentiable (by norm_num) x).hasFDerivAt.sub
        (hv.differentiable (by norm_num) x).hasFDerivAt
      rw [hfd.fderiv]; rfl
    have hadd : ∀ {u v : R3 → ℝ}, ContDiff ℝ 1 u → ContDiff ℝ 1 v →
        dirDerivR b3 j (fun y => u y + v y) x = dirDerivR b3 j u x + dirDerivR b3 j v x := by
      intro u v hu hv
      change fderiv ℝ (u + v) x (b3 j) = fderiv ℝ u x (b3 j) + fderiv ℝ v x (b3 j)
      have hfd := (hu.differentiable (by norm_num) x).hasFDerivAt.add
        (hv.differentiable (by norm_num) x).hasFDerivAt
      rw [hfd.fderiv]; rfl
    have hcmul : ∀ (c : ℝ) {u : R3 → ℝ}, ContDiff ℝ 1 u →
        dirDerivR b3 j (fun y => c * u y) x = c * dirDerivR b3 j u x := by
      intro c u hu
      unfold dirDerivR
      have hfd := (hu.differentiable (by norm_num) x).hasFDerivAt.const_mul c
      rw [hfd.fderiv]; simp
    have hcd0 : ContDiff ℝ 1 (fun y : R3 => if j = 0 then harmCosExp a' b' y else 0) := by
      by_cases hj : j = 0
      · simp only [hj, ↓reduceIte]; exact (contDiff_harmCosExp a' b').of_le (by norm_num)
      · simp only [hj, ↓reduceIte]; exact contDiff_const
    have hcd1 : ContDiff ℝ 1 (fun y : R3 => b' j * linHarmCos L a' b' y) :=
      contDiff_const.mul ((contDiff_linHarmCos L a' b').of_le (by norm_num))
    have hcd2 : ContDiff ℝ 1 (fun y : R3 => a' j * linHarmSin L a' b' y) :=
      contDiff_const.mul ((contDiff_linHarmSin L a' b').of_le (by norm_num))
    have h0term : dirDerivR b3 j (fun y : R3 => if j = 0 then harmCosExp a' b' y else 0) x =
        if j = 0 then b' 0 * harmCosExp a' b' x - a' 0 * harmSinExp a' b' x else 0 := by
      by_cases hj : j = 0
      · simp only [hj, ↓reduceIte, pd_dirDerivR_eq_gradR3, gradR3_harmCosExp,
          PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
      · simp only [hj, ↓reduceIte]; unfold dirDerivR; simp
    rw [hsub (hcd0.add hcd1) hcd2, hadd hcd0 hcd1, h0term,
      hcmul (b' j) ((contDiff_linHarmCos L a' b').of_le (by norm_num)),
      hcmul (a' j) ((contDiff_linHarmSin L a' b').of_le (by norm_num)),
      pd_dirDerivR_eq_gradR3, pd_dirDerivR_eq_gradR3, gradR3_linHarmCos, gradR3_linHarmSin]
    fin_cases j <;> simp [b3, EuclideanSpace.basisFun_apply] <;> ring
  unfold laplacianR
  rw [Fin.sum_univ_three, hd2 0, hd2 1, hd2 2]
  simp only [Fin.reduceEq, ↓reduceIte, ha0, hb0]
  have hsq : b' 1 ^ 2 + b' 2 ^ 2 - (a' 1 ^ 2 + a' 2 ^ 2) = 0 := by
    have h1 : ‖a'‖ ^ 2 = a' 0 ^ 2 + a' 1 ^ 2 + a' 2 ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Fin.sum_univ_three]; simp; ring
    have h2 : ‖b'‖ ^ 2 = b' 0 ^ 2 + b' 1 ^ 2 + b' 2 ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Fin.sum_univ_three]; simp; ring
    rw [ha0] at h1; rw [hb0] at h2
    have h3 : ‖a'‖ ^ 2 = ‖b'‖ ^ 2 := by rw [hnorm]
    linarith
  have hin : a' 1 * b' 1 + a' 2 * b' 2 = 0 := by
    have h1 : ⟪a', b'⟫_ℝ = a' 0 * b' 0 + a' 1 * b' 1 + a' 2 * b' 2 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]; simp; ring
    rw [ha0, hb0, horth] at h1; linarith
  linear_combination linHarmCos L a' b' x * hsq - 2 * linHarmSin L a' b' x * hin

lemma laplacianR_linHarmSin_eq_zero {L : ℝ} {a' b' : R3}
    (ha0 : a' 0 = 0) (hb0 : b' 0 = 0) (horth : ⟪a', b'⟫_ℝ = 0) (hnorm : ‖a'‖ = ‖b'‖) (x : R3) :
    laplacianR (linHarmSin L a' b') x = 0 := by
  have hd1 : ∀ j : Fin 3, dirDerivR b3 j (linHarmSin L a' b') = fun y =>
      (if j = 0 then harmSinExp a' b' y else 0) +
        b' j * linHarmSin L a' b' y + a' j * linHarmCos L a' b' y := fun j => funext fun y => by
    rw [pd_dirDerivR_eq_gradR3, gradR3_linHarmSin]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    fin_cases j <;> simp [b3, EuclideanSpace.basisFun_apply] <;> ring
  have hd2 : ∀ j : Fin 3, dirDerivR b3 j (dirDerivR b3 j (linHarmSin L a' b')) x =
      (if j = 0 then (b' 0 * harmSinExp a' b' x + a' 0 * harmCosExp a' b' x) else 0) +
      b' j * ((if j = 0 then harmSinExp a' b' x else 0) +
        b' j * linHarmSin L a' b' x + a' j * linHarmCos L a' b' x) +
      a' j * ((if j = 0 then harmCosExp a' b' x else 0) +
        b' j * linHarmCos L a' b' x - a' j * linHarmSin L a' b' x) := fun j => by
    rw [hd1 j]
    have hadd : ∀ {u v : R3 → ℝ}, ContDiff ℝ 1 u → ContDiff ℝ 1 v →
        dirDerivR b3 j (fun y => u y + v y) x = dirDerivR b3 j u x + dirDerivR b3 j v x := by
      intro u v hu hv
      change fderiv ℝ (u + v) x (b3 j) = fderiv ℝ u x (b3 j) + fderiv ℝ v x (b3 j)
      have hfd := (hu.differentiable (by norm_num) x).hasFDerivAt.add
        (hv.differentiable (by norm_num) x).hasFDerivAt
      rw [hfd.fderiv]; rfl
    have hcmul : ∀ (c : ℝ) {u : R3 → ℝ}, ContDiff ℝ 1 u →
        dirDerivR b3 j (fun y => c * u y) x = c * dirDerivR b3 j u x := by
      intro c u hu
      unfold dirDerivR
      have hfd := (hu.differentiable (by norm_num) x).hasFDerivAt.const_mul c
      rw [hfd.fderiv]; simp
    have hcd0 : ContDiff ℝ 1 (fun y : R3 => if j = 0 then harmSinExp a' b' y else 0) := by
      by_cases hj : j = 0
      · simp only [hj, ↓reduceIte]; exact (contDiff_harmSinExp a' b').of_le (by norm_num)
      · simp only [hj, ↓reduceIte]; exact contDiff_const
    have hcd1 : ContDiff ℝ 1 (fun y : R3 => b' j * linHarmSin L a' b' y) :=
      contDiff_const.mul ((contDiff_linHarmSin L a' b').of_le (by norm_num))
    have hcd2 : ContDiff ℝ 1 (fun y : R3 => a' j * linHarmCos L a' b' y) :=
      contDiff_const.mul ((contDiff_linHarmCos L a' b').of_le (by norm_num))
    have h0term : dirDerivR b3 j (fun y : R3 => if j = 0 then harmSinExp a' b' y else 0) x =
        if j = 0 then b' 0 * harmSinExp a' b' x + a' 0 * harmCosExp a' b' x else 0 := by
      by_cases hj : j = 0
      · simp only [hj, ↓reduceIte, pd_dirDerivR_eq_gradR3, gradR3_harmSinExp,
          PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      · simp only [hj, ↓reduceIte]; unfold dirDerivR; simp
    rw [hadd (hcd0.add hcd1) hcd2, hadd hcd0 hcd1, h0term,
      hcmul (b' j) ((contDiff_linHarmSin L a' b').of_le (by norm_num)),
      hcmul (a' j) ((contDiff_linHarmCos L a' b').of_le (by norm_num)),
      pd_dirDerivR_eq_gradR3, pd_dirDerivR_eq_gradR3, gradR3_linHarmSin, gradR3_linHarmCos]
    fin_cases j <;> simp [b3, EuclideanSpace.basisFun_apply] <;> ring
  unfold laplacianR
  rw [Fin.sum_univ_three, hd2 0, hd2 1, hd2 2]
  simp only [Fin.reduceEq, ↓reduceIte, ha0, hb0]
  have hsq : b' 1 ^ 2 + b' 2 ^ 2 - (a' 1 ^ 2 + a' 2 ^ 2) = 0 := by
    have h1 : ‖a'‖ ^ 2 = a' 0 ^ 2 + a' 1 ^ 2 + a' 2 ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Fin.sum_univ_three]; simp; ring
    have h2 : ‖b'‖ ^ 2 = b' 0 ^ 2 + b' 1 ^ 2 + b' 2 ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Fin.sum_univ_three]; simp; ring
    rw [ha0] at h1; rw [hb0] at h2
    have h3 : ‖a'‖ ^ 2 = ‖b'‖ ^ 2 := by rw [hnorm]
    linarith
  have hin : a' 1 * b' 1 + a' 2 * b' 2 = 0 := by
    have h1 : ⟪a', b'⟫_ℝ = a' 0 * b' 0 + a' 1 * b' 1 + a' 2 * b' 2 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]; simp; ring
    rw [ha0, hb0, horth] at h1; linarith
  linear_combination linHarmSin L a' b' x * hsq + 2 * linHarmCos L a' b' x * hin

lemma laplacianR_linHarmPick_eq_zero {L : ℝ} {a' b' : R3}
    (ha0 : a' 0 = 0) (hb0 : b' 0 = 0) (horth : ⟪a', b'⟫_ℝ = 0) (hnorm : ‖a'‖ = ‖b'‖)
    (p : Bool) (x : R3) : laplacianR (linHarmPick L a' b' p) x = 0 := by
  cases p
  · exact laplacianR_linHarmCos_eq_zero ha0 hb0 horth hnorm x
  · exact laplacianR_linHarmSin_eq_zero ha0 hb0 horth hnorm x

lemma laplacianR_faceHarmPick_eq_zero {L a₀ : ℝ} {a' b' : R3}
    (ha0 : a' 0 = 0) (hb0 : b' 0 = 0) (horth : ⟪a', b'⟫_ℝ = 0)
    (hnorm : ‖b'‖ ^ 2 = a₀ ^ 2 + ‖a'‖ ^ 2) (p : Bool) (x : R3) :
    laplacianR (faceHarmPick L a₀ a' b' p) x = 0 := by
  cases p
  · exact laplacianR_faceHarmCos_eq_zero ha0 hb0 horth hnorm x
  · exact laplacianR_faceHarmSin_eq_zero ha0 hb0 horth hnorm x

lemma linHarmPick_norms_le {L R : ℝ} (hL : 0 < L) {a' b' : R3}
    (ha0 : a' 0 = 0) (hb0 : b' 0 = 0) (horth : ⟪a', b'⟫_ℝ = 0) (hnorm : ‖a'‖ = ‖b'‖)
    (ha : ‖a'‖ ≤ R) (p : Bool) :
    harmLiftC1Norm hL (linHarmPick L a' b' p) (contDiff_linHarmPick L a' b' p) ≤
      (1 + L * (1 + 2 * R)) * convVolConst L * Real.exp (R * L) ∧
    ‖embH1 L hL (linHarmPick L a' b' p) ((contDiff_linHarmPick L a' b' p).of_le (by norm_num))‖ ≤
      (1 + L * (1 + 2 * R)) * convVolConst L * Real.exp (R * L) := by
  have hb : ‖b'‖ ≤ R := hnorm ▸ ha
  have hR_nn : 0 ≤ R := le_trans (norm_nonneg a') ha
  have hval : ∀ x ∈ closedBox3 L, |linHarmPick L a' b' p x| ≤ L * Real.exp (R * L) := fun x hx => by
    have ⟨hs0, hsL⟩ := x0Shift_bounds_of_mem_closedBox3 hx
    have ⟨hc, hs, _, _⟩ := harmExp_pointwise_bounds hL ha hb hx
    cases p
    · change |x0Shift L x * harmCosExp a' b' x| ≤ _
      rw [abs_mul, abs_of_nonneg hs0]
      exact mul_le_mul hsL hc (abs_nonneg _) hL.le
    · change |x0Shift L x * harmSinExp a' b' x| ≤ _
      rw [abs_mul, abs_of_nonneg hs0]
      exact mul_le_mul hsL hs (abs_nonneg _) hL.le
  have hgrad : ∀ x ∈ closedBox3 L,
      ‖gradR3 (linHarmPick L a' b' p) x‖ ≤ (1 + 2 * L * R) * Real.exp (R * L) := fun x hx => by
    have ⟨hs0, hsL⟩ := x0Shift_bounds_of_mem_closedBox3 hx
    have ⟨hc, hs, _, _⟩ := harmExp_pointwise_bounds hL ha hb hx
    have hlc : |linHarmCos L a' b' x| ≤ L * Real.exp (R * L) := by
      unfold linHarmCos; rw [abs_mul, abs_of_nonneg hs0]
      exact mul_le_mul hsL hc (abs_nonneg _) hL.le
    have hls : |linHarmSin L a' b' x| ≤ L * Real.exp (R * L) := by
      unfold linHarmSin; rw [abs_mul, abs_of_nonneg hs0]
      exact mul_le_mul hsL hs (abs_nonneg _) hL.le
    cases p
    · change ‖gradR3 (linHarmCos L a' b') x‖ ≤ _
      rw [gradR3_linHarmCos]
      refine ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
      simp only [norm_smul, Real.norm_eq_abs, b3.orthonormal.1 0, mul_one]
      have h1 : |linHarmCos L a' b' x| * ‖b'‖ ≤ L * Real.exp (R * L) * R :=
        mul_le_mul hlc hb (norm_nonneg _) (by positivity)
      have h2 : |linHarmSin L a' b' x| * ‖a'‖ ≤ L * Real.exp (R * L) * R :=
        mul_le_mul hls ha (norm_nonneg _) (by positivity)
      linarith
    · change ‖gradR3 (linHarmSin L a' b') x‖ ≤ _
      rw [gradR3_linHarmSin]
      refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
      simp only [norm_smul, Real.norm_eq_abs, b3.orthonormal.1 0, mul_one]
      have h1 : |linHarmSin L a' b' x| * ‖b'‖ ≤ L * Real.exp (R * L) * R :=
        mul_le_mul hls hb (norm_nonneg _) (by positivity)
      have h2 : |linHarmCos L a' b' x| * ‖a'‖ ≤ L * Real.exp (R * L) * R :=
        mul_le_mul hlc ha (norm_nonneg _) (by positivity)
      linarith
  have hbase := harm_norms_le_of_pointwise hL (by positivity) (by positivity)
    (contDiff_linHarmPick L a' b' p)
    (fun x _ => laplacianR_linHarmPick_eq_zero ha0 hb0 horth hnorm p x) hval hgrad
  have hrew : (L * Real.exp (R * L) + (1 + 2 * L * R) * Real.exp (R * L)) * convVolConst L =
      (1 + L * (1 + 2 * R)) * convVolConst L * Real.exp (R * L) := by ring
  rw [hrew] at hbase
  exact hbase

lemma faceHarmPick_norms_le {L a₀ R : ℝ} (hL : 0 < L) {a' b' : R3}
    (ha0 : a' 0 = 0) (hb0 : b' 0 = 0) (horth : ⟪a', b'⟫_ℝ = 0)
    (hnorm : ‖b'‖ ^ 2 = a₀ ^ 2 + ‖a'‖ ^ 2) (hb : ‖b'‖ ≤ R) (p : Bool) :
    harmLiftC1Norm hL (faceHarmPick L a₀ a' b' p) (contDiff_faceHarmPick L a₀ a' b' p) ≤
      (1 + 3 * R) * convVolConst L * Real.exp (R * L) ∧
    ‖embH1 L hL (faceHarmPick L a₀ a' b' p)
        ((contDiff_faceHarmPick L a₀ a' b' p).of_le (by norm_num))‖ ≤
      (1 + 3 * R) * convVolConst L * Real.exp (R * L) := by
  have hR_nn : 0 ≤ R := le_trans (norm_nonneg b') hb
  have ha0_le : |a₀| ≤ R := by
    have hsq : |a₀| ^ 2 ≤ R ^ 2 := by
      rw [sq_abs]
      have h1 : ‖b'‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hb 2
      nlinarith [sq_nonneg ‖a'‖]
    exact (sq_le_sq₀ (abs_nonneg _) hR_nn).mp hsq
  have ha_le : ‖a'‖ ≤ R := by
    have hsq : ‖a'‖ ^ 2 ≤ R ^ 2 := by
      have h1 : ‖b'‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hb 2
      nlinarith [sq_nonneg a₀]
    exact (sq_le_sq₀ (norm_nonneg _) hR_nn).mp hsq
  have hval : ∀ x ∈ closedBox3 L, |faceHarmPick L a₀ a' b' p x| ≤ Real.exp (R * L) := fun x hx => by
    have ⟨hc, hs, _, _⟩ := harmExp_pointwise_bounds hL ha_le hb hx
    cases p
    · change |faceHarmCos L a₀ a' b' x| ≤ _
      have he : faceHarmCos L a₀ a' b' x = Real.sin (a₀ * x0Shift L x) * harmCosExp a' b' x := by
        unfold faceHarmCos harmCosExp x0Shift; ring
      rw [he, abs_mul]
      exact (mul_le_mul (Real.abs_sin_le_one _) hc (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    · change |faceHarmSin L a₀ a' b' x| ≤ _
      have he : faceHarmSin L a₀ a' b' x = Real.sin (a₀ * x0Shift L x) * harmSinExp a' b' x := by
        unfold faceHarmSin harmSinExp x0Shift; ring
      rw [he, abs_mul]
      exact (mul_le_mul (Real.abs_sin_le_one _) hs (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hgrad : ∀ x ∈ closedBox3 L,
      ‖gradR3 (faceHarmPick L a₀ a' b' p) x‖ ≤ 3 * R * Real.exp (R * L) := fun x hx => by
    have ⟨hc, hs, _, _⟩ := harmExp_pointwise_bounds hL ha_le hb hx
    have hfc : |faceHarmCos L a₀ a' b' x| ≤ Real.exp (R * L) := by
      have he : faceHarmCos L a₀ a' b' x = Real.sin (a₀ * x0Shift L x) * harmCosExp a' b' x := by
        unfold faceHarmCos harmCosExp x0Shift; ring
      rw [he, abs_mul]
      exact (mul_le_mul (Real.abs_sin_le_one _) hc (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hfs : |faceHarmSin L a₀ a' b' x| ≤ Real.exp (R * L) := by
      have he : faceHarmSin L a₀ a' b' x = Real.sin (a₀ * x0Shift L x) * harmSinExp a' b' x := by
        unfold faceHarmSin harmSinExp x0Shift; ring
      rw [he, abs_mul]
      exact (mul_le_mul (Real.abs_sin_le_one _) hs (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    cases p
    · change ‖gradR3 (faceHarmCos L a₀ a' b') x‖ ≤ _
      rw [gradR3_faceHarmCos]
      refine ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
      simp only [norm_smul, Real.norm_eq_abs, b3.orthonormal.1 0, mul_one]
      have h0 : |a₀ * Real.cos (a₀ * x0Shift L x) * harmCosExp a' b' x| ≤ R * Real.exp (R * L) := by
        rw [abs_mul, abs_mul]
        have h1 : |a₀| * |Real.cos (a₀ * x0Shift L x)| ≤ R :=
          (mul_le_mul ha0_le (Real.abs_cos_le_one _) (abs_nonneg _) hR_nn).trans_eq (mul_one _)
        exact mul_le_mul h1 hc (abs_nonneg _) hR_nn
      have h1 : |faceHarmCos L a₀ a' b' x| * ‖b'‖ ≤ Real.exp (R * L) * R :=
        mul_le_mul hfc hb (norm_nonneg _) (Real.exp_pos _).le
      have h2 : |faceHarmSin L a₀ a' b' x| * ‖a'‖ ≤ Real.exp (R * L) * R :=
        mul_le_mul hfs ha_le (norm_nonneg _) (Real.exp_pos _).le
      linarith
    · change ‖gradR3 (faceHarmSin L a₀ a' b') x‖ ≤ _
      rw [gradR3_faceHarmSin]
      refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
      simp only [norm_smul, Real.norm_eq_abs, b3.orthonormal.1 0, mul_one]
      have h0 : |a₀ * Real.cos (a₀ * x0Shift L x) * harmSinExp a' b' x| ≤ R * Real.exp (R * L) := by
        rw [abs_mul, abs_mul]
        have h1 : |a₀| * |Real.cos (a₀ * x0Shift L x)| ≤ R :=
          (mul_le_mul ha0_le (Real.abs_cos_le_one _) (abs_nonneg _) hR_nn).trans_eq (mul_one _)
        exact mul_le_mul h1 hs (abs_nonneg _) hR_nn
      have h1 : |faceHarmSin L a₀ a' b' x| * ‖b'‖ ≤ Real.exp (R * L) * R :=
        mul_le_mul hfs hb (norm_nonneg _) (Real.exp_pos _).le
      have h2 : |faceHarmCos L a₀ a' b' x| * ‖a'‖ ≤ Real.exp (R * L) * R :=
        mul_le_mul hfc ha_le (norm_nonneg _) (Real.exp_pos _).le
      linarith
  have hbase := harm_norms_le_of_pointwise hL (Real.exp_pos _).le (by positivity)
    (contDiff_faceHarmPick L a₀ a' b' p)
    (fun x _ => laplacianR_faceHarmPick_eq_zero ha0 hb0 horth hnorm p x) hval hgrad
  have hrew : (Real.exp (R * L) + 3 * R * Real.exp (R * L)) * convVolConst L =
      (1 + 3 * R) * convVolConst L * Real.exp (R * L) := by ring
  rw [hrew] at hbase
  exact hbase

/-! ### Section 3: Complex Probe Identities for Families A & C -/

/-- Pointwise complex probe identity for **Family A** (`E_sin(ξ₀), E_lin, E_lin`). -/
lemma complex_familyA_probe_pointwise {L ξ₀ : ℝ} (V : R3 → R3) (Q : R3 → ℝ)
    {a₀ b₀ a₁ b₁ a₂ b₂ ξ' : R3} (hb_sum : b₀ + b₁ + b₂ = 0) (ha_sum : a₀ + a₁ + a₂ = ξ')
    (x : R3) :
    let pair (p₀ p₁ p₂ : Bool) : ℝ :=
      (⟪V x, linHarmPick L a₂ b₂ p₂ x • gradR3 (linHarmPick L a₁ b₁ p₁) x +
          linHarmPick L a₁ b₁ p₁ x • gradR3 (linHarmPick L a₂ b₂ p₂) x⟫_ℝ +
        Q x * linHarmPick L a₁ b₁ p₁ x * linHarmPick L a₂ b₂ p₂ x) *
      faceHarmPick L ξ₀ a₀ b₀ p₀ x
    let phase (p : Bool) : ℂ := if p then Complex.I else 1
    ∑ p₀ : Bool, ∑ p₁ : Bool, ∑ p₂ : Bool,
        phase p₀ * phase p₁ * phase p₂ * (pair p₀ p₁ p₂ : ℂ) =
      (Real.sin (ξ₀ * x0Shift L x) : ℂ) * Complex.exp (Complex.I * (⟪ξ', x⟫_ℝ : ℂ)) *
        ((2 * x0Shift L x * V x 0 + (x0Shift L x) ^ 2 * Q x : ℝ) +
          ((x0Shift L x) ^ 2 : ℂ) *
            ((⟪V x, -b₀⟫_ℝ : ℂ) + Complex.I * (⟪V x, ξ' - a₀⟫_ℝ : ℂ))) := by
  intro pair phase
  have hpc : ∀ a b, linHarmPick L a b false = linHarmCos L a b := fun _ _ => rfl
  have hps : ∀ a b, linHarmPick L a b true = linHarmSin L a b := fun _ _ => rfl
  have hfc : faceHarmPick L ξ₀ a₀ b₀ false = faceHarmCos L ξ₀ a₀ b₀ := rfl
  have hfs : faceHarmPick L ξ₀ a₀ b₀ true = faceHarmSin L ξ₀ a₀ b₀ := rfl
  have hfc_eq : faceHarmCos L ξ₀ a₀ b₀ x = Real.sin (ξ₀ * x0Shift L x) * harmCosExp a₀ b₀ x := by
    unfold faceHarmCos harmCosExp x0Shift; ring
  have hfs_eq : faceHarmSin L ξ₀ a₀ b₀ x = Real.sin (ξ₀ * x0Shift L x) * harmSinExp a₀ b₀ x := by
    unfold faceHarmSin harmSinExp x0Shift; ring
  have hv0 : ⟪V x, b3 0⟫_ℝ = V x 0 := by rw [real_inner_comm, sl_inner_b3 0]
  simp only [Fintype.sum_bool, pair, phase, ite_true, Bool.false_eq_true, ite_false,
    hpc, hps, hfc, hfs, hfc_eq, hfs_eq,
    gradR3_linHarmCos, gradR3_linHarmSin, linHarmCos, linHarmSin,
    inner_add_right, inner_sub_right, real_inner_smul_right, hv0]
  have hexp_prod : Complex.exp (Complex.I * (⟪ξ', x⟫_ℝ : ℂ)) =
      ((harmCosExp a₀ b₀ x : ℂ) + Complex.I * (harmSinExp a₀ b₀ x : ℂ)) *
      ((harmCosExp a₁ b₁ x : ℂ) + Complex.I * (harmSinExp a₁ b₁ x : ℂ)) *
      ((harmCosExp a₂ b₂ x : ℂ) + Complex.I * (harmSinExp a₂ b₂ x : ℂ)) := by
    have hE : ∀ a b : R3,
        (harmCosExp a b x : ℂ) + Complex.I * (harmSinExp a b x : ℂ) =
          Complex.exp ((⟪b, x⟫_ℝ : ℂ) + Complex.I * (⟪a, x⟫_ℝ : ℂ)) := fun a b => by
      unfold harmCosExp harmSinExp
      rw [Complex.exp_add, mul_comm Complex.I (⟪a, x⟫_ℝ : ℂ), Complex.exp_mul_I,
        ← Complex.ofReal_exp, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      push_cast; ring
    rw [hE a₀ b₀, hE a₁ b₁, hE a₂ b₂, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have hre : ⟪b₀, x⟫_ℝ + ⟪b₁, x⟫_ℝ + ⟪b₂, x⟫_ℝ = 0 := by
      rw [← inner_add_left, ← inner_add_left, hb_sum, inner_zero_left]
    have him : ⟪a₀, x⟫_ℝ + ⟪a₁, x⟫_ℝ + ⟪a₂, x⟫_ℝ = ⟪ξ', x⟫_ℝ := by
      rw [← inner_add_left, ← inner_add_left, ha_sum]
    have hreC : (⟪b₀, x⟫_ℝ : ℂ) + (⟪b₁, x⟫_ℝ : ℂ) + (⟪b₂, x⟫_ℝ : ℂ) = 0 := by exact_mod_cast hre
    have himC : (⟪a₀, x⟫_ℝ : ℂ) + (⟪a₁, x⟫_ℝ : ℂ) + (⟪a₂, x⟫_ℝ : ℂ) = (⟪ξ', x⟫_ℝ : ℂ) := by
      exact_mod_cast him
    linear_combination -hreC - Complex.I * himC
  have hb12 : (⟪V x, -b₀⟫_ℝ : ℂ) = (⟪V x, b₁⟫_ℝ : ℂ) + (⟪V x, b₂⟫_ℝ : ℂ) := by
    have h' : b₁ + b₂ = -b₀ := eq_neg_of_add_eq_zero_right (by rwa [← add_assoc])
    rw [← h', inner_add_right]; push_cast; rfl
  have ha12 : ⟪V x, ξ'⟫_ℝ - ⟪V x, a₀⟫_ℝ = ⟪V x, a₁⟫_ℝ + ⟪V x, a₂⟫_ℝ := by
    have h' : a₁ + a₂ = ξ' - a₀ := eq_sub_of_add_eq' (by rwa [← add_assoc])
    rw [← inner_sub_right, ← h', inner_add_right]
  rw [hexp_prod, hb12, ha12]
  apply Complex.ext <;>
    simp only [sq, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.one_re, Complex.one_im] <;>
    ring

/-- Pointwise complex probe identity for **Family C** (`E_sin(ξ₀), E_sin(α), E_lin`). -/
lemma complex_familyC_probe_pointwise {L ξ₀ α : ℝ} (V : R3 → R3) (Q : R3 → ℝ)
    {a₀ b₀ a₁ b₁ a₂ b₂ ξ' : R3} (hb_sum : b₀ + b₁ + b₂ = 0) (ha_sum : a₀ + a₁ + a₂ = ξ')
    (x : R3) :
    let pair (p₀ p₁ p₂ : Bool) : ℝ :=
      (⟪V x, linHarmPick L a₂ b₂ p₂ x • gradR3 (faceHarmPick L α a₁ b₁ p₁) x +
          faceHarmPick L α a₁ b₁ p₁ x • gradR3 (linHarmPick L a₂ b₂ p₂) x⟫_ℝ +
        Q x * faceHarmPick L α a₁ b₁ p₁ x * linHarmPick L a₂ b₂ p₂ x) *
      faceHarmPick L ξ₀ a₀ b₀ p₀ x
    let phase (p : Bool) : ℂ := if p then Complex.I else 1
    ∑ p₀ : Bool, ∑ p₁ : Bool, ∑ p₂ : Bool,
        phase p₀ * phase p₁ * phase p₂ * (pair p₀ p₁ p₂ : ℂ) =
      (Real.sin (ξ₀ * x0Shift L x) : ℂ) * Complex.exp (Complex.I * (⟪ξ', x⟫_ℝ : ℂ)) *
        (((Real.sin (α * x0Shift L x) + α * x0Shift L x * Real.cos (α * x0Shift L x)) * V x 0 +
            x0Shift L x * Real.sin (α * x0Shift L x) * Q x : ℝ) +
          ((x0Shift L x * Real.sin (α * x0Shift L x) : ℝ) : ℂ) *
            ((⟪V x, -b₀⟫_ℝ : ℂ) + Complex.I * (⟪V x, ξ' - a₀⟫_ℝ : ℂ))) := by
  intro pair phase
  have hpc2 : linHarmPick L a₂ b₂ false = linHarmCos L a₂ b₂ := rfl
  have hps2 : linHarmPick L a₂ b₂ true = linHarmSin L a₂ b₂ := rfl
  have hfc1 : faceHarmPick L α a₁ b₁ false = faceHarmCos L α a₁ b₁ := rfl
  have hfs1 : faceHarmPick L α a₁ b₁ true = faceHarmSin L α a₁ b₁ := rfl
  have hfc0 : faceHarmPick L ξ₀ a₀ b₀ false = faceHarmCos L ξ₀ a₀ b₀ := rfl
  have hfs0 : faceHarmPick L ξ₀ a₀ b₀ true = faceHarmSin L ξ₀ a₀ b₀ := rfl
  have hfc_eq : ∀ (ω : ℝ) (a b : R3),
      faceHarmCos L ω a b x = Real.sin (ω * x0Shift L x) * harmCosExp a b x := fun ω a b => by
    unfold faceHarmCos harmCosExp x0Shift; ring
  have hfs_eq : ∀ (ω : ℝ) (a b : R3),
      faceHarmSin L ω a b x = Real.sin (ω * x0Shift L x) * harmSinExp a b x := fun ω a b => by
    unfold faceHarmSin harmSinExp x0Shift; ring
  have hv0 : ⟪V x, b3 0⟫_ℝ = V x 0 := by rw [real_inner_comm, sl_inner_b3 0]
  simp only [Fintype.sum_bool, pair, phase, ite_true, Bool.false_eq_true, ite_false,
    hpc2, hps2, hfc1, hfs1, hfc0, hfs0,
    gradR3_linHarmCos, gradR3_linHarmSin, gradR3_faceHarmCos, gradR3_faceHarmSin,
    hfc_eq, hfs_eq, linHarmCos, linHarmSin,
    inner_add_right, inner_sub_right, real_inner_smul_right, hv0]
  have hexp_prod : Complex.exp (Complex.I * (⟪ξ', x⟫_ℝ : ℂ)) =
      ((harmCosExp a₀ b₀ x : ℂ) + Complex.I * (harmSinExp a₀ b₀ x : ℂ)) *
      ((harmCosExp a₁ b₁ x : ℂ) + Complex.I * (harmSinExp a₁ b₁ x : ℂ)) *
      ((harmCosExp a₂ b₂ x : ℂ) + Complex.I * (harmSinExp a₂ b₂ x : ℂ)) := by
    have hE : ∀ a b : R3,
        (harmCosExp a b x : ℂ) + Complex.I * (harmSinExp a b x : ℂ) =
          Complex.exp ((⟪b, x⟫_ℝ : ℂ) + Complex.I * (⟪a, x⟫_ℝ : ℂ)) := fun a b => by
      unfold harmCosExp harmSinExp
      rw [Complex.exp_add, mul_comm Complex.I (⟪a, x⟫_ℝ : ℂ), Complex.exp_mul_I,
        ← Complex.ofReal_exp, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      push_cast; ring
    rw [hE a₀ b₀, hE a₁ b₁, hE a₂ b₂, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have hre : ⟪b₀, x⟫_ℝ + ⟪b₁, x⟫_ℝ + ⟪b₂, x⟫_ℝ = 0 := by
      rw [← inner_add_left, ← inner_add_left, hb_sum, inner_zero_left]
    have him : ⟪a₀, x⟫_ℝ + ⟪a₁, x⟫_ℝ + ⟪a₂, x⟫_ℝ = ⟪ξ', x⟫_ℝ := by
      rw [← inner_add_left, ← inner_add_left, ha_sum]
    have hreC : (⟪b₀, x⟫_ℝ : ℂ) + (⟪b₁, x⟫_ℝ : ℂ) + (⟪b₂, x⟫_ℝ : ℂ) = 0 := by exact_mod_cast hre
    have himC : (⟪a₀, x⟫_ℝ : ℂ) + (⟪a₁, x⟫_ℝ : ℂ) + (⟪a₂, x⟫_ℝ : ℂ) = (⟪ξ', x⟫_ℝ : ℂ) := by
      exact_mod_cast him
    linear_combination -hreC - Complex.I * himC
  have hb12 : (⟪V x, -b₀⟫_ℝ : ℂ) = (⟪V x, b₁⟫_ℝ : ℂ) + (⟪V x, b₂⟫_ℝ : ℂ) := by
    have h' : b₁ + b₂ = -b₀ := eq_neg_of_add_eq_zero_right (by rwa [← add_assoc])
    rw [← h', inner_add_right]; push_cast; rfl
  have ha12 : ⟪V x, ξ'⟫_ℝ - ⟪V x, a₀⟫_ℝ = ⟪V x, a₁⟫_ℝ + ⟪V x, a₂⟫_ℝ := by
    have h' : a₁ + a₂ = ξ' - a₀ := eq_sub_of_add_eq' (by rwa [← add_assoc])
    rw [← inner_sub_right, ← h', inner_add_right]
  rw [hexp_prod, hb12, ha12]
  apply Complex.ext <;>
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.one_re, Complex.one_im] <;>
    ring

private lemma pd_continuous_gradR3_linHarmPick (L : ℝ) (a' b' : R3) (p : Bool) :
    Continuous (gradR3 (linHarmPick L a' b' p)) := by
  cases p
  · have hfn : gradR3 (linHarmPick L a' b' false) = fun x =>
        harmCosExp a' b' x • b3 0 + linHarmCos L a' b' x • b' - linHarmSin L a' b' x • a' :=
      funext (gradR3_linHarmCos L a' b')
    rw [hfn]
    exact (((contDiff_harmCosExp a' b').continuous.smul continuous_const).add
      ((contDiff_linHarmCos L a' b').continuous.smul continuous_const)).sub
      ((contDiff_linHarmSin L a' b').continuous.smul continuous_const)
  · have hfn : gradR3 (linHarmPick L a' b' true) = fun x =>
        harmSinExp a' b' x • b3 0 + linHarmSin L a' b' x • b' + linHarmCos L a' b' x • a' :=
      funext (gradR3_linHarmSin L a' b')
    rw [hfn]
    exact (((contDiff_harmSinExp a' b').continuous.smul continuous_const).add
      ((contDiff_linHarmSin L a' b').continuous.smul continuous_const)).add
      ((contDiff_linHarmCos L a' b').continuous.smul continuous_const)

private lemma pd_continuous_gradR3_faceHarmPick (L a₀ : ℝ) (a' b' : R3) (p : Bool) :
    Continuous (gradR3 (faceHarmPick L a₀ a' b' p)) := by
  have hcos_c : Continuous (fun x : R3 => a₀ * Real.cos (a₀ * x0Shift L x)) :=
    continuous_const.mul
      (Real.continuous_cos.comp (continuous_const.mul (contDiff_x0Shift L).continuous))
  cases p
  · have hfn : gradR3 (faceHarmPick L a₀ a' b' false) = fun x =>
        (a₀ * Real.cos (a₀ * x0Shift L x) * harmCosExp a' b' x) • b3 0 +
          faceHarmCos L a₀ a' b' x • b' - faceHarmSin L a₀ a' b' x • a' :=
      funext (gradR3_faceHarmCos L a₀ a' b')
    rw [hfn]
    exact (((hcos_c.mul (contDiff_harmCosExp a' b').continuous).smul continuous_const).add
      ((contDiff_faceHarmCos L a₀ a' b').continuous.smul continuous_const)).sub
      ((contDiff_faceHarmSin L a₀ a' b').continuous.smul continuous_const)
  · have hfn : gradR3 (faceHarmPick L a₀ a' b' true) = fun x =>
        (a₀ * Real.cos (a₀ * x0Shift L x) * harmSinExp a' b' x) • b3 0 +
          faceHarmSin L a₀ a' b' x • b' + faceHarmCos L a₀ a' b' x • a' :=
      funext (gradR3_faceHarmSin L a₀ a' b')
    rw [hfn]
    exact (((hcos_c.mul (contDiff_harmSinExp a' b').continuous).smul continuous_const).add
      ((contDiff_faceHarmSin L a₀ a' b').continuous.smul continuous_const)).add
      ((contDiff_faceHarmCos L a₀ a' b').continuous.smul continuous_const)

private lemma pd_integral_finset_sumC {ι : Type*} (s : Finset ι) {L : ℝ}
    {f : ι → R3 → ℂ} (hf : ∀ i ∈ s, IntegrableOn (f i) (boxSetND b3 L) volume) :
    ∫ x in boxSetND b3 L, (∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in boxSetND b3 L, f i x :=
  sl_integral_finset_sum s hf

private lemma pd_integrable_finset_sumC {ι : Type*} (s : Finset ι) {L : ℝ}
    {f : ι → R3 → ℂ} (hf : ∀ i ∈ s, IntegrableOn (f i) (boxSetND b3 L) volume) :
    IntegrableOn (fun x => ∑ i ∈ s, f i x) (boxSetND b3 L) volume :=
  sl_integrable_finset_sum s hf

/-- 8-term complex integral bound for Family A. -/
lemma norm_complex_familyA_probe_le {L ξ₀ M_real : ℝ}
    {V : R3 → R3} (hV : Continuous V) {Q : R3 → ℝ} (hQ : Continuous Q)
    {a₀ b₀ a₁ b₁ a₂ b₂ ξ' : R3} (hb_sum : b₀ + b₁ + b₂ = 0) (ha_sum : a₀ + a₁ + a₂ = ξ')
    (hreal : ∀ p₀ p₁ p₂ : Bool,
      |∫ x in boxSetND b3 L,
        (⟪V x, linHarmPick L a₂ b₂ p₂ x • gradR3 (linHarmPick L a₁ b₁ p₁) x +
            linHarmPick L a₁ b₁ p₁ x • gradR3 (linHarmPick L a₂ b₂ p₂) x⟫_ℝ +
          Q x * linHarmPick L a₁ b₁ p₁ x * linHarmPick L a₂ b₂ p₂ x) *
        faceHarmPick L ξ₀ a₀ b₀ p₀ x| ≤ M_real) :
    ‖∫ x in boxSetND b3 L,
        (Real.sin (ξ₀ * x0Shift L x) : ℂ) * Complex.exp (Complex.I * (⟪ξ', x⟫_ℝ : ℂ)) *
          ((2 * x0Shift L x * V x 0 + (x0Shift L x) ^ 2 * Q x : ℝ) +
            ((x0Shift L x) ^ 2 : ℂ) *
              ((⟪V x, -b₀⟫_ℝ : ℂ) + Complex.I * (⟪V x, ξ' - a₀⟫_ℝ : ℂ)))‖ ≤ 8 * M_real := by
  let pair (p₀ p₁ p₂ : Bool) (x : R3) : ℝ :=
    (⟪V x, linHarmPick L a₂ b₂ p₂ x • gradR3 (linHarmPick L a₁ b₁ p₁) x +
        linHarmPick L a₁ b₁ p₁ x • gradR3 (linHarmPick L a₂ b₂ p₂) x⟫_ℝ +
      Q x * linHarmPick L a₁ b₁ p₁ x * linHarmPick L a₂ b₂ p₂ x) *
    faceHarmPick L ξ₀ a₀ b₀ p₀ x
  let phase (p : Bool) : ℂ := if p then Complex.I else 1
  have hcont_pair : ∀ p₀ p₁ p₂ : Bool, Continuous (pair p₀ p₁ p₂) := fun p₀ p₁ p₂ => by
    dsimp only [pair]
    exact ((hV.inner
      ((((contDiff_linHarmPick L a₂ b₂ p₂).continuous).smul
          (pd_continuous_gradR3_linHarmPick L a₁ b₁ p₁)).add
        (((contDiff_linHarmPick L a₁ b₁ p₁).continuous).smul
          (pd_continuous_gradR3_linHarmPick L a₂ b₂ p₂)))).add
      ((hQ.mul (contDiff_linHarmPick L a₁ b₁ p₁).continuous).mul
        (contDiff_linHarmPick L a₂ b₂ p₂).continuous)).mul
      (contDiff_faceHarmPick L ξ₀ a₀ b₀ p₀).continuous
  have hint_C : ∀ p₀ p₁ p₂ : Bool,
      IntegrableOn (fun x : R3 => phase p₀ * phase p₁ * phase p₂ * (pair p₀ p₁ p₂ x : ℂ))
        (boxSetND b3 L) volume := fun p₀ p₁ p₂ =>
    integrableOn_boxSetND_of_continuousC b3 L
      (continuous_const.mul (Complex.continuous_ofReal.comp (hcont_pair p₀ p₁ p₂)))
  have hsum_eq : (∫ x in boxSetND b3 L,
        (Real.sin (ξ₀ * x0Shift L x) : ℂ) * Complex.exp (Complex.I * (⟪ξ', x⟫_ℝ : ℂ)) *
          ((2 * x0Shift L x * V x 0 + (x0Shift L x) ^ 2 * Q x : ℝ) +
            ((x0Shift L x) ^ 2 : ℂ) *
              ((⟪V x, -b₀⟫_ℝ : ℂ) + Complex.I * (⟪V x, ξ' - a₀⟫_ℝ : ℂ)))) =
      ∑ p₀ : Bool, ∑ p₁ : Bool, ∑ p₂ : Bool,
        phase p₀ * phase p₁ * phase p₂ * ((∫ x in boxSetND b3 L, pair p₀ p₁ p₂ x : ℝ) : ℂ) := by
    rw [setIntegral_congr_fun (measurableSet_boxSetND b3 L)
      (fun x _ => (complex_familyA_probe_pointwise V Q hb_sum ha_sum x).symm)]
    rw [pd_integral_finset_sumC Finset.univ (fun p₀ _ =>
      pd_integrable_finset_sumC Finset.univ fun p₁ _ =>
        pd_integrable_finset_sumC Finset.univ fun p₂ _ => hint_C p₀ p₁ p₂)]
    refine Finset.sum_congr rfl fun p₀ _ => ?_
    rw [pd_integral_finset_sumC Finset.univ (fun p₁ _ =>
      pd_integrable_finset_sumC Finset.univ fun p₂ _ => hint_C p₀ p₁ p₂)]
    refine Finset.sum_congr rfl fun p₁ _ => ?_
    rw [pd_integral_finset_sumC Finset.univ (fun p₂ _ => hint_C p₀ p₁ p₂)]
    refine Finset.sum_congr rfl fun p₂ _ => ?_
    rw [integral_const_mul]; congr 1; exact integral_ofReal
  rw [hsum_eq]
  have hphase_norm : ∀ p : Bool, ‖phase p‖ = 1 := fun p => by cases p <;> simp [phase]
  have hterm : ∀ p₀ p₁ p₂ : Bool,
      ‖phase p₀ * phase p₁ * phase p₂ * ((∫ x in boxSetND b3 L, pair p₀ p₁ p₂ x : ℝ) : ℂ)‖ ≤
        M_real := fun p₀ p₁ p₂ => by
    rw [norm_mul, norm_mul, norm_mul, hphase_norm p₀, hphase_norm p₁, hphase_norm p₂,
      one_mul, one_mul, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact hreal p₀ p₁ p₂
  calc ‖∑ p₀ : Bool, ∑ p₁ : Bool, ∑ p₂ : Bool,
        phase p₀ * phase p₁ * phase p₂ * ((∫ x in boxSetND b3 L, pair p₀ p₁ p₂ x : ℝ) : ℂ)‖
      ≤ ∑ p₀ : Bool, ‖∑ p₁ : Bool, ∑ p₂ : Bool,
          phase p₀ * phase p₁ * phase p₂ * ((∫ x in boxSetND b3 L, pair p₀ p₁ p₂ x : ℝ) : ℂ)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _p₀ : Bool, ∑ _p₁ : Bool, ∑ _p₂ : Bool, M_real := by
        refine Finset.sum_le_sum fun p₀ _ => (norm_sum_le _ _).trans ?_
        refine Finset.sum_le_sum fun p₁ _ => (norm_sum_le _ _).trans ?_
        exact Finset.sum_le_sum fun p₂ _ => hterm p₀ p₁ p₂
    _ = 8 * M_real := by simp; ring

/-- 8-term complex integral bound for Family C. -/
lemma norm_complex_familyC_probe_le {L ξ₀ α M_real : ℝ}
    {V : R3 → R3} (hV : Continuous V) {Q : R3 → ℝ} (hQ : Continuous Q)
    {a₀ b₀ a₁ b₁ a₂ b₂ ξ' : R3} (hb_sum : b₀ + b₁ + b₂ = 0) (ha_sum : a₀ + a₁ + a₂ = ξ')
    (hreal : ∀ p₀ p₁ p₂ : Bool,
      |∫ x in boxSetND b3 L,
        (⟪V x, linHarmPick L a₂ b₂ p₂ x • gradR3 (faceHarmPick L α a₁ b₁ p₁) x +
            faceHarmPick L α a₁ b₁ p₁ x • gradR3 (linHarmPick L a₂ b₂ p₂) x⟫_ℝ +
          Q x * faceHarmPick L α a₁ b₁ p₁ x * linHarmPick L a₂ b₂ p₂ x) *
        faceHarmPick L ξ₀ a₀ b₀ p₀ x| ≤ M_real) :
    ‖∫ x in boxSetND b3 L,
        (Real.sin (ξ₀ * x0Shift L x) : ℂ) * Complex.exp (Complex.I * (⟪ξ', x⟫_ℝ : ℂ)) *
          (((Real.sin (α * x0Shift L x) + α * x0Shift L x * Real.cos (α * x0Shift L x)) * V x 0 +
              x0Shift L x * Real.sin (α * x0Shift L x) * Q x : ℝ) +
            ((x0Shift L x * Real.sin (α * x0Shift L x) : ℝ) : ℂ) *
              ((⟪V x, -b₀⟫_ℝ : ℂ) + Complex.I * (⟪V x, ξ' - a₀⟫_ℝ : ℂ)))‖ ≤ 8 * M_real := by
  let pair (p₀ p₁ p₂ : Bool) (x : R3) : ℝ :=
    (⟪V x, linHarmPick L a₂ b₂ p₂ x • gradR3 (faceHarmPick L α a₁ b₁ p₁) x +
        faceHarmPick L α a₁ b₁ p₁ x • gradR3 (linHarmPick L a₂ b₂ p₂) x⟫_ℝ +
      Q x * faceHarmPick L α a₁ b₁ p₁ x * linHarmPick L a₂ b₂ p₂ x) *
    faceHarmPick L ξ₀ a₀ b₀ p₀ x
  let phase (p : Bool) : ℂ := if p then Complex.I else 1
  have hcont_pair : ∀ p₀ p₁ p₂ : Bool, Continuous (pair p₀ p₁ p₂) := fun p₀ p₁ p₂ => by
    dsimp only [pair]
    exact ((hV.inner
      ((((contDiff_linHarmPick L a₂ b₂ p₂).continuous).smul
          (pd_continuous_gradR3_faceHarmPick L α a₁ b₁ p₁)).add
        (((contDiff_faceHarmPick L α a₁ b₁ p₁).continuous).smul
          (pd_continuous_gradR3_linHarmPick L a₂ b₂ p₂)))).add
      ((hQ.mul (contDiff_faceHarmPick L α a₁ b₁ p₁).continuous).mul
        (contDiff_linHarmPick L a₂ b₂ p₂).continuous)).mul
      (contDiff_faceHarmPick L ξ₀ a₀ b₀ p₀).continuous
  have hint_C : ∀ p₀ p₁ p₂ : Bool,
      IntegrableOn (fun x : R3 => phase p₀ * phase p₁ * phase p₂ * (pair p₀ p₁ p₂ x : ℂ))
        (boxSetND b3 L) volume := fun p₀ p₁ p₂ =>
    integrableOn_boxSetND_of_continuousC b3 L
      (continuous_const.mul (Complex.continuous_ofReal.comp (hcont_pair p₀ p₁ p₂)))
  have hsum_eq : (∫ x in boxSetND b3 L,
        (Real.sin (ξ₀ * x0Shift L x) : ℂ) * Complex.exp (Complex.I * (⟪ξ', x⟫_ℝ : ℂ)) *
          (((Real.sin (α * x0Shift L x) + α * x0Shift L x * Real.cos (α * x0Shift L x)) * V x 0 +
              x0Shift L x * Real.sin (α * x0Shift L x) * Q x : ℝ) +
            ((x0Shift L x * Real.sin (α * x0Shift L x) : ℝ) : ℂ) *
              ((⟪V x, -b₀⟫_ℝ : ℂ) + Complex.I * (⟪V x, ξ' - a₀⟫_ℝ : ℂ)))) =
      ∑ p₀ : Bool, ∑ p₁ : Bool, ∑ p₂ : Bool,
        phase p₀ * phase p₁ * phase p₂ * ((∫ x in boxSetND b3 L, pair p₀ p₁ p₂ x : ℝ) : ℂ) := by
    rw [setIntegral_congr_fun (measurableSet_boxSetND b3 L)
      (fun x _ => (complex_familyC_probe_pointwise V Q hb_sum ha_sum x).symm)]
    rw [pd_integral_finset_sumC Finset.univ (fun p₀ _ =>
      pd_integrable_finset_sumC Finset.univ fun p₁ _ =>
        pd_integrable_finset_sumC Finset.univ fun p₂ _ => hint_C p₀ p₁ p₂)]
    refine Finset.sum_congr rfl fun p₀ _ => ?_
    rw [pd_integral_finset_sumC Finset.univ (fun p₁ _ =>
      pd_integrable_finset_sumC Finset.univ fun p₂ _ => hint_C p₀ p₁ p₂)]
    refine Finset.sum_congr rfl fun p₁ _ => ?_
    rw [pd_integral_finset_sumC Finset.univ (fun p₂ _ => hint_C p₀ p₁ p₂)]
    refine Finset.sum_congr rfl fun p₂ _ => ?_
    rw [integral_const_mul]; congr 1; exact integral_ofReal
  rw [hsum_eq]
  have hphase_norm : ∀ p : Bool, ‖phase p‖ = 1 := fun p => by cases p <;> simp [phase]
  have hterm : ∀ p₀ p₁ p₂ : Bool,
      ‖phase p₀ * phase p₁ * phase p₂ * ((∫ x in boxSetND b3 L, pair p₀ p₁ p₂ x : ℝ) : ℂ)‖ ≤
        M_real := fun p₀ p₁ p₂ => by
    rw [norm_mul, norm_mul, norm_mul, hphase_norm p₀, hphase_norm p₁, hphase_norm p₂,
      one_mul, one_mul, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact hreal p₀ p₁ p₂
  calc ‖∑ p₀ : Bool, ∑ p₁ : Bool, ∑ p₂ : Bool,
        phase p₀ * phase p₁ * phase p₂ * ((∫ x in boxSetND b3 L, pair p₀ p₁ p₂ x : ℝ) : ℂ)‖
      ≤ ∑ p₀ : Bool, ‖∑ p₁ : Bool, ∑ p₂ : Bool,
          phase p₀ * phase p₁ * phase p₂ * ((∫ x in boxSetND b3 L, pair p₀ p₁ p₂ x : ℝ) : ℂ)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _p₀ : Bool, ∑ _p₁ : Bool, ∑ _p₂ : Bool, M_real := by
        refine Finset.sum_le_sum fun p₀ _ => (norm_sum_le _ _).trans ?_
        refine Finset.sum_le_sum fun p₁ _ => (norm_sum_le _ _).trans ?_
        exact Finset.sum_le_sum fun p₂ _ => hterm p₀ p₁ p₂
    _ = 8 * M_real := by simp; ring

/-! ### Section 4: Hybrid Sine-Fourier Extraction (`W_{V,1}`, `W_{V,2}`, `F_A`, `F_C`) -/

/-- Hybrid sine-Fourier transform `∫_{Q_L} sin(ξ₀ (x₀ + L/2)) exp(i ⟪ξ', x⟫) W(x) dx`. -/
noncomputable def hybridSineFourier (L ξ₀ : ℝ) (ξ' : R3) (W : R3 → ℝ) : ℂ :=
  ∫ x in boxSetND b3 L,
    (Real.sin (ξ₀ * x0Shift L x) : ℂ) * Complex.exp (Complex.I * (⟪ξ', x⟫_ℝ : ℂ)) * (W x : ℂ)

/-- 90° rotation in the tangential `{0} × ℝ²` plane: `rotTang (x₀, x₁, x₂) = (0, -x₂, x₁)`. -/
noncomputable def rotTang (v : R3) : R3 := !₂[0, -v 2, v 1]

lemma rotTang_coord0 (v : R3) : rotTang v 0 = 0 := rfl

lemma rotTang_inner_self {v : R3} : ⟪v, rotTang v⟫_ℝ = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  simp [rotTang]; ring

lemma rotTang_norm {v : R3} (hv0 : v 0 = 0) : ‖rotTang v‖ = ‖v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, dotProduct, Fin.sum_univ_three, Fin.sum_univ_three]
  simp [rotTang, hv0]; ring

lemma rotTang_rotTang {v : R3} (hv0 : v 0 = 0) : rotTang (rotTang v) = -v := by
  ext j; fin_cases j
  · simp [rotTang, hv0]
  · simp [rotTang]
  · simp [rotTang]

lemma rotTang_sub (u v : R3) : rotTang (u - v) = rotTang u - rotTang v := by
  ext j; fin_cases j
  · simp [rotTang]
  · simp [rotTang]; ring
  · simp [rotTang]

lemma rotTang_smul (c : ℝ) (v : R3) : rotTang (c • v) = c • rotTang v := by
  ext j; fin_cases j <;> simp [rotTang]

/-- Tangential orthonormal frame `(u, v)` in `{0} × ℝ²` aligned with any tangential `ξ'`:
`ξ' = ‖ξ'‖ • u`, `u 0 = 0`, `v 0 = 0`, `‖u‖ = 1`, `‖v‖ = 1`, `⟪u, v⟫ = 0`. -/
noncomputable def tangFrame (ξ' : R3) : R3 × R3 :=
  if ξ' = 0 then (b3 1, b3 2) else ((‖ξ'‖)⁻¹ • ξ', rotTang ((‖ξ'‖)⁻¹ • ξ'))

lemma tangFrame_spec {ξ' : R3} (hξ0 : ξ' 0 = 0) :
    let u := (tangFrame ξ').1
    let v := (tangFrame ξ').2
    u 0 = 0 ∧ v 0 = 0 ∧ ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ⟪u, v⟫_ℝ = 0 ∧ ξ' = ‖ξ'‖ • u := by
  dsimp only [tangFrame]
  split_ifs with h
  · subst h
    refine ⟨by simp [b3, EuclideanSpace.basisFun_apply],
      by simp [b3, EuclideanSpace.basisFun_apply],
      b3.orthonormal.1 1, b3.orthonormal.1 2,
      b3.orthonormal.2 (by decide : (1 : Fin 3) ≠ 2), by simp⟩
  · have hpos : 0 < ‖ξ'‖ := norm_pos_iff.mpr h
    have hu0 : ((‖ξ'‖)⁻¹ • ξ') 0 = 0 := by simp [hξ0]
    have hu1 : ‖(‖ξ'‖)⁻¹ • ξ'‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
    refine ⟨hu0, rotTang_coord0 _, hu1, by rw [rotTang_norm hu0, hu1], rotTang_inner_self, ?_⟩
    rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]

/-- **Family A Hybrid Fourier Extraction:**
From a Family A probe bound `M_A` valid for tangential `(a₀, b₀, a₁, b₁, a₂, b₂)` with
`‖b₀‖ = ξ₀` and `‖a₁‖, ‖a₂‖ ≤ (‖ξ'‖ + ξ₀) / 2`, extracts simultaneous bounds on
`hybridSineFourier L ξ₀ ξ'` of `s² V_1`, `s² V_2`, and `2 s V_0 + s² Q`! -/
lemma familyA_hybrid_extract {L ξ₀ M_I : ℝ} (hξ₀ : 0 < ξ₀)
    {V : R3 → R3} (hV : Continuous V) {Q : R3 → ℝ} (hQ : Continuous Q)
    {ξ' : R3} (hξ0 : ξ' 0 = 0)
    (hprobe : ∀ (a₀ b₀ a₁ b₁ a₂ b₂ : R3),
      a₀ 0 = 0 → b₀ 0 = 0 → ⟪a₀, b₀⟫_ℝ = 0 → ‖b₀‖ ^ 2 = ξ₀ ^ 2 + ‖a₀‖ ^ 2 →
      a₁ 0 = 0 → b₁ 0 = 0 → ⟪a₁, b₁⟫_ℝ = 0 → ‖a₁‖ = ‖b₁‖ → ‖a₁‖ ≤ (‖ξ'‖ + ξ₀) / 2 →
      a₂ 0 = 0 → b₂ 0 = 0 → ⟪a₂, b₂⟫_ℝ = 0 → ‖a₂‖ = ‖b₂‖ → ‖a₂‖ ≤ (‖ξ'‖ + ξ₀) / 2 →
      b₀ + b₁ + b₂ = 0 → a₀ + a₁ + a₂ = ξ' →
      ‖∫ x in boxSetND b3 L,
          (Real.sin (ξ₀ * x0Shift L x) : ℂ) * Complex.exp (Complex.I * (⟪ξ', x⟫_ℝ : ℂ)) *
            ((2 * x0Shift L x * V x 0 + (x0Shift L x) ^ 2 * Q x : ℝ) +
              ((x0Shift L x) ^ 2 : ℂ) *
                ((⟪V x, -b₀⟫_ℝ : ℂ) + Complex.I * (⟪V x, ξ' - a₀⟫_ℝ : ℂ)))‖ ≤ M_I) :
    ‖hybridSineFourier L ξ₀ ξ' (fun x => (x0Shift L x) ^ 2 * V x 1)‖ ≤ M_I / ξ₀ ∧
    ‖hybridSineFourier L ξ₀ ξ' (fun x => (x0Shift L x) ^ 2 * V x 2)‖ ≤ M_I / ξ₀ ∧
    ‖hybridSineFourier L ξ₀ ξ' (fun x => 2 * x0Shift L x * V x 0 + (x0Shift L x) ^ 2 * Q x)‖ ≤
      (1 + 2 * ‖ξ'‖ / ξ₀) * M_I := by
  have hker_c : Continuous (fun x : R3 =>
      (Real.sin (ξ₀ * x0Shift L x) : ℂ) * Complex.exp (Complex.I * (⟪ξ', x⟫_ℝ : ℂ))) :=
    (Complex.continuous_ofReal.comp
      (Real.continuous_sin.comp (continuous_const.mul (contDiff_x0Shift L).continuous))).mul
      (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp (innerSL ℝ ξ').continuous)))
  let F_A : ℂ := hybridSineFourier L ξ₀ ξ'
    (fun x => 2 * x0Shift L x * V x 0 + (x0Shift L x) ^ 2 * Q x)
  let F_V (w : R3) : ℂ := hybridSineFourier L ξ₀ ξ' (fun x => (x0Shift L x) ^ 2 * ⟪V x, w⟫_ℝ)
  have hint_A : IntegrableOn (fun x : R3 =>
      (Real.sin (ξ₀ * x0Shift L x) : ℂ) * Complex.exp (Complex.I * (⟪ξ', x⟫_ℝ : ℂ)) *
        ((2 * x0Shift L x * V x 0 + (x0Shift L x) ^ 2 * Q x : ℝ) : ℂ))
      (boxSetND b3 L) volume :=
    integrableOn_boxSetND_of_continuousC b3 L
      (hker_c.mul (Complex.continuous_ofReal.comp
        (((continuous_const.mul (contDiff_x0Shift L).continuous).mul
            ((EuclideanSpace.proj (0 : Fin 3)).continuous.comp hV)).add
          (((contDiff_x0Shift L).continuous.pow 2).mul hQ))))
  have hint_V : ∀ w : R3, IntegrableOn (fun x : R3 =>
      (Real.sin (ξ₀ * x0Shift L x) : ℂ) * Complex.exp (Complex.I * (⟪ξ', x⟫_ℝ : ℂ)) *
        (((x0Shift L x) ^ 2 * ⟪V x, w⟫_ℝ : ℝ) : ℂ))
      (boxSetND b3 L) volume := fun w =>
    integrableOn_boxSetND_of_continuousC b3 L
      (hker_c.mul (Complex.continuous_ofReal.comp
        (((contDiff_x0Shift L).continuous.pow 2).mul (hV.inner continuous_const))))
  have hI_eval : ∀ (b₀ : R3),
      (∫ x in boxSetND b3 L,
        (Real.sin (ξ₀ * x0Shift L x) : ℂ) * Complex.exp (Complex.I * (⟪ξ', x⟫_ℝ : ℂ)) *
          ((2 * x0Shift L x * V x 0 + (x0Shift L x) ^ 2 * Q x : ℝ) +
            ((x0Shift L x) ^ 2 : ℂ) *
              ((⟪V x, -b₀⟫_ℝ : ℂ) + Complex.I * (⟪V x, ξ' - 0⟫_ℝ : ℂ)))) =
        F_A + F_V (-b₀) + Complex.I * F_V ξ' := fun b₀ => by
    have hpt : (fun x : R3 =>
        (Real.sin (ξ₀ * x0Shift L x) : ℂ) * Complex.exp (Complex.I * (⟪ξ', x⟫_ℝ : ℂ)) *
          ((2 * x0Shift L x * V x 0 + (x0Shift L x) ^ 2 * Q x : ℝ) +
            ((x0Shift L x) ^ 2 : ℂ) *
              ((⟪V x, -b₀⟫_ℝ : ℂ) + Complex.I * (⟪V x, ξ' - 0⟫_ℝ : ℂ)))) =
        fun x =>
          ((Real.sin (ξ₀ * x0Shift L x) : ℂ) * Complex.exp (Complex.I * (⟪ξ', x⟫_ℝ : ℂ)) *
            ((2 * x0Shift L x * V x 0 + (x0Shift L x) ^ 2 * Q x : ℝ) : ℂ) +
           (Real.sin (ξ₀ * x0Shift L x) : ℂ) * Complex.exp (Complex.I * (⟪ξ', x⟫_ℝ : ℂ)) *
            (((x0Shift L x) ^ 2 * ⟪V x, -b₀⟫_ℝ : ℝ) : ℂ)) +
          Complex.I * ((Real.sin (ξ₀ * x0Shift L x) : ℂ) *
            Complex.exp (Complex.I * (⟪ξ', x⟫_ℝ : ℂ)) *
            (((x0Shift L x) ^ 2 * ⟪V x, ξ'⟫_ℝ : ℝ) : ℂ)) := by
      ext x; rw [sub_zero]; push_cast; ring
    have hAV : IntegrableOn (fun x : R3 =>
        (Real.sin (ξ₀ * x0Shift L x) : ℂ) * Complex.exp (Complex.I * (⟪ξ', x⟫_ℝ : ℂ)) *
          ((2 * x0Shift L x * V x 0 + (x0Shift L x) ^ 2 * Q x : ℝ) : ℂ) +
        (Real.sin (ξ₀ * x0Shift L x) : ℂ) * Complex.exp (Complex.I * (⟪ξ', x⟫_ℝ : ℂ)) *
          (((x0Shift L x) ^ 2 * ⟪V x, -b₀⟫_ℝ : ℝ) : ℂ)) (boxSetND b3 L) volume :=
      hint_A.add (hint_V (-b₀))
    rw [hpt, integral_add hAV ((hint_V ξ').const_mul Complex.I),
      integral_add hint_A (hint_V (-b₀)), integral_const_mul]
    dsimp only [F_A, F_V, hybridSineFourier]
  have hunit : ∀ (u : R3), u 0 = 0 → ‖u‖ = 1 →
      ‖F_A + F_V (-(ξ₀ • u)) + Complex.I * F_V ξ'‖ ≤ M_I := fun u hu0 hu1 => by
    set b₀ : R3 := ξ₀ • u
    have hb0 : b₀ 0 = 0 := by simp [b₀, hu0]
    have hb0_norm : ‖b₀‖ = ξ₀ := by
      rw [norm_smul, hu1, mul_one, Real.norm_eq_abs, abs_of_pos hξ₀]
    set a₁ : R3 := ((1 : ℝ) / 2) • (ξ' + rotTang b₀)
    set b₁ : R3 := rotTang a₁
    set a₂ : R3 := ((1 : ℝ) / 2) • (ξ' - rotTang b₀)
    set b₂ : R3 := -rotTang a₂
    have ha10 : a₁ 0 = 0 := by simp [a₁, hξ0, rotTang_coord0]
    have ha20 : a₂ 0 = 0 := by simp [a₂, hξ0, rotTang_coord0]
    have hb10 : b₁ 0 = 0 := rotTang_coord0 a₁
    have hb20 : b₂ 0 = 0 := by simp [b₂, rotTang_coord0]
    have ha1_le : ‖a₁‖ ≤ (‖ξ'‖ + ξ₀) / 2 := by
      dsimp only [a₁]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have h1 : ‖ξ' + rotTang b₀‖ ≤ ‖ξ'‖ + ξ₀ :=
        (norm_add_le _ _).trans (by rw [rotTang_norm hb0, hb0_norm])
      linarith
    have ha2_le : ‖a₂‖ ≤ (‖ξ'‖ + ξ₀) / 2 := by
      dsimp only [a₂]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have h1 : ‖ξ' - rotTang b₀‖ ≤ ‖ξ'‖ + ξ₀ :=
        (norm_sub_le _ _).trans (by rw [rotTang_norm hb0, hb0_norm])
      linarith
    have hbsum : b₀ + b₁ + b₂ = 0 := by
      have hsub : a₁ - a₂ = rotTang b₀ := by
        dsimp only [a₁, a₂]
        rw [← smul_sub, show (ξ' + rotTang b₀) - (ξ' - rotTang b₀) = (2 : ℝ) • rotTang b₀ by
          rw [two_smul]; abel, smul_smul, show ((1 : ℝ) / 2) * 2 = 1 by norm_num, one_smul]
      have h1 : b₁ + b₂ = rotTang (a₁ - a₂) := by
        dsimp only [b₁, b₂]; rw [rotTang_sub]; abel
      rw [add_assoc, h1, hsub, rotTang_rotTang hb0, add_neg_cancel]
    have hasum : (0 : R3) + a₁ + a₂ = ξ' := by
      dsimp only [a₁, a₂]
      rw [zero_add, ← smul_add,
        show (ξ' + rotTang b₀) + (ξ' - rotTang b₀) = (2 : ℝ) • ξ' by rw [two_smul]; abel,
        smul_smul, show ((1 : ℝ) / 2) * 2 = 1 by norm_num, one_smul]
    have h := hprobe 0 b₀ a₁ b₁ a₂ b₂
      rfl hb0 (inner_zero_left _) (by rw [hb0_norm, norm_zero]; ring)
      ha10 hb10 rotTang_inner_self (rotTang_norm ha10).symm ha1_le
      ha20 hb20 (by dsimp only [b₂]; rw [inner_neg_right, rotTang_inner_self, neg_zero])
      (by dsimp only [b₂]; rw [norm_neg, rotTang_norm ha20]) ha2_le
      hbsum hasum
    rwa [hI_eval] at h
  have hFV_smul : ∀ (c : ℝ) (w : R3), F_V (c • w) = (c : ℂ) * F_V w := fun c w => by
    dsimp only [F_V, hybridSineFourier]
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
    rw [real_inner_smul_right]; push_cast; ring
  have hFV_neg : ∀ w : R3, F_V (-w) = -F_V w := fun w => by
    have h1 := hFV_smul (-1) w
    simpa using h1
  have hcomp_bd : ∀ (u : R3), u 0 = 0 → ‖u‖ = 1 → ‖F_V u‖ ≤ M_I / ξ₀ := fun u hu0 hu1 => by
    have hp := hunit u hu0 hu1
    have hm := hunit (-u) (by simp [hu0]) (by rw [norm_neg, hu1])
    rw [hFV_neg, hFV_smul] at hp
    have hneg_u : -(ξ₀ • -u) = ξ₀ • u := by rw [smul_neg, neg_neg]
    rw [hneg_u, hFV_smul] at hm
    have hdiff : (2 * ξ₀ : ℂ) * F_V u =
        (F_A + (ξ₀ : ℂ) * F_V u + Complex.I * F_V ξ') -
        (F_A + -((ξ₀ : ℂ) * F_V u) + Complex.I * F_V ξ') := by ring
    have h2 : 2 * ξ₀ * ‖F_V u‖ ≤ 2 * M_I := by
      have heq : 2 * ξ₀ * ‖F_V u‖ = ‖(2 * ξ₀ : ℂ) * F_V u‖ := by
        rw [norm_mul, show (2 * ξ₀ : ℂ) = ((2 * ξ₀ : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      rw [heq, hdiff]
      exact (norm_sub_le _ _).trans (by linarith)
    rw [le_div_iff₀ hξ₀]
    linarith
  have hV1 : ‖F_V (b3 1)‖ ≤ M_I / ξ₀ :=
    hcomp_bd (b3 1) (by simp [b3, EuclideanSpace.basisFun_apply]) (b3.orthonormal.1 1)
  have hV2 : ‖F_V (b3 2)‖ ≤ M_I / ξ₀ :=
    hcomp_bd (b3 2) (by simp [b3, EuclideanSpace.basisFun_apply]) (b3.orthonormal.1 2)
  have hV1_eq : F_V (b3 1) = hybridSineFourier L ξ₀ ξ' (fun x => (x0Shift L x) ^ 2 * V x 1) := by
    dsimp only [F_V, hybridSineFourier]
    refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
    rw [real_inner_comm (b3 1) (V x), sl_inner_b3 1]
  have hV2_eq : F_V (b3 2) = hybridSineFourier L ξ₀ ξ' (fun x => (x0Shift L x) ^ 2 * V x 2) := by
    dsimp only [F_V, hybridSineFourier]
    refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
    rw [real_inner_comm (b3 2) (V x), sl_inner_b3 2]
  have hFA_sum : ‖F_A + Complex.I * F_V ξ'‖ ≤ M_I := by
    have hp := hunit (b3 1) (by simp [b3, EuclideanSpace.basisFun_apply]) (b3.orthonormal.1 1)
    have hm := hunit (-b3 1) (by simp [b3, EuclideanSpace.basisFun_apply])
      (by rw [norm_neg, b3.orthonormal.1 1])
    rw [hFV_neg, hFV_smul] at hp
    have hneg_u : -(ξ₀ • -b3 1) = ξ₀ • b3 1 := by rw [smul_neg, neg_neg]
    rw [hneg_u, hFV_smul] at hm
    have hsum : (2 : ℂ) * (F_A + Complex.I * F_V ξ') =
        (F_A + -((ξ₀ : ℂ) * F_V (b3 1)) + Complex.I * F_V ξ') +
        (F_A + (ξ₀ : ℂ) * F_V (b3 1) + Complex.I * F_V ξ') := by ring
    have h2 : 2 * ‖F_A + Complex.I * F_V ξ'‖ ≤ 2 * M_I := by
      have heq : 2 * ‖F_A + Complex.I * F_V ξ'‖ = ‖(2 : ℂ) * (F_A + Complex.I * F_V ξ')‖ := by
        rw [norm_mul, Complex.norm_ofNat]
      rw [heq, hsum]
      exact (norm_add_le _ _).trans (by linarith)
    linarith
  have hFV_ξ_eq : F_V ξ' = (ξ' 1 : ℂ) * F_V (b3 1) + (ξ' 2 : ℂ) * F_V (b3 2) := by
    have hξ_exp : ξ' = ξ' 1 • b3 1 + ξ' 2 • b3 2 := by
      ext j; fin_cases j <;> simp [hξ0, b3, EuclideanSpace.basisFun_apply]
    dsimp only [F_V, hybridSineFourier]
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hint_V (b3 1)).const_mul _) ((hint_V (b3 2)).const_mul _)]
    refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
    have hin : ⟪V x, ξ'⟫_ℝ = ξ' 1 * ⟪V x, b3 1⟫_ℝ + ξ' 2 * ⟪V x, b3 2⟫_ℝ := by
      conv_lhs => rw [hξ_exp]
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    rw [hin]; push_cast; ring
  have hFV_ξ_bd : ‖Complex.I * F_V ξ'‖ ≤ (2 * ‖ξ'‖ / ξ₀) * M_I := by
    rw [norm_mul, Complex.norm_I, one_mul, hFV_ξ_eq]
    have h1 : |ξ' 1| ≤ ‖ξ'‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ' (1 : Fin 3)
    have h2 : |ξ' 2| ≤ ‖ξ'‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ' (2 : Fin 3)
    have hM_nn : 0 ≤ M_I / ξ₀ := le_trans (norm_nonneg _) hV1
    have ht1 : ‖(ξ' 1 : ℂ) * F_V (b3 1)‖ ≤ ‖ξ'‖ * (M_I / ξ₀) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul h1 hV1 (norm_nonneg _) (norm_nonneg _)
    have ht2 : ‖(ξ' 2 : ℂ) * F_V (b3 2)‖ ≤ ‖ξ'‖ * (M_I / ξ₀) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul h2 hV2 (norm_nonneg _) (norm_nonneg _)
    calc ‖(ξ' 1 : ℂ) * F_V (b3 1) + (ξ' 2 : ℂ) * F_V (b3 2)‖
        ≤ ‖(ξ' 1 : ℂ) * F_V (b3 1)‖ + ‖(ξ' 2 : ℂ) * F_V (b3 2)‖ := norm_add_le _ _
      _ ≤ ‖ξ'‖ * (M_I / ξ₀) + ‖ξ'‖ * (M_I / ξ₀) := add_le_add ht1 ht2
      _ = (2 * ‖ξ'‖ / ξ₀) * M_I := by ring
  have hFA_bd : ‖F_A‖ ≤ (1 + 2 * ‖ξ'‖ / ξ₀) * M_I := by
    have hsub : F_A = (F_A + Complex.I * F_V ξ') - Complex.I * F_V ξ' := by ring
    rw [hsub]
    calc ‖(F_A + Complex.I * F_V ξ') - Complex.I * F_V ξ'‖
        ≤ ‖F_A + Complex.I * F_V ξ'‖ + ‖Complex.I * F_V ξ'‖ := norm_sub_le _ _
      _ ≤ M_I + (2 * ‖ξ'‖ / ξ₀) * M_I := add_le_add hFA_sum hFV_ξ_bd
      _ = (1 + 2 * ‖ξ'‖ / ξ₀) * M_I := by ring
  exact ⟨hV1_eq ▸ hV1, hV2_eq ▸ hV2, hFA_bd⟩

/-- **Family C Rational 4-Configuration Hybrid Fourier Extraction (ZERO Square Roots!):**
Uses the explicit square-root-free rational parametrization
`(y₀, y₁) = (ρ + s ξ₀ + α, s ξ₀ + α)` (`s ∈ {1, 2}`) with `±d` sign flips to isolate
`hybridSineFourier L ξ₀ ξ'` of `(sin(α s) + α s cos(α s)) V_0 + s sin(α s) Q`! -/
lemma familyC_hybrid_extract {L ξ₀ α M_I : ℝ} (hξ₀ : 0 < ξ₀) (hα : 0 < α)
    {V : R3 → R3} (hV : Continuous V) {Q : R3 → ℝ} (hQ : Continuous Q)
    {ξ' : R3} (hξ0 : ξ' 0 = 0)
    (hprobe : ∀ (a₀ b₀ a₁ b₁ a₂ b₂ : R3),
      a₀ 0 = 0 → b₀ 0 = 0 → ⟪a₀, b₀⟫_ℝ = 0 → ‖b₀‖ ^ 2 = ξ₀ ^ 2 + ‖a₀‖ ^ 2 →
      ‖b₀‖ ≤ 4 * (‖ξ'‖ + ξ₀) + 2 * α →
      a₁ 0 = 0 → b₁ 0 = 0 → ⟪a₁, b₁⟫_ℝ = 0 → ‖b₁‖ ^ 2 = α ^ 2 + ‖a₁‖ ^ 2 →
      ‖b₁‖ ≤ 4 * (‖ξ'‖ + ξ₀) + 2 * α →
      a₂ 0 = 0 → b₂ 0 = 0 → ⟪a₂, b₂⟫_ℝ = 0 → ‖a₂‖ = ‖b₂‖ →
      ‖a₂‖ ≤ 4 * (‖ξ'‖ + ξ₀) + 2 * α →
      b₀ + b₁ + b₂ = 0 → a₀ + a₁ + a₂ = ξ' →
      ‖∫ x in boxSetND b3 L,
          (Real.sin (ξ₀ * x0Shift L x) : ℂ) * Complex.exp (Complex.I * (⟪ξ', x⟫_ℝ : ℂ)) *
            (((Real.sin (α * x0Shift L x) + α * x0Shift L x * Real.cos (α * x0Shift L x)) *
                V x 0 + x0Shift L x * Real.sin (α * x0Shift L x) * Q x : ℝ) +
              ((x0Shift L x * Real.sin (α * x0Shift L x) : ℝ) : ℂ) *
                ((⟪V x, -b₀⟫_ℝ : ℂ) + Complex.I * (⟪V x, ξ' - a₀⟫_ℝ : ℂ)))‖ ≤ M_I) :
    ‖hybridSineFourier L ξ₀ ξ'
        (fun x => (Real.sin (α * x0Shift L x) + α * x0Shift L x * Real.cos (α * x0Shift L x)) *
          V x 0 + x0Shift L x * Real.sin (α * x0Shift L x) * Q x)‖ ≤
      (1 + 8 * (‖ξ'‖ + ξ₀ + α) / ξ₀) * M_I := by
  set u := (tangFrame ξ').1
  set v := (tangFrame ξ').2
  have ⟨hu0, hv0, hu1, hv1, huv, hξ_eq⟩ := tangFrame_spec hξ0
  set ρ : ℝ := ‖ξ'‖
  have hρ_nn : 0 ≤ ρ := norm_nonneg ξ'
  have hker_c : Continuous (fun x : R3 =>
      (Real.sin (ξ₀ * x0Shift L x) : ℂ) * Complex.exp (Complex.I * (⟪ξ', x⟫_ℝ : ℂ))) :=
    (Complex.continuous_ofReal.comp
      (Real.continuous_sin.comp (continuous_const.mul (contDiff_x0Shift L).continuous))).mul
      (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp (innerSL ℝ ξ').continuous)))
  let F_C : ℂ := hybridSineFourier L ξ₀ ξ'
    (fun x => (Real.sin (α * x0Shift L x) + α * x0Shift L x * Real.cos (α * x0Shift L x)) *
      V x 0 + x0Shift L x * Real.sin (α * x0Shift L x) * Q x)
  let G_V (w : R3) : ℂ := hybridSineFourier L ξ₀ ξ'
    (fun x => x0Shift L x * Real.sin (α * x0Shift L x) * ⟪V x, w⟫_ℝ)
  have hsinα_c : Continuous (fun x : R3 => Real.sin (α * x0Shift L x)) :=
    Real.continuous_sin.comp (continuous_const.mul (contDiff_x0Shift L).continuous)
  have hcosα_c : Continuous (fun x : R3 => Real.cos (α * x0Shift L x)) :=
    Real.continuous_cos.comp (continuous_const.mul (contDiff_x0Shift L).continuous)
  have hint_C : IntegrableOn (fun x : R3 =>
      (Real.sin (ξ₀ * x0Shift L x) : ℂ) * Complex.exp (Complex.I * (⟪ξ', x⟫_ℝ : ℂ)) *
        (((Real.sin (α * x0Shift L x) + α * x0Shift L x * Real.cos (α * x0Shift L x)) *
          V x 0 + x0Shift L x * Real.sin (α * x0Shift L x) * Q x : ℝ) : ℂ))
      (boxSetND b3 L) volume :=
    integrableOn_boxSetND_of_continuousC b3 L
      (hker_c.mul (Complex.continuous_ofReal.comp
        (((hsinα_c.add ((continuous_const.mul (contDiff_x0Shift L).continuous).mul hcosα_c)).mul
            ((EuclideanSpace.proj (0 : Fin 3)).continuous.comp hV)).add
          (((contDiff_x0Shift L).continuous.mul hsinα_c).mul hQ))))
  have hint_GV : ∀ w : R3, IntegrableOn (fun x : R3 =>
      (Real.sin (ξ₀ * x0Shift L x) : ℂ) * Complex.exp (Complex.I * (⟪ξ', x⟫_ℝ : ℂ)) *
        ((x0Shift L x * Real.sin (α * x0Shift L x) * ⟪V x, w⟫_ℝ : ℝ) : ℂ))
      (boxSetND b3 L) volume := fun w =>
    integrableOn_boxSetND_of_continuousC b3 L
      (hker_c.mul (Complex.continuous_ofReal.comp
        (((contDiff_x0Shift L).continuous.mul hsinα_c).mul (hV.inner continuous_const))))
  have hI_eval : ∀ (c₀ d₀ : ℝ),
      (∫ x in boxSetND b3 L,
        (Real.sin (ξ₀ * x0Shift L x) : ℂ) * Complex.exp (Complex.I * (⟪ξ', x⟫_ℝ : ℂ)) *
          (((Real.sin (α * x0Shift L x) + α * x0Shift L x * Real.cos (α * x0Shift L x)) *
              V x 0 + x0Shift L x * Real.sin (α * x0Shift L x) * Q x : ℝ) +
            ((x0Shift L x * Real.sin (α * x0Shift L x) : ℝ) : ℂ) *
              ((⟪V x, -(d₀ • v)⟫_ℝ : ℂ) + Complex.I * (⟪V x, ξ' - c₀ • u⟫_ℝ : ℂ)))) =
        F_C - (d₀ : ℂ) * G_V v + Complex.I * ((ρ - c₀ : ℝ) : ℂ) * G_V u := fun c₀ d₀ => by
    have hpt : (fun x : R3 =>
        (Real.sin (ξ₀ * x0Shift L x) : ℂ) * Complex.exp (Complex.I * (⟪ξ', x⟫_ℝ : ℂ)) *
          (((Real.sin (α * x0Shift L x) + α * x0Shift L x * Real.cos (α * x0Shift L x)) *
              V x 0 + x0Shift L x * Real.sin (α * x0Shift L x) * Q x : ℝ) +
            ((x0Shift L x * Real.sin (α * x0Shift L x) : ℝ) : ℂ) *
              ((⟪V x, -(d₀ • v)⟫_ℝ : ℂ) + Complex.I * (⟪V x, ξ' - c₀ • u⟫_ℝ : ℂ)))) =
        fun x =>
          ((Real.sin (ξ₀ * x0Shift L x) : ℂ) * Complex.exp (Complex.I * (⟪ξ', x⟫_ℝ : ℂ)) *
              (((Real.sin (α * x0Shift L x) + α * x0Shift L x * Real.cos (α * x0Shift L x)) *
                V x 0 + x0Shift L x * Real.sin (α * x0Shift L x) * Q x : ℝ) : ℂ) +
            (-(d₀ : ℂ)) * ((Real.sin (ξ₀ * x0Shift L x) : ℂ) *
              Complex.exp (Complex.I * (⟪ξ', x⟫_ℝ : ℂ)) *
              ((x0Shift L x * Real.sin (α * x0Shift L x) * ⟪V x, v⟫_ℝ : ℝ) : ℂ))) +
          (Complex.I * ((ρ - c₀ : ℝ) : ℂ)) * ((Real.sin (ξ₀ * x0Shift L x) : ℂ) *
            Complex.exp (Complex.I * (⟪ξ', x⟫_ℝ : ℂ)) *
            ((x0Shift L x * Real.sin (α * x0Shift L x) * ⟪V x, u⟫_ℝ : ℝ) : ℂ)) := by
      ext x
      have h1 : ⟪V x, -(d₀ • v)⟫_ℝ = -d₀ * ⟪V x, v⟫_ℝ := by
        rw [inner_neg_right, real_inner_smul_right]; ring
      have h2 : ⟪V x, ξ' - c₀ • u⟫_ℝ = (ρ - c₀) * ⟪V x, u⟫_ℝ := by
        rw [hξ_eq, ← sub_smul, real_inner_smul_right]
      rw [h1, h2]; push_cast; ring
    have hCGV : IntegrableOn (fun x : R3 =>
        (Real.sin (ξ₀ * x0Shift L x) : ℂ) * Complex.exp (Complex.I * (⟪ξ', x⟫_ℝ : ℂ)) *
          (((Real.sin (α * x0Shift L x) +
              α * x0Shift L x * Real.cos (α * x0Shift L x)) * V x 0 +
            x0Shift L x * Real.sin (α * x0Shift L x) * Q x : ℝ) : ℂ) +
        (-(d₀ : ℂ)) * ((Real.sin (ξ₀ * x0Shift L x) : ℂ) *
          Complex.exp (Complex.I * (⟪ξ', x⟫_ℝ : ℂ)) *
          ((x0Shift L x * Real.sin (α * x0Shift L x) * ⟪V x, v⟫_ℝ : ℝ) : ℂ)))
        (boxSetND b3 L) volume := hint_C.add ((hint_GV v).const_mul _)
    rw [hpt, integral_add hCGV ((hint_GV u).const_mul _),
      integral_add hint_C ((hint_GV v).const_mul _), integral_const_mul, integral_const_mul]
    dsimp only [F_C, G_V, hybridSineFourier]; ring
  -- Rational average lemma: for any `(y₀, y₁)` with `y₀ - y₁ = ρ`, `y₀ ≥ ξ₀`, `y₁ ≥ α`, and
  -- `y₀ + y₁ ≤ 4 (ρ + ξ₀) + 2 α`, averaging the `+d` and `-d` configs gives
  -- `‖F_C + I * (ρ - c₀) * G_V u‖ ≤ M_I`!
  have hrat_avg : ∀ (y₀ y₁ : ℝ), y₀ - y₁ = ρ → ξ₀ ≤ y₀ → α ≤ y₁ →
      y₀ + y₁ ≤ 4 * (ρ + ξ₀) + 2 * α →
      ‖F_C + Complex.I * ((ρ - (y₀ ^ 2 - ξ₀ ^ 2) / (2 * y₀) : ℝ) : ℂ) * G_V u‖ ≤ M_I := by
    intro y₀ y₁ hdiff hy0 hy1 hysum
    have hy0_pos : 0 < y₀ := lt_of_lt_of_le hξ₀ hy0
    have hy1_pos : 0 < y₁ := lt_of_lt_of_le hα hy1
    set c₀ : ℝ := (y₀ ^ 2 - ξ₀ ^ 2) / (2 * y₀)
    set d₀ : ℝ := (y₀ ^ 2 + ξ₀ ^ 2) / (2 * y₀)
    set c₁ : ℝ := -((y₁ ^ 2 - α ^ 2) / (2 * y₁))
    set d₁ : ℝ := -((y₁ ^ 2 + α ^ 2) / (2 * y₁))
    set c₂ : ℝ := d₀ + d₁
    set d₂ : ℝ := -(d₀ + d₁)
    have hd0_pos : 0 ≤ d₀ := by dsimp only [d₀]; positivity
    have hd0_le : d₀ ≤ y₀ := by
      dsimp only [d₀]
      rw [div_le_iff₀ (by positivity : 0 < 2 * y₀)]
      nlinarith [sq_nonneg (y₀ - ξ₀)]
    have hd1_abs : |d₁| ≤ y₁ := by
      dsimp only [d₁]
      rw [abs_neg, abs_of_nonneg (by positivity), div_le_iff₀ (by positivity : 0 < 2 * y₁)]
      nlinarith [sq_nonneg (y₁ - α)]
    have hc2_abs : |c₂| ≤ y₀ + y₁ := by
      dsimp only [c₂]
      exact (abs_add_le d₀ d₁).trans (by rw [abs_of_nonneg hd0_pos]; linarith)
    have hsign : ∀ s : ℝ, s ^ 2 = 1 →
        ‖F_C - ((s * d₀ : ℝ) : ℂ) * G_V v + Complex.I * ((ρ - c₀ : ℝ) : ℂ) * G_V u‖ ≤ M_I := by
      intro s hs
      have hs_abs : |s| = 1 :=
        (sq_eq_sq₀ (abs_nonneg s) zero_le_one).mp (by rw [sq_abs, hs, one_pow])
      have h := hprobe (c₀ • u) ((s * d₀) • v) (c₁ • u) ((s * d₁) • v) (c₂ • u) ((s * d₂) • v)
        (by change _ * u 0 = 0; rw [hu0, mul_zero]) (by change _ * v 0 = 0; rw [hv0, mul_zero])
        (by rw [real_inner_smul_left, real_inner_smul_right, huv]; ring)
        (by rw [norm_smul, norm_smul, hu1, hv1, mul_one, mul_one, Real.norm_eq_abs,
              Real.norm_eq_abs, sq_abs, sq_abs, mul_pow, hs, one_mul]
            dsimp only [c₀, d₀]; field_simp [hy0_pos.ne']; ring)
        (by rw [norm_smul, hv1, mul_one, Real.norm_eq_abs, abs_mul, hs_abs, one_mul,
              abs_of_nonneg hd0_pos]; linarith)
        (by change _ * u 0 = 0; rw [hu0, mul_zero]) (by change _ * v 0 = 0; rw [hv0, mul_zero])
        (by rw [real_inner_smul_left, real_inner_smul_right, huv]; ring)
        (by rw [norm_smul, norm_smul, hu1, hv1, mul_one, mul_one, Real.norm_eq_abs,
              Real.norm_eq_abs, sq_abs, sq_abs, mul_pow, hs, one_mul]
            dsimp only [c₁, d₁]; field_simp [hy1_pos.ne']; ring)
        (by rw [norm_smul, hv1, mul_one, Real.norm_eq_abs, abs_mul, hs_abs, one_mul]; linarith)
        (by change _ * u 0 = 0; rw [hu0, mul_zero]) (by change _ * v 0 = 0; rw [hv0, mul_zero])
        (by rw [real_inner_smul_left, real_inner_smul_right, huv]; ring)
        (by rw [norm_smul, norm_smul, hu1, hv1, mul_one, mul_one, Real.norm_eq_abs,
              Real.norm_eq_abs, abs_mul, hs_abs, one_mul]; dsimp only [c₂, d₂]; rw [abs_neg])
        (by rw [norm_smul, hu1, mul_one, Real.norm_eq_abs]; linarith)
        (by rw [← add_smul, ← add_smul]
            have hz : s * d₀ + s * d₁ + s * d₂ = 0 := by dsimp only [d₂]; ring
            rw [hz, zero_smul])
        (by rw [← add_smul, ← add_smul, hξ_eq]; congr 1
            have hsum : c₀ + c₁ + c₂ = y₀ - y₁ := by
              dsimp only [c₀, d₀, c₁, d₁, c₂]; field_simp [hy0_pos.ne', hy1_pos.ne']; ring
            rw [hsum, hdiff])
      rwa [hI_eval] at h
    have hp := hsign 1 (by norm_num)
    have hm := hsign (-1) (by norm_num)
    simp only [one_mul, neg_mul, Complex.ofReal_neg, sub_neg_eq_add] at hp hm
    have havg : (2 : ℂ) * (F_C + Complex.I * ((ρ - c₀ : ℝ) : ℂ) * G_V u) =
        (F_C - (d₀ : ℂ) * G_V v + Complex.I * ((ρ - c₀ : ℝ) : ℂ) * G_V u) +
        (F_C + (d₀ : ℂ) * G_V v + Complex.I * ((ρ - c₀ : ℝ) : ℂ) * G_V u) := by ring
    have h2 : 2 * ‖F_C + Complex.I * ((ρ - c₀ : ℝ) : ℂ) * G_V u‖ ≤ 2 * M_I := by
      have heq : 2 * ‖F_C + Complex.I * ((ρ - c₀ : ℝ) : ℂ) * G_V u‖ =
          ‖(2 : ℂ) * (F_C + Complex.I * ((ρ - c₀ : ℝ) : ℂ) * G_V u)‖ := by
        rw [norm_mul, Complex.norm_ofNat]
      rw [heq, havg]
      exact (norm_add_le _ _).trans (by linarith)
    linarith
  set y₀ : ℝ := ρ + ξ₀ + α
  set y₁ : ℝ := ξ₀ + α
  set y₀' : ℝ := ρ + 2 * ξ₀ + α
  set y₁' : ℝ := 2 * ξ₀ + α
  have hA1 := hrat_avg y₀ y₁ (by dsimp only [y₀, y₁]; ring) (by dsimp only [y₀]; linarith)
    (by dsimp only [y₁]; linarith) (by dsimp only [y₀, y₁]; linarith)
  have hA2 := hrat_avg y₀' y₁' (by dsimp only [y₀', y₁']; ring) (by dsimp only [y₀']; linarith)
    (by dsimp only [y₁']; linarith) (by dsimp only [y₀', y₁']; linarith)
  set c₀ : ℝ := (y₀ ^ 2 - ξ₀ ^ 2) / (2 * y₀)
  set c₀' : ℝ := (y₀' ^ 2 - ξ₀ ^ 2) / (2 * y₀')
  have hy0_pos : 0 < y₀ := by dsimp only [y₀]; linarith
  have hy0'_pos : 0 < y₀' := by dsimp only [y₀']; linarith
  have hcdiff_ge : ξ₀ / 2 ≤ c₀' - c₀ := by
    have heq : c₀' - c₀ = ξ₀ / 2 + ξ₀ ^ 3 / (2 * y₀ * y₀') := by
      dsimp only [c₀, c₀']
      have hy_rel : y₀' = y₀ + ξ₀ := by dsimp only [y₀, y₀']; ring
      rw [hy_rel]
      field_simp [hy0_pos.ne', (show 0 < y₀ + ξ₀ by linarith).ne']
      ring
    rw [heq]
    have hpos : 0 ≤ ξ₀ ^ 3 / (2 * y₀ * y₀') := by positivity
    linarith
  have hcdiff_pos : 0 < c₀' - c₀ := by linarith
  have hM_nn : 0 ≤ M_I := le_trans (norm_nonneg _) hA1
  have hGV_bd : ‖G_V u‖ ≤ 4 * M_I / ξ₀ := by
    have hdiff_eq : (Complex.I * ((c₀' - c₀ : ℝ) : ℂ)) * G_V u =
        (F_C + Complex.I * ((ρ - c₀ : ℝ) : ℂ) * G_V u) -
        (F_C + Complex.I * ((ρ - c₀' : ℝ) : ℂ) * G_V u) := by push_cast; ring
    have hmul : (c₀' - c₀) * ‖G_V u‖ ≤ 2 * M_I := by
      have heq : (c₀' - c₀) * ‖G_V u‖ = ‖(Complex.I * ((c₀' - c₀ : ℝ) : ℂ)) * G_V u‖ := by
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hcdiff_pos]
      rw [heq, hdiff_eq]
      exact (norm_sub_le _ _).trans (by linarith)
    have h1 : (ξ₀ / 2) * ‖G_V u‖ ≤ 2 * M_I :=
      (mul_le_mul_of_nonneg_right hcdiff_ge (norm_nonneg _)).trans hmul
    rw [le_div_iff₀ hξ₀]; linarith
  have hρc₀ : |ρ - c₀| ≤ 2 * (ρ + ξ₀ + α) := by
    have hc0_nn : 0 ≤ c₀ := by
      dsimp only [c₀]
      have h1 : ξ₀ ^ 2 ≤ y₀ ^ 2 :=
        pow_le_pow_left₀ hξ₀.le (by dsimp only [y₀]; linarith) 2
      exact div_nonneg (by linarith) (by positivity)
    have hc0_le : c₀ ≤ y₀ := by
      dsimp only [c₀]
      rw [div_le_iff₀ (by positivity : 0 < 2 * y₀)]
      nlinarith [sq_nonneg ξ₀]
    rw [abs_le]
    constructor <;> dsimp only [y₀] at hc0_le ⊢ <;> linarith
  have hFC_sub : F_C = (F_C + Complex.I * ((ρ - c₀ : ℝ) : ℂ) * G_V u) -
      Complex.I * ((ρ - c₀ : ℝ) : ℂ) * G_V u := by ring
  rw [show hybridSineFourier L ξ₀ ξ'
        (fun x => (Real.sin (α * x0Shift L x) + α * x0Shift L x * Real.cos (α * x0Shift L x)) *
          V x 0 + x0Shift L x * Real.sin (α * x0Shift L x) * Q x) = F_C from rfl, hFC_sub]
  have hterm2 : ‖Complex.I * ((ρ - c₀ : ℝ) : ℂ) * G_V u‖ ≤
      (8 * (ρ + ξ₀ + α) / ξ₀) * M_I := by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |ρ - c₀| * ‖G_V u‖ ≤ (2 * (ρ + ξ₀ + α)) * (4 * M_I / ξ₀) :=
          mul_le_mul hρc₀ hGV_bd (norm_nonneg _) (by positivity)
      _ = (8 * (ρ + ξ₀ + α) / ξ₀) * M_I := by ring
  calc ‖(F_C + Complex.I * ((ρ - c₀ : ℝ) : ℂ) * G_V u) -
          Complex.I * ((ρ - c₀ : ℝ) : ℂ) * G_V u‖
      ≤ ‖F_C + Complex.I * ((ρ - c₀ : ℝ) : ℂ) * G_V u‖ +
          ‖Complex.I * ((ρ - c₀ : ℝ) : ℂ) * G_V u‖ := norm_sub_le _ _
    _ ≤ M_I + (8 * (ρ + ξ₀ + α) / ξ₀) * M_I := add_le_add hA1 hterm2
    _ = (1 + 8 * (ρ + ξ₀ + α) / ξ₀) * M_I := by ring

/-- Fixed frequency `α := π / (2 L)` used in Family C so `α * (x 0 + L / 2) ∈ [0, π / 2]`. -/
noncomputable def pdAlpha (L : ℝ) : ℝ := Real.pi / (2 * L)

lemma pdAlpha_pos {L : ℝ} (hL : 0 < L) : 0 < pdAlpha L := by
  unfold pdAlpha; positivity

/-- Unified exponential hybrid-Fourier constant for Track G Rung 2. -/
noncomputable def pdConvFourierConst (L M_A M_q : ℝ) (N k : ℕ) : ℝ :=
  8 * (13 + 8 * L / Real.pi) * convLinConst L M_A M_q N k *
    ((1 + L + 3 + 2 * L) * convVolConst L * Real.exp (2 * pdAlpha L * (L + 1))) ^ (k + 2)

/-- Unified exponential hybrid-Fourier growth rate for Track G Rung 2. -/
noncomputable def pdConvFourierRate (L : ℝ) (k : ℕ) : ℝ :=
  4 * ((k : ℝ) + 2) * (L + 1) + 1

lemma pdConvFourierConst_nonneg {L M_A M_q : ℝ} (hL : 0 < L) (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q)
    (N k : ℕ) : 0 ≤ pdConvFourierConst L M_A M_q N k := by
  unfold pdConvFourierConst
  have h1 := convLinConst_nonneg (L := L) hMA hMq N k
  have h2 := convVolConst_pos L
  positivity

lemma pdConvFourierRate_pos {L : ℝ} (hL : 0 < L) (k : ℕ) : 0 < pdConvFourierRate L k := by
  unfold pdConvFourierRate; positivity

/-- **Simultaneous Hybrid Sine-Fourier Stability Bounds for `W_{V,1}`, `W_{V,2}`, `F_A`, `F_C`:**
From `Γ × Γ` DtN control (`VanishesInaccFace L g`, `VanishesInaccFace L h`) of error `δ ∈ (0, 1]`,
bounds the hybrid sine-Fourier transform of all 4 target combinations for every `ξ₀ ≥ π / L`
and every tangential `ξ'` (`ξ' 0 = 0`)! -/
theorem pdConvSchrod_hybrid_fourier_bounds_3D
    {L M_A M_q δ : ℝ} (hL : 0 < L) (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (N : ℕ) {k : ℕ} (hk : k ∈ Finset.Icc 1 N)
    {A B_vec : ℕ → R3 → R3}
    (hA_c : ∀ j ∈ Finset.Icc 1 N, Continuous (A j))
    (hA_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖A j x‖ ≤ M_A)
    (hB_c : ∀ j ∈ Finset.Icc 1 N, Continuous (B_vec j))
    (hB_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖B_vec j x‖ ≤ M_A)
    {q p : ℕ → R3 → ℝ}
    (hq_c : ∀ j ∈ Finset.Icc 1 N, Continuous (q (j + 1)))
    (hq_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q (j + 1) x| ≤ M_q)
    (hp_c : ∀ j ∈ Finset.Icc 1 N, Continuous (p (j + 1)))
    (hp_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |p (j + 1) x| ≤ M_q)
    (heqA : ∀ j, 1 ≤ j → j < k → ∀ x ∈ closedBox3 L, A j x = B_vec j x)
    (heqq : ∀ j, 1 ≤ j → j < k → ∀ x ∈ closedBox3 L, q (j + 1) x = p (j + 1) x)
    (hDtN : ∀ (g : R3 → ℝ) (hg : ContDiff ℝ 2 g)
      (_hv_g : VanishesInaccFace L g)
      (hsm : harmLiftC1Norm hL g hg ≤ convSchrodRadius L M_A M_q N)
      (h : R3 → ℝ) (hh : ContDiff ℝ 2 h) (_hv_h : VanishesInaccFace L h),
      |weakConvSchrodDtN hL hMA hMq N hA_c hA_b hq_c hq_b hg hsm
          (embH1 L hL h (hh.of_le (by norm_num))) -
        weakConvSchrodDtN hL hMA hMq N hB_c hB_b hp_c hp_b hg hsm
          (embH1 L hL h (hh.of_le (by norm_num)))| ≤
        δ * ‖embH1 L hL h (hh.of_le (by norm_num))‖)
    {ξ₀ : ℝ} (hξ₀ : Real.pi / L ≤ ξ₀) {ξ' : R3} (hξ0 : ξ' 0 = 0) :
    let s : R3 → ℝ := x0Shift L
    let α : ℝ := pdAlpha L
    let W1 : R3 → ℝ := fun x => s x ^ (k + 1) * (A k x - B_vec k x) 1
    let W2 : R3 → ℝ := fun x => s x ^ (k + 1) * (A k x - B_vec k x) 2
    let FA : R3 → ℝ := fun x =>
      ((k : ℝ) + 1) * (s x ^ k * (A k x - B_vec k x) 0 +
        s x ^ (k + 1) * (q (k + 1) x - p (k + 1) x))
    let FC : R3 → ℝ := fun x =>
      ((k : ℝ) * s x ^ (k - 1) * Real.sin (α * s x) +
          α * s x ^ k * Real.cos (α * s x)) * (A k x - B_vec k x) 0 +
        ((k : ℝ) + 1) * s x ^ k * Real.sin (α * s x) * (q (k + 1) x - p (k + 1) x)
    let E := pdConvFourierConst L M_A M_q N k *
      Real.exp (pdConvFourierRate L k * (‖ξ'‖ + ξ₀)) * δ ^ (1 / ((k : ℝ) + 2))
    ‖hybridSineFourier L ξ₀ ξ' W1‖ ≤ E ∧
    ‖hybridSineFourier L ξ₀ ξ' W2‖ ≤ E ∧
    ‖hybridSineFourier L ξ₀ ξ' FA‖ ≤ E ∧
    ‖hybridSineFourier L ξ₀ ξ' FC‖ ≤ E := by
  intro s α W1 W2 FA FC E
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hξ₀_pos : 0 < ξ₀ := lt_of_lt_of_le (by positivity) hξ₀
  have hα_pos : 0 < α := pdAlpha_pos hL
  have hinv_ξ₀ : 1 / ξ₀ ≤ L / Real.pi := by
    rw [div_le_div_iff₀ hξ₀_pos Real.pi_pos]
    have h1 := (div_le_iff₀ hL).mp hξ₀
    linarith
  let Vtilde : R3 → R3 := fun x => s x ^ (k - 1) • (A k x - B_vec k x)
  let Qtilde : R3 → ℝ := fun x =>
    ((k : ℝ) + 1) * s x ^ (k - 1) * (q (k + 1) x - p (k + 1) x) +
      ((k - 1 : ℕ) : ℝ) * s x ^ (k - 2) * (A k x - B_vec k x) 0
  have hVtilde_c : Continuous Vtilde :=
    ((contDiff_x0Shift L).continuous.pow (k - 1)).smul ((hA_c k hk).sub (hB_c k hk))
  have hQtilde_c : Continuous Qtilde :=
    ((continuous_const.mul ((contDiff_x0Shift L).continuous.pow (k - 1))).mul
        ((hq_c k hk).sub (hp_c k hk))).add
      ((continuous_const.mul ((contDiff_x0Shift L).continuous.pow (k - 2))).mul
        ((EuclideanSpace.proj (0 : Fin 3)).continuous.comp ((hA_c k hk).sub (hB_c k hk))))
  -- Common radius `R_max := 4 (‖ξ'‖ + ξ₀) + 2 α` covering ALL probes in Families A and C:
  set R_max : ℝ := 4 * (‖ξ'‖ + ξ₀) + 2 * α
  have hR_nn : 0 ≤ R_max := by dsimp only [R_max]; positivity
  set B_pr : ℝ := (1 + L + 3 + 2 * L) * convVolConst L *
    Real.exp (R_max * (L + 1))
  have hV1 : 1 ≤ convVolConst L := one_le_convVolConst L
  have hB_ge1 : 1 ≤ B_pr := by
    dsimp only [B_pr]
    have h1 : (1 : ℝ) ≤ 1 + L + 3 + 2 * L := by linarith
    have h2 : (1 : ℝ) ≤ (1 + L + 3 + 2 * L) * convVolConst L :=
      one_le_mul_of_one_le_of_one_le h1 hV1
    have h3 : (1 : ℝ) ≤ Real.exp (R_max * (L + 1)) := Real.one_le_exp (by positivity)
    exact one_le_mul_of_one_le_of_one_le h2 h3
  have hB₀ : harmLiftC1Norm hL (x0Shift L) (contDiff_x0Shift L) ≤ B_pr := by
    refine (harmLiftC1Norm_x0Shift_le hL).trans ?_
    dsimp only [B_pr]
    have h1 : L + 1 ≤ 1 + L + 3 + 2 * L := by linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (convVolConst_pos L).le
    exact h2.trans (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity)))
  have hlin_le_B : ∀ {a' b' : R3}, a' 0 = 0 → b' 0 = 0 → ⟪a', b'⟫_ℝ = 0 →
      ‖a'‖ = ‖b'‖ → ‖a'‖ ≤ R_max → ∀ p : Bool,
      harmLiftC1Norm hL (linHarmPick L a' b' p) (contDiff_linHarmPick L a' b' p) ≤ B_pr := by
    intro a' b' ha0 hb0 horth hnorm ha p
    refine (linHarmPick_norms_le hL ha0 hb0 horth hnorm ha p).1.trans ?_
    dsimp only [B_pr]
    have hexp_le : (1 + L * (1 + 2 * R_max)) * Real.exp (R_max * L) ≤
        (1 + L + 3 + 2 * L) * Real.exp (R_max * (L + 1)) := by
      have hR_exp : 1 + R_max ≤ Real.exp R_max := by linarith [Real.add_one_le_exp R_max]
      have hlin : 1 + L * (1 + 2 * R_max) ≤ (1 + L + 3 + 2 * L) * (1 + R_max) := by
        nlinarith [hL.le, hR_nn]
      calc (1 + L * (1 + 2 * R_max)) * Real.exp (R_max * L)
          ≤ ((1 + L + 3 + 2 * L) * (1 + R_max)) * Real.exp (R_max * L) :=
            mul_le_mul_of_nonneg_right hlin (Real.exp_pos _).le
        _ ≤ ((1 + L + 3 + 2 * L) * Real.exp R_max) * Real.exp (R_max * L) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hR_exp (by linarith)) (Real.exp_pos _).le
        _ = (1 + L + 3 + 2 * L) * Real.exp (R_max * (L + 1)) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    have hV_nn : 0 ≤ convVolConst L := (convVolConst_pos L).le
    have hmul := mul_le_mul_of_nonneg_right hexp_le hV_nn
    linarith
  have hface_le_B : ∀ {a₀ : ℝ} {a' b' : R3}, a' 0 = 0 → b' 0 = 0 → ⟪a', b'⟫_ℝ = 0 →
      ‖b'‖ ^ 2 = a₀ ^ 2 + ‖a'‖ ^ 2 → ‖b'‖ ≤ R_max → ∀ p : Bool,
      harmLiftC1Norm hL (faceHarmPick L a₀ a' b' p) (contDiff_faceHarmPick L a₀ a' b' p) ≤ B_pr ∧
      ‖embH1 L hL (faceHarmPick L a₀ a' b' p)
          ((contDiff_faceHarmPick L a₀ a' b' p).of_le (by norm_num))‖ ≤ B_pr := by
    intro a₀ a' b' ha0 hb0 horth hnorm hb p
    have ⟨h1, h2⟩ := faceHarmPick_norms_le hL ha0 hb0 horth hnorm hb p
    have hexp_le : (1 + 3 * R_max) * Real.exp (R_max * L) ≤
        (1 + L + 3 + 2 * L) * Real.exp (R_max * (L + 1)) := by
      have hR_exp : 1 + R_max ≤ Real.exp R_max := by linarith [Real.add_one_le_exp R_max]
      have hlin : 1 + 3 * R_max ≤ (1 + L + 3 + 2 * L) * (1 + R_max) := by nlinarith [hL.le, hR_nn]
      calc (1 + 3 * R_max) * Real.exp (R_max * L)
          ≤ ((1 + L + 3 + 2 * L) * (1 + R_max)) * Real.exp (R_max * L) :=
            mul_le_mul_of_nonneg_right hlin (Real.exp_pos _).le
        _ ≤ ((1 + L + 3 + 2 * L) * Real.exp R_max) * Real.exp (R_max * L) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hR_exp (by linarith)) (Real.exp_pos _).le
        _ = (1 + L + 3 + 2 * L) * Real.exp (R_max * (L + 1)) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    have hbound : (1 + 3 * R_max) * convVolConst L * Real.exp (R_max * L) ≤ B_pr := by
      dsimp only [B_pr]
      have hmul := mul_le_mul_of_nonneg_right hexp_le (convVolConst_pos L).le
      linarith
    exact ⟨h1.trans hbound, h2.trans hbound⟩
  set M_base : ℝ := 8 * convLinConst L M_A M_q N k * B_pr ^ (k + 2) * δ ^ (1 / ((k : ℝ) + 2))
  have hM_base_nn : 0 ≤ M_base := by
    dsimp only [M_base]
    have h1 := convLinConst_nonneg (L := L) hMA hMq N k
    have h2 := Real.rpow_nonneg hδ.le (1 / ((k : ℝ) + 2))
    positivity
  -- Family A extraction:
  have hA_ext := familyA_hybrid_extract hξ₀_pos hVtilde_c hQtilde_c hξ0
    (M_I := M_base) fun a₀ b₀ a₁ b₁ a₂ b₂ ha0 hb0 ho0 hn0 ha1 hb1 ho1 hn1 hna1
      ha2 hb2 ho2 hn2 hna2 hbs has => by
    have hnb0_le : ‖b₀‖ ≤ R_max := by
      have h1 : ‖b₀‖ ^ 2 ≤ R_max ^ 2 := by
        rw [hn0]
        have ha0_eq : ‖a₀‖ = ‖ξ' - (a₁ + a₂)‖ := by
          have : a₀ = ξ' - (a₁ + a₂) := by
            rw [← has]; abel
          rw [this]
        have ha0_le : ‖a₀‖ ≤ 2 * ‖ξ'‖ + ξ₀ := by
          rw [ha0_eq]
          have h12 : ‖a₁ + a₂‖ ≤ ‖ξ'‖ + ξ₀ := (norm_add_le a₁ a₂).trans (by linarith)
          exact (norm_sub_le _ _).trans (by linarith)
        have hsq : ξ₀ ^ 2 + ‖a₀‖ ^ 2 ≤ (ξ₀ + ‖a₀‖) ^ 2 := by nlinarith [norm_nonneg a₀]
        refine hsq.trans (pow_le_pow_left₀ (by positivity) ?_ 2)
        dsimp only [R_max]; linarith
      exact (sq_le_sq₀ (norm_nonneg _) hR_nn).mp h1
    have ha1_le : ‖a₁‖ ≤ R_max := by dsimp only [R_max]; linarith [norm_nonneg ξ']
    have ha2_le : ‖a₂‖ ≤ R_max := by dsimp only [R_max]; linarith [norm_nonneg ξ']
    refine (norm_complex_familyA_probe_le (L := L) (M_real := M_base / 8) hVtilde_c hQtilde_c
      hbs has fun p₀ p₁ p₂ => ?_).trans_eq (by ring)
    have hm := pdConvSchrod_multilinear_bound_of_DtN hL hMA hMq hδ hδ1 hB_ge1 N hk
      hA_c hA_b hB_c hB_b hq_c hq_b hp_c hp_b heqA heqq hDtN
      (contDiff_linHarmPick L a₁ b₁ p₁) (contDiff_linHarmPick L a₂ b₂ p₂)
      (contDiff_faceHarmPick L ξ₀ a₀ b₀ p₀)
      (linHarmPick_vanishesInaccFace L a₁ b₁ p₁) (linHarmPick_vanishesInaccFace L a₂ b₂ p₂)
      (faceHarmPick_vanishesInaccFace L ξ₀ a₀ b₀ p₀)
      (fun x _ => laplacianR_linHarmPick_eq_zero ha1 hb1 ho1 hn1 p₁ x)
      (fun x _ => laplacianR_linHarmPick_eq_zero ha2 hb2 ho2 hn2 p₂ x)
      (fun x _ => laplacianR_faceHarmPick_eq_zero ha0 hb0 ho0 hn0 p₀ x)
      hB₀ (hlin_le_B ha1 hb1 ho1 hn1 ha1_le p₁) (hlin_le_B ha2 hb2 ho2 hn2 ha2_le p₂)
    have hhh := (hface_le_B ha0 hb0 ho0 hn0 hnb0_le p₀).2
    refine hm.trans ?_
    have hcoeff_nn : 0 ≤ convLinConst L M_A M_q N k * B_pr ^ (k + 1) *
        δ ^ (1 / ((k : ℝ) + 2)) := by
      have h1 := convLinConst_nonneg (L := L) hMA hMq N k
      have h2 := Real.rpow_nonneg hδ.le (1 / ((k : ℝ) + 2))
      positivity
    calc _ ≤ convLinConst L M_A M_q N k * B_pr ^ (k + 1) * δ ^ (1 / ((k : ℝ) + 2)) * B_pr :=
          mul_le_mul_of_nonneg_left hhh hcoeff_nn
      _ = M_base / 8 := by dsimp only [M_base]; rw [pow_succ]; ring
  -- Family C extraction:
  have hC_ext := familyC_hybrid_extract hξ₀_pos hα_pos hVtilde_c hQtilde_c hξ0
    (M_I := M_base) fun a₀ b₀ a₁ b₁ a₂ b₂ ha0 hb0 ho0 hn0 hnb0 ha1 hb1 ho1 hn1 hnb1
      ha2 hb2 ho2 hn2 hna2 hbs has => by
    refine (norm_complex_familyC_probe_le (L := L) (M_real := M_base / 8) hVtilde_c hQtilde_c
      hbs has fun p₀ p₁ p₂ => ?_).trans_eq (by ring)
    have hm := pdConvSchrod_multilinear_bound_of_DtN hL hMA hMq hδ hδ1 hB_ge1 N hk
      hA_c hA_b hB_c hB_b hq_c hq_b hp_c hp_b heqA heqq hDtN
      (contDiff_faceHarmPick L α a₁ b₁ p₁) (contDiff_linHarmPick L a₂ b₂ p₂)
      (contDiff_faceHarmPick L ξ₀ a₀ b₀ p₀)
      (faceHarmPick_vanishesInaccFace L α a₁ b₁ p₁) (linHarmPick_vanishesInaccFace L a₂ b₂ p₂)
      (faceHarmPick_vanishesInaccFace L ξ₀ a₀ b₀ p₀)
      (fun x _ => laplacianR_faceHarmPick_eq_zero ha1 hb1 ho1 hn1 p₁ x)
      (fun x _ => laplacianR_linHarmPick_eq_zero ha2 hb2 ho2 hn2 p₂ x)
      (fun x _ => laplacianR_faceHarmPick_eq_zero ha0 hb0 ho0 hn0 p₀ x)
      hB₀ (hface_le_B ha1 hb1 ho1 hn1 hnb1 p₁).1 (hlin_le_B ha2 hb2 ho2 hn2 hna2 p₂)
    have hhh := (hface_le_B ha0 hb0 ho0 hn0 hnb0 p₀).2
    refine hm.trans ?_
    have hcoeff_nn : 0 ≤ convLinConst L M_A M_q N k * B_pr ^ (k + 1) *
        δ ^ (1 / ((k : ℝ) + 2)) := by
      have h1 := convLinConst_nonneg (L := L) hMA hMq N k
      have h2 := Real.rpow_nonneg hδ.le (1 / ((k : ℝ) + 2))
      positivity
    calc _ ≤ convLinConst L M_A M_q N k * B_pr ^ (k + 1) * δ ^ (1 / ((k : ℝ) + 2)) * B_pr :=
          mul_le_mul_of_nonneg_left hhh hcoeff_nn
      _ = M_base / 8 := by dsimp only [M_base]; rw [pow_succ]; ring
  -- Rewrite the 4 weighted functions into `W1, W2, FA, FC`:
  have hpow_k1 : ∀ x : R3, s x ^ 2 * s x ^ (k - 1) = s x ^ (k + 1) := fun x => by
    rw [← pow_add, show 2 + (k - 1) = k + 1 by omega]
  have hpow_k : ∀ x : R3, s x * s x ^ (k - 1) = s x ^ k := fun x => by
    conv_rhs => rw [show k = 1 + (k - 1) by omega, pow_add, pow_one]
  have hpow_k2 : ∀ x : R3, ((k - 1 : ℕ) : ℝ) * (s x ^ 2 * s x ^ (k - 2)) =
      ((k - 1 : ℕ) : ℝ) * s x ^ k := fun x => by
    by_cases hk2 : k = 1
    · subst hk2; simp
    · rw [← pow_add, show 2 + (k - 2) = k by omega]
  have hpow_k2' : ∀ x : R3, ((k - 1 : ℕ) : ℝ) * (s x * s x ^ (k - 2)) =
      ((k - 1 : ℕ) : ℝ) * s x ^ (k - 1) := fun x => by
    by_cases hk2 : k = 1
    · subst hk2; simp
    · rw [show k - 1 = 1 + (k - 2) by omega, pow_add, pow_one]
  have hW1_eq : (fun x => s x ^ 2 * Vtilde x 1) = W1 := funext fun x => by
    dsimp only [Vtilde, W1]; simp only [PiLp.smul_apply, smul_eq_mul]
    rw [← mul_assoc, hpow_k1]
  have hW2_eq : (fun x => s x ^ 2 * Vtilde x 2) = W2 := funext fun x => by
    dsimp only [Vtilde, W2]; simp only [PiLp.smul_apply, smul_eq_mul]
    rw [← mul_assoc, hpow_k1]
  have hFA_eq : (fun x => 2 * s x * Vtilde x 0 + s x ^ 2 * Qtilde x) = FA := funext fun x => by
    dsimp only [Vtilde, Qtilde, FA]; simp only [PiLp.smul_apply, smul_eq_mul]
    have h1 := hpow_k x; have h2 := hpow_k1 x; have h3 := hpow_k2 x
    have hk_cast : (2 : ℝ) + ((k - 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by
      have : 2 + (k - 1) = k + 1 := by omega
      exact_mod_cast this
    calc 2 * s x * (s x ^ (k - 1) * (A k x - B_vec k x) 0) +
          s x ^ 2 * (((k : ℝ) + 1) * s x ^ (k - 1) * (q (k + 1) x - p (k + 1) x) +
            ((k - 1 : ℕ) : ℝ) * s x ^ (k - 2) * (A k x - B_vec k x) 0)
        = (2 * (s x * s x ^ (k - 1)) + ((k - 1 : ℕ) : ℝ) * (s x ^ 2 * s x ^ (k - 2))) *
            (A k x - B_vec k x) 0 +
          ((k : ℝ) + 1) * (s x ^ 2 * s x ^ (k - 1)) * (q (k + 1) x - p (k + 1) x) := by ring
      _ = (2 + ((k - 1 : ℕ) : ℝ)) * s x ^ k * (A k x - B_vec k x) 0 +
          ((k : ℝ) + 1) * s x ^ (k + 1) * (q (k + 1) x - p (k + 1) x) := by rw [h1, h2, h3]; ring
      _ = _ := by rw [hk_cast]; ring
  have hFC_eq : (fun x => (Real.sin (α * s x) + α * s x * Real.cos (α * s x)) * Vtilde x 0 +
      s x * Real.sin (α * s x) * Qtilde x) = FC := funext fun x => by
    dsimp only [Vtilde, Qtilde, FC]; simp only [PiLp.smul_apply, smul_eq_mul]
    have h1 := hpow_k x; have h2 := hpow_k2' x
    have hk_cast : (1 : ℝ) + ((k - 1 : ℕ) : ℝ) = (k : ℝ) := by
      have : 1 + (k - 1) = k := by omega
      exact_mod_cast this
    calc (Real.sin (α * s x) + α * s x * Real.cos (α * s x)) *
            (s x ^ (k - 1) * (A k x - B_vec k x) 0) +
          s x * Real.sin (α * s x) *
            (((k : ℝ) + 1) * s x ^ (k - 1) * (q (k + 1) x - p (k + 1) x) +
              ((k - 1 : ℕ) : ℝ) * s x ^ (k - 2) * (A k x - B_vec k x) 0)
        = (Real.sin (α * s x) * (s x ^ (k - 1) + ((k - 1 : ℕ) : ℝ) * (s x * s x ^ (k - 2))) +
            α * (s x * s x ^ (k - 1)) * Real.cos (α * s x)) * (A k x - B_vec k x) 0 +
          ((k : ℝ) + 1) * (s x * s x ^ (k - 1)) * Real.sin (α * s x) *
            (q (k + 1) x - p (k + 1) x) := by ring
      _ = (((1 : ℝ) + ((k - 1 : ℕ) : ℝ)) * s x ^ (k - 1) * Real.sin (α * s x) +
            α * s x ^ k * Real.cos (α * s x)) * (A k x - B_vec k x) 0 +
          ((k : ℝ) + 1) * s x ^ k * Real.sin (α * s x) * (q (k + 1) x - p (k + 1) x) := by
          rw [h1, h2]; ring
      _ = _ := by rw [hk_cast]
  -- Unify all 4 prefactors into `E`:
  have hB_pow_eq : B_pr ^ (k + 2) =
      ((1 + L + 3 + 2 * L) * convVolConst L * Real.exp (2 * α * (L + 1))) ^ (k + 2) *
        Real.exp (4 * ((k : ℝ) + 2) * (L + 1) * (‖ξ'‖ + ξ₀)) := by
    dsimp only [B_pr, R_max]
    have hsplit : Real.exp ((4 * (‖ξ'‖ + ξ₀) + 2 * α) * (L + 1)) =
        Real.exp (2 * α * (L + 1)) * Real.exp (4 * (L + 1) * (‖ξ'‖ + ξ₀)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp_pow : (Real.exp (4 * (L + 1) * (‖ξ'‖ + ξ₀))) ^ (k + 2) =
        Real.exp (4 * ((k : ℝ) + 2) * (L + 1) * (‖ξ'‖ + ξ₀)) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [hsplit, ← mul_assoc, mul_pow, hexp_pow]
  have hM_pref : (13 + 8 * L / Real.pi) * Real.exp (‖ξ'‖ + ξ₀) * M_base = E := by
    dsimp only [E, M_base, pdConvFourierConst, pdConvFourierRate]
    rw [hB_pow_eq]
    have hexp : Real.exp (‖ξ'‖ + ξ₀) * Real.exp (4 * ((k : ℝ) + 2) * (L + 1) * (‖ξ'‖ + ξ₀)) =
        Real.exp ((4 * ((k : ℝ) + 2) * (L + 1) + 1) * (‖ξ'‖ + ξ₀)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc (13 + 8 * L / Real.pi) * Real.exp (‖ξ'‖ + ξ₀) *
          (8 * convLinConst L M_A M_q N k *
            (((1 + L + 3 + 2 * L) * convVolConst L * Real.exp (2 * α * (L + 1))) ^ (k + 2) *
              Real.exp (4 * ((k : ℝ) + 2) * (L + 1) * (‖ξ'‖ + ξ₀))) *
            δ ^ (1 / ((k : ℝ) + 2)))
        = 8 * (13 + 8 * L / Real.pi) * convLinConst L M_A M_q N k *
            ((1 + L + 3 + 2 * L) * convVolConst L * Real.exp (2 * α * (L + 1))) ^ (k + 2) *
            (Real.exp (‖ξ'‖ + ξ₀) * Real.exp (4 * ((k : ℝ) + 2) * (L + 1) * (‖ξ'‖ + ξ₀))) *
            δ ^ (1 / ((k : ℝ) + 2)) := by ring
      _ = _ := by rw [hexp]
  have hexp_ge1 : 1 ≤ Real.exp (‖ξ'‖ + ξ₀) := Real.one_le_exp (by positivity)
  have hexp_ge_lin : 1 + (‖ξ'‖ + ξ₀) ≤ Real.exp (‖ξ'‖ + ξ₀) := by
    linarith [Real.add_one_le_exp (‖ξ'‖ + ξ₀)]
  have h2α_le : 2 * α ≤ ξ₀ := by
    have h1 : 2 * α = Real.pi / L := by dsimp only [α]; unfold pdAlpha; field_simp [hL.ne']
    linarith
  have hα_div : 8 * α / ξ₀ ≤ 4 := by
    rw [div_le_iff₀ hξ₀_pos]; linarith
  have hpref1 : 1 / ξ₀ ≤ (13 + 8 * L / Real.pi) * Real.exp (‖ξ'‖ + ξ₀) := by
    have hLpi_pos : 0 < L / Real.pi := by positivity
    have h1 : 1 / ξ₀ ≤ 13 + 8 * L / Real.pi := by
      have heq : 8 * L / Real.pi = 8 * (L / Real.pi) := by ring
      linarith [hinv_ξ₀]
    exact h1.trans (le_mul_of_one_le_right (by positivity) hexp_ge1)
  have hprefA : 1 + 2 * ‖ξ'‖ / ξ₀ ≤ (13 + 8 * L / Real.pi) * Real.exp (‖ξ'‖ + ξ₀) := by
    have h1 : 2 * ‖ξ'‖ / ξ₀ ≤ (2 * L / Real.pi) * ‖ξ'‖ := by
      calc 2 * ‖ξ'‖ / ξ₀ = 2 * ‖ξ'‖ * (1 / ξ₀) := by ring
        _ ≤ 2 * ‖ξ'‖ * (L / Real.pi) := mul_le_mul_of_nonneg_left hinv_ξ₀ (by positivity)
        _ = (2 * L / Real.pi) * ‖ξ'‖ := by ring
    have h2 : 1 + (2 * L / Real.pi) * ‖ξ'‖ ≤ (13 + 8 * L / Real.pi) * (1 + (‖ξ'‖ + ξ₀)) := by
      have hdiff : (13 + 8 * L / Real.pi) * (1 + (‖ξ'‖ + ξ₀)) -
          (1 + (2 * L / Real.pi) * ‖ξ'‖) =
          12 + 13 * ‖ξ'‖ + 13 * ξ₀ + (8 * L / Real.pi) +
            (6 * L / Real.pi) * ‖ξ'‖ + (8 * L / Real.pi) * ξ₀ := by ring
      have hpos : 0 ≤ 12 + 13 * ‖ξ'‖ + 13 * ξ₀ + (8 * L / Real.pi) +
          (6 * L / Real.pi) * ‖ξ'‖ + (8 * L / Real.pi) * ξ₀ := by positivity
      linarith
    have h3 : 1 + 2 * ‖ξ'‖ / ξ₀ ≤ (13 + 8 * L / Real.pi) * (1 + (‖ξ'‖ + ξ₀)) := by linarith
    exact h3.trans (mul_le_mul_of_nonneg_left hexp_ge_lin (by positivity))
  have hprefC : 1 + 8 * (‖ξ'‖ + ξ₀ + α) / ξ₀ ≤
      (13 + 8 * L / Real.pi) * Real.exp (‖ξ'‖ + ξ₀) := by
    have hsplit : 8 * (‖ξ'‖ + ξ₀ + α) / ξ₀ = 8 * ‖ξ'‖ * (1 / ξ₀) + 8 + 8 * α / ξ₀ := by
      field_simp [hξ₀_pos.ne']
    have h1 : 8 * ‖ξ'‖ * (1 / ξ₀) ≤ (8 * L / Real.pi) * ‖ξ'‖ := by
      calc 8 * ‖ξ'‖ * (1 / ξ₀) ≤ 8 * ‖ξ'‖ * (L / Real.pi) :=
            mul_le_mul_of_nonneg_left hinv_ξ₀ (by positivity)
        _ = (8 * L / Real.pi) * ‖ξ'‖ := by ring
    have h2 : 13 + (8 * L / Real.pi) * ‖ξ'‖ ≤ (13 + 8 * L / Real.pi) * (1 + (‖ξ'‖ + ξ₀)) := by
      have hdiff : (13 + 8 * L / Real.pi) * (1 + (‖ξ'‖ + ξ₀)) -
          (13 + (8 * L / Real.pi) * ‖ξ'‖) =
          13 * ‖ξ'‖ + 13 * ξ₀ + (8 * L / Real.pi) + (8 * L / Real.pi) * ξ₀ := by ring
      have hpos : 0 ≤ 13 * ‖ξ'‖ + 13 * ξ₀ + (8 * L / Real.pi) + (8 * L / Real.pi) * ξ₀ := by
        positivity
      linarith
    rw [hsplit]
    have h3 : 1 + (8 * ‖ξ'‖ * (1 / ξ₀) + 8 + 8 * α / ξ₀) ≤
        (13 + 8 * L / Real.pi) * (1 + (‖ξ'‖ + ξ₀)) := by linarith
    exact h3.trans (mul_le_mul_of_nonneg_left hexp_ge_lin (by positivity))
  rw [hW1_eq, hW2_eq, hFA_eq] at hA_ext
  rw [hFC_eq] at hC_ext
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine hA_ext.1.trans ?_
    rw [show M_base / ξ₀ = (1 / ξ₀) * M_base by ring, ← hM_pref]
    exact mul_le_mul_of_nonneg_right hpref1 hM_base_nn
  · refine hA_ext.2.1.trans ?_
    rw [show M_base / ξ₀ = (1 / ξ₀) * M_base by ring, ← hM_pref]
    exact mul_le_mul_of_nonneg_right hpref1 hM_base_nn
  · refine hA_ext.2.2.trans ?_
    rw [← hM_pref]
    exact mul_le_mul_of_nonneg_right hprefA hM_base_nn
  · refine hC_ext.trans ?_
    rw [← hM_pref]
    exact mul_le_mul_of_nonneg_right hprefC hM_base_nn

/-! ### Section 5: 4-Term Dirichlet Sine Bound & Sharp `O((log(1/δ))⁻¹)` `H⁻¹` Stability -/

/-- Direct 4-term Dirichlet sine coefficient bound from a hybrid sine-Fourier bound:
keeps `sin(ω₀ (x₀ + L/2))` untouched and expands only the tangential `(x₁, x₂)` sine factors
into `2 × 2 = 4` complex exponentials! -/
lemma abs_dirSineCoeff_le_of_hybrid_fourier_bound
    {L C_F c_F ε_F : ℝ} (hL : 0 < L) (hCF : 0 ≤ C_F) (hcF : 0 ≤ c_F) (hε : 0 ≤ ε_F)
    {W : R3 → ℝ} (hW : Continuous W)
    (hF : ∀ (ξ₀ : ℝ) (ξ' : R3), Real.pi / L ≤ ξ₀ → ξ' 0 = 0 →
      ‖hybridSineFourier L ξ₀ ξ' W‖ ≤ C_F * Real.exp (c_F * (‖ξ'‖ + ξ₀)) * ε_F)
    (M : ℕ) {n : Fin 3 → ℕ} (hn : ∀ j : Fin 3, n j < M) :
    |dirSineCoeff L W n| ≤
      Real.sqrt (2 / L) ^ 3 * C_F * Real.exp (c_F * (3 * Real.pi / L) * (M : ℝ)) * ε_F := by
  let sgn : Bool → ℝ := fun b => if b then -1 else 1
  let ω : Fin 3 → ℝ := fun j => ((n j : ℝ) + 1) * Real.pi / L
  let α : Fin 3 → ℝ := fun j => ((n j : ℝ) + 1) * Real.pi / 2
  let c1 : Fin 3 → Bool → ℂ := fun j b =>
    ((sgn b : ℝ) : ℂ) / (2 * Complex.I) * Complex.exp (Complex.I * ((sgn b * α j : ℝ) : ℂ))
  have hc1_norm : ∀ (j : Fin 3) (b : Bool), ‖c1 j b‖ = 1 / 2 := fun j b => by
    dsimp only [c1]
    rw [norm_mul, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_exp_I_mul_ofReal, mul_one]
    cases b <;> simp [sgn]
  have hsin_j : ∀ (j : Fin 3) (x : R3),
      (Real.sin (((n j : ℝ) + 1) * Real.pi * (x j + L / 2) / L) : ℂ) =
        ∑ b : Bool, c1 j b * Complex.exp (Complex.I * ((sgn b * ω j * x j : ℝ) : ℂ)) := by
    intro j x
    rw [Complex.ofReal_sin, Complex.sin, Fintype.sum_bool]
    dsimp only [c1, sgn, ω, α]
    simp only [ite_true, Bool.false_eq_true, ite_false]
    have harg : ∀ s : ℝ,
        Complex.exp (Complex.I * ((s * (((n j : ℝ) + 1) * Real.pi / 2) : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((s * (((n j : ℝ) + 1) * Real.pi / L) * x j : ℝ) : ℂ)) =
        Complex.exp ((((n j : ℝ) + 1) * Real.pi * (x j + L / 2) / L : ℝ) * (s * Complex.I)) := by
      intro s; rw [← Complex.exp_add]; congr 1; push_cast; field_simp [hL.ne']; ring
    have hp := harg 1; have hm := harg (-1)
    have h1 : (((n j : ℝ) + 1) * Real.pi * (x j + L / 2) / L : ℝ) * ((1 : ℝ) * Complex.I) =
        ((((n j : ℝ) + 1) * Real.pi * (x j + L / 2) / L : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have h2 : (((n j : ℝ) + 1) * Real.pi * (x j + L / 2) / L : ℝ) * ((-1 : ℝ) * Complex.I) =
        -((((n j : ℝ) + 1) * Real.pi * (x j + L / 2) / L : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h1] at hp; rw [h2] at hm
    calc (Complex.exp ((-(↑(((n j : ℝ) + 1) * Real.pi * (x j + L / 2) / L) : ℂ)) * Complex.I) -
            Complex.exp ((↑(((n j : ℝ) + 1) * Real.pi * (x j + L / 2) / L) : ℂ) * Complex.I)) *
          Complex.I / 2
        = ((1 : ℝ) : ℂ) / (2 * Complex.I) *
            Complex.exp ((↑(((n j : ℝ) + 1) * Real.pi * (x j + L / 2) / L) : ℂ) * Complex.I) +
          ((-1 : ℝ) : ℂ) / (2 * Complex.I) *
            Complex.exp ((-(↑(((n j : ℝ) + 1) * Real.pi * (x j + L / 2) / L) : ℂ)) *
              Complex.I) := by
          have hI : Complex.I ≠ 0 := Complex.I_ne_zero
          field_simp [hI]
          rw [Complex.I_sq]
          push_cast; ring
      _ = _ := by
          rw [← hp, ← hm]; ring
  let ξvec : Bool → Bool → R3 := fun b1 b2 => !₂[0, sgn b1 * ω 1, sgn b2 * ω 2]
  have hξ0 : ∀ b1 b2 : Bool, ξvec b1 b2 0 = 0 := fun _ _ => rfl
  have hω0_ge : Real.pi / L ≤ ω 0 := by
    dsimp only [ω]
    have h1 : (1 : ℝ) ≤ (n 0 : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (n 0)]
    calc Real.pi / L = 1 * Real.pi / L := by ring
      _ ≤ ((n 0 : ℝ) + 1) * Real.pi / L :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 Real.pi_pos.le) hL.le
  have hω_le : ∀ j : Fin 3, ω j ≤ (Real.pi / L) * (M : ℝ) := fun j => by
    dsimp only [ω]
    have hnj : (n j : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (hn j)
    calc ((n j : ℝ) + 1) * Real.pi / L = (Real.pi / L) * ((n j : ℝ) + 1) := by ring
      _ ≤ (Real.pi / L) * (M : ℝ) := mul_le_mul_of_nonneg_left hnj (by positivity)
  have hξ_norm : ∀ b1 b2 : Bool, ‖ξvec b1 b2‖ + ω 0 ≤ (3 * Real.pi / L) * (M : ℝ) := fun b1 b2 => by
    have hs1 : (sgn b1) ^ 2 = 1 := by cases b1 <;> simp [sgn]
    have hs2 : (sgn b2) ^ 2 = 1 := by cases b2 <;> simp [sgn]
    have hsq : ‖ξvec b1 b2‖ ^ 2 ≤ (2 * (Real.pi / L) * (M : ℝ)) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Fin.sum_univ_three]
      simp only [ξvec, star_trivial, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      have hrew : 0 * 0 + sgn b1 * ω 1 * (sgn b1 * ω 1) + sgn b2 * ω 2 * (sgn b2 * ω 2) =
          (sgn b1) ^ 2 * ω 1 ^ 2 + (sgn b2) ^ 2 * ω 2 ^ 2 := by ring
      rw [hrew, hs1, hs2, one_mul, one_mul]
      have h1 : ω 1 ^ 2 ≤ ((Real.pi / L) * (M : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by dsimp only [ω]; positivity) (hω_le 1) 2
      have h2 : ω 2 ^ 2 ≤ ((Real.pi / L) * (M : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by dsimp only [ω]; positivity) (hω_le 2) 2
      have h34 : 2 * ((Real.pi / L) * (M : ℝ)) ^ 2 ≤ (2 * (Real.pi / L) * (M : ℝ)) ^ 2 := by
        have : (2 * (Real.pi / L) * (M : ℝ)) ^ 2 = 4 * ((Real.pi / L) * (M : ℝ)) ^ 2 := by ring
        rw [this]; nlinarith [sq_nonneg ((Real.pi / L) * (M : ℝ))]
      linarith
    have hnorm_le : ‖ξvec b1 b2‖ ≤ 2 * (Real.pi / L) * (M : ℝ) :=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
    have h0 := hω_le 0
    have hsum : 2 * (Real.pi / L) * (M : ℝ) + (Real.pi / L) * (M : ℝ) =
        (3 * Real.pi / L) * (M : ℝ) := by ring
    linarith
  have hpt : ∀ x : R3, ((W x * dirSine3D L n x : ℝ) : ℂ) =
      (Real.sqrt (2 / L) ^ 3 : ℂ) *
        ∑ b1 : Bool, ∑ b2 : Bool,
          (c1 1 b1 * c1 2 b2) *
            ((Real.sin (ω 0 * x0Shift L x) : ℂ) *
              Complex.exp (Complex.I * (⟪ξvec b1 b2, x⟫_ℝ : ℂ)) * (W x : ℂ)) := fun x => by
    unfold dirSine3D dirSine1D
    have hsw : ∀ j : Fin 3,
        Real.pi * ((n j : ℝ) + 1) * (x j + L / 2) / L =
          ((n j : ℝ) + 1) * Real.pi * (x j + L / 2) / L := fun _ => by ring
    have hsw0 : Real.pi * ((n 0 : ℝ) + 1) * (x 0 + L / 2) / L = ω 0 * x0Shift L x := by
      dsimp only [ω]; unfold x0Shift; ring
    simp_rw [hsw]
    simp only [Complex.ofReal_mul]
    rw [show ((n 0 : ℝ) + 1) * Real.pi * (x 0 + L / 2) / L = ω 0 * x0Shift L x by
          dsimp only [ω]; unfold x0Shift; ring,
      hsin_j 1 x, hsin_j 2 x]
    simp only [Finset.sum_mul, Finset.mul_sum]
    have hinner : ∀ b1 b2 : Bool,
        ⟪ξvec b1 b2, x⟫_ℝ = sgn b1 * ω 1 * x 1 + sgn b2 * ω 2 * x 2 := fun b1 b2 => by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
      simp [ξvec]; ring
    have hexp2 : ∀ b1 b2 : Bool,
        Complex.exp (Complex.I * (⟪ξvec b1 b2, x⟫_ℝ : ℂ)) =
          Complex.exp (Complex.I * ((sgn b1 * ω 1 * x 1 : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((sgn b2 * ω 2 * x 2 : ℝ) : ℂ)) := fun b1 b2 => by
      rw [← Complex.exp_add, hinner]
      congr 1; push_cast; ring
    simp_rw [hexp2]
    simp only [Fintype.sum_bool]
    ring
  have hint_term : ∀ b1 b2 : Bool,
      IntegrableOn (fun x : R3 =>
        (c1 1 b1 * c1 2 b2) *
          ((Real.sin (ω 0 * x0Shift L x) : ℂ) *
            Complex.exp (Complex.I * (⟪ξvec b1 b2, x⟫_ℝ : ℂ)) * (W x : ℂ)))
        (boxSetND b3 L) volume := fun b1 b2 => by
    refine integrableOn_boxSetND_of_continuousC b3 L ?_
    have hsin_c : Continuous (fun x : R3 => (Real.sin (ω 0 * x0Shift L x) : ℂ)) :=
      Complex.continuous_ofReal.comp
        (Real.continuous_sin.comp (continuous_const.mul (contDiff_x0Shift L).continuous))
    have hexp_c : Continuous (fun x : R3 => Complex.exp (Complex.I * (⟪ξvec b1 b2, x⟫_ℝ : ℂ))) :=
      Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp (innerSL ℝ (ξvec b1 b2)).continuous))
    exact continuous_const.mul ((hsin_c.mul hexp_c).mul (Complex.continuous_ofReal.comp hW))
  have hcoeff_C : ((dirSineCoeff L W n : ℝ) : ℂ) =
      (Real.sqrt (2 / L) ^ 3 : ℂ) *
        ∑ b1 : Bool, ∑ b2 : Bool,
          (c1 1 b1 * c1 2 b2) * hybridSineFourier L (ω 0) (ξvec b1 b2) W := by
    unfold dirSineCoeff
    have hcast : ((∫ x in boxSetND b3 L, W x * dirSine3D L n x : ℝ) : ℂ) =
        ∫ x in boxSetND b3 L, ((W x * dirSine3D L n x : ℝ) : ℂ) := integral_ofReal.symm
    rw [hcast]
    rw [setIntegral_congr_fun (measurableSet_boxSetND b3 L) (fun x _ => hpt x),
      integral_const_mul]
    congr 1
    rw [pd_integral_finset_sumC Finset.univ (fun b1 _ =>
      pd_integrable_finset_sumC Finset.univ fun b2 _ => hint_term b1 b2)]
    refine Finset.sum_congr rfl fun b1 _ => ?_
    rw [pd_integral_finset_sumC Finset.univ (fun b2 _ => hint_term b1 b2)]
    refine Finset.sum_congr rfl fun b2 _ => integral_const_mul _ _
  have hnorm_eq : |dirSineCoeff L W n| = ‖((dirSineCoeff L W n : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm_eq, hcoeff_C, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  have hterm_bd : ∀ b1 b2 : Bool,
      ‖(c1 1 b1 * c1 2 b2) * hybridSineFourier L (ω 0) (ξvec b1 b2) W‖ ≤
        (1 / 4) * (C_F * Real.exp (c_F * (3 * Real.pi / L) * (M : ℝ)) * ε_F) := fun b1 b2 => by
    rw [norm_mul, norm_mul, hc1_norm 1 b1, hc1_norm 2 b2]
    have h1 : ‖hybridSineFourier L (ω 0) (ξvec b1 b2) W‖ ≤
        C_F * Real.exp (c_F * (‖ξvec b1 b2‖ + ω 0)) * ε_F :=
      hF (ω 0) (ξvec b1 b2) hω0_ge (hξ0 b1 b2)
    have h2 : Real.exp (c_F * (‖ξvec b1 b2‖ + ω 0)) ≤
        Real.exp (c_F * (3 * Real.pi / L) * (M : ℝ)) :=
      Real.exp_le_exp.mpr (by
        have h := mul_le_mul_of_nonneg_left (hξ_norm b1 b2) hcF
        linarith)
    have h3 : ‖hybridSineFourier L (ω 0) (ξvec b1 b2) W‖ ≤
        C_F * Real.exp (c_F * (3 * Real.pi / L) * (M : ℝ)) * ε_F :=
      h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hCF) hε)
    calc (1 / 2) * (1 / 2) * ‖hybridSineFourier L (ω 0) (ξvec b1 b2) W‖
        = (1 / 4) * ‖hybridSineFourier L (ω 0) (ξvec b1 b2) W‖ := by ring
      _ ≤ (1 / 4) * (C_F * Real.exp (c_F * (3 * Real.pi / L) * (M : ℝ)) * ε_F) :=
          mul_le_mul_of_nonneg_left h3 (by norm_num)
  have hsum_bd : ‖∑ b1 : Bool, ∑ b2 : Bool,
      (c1 1 b1 * c1 2 b2) * hybridSineFourier L (ω 0) (ξvec b1 b2) W‖ ≤
      C_F * Real.exp (c_F * (3 * Real.pi / L) * (M : ℝ)) * ε_F := by
    calc _ ≤ ∑ b1 : Bool, ‖∑ b2 : Bool,
            (c1 1 b1 * c1 2 b2) * hybridSineFourier L (ω 0) (ξvec b1 b2) W‖ := norm_sum_le _ _
      _ ≤ ∑ _b1 : Bool, ∑ _b2 : Bool,
            (1 / 4) * (C_F * Real.exp (c_F * (3 * Real.pi / L) * (M : ℝ)) * ε_F) := by
          refine Finset.sum_le_sum fun b1 _ => (norm_sum_le _ _).trans ?_
          exact Finset.sum_le_sum fun b2 _ => hterm_bd b1 b2
      _ = C_F * Real.exp (c_F * (3 * Real.pi / L) * (M : ℝ)) * ε_F := by simp; ring
  calc Real.sqrt (2 / L) ^ 3 * ‖∑ b1 : Bool, ∑ b2 : Bool,
        (c1 1 b1 * c1 2 b2) * hybridSineFourier L (ω 0) (ξvec b1 b2) W‖
      ≤ Real.sqrt (2 / L) ^ 3 * (C_F * Real.exp (c_F * (3 * Real.pi / L) * (M : ℝ)) * ε_F) :=
        mul_le_mul_of_nonneg_left hsum_bd (by positivity)
    _ = _ := by ring

private lemma pd_cube_mul_exp_neg_le_six {t : ℝ} (ht : 0 ≤ t) : t ^ 3 * Real.exp (-t) ≤ 6 := by
  have hsum := Real.sum_le_exp_of_nonneg ht 4
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_zero] at hsum
  norm_num [Nat.factorial] at hsum
  have h6 : t ^ 3 / 6 ≤ Real.exp t := by
    have h0 : 0 ≤ (1 : ℝ) + t + t ^ 2 / 2 := by positivity
    linarith
  have hexp_pos : 0 < Real.exp t := Real.exp_pos t
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ hexp_pos]
  linarith

/-- **Sharp Single-Logarithmic `O((log(1/δ))⁻¹)` `H⁻¹(Q_L)` Stability From Hybrid Sine-Fourier
Bounds:**
Valid for ALL `0 < δ ≤ 1 / 3` with ZERO threshold assumption on `δ`! -/
lemma abs_boxIntegral_le_log_of_hybrid_fourier_bound
    {L M_W C_F c_F δ : ℝ} (hL : 0 < L) (hMW : 0 ≤ M_W) (hCF : 0 ≤ C_F) (hcF : 0 < c_F)
    (hδ : 0 < δ) (hδ3 : δ ≤ 1 / 3) (k : ℕ)
    {W : R3 → ℝ} (hW : Continuous W) (hW_b : ∀ x ∈ closedBox3 L, |W x| ≤ M_W)
    (hF : ∀ (ξ₀ : ℝ) (ξ' : R3), Real.pi / L ≤ ξ₀ → ξ' 0 = 0 →
      ‖hybridSineFourier L ξ₀ ξ' W‖ ≤
        C_F * Real.exp (c_F * (‖ξ'‖ + ξ₀)) * δ ^ (1 / ((k : ℝ) + 2)))
    {φ : R3 → ℝ} (hφ : ContDiff ℝ 1 φ) (hφ_bdry : VanishesBoxBdryR L φ) :
    let α := c_F * (3 * Real.pi / L) + 1
    |∫ x in boxSetND b3 L, W x * φ x| ≤
      (Real.sqrt (2 / L) ^ 3 * C_F * (12 * ((k : ℝ) + 2) / α ^ 2) +
        (4 * L / Real.pi + 2) * ((k : ℝ) + 2) * α * M_W * Real.sqrt (L ^ 3)) *
        (Real.log (1 / δ))⁻¹ * ‖embH1 L hL φ hφ‖ := by
  intro α
  have hα_gt1 : 1 < α := by
    dsimp only [α]; linarith [show 0 < c_F * (3 * Real.pi / L) by positivity]
  have hα_pos : 0 < α := lt_trans zero_lt_one hα_gt1
  have hinvδ_ge3 : 3 ≤ 1 / δ := by rw [le_div_iff₀ hδ]; linarith
  have hlog_pos : 0 < Real.log (1 / δ) := Real.log_pos (by linarith)
  have hk2_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  set t : ℝ := Real.log (1 / δ) / (2 * ((k : ℝ) + 2))
  have ht_pos : 0 < t := by dsimp only [t]; positivity
  set M : ℕ := Nat.floor (t / α)
  by_cases hM : 1 ≤ M
  · have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hM_le : (M : ℝ) ≤ t / α := Nat.floor_le (by positivity)
    have hM_gt : t / α < (M : ℝ) + 1 := Nat.lt_floor_add_one (t / α)
    set E_low : ℝ := Real.sqrt (2 / L) ^ 3 * C_F *
      Real.exp (c_F * (3 * Real.pi / L) * (M : ℝ)) * δ ^ (1 / ((k : ℝ) + 2))
    have hE_nn : 0 ≤ E_low := by
      dsimp only [E_low]
      have h1 := Real.rpow_nonneg hδ.le (1 / ((k : ℝ) + 2))
      positivity
    have hlow : ∀ n : Fin 3 → ℕ, (∀ j : Fin 3, n j < M) → |dirSineCoeff L W n| ≤ E_low :=
      fun n hn => abs_dirSineCoeff_le_of_hybrid_fourier_bound hL hCF hcF.le
        (Real.rpow_nonneg hδ.le _) hW hF M hn
    have hH1 := abs_boxIntegral_le_of_dirSineCoeff_bound hL hMW hE_nn hW hW_b M hM hlow hφ hφ_bdry
    have hδ_exp : δ ^ (1 / ((k : ℝ) + 2)) = Real.exp (-2 * t) := by
      rw [Real.rpow_def_of_pos hδ]; congr 1
      have hlogδ : Real.log δ = -Real.log (1 / δ) := by rw [one_div, Real.log_inv, neg_neg]
      rw [hlogδ]; dsimp only [t]; field_simp [hk2_pos.ne']
    have hexp_decay : Real.exp (c_F * (3 * Real.pi / L) * (M : ℝ)) * δ ^ (1 / ((k : ℝ) + 2)) ≤
        Real.exp (-t) := by
      rw [hδ_exp, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have h1 : c_F * (3 * Real.pi / L) * (M : ℝ) ≤ α * (M : ℝ) := by dsimp only [α]; nlinarith
      have h2 : α * (M : ℝ) ≤ t := by
        have h := mul_le_mul_of_nonneg_left hM_le hα_pos.le
        rwa [mul_div_cancel₀ _ hα_pos.ne'] at h
      linarith
    have hsqrtM3 : Real.sqrt ((M : ℝ) ^ 3) ≤ (t / α) ^ 2 := by
      have h1 : (M : ℝ) ^ 3 ≤ ((M : ℝ) ^ 2) ^ 2 := by
        have : ((M : ℝ) ^ 2) ^ 2 = (M : ℝ) ^ 3 * (M : ℝ) := by ring
        rw [this]; nlinarith [pow_nonneg hM_pos.le 3]
      have h2 : Real.sqrt ((M : ℝ) ^ 3) ≤ (M : ℝ) ^ 2 :=
        (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (sq_nonneg _))
      exact h2.trans (pow_le_pow_left₀ hM_pos.le hM_le 2)
    have ht2_exp : (t / α) ^ 2 * Real.exp (-t) ≤
        (12 * ((k : ℝ) + 2) / α ^ 2) * (Real.log (1 / δ))⁻¹ := by
      have hcube := pd_cube_mul_exp_neg_le_six ht_pos.le
      have ht2 : t ^ 2 * Real.exp (-t) ≤ 6 / t := by rw [le_div_iff₀ ht_pos]; linarith
      have h6t : 6 / t = 12 * ((k : ℝ) + 2) * (Real.log (1 / δ))⁻¹ := by
        dsimp only [t]; field_simp [hlog_pos.ne', hk2_pos.ne']; ring
      rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hα_pos)]
      calc t ^ 2 * Real.exp (-t) ≤ 6 / t := ht2
        _ = 12 * ((k : ℝ) + 2) * (Real.log (1 / δ))⁻¹ := h6t
        _ = 12 * ((k : ℝ) + 2) / α ^ 2 * (Real.log (1 / δ))⁻¹ * α ^ 2 := by
            field_simp [hα_pos.ne']
    have hlow_final : E_low * Real.sqrt ((M : ℝ) ^ 3) ≤
        Real.sqrt (2 / L) ^ 3 * C_F * (12 * ((k : ℝ) + 2) / α ^ 2) * (Real.log (1 / δ))⁻¹ := by
      dsimp only [E_low]
      have hprod : (Real.exp (c_F * (3 * Real.pi / L) * (M : ℝ)) * δ ^ (1 / ((k : ℝ) + 2))) *
          Real.sqrt ((M : ℝ) ^ 3) ≤ Real.exp (-t) * (t / α) ^ 2 :=
        mul_le_mul hexp_decay hsqrtM3 (Real.sqrt_nonneg _) (Real.exp_pos _).le
      calc Real.sqrt (2 / L) ^ 3 * C_F * Real.exp (c_F * (3 * Real.pi / L) * (M : ℝ)) *
            δ ^ (1 / ((k : ℝ) + 2)) * Real.sqrt ((M : ℝ) ^ 3)
          = Real.sqrt (2 / L) ^ 3 * C_F *
              ((Real.exp (c_F * (3 * Real.pi / L) * (M : ℝ)) * δ ^ (1 / ((k : ℝ) + 2))) *
                Real.sqrt ((M : ℝ) ^ 3)) := by ring
        _ ≤ Real.sqrt (2 / L) ^ 3 * C_F * (Real.exp (-t) * (t / α) ^ 2) :=
            mul_le_mul_of_nonneg_left hprod (by positivity)
        _ = Real.sqrt (2 / L) ^ 3 * C_F * ((t / α) ^ 2 * Real.exp (-t)) := by ring
        _ ≤ Real.sqrt (2 / L) ^ 3 * C_F *
              ((12 * ((k : ℝ) + 2) / α ^ 2) * (Real.log (1 / δ))⁻¹) :=
            mul_le_mul_of_nonneg_left ht2_exp (by positivity)
        _ = _ := by ring
    have hinvM : (M : ℝ)⁻¹ ≤ 4 * ((k : ℝ) + 2) * α * (Real.log (1 / δ))⁻¹ := by
      have hM2 : t / α ≤ 2 * (M : ℝ) := by linarith
      have h1 : (2 * (M : ℝ))⁻¹ ≤ (t / α)⁻¹ := inv_anti₀ (by positivity) hM2
      have h2 : (t / α)⁻¹ = 2 * ((k : ℝ) + 2) * α * (Real.log (1 / δ))⁻¹ := by
        dsimp only [t]; field_simp [hα_pos.ne', hlog_pos.ne', hk2_pos.ne']
      rw [h2, mul_inv] at h1
      linarith
    have hhigh_final : (L / (Real.pi * (M : ℝ))) * M_W * Real.sqrt (L ^ 3) ≤
        (4 * L / Real.pi + 2) * ((k : ℝ) + 2) * α * M_W * Real.sqrt (L ^ 3) *
          (Real.log (1 / δ))⁻¹ := by
      have hstep : (L / (Real.pi * (M : ℝ))) ≤
          (4 * L / Real.pi) * ((k : ℝ) + 2) * α * (Real.log (1 / δ))⁻¹ := by
        calc L / (Real.pi * (M : ℝ)) = (L / Real.pi) * (M : ℝ)⁻¹ := by ring
          _ ≤ (L / Real.pi) * (4 * ((k : ℝ) + 2) * α * (Real.log (1 / δ))⁻¹) :=
              mul_le_mul_of_nonneg_left hinvM (by positivity)
          _ = (4 * L / Real.pi) * ((k : ℝ) + 2) * α * (Real.log (1 / δ))⁻¹ := by ring
      have hstep2 : (4 * L / Real.pi) * ((k : ℝ) + 2) * α * (Real.log (1 / δ))⁻¹ ≤
          (4 * L / Real.pi + 2) * ((k : ℝ) + 2) * α * (Real.log (1 / δ))⁻¹ := by
        have hpos : 0 ≤ ((k : ℝ) + 2) * α * (Real.log (1 / δ))⁻¹ := by positivity
        linarith
      calc (L / (Real.pi * (M : ℝ))) * M_W * Real.sqrt (L ^ 3)
          = (L / (Real.pi * (M : ℝ))) * (M_W * Real.sqrt (L ^ 3)) := by ring
        _ ≤ ((4 * L / Real.pi + 2) * ((k : ℝ) + 2) * α * (Real.log (1 / δ))⁻¹) *
              (M_W * Real.sqrt (L ^ 3)) :=
            mul_le_mul_of_nonneg_right (hstep.trans hstep2) (by positivity)
        _ = _ := by ring
    refine hH1.trans ?_
    have hsum : E_low * Real.sqrt ((M : ℝ) ^ 3) +
          (L / (Real.pi * (M : ℝ))) * M_W * Real.sqrt (L ^ 3) ≤
        (Real.sqrt (2 / L) ^ 3 * C_F * (12 * ((k : ℝ) + 2) / α ^ 2) +
          (4 * L / Real.pi + 2) * ((k : ℝ) + 2) * α * M_W * Real.sqrt (L ^ 3)) *
          (Real.log (1 / δ))⁻¹ := by linarith
    exact mul_le_mul_of_nonneg_right hsum (norm_nonneg _)
  · -- Case 2: `M = 0`, so `t < α`, i.e., `Real.log (1 / δ) < 2 * (k + 2) * α`!
    have hM0 : M = 0 := by omega
    have ht_lt : t / α < 1 := by
      have h := Nat.lt_floor_add_one (t / α)
      have hfl : ⌊t / α⌋₊ = 0 := hM0
      rw [hfl] at h; simpa using h
    have hlog_lt : Real.log (1 / δ) ≤ 2 * ((k : ℝ) + 2) * α := by
      have h1 : t < α := (div_lt_one hα_pos).mp ht_lt
      dsimp only [t] at h1
      have h2 := (div_lt_iff₀ (by positivity : 0 < 2 * ((k : ℝ) + 2))).mp h1
      linarith
    have h1_le : 1 ≤ 2 * ((k : ℝ) + 2) * α * (Real.log (1 / δ))⁻¹ := by
      rw [← div_eq_mul_inv, one_le_div hlog_pos]; exact hlog_lt
    have hdirect : |∫ x in boxSetND b3 L, W x * φ x| ≤
        M_W * Real.sqrt (L ^ 3) * ‖embH1 L hL φ hφ‖ := by
      set wLp := (memLp_two_μBox3_of_continuous L hW).toLp W
      have hint_eq : ∫ x in boxSetND b3 L, W x * φ x =
          ⟪wLp, h1ValLp L (embH1 L hL φ hφ)⟫_ℝ := by
        rw [MeasureTheory.L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [(memLp_two_μBox3_of_continuous L hW).coeFn_toLp,
          h1ValLp_embH1_coeFn L hL φ hφ] with x h1 h2
        rw [h1, h2, RCLike.inner_apply, conj_trivial]; ring
      have hval_le : ‖h1ValLp L (embH1 L hL φ hφ)‖ ≤ ‖embH1 L hL φ hφ‖ := by
        have hsq := h1_norm_sq_eq L (embH1 L hL φ hφ)
        simp only [h1ValNormSq, h1GradNormSq] at hsq
        nlinarith [norm_nonneg (h1ValLp L (embH1 L hL φ hφ)), norm_nonneg (embH1 L hL φ hφ),
          sq_nonneg ‖h1GradLp L (embH1 L hL φ hφ)‖]
      rw [hint_eq]
      calc |⟪wLp, h1ValLp L (embH1 L hL φ hφ)⟫_ℝ|
          ≤ ‖wLp‖ * ‖h1ValLp L (embH1 L hL φ hφ)‖ := abs_real_inner_le_norm _ _
        _ ≤ (M_W * Real.sqrt (L ^ 3)) * ‖embH1 L hL φ hφ‖ :=
            mul_le_mul (norm_toLp_continuous_le hL hMW hW hW_b) hval_le (norm_nonneg _)
              (by positivity)
    refine hdirect.trans ?_
    have hcoeff : M_W * Real.sqrt (L ^ 3) ≤
        (Real.sqrt (2 / L) ^ 3 * C_F * (12 * ((k : ℝ) + 2) / α ^ 2) +
          (4 * L / Real.pi + 2) * ((k : ℝ) + 2) * α * M_W * Real.sqrt (L ^ 3)) *
          (Real.log (1 / δ))⁻¹ := by
      have h1 : M_W * Real.sqrt (L ^ 3) ≤
          2 * ((k : ℝ) + 2) * α * M_W * Real.sqrt (L ^ 3) * (Real.log (1 / δ))⁻¹ := by
        calc M_W * Real.sqrt (L ^ 3) = (M_W * Real.sqrt (L ^ 3)) * 1 := (mul_one _).symm
          _ ≤ (M_W * Real.sqrt (L ^ 3)) * (2 * ((k : ℝ) + 2) * α * (Real.log (1 / δ))⁻¹) :=
              mul_le_mul_of_nonneg_left h1_le (by positivity)
          _ = _ := by ring
      have h2 : 0 ≤ Real.sqrt (2 / L) ^ 3 * C_F * (12 * ((k : ℝ) + 2) / α ^ 2) *
          (Real.log (1 / δ))⁻¹ := by positivity
      have h3 : 0 ≤ (4 * L / Real.pi) * ((k : ℝ) + 2) * α * M_W * Real.sqrt (L ^ 3) *
          (Real.log (1 / δ))⁻¹ := by positivity
      linarith
    exact mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)

/-! ### Section 6: Elementary `sin t - t cos t ≥ t³/6`, Smooth Cutoff Multipliers, & Headline
Interior `H⁻¹` Stability + Full-Box Simultaneous Uniqueness Theorems -/

/-- Determinant kernel `D(t) = sin t - t cos t`, strictly positive on `(0, π / 2]`. -/
noncomputable def detKernel (t : ℝ) : ℝ := Real.sin t - t * Real.cos t

lemma hasDerivAt_detKernel (t : ℝ) : HasDerivAt detKernel (t * Real.sin t) t := by
  have h1 := Real.hasDerivAt_sin t
  have h2 := (hasDerivAt_id t).mul (Real.hasDerivAt_cos t)
  exact (h1.sub h2).congr_deriv (by dsimp only [id]; ring)

/-- Elementary lower bound `sin t - t cos t ≥ t³ / 6` for ALL `t ∈ [0, π / 2]`. -/
lemma detKernel_ge_cube_div_six {t : ℝ} (ht0 : 0 ≤ t) (htpi : t ≤ Real.pi / 2) :
    t ^ 3 / 6 ≤ detKernel t := by
  let g : ℝ → ℝ := fun u => detKernel u - u ^ 3 / 6
  have hg_deriv : ∀ u : ℝ, HasDerivAt g (u * (Real.sin u - u / 2)) u := fun u => by
    have h1 := hasDerivAt_detKernel u
    have h2 : HasDerivAt (fun v : ℝ => v ^ 3 / 6) (u ^ 2 / 2) u := by
      have h := (hasDerivAt_pow 3 u).div_const (6 : ℝ)
      convert h using 1; ring
    convert h1.sub h2 using 1; ring
  have hmono : MonotoneOn g (Set.Icc 0 (Real.pi / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.pi / 2)) ?_ ?_ ?_
    · exact fun u _ => (hg_deriv u).continuousAt.continuousWithinAt
    · exact fun u _ => (hg_deriv u).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      rw [(hg_deriv u).deriv]
      have hsin : (2 / Real.pi) * u ≤ Real.sin u := Real.mul_le_sin hu.1.le hu.2.le
      have hhalf : u / 2 ≤ (2 / Real.pi) * u := by
        have hpi : Real.pi < 4 := Real.pi_lt_four
        have h1 : (1 / 2 : ℝ) ≤ 2 / Real.pi := by
          rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]; linarith
        calc u / 2 = (1 / 2) * u := by ring
          _ ≤ (2 / Real.pi) * u := mul_le_mul_of_nonneg_right h1 hu.1.le
      exact mul_nonneg hu.1.le (by linarith)
  have h0 : g 0 = 0 := by simp [g, detKernel]
  have hle : g 0 ≤ g t := hmono ⟨le_rfl, by positivity⟩ ⟨ht0, htpi⟩ ht0
  dsimp only [g] at h0 hle
  linarith

/-- Generic smooth cutoff test multiplier `mulCut L η m φ`: multiplies an interior test function
`φ` (vanishing for `x 0 ≤ -L / 2 + η`) by a `C¹` weight `m (x 0 + L / 2)` on `x 0 + L / 2 > η/2`. -/
noncomputable def mulCut (L η : ℝ) (m : ℝ → ℝ) (φ : R3 → ℝ) (x : R3) : ℝ :=
  if η / 2 < x0Shift L x then m (x0Shift L x) * φ x else 0

lemma mulCut_vanishesBoxBdry {L η : ℝ} (m : ℝ → ℝ) {φ : R3 → ℝ} (hφ_b : VanishesBoxBdryR L φ) :
    VanishesBoxBdryR L (mulCut L η m φ) := fun j y hy => by
  have ⟨h1, h2⟩ := hφ_b j y hy
  unfold mulCut
  constructor <;> split_ifs <;> simp [h1, h2]

lemma contDiff_mulCut {L η : ℝ} (hη : 0 < η) {m : ℝ → ℝ}
    (hm : ∀ s : ℝ, η / 2 < s → ContDiffAt ℝ 1 m s)
    {φ : R3 → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφ_eta : ∀ x : R3, x 0 ≤ -L / 2 + η → φ x = 0) :
    ContDiff ℝ 1 (mulCut L η m φ) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : 3 * η / 4 < x0Shift L x
  · have hopen : IsOpen {y : R3 | η / 2 < x0Shift L y} :=
      isOpen_lt continuous_const (contDiff_x0Shift L).continuous
    have hmem : x ∈ {y : R3 | η / 2 < x0Shift L y} := by change η / 2 < x0Shift L x; linarith
    have hev : mulCut L η m φ =ᶠ[𝓝 x] fun y => m (x0Shift L y) * φ y :=
      Filter.eventuallyEq_of_mem (hopen.mem_nhds hmem) fun y hy => by
        have hy' : η / 2 < x0Shift L y := hy
        simp only [mulCut, hy', ↓reduceIte]
    exact (((hm (x0Shift L x) hmem).comp x
      ((contDiff_x0Shift L).contDiffAt.of_le (by norm_num))).mul
      hφ.contDiffAt).congr_of_eventuallyEq hev
  · have hopen : IsOpen {y : R3 | x0Shift L y < η} :=
      isOpen_lt (contDiff_x0Shift L).continuous continuous_const
    have hmem : x ∈ {y : R3 | x0Shift L y < η} := by change x0Shift L x < η; linarith
    have hev : mulCut L η m φ =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
      Filter.eventuallyEq_of_mem (hopen.mem_nhds hmem) fun y hy => by
        have hy0 : y 0 ≤ -L / 2 + η := by
          have : y 0 + L / 2 < η := hy
          linarith
        unfold mulCut
        split_ifs
        · rw [hφ_eta y hy0, mul_zero]
        · rfl
    exact contDiffAt_const.congr_of_eventuallyEq hev

/-- Explicit `H¹(Q_L)` norm bound for `mulCut L η m φ`:
`‖embH1 (mulCut L η m φ)‖ ≤ 2 * (M₀ + M₁) * ‖embH1 φ‖`. -/
lemma norm_embH1_mulCut_le {L η M₀ M₁ : ℝ} (hL : 0 < L) (hη : 0 < η)
    (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) {m : ℝ → ℝ}
    (hm : ∀ s : ℝ, η / 2 < s → ContDiffAt ℝ 1 m s)
    (hm0 : ∀ s : ℝ, η / 2 < s → s ≤ L → |m s| ≤ M₀)
    (hm1 : ∀ s : ℝ, η / 2 < s → s ≤ L → |deriv m s| ≤ M₁)
    {φ : R3 → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφ_eta : ∀ x : R3, x 0 ≤ -L / 2 + η → φ x = 0) :
    ‖embH1 L hL (mulCut L η m φ) (contDiff_mulCut hη hm hφ hφ_eta)‖ ≤
      2 * (M₀ + M₁) * ‖embH1 L hL φ hφ‖ := by
  set ψ := mulCut L η m φ
  have hψ : ContDiff ℝ 1 ψ := contDiff_mulCut hη hm hφ hφ_eta
  have hpt : ∀ x ∈ boxSetND b3 L,
      ψ x ^ 2 + ‖gradR3 ψ x‖ ^ 2 ≤
        (2 * (M₀ + M₁)) ^ 2 * (φ x ^ 2 + ‖gradR3 φ x‖ ^ 2) := by
    intro x hx
    have hcl := boxSetND_subset_closedBox3 L hx
    have ⟨hs0, hsL⟩ := x0Shift_bounds_of_mem_closedBox3 hcl
    by_cases hgt : 3 * η / 4 < x0Shift L x
    · have hs_gt : η / 2 < x0Shift L x := by linarith
      have hopen : IsOpen {y : R3 | η / 2 < x0Shift L y} :=
        isOpen_lt continuous_const (contDiff_x0Shift L).continuous
      have hev : ψ =ᶠ[𝓝 x] fun y => m (x0Shift L y) * φ y :=
        Filter.eventuallyEq_of_mem (hopen.mem_nhds hs_gt) fun y hy => by
          have hy' : η / 2 < x0Shift L y := hy
          simp only [ψ, mulCut, hy', ↓reduceIte]
      have hψ_val : ψ x = m (x0Shift L x) * φ x := by
        simp only [ψ, mulCut, hs_gt, ↓reduceIte]
      have hgrad_ψ : gradR3 ψ x =
          (deriv m (x0Shift L x) * φ x) • b3 0 + m (x0Shift L x) • gradR3 φ x := by
        have hfd_x0 : HasFDerivAt (x0Shift L) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) x := by
          unfold x0Shift
          simpa using ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt (x := x)).add_const
            (L / 2)
        have hfd_m : HasFDerivAt (fun y => m (x0Shift L y))
            (deriv m (x0Shift L x) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) x :=
          ((hm (x0Shift L x) hs_gt).differentiableAt one_ne_zero).hasDerivAt.comp_hasFDerivAt
            x hfd_x0
        have hfd_prod := hfd_m.mul (hφ.differentiable one_ne_zero x).hasFDerivAt
        have hfd_ψ : HasFDerivAt ψ (m (x0Shift L x) • fderiv ℝ φ x +
            φ x • (deriv m (x0Shift L x) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3))) x :=
          hfd_prod.congr_of_eventuallyEq hev
        ext j
        change fderiv ℝ ψ x (EuclideanSpace.single j (1 : ℝ)) =
          (deriv m (x0Shift L x) * φ x) * (b3 0) j + m (x0Shift L x) * gradR3 φ x j
        rw [hfd_ψ.fderiv]
        fin_cases j
        · simp [gradR3, gradVec, b3, EuclideanSpace.basisFun_apply]; ring
        · simp [gradR3, gradVec, b3, EuclideanSpace.basisFun_apply]
        · simp [gradR3, gradVec, b3, EuclideanSpace.basisFun_apply]
      have hvm : |m (x0Shift L x)| ≤ M₀ := hm0 (x0Shift L x) hs_gt hsL
      have hdm : |deriv m (x0Shift L x)| ≤ M₁ := hm1 (x0Shift L x) hs_gt hsL
      have hval_sq : ψ x ^ 2 ≤ M₀ ^ 2 * φ x ^ 2 := by
        rw [hψ_val, mul_pow]
        have hm_sq : m (x0Shift L x) ^ 2 ≤ M₀ ^ 2 := by
          simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hvm 2
        exact mul_le_mul_of_nonneg_right hm_sq (sq_nonneg _)
      have hgrad_le : ‖gradR3 ψ x‖ ≤ M₁ * |φ x| + M₀ * ‖gradR3 φ x‖ := by
        rw [hgrad_ψ]
        refine (norm_add_le _ _).trans ?_
        simp only [norm_smul, Real.norm_eq_abs, b3.orthonormal.1 0, mul_one, abs_mul]
        exact add_le_add (mul_le_mul_of_nonneg_right hdm (abs_nonneg _))
          (mul_le_mul_of_nonneg_right hvm (norm_nonneg _))
      have hgrad_sq : ‖gradR3 ψ x‖ ^ 2 ≤ 2 * M₁ ^ 2 * φ x ^ 2 + 2 * M₀ ^ 2 * ‖gradR3 φ x‖ ^ 2 := by
        have h1 : ‖gradR3 ψ x‖ ^ 2 ≤ (M₁ * |φ x| + M₀ * ‖gradR3 φ x‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hgrad_le 2
        have h2 : (M₁ * |φ x| + M₀ * ‖gradR3 φ x‖) ^ 2 ≤
            2 * (M₁ * |φ x|) ^ 2 + 2 * (M₀ * ‖gradR3 φ x‖) ^ 2 := by
          nlinarith [sq_nonneg (M₁ * |φ x| - M₀ * ‖gradR3 φ x‖)]
        have h3 : 2 * (M₁ * |φ x|) ^ 2 + 2 * (M₀ * ‖gradR3 φ x‖) ^ 2 =
            2 * M₁ ^ 2 * φ x ^ 2 + 2 * M₀ ^ 2 * ‖gradR3 φ x‖ ^ 2 := by
          rw [mul_pow, mul_pow, sq_abs]; ring
        linarith
      have hM_le1 : M₀ ^ 2 + 2 * M₁ ^ 2 ≤ (2 * (M₀ + M₁)) ^ 2 := by nlinarith
      have hM_le2 : 2 * M₀ ^ 2 ≤ (2 * (M₀ + M₁)) ^ 2 := by nlinarith
      nlinarith [sq_nonneg (φ x), sq_nonneg ‖gradR3 φ x‖]
    · have hopen : IsOpen {y : R3 | x0Shift L y < η} :=
        isOpen_lt (contDiff_x0Shift L).continuous continuous_const
      have hmem : x ∈ {y : R3 | x0Shift L y < η} := by change x0Shift L x < η; linarith
      have hev : ψ =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
        Filter.eventuallyEq_of_mem (hopen.mem_nhds hmem) fun y hy => by
          have hy0 : y 0 ≤ -L / 2 + η := by
            have : y 0 + L / 2 < η := hy
            linarith
          unfold ψ mulCut
          split_ifs
          · rw [hφ_eta y hy0, mul_zero]
          · rfl
      have hψ0 : ψ x = 0 := hev.eq_of_nhds
      have hfd0 : HasFDerivAt ψ 0 x :=
        (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) x).congr_of_eventuallyEq hev
      have hg0 : gradR3 ψ x = 0 := by
        ext j
        change fderiv ℝ ψ x (EuclideanSpace.single j (1 : ℝ)) = 0
        rw [hfd0.fderiv]; simp
      rw [hψ0, hg0, norm_zero]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      positivity
  -- Integrate `hpt` over `boxSetND b3 L`:
  have hsq_eq : ∀ {u : R3 → ℝ} (hu : ContDiff ℝ 1 u),
      ‖embH1 L hL u hu‖ ^ 2 = ∫ x in boxSetND b3 L, (u x ^ 2 + ‖gradR3 u x‖ ^ 2) := by
    intro u hu
    have hsq := h1_norm_sq_eq L (embH1 L hL u hu)
    simp only [h1ValNormSq, h1GradNormSq] at hsq
    rw [hsq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
    have h1 : ∫ x, ⟪(h1ValLp L (embH1 L hL u hu)) x, (h1ValLp L (embH1 L hL u hu)) x⟫_ℝ ∂μBox3 L =
        ∫ x in boxSetND b3 L, u x ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [h1ValLp_embH1_coeFn L hL u hu] with x hx
      rw [hx, RCLike.inner_apply, conj_trivial, sq]
    have h2 : ∫ x, ⟪(h1GradLp L (embH1 L hL u hu)) x,
          (h1GradLp L (embH1 L hL u hu)) x⟫_ℝ ∂μBox3 L =
        ∫ x in boxSetND b3 L, ‖gradR3 u x‖ ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [h1GradLp_embH1_coeFn L hL u hu] with x hx
      rw [hx, real_inner_self_eq_norm_sq]; rfl
    have hgc : Continuous (gradR3 u) := by
      unfold gradR3 gradVec
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
      exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).continuous.comp
        (hu.continuous_fderiv one_ne_zero)
    have hiu : IntegrableOn (fun x => u x ^ 2) (boxSetND b3 L) volume :=
      integrableOn_boxSetND_of_continuousR b3 L (hu.continuous.pow 2)
    have hig : IntegrableOn (fun x => ‖gradR3 u x‖ ^ 2) (boxSetND b3 L) volume :=
      integrableOn_boxSetND_of_continuousR b3 L (hgc.norm.pow 2)
    rw [h1, h2, ← integral_add hiu hig]
  have hgc_ψ : Continuous (gradR3 ψ) := by
    unfold gradR3 gradVec
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
    exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).continuous.comp
      (hψ.continuous_fderiv one_ne_zero)
  have hgc_φ : Continuous (gradR3 φ) := by
    unfold gradR3 gradVec
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
    exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).continuous.comp
      (hφ.continuous_fderiv one_ne_zero)
  have hnorm_sq : ‖embH1 L hL ψ hψ‖ ^ 2 ≤ (2 * (M₀ + M₁) * ‖embH1 L hL φ hφ‖) ^ 2 := by
    rw [mul_pow, hsq_eq hψ, hsq_eq hφ, ← integral_const_mul]
    exact setIntegral_mono_on
      (integrableOn_boxSetND_of_continuousR b3 L ((hψ.continuous.pow 2).add (hgc_ψ.norm.pow 2)))
      (integrableOn_boxSetND_of_continuousR b3 L
        (continuous_const.mul ((hφ.continuous.pow 2).add (hgc_φ.norm.pow 2))))
      (measurableSet_boxSetND b3 L) hpt
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hnorm_sq

/-- Explicit multiplier norm envelope `pdMulNorm L η k` covering ALL five Cramer/tangential
dual test multipliers on the interior slab `s ∈ [η / 2, L]`. -/
noncomputable def pdMulNorm (L η : ℝ) (k : ℕ) : ℝ :=
  let s₀ := min (η / 2) 1
  let α := pdAlpha L
  let Dmin := (α * s₀) ^ 3 / 6
  let L1 := max L 1
  let Bden := s₀ ^ (k + 1) * Dmin
  2 * ((((k : ℝ) + 2) * (1 + α) * L1) / Bden +
    (2 * ((k : ℝ) + 2) ^ 3 * (1 + α) ^ 3 * L1 ^ (k + 3)) / Bden ^ 2)

lemma pdMulNorm_pos {L η : ℝ} (hL : 0 < L) (hη : 0 < η) (k : ℕ) : 0 < pdMulNorm L η k := by
  unfold pdMulNorm
  have hα := pdAlpha_pos hL
  have hs₀ : 0 < min (η / 2) 1 := lt_min (by positivity) zero_lt_one
  have hL1 : (0 : ℝ) < max L 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  positivity

/-- Unified weighted `O((log(1/δ))⁻¹)` `H⁻¹(Q_L)` stability constant for `W1, W2, FA, FC`. -/
noncomputable def pdConvWeightedLogConst (L M_A M_q : ℝ) (N k : ℕ) : ℝ :=
  let C_F := pdConvFourierConst L M_A M_q N k
  let c_F := pdConvFourierRate L k
  let α := c_F * (3 * Real.pi / L) + 1
  let L1 := max L 1
  let M_W := 2 * ((k : ℝ) + 1) * (1 + pdAlpha L * L1) * L1 ^ (k + 1) * (M_A + M_q + 1)
  Real.sqrt (2 / L) ^ 3 * C_F * (12 * ((k : ℝ) + 2) / α ^ 2) +
    (4 * L / Real.pi + 2) * ((k : ℝ) + 2) * α * M_W * Real.sqrt (L ^ 3)

lemma pdConvWeightedLogConst_pos {L M_A M_q : ℝ} (hL : 0 < L) (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q)
    (N k : ℕ) : 0 < pdConvWeightedLogConst L M_A M_q N k := by
  unfold pdConvWeightedLogConst
  have hCF := pdConvFourierConst_nonneg hL hMA hMq N k
  have hcF := pdConvFourierRate_pos hL k
  have hα : 0 < pdConvFourierRate L k * (3 * Real.pi / L) + 1 := by positivity
  have hαp := pdAlpha_pos hL
  have hL1 : 0 < max L 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hMW_pos : 0 < 2 * ((k : ℝ) + 1) * (1 + pdAlpha L * max L 1) * (max L 1) ^ (k + 1) *
      (M_A + M_q + 1) := by positivity
  have hterm1 : 0 ≤ Real.sqrt (2 / L) ^ 3 * pdConvFourierConst L M_A M_q N k *
      (12 * ((k : ℝ) + 2) / (pdConvFourierRate L k * (3 * Real.pi / L) + 1) ^ 2) := by positivity
  have hterm2 : 0 < (4 * L / Real.pi + 2) * ((k : ℝ) + 2) *
      (pdConvFourierRate L k * (3 * Real.pi / L) + 1) *
      (2 * ((k : ℝ) + 1) * (1 + pdAlpha L * max L 1) * (max L 1) ^ (k + 1) *
        (M_A + M_q + 1)) * Real.sqrt (L ^ 3) := by positivity
  linarith

/-- Weighted `H⁻¹(Q_L)` `O((log(1/δ))⁻¹)` stability for all 4 combinations `W1, W2, FA, FC`
simultaneously on the full box `Q_L`. -/
theorem pdConvSchrod_weighted_log_Hminus1_stability_3D
    {L M_A M_q δ : ℝ} (hL : 0 < L) (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q)
    (hδ : 0 < δ) (hδ3 : δ ≤ 1 / 3) (N : ℕ) {k : ℕ} (hk : k ∈ Finset.Icc 1 N)
    {A B_vec : ℕ → R3 → R3}
    (hA_c : ∀ j ∈ Finset.Icc 1 N, Continuous (A j))
    (hA_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖A j x‖ ≤ M_A)
    (hB_c : ∀ j ∈ Finset.Icc 1 N, Continuous (B_vec j))
    (hB_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖B_vec j x‖ ≤ M_A)
    {q p : ℕ → R3 → ℝ}
    (hq_c : ∀ j ∈ Finset.Icc 1 N, Continuous (q (j + 1)))
    (hq_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q (j + 1) x| ≤ M_q)
    (hp_c : ∀ j ∈ Finset.Icc 1 N, Continuous (p (j + 1)))
    (hp_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |p (j + 1) x| ≤ M_q)
    (heqA : ∀ j, 1 ≤ j → j < k → ∀ x ∈ closedBox3 L, A j x = B_vec j x)
    (heqq : ∀ j, 1 ≤ j → j < k → ∀ x ∈ closedBox3 L, q (j + 1) x = p (j + 1) x)
    (hDtN : ∀ (g : R3 → ℝ) (hg : ContDiff ℝ 2 g)
      (_hv_g : VanishesInaccFace L g)
      (hsm : harmLiftC1Norm hL g hg ≤ convSchrodRadius L M_A M_q N)
      (h : R3 → ℝ) (hh : ContDiff ℝ 2 h) (_hv_h : VanishesInaccFace L h),
      |weakConvSchrodDtN hL hMA hMq N hA_c hA_b hq_c hq_b hg hsm
          (embH1 L hL h (hh.of_le (by norm_num))) -
        weakConvSchrodDtN hL hMA hMq N hB_c hB_b hp_c hp_b hg hsm
          (embH1 L hL h (hh.of_le (by norm_num)))| ≤
        δ * ‖embH1 L hL h (hh.of_le (by norm_num))‖)
    {φ : R3 → ℝ} (hφ : ContDiff ℝ 1 φ) (hφ_bdry : VanishesBoxBdryR L φ) :
    let s : R3 → ℝ := x0Shift L
    let α : ℝ := pdAlpha L
    let W1 : R3 → ℝ := fun x => s x ^ (k + 1) * (A k x - B_vec k x) 1
    let W2 : R3 → ℝ := fun x => s x ^ (k + 1) * (A k x - B_vec k x) 2
    let FA : R3 → ℝ := fun x =>
      ((k : ℝ) + 1) * (s x ^ k * (A k x - B_vec k x) 0 +
        s x ^ (k + 1) * (q (k + 1) x - p (k + 1) x))
    let FC : R3 → ℝ := fun x =>
      ((k : ℝ) * s x ^ (k - 1) * Real.sin (α * s x) +
          α * s x ^ k * Real.cos (α * s x)) * (A k x - B_vec k x) 0 +
        ((k : ℝ) + 1) * s x ^ k * Real.sin (α * s x) * (q (k + 1) x - p (k + 1) x)
    let Bnd := pdConvWeightedLogConst L M_A M_q N k *
      (Real.log (1 / δ))⁻¹ * ‖embH1 L hL φ hφ‖
    |∫ x in boxSetND b3 L, W1 x * φ x| ≤ Bnd ∧
    |∫ x in boxSetND b3 L, W2 x * φ x| ≤ Bnd ∧
    |∫ x in boxSetND b3 L, FA x * φ x| ≤ Bnd ∧
    |∫ x in boxSetND b3 L, FC x * φ x| ≤ Bnd := by
  intro s α W1 W2 FA FC Bnd
  have hδ1 : δ ≤ 1 := by linarith
  have hL1_ge1 : (1 : ℝ) ≤ max L 1 := le_max_right _ _
  have hL_le_L1 : L ≤ max L 1 := le_max_left _ _
  have hα_pos : 0 < α := pdAlpha_pos hL
  set L1 := max L 1
  set M_W : ℝ := 2 * ((k : ℝ) + 1) * (1 + α * L1) * L1 ^ (k + 1) * (M_A + M_q + 1)
  have hMW_nn : 0 ≤ M_W := by dsimp only [M_W]; positivity
  have hV_pt : ∀ (j : Fin 3), ∀ x ∈ closedBox3 L, |(A k x - B_vec k x) j| ≤ 2 * M_A :=
    fun j x hx => by
    have h1 : |(A k x - B_vec k x) j| ≤ ‖A k x - B_vec k x‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (A k x - B_vec k x) j
    exact h1.trans ((norm_sub_le _ _).trans (by linarith [hA_b k hk x hx, hB_b k hk x hx]))
  have hQ_pt : ∀ x ∈ closedBox3 L, |q (k + 1) x - p (k + 1) x| ≤ 2 * M_q := fun x hx =>
    (abs_sub _ _).trans (by linarith [hq_b k hk x hx, hp_b k hk x hx])
  have hs_pow_le : ∀ (m : ℕ), m ≤ k + 1 → ∀ x ∈ closedBox3 L, s x ^ m ≤ L1 ^ (k + 1) := by
    intro m hm x hx
    have ⟨hs0, hsL⟩ := x0Shift_bounds_of_mem_closedBox3 hx
    calc s x ^ m ≤ L1 ^ m := pow_le_pow_left₀ hs0 (hsL.trans hL_le_L1) m
      _ ≤ L1 ^ (k + 1) := pow_le_pow_right₀ hL1_ge1 hm
  have hW1_b : ∀ x ∈ closedBox3 L, |W1 x| ≤ M_W := fun x hx => by
    dsimp only [W1]
    have ⟨hs0, _⟩ := x0Shift_bounds_of_mem_closedBox3 hx
    rw [abs_mul, abs_of_nonneg (pow_nonneg hs0 _)]
    calc s x ^ (k + 1) * |(A k x - B_vec k x) 1|
        ≤ L1 ^ (k + 1) * (2 * M_A) :=
          mul_le_mul (hs_pow_le (k + 1) le_rfl x hx) (hV_pt 1 x hx) (abs_nonneg _) (by positivity)
      _ ≤ M_W := by
          dsimp only [M_W]
          have h1 : (1 : ℝ) ≤ ((k : ℝ) + 1) * (1 + α * L1) :=
            one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α := ℝ) k])
              (by linarith [mul_nonneg hα_pos.le (by positivity : (0 : ℝ) ≤ L1)])
          have h2 : M_A ≤ M_A + M_q + 1 := by linarith
          have h3 : 2 * M_A ≤ 2 * ((k : ℝ) + 1) * (1 + α * L1) * (M_A + M_q + 1) := by
            have ha : 2 * M_A ≤ 2 * (M_A + M_q + 1) := by linarith
            calc 2 * M_A ≤ 2 * (M_A + M_q + 1) := ha
              _ ≤ 2 * (M_A + M_q + 1) * (((k : ℝ) + 1) * (1 + α * L1)) :=
                  le_mul_of_one_le_right (by positivity) h1
              _ = _ := by ring
          have hmul := mul_le_mul_of_nonneg_right h3
            (pow_nonneg (by positivity : (0 : ℝ) ≤ L1) (k + 1))
          linarith
  have hW2_b : ∀ x ∈ closedBox3 L, |W2 x| ≤ M_W := fun x hx => by
    dsimp only [W2]
    have ⟨hs0, _⟩ := x0Shift_bounds_of_mem_closedBox3 hx
    rw [abs_mul, abs_of_nonneg (pow_nonneg hs0 _)]
    calc s x ^ (k + 1) * |(A k x - B_vec k x) 2|
        ≤ L1 ^ (k + 1) * (2 * M_A) :=
          mul_le_mul (hs_pow_le (k + 1) le_rfl x hx) (hV_pt 2 x hx) (abs_nonneg _) (by positivity)
      _ ≤ M_W := by
          dsimp only [M_W]
          have h1 : (1 : ℝ) ≤ ((k : ℝ) + 1) * (1 + α * L1) :=
            one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α := ℝ) k])
              (by linarith [mul_nonneg hα_pos.le (by positivity : (0 : ℝ) ≤ L1)])
          have h3 : 2 * M_A ≤ 2 * ((k : ℝ) + 1) * (1 + α * L1) * (M_A + M_q + 1) := by
            calc 2 * M_A ≤ 2 * (M_A + M_q + 1) := by linarith
              _ ≤ 2 * (M_A + M_q + 1) * (((k : ℝ) + 1) * (1 + α * L1)) :=
                  le_mul_of_one_le_right (by positivity) h1
              _ = _ := by ring
          have hmul := mul_le_mul_of_nonneg_right h3
            (pow_nonneg (by positivity : (0 : ℝ) ≤ L1) (k + 1))
          linarith
  have hFA_b : ∀ x ∈ closedBox3 L, |FA x| ≤ M_W := fun x hx => by
    dsimp only [FA]
    have ⟨hs0, _⟩ := x0Shift_bounds_of_mem_closedBox3 hx
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)]
    have h1 : |s x ^ k * (A k x - B_vec k x) 0| ≤ L1 ^ (k + 1) * (2 * M_A) := by
      rw [abs_mul, abs_of_nonneg (pow_nonneg hs0 _)]
      exact mul_le_mul (hs_pow_le k (by omega) x hx) (hV_pt 0 x hx) (abs_nonneg _) (by positivity)
    have h2 : |s x ^ (k + 1) * (q (k + 1) x - p (k + 1) x)| ≤ L1 ^ (k + 1) * (2 * M_q) := by
      rw [abs_mul, abs_of_nonneg (pow_nonneg hs0 _)]
      exact mul_le_mul (hs_pow_le (k + 1) le_rfl x hx) (hQ_pt x hx) (abs_nonneg _) (by positivity)
    have hsum : |s x ^ k * (A k x - B_vec k x) 0 +
        s x ^ (k + 1) * (q (k + 1) x - p (k + 1) x)| ≤ L1 ^ (k + 1) * (2 * (M_A + M_q)) := by
      exact (abs_add_le _ _).trans (by linarith)
    calc ((k : ℝ) + 1) * |s x ^ k * (A k x - B_vec k x) 0 +
          s x ^ (k + 1) * (q (k + 1) x - p (k + 1) x)|
        ≤ ((k : ℝ) + 1) * (L1 ^ (k + 1) * (2 * (M_A + M_q))) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ ≤ M_W := by
          dsimp only [M_W]
          have h1a : (1 : ℝ) ≤ 1 + α * L1 := by
            linarith [mul_nonneg hα_pos.le (by positivity : (0 : ℝ) ≤ L1)]
          have h2a : 2 * ((k : ℝ) + 1) * L1 ^ (k + 1) * (M_A + M_q) ≤
              2 * ((k : ℝ) + 1) * L1 ^ (k + 1) * (M_A + M_q + 1) := by
            have hnn : 0 ≤ 2 * ((k : ℝ) + 1) * L1 ^ (k + 1) := by positivity
            nlinarith
          have h3a := le_mul_of_one_le_right
            (by positivity : 0 ≤ 2 * ((k : ℝ) + 1) * L1 ^ (k + 1) * (M_A + M_q + 1)) h1a
          linarith
  have hFC_b : ∀ x ∈ closedBox3 L, |FC x| ≤ M_W := fun x hx => by
    dsimp only [FC]
    have ⟨hs0, _⟩ := x0Shift_bounds_of_mem_closedBox3 hx
    have h1a : |(k : ℝ) * s x ^ (k - 1) * Real.sin (α * s x)| ≤ (k : ℝ) * L1 ^ (k + 1) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg k),
        abs_of_nonneg (pow_nonneg hs0 _)]
      have hle := mul_le_mul (hs_pow_le (k - 1) (by omega) x hx) (Real.abs_sin_le_one (α * s x))
        (abs_nonneg _) (by positivity)
      calc (k : ℝ) * s x ^ (k - 1) * |Real.sin (α * s x)|
          = (k : ℝ) * (s x ^ (k - 1) * |Real.sin (α * s x)|) := by ring
        _ ≤ (k : ℝ) * (L1 ^ (k + 1) * 1) := mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg k)
        _ = (k : ℝ) * L1 ^ (k + 1) := by ring
    have h1b : |α * s x ^ k * Real.cos (α * s x)| ≤ α * L1 ^ (k + 1) := by
      rw [abs_mul, abs_mul, abs_of_nonneg hα_pos.le, abs_of_nonneg (pow_nonneg hs0 _)]
      have hle := mul_le_mul (hs_pow_le k (by omega) x hx) (Real.abs_cos_le_one (α * s x))
        (abs_nonneg _) (by positivity)
      calc α * s x ^ k * |Real.cos (α * s x)| = α * (s x ^ k * |Real.cos (α * s x)|) := by ring
        _ ≤ α * (L1 ^ (k + 1) * 1) := mul_le_mul_of_nonneg_left hle hα_pos.le
        _ = α * L1 ^ (k + 1) := by ring
    have h1 : |((k : ℝ) * s x ^ (k - 1) * Real.sin (α * s x) +
        α * s x ^ k * Real.cos (α * s x)) * (A k x - B_vec k x) 0| ≤
        ((k : ℝ) + α) * L1 ^ (k + 1) * (2 * M_A) := by
      rw [abs_mul]
      have hsum : |(k : ℝ) * s x ^ (k - 1) * Real.sin (α * s x) +
          α * s x ^ k * Real.cos (α * s x)| ≤ ((k : ℝ) + α) * L1 ^ (k + 1) :=
        (abs_add_le _ _).trans (by linarith)
      exact mul_le_mul hsum (hV_pt 0 x hx) (abs_nonneg _) (by positivity)
    have h2 : |((k : ℝ) + 1) * s x ^ k * Real.sin (α * s x) * (q (k + 1) x - p (k + 1) x)| ≤
        ((k : ℝ) + 1) * L1 ^ (k + 1) * (2 * M_q) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1),
        abs_of_nonneg (pow_nonneg hs0 _)]
      have hle := mul_le_mul (hs_pow_le k (by omega) x hx) (Real.abs_sin_le_one (α * s x))
        (abs_nonneg _) (by positivity)
      have hle2 : ((k : ℝ) + 1) * s x ^ k * |Real.sin (α * s x)| ≤
          ((k : ℝ) + 1) * L1 ^ (k + 1) := by
        calc ((k : ℝ) + 1) * s x ^ k * |Real.sin (α * s x)|
            = ((k : ℝ) + 1) * (s x ^ k * |Real.sin (α * s x)|) := by ring
          _ ≤ ((k : ℝ) + 1) * (L1 ^ (k + 1) * 1) := mul_le_mul_of_nonneg_left hle (by positivity)
          _ = _ := by ring
      exact mul_le_mul hle2 (hQ_pt x hx) (abs_nonneg _) (by positivity)
    refine (abs_add_le _ _).trans ?_
    have hk_le : (k : ℝ) + α ≤ ((k : ℝ) + 1) * (1 + α * L1) := by
      have hα_le : α ≤ α * L1 := le_mul_of_one_le_right hα_pos.le hL1_ge1
      have h1_le : (k : ℝ) + α * L1 ≤ ((k : ℝ) + 1) * (1 + α * L1) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) k, mul_nonneg hα_pos.le (by positivity : (0 : ℝ) ≤ L1)]
      linarith
    have hk1_le : (k : ℝ) + 1 ≤ ((k : ℝ) + 1) * (1 + α * L1) :=
      le_mul_of_one_le_right (by positivity)
        (by linarith [mul_nonneg hα_pos.le (by positivity : (0 : ℝ) ≤ L1)])
    have hA_le : ((k : ℝ) + α) * L1 ^ (k + 1) * (2 * M_A) ≤
        ((k : ℝ) + 1) * (1 + α * L1) * L1 ^ (k + 1) * (2 * M_A) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk_le (by positivity)) (by positivity)
    have hQ_le : ((k : ℝ) + 1) * L1 ^ (k + 1) * (2 * M_q) ≤
        ((k : ℝ) + 1) * (1 + α * L1) * L1 ^ (k + 1) * (2 * M_q) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk1_le (by positivity)) (by positivity)
    have hsum_le : ((k : ℝ) + 1) * (1 + α * L1) * L1 ^ (k + 1) * (2 * M_A) +
        ((k : ℝ) + 1) * (1 + α * L1) * L1 ^ (k + 1) * (2 * M_q) ≤ M_W := by
      dsimp only [M_W]
      have hnn : 0 ≤ 2 * ((k : ℝ) + 1) * (1 + α * L1) * L1 ^ (k + 1) := by positivity
      nlinarith
    linarith
  have hW1_c : Continuous W1 :=
    ((contDiff_x0Shift L).continuous.pow (k + 1)).mul
      ((EuclideanSpace.proj (1 : Fin 3)).continuous.comp ((hA_c k hk).sub (hB_c k hk)))
  have hW2_c : Continuous W2 :=
    ((contDiff_x0Shift L).continuous.pow (k + 1)).mul
      ((EuclideanSpace.proj (2 : Fin 3)).continuous.comp ((hA_c k hk).sub (hB_c k hk)))
  have hFA_c : Continuous FA :=
    continuous_const.mul
      ((((contDiff_x0Shift L).continuous.pow k).mul
          ((EuclideanSpace.proj (0 : Fin 3)).continuous.comp ((hA_c k hk).sub (hB_c k hk)))).add
        (((contDiff_x0Shift L).continuous.pow (k + 1)).mul ((hq_c k hk).sub (hp_c k hk))))
  have hsin_c : Continuous (fun x : R3 => Real.sin (α * s x)) :=
    Real.continuous_sin.comp (continuous_const.mul (contDiff_x0Shift L).continuous)
  have hcos_c : Continuous (fun x : R3 => Real.cos (α * s x)) :=
    Real.continuous_cos.comp (continuous_const.mul (contDiff_x0Shift L).continuous)
  have hFC_c : Continuous FC :=
    ((((continuous_const.mul ((contDiff_x0Shift L).continuous.pow (k - 1))).mul hsin_c).add
        ((continuous_const.mul ((contDiff_x0Shift L).continuous.pow k)).mul hcos_c)).mul
        ((EuclideanSpace.proj (0 : Fin 3)).continuous.comp ((hA_c k hk).sub (hB_c k hk)))).add
      ((((continuous_const.mul ((contDiff_x0Shift L).continuous.pow k)).mul hsin_c)).mul
        ((hq_c k hk).sub (hp_c k hk)))
  have hfour := fun (ξ₀ : ℝ) (ξ' : R3) (hξ₀ : Real.pi / L ≤ ξ₀) (hξ0 : ξ' 0 = 0) =>
    pdConvSchrod_hybrid_fourier_bounds_3D hL hMA hMq hδ hδ1 N hk
      hA_c hA_b hB_c hB_b hq_c hq_b hp_c hp_b heqA heqq hDtN hξ₀ hξ0
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact abs_boxIntegral_le_log_of_hybrid_fourier_bound hL hMW_nn
      (pdConvFourierConst_nonneg hL hMA hMq N k) (pdConvFourierRate_pos hL k)
      hδ hδ3 k hW1_c hW1_b (fun ξ₀ ξ' h1 h2 => (hfour ξ₀ ξ' h1 h2).1) hφ hφ_bdry
  · exact abs_boxIntegral_le_log_of_hybrid_fourier_bound hL hMW_nn
      (pdConvFourierConst_nonneg hL hMA hMq N k) (pdConvFourierRate_pos hL k)
      hδ hδ3 k hW2_c hW2_b (fun ξ₀ ξ' h1 h2 => (hfour ξ₀ ξ' h1 h2).2.1) hφ hφ_bdry
  · exact abs_boxIntegral_le_log_of_hybrid_fourier_bound hL hMW_nn
      (pdConvFourierConst_nonneg hL hMA hMq N k) (pdConvFourierRate_pos hL k)
      hδ hδ3 k hFA_c hFA_b (fun ξ₀ ξ' h1 h2 => (hfour ξ₀ ξ' h1 h2).2.2.1) hφ hφ_bdry
  · exact abs_boxIntegral_le_log_of_hybrid_fourier_bound hL hMW_nn
      (pdConvFourierConst_nonneg hL hMA hMq N k) (pdConvFourierRate_pos hL k)
      hδ hδ3 k hFC_c hFC_b (fun ξ₀ ξ' h1 h2 => (hfour ξ₀ ξ' h1 h2).2.2.2) hφ hφ_bdry

/-- Explicit sharp single-logarithmic interior `H⁻¹(Q_L)` stability constant for Track G Rung 2. -/
noncomputable def pdConvInteriorLogStabConst (L η M_A M_q : ℝ) (N k : ℕ) : ℝ :=
  2 * pdMulNorm L η k * pdConvWeightedLogConst L M_A M_q N k

lemma pdConvInteriorLogStabConst_pos {L η M_A M_q : ℝ} (hL : 0 < L) (hη : 0 < η)
    (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q) (N k : ℕ) :
    0 < pdConvInteriorLogStabConst L η M_A M_q N k := by
  unfold pdConvInteriorLogStabConst
  have h1 := pdMulNorm_pos hL hη k
  have h2 := pdConvWeightedLogConst_pos hL hMA hMq N k
  positivity

/-- `C¹` linear-tail extension of a function `(f, f')` from `(-∞, L]` to all of `ℝ`:
equals `f s` for `s ≤ L` and `f L + f' L * (s - L)` for `s > L`. -/
noncomputable def extC1 (L : ℝ) (f f' : ℝ → ℝ) (s : ℝ) : ℝ :=
  if s ≤ L then f s else f L + f' L * (s - L)

private lemma hasDerivAt_extC1 {L a : ℝ} {f f' : ℝ → ℝ}
    (hf : ∀ s, a < s → s ≤ L → HasDerivAt f (f' s) s) {s : ℝ} (hs : a < s) :
    HasDerivAt (extC1 L f f') (if s ≤ L then f' s else f' L) s := by
  rcases lt_trichotomy s L with hlt | heq | hgt
  · have hev : extC1 L f f' =ᶠ[𝓝 s] f :=
      Filter.eventuallyEq_of_mem (Iio_mem_nhds hlt) fun y hy => by
        have hy' : y ≤ L := le_of_lt hy
        simp only [extC1, hy', ↓reduceIte]
    simpa only [hlt.le, ↓reduceIte] using (hf s hs hlt.le).congr_of_eventuallyEq hev
  · rw [heq] at hs ⊢
    have hleft : HasDerivWithinAt (extC1 L f f') (f' L) (Set.Iic L) L := by
      refine (hf L hs le_rfl).hasDerivWithinAt.congr ?_ (by simp [extC1])
      intro y hy; simp only [extC1, show y ≤ L from hy, ↓reduceIte]
    have hlin : HasDerivAt (fun y : ℝ => f L + f' L * (y - L)) (f' L) L := by
      have h1 : HasDerivAt (fun y : ℝ => y - L) 1 L := (hasDerivAt_id L).sub_const L
      have h2 := (h1.const_mul (f' L)).const_add (f L)
      simpa using h2
    have hright : HasDerivWithinAt (extC1 L f f') (f' L) (Set.Ici L) L := by
      refine hlin.hasDerivWithinAt.congr ?_ (by simp [extC1])
      intro y hy
      by_cases hyl : y ≤ L
      · have hy_eq : y = L := le_antisymm hyl hy
        subst hy_eq; simp [extC1]
      · simp only [extC1, hyl, ↓reduceIte]
    have hunion := hleft.union hright
    rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion
    simpa only [le_rfl, ↓reduceIte] using hunion
  · have hnot : ¬ s ≤ L := not_le.mpr hgt
    have hev : extC1 L f f' =ᶠ[𝓝 s] fun y => f L + f' L * (y - L) :=
      Filter.eventuallyEq_of_mem (Ioi_mem_nhds hgt) fun y hy => by
        have hyn : ¬ y ≤ L := not_le.mpr hy
        simp only [extC1, hyn, ↓reduceIte]
    have hlin : HasDerivAt (fun y : ℝ => f L + f' L * (y - L)) (f' L) s := by
      have h1 : HasDerivAt (fun y : ℝ => y - L) 1 s := (hasDerivAt_id s).sub_const L
      have h2 := (h1.const_mul (f' L)).const_add (f L)
      simpa using h2
    simpa only [hnot, ↓reduceIte] using hlin.congr_of_eventuallyEq hev

private lemma contDiffAt_extC1 {L a : ℝ} {f f' : ℝ → ℝ}
    (hf : ∀ s, a < s → s ≤ L → HasDerivAt f (f' s) s)
    (hf'_c : ∀ s, a < s → s ≤ L → ContinuousAt f' s) {s : ℝ} (hs : a < s) :
    ContDiffAt ℝ 1 (extC1 L f f') s := by
  have hU_open : IsOpen (Set.Ioi a) := isOpen_Ioi
  have hd_on : ∀ y ∈ Set.Ioi a,
      HasDerivAt (extC1 L f f') (if y ≤ L then f' y else f' L) y := fun y hy =>
    hasDerivAt_extC1 hf hy
  have hderiv_eq : Set.EqOn (deriv (extC1 L f f')) (fun y => if y ≤ L then f' y else f' L)
      (Set.Ioi a) := fun y hy => (hd_on y hy).deriv
  have hcont_d : ContinuousOn (fun y => if y ≤ L then f' y else f' L) (Set.Ioi a) := by
    intro y hy
    rcases lt_trichotomy y L with hlt | heq | hgt
    · have hev : (fun z => if z ≤ L then f' z else f' L) =ᶠ[𝓝 y] f' :=
        Filter.eventuallyEq_of_mem (Iio_mem_nhds hlt) fun z hz => by
          simp only [show z ≤ L from le_of_lt hz, ↓reduceIte]
      exact ((hf'_c y hy hlt.le).congr hev.symm).continuousWithinAt
    · rw [heq] at hy ⊢
      rw [continuousWithinAt_iff_continuousAt (hU_open.mem_nhds hy)]
      rw [Metric.continuousAt_iff]
      intro ε hε
      have hfc := Metric.continuousAt_iff.mp (hf'_c L hy le_rfl) ε hε
      rcases hfc with ⟨δ, hδ, hball⟩
      refine ⟨δ, hδ, fun z hz => ?_⟩
      by_cases hzl : z ≤ L
      · simp only [hzl, le_rfl, ↓reduceIte]; exact hball hz
      · simp only [hzl, le_rfl, ↓reduceIte, dist_self]; exact hε
    · have hev : (fun z => if z ≤ L then f' z else f' L) =ᶠ[𝓝 y] fun _ => f' L :=
        Filter.eventuallyEq_of_mem (Ioi_mem_nhds hgt) fun z hz => by
          simp only [not_le.mpr hz, ↓reduceIte]
      exact (continuousAt_const.congr hev.symm).continuousWithinAt
  have hcd_on : ContDiffOn ℝ 1 (extC1 L f f') (Set.Ioi a) := by
    rw [contDiffOn_one_iff_derivWithin hU_open.uniqueDiffOn]
    refine ⟨fun y hy => (hd_on y hy).differentiableAt.differentiableWithinAt, ?_⟩
    refine hcont_d.congr fun y hy => ?_
    rw [derivWithin_of_isOpen hU_open hy, hderiv_eq hy]
  exact hcd_on.contDiffAt (hU_open.mem_nhds hs)

/-- Helper: general quotient multiplier `num(s) / den(s)` extended smoothly via `extC1` beyond `L`
yields a valid `C¹` test function `mulCut` agreeing with `(num / den) * φ` on `closedBox3 L` with
`‖embH1‖ ≤ pdMulNorm L η k * ‖embH1 φ‖`! -/
private lemma pd_quot_mulCut_exists {L η : ℝ} (hL : 0 < L) (hη : 0 < η) (k : ℕ)
    {num den num' den' : ℝ → ℝ}
    (hnum_d : ∀ s, HasDerivAt num (num' s) s)
    (hden_d : ∀ s, HasDerivAt den (den' s) s)
    (hnum_c : Continuous num') (hden_c : Continuous den')
    (hden_ge : ∀ s, η / 2 < s → s ≤ L →
      (min (η / 2) 1) ^ (k + 1) * ((pdAlpha L * min (η / 2) 1) ^ 3 / 6) ≤ den s)
    (hnum_le : ∀ s, η / 2 < s → s ≤ L →
      |num s| ≤ ((k : ℝ) + 2) * (1 + pdAlpha L) * max L 1)
    (hder_le : ∀ s, η / 2 < s → s ≤ L →
      |num' s * den s - num s * den' s| ≤
        2 * ((k : ℝ) + 2) ^ 3 * (1 + pdAlpha L) ^ 3 * (max L 1) ^ (k + 3))
    {φ : R3 → ℝ} (hφ : ContDiff ℝ 1 φ) (hφ_bdry : VanishesBoxBdryR L φ)
    (hφ_eta : ∀ x : R3, x 0 ≤ -L / 2 + η → φ x = 0) :
    ∃ (ψ : R3 → ℝ) (hψ : ContDiff ℝ 1 ψ),
      VanishesBoxBdryR L ψ ∧
      (∀ x ∈ boxSetND b3 L, ψ x = if η / 2 < x0Shift L x then
          (num (x0Shift L x) / den (x0Shift L x)) * φ x else 0) ∧
      ‖embH1 L hL ψ hψ‖ ≤ pdMulNorm L η k * ‖embH1 L hL φ hφ‖ := by
  set s₀ := min (η / 2) 1
  set α := pdAlpha L
  set Dmin := (α * s₀) ^ 3 / 6
  set L1 := max L 1
  set Bden := s₀ ^ (k + 1) * Dmin
  have hα_pos : 0 < α := pdAlpha_pos hL
  have hs₀_pos : 0 < s₀ := lt_min (by positivity) zero_lt_one
  have hBden_pos : 0 < Bden := by dsimp only [Bden, Dmin]; positivity
  let f : ℝ → ℝ := fun s => num s / den s
  let f' : ℝ → ℝ := fun s => (num' s * den s - num s * den' s) / den s ^ 2
  have hden_ne : ∀ s, η / 2 < s → s ≤ L → den s ≠ 0 := fun s h1 h2 =>
    ne_of_gt (lt_of_lt_of_le hBden_pos (hden_ge s h1 h2))
  have hf_d : ∀ s, η / 2 < s → s ≤ L → HasDerivAt f (f' s) s := fun s h1 h2 =>
    (hnum_d s).div (hden_d s) (hden_ne s h1 h2)
  have hnum_cont : Continuous num :=
    continuous_iff_continuousAt.mpr fun s => (hnum_d s).continuousAt
  have hden_cont : Continuous den :=
    continuous_iff_continuousAt.mpr fun s => (hden_d s).continuousAt
  have hf'_c : ∀ s, η / 2 < s → s ≤ L → ContinuousAt f' s := fun s h1 h2 => by
    dsimp only [f']
    exact (((hnum_c.continuousAt.mul hden_cont.continuousAt).sub
      (hnum_cont.continuousAt.mul hden_c.continuousAt)).div
      (hden_cont.continuousAt.pow 2) (pow_ne_zero 2 (hden_ne s h1 h2)))
  let m : ℝ → ℝ := extC1 L f f'
  have hm : ∀ s, η / 2 < s → ContDiffAt ℝ 1 m s := fun s hs => contDiffAt_extC1 hf_d hf'_c hs
  set M₀ : ℝ := (((k : ℝ) + 2) * (1 + α) * L1) / Bden
  set M₁ : ℝ := (2 * ((k : ℝ) + 2) ^ 3 * (1 + α) ^ 3 * L1 ^ (k + 3)) / Bden ^ 2
  have hL1_pos : 0 < L1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hM₀_nn : 0 ≤ M₀ := by dsimp only [M₀]; positivity
  have hM₁_nn : 0 ≤ M₁ := by dsimp only [M₁]; positivity
  have hm0 : ∀ s, η / 2 < s → s ≤ L → |m s| ≤ M₀ := fun s h1 h2 => by
    have hms : m s = num s / den s := by simp only [m, extC1, h2, ↓reduceIte, f]
    have hdp : 0 < den s := lt_of_lt_of_le hBden_pos (hden_ge s h1 h2)
    rw [hms, abs_div, abs_of_pos hdp]
    exact div_le_div₀ (by positivity) (hnum_le s h1 h2) hBden_pos (hden_ge s h1 h2)
  have hm1 : ∀ s, η / 2 < s → s ≤ L → |deriv m s| ≤ M₁ := fun s h1 h2 => by
    have hdm : deriv m s = f' s := by
      have hd := (hasDerivAt_extC1 hf_d h1).deriv
      simpa only [h2, ↓reduceIte] using hd
    have hdp : 0 < den s := lt_of_lt_of_le hBden_pos (hden_ge s h1 h2)
    have hdsq : Bden ^ 2 ≤ den s ^ 2 := pow_le_pow_left₀ hBden_pos.le (hden_ge s h1 h2) 2
    rw [hdm]; dsimp only [f']
    rw [abs_div, abs_of_pos (sq_pos_of_pos hdp)]
    exact div_le_div₀ (by positivity) (hder_le s h1 h2) (sq_pos_of_pos hBden_pos) hdsq
  refine ⟨mulCut L η m φ, contDiff_mulCut hη hm hφ hφ_eta,
    mulCut_vanishesBoxBdry m hφ_bdry, fun x hx => ?_, ?_⟩
  · have ⟨_, hsL⟩ := x0Shift_bounds_of_mem_closedBox3 (boxSetND_subset_closedBox3 L hx)
    unfold mulCut
    split_ifs with hlt
    · simp only [m, extC1, hsL, ↓reduceIte, f]
    · rfl
  · exact norm_embH1_mulCut_le hL hη hM₀_nn hM₁_nn hm hm0 hm1 hφ hφ_eta

private lemma pd_cube_bounds (k : ℕ) {α : ℝ} (hα : 0 < α) :
    ((k + 1 : ℕ) : ℝ) ≤ 2 * ((k : ℝ) + 2) ^ 3 * (1 + α) ^ 3 ∧
    α * (1 + α) + ((k : ℝ) + 2) * (1 + α) ^ 2 ≤ 2 * ((k : ℝ) + 2) ^ 3 * (1 + α) ^ 3 ∧
    (1 + α) + ((k : ℝ) + 2) * (1 + α) ^ 2 ≤ 2 * ((k : ℝ) + 2) ^ 3 * (1 + α) ^ 3 ∧
    ((k : ℝ) + 2) * (1 + α) ^ 2 ≤ 2 * ((k : ℝ) + 2) ^ 3 * (1 + α) ^ 3 := by
  set A : ℝ := (k : ℝ) + 2
  set B : ℝ := 1 + α
  have hA1 : (1 : ℝ) ≤ A := by dsimp only [A]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hB1 : (1 : ℝ) ≤ B := by dsimp only [B]; linarith
  have hA_le : A ≤ A ^ 3 := by
    have h1 : (1 : ℝ) ≤ A ^ 2 := one_le_pow₀ hA1
    calc A = A * 1 := (mul_one _).symm
      _ ≤ A * A ^ 2 := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = A ^ 3 := by ring
  have hB_le : B ≤ B ^ 3 := by
    have h1 : (1 : ℝ) ≤ B ^ 2 := one_le_pow₀ hB1
    calc B = B * 1 := (mul_one _).symm
      _ ≤ B * B ^ 2 := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = B ^ 3 := by ring
  have hB2_le : B ^ 2 ≤ B ^ 3 := by
    calc B ^ 2 = B ^ 2 * 1 := (mul_one _).symm
      _ ≤ B ^ 2 * B := mul_le_mul_of_nonneg_left hB1 (by positivity)
      _ = B ^ 3 := by ring
  have hA3_ge1 : (1 : ℝ) ≤ A ^ 3 := one_le_pow₀ hA1
  have hB3_ge1 : (1 : ℝ) ≤ B ^ 3 := one_le_pow₀ hB1
  have hAB2 : A * B ^ 2 ≤ A ^ 3 * B ^ 3 :=
    mul_le_mul hA_le hB2_le (by positivity) (by positivity)
  have hB_AB : B ≤ A ^ 3 * B ^ 3 :=
    hB_le.trans (le_mul_of_one_le_left (by positivity) hA3_ge1)
  have hα_le_B : α ≤ B := by dsimp only [B]; linarith
  have hαB : α * B ≤ A ^ 3 * B ^ 3 :=
    (mul_le_mul_of_nonneg_right hα_le_B (by linarith : 0 ≤ B)).trans
      (by
        calc B * B = B ^ 2 := by ring
          _ ≤ B ^ 3 := hB2_le
          _ ≤ A ^ 3 * B ^ 3 := le_mul_of_one_le_left (by positivity) hA3_ge1)
  have hk1_le : ((k + 1 : ℕ) : ℝ) ≤ A ^ 3 * B ^ 3 := by
    have h1 : ((k + 1 : ℕ) : ℝ) ≤ A := by dsimp only [A]; push_cast; linarith
    exact (h1.trans hA_le).trans (le_mul_of_one_le_right (by positivity) hB3_ge1)
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma pd_detKernel_setup {L η : ℝ} (hL : 0 < L) (hη : 0 < η) (hηL : η ≤ L) (k : ℕ) :
    let s₀ := min (η / 2) 1
    let α := pdAlpha L
    let Dmin := (α * s₀) ^ 3 / 6
    let L1 := max L 1
    let Bden := s₀ ^ (k + 1) * Dmin
    Dmin ≤ 1 ∧
    (∀ s : ℝ, η / 2 < s → s ≤ L →
      Dmin ≤ detKernel (α * s) ∧ |detKernel (α * s)| ≤ (1 + α) * L1) ∧
    (∀ s : ℝ, HasDerivAt (fun t => detKernel (α * t)) (α ^ 2 * s * Real.sin (α * s)) s) ∧
    (∀ (m : ℕ) (s : ℝ), HasDerivAt (fun t => t ^ m * detKernel (α * t))
      ((m : ℝ) * s ^ (m - 1) * detKernel (α * s) +
        s ^ m * (α ^ 2 * s * Real.sin (α * s))) s) ∧
    (∀ (m : ℕ) {s : ℝ}, 0 ≤ s → s ≤ L → m ≤ k + 3 → s ^ m ≤ L1 ^ (k + 3)) ∧
    (∀ (m : ℕ), m ≤ k + 1 → ∀ s, η / 2 < s → s ≤ L → Bden ≤ s ^ m * detKernel (α * s)) ∧
    (∀ (m : ℕ), m ≤ k + 1 → ∀ s, η / 2 < s → s ≤ L →
      |(m : ℝ) * s ^ (m - 1) * detKernel (α * s) + s ^ m * (α ^ 2 * s * Real.sin (α * s))| ≤
        ((k : ℝ) + 2) * (1 + α) ^ 2 * L1 ^ (k + 2)) := by
  intro s₀ α Dmin L1 Bden
  have hα_pos : 0 < α := pdAlpha_pos hL
  have hs₀_pos : 0 < s₀ := lt_min (by positivity) zero_lt_one
  have hs₀_le1 : s₀ ≤ 1 := min_le_right _ _
  have hs₀_leη : s₀ ≤ η / 2 := min_le_left _ _
  have hL1_ge1 : (1 : ℝ) ≤ L1 := le_max_right _ _
  have hL_le_L1 : L ≤ L1 := le_max_left _ _
  have hDmin_le1 : Dmin ≤ 1 := by
    dsimp only [Dmin]
    have hαs_le : α * s₀ ≤ Real.pi / 4 := by
      calc α * s₀ ≤ (Real.pi / (2 * L)) * (η / 2) :=
            mul_le_mul_of_nonneg_left hs₀_leη hα_pos.le
        _ ≤ (Real.pi / (2 * L)) * (L / 2) :=
            mul_le_mul_of_nonneg_left (by linarith) hα_pos.le
        _ = Real.pi / 4 := by field_simp [hL.ne']; ring
    have hlt1 : α * s₀ ≤ 1 := hαs_le.trans (by linarith [Real.pi_lt_four])
    have hpow : (α * s₀) ^ 3 ≤ 1 := by
      simpa using pow_le_pow_left₀ (by positivity) hlt1 3
    linarith
  have hD_bounds : ∀ s : ℝ, η / 2 < s → s ≤ L →
      Dmin ≤ detKernel (α * s) ∧ |detKernel (α * s)| ≤ (1 + α) * L1 := fun s h1 h2 => by
    have hs_pos : 0 < s := by linarith
    have hαs_le : α * s ≤ Real.pi / 2 := by
      calc α * s ≤ (Real.pi / (2 * L)) * L := mul_le_mul_of_nonneg_left h2 hα_pos.le
        _ = Real.pi / 2 := by field_simp [hL.ne']
    have hge : Dmin ≤ detKernel (α * s) := by
      calc Dmin = (α * s₀) ^ 3 / 6 := rfl
        _ ≤ (α * s) ^ 3 / 6 := div_le_div_of_nonneg_right
            (pow_le_pow_left₀ (by positivity)
              (mul_le_mul_of_nonneg_left (hs₀_leη.trans h1.le) hα_pos.le) 3) (by norm_num)
        _ ≤ detKernel (α * s) := detKernel_ge_cube_div_six (by positivity) hαs_le
    have hle : |detKernel (α * s)| ≤ (1 + α) * L1 := by
      unfold detKernel
      refine (abs_sub _ _).trans ?_
      have hsin : |Real.sin (α * s)| ≤ 1 := Real.abs_sin_le_one _
      have hcos : |α * s * Real.cos (α * s)| ≤ α * L1 := by
        rw [abs_mul, abs_mul, abs_of_nonneg hα_pos.le, abs_of_nonneg hs_pos.le]
        exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)).trans
          (by rw [mul_one]; exact mul_le_mul_of_nonneg_left (h2.trans hL_le_L1) hα_pos.le)
      nlinarith [hL1_ge1, hα_pos.le]
    exact ⟨hge, hle⟩
  have hD_deriv : ∀ s : ℝ, HasDerivAt (fun t => detKernel (α * t))
      (α ^ 2 * s * Real.sin (α * s)) s := fun s => by
    have h1 := (hasDerivAt_detKernel (α * s)).comp s ((hasDerivAt_id s).const_mul α)
    exact (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv
      (by ring)
  have hskD_deriv : ∀ (m : ℕ) (s : ℝ),
      HasDerivAt (fun t => t ^ m * detKernel (α * t))
        ((m : ℝ) * s ^ (m - 1) * detKernel (α * s) +
          s ^ m * (α ^ 2 * s * Real.sin (α * s))) s := fun m s =>
    ((hasDerivAt_pow m s).mul (hD_deriv s)).congr_deriv (by ring)
  have hsk_le : ∀ (m : ℕ) {s : ℝ}, 0 ≤ s → s ≤ L → m ≤ k + 3 → s ^ m ≤ L1 ^ (k + 3) :=
    fun m {s} hs0 hsL hm =>
      (pow_le_pow_left₀ hs0 (hsL.trans hL_le_L1) m).trans (pow_le_pow_right₀ hL1_ge1 hm)
  have hskD_ge : ∀ (m : ℕ), m ≤ k + 1 → ∀ s, η / 2 < s → s ≤ L →
      Bden ≤ s ^ m * detKernel (α * s) := fun m hm s h1 h2 => by
    have hsm : s₀ ^ (k + 1) ≤ s ^ m :=
      (pow_le_pow_of_le_one hs₀_pos.le hs₀_le1 hm).trans
        (pow_le_pow_left₀ hs₀_pos.le (hs₀_leη.trans h1.le) m)
    exact mul_le_mul hsm (hD_bounds s h1 h2).1 (by dsimp only [Dmin]; positivity)
      (pow_nonneg (by linarith) m)
  have hskD_der_le : ∀ (m : ℕ), m ≤ k + 1 → ∀ s, η / 2 < s → s ≤ L →
      |(m : ℝ) * s ^ (m - 1) * detKernel (α * s) +
        s ^ m * (α ^ 2 * s * Real.sin (α * s))| ≤
        ((k : ℝ) + 2) * (1 + α) ^ 2 * L1 ^ (k + 2) := fun m hm s h1 h2 => by
    have hs0 : 0 ≤ s := by linarith
    have hm_le : (m : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast hm
    have hsm1 : s ^ (m - 1) ≤ L1 ^ (k + 1) :=
      (pow_le_pow_left₀ hs0 (h2.trans hL_le_L1) (m - 1)).trans
        (pow_le_pow_right₀ hL1_ge1 (by omega))
    have hsm : s ^ m ≤ L1 ^ (k + 1) :=
      (pow_le_pow_left₀ hs0 (h2.trans hL_le_L1) m).trans (pow_le_pow_right₀ hL1_ge1 hm)
    have ht1 : |(m : ℝ) * s ^ (m - 1) * detKernel (α * s)| ≤
        ((k : ℝ) + 1) * (1 + α) * L1 ^ (k + 2) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg m), abs_of_nonneg (pow_nonneg hs0 _)]
      have h := mul_le_mul (mul_le_mul hm_le hsm1 (pow_nonneg hs0 _) (by positivity))
        (hD_bounds s h1 h2).2 (abs_nonneg _) (by positivity)
      calc (m : ℝ) * s ^ (m - 1) * |detKernel (α * s)|
          ≤ ((k : ℝ) + 1) * L1 ^ (k + 1) * ((1 + α) * L1) := h
        _ = ((k : ℝ) + 1) * (1 + α) * L1 ^ (k + 2) := by rw [pow_succ]; ring
    have ht2 : |s ^ m * (α ^ 2 * s * Real.sin (α * s))| ≤ α ^ 2 * L1 ^ (k + 2) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hs0 _),
        abs_of_nonneg (sq_nonneg α), abs_of_nonneg hs0]
      have h1a : s ^ m * (α ^ 2 * s * |Real.sin (α * s)|) ≤ L1 ^ (k + 1) * (α ^ 2 * L1 * 1) :=
        mul_le_mul hsm (mul_le_mul (mul_le_mul_of_nonneg_left (h2.trans hL_le_L1) (sq_nonneg α))
          (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)) (by positivity) (by positivity)
      calc _ ≤ L1 ^ (k + 1) * (α ^ 2 * L1 * 1) := h1a
        _ = α ^ 2 * L1 ^ (k + 2) := by rw [pow_succ]; ring
    refine (abs_add_le _ _).trans ?_
    have hcoeff : ((k : ℝ) + 1) * (1 + α) + α ^ 2 ≤ ((k : ℝ) + 2) * (1 + α) ^ 2 := by
      have hdiff : ((k : ℝ) + 2) * (1 + α) ^ 2 - (((k : ℝ) + 1) * (1 + α) + α ^ 2) =
          1 + 3 * α + (k : ℝ) * α + (k : ℝ) * α ^ 2 + α ^ 2 := by ring
      have hpos : 0 ≤ 1 + 3 * α + (k : ℝ) * α + (k : ℝ) * α ^ 2 + α ^ 2 := by positivity
      linarith
    have hmul := mul_le_mul_of_nonneg_right hcoeff (pow_nonneg (by positivity : 0 ≤ L1) (k + 2))
    linarith
  exact ⟨hDmin_le1, hD_bounds, hD_deriv, hskD_deriv, hsk_le, hskD_ge, hskD_der_le⟩

private lemma pd_mulCut_tang_v0_exists {L η : ℝ} (hL : 0 < L) (hη : 0 < η) (hηL : η ≤ L)
    (k : ℕ) {φ : R3 → ℝ} (hφ : ContDiff ℝ 1 φ) (hφ_bdry : VanishesBoxBdryR L φ)
    (hφ_eta : ∀ x : R3, x 0 ≤ -L / 2 + η → φ x = 0) :
    let α := pdAlpha L
    (∃ ψT : R3 → ℝ, ∃ hψT : ContDiff ℝ 1 ψT, VanishesBoxBdryR L ψT ∧
      (∀ x ∈ boxSetND b3 L, ψT x =
        if η / 2 < x0Shift L x then (1 : ℝ) / x0Shift L x ^ (k + 1) * φ x else 0) ∧
      ‖embH1 L hL ψT hψT‖ ≤ pdMulNorm L η k * ‖embH1 L hL φ hφ‖) ∧
    (∃ ψ0A : R3 → ℝ, ∃ hψ0A : ContDiff ℝ 1 ψ0A, VanishesBoxBdryR L ψ0A ∧
      (∀ x ∈ boxSetND b3 L, ψ0A x =
        if η / 2 < x0Shift L x then
          Real.sin (α * x0Shift L x) / (x0Shift L x ^ k * detKernel (α * x0Shift L x)) * φ x
        else 0) ∧
      ‖embH1 L hL ψ0A hψ0A‖ ≤ pdMulNorm L η k * ‖embH1 L hL φ hφ‖) ∧
    (∃ ψ0C : R3 → ℝ, ∃ hψ0C : ContDiff ℝ 1 ψ0C, VanishesBoxBdryR L ψ0C ∧
      (∀ x ∈ boxSetND b3 L, ψ0C x =
        if η / 2 < x0Shift L x then
          (-x0Shift L x) / (x0Shift L x ^ k * detKernel (α * x0Shift L x)) * φ x
        else 0) ∧
      ‖embH1 L hL ψ0C hψ0C‖ ≤ pdMulNorm L η k * ‖embH1 L hL φ hφ‖) := by
  intro α
  set s₀ := min (η / 2) 1
  set L1 := max L 1
  have hα_pos : 0 < α := pdAlpha_pos hL
  have hs₀_pos : 0 < s₀ := lt_min (by positivity) zero_lt_one
  have hs₀_leη : s₀ ≤ η / 2 := min_le_left _ _
  have hL1_ge1 : (1 : ℝ) ≤ L1 := le_max_right _ _
  have hL_le_L1 : L ≤ L1 := le_max_left _ _
  have ⟨hDmin_le1, hD_bounds, hD_deriv, hskD_deriv, hsk_le, hskD_ge, hskD_der_le⟩ :=
    pd_detKernel_setup hL hη hηL k
  have ⟨hcb1, hcb2, hcb3, _⟩ := pd_cube_bounds k hα_pos
  have hden'_c : Continuous (fun s : ℝ => (k : ℝ) * s ^ (k - 1) * detKernel (α * s) +
      s ^ k * (α ^ 2 * s * Real.sin (α * s))) :=
    (((continuous_const.mul (continuous_pow (k - 1))).mul
      (continuous_iff_continuousAt.mpr fun s => (hD_deriv s).continuousAt)).add
      ((continuous_pow k).mul ((continuous_const.mul continuous_id).mul
        (Real.continuous_sin.comp (continuous_const.mul continuous_id)))))
  refine ⟨?_, ?_, ?_⟩
  · exact pd_quot_mulCut_exists hL hη k
      (num := fun _ => (1 : ℝ)) (den := fun s => s ^ (k + 1))
      (num' := fun _ => 0) (den' := fun s => ((k + 1 : ℕ) : ℝ) * s ^ k)
      (fun s => hasDerivAt_const s (1 : ℝ))
      (fun s => by simpa [Nat.add_sub_cancel] using hasDerivAt_pow (k + 1) s)
      continuous_const (continuous_const.mul (continuous_pow k))
      (fun s h1 _ => by
        have hsm : s₀ ^ (k + 1) ≤ s ^ (k + 1) :=
          pow_le_pow_left₀ hs₀_pos.le (hs₀_leη.trans h1.le) (k + 1)
        have h1a : s₀ ^ (k + 1) * ((α * s₀) ^ 3 / 6) ≤ s₀ ^ (k + 1) :=
          (mul_le_mul_of_nonneg_left hDmin_le1 (pow_nonneg hs₀_pos.le _)).trans_eq (mul_one _)
        exact h1a.trans hsm)
      (fun _ _ _ => by
        rw [abs_one]
        exact one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by linarith))
          hL1_ge1)
      (fun s h1 h2 => by
        have hs0 : 0 ≤ s := by linarith
        rw [zero_mul, zero_sub, abs_neg, one_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
          abs_of_nonneg (pow_nonneg hs0 _)]
        exact mul_le_mul hcb1 (hsk_le k hs0 h2 (by omega)) (pow_nonneg hs0 _) (by positivity))
      hφ hφ_bdry hφ_eta
  · exact pd_quot_mulCut_exists hL hη k
      (num := fun s => Real.sin (α * s)) (den := fun s => s ^ k * detKernel (α * s))
      (num' := fun s => α * Real.cos (α * s))
      (den' := fun s => (k : ℝ) * s ^ (k - 1) * detKernel (α * s) +
        s ^ k * (α ^ 2 * s * Real.sin (α * s)))
      (fun s => by
        have h := (Real.hasDerivAt_sin (α * s)).comp s ((hasDerivAt_id s).const_mul α)
        exact (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv
          (by ring))
      (hskD_deriv k)
      (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
      hden'_c (hskD_ge k (by omega))
      (fun s _ _ => (Real.abs_sin_le_one _).trans (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by linarith))
        hL1_ge1))
      (fun s h1 h2 => by
        have hs0 : 0 ≤ s := by linarith
        refine (abs_sub _ _).trans ?_
        have ht1 : |α * Real.cos (α * s) * (s ^ k * detKernel (α * s))| ≤
            α * (1 + α) * L1 ^ (k + 1) := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hα_pos.le, abs_of_nonneg (pow_nonneg hs0 _)]
          have hc : α * |Real.cos (α * s)| ≤ α :=
            (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) hα_pos.le).trans_eq (mul_one _)
          have hsk : s ^ k ≤ L1 ^ k := pow_le_pow_left₀ hs0 (h2.trans hL_le_L1) k
          have hd : s ^ k * |detKernel (α * s)| ≤ L1 ^ (k + 1) * (1 + α) := by
            calc s ^ k * |detKernel (α * s)| ≤ L1 ^ k * ((1 + α) * L1) :=
                  mul_le_mul hsk (hD_bounds s h1 h2).2 (abs_nonneg _) (by positivity)
              _ = L1 ^ (k + 1) * (1 + α) := by rw [pow_succ]; ring
          calc (α * |Real.cos (α * s)|) * (s ^ k * |detKernel (α * s)|)
              ≤ α * (L1 ^ (k + 1) * (1 + α)) := mul_le_mul hc hd (by positivity) hα_pos.le
            _ = α * (1 + α) * L1 ^ (k + 1) := by ring
        have ht2 : |Real.sin (α * s) * ((k : ℝ) * s ^ (k - 1) * detKernel (α * s) +
            s ^ k * (α ^ 2 * s * Real.sin (α * s)))| ≤
            ((k : ℝ) + 2) * (1 + α) ^ 2 * L1 ^ (k + 2) := by
          rw [abs_mul]
          exact (mul_le_mul (Real.abs_sin_le_one _) (hskD_der_le k (by omega) s h1 h2)
            (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
        have hL1p1 : L1 ^ (k + 1) ≤ L1 ^ (k + 3) := pow_le_pow_right₀ hL1_ge1 (by omega)
        have hL1p2 : L1 ^ (k + 2) ≤ L1 ^ (k + 3) := pow_le_pow_right₀ hL1_ge1 (by omega)
        have h1b := mul_le_mul_of_nonneg_left hL1p1 (by positivity : 0 ≤ α * (1 + α))
        have h2b := mul_le_mul_of_nonneg_left hL1p2
          (by positivity : 0 ≤ ((k : ℝ) + 2) * (1 + α) ^ 2)
        have h3b := mul_le_mul_of_nonneg_right hcb2 (pow_nonneg (by positivity : 0 ≤ L1) (k + 3))
        linarith)
      hφ hφ_bdry hφ_eta
  · exact pd_quot_mulCut_exists hL hη k
      (num := fun s => -s) (den := fun s => s ^ k * detKernel (α * s))
      (num' := fun _ => (-1 : ℝ))
      (den' := fun s => (k : ℝ) * s ^ (k - 1) * detKernel (α * s) +
        s ^ k * (α ^ 2 * s * Real.sin (α * s)))
      (fun s => (hasDerivAt_id s).neg) (hskD_deriv k) continuous_const hden'_c
      (hskD_ge k (by omega))
      (fun s h1 h2 => by
        rw [abs_neg, abs_of_nonneg (by linarith)]
        exact (h2.trans hL_le_L1).trans (le_mul_of_one_le_left (by positivity)
          (one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α := ℝ) k])
            (by linarith))))
      (fun s h1 h2 => by
        have hs0 : 0 ≤ s := by linarith
        refine (abs_sub _ _).trans ?_
        have ht1 : |(-1 : ℝ) * (s ^ k * detKernel (α * s))| ≤ (1 + α) * L1 ^ (k + 1) := by
          rw [abs_mul, abs_neg, abs_one, one_mul, abs_mul, abs_of_nonneg (pow_nonneg hs0 _)]
          have hsk : s ^ k ≤ L1 ^ k := pow_le_pow_left₀ hs0 (h2.trans hL_le_L1) k
          calc s ^ k * |detKernel (α * s)| ≤ L1 ^ k * ((1 + α) * L1) :=
                mul_le_mul hsk (hD_bounds s h1 h2).2 (abs_nonneg _) (by positivity)
            _ = (1 + α) * L1 ^ (k + 1) := by rw [pow_succ]; ring
        have ht2 : |-s * ((k : ℝ) * s ^ (k - 1) * detKernel (α * s) +
            s ^ k * (α ^ 2 * s * Real.sin (α * s)))| ≤
            ((k : ℝ) + 2) * (1 + α) ^ 2 * L1 ^ (k + 3) := by
          rw [abs_mul, abs_neg, abs_of_nonneg hs0]
          calc s * |(k : ℝ) * s ^ (k - 1) * detKernel (α * s) +
                s ^ k * (α ^ 2 * s * Real.sin (α * s))|
              ≤ L1 * (((k : ℝ) + 2) * (1 + α) ^ 2 * L1 ^ (k + 2)) :=
                mul_le_mul (h2.trans hL_le_L1) (hskD_der_le k (by omega) s h1 h2)
                  (abs_nonneg _) (by positivity)
            _ = ((k : ℝ) + 2) * (1 + α) ^ 2 * L1 ^ (k + 3) := by rw [pow_succ]; ring
        have hL1p1 : L1 ^ (k + 1) ≤ L1 ^ (k + 3) := pow_le_pow_right₀ hL1_ge1 (by omega)
        have h1b := mul_le_mul_of_nonneg_left hL1p1 (by positivity : 0 ≤ 1 + α)
        have h3b := mul_le_mul_of_nonneg_right hcb3 (pow_nonneg (by positivity : 0 ≤ L1) (k + 3))
        linarith)
      hφ hφ_bdry hφ_eta

private lemma pd_mulCut_q_exists {L η : ℝ} (hL : 0 < L) (hη : 0 < η) (hηL : η ≤ L)
    (k : ℕ) {φ : R3 → ℝ} (hφ : ContDiff ℝ 1 φ) (hφ_bdry : VanishesBoxBdryR L φ)
    (hφ_eta : ∀ x : R3, x 0 ≤ -L / 2 + η → φ x = 0) :
    let α := pdAlpha L
    (∃ ψQC : R3 → ℝ, ∃ hψQC : ContDiff ℝ 1 ψQC, VanishesBoxBdryR L ψQC ∧
      (∀ x ∈ boxSetND b3 L, ψQC x =
        if η / 2 < x0Shift L x then
          (1 : ℝ) / (x0Shift L x ^ k * detKernel (α * x0Shift L x)) * φ x
        else 0) ∧
      ‖embH1 L hL ψQC hψQC‖ ≤ pdMulNorm L η k * ‖embH1 L hL φ hφ‖) ∧
    (∃ ψQA : R3 → ℝ, ∃ hψQA : ContDiff ℝ 1 ψQA, VanishesBoxBdryR L ψQA ∧
      (∀ x ∈ boxSetND b3 L, ψQA x =
        if η / 2 < x0Shift L x then
          (-((k : ℝ) * Real.sin (α * x0Shift L x) +
            α * x0Shift L x * Real.cos (α * x0Shift L x))) /
          (((k : ℝ) + 1) * (x0Shift L x ^ (k + 1) * detKernel (α * x0Shift L x))) * φ x
        else 0) ∧
      ‖embH1 L hL ψQA hψQA‖ ≤ pdMulNorm L η k * ‖embH1 L hL φ hφ‖) := by
  intro α
  set s₀ := min (η / 2) 1
  set Dmin := (α * s₀) ^ 3 / 6
  set L1 := max L 1
  set Bden := s₀ ^ (k + 1) * Dmin
  have hα_pos : 0 < α := pdAlpha_pos hL
  have hs₀_pos : 0 < s₀ := lt_min (by positivity) zero_lt_one
  have hL1_ge1 : (1 : ℝ) ≤ L1 := le_max_right _ _
  have hL_le_L1 : L ≤ L1 := le_max_left _ _
  have ⟨_, hD_bounds, hD_deriv, hskD_deriv, _, hskD_ge, hskD_der_le⟩ :=
    pd_detKernel_setup hL hη hηL k
  have ⟨_, _, _, hcb4⟩ := pd_cube_bounds k hα_pos
  have hnum_bd_fn : ∀ s, η / 2 < s → s ≤ L →
      |(k : ℝ) * Real.sin (α * s) + α * s * Real.cos (α * s)| ≤
        ((k : ℝ) + 2) * (1 + α) * L1 := fun s h1 h2 => by
    have hs0 : 0 ≤ s := by linarith
    refine (abs_add_le _ _).trans ?_
    have ht1 : |(k : ℝ) * Real.sin (α * s)| ≤ (k : ℝ) := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
      exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (Nat.cast_nonneg k)).trans_eq
        (mul_one _)
    have ht2 : |α * s * Real.cos (α * s)| ≤ α * L1 := by
      rw [abs_mul, abs_mul, abs_of_nonneg hα_pos.le, abs_of_nonneg hs0]
      exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)).trans
        (by rw [mul_one]; exact mul_le_mul_of_nonneg_left (h2.trans hL_le_L1) hα_pos.le)
    have hdiff : ((k : ℝ) + 2) * (1 + α) * L1 - ((k : ℝ) * L1 + α * L1) =
        (2 + (k : ℝ) * α + α) * L1 := by ring
    have hpos : 0 ≤ (2 + (k : ℝ) * α + α) * L1 := by positivity
    have hk_le : (k : ℝ) ≤ (k : ℝ) * L1 := le_mul_of_one_le_right (Nat.cast_nonneg k) hL1_ge1
    linarith
  refine ⟨?_, ?_⟩
  · exact pd_quot_mulCut_exists hL hη k
      (num := fun _ => (1 : ℝ)) (den := fun s => s ^ k * detKernel (α * s))
      (num' := fun _ => 0)
      (den' := fun s => (k : ℝ) * s ^ (k - 1) * detKernel (α * s) +
        s ^ k * (α ^ 2 * s * Real.sin (α * s)))
      (fun s => hasDerivAt_const s (1 : ℝ)) (hskD_deriv k) continuous_const
      (((continuous_const.mul (continuous_pow (k - 1))).mul
        (continuous_iff_continuousAt.mpr fun s => (hD_deriv s).continuousAt)).add
        ((continuous_pow k).mul ((continuous_const.mul continuous_id).mul
          (Real.continuous_sin.comp (continuous_const.mul continuous_id)))))
      (hskD_ge k (by omega))
      (fun _ _ _ => by
        rw [abs_one]
        exact one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by linarith))
          hL1_ge1)
      (fun s h1 h2 => by
        rw [zero_mul, zero_sub, abs_neg, one_mul]
        refine (hskD_der_le k (by omega) s h1 h2).trans ?_
        have hL1p2 : L1 ^ (k + 2) ≤ L1 ^ (k + 3) := pow_le_pow_right₀ hL1_ge1 (by omega)
        exact mul_le_mul hcb4 hL1p2 (pow_nonneg (by positivity : 0 ≤ L1) _) (by positivity))
      hφ hφ_bdry hφ_eta
  · exact pd_quot_mulCut_exists hL hη k
      (num := fun s => -((k : ℝ) * Real.sin (α * s) + α * s * Real.cos (α * s)))
      (den := fun s => ((k : ℝ) + 1) * (s ^ (k + 1) * detKernel (α * s)))
      (num' := fun s => -(((k : ℝ) + 1) * α * Real.cos (α * s) - α ^ 2 * s * Real.sin (α * s)))
      (den' := fun s => ((k : ℝ) + 1) *
        (((k + 1 : ℕ) : ℝ) * s ^ k * detKernel (α * s) +
          s ^ (k + 1) * (α ^ 2 * s * Real.sin (α * s))))
      (fun s => by
        have h1 : HasDerivAt (fun t => (k : ℝ) * Real.sin (α * t))
            ((k : ℝ) * (α * Real.cos (α * s))) s := by
          have h := ((Real.hasDerivAt_sin (α * s)).comp s ((hasDerivAt_id s).const_mul α)).const_mul
            (k : ℝ)
          exact (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv
            (by ring)
        have h2 : HasDerivAt (fun t => α * t * Real.cos (α * t))
            (α * Real.cos (α * s) - α ^ 2 * s * Real.sin (α * s)) s := by
          have hc : HasDerivAt (fun t => Real.cos (α * t)) (-α * Real.sin (α * s)) s := by
            have h := (Real.hasDerivAt_cos (α * s)).comp s ((hasDerivAt_id s).const_mul α)
            exact (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv
              (by ring)
          have hl : HasDerivAt (fun t => α * t) α s := by
            simpa using (hasDerivAt_id s).const_mul α
          exact (hl.mul hc).congr_deriv (by ring)
        exact ((h1.add h2).neg).congr_deriv (by ring))
      (fun s => by
        have h := (hskD_deriv (k + 1) s).const_mul ((k : ℝ) + 1)
        simpa [Nat.add_sub_cancel] using h)
      ((((continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).sub
        ((continuous_const.mul continuous_id).mul
          (Real.continuous_sin.comp (continuous_const.mul continuous_id))))).neg)
      (continuous_const.mul
        (((continuous_const.mul (continuous_pow k)).mul
          (continuous_iff_continuousAt.mpr fun s => (hD_deriv s).continuousAt)).add
          ((continuous_pow (k + 1)).mul ((continuous_const.mul continuous_id).mul
            (Real.continuous_sin.comp (continuous_const.mul continuous_id))))))
      (fun s h1 h2 => (hskD_ge (k + 1) le_rfl s h1 h2).trans
        (le_mul_of_one_le_left (by
          have hge := hskD_ge (k + 1) le_rfl s h1 h2
          have hpos : 0 < s₀ ^ (k + 1) * ((α * s₀) ^ 3 / 6) := by positivity
          exact hpos.le.trans hge)
          (by linarith [Nat.cast_nonneg (α := ℝ) k])))
      (fun s h1 h2 => by rw [abs_neg]; exact hnum_bd_fn s h1 h2)
      (fun s h1 h2 => by
        have hs0 : 0 ≤ s := by linarith
        have hnum_bd := hnum_bd_fn s h1 h2
        have hnum'_bd : |(((k : ℝ) + 1) * α * Real.cos (α * s) -
            α ^ 2 * s * Real.sin (α * s))| ≤ ((k : ℝ) + 2) * (1 + α) ^ 2 * L1 := by
          refine (abs_sub _ _).trans ?_
          have ht1 : |((k : ℝ) + 1) * α * Real.cos (α * s)| ≤ ((k : ℝ) + 1) * α := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (k : ℝ) + 1),
              abs_of_nonneg hα_pos.le]
            exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)).trans_eq
              (mul_one _)
          have ht2 : |α ^ 2 * s * Real.sin (α * s)| ≤ α ^ 2 * L1 := by
            rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg α), abs_of_nonneg hs0]
            exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity)).trans
              (by rw [mul_one]; exact mul_le_mul_of_nonneg_left (h2.trans hL_le_L1) (sq_nonneg α))
          have h1L : ((k : ℝ) + 1) * α ≤ ((k : ℝ) + 1) * α * L1 :=
            le_mul_of_one_le_right (by positivity) hL1_ge1
          have hdiff : ((k : ℝ) + 2) * (1 + α) ^ 2 * L1 -
              (((k : ℝ) + 1) * α * L1 + α ^ 2 * L1) =
              ((k : ℝ) + 2 + (k : ℝ) * α + 3 * α + (k : ℝ) * α ^ 2 + α ^ 2) * L1 := by ring
          have hpos : 0 ≤ ((k : ℝ) + 2 + (k : ℝ) * α + 3 * α + (k : ℝ) * α ^ 2 + α ^ 2) * L1 := by
            positivity
          linarith
        have hden_bd : |((k : ℝ) + 1) * (s ^ (k + 1) * detKernel (α * s))| ≤
            ((k : ℝ) + 2) * (1 + α) * L1 ^ (k + 2) := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (k : ℝ) + 1),
            abs_of_nonneg (pow_nonneg hs0 _)]
          have hsk1 : s ^ (k + 1) ≤ L1 ^ (k + 1) := pow_le_pow_left₀ hs0 (h2.trans hL_le_L1) (k + 1)
          calc ((k : ℝ) + 1) * (s ^ (k + 1) * |detKernel (α * s)|)
              ≤ ((k : ℝ) + 2) * (L1 ^ (k + 1) * ((1 + α) * L1)) :=
                mul_le_mul (by linarith) (mul_le_mul hsk1 (hD_bounds s h1 h2).2
                  (abs_nonneg _) (by positivity)) (by positivity) (by positivity)
            _ = ((k : ℝ) + 2) * (1 + α) * L1 ^ (k + 2) := by rw [pow_succ]; ring
        have hden'_bd : |((k : ℝ) + 1) * (((k + 1 : ℕ) : ℝ) * s ^ k * detKernel (α * s) +
            s ^ (k + 1) * (α ^ 2 * s * Real.sin (α * s)))| ≤
            ((k : ℝ) + 2) ^ 2 * (1 + α) ^ 2 * L1 ^ (k + 2) := by
          rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (k : ℝ) + 1)]
          have hd := hskD_der_le (k + 1) le_rfl s h1 h2
          rw [Nat.add_sub_cancel] at hd
          calc ((k : ℝ) + 1) * |((k + 1 : ℕ) : ℝ) * s ^ k * detKernel (α * s) +
                s ^ (k + 1) * (α ^ 2 * s * Real.sin (α * s))|
              ≤ ((k : ℝ) + 2) * (((k : ℝ) + 2) * (1 + α) ^ 2 * L1 ^ (k + 2)) :=
                mul_le_mul (by linarith) hd (abs_nonneg _) (by positivity)
            _ = ((k : ℝ) + 2) ^ 2 * (1 + α) ^ 2 * L1 ^ (k + 2) := by ring
        refine (abs_sub _ _).trans ?_
        rw [neg_mul, abs_neg, neg_mul, abs_neg]
        have ht1 : |((k : ℝ) + 1) * α * Real.cos (α * s) - α ^ 2 * s * Real.sin (α * s)| *
            |((k : ℝ) + 1) * (s ^ (k + 1) * detKernel (α * s))| ≤
            ((k : ℝ) + 2) ^ 2 * (1 + α) ^ 3 * L1 ^ (k + 3) := by
          calc _ ≤ (((k : ℝ) + 2) * (1 + α) ^ 2 * L1) *
                (((k : ℝ) + 2) * (1 + α) * L1 ^ (k + 2)) :=
                mul_le_mul hnum'_bd hden_bd (abs_nonneg _) (by positivity)
            _ = ((k : ℝ) + 2) ^ 2 * (1 + α) ^ 3 * L1 ^ (k + 3) := by rw [pow_succ]; ring
        have ht2 : |(k : ℝ) * Real.sin (α * s) + α * s * Real.cos (α * s)| *
            |((k : ℝ) + 1) * (((k + 1 : ℕ) : ℝ) * s ^ k * detKernel (α * s) +
              s ^ (k + 1) * (α ^ 2 * s * Real.sin (α * s)))| ≤
            ((k : ℝ) + 2) ^ 3 * (1 + α) ^ 3 * L1 ^ (k + 3) := by
          calc _ ≤ (((k : ℝ) + 2) * (1 + α) * L1) *
                (((k : ℝ) + 2) ^ 2 * (1 + α) ^ 2 * L1 ^ (k + 2)) :=
                mul_le_mul hnum_bd hden'_bd (abs_nonneg _) (by positivity)
            _ = ((k : ℝ) + 2) ^ 3 * (1 + α) ^ 3 * L1 ^ (k + 3) := by rw [pow_succ]; ring
        have hk2_ge1 : (1 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        have ht1' : ((k : ℝ) + 2) ^ 2 * (1 + α) ^ 3 * L1 ^ (k + 3) ≤
            ((k : ℝ) + 2) ^ 3 * (1 + α) ^ 3 * L1 ^ (k + 3) := by
          have hsq : ((k : ℝ) + 2) ^ 2 ≤ ((k : ℝ) + 2) ^ 3 := by
            rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) hk2_ge1
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsq (by positivity))
            (by positivity)
        have h1 : |(((k : ℝ) + 1) * α * Real.cos (α * s) - α ^ 2 * s * Real.sin (α * s)) *
            (((k : ℝ) + 1) * (s ^ (k + 1) * detKernel (α * s)))| ≤
            ((k : ℝ) + 2) ^ 3 * (1 + α) ^ 3 * L1 ^ (k + 3) := by
          rw [abs_mul]; exact ht1.trans ht1'
        have h2 : |((k : ℝ) * Real.sin (α * s) + α * s * Real.cos (α * s)) *
            (((k : ℝ) + 1) * (((k + 1 : ℕ) : ℝ) * s ^ k * detKernel (α * s) +
              s ^ (k + 1) * (α ^ 2 * s * Real.sin (α * s))))| ≤
            ((k : ℝ) + 2) ^ 3 * (1 + α) ^ 3 * L1 ^ (k + 3) := by
          rw [abs_mul]; exact ht2
        exact (add_le_add h1 h2).trans_eq (by dsimp only [α, L1]; ring))
      hφ hφ_bdry hφ_eta

/-- **HEADLINE THEOREM 1 — Sharp Single-Logarithmic `O((log(1/δ))⁻¹)` Local Partial-Data
(`Γ × Γ`) Interior `H⁻¹(Q_L)` Stability for 3D Nonlinear Magnetic / Convection-Reaction
Schrödinger Calderón:**
From partial-data weak DtN measurements on `Γ × Γ` **missing the entire face `x 0 = -L / 2`**,
with **ZERO `C¹`**, **ZERO `div A_k = 0`**, **ZERO boundary-vanishing**, **ZERO gauge
ambiguity**, **ZERO CGOs**, and **ZERO Runge**, recovers explicit sharp single-logarithmic
`O((log(1/δ))⁻¹)` interior `H⁻¹` stability on EVERY slab `x 0 ≥ -L / 2 + η` (`0 < η ≤ L`)
simultaneously for ALL 3 Cartesian components `(A_k - B_k)_j` (`j : Fin 3`) AND
`q_{k+1} - p_{k+1}`, valid for ALL `0 < δ ≤ 1 / 3`! -/
theorem partialData_nonlinear_convection_schrodinger_interior_log_Hminus1_stability_3D
    {L η M_A M_q δ : ℝ} (hL : 0 < L) (hη : 0 < η) (hηL : η ≤ L)
    (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q) (hδ : 0 < δ) (hδ3 : δ ≤ 1 / 3)
    (N : ℕ) {k : ℕ} (hk : k ∈ Finset.Icc 1 N)
    {A B_vec : ℕ → R3 → R3}
    (hA_c : ∀ j ∈ Finset.Icc 1 N, Continuous (A j))
    (hA_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖A j x‖ ≤ M_A)
    (hB_c : ∀ j ∈ Finset.Icc 1 N, Continuous (B_vec j))
    (hB_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖B_vec j x‖ ≤ M_A)
    {q p : ℕ → R3 → ℝ}
    (hq_c : ∀ j ∈ Finset.Icc 1 N, Continuous (q (j + 1)))
    (hq_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q (j + 1) x| ≤ M_q)
    (hp_c : ∀ j ∈ Finset.Icc 1 N, Continuous (p (j + 1)))
    (hp_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |p (j + 1) x| ≤ M_q)
    (heqA : ∀ j, 1 ≤ j → j < k → ∀ x ∈ closedBox3 L, A j x = B_vec j x)
    (heqq : ∀ j, 1 ≤ j → j < k → ∀ x ∈ closedBox3 L, q (j + 1) x = p (j + 1) x)
    (hDtN : ∀ (g : R3 → ℝ) (hg : ContDiff ℝ 2 g)
      (_hv_g : VanishesInaccFace L g)
      (hsm : harmLiftC1Norm hL g hg ≤ convSchrodRadius L M_A M_q N)
      (h : R3 → ℝ) (hh : ContDiff ℝ 2 h) (_hv_h : VanishesInaccFace L h),
      |weakConvSchrodDtN hL hMA hMq N hA_c hA_b hq_c hq_b hg hsm
          (embH1 L hL h (hh.of_le (by norm_num))) -
        weakConvSchrodDtN hL hMA hMq N hB_c hB_b hp_c hp_b hg hsm
          (embH1 L hL h (hh.of_le (by norm_num)))| ≤
        δ * ‖embH1 L hL h (hh.of_le (by norm_num))‖)
    {φ : R3 → ℝ} (hφ : ContDiff ℝ 1 φ) (hφ_bdry : VanishesBoxBdryR L φ)
    (hφ_eta : ∀ x : R3, x 0 ≤ -L / 2 + η → φ x = 0) :
    (∀ j : Fin 3,
      |∫ x in boxSetND b3 L, (A k x j - B_vec k x j) * φ x| ≤
        pdConvInteriorLogStabConst L η M_A M_q N k *
          (Real.log (1 / δ))⁻¹ * ‖embH1 L hL φ hφ‖) ∧
    |∫ x in boxSetND b3 L, (q (k + 1) x - p (k + 1) x) * φ x| ≤
      pdConvInteriorLogStabConst L η M_A M_q N k *
        (Real.log (1 / δ))⁻¹ * ‖embH1 L hL φ hφ‖ := by
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  set α := pdAlpha L
  have hα_pos : 0 < α := pdAlpha_pos hL
  have hW_stab := fun {ψ : R3 → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψ_b : VanishesBoxBdryR L ψ) =>
    pdConvSchrod_weighted_log_Hminus1_stability_3D hL hMA hMq hδ hδ3 N hk
      hA_c hA_b hB_c hB_b hq_c hq_b hp_c hp_b heqA heqq hDtN hψ hψ_b
  have hlog_nn : 0 ≤ (Real.log (1 / δ))⁻¹ := by
    have h3 : 3 ≤ 1 / δ := by rw [le_div_iff₀ hδ]; linarith
    exact inv_nonneg.mpr (Real.log_pos (by linarith)).le
  have hWconst_nn : 0 ≤ pdConvWeightedLogConst L M_A M_q N k :=
    (pdConvWeightedLogConst_pos hL hMA hMq N k).le
  have hpm_nn : 0 ≤ pdMulNorm L η k := (pdMulNorm_pos hL hη k).le
  have ⟨⟨ψT, hψT, hψT_b, hψT_eq, hψT_norm⟩,
        ⟨ψ0A, hψ0A, hψ0A_b, hψ0A_eq, hψ0A_norm⟩,
        ⟨ψ0C, hψ0C, hψ0C_b, hψ0C_eq, hψ0C_norm⟩⟩ :=
    pd_mulCut_tang_v0_exists hL hη hηL k hφ hφ_bdry hφ_eta
  have ⟨⟨ψQC, hψQC, hψQC_b, hψQC_eq, hψQC_norm⟩,
        ⟨ψQA, hψQA, hψQA_b, hψQA_eq, hψQA_norm⟩⟩ :=
    pd_mulCut_q_exists hL hη hηL k hφ hφ_bdry hφ_eta
  have ⟨_, hD_bounds, _, _, _, _, _⟩ := pd_detKernel_setup hL hη hηL k
  set s₀ := min (η / 2) 1
  set Dmin := (α * s₀) ^ 3 / 6
  have hs₀_pos : 0 < s₀ := lt_min (by positivity) zero_lt_one
  -- Now assemble all 4 components `(V_0, V_1, V_2)` and `Q` via dual pairing identities:
  have h1_le_2 : pdMulNorm L η k ≤ 2 * pdMulNorm L η k := by linarith
  have hV1 : |∫ x in boxSetND b3 L, (A k x 1 - B_vec k x 1) * φ x| ≤
      pdConvInteriorLogStabConst L η M_A M_q N k *
        (Real.log (1 / δ))⁻¹ * ‖embH1 L hL φ hφ‖ := by
    have heq : ∫ x in boxSetND b3 L, (A k x 1 - B_vec k x 1) * φ x =
        ∫ x in boxSetND b3 L, (x0Shift L x ^ (k + 1) * (A k x - B_vec k x) 1) * ψT x := by
      refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x hx => ?_
      rw [hψT_eq x hx]
      by_cases hlt : η / 2 < x0Shift L x
      · simp only [hlt, ↓reduceIte, PiLp.sub_apply]
        have hs_ne : x0Shift L x ^ (k + 1) ≠ 0 := pow_ne_zero _ (by linarith)
        field_simp [hs_ne]
      · simp only [hlt, ↓reduceIte, mul_zero]
        have hx0 : x 0 ≤ -L / 2 + η := by
          have : ¬ η / 2 < x 0 + L / 2 := hlt
          linarith
        rw [hφ_eta x hx0, mul_zero]
    rw [heq]
    refine (hW_stab hψT hψT_b).1.trans ?_
    unfold pdConvInteriorLogStabConst
    calc pdConvWeightedLogConst L M_A M_q N k * (Real.log (1 / δ))⁻¹ * ‖embH1 L hL ψT hψT‖
        ≤ pdConvWeightedLogConst L M_A M_q N k * (Real.log (1 / δ))⁻¹ *
            (pdMulNorm L η k * ‖embH1 L hL φ hφ‖) :=
          mul_le_mul_of_nonneg_left hψT_norm (by positivity)
      _ ≤ 2 * pdMulNorm L η k * pdConvWeightedLogConst L M_A M_q N k *
            (Real.log (1 / δ))⁻¹ * ‖embH1 L hL φ hφ‖ := by
          have hnn : 0 ≤ pdConvWeightedLogConst L M_A M_q N k * (Real.log (1 / δ))⁻¹ *
              ‖embH1 L hL φ hφ‖ := mul_nonneg (by positivity) (norm_nonneg _)
          nlinarith
  have hV2 : |∫ x in boxSetND b3 L, (A k x 2 - B_vec k x 2) * φ x| ≤
      pdConvInteriorLogStabConst L η M_A M_q N k *
        (Real.log (1 / δ))⁻¹ * ‖embH1 L hL φ hφ‖ := by
    have heq : ∫ x in boxSetND b3 L, (A k x 2 - B_vec k x 2) * φ x =
        ∫ x in boxSetND b3 L, (x0Shift L x ^ (k + 1) * (A k x - B_vec k x) 2) * ψT x := by
      refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x hx => ?_
      rw [hψT_eq x hx]
      by_cases hlt : η / 2 < x0Shift L x
      · simp only [hlt, ↓reduceIte, PiLp.sub_apply]
        have hs_ne : x0Shift L x ^ (k + 1) ≠ 0 := pow_ne_zero _ (by linarith)
        field_simp [hs_ne]
      · simp only [hlt, ↓reduceIte, mul_zero]
        have hx0 : x 0 ≤ -L / 2 + η := by
          have : ¬ η / 2 < x 0 + L / 2 := hlt
          linarith
        rw [hφ_eta x hx0, mul_zero]
    rw [heq]
    refine (hW_stab hψT hψT_b).2.1.trans ?_
    unfold pdConvInteriorLogStabConst
    calc pdConvWeightedLogConst L M_A M_q N k * (Real.log (1 / δ))⁻¹ * ‖embH1 L hL ψT hψT‖
        ≤ pdConvWeightedLogConst L M_A M_q N k * (Real.log (1 / δ))⁻¹ *
            (pdMulNorm L η k * ‖embH1 L hL φ hφ‖) :=
          mul_le_mul_of_nonneg_left hψT_norm (by positivity)
      _ ≤ 2 * pdMulNorm L η k * pdConvWeightedLogConst L M_A M_q N k *
            (Real.log (1 / δ))⁻¹ * ‖embH1 L hL φ hφ‖ := by
          have hnn : 0 ≤ pdConvWeightedLogConst L M_A M_q N k * (Real.log (1 / δ))⁻¹ *
              ‖embH1 L hL φ hφ‖ := mul_nonneg (by positivity) (norm_nonneg _)
          nlinarith
  let FA : R3 → ℝ := fun x =>
    ((k : ℝ) + 1) * (x0Shift L x ^ k * (A k x - B_vec k x) 0 +
      x0Shift L x ^ (k + 1) * (q (k + 1) x - p (k + 1) x))
  let FC : R3 → ℝ := fun x =>
    ((k : ℝ) * x0Shift L x ^ (k - 1) * Real.sin (α * x0Shift L x) +
        α * x0Shift L x ^ k * Real.cos (α * x0Shift L x)) * (A k x - B_vec k x) 0 +
      ((k : ℝ) + 1) * x0Shift L x ^ k * Real.sin (α * x0Shift L x) * (q (k + 1) x - p (k + 1) x)
  have hFA_c : Continuous FA :=
    continuous_const.mul
      ((((contDiff_x0Shift L).continuous.pow k).mul
          ((EuclideanSpace.proj (0 : Fin 3)).continuous.comp ((hA_c k hk).sub (hB_c k hk)))).add
        (((contDiff_x0Shift L).continuous.pow (k + 1)).mul ((hq_c k hk).sub (hp_c k hk))))
  have hsin_c : Continuous (fun x : R3 => Real.sin (α * x0Shift L x)) :=
    Real.continuous_sin.comp (continuous_const.mul (contDiff_x0Shift L).continuous)
  have hcos_c : Continuous (fun x : R3 => Real.cos (α * x0Shift L x)) :=
    Real.continuous_cos.comp (continuous_const.mul (contDiff_x0Shift L).continuous)
  have hFC_c : Continuous FC :=
    ((((continuous_const.mul ((contDiff_x0Shift L).continuous.pow (k - 1))).mul hsin_c).add
        ((continuous_const.mul ((contDiff_x0Shift L).continuous.pow k)).mul hcos_c)).mul
        ((EuclideanSpace.proj (0 : Fin 3)).continuous.comp ((hA_c k hk).sub (hB_c k hk)))).add
      ((((continuous_const.mul ((contDiff_x0Shift L).continuous.pow k)).mul hsin_c)).mul
        ((hq_c k hk).sub (hp_c k hk)))
  have hV0 : |∫ x in boxSetND b3 L, (A k x 0 - B_vec k x 0) * φ x| ≤
      pdConvInteriorLogStabConst L η M_A M_q N k *
        (Real.log (1 / δ))⁻¹ * ‖embH1 L hL φ hφ‖ := by
    have heq : ∫ x in boxSetND b3 L, (A k x 0 - B_vec k x 0) * φ x =
        (∫ x in boxSetND b3 L, FA x * ψ0A x) + (∫ x in boxSetND b3 L, FC x * ψ0C x) := by
      have hiA : IntegrableOn (fun x => FA x * ψ0A x) (boxSetND b3 L) volume :=
        integrableOn_boxSetND_of_continuousR b3 L (hFA_c.mul hψ0A.continuous)
      have hiC : IntegrableOn (fun x => FC x * ψ0C x) (boxSetND b3 L) volume :=
        integrableOn_boxSetND_of_continuousR b3 L (hFC_c.mul hψ0C.continuous)
      rw [← integral_add hiA hiC]
      refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x hx => ?_
      have ⟨_, hsL⟩ := x0Shift_bounds_of_mem_closedBox3 (boxSetND_subset_closedBox3 L hx)
      rw [hψ0A_eq x hx, hψ0C_eq x hx]
      by_cases hlt : η / 2 < x0Shift L x
      · simp only [hlt, ↓reduceIte]
        dsimp only [FA, FC]
        simp only [PiLp.sub_apply]
        set sx := x0Shift L x
        have hs_pos : 0 < sx := by linarith
        have hD_pos : 0 < detKernel (α * sx) :=
          lt_of_lt_of_le (by dsimp only [Dmin]; positivity) (hD_bounds sx hlt hsL).1
        have hden_ne : sx ^ k * detKernel (α * sx) ≠ 0 :=
          mul_ne_zero (pow_ne_zero k hs_pos.ne') hD_pos.ne'
        have hpow_k : sx * sx ^ (k - 1) = sx ^ k := by
          conv_rhs => rw [show k = 1 + (k - 1) by omega, pow_add, pow_one]
        unfold detKernel at hden_ne ⊢
        have hnum_eq :
            (((k : ℝ) + 1) * (sx ^ k * (A k x 0 - B_vec k x 0) +
                sx ^ (k + 1) * (q (k + 1) x - p (k + 1) x))) * Real.sin (α * sx) +
            (((k : ℝ) * sx ^ (k - 1) * Real.sin (α * sx) +
                α * sx ^ k * Real.cos (α * sx)) * (A k x 0 - B_vec k x 0) +
              ((k : ℝ) + 1) * sx ^ k * Real.sin (α * sx) * (q (k + 1) x - p (k + 1) x)) * (-sx) =
            (sx ^ k * (Real.sin (α * sx) - α * sx * Real.cos (α * sx))) *
              (A k x 0 - B_vec k x 0) := by
          rw [pow_succ]
          calc _ = ((k : ℝ) + 1) * sx ^ k * Real.sin (α * sx) * (A k x 0 - B_vec k x 0) -
                (k : ℝ) * (sx * sx ^ (k - 1)) * Real.sin (α * sx) * (A k x 0 - B_vec k x 0) -
                α * sx * sx ^ k * Real.cos (α * sx) * (A k x 0 - B_vec k x 0) := by ring
            _ = _ := by rw [hpow_k]; ring
        calc (A k x 0 - B_vec k x 0) * φ x
            = ((sx ^ k * (Real.sin (α * sx) - α * sx * Real.cos (α * sx))) *
                (A k x 0 - B_vec k x 0)) /
                (sx ^ k * (Real.sin (α * sx) - α * sx * Real.cos (α * sx))) * φ x := by
              rw [mul_div_cancel_left₀ _ hden_ne]
          _ = _ := by rw [← hnum_eq]; dsimp only [α]; ring
      · simp only [hlt, ↓reduceIte, mul_zero, add_zero]
        have hx0 : x 0 ≤ -L / 2 + η := by
          have : ¬ η / 2 < x 0 + L / 2 := hlt
          linarith
        rw [hφ_eta x hx0, mul_zero]
    rw [heq]
    have hA := (hW_stab hψ0A hψ0A_b).2.2.1
    have hC := (hW_stab hψ0C hψ0C_b).2.2.2
    refine (abs_add_le _ _).trans ((add_le_add hA hC).trans ?_)
    have hA' : pdConvWeightedLogConst L M_A M_q N k * (Real.log (1 / δ))⁻¹ *
        ‖embH1 L hL ψ0A hψ0A‖ ≤
        pdMulNorm L η k * pdConvWeightedLogConst L M_A M_q N k *
          (Real.log (1 / δ))⁻¹ * ‖embH1 L hL φ hφ‖ := by
      have h := mul_le_mul_of_nonneg_left hψ0A_norm (by positivity :
        0 ≤ pdConvWeightedLogConst L M_A M_q N k * (Real.log (1 / δ))⁻¹)
      linarith
    have hC' : pdConvWeightedLogConst L M_A M_q N k * (Real.log (1 / δ))⁻¹ *
        ‖embH1 L hL ψ0C hψ0C‖ ≤
        pdMulNorm L η k * pdConvWeightedLogConst L M_A M_q N k *
          (Real.log (1 / δ))⁻¹ * ‖embH1 L hL φ hφ‖ := by
      have h := mul_le_mul_of_nonneg_left hψ0C_norm (by positivity :
        0 ≤ pdConvWeightedLogConst L M_A M_q N k * (Real.log (1 / δ))⁻¹)
      linarith
    unfold pdConvInteriorLogStabConst
    linarith
  have hQ_stab : |∫ x in boxSetND b3 L, (q (k + 1) x - p (k + 1) x) * φ x| ≤
      pdConvInteriorLogStabConst L η M_A M_q N k *
        (Real.log (1 / δ))⁻¹ * ‖embH1 L hL φ hφ‖ := by
    have heq : ∫ x in boxSetND b3 L, (q (k + 1) x - p (k + 1) x) * φ x =
        (∫ x in boxSetND b3 L, FA x * ψQA x) + (∫ x in boxSetND b3 L, FC x * ψQC x) := by
      have hiA : IntegrableOn (fun x => FA x * ψQA x) (boxSetND b3 L) volume :=
        integrableOn_boxSetND_of_continuousR b3 L (hFA_c.mul hψQA.continuous)
      have hiC : IntegrableOn (fun x => FC x * ψQC x) (boxSetND b3 L) volume :=
        integrableOn_boxSetND_of_continuousR b3 L (hFC_c.mul hψQC.continuous)
      rw [← integral_add hiA hiC]
      refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x hx => ?_
      have ⟨_, hsL⟩ := x0Shift_bounds_of_mem_closedBox3 (boxSetND_subset_closedBox3 L hx)
      rw [hψQA_eq x hx, hψQC_eq x hx]
      by_cases hlt : η / 2 < x0Shift L x
      · simp only [hlt, ↓reduceIte]
        dsimp only [FA, FC]
        simp only [PiLp.sub_apply]
        set sx := x0Shift L x
        have hs_pos : 0 < sx := by linarith
        have hD_pos : 0 < detKernel (α * sx) :=
          lt_of_lt_of_le (by dsimp only [Dmin]; positivity) (hD_bounds sx hlt hsL).1
        have hden2_ne : ((k : ℝ) + 1) * (sx ^ (k + 1) * detKernel (α * sx)) ≠ 0 :=
          mul_ne_zero (by positivity) (mul_ne_zero (pow_ne_zero _ hs_pos.ne') hD_pos.ne')
        have hpow_k : sx * sx ^ (k - 1) = sx ^ k := by
          conv_rhs => rw [show k = 1 + (k - 1) by omega, pow_add, pow_one]
        unfold detKernel at hden2_ne ⊢
        have hnum_eq :
            (((k : ℝ) + 1) * (sx ^ k * (A k x 0 - B_vec k x 0) +
                sx ^ (k + 1) * (q (k + 1) x - p (k + 1) x))) *
              (-((k : ℝ) * Real.sin (α * sx) + α * sx * Real.cos (α * sx))) +
            (((k : ℝ) * sx ^ (k - 1) * Real.sin (α * sx) +
                α * sx ^ k * Real.cos (α * sx)) * (A k x 0 - B_vec k x 0) +
              ((k : ℝ) + 1) * sx ^ k * Real.sin (α * sx) * (q (k + 1) x - p (k + 1) x)) *
              (((k : ℝ) + 1) * sx) =
            (((k : ℝ) + 1) * (sx ^ (k + 1) *
              (Real.sin (α * sx) - α * sx * Real.cos (α * sx)))) *
              (q (k + 1) x - p (k + 1) x) := by
          rw [pow_succ]
          calc _ = ((k : ℝ) + 1) * (k : ℝ) * ((sx * sx ^ (k - 1)) - sx ^ k) *
                Real.sin (α * sx) * (A k x 0 - B_vec k x 0) +
                ((k : ℝ) + 1) * sx ^ k * sx *
                  (Real.sin (α * sx) - α * sx * Real.cos (α * sx)) *
                  (q (k + 1) x - p (k + 1) x) := by ring
            _ = _ := by rw [hpow_k]; ring
        calc (q (k + 1) x - p (k + 1) x) * φ x
            = ((((k : ℝ) + 1) * (sx ^ (k + 1) *
                  (Real.sin (α * sx) - α * sx * Real.cos (α * sx)))) *
                (q (k + 1) x - p (k + 1) x)) /
                (((k : ℝ) + 1) * (sx ^ (k + 1) *
                  (Real.sin (α * sx) - α * sx * Real.cos (α * sx)))) * φ x := by
              rw [mul_div_cancel_left₀ _ hden2_ne]
          _ = _ := by
              rw [← hnum_eq, add_div, add_mul]
              congr 1
              · dsimp only [α]; ring
              · have hne_k1 : ((k : ℝ) + 1) * sx ≠ 0 :=
                  mul_ne_zero (by positivity) hs_pos.ne'
                have hden_rel : ((k : ℝ) + 1) * (sx ^ (k + 1) *
                    (Real.sin (α * sx) - α * sx * Real.cos (α * sx))) =
                    (sx ^ k * (Real.sin (α * sx) - α * sx * Real.cos (α * sx))) *
                      (((k : ℝ) + 1) * sx) := by rw [pow_succ]; ring
                rw [hden_rel, mul_div_mul_right _ _ hne_k1]; dsimp only [α]; ring
      · simp only [hlt, ↓reduceIte, mul_zero, add_zero]
        have hx0 : x 0 ≤ -L / 2 + η := by
          have : ¬ η / 2 < x 0 + L / 2 := hlt
          linarith
        rw [hφ_eta x hx0, mul_zero]
    rw [heq]
    have hA := (hW_stab hψQA hψQA_b).2.2.1
    have hC := (hW_stab hψQC hψQC_b).2.2.2
    refine (abs_add_le _ _).trans ((add_le_add hA hC).trans ?_)
    have hA' : pdConvWeightedLogConst L M_A M_q N k * (Real.log (1 / δ))⁻¹ *
        ‖embH1 L hL ψQA hψQA‖ ≤
        pdMulNorm L η k * pdConvWeightedLogConst L M_A M_q N k *
          (Real.log (1 / δ))⁻¹ * ‖embH1 L hL φ hφ‖ := by
      have h := mul_le_mul_of_nonneg_left hψQA_norm (by positivity :
        0 ≤ pdConvWeightedLogConst L M_A M_q N k * (Real.log (1 / δ))⁻¹)
      linarith
    have hC' : pdConvWeightedLogConst L M_A M_q N k * (Real.log (1 / δ))⁻¹ *
        ‖embH1 L hL ψQC hψQC‖ ≤
        pdMulNorm L η k * pdConvWeightedLogConst L M_A M_q N k *
          (Real.log (1 / δ))⁻¹ * ‖embH1 L hL φ hφ‖ := by
      have h := mul_le_mul_of_nonneg_left hψQC_norm (by positivity :
        0 ≤ pdConvWeightedLogConst L M_A M_q N k * (Real.log (1 / δ))⁻¹)
      linarith
    unfold pdConvInteriorLogStabConst
    linarith
  refine ⟨fun j => ?_, hQ_stab⟩
  fin_cases j
  · exact hV0
  · exact hV1
  · exact hV2

/-- Helper: if a continuous function `W : R3 → ℝ` satisfies `dirSineCoeff L W n = 0` for all
`n : Fin 3 → ℕ`, then `W x = 0` for every `x ∈ closedBox3 L`. -/
private lemma pd_continuous_eq_zero_on_closedBox3_of_dirSineCoeff_zero
    {L : ℝ} (hL : 0 < L) {W : R3 → ℝ} (hW : Continuous W)
    (h0 : ∀ n : Fin 3 → ℕ, dirSineCoeff L W n = 0) :
    ∀ x ∈ closedBox3 L, W x = 0 := by
  have hint0 : ∫ x in boxSetND b3 L, W x ^ 2 = 0 := by
    have h := (dirSine3D_bessel hL hW).tsum_eq
    simp_rw [h0] at h
    simpa using h.symm
  -- Step 1: `W x = 0` on the open cube `U := {x : R3 | ∀ j : Fin 3, |x j| < L / 2}`:
  let U : Set R3 := {x : R3 | ∀ j : Fin 3, |x j| < L / 2}
  have hU_open : IsOpen U := by
    have hrew : U = ⋂ j : Fin 3, {x : R3 | |x j| < L / 2} := by
      ext x; simp [U]
    rw [hrew]
    refine isOpen_iInter_of_finite fun j => ?_
    exact isOpen_lt ((EuclideanSpace.proj j).continuous.abs) continuous_const
  have hU_sub : U ⊆ boxSetND b3 L := fun x hx j => by
    have h := abs_lt.mp (hx j)
    rw [sl_inner_b3 j]
    exact ⟨by linarith [h.1], h.2.le⟩
  have hW_U : ∀ x ∈ U, W x = 0 := by
    intro x hx
    by_contra hne
    have hpos : 0 < W x ^ 2 := sq_pos_of_ne_zero hne
    let V : Set R3 := U ∩ {y : R3 | W x ^ 2 / 2 < W y ^ 2}
    have hV_open : IsOpen V :=
      hU_open.inter (isOpen_lt continuous_const (hW.pow 2))
    have hV_nonempty : V.Nonempty := ⟨x, hx, by change W x ^ 2 / 2 < W x ^ 2; linarith⟩
    have hV_sub : V ⊆ boxSetND b3 L := Set.inter_subset_left.trans hU_sub
    have hV_pos : 0 < volume V := hV_open.measure_pos volume hV_nonempty
    have hV_lt_top : volume V < ⊤ :=
      lt_of_le_of_lt (measure_mono (hV_sub.trans (boxSetND_subset_closedBox3 L)))
        (isCompact_closedBox3 L).measure_lt_top
    have hV_real_pos : 0 < (volume V).toReal :=
      ENNReal.toReal_pos hV_pos.ne' hV_lt_top.ne
    have hint_ge : (W x ^ 2 / 2) * (volume V).toReal ≤ ∫ y in boxSetND b3 L, W y ^ 2 := by
      have h1 : ∫ _y in V, (W x ^ 2 / 2) ≤ ∫ y in V, W y ^ 2 :=
        setIntegral_mono_on
          ((integrableOn_boxSetND_of_continuousR b3 L continuous_const).mono_set hV_sub)
          ((integrableOn_boxSetND_of_continuousR b3 L (hW.pow 2)).mono_set hV_sub)
          hV_open.measurableSet
          (fun y hy => hy.2.le)
      have h2 : ∫ y in V, W y ^ 2 ≤ ∫ y in boxSetND b3 L, W y ^ 2 :=
        setIntegral_mono_set
          (integrableOn_boxSetND_of_continuousR b3 L (hW.pow 2))
          (Eventually.of_forall fun _ => sq_nonneg _)
          (Eventually.of_forall hV_sub)
      have h3 : ∫ _y in V, (W x ^ 2 / 2) = (W x ^ 2 / 2) * (volume V).toReal := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, mul_comm]
      linarith
    have hprod_pos : 0 < (W x ^ 2 / 2) * (volume V).toReal := by positivity
    linarith
  -- Step 2: radial contraction `(m / (m + 1)) • x ∈ U` → `x` for any `x ∈ closedBox3 L`:
  intro x hx
  obtain ⟨c, hc, rfl⟩ := hx
  set y := boxCoordEquiv b3 c
  have hy_coord : ∀ j : Fin 3, |y j| ≤ L / 2 := fun j => by
    have hcoord : y j = c j := by
      dsimp only [y]; rw [boxCoordEquiv_apply]
      have h1 : (b3.repr.symm (WithLp.toLp 2 c)) j =
          ⟪b3 j, b3.repr.symm (WithLp.toLp 2 c)⟫_ℝ := (sl_inner_b3 j _).symm
      rw [h1, ← b3.repr_apply_apply, LinearIsometryEquiv.apply_symm_apply]
    rw [hcoord]
    have hmem := hc j (Set.mem_univ j)
    exact abs_le.mpr ⟨by linarith [hmem.1], hmem.2⟩
  let seq : ℕ → R3 := fun m => ((m : ℝ) / ((m : ℝ) + 1)) • y
  have hseq_mem : ∀ m : ℕ, seq m ∈ U := fun m j => by
    dsimp only [seq]
    simp only [PiLp.smul_apply, smul_eq_mul]
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have hlt : (m : ℝ) / ((m : ℝ) + 1) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    calc ((m : ℝ) / ((m : ℝ) + 1)) * |y j|
        ≤ ((m : ℝ) / ((m : ℝ) + 1)) * (L / 2) :=
          mul_le_mul_of_nonneg_left (hy_coord j) (by positivity)
      _ < 1 * (L / 2) := mul_lt_mul_of_pos_right hlt (by positivity)
      _ = L / 2 := one_mul _
  have hseq_lim : Tendsto seq atTop (nhds y) := by
    have hratio : Tendsto (fun m : ℕ => (m : ℝ) / ((m : ℝ) + 1)) atTop (nhds (1 : ℝ)) := by
      have hrew : (fun m : ℕ => (m : ℝ) / ((m : ℝ) + 1)) =
          fun m : ℕ => 1 - 1 / ((m : ℝ) + 1) := funext fun m => by
        have hne : (m : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hne]; ring
      rw [hrew]
      have h0 : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1)) atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using tendsto_const_nhds.sub h0
    simpa [seq] using hratio.smul (tendsto_const_nhds (x := y))
  have hW_lim : Tendsto (fun m => W (seq m)) atTop (nhds (W y)) :=
    (hW.tendsto y).comp hseq_lim
  have hW_zero : (fun m => W (seq m)) = fun _ => (0 : ℝ) :=
    funext fun m => hW_U (seq m) (hseq_mem m)
  rw [hW_zero] at hW_lim
  exact tendsto_nhds_unique hW_lim tendsto_const_nhds

/-- **HEADLINE THEOREM 2 — Full-Box Simultaneous Inductive Uniqueness from Local Partial Data
(`Γ × Γ`, Missing Entire Face `x 0 = -L / 2`):**
If two continuous bounded convection-reaction media `(A, q)` and `(B, p)` on `closedBox3 L` have
identical realizable weak DtN pairings on ALL pairs `(g, h)` vanishing on `x 0 = -L / 2`, then
`A k x = B k x ∧ q (k + 1) x = p (k + 1) x` for ALL `k ∈ Finset.Icc 1 N` and ALL
`x ∈ closedBox3 L`! -/
theorem partialData_nonlinear_convection_schrodinger_uniqueness_3D
    {L M_A M_q : ℝ} (hL : 0 < L) (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q) (N : ℕ)
    {A B_vec : ℕ → R3 → R3}
    (hA_c : ∀ j ∈ Finset.Icc 1 N, Continuous (A j))
    (hA_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖A j x‖ ≤ M_A)
    (hB_c : ∀ j ∈ Finset.Icc 1 N, Continuous (B_vec j))
    (hB_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖B_vec j x‖ ≤ M_A)
    {q p : ℕ → R3 → ℝ}
    (hq_c : ∀ j ∈ Finset.Icc 1 N, Continuous (q (j + 1)))
    (hq_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q (j + 1) x| ≤ M_q)
    (hp_c : ∀ j ∈ Finset.Icc 1 N, Continuous (p (j + 1)))
    (hp_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |p (j + 1) x| ≤ M_q)
    (hDtN_eq : ∀ (g : R3 → ℝ) (hg : ContDiff ℝ 2 g)
      (_hv_g : VanishesInaccFace L g)
      (hsm : harmLiftC1Norm hL g hg ≤ convSchrodRadius L M_A M_q N)
      (h : R3 → ℝ) (hh : ContDiff ℝ 2 h) (_hv_h : VanishesInaccFace L h),
      weakConvSchrodDtN hL hMA hMq N hA_c hA_b hq_c hq_b hg hsm
          (embH1 L hL h (hh.of_le (by norm_num))) =
        weakConvSchrodDtN hL hMA hMq N hB_c hB_b hp_c hp_b hg hsm
          (embH1 L hL h (hh.of_le (by norm_num)))) :
    ∀ k ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L,
      A k x = B_vec k x ∧ q (k + 1) x = p (k + 1) x := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have heqA : ∀ j, 1 ≤ j → j < k → ∀ x ∈ closedBox3 L, A j x = B_vec j x := fun j hj1 hjk =>
      fun x hx => (ih j hjk
        (Finset.mem_Icc.mpr ⟨hj1, le_trans hjk.le (Finset.mem_Icc.mp hk).2⟩) x hx).1
    have heqq : ∀ j, 1 ≤ j → j < k → ∀ x ∈ closedBox3 L, q (j + 1) x = p (j + 1) x :=
      fun j hj1 hjk =>
      fun x hx => (ih j hjk
        (Finset.mem_Icc.mpr ⟨hj1, le_trans hjk.le (Finset.mem_Icc.mp hk).2⟩) x hx).2
    have hzero_of_log : ∀ {a C : ℝ}, 0 ≤ C →
        (∀ δ : ℝ, 0 < δ → δ ≤ 1 / 3 → |a| ≤ C * (Real.log (1 / δ))⁻¹) → a = 0 := by
      intro a C hC hbd
      by_contra ha
      have ha_pos : 0 < |a| := abs_pos.mpr ha
      set t : ℝ := max 2 (2 * C / |a| + 1)
      set δ : ℝ := Real.exp (-t)
      have hδ_pos : 0 < δ := Real.exp_pos _
      have ht_ge2 : 2 ≤ t := le_max_left _ _
      have hδ3 : δ ≤ 1 / 3 := by
        dsimp only [δ]; rw [Real.exp_neg]
        have h3 : (3 : ℝ) ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
        exact (inv_anti₀ (by norm_num) h3).trans_eq (by norm_num)
      have hlog : Real.log (1 / δ) = t := by
        dsimp only [δ]; rw [one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
      have hle := hbd δ hδ_pos hδ3
      rw [hlog] at hle
      have ht_pos : 0 < t := by linarith
      have hmul : |a| * t ≤ C := by
        have h := mul_le_mul_of_nonneg_right hle ht_pos.le
        rwa [mul_assoc, inv_mul_cancel₀ ht_pos.ne', mul_one] at h
      have hmul2 : 2 * C + |a| ≤ |a| * t := by
        have h := mul_le_mul_of_nonneg_left (le_max_right (2 : ℝ) (2 * C / |a| + 1)) ha_pos.le
        have heq : |a| * (2 * C / |a| + 1) = 2 * C + |a| := by field_simp [ha_pos.ne']
        linarith
      linarith
    set α := pdAlpha L
    let W1 : R3 → ℝ := fun x => x0Shift L x ^ (k + 1) * (A k x - B_vec k x) 1
    let W2 : R3 → ℝ := fun x => x0Shift L x ^ (k + 1) * (A k x - B_vec k x) 2
    let FA : R3 → ℝ := fun x =>
      ((k : ℝ) + 1) * (x0Shift L x ^ k * (A k x - B_vec k x) 0 +
        x0Shift L x ^ (k + 1) * (q (k + 1) x - p (k + 1) x))
    let FC : R3 → ℝ := fun x =>
      ((k : ℝ) * x0Shift L x ^ (k - 1) * Real.sin (α * x0Shift L x) +
          α * x0Shift L x ^ k * Real.cos (α * x0Shift L x)) * (A k x - B_vec k x) 0 +
        ((k : ℝ) + 1) * x0Shift L x ^ k * Real.sin (α * x0Shift L x) * (q (k + 1) x - p (k + 1) x)
    have hW_zero : ∀ x ∈ closedBox3 L, W1 x = 0 ∧ W2 x = 0 ∧ FA x = 0 ∧ FC x = 0 := by
      have hstab_n : ∀ (n : Fin 3 → ℕ) (δ : ℝ), 0 < δ → δ ≤ 1 / 3 →
          let Bnd := pdConvWeightedLogConst L M_A M_q N k *
            ‖embH1 L hL (dirSine3D L n) ((dirSine3D_contDiff L n).of_le (by simp))‖ *
            (Real.log (1 / δ))⁻¹
          |dirSineCoeff L W1 n| ≤ Bnd ∧ |dirSineCoeff L W2 n| ≤ Bnd ∧
          |dirSineCoeff L FA n| ≤ Bnd ∧ |dirSineCoeff L FC n| ≤ Bnd := by
        intro n δ hδ hδ3
        have hDtN_δ : ∀ (g : R3 → ℝ) (hg : ContDiff ℝ 2 g) (_hv_g : VanishesInaccFace L g)
            (hsm : harmLiftC1Norm hL g hg ≤ convSchrodRadius L M_A M_q N)
            (h : R3 → ℝ) (hh : ContDiff ℝ 2 h) (_hv_h : VanishesInaccFace L h),
            |weakConvSchrodDtN hL hMA hMq N hA_c hA_b hq_c hq_b hg hsm
                (embH1 L hL h (hh.of_le (by norm_num))) -
              weakConvSchrodDtN hL hMA hMq N hB_c hB_b hp_c hp_b hg hsm
                (embH1 L hL h (hh.of_le (by norm_num)))| ≤
              δ * ‖embH1 L hL h (hh.of_le (by norm_num))‖ := fun g hg hvg hsm h hh hvh => by
          rw [hDtN_eq g hg hvg hsm h hh hvh, sub_self, abs_zero]
          exact mul_nonneg hδ.le (norm_nonneg _)
        have hst := pdConvSchrod_weighted_log_Hminus1_stability_3D hL hMA hMq hδ hδ3 N hk
          hA_c hA_b hB_c hB_b hq_c hq_b hp_c hp_b heqA heqq hDtN_δ
          ((dirSine3D_contDiff L n).of_le (by simp)) (dirSine3D_vanishesBoxBdry hL n)
        exact ⟨hst.1.trans_eq (by ring), hst.2.1.trans_eq (by ring),
          hst.2.2.1.trans_eq (by ring), hst.2.2.2.trans_eq (by ring)⟩
      have hW1_c : Continuous W1 :=
        ((contDiff_x0Shift L).continuous.pow (k + 1)).mul
          ((EuclideanSpace.proj (1 : Fin 3)).continuous.comp ((hA_c k hk).sub (hB_c k hk)))
      have hW2_c : Continuous W2 :=
        ((contDiff_x0Shift L).continuous.pow (k + 1)).mul
          ((EuclideanSpace.proj (2 : Fin 3)).continuous.comp ((hA_c k hk).sub (hB_c k hk)))
      have hFA_c : Continuous FA :=
        continuous_const.mul
          ((((contDiff_x0Shift L).continuous.pow k).mul
              ((EuclideanSpace.proj (0 : Fin 3)).continuous.comp ((hA_c k hk).sub (hB_c k hk)))).add
            (((contDiff_x0Shift L).continuous.pow (k + 1)).mul ((hq_c k hk).sub (hp_c k hk))))
      have hsin_c : Continuous (fun x : R3 => Real.sin (α * x0Shift L x)) :=
        Real.continuous_sin.comp (continuous_const.mul (contDiff_x0Shift L).continuous)
      have hcos_c : Continuous (fun x : R3 => Real.cos (α * x0Shift L x)) :=
        Real.continuous_cos.comp (continuous_const.mul (contDiff_x0Shift L).continuous)
      have hFC_c : Continuous FC :=
        ((((continuous_const.mul ((contDiff_x0Shift L).continuous.pow (k - 1))).mul hsin_c).add
            ((continuous_const.mul ((contDiff_x0Shift L).continuous.pow k)).mul hcos_c)).mul
            ((EuclideanSpace.proj (0 : Fin 3)).continuous.comp ((hA_c k hk).sub (hB_c k hk)))).add
          ((((continuous_const.mul ((contDiff_x0Shift L).continuous.pow k)).mul hsin_c)).mul
            ((hq_c k hk).sub (hp_c k hk)))
      have hC_nn : ∀ n : Fin 3 → ℕ, 0 ≤ pdConvWeightedLogConst L M_A M_q N k *
          ‖embH1 L hL (dirSine3D L n) ((dirSine3D_contDiff L n).of_le (by simp))‖ := fun _ =>
        mul_nonneg (pdConvWeightedLogConst_pos hL hMA hMq N k).le (norm_nonneg _)
      intro x hx
      refine ⟨pd_continuous_eq_zero_on_closedBox3_of_dirSineCoeff_zero hL hW1_c
          (fun n => hzero_of_log (hC_nn n) (fun δ hδ hδ3 => (hstab_n n δ hδ hδ3).1)) x hx,
        pd_continuous_eq_zero_on_closedBox3_of_dirSineCoeff_zero hL hW2_c
          (fun n => hzero_of_log (hC_nn n) (fun δ hδ hδ3 => (hstab_n n δ hδ hδ3).2.1)) x hx,
        pd_continuous_eq_zero_on_closedBox3_of_dirSineCoeff_zero hL hFA_c
          (fun n => hzero_of_log (hC_nn n) (fun δ hδ hδ3 => (hstab_n n δ hδ hδ3).2.2.1)) x hx,
        pd_continuous_eq_zero_on_closedBox3_of_dirSineCoeff_zero hL hFC_c
          (fun n => hzero_of_log (hC_nn n) (fun δ hδ hδ3 => (hstab_n n δ hδ hδ3).2.2.2)) x hx⟩
    -- Vanishing on the open box `boxSetND b3 L` where `x0Shift L x ∈ (0, L)`:
    have hopen_eq : ∀ x ∈ boxSetND b3 L, A k x = B_vec k x ∧ q (k + 1) x = p (k + 1) x := by
      intro x hx
      have ⟨hW1, hW2, hFA, hFC⟩ := hW_zero x (boxSetND_subset_closedBox3 L hx)
      have hx0_bounds : -L / 2 < x 0 ∧ x 0 ≤ L / 2 := by
        have h := hx 0; rw [sl_inner_b3 0] at h; exact h
      set sx := x0Shift L x
      have hs_pos : 0 < sx := by dsimp only [sx, x0Shift]; linarith
      have hs_le : sx ≤ L := by dsimp only [sx, x0Shift]; linarith
      have hα_pos : 0 < α := pdAlpha_pos hL
      have hD_pos : 0 < detKernel (α * sx) := by
        have hle : α * sx ≤ Real.pi / 2 := by
          calc α * sx ≤ (Real.pi / (2 * L)) * L := mul_le_mul_of_nonneg_left hs_le hα_pos.le
            _ = Real.pi / 2 := by field_simp [hL.ne']
        exact lt_of_lt_of_le (by positivity) (detKernel_ge_cube_div_six (by positivity) hle)
      have h1 : (A k x - B_vec k x) 1 = 0 := by
        have h := mul_eq_zero.mp hW1
        exact h.resolve_left (pow_ne_zero _ hs_pos.ne')
      have h2 : (A k x - B_vec k x) 2 = 0 := by
        have h := mul_eq_zero.mp hW2
        exact h.resolve_left (pow_ne_zero _ hs_pos.ne')
      have h0 : (A k x - B_vec k x) 0 = 0 := by
        have hcomb : Real.sin (α * sx) * FA x - sx * FC x =
            sx ^ k * detKernel (α * sx) * (A k x - B_vec k x) 0 := by
          have hpow_k : sx * sx ^ (k - 1) = sx ^ k := by
            conv_rhs => rw [show k = 1 + (k - 1) by omega, pow_add, pow_one]
          dsimp only [FA, FC]; unfold detKernel; rw [pow_succ]
          calc _ = ((k : ℝ) + 1) * sx ^ k * Real.sin (α * sx) * (A k x - B_vec k x) 0 -
                (k : ℝ) * (sx * sx ^ (k - 1)) * Real.sin (α * sx) * (A k x - B_vec k x) 0 -
                α * sx * sx ^ k * Real.cos (α * sx) * (A k x - B_vec k x) 0 := by ring
            _ = _ := by rw [hpow_k]; ring
        rw [hFA, hFC, mul_zero, mul_zero, sub_self] at hcomb
        exact (mul_eq_zero.mp hcomb.symm).resolve_left
          (mul_ne_zero (pow_ne_zero _ hs_pos.ne') hD_pos.ne')
      have hq0 : q (k + 1) x - p (k + 1) x = 0 := by
        dsimp only [FA] at hFA
        rw [h0, mul_zero, zero_add] at hFA
        exact (mul_eq_zero.mp ((mul_eq_zero.mp hFA).resolve_left (by positivity))).resolve_left
          (pow_ne_zero _ hs_pos.ne')
      refine ⟨?_, sub_eq_zero.mp hq0⟩
      ext j; fin_cases j
      · exact sub_eq_zero.mp h0
      · exact sub_eq_zero.mp h1
      · exact sub_eq_zero.mp h2
    -- Extend from open `boxSetND b3 L` to `closedBox3 L` by radial contraction `(1 - 1/(n+2)) • x`:
    intro x hx
    have hseq_mem : ∀ n : ℕ, ((1 - 1 / ((n : ℝ) + 2)) • x) ∈ boxSetND b3 L := fun n j => by
      rcases hx with ⟨t, ht, rfl⟩
      rw [real_inner_smul_right, boxCoordEquiv_inner]
      have ⟨hl, hu⟩ := ht j (Set.mem_univ j)
      have hc0 : 0 < 1 - 1 / ((n : ℝ) + 2) := by
        have : 1 / ((n : ℝ) + 2) < 1 := by
          rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
        linarith
      have hc1 : 1 - 1 / ((n : ℝ) + 2) < 1 := by
        have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
        linarith
      exact ⟨by nlinarith, by nlinarith⟩
    have hseq_tendsto : Filter.Tendsto (fun n : ℕ => (1 - 1 / ((n : ℝ) + 2)) • x)
        Filter.atTop (𝓝 x) := by
      have hdiv : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (𝓝 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp
          (Filter.tendsto_add_atTop_nat 1)).congr fun n => by
            change (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1) = 1 / ((n : ℝ) + 2); push_cast; ring
      have h1 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 2))
          Filter.atTop (𝓝 (1 - 0)) := tendsto_const_nhds.sub hdiv
      simpa only [sub_zero, one_smul] using h1.smul (tendsto_const_nhds (x := x))
    have hA_eq : A k x = B_vec k x :=
      tendsto_nhds_unique (((hA_c k hk).continuousAt.tendsto).comp hseq_tendsto)
        ((((hB_c k hk).continuousAt.tendsto).comp hseq_tendsto).congr
          fun n => (hopen_eq _ (hseq_mem n)).1.symm)
    have hq_eq : q (k + 1) x = p (k + 1) x :=
      tendsto_nhds_unique (((hq_c k hk).continuousAt.tendsto).comp hseq_tendsto)
        ((((hp_c k hk).continuousAt.tendsto).comp hseq_tendsto).congr
          fun n => (hopen_eq _ (hseq_mem n)).2.symm)
    exact ⟨hA_eq, hq_eq⟩

/-! ### Section 7: Concrete Non-Vacuous Partial-Data (`Γ × Γ`) Witness -/

/-- **HEADLINE THEOREM 3 — Concrete Non-Vacuous Local Partial-Data (`Γ × Γ`) Witness:**
Constructs explicit nontrivial constant-coefficient media `(A, q)` and `(B, p)` on `Q_1`
(`N = 2`, `M_A = 1`, `M_q = 1`) with non-vanishing lower-order background
`A_1 = B_1 = (1/2, 1/3, 1/4)`, `q_2 = p_2 = 1/2`, `A_2 = (1/4, -1/5, 1/6) ≠ 0 = B_2`,
`q_3 = 1/3 ≠ 0 = p_3`, proving BOTH:
1. Non-vacuous satisfaction of all hypotheses of the partial-data interior stability theorem
   with strictly positive stability constants `0 < pdConvInteriorLogStabConst 1 (1/4) 1 1 2 k`, AND
2. Genuine `Γ × Γ` DtN separation: there exist admissible `g, h` BOTH satisfying
   `VanishesInaccFace 1` (zero on the entire inaccessible face `x 0 = -1/2`) such that
   `weakConvSchrodDtN (A, q) ≠ weakConvSchrodDtN (B, p)`! -/
theorem concrete_partialData_nonlinear_convection_schrodinger_stability_witness_3D :
    let L : ℝ := 1
    let η : ℝ := 1 / 4
    let M_A : ℝ := 1
    let M_q : ℝ := 1
    let N : ℕ := 2
    let v1 : R3 := !₂[(1 / 2 : ℝ), 1 / 3, 1 / 4]
    let v2 : R3 := !₂[(1 / 4 : ℝ), -1 / 5, 1 / 6]
    let A : ℕ → R3 → R3 := fun k _ => if k = 1 then v1 else if k = 2 then v2 else 0
    let B : ℕ → R3 → R3 := fun k _ => if k = 1 then v1 else 0
    let q : ℕ → R3 → ℝ := fun m _ => if m = 2 then 1 / 2 else if m = 3 then 1 / 3 else 0
    let p : ℕ → R3 → ℝ := fun m _ => if m = 2 then 1 / 2 else 0
    ∃ (hA_c : ∀ j ∈ Finset.Icc 1 N, Continuous (A j))
      (hA_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖A j x‖ ≤ M_A)
      (hB_c : ∀ j ∈ Finset.Icc 1 N, Continuous (B j))
      (hB_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖B j x‖ ≤ M_A)
      (hq_c : ∀ j ∈ Finset.Icc 1 N, Continuous (q (j + 1)))
      (hq_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q (j + 1) x| ≤ M_q)
      (hp_c : ∀ j ∈ Finset.Icc 1 N, Continuous (p (j + 1)))
      (hp_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |p (j + 1) x| ≤ M_q),
      (0 < pdConvInteriorLogStabConst L η M_A M_q N 1 ∧
        0 < pdConvInteriorLogStabConst L η M_A M_q N 2) ∧
      (A 2 0 ≠ B 2 0 ∧ q 3 0 ≠ p 3 0) ∧
      (∃ (g : R3 → ℝ) (hg : ContDiff ℝ 2 g) (_hv_g : VanishesInaccFace L g)
         (hsm : harmLiftC1Norm (L := L) zero_lt_one g hg ≤ convSchrodRadius L M_A M_q N)
         (h : R3 → ℝ) (hh : ContDiff ℝ 2 h) (_hv_h : VanishesInaccFace L h),
         weakConvSchrodDtN (L := L) zero_lt_one zero_le_one zero_le_one N
           hA_c hA_b hq_c hq_b hg hsm (embH1 L zero_lt_one h (hh.of_le (by norm_num))) ≠
         weakConvSchrodDtN (L := L) zero_lt_one zero_le_one zero_le_one N
           hB_c hB_b hp_c hp_b hg hsm (embH1 L zero_lt_one h (hh.of_le (by norm_num)))) := by
  intro L η M_A M_q N v1 v2 A B q p
  have hA_c : ∀ j ∈ Finset.Icc 1 N, Continuous (A j) := fun _ _ => continuous_const
  have hB_c : ∀ j ∈ Finset.Icc 1 N, Continuous (B j) := fun _ _ => continuous_const
  have hq_c : ∀ j ∈ Finset.Icc 1 N, Continuous (q (j + 1)) := fun _ _ => continuous_const
  have hp_c : ∀ j ∈ Finset.Icc 1 N, Continuous (p (j + 1)) := fun _ _ => continuous_const
  have hv1_le : ‖v1‖ ≤ 1 := by
    have hsq : ‖v1‖ ^ 2 ≤ 1 ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Fin.sum_univ_three]
      simp [v1]; norm_num
    exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  have hv2_le : ‖v2‖ ≤ 1 := by
    have hsq : ‖v2‖ ^ 2 ≤ 1 ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Fin.sum_univ_three]
      simp [v2]; norm_num
    exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  have hA_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖A j x‖ ≤ M_A := fun j _ _ _ => by
    dsimp only [A, M_A]; split_ifs <;> [exact hv1_le; exact hv2_le; simp]
  have hB_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖B j x‖ ≤ M_A := fun j _ _ _ => by
    dsimp only [B, M_A]; split_ifs <;> [exact hv1_le; simp]
  have hq_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q (j + 1) x| ≤ M_q := fun j _ _ _ => by
    dsimp only [q, M_q]; split_ifs <;> norm_num
  have hp_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |p (j + 1) x| ≤ M_q := fun j _ _ _ => by
    dsimp only [p, M_q]; split_ifs <;> norm_num
  refine ⟨hA_c, hA_b, hB_c, hB_b, hq_c, hq_b, hp_c, hp_b,
    ⟨pdConvInteriorLogStabConst_pos zero_lt_one (by norm_num : (0 : ℝ) < η)
        zero_le_one zero_le_one N 1,
     pdConvInteriorLogStabConst_pos zero_lt_one (by norm_num : (0 : ℝ) < η)
        zero_le_one zero_le_one N 2⟩,
    ⟨?_, ?_⟩, ?_⟩
  · intro h
    have h0 := congrArg (fun u : R3 => u 0) h
    simp [A, B, v2] at h0
  · simp [q, p]
  · by_contra hno
    push Not at hno
    have huniq := partialData_nonlinear_convection_schrodinger_uniqueness_3D
      (L := L) zero_lt_one zero_le_one zero_le_one N
      hA_c hA_b hB_c hB_b hq_c hq_b hp_c hp_b hno 2 (by decide) 0
      ⟨fun _ => 0, fun j _ => by dsimp only [L]; constructor <;> norm_num, by
        ext j; rw [← sl_inner_b3 j, boxCoordEquiv_inner]; rfl⟩
    have h0 := congrArg (fun u : R3 => u 0) huniq.1
    simp [A, B, v2] at h0

end MathlibExt.Analysis.Scattering.PartialDataNonlinearConvectionStability3D


