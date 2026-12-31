/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib
public import MathlibExt.Analysis.Scattering.FourierH1WeakPairing3D
public import MathlibExt.Analysis.Scattering.HalfSobolevDomainWiring3D
public import MathlibExt.Analysis.Scattering.ScatTensorDefs3D

/-!
# Conversions and density for the tensor-rigidity assembly (rung 4f-C)

The coercivity assembly of rung 4f (`t3-scat-4f/INTERFACE_4F.md`) works on real numbers per box
and takes its inputs from files written with different conventions. This file proves the
conversions between them, each with its factor stated, and the density step.

* **C1, weights.** 4b′ and 4e-op measure `H¹` with `halfWeight 1 ν ^ 2 = 1 + π²|ν|²` (`wSq`,
  `WInt`); SCAT-2b and `FrozenStarOp` with `weightF F ν = F² + 4π²|ν|²` (Mathlib's `𝓕`).
  `halfWeight_one_sq_le_weightF` (`F ≥ 1`) and `weightF_le_max_mul` give
  `1 + π²|ν|² ≤ F² + 4π²|ν|² ≤ max(F², 4) (1 + π²|ν|²)`, so per-box `H¹` norms change by at most
  `max(F, 2)` (`sqrt_integral_weightF_le`). `weightF_eq_coords` is SCAT-2b's coordinate form
  `F² + (2πν₀)² + (2πν₁)² + (2πν₂)²`.
  Controls: `not_weightF_le_sq_mul` (the factor `F²` alone is false) and
  `not_halfWeight_one_sq_le_weightF_zero` (the lower bound needs `F ≥ 1`).
* **C2, real and imaginary parts.** For a complex `g ∈ L²` with
  `|⟨∂ᵥψ, g⟩| ≤ B ‖v‖ ‖ψ‖₂` for complex Schwartz `ψ` (the shape of #1692's `frozenEntry_l2_h1`),
  `Re g` and `Im g` lie in `H1Ball L ‖g‖₂ B` (`h1Ball_re_of_weak`, `h1Ball_im_of_weak`); the
  real `C¹` tests come from `FourierH1WeakPairing3D.abs_integral_le_of_C1_of_smooth`.
  `h1Ball_reOp`, `h1Ball_imOp` give the hypotheses `hKr`, `hKi` of
  `FreezingMultiplierCZ3D.freezing_assembly_entries` verbatim from a complex operator `T` with
  `‖T u‖ ≤ κ ‖u‖` and the weak bound `κ ‖v‖ ‖u‖ ‖ψ‖`.
* **C3, measures.** `integral_measureF_real`: `∫ h dμ_r = ∫ x^{2r-4} h` for `h` vanishing off the
  region; `integral_measureF_le` and `le_integral_measureF` give
  `ρ ∫ h ≤ ∫ h dμ_r ≤ Λ ρ ∫ h` when `ρ ≤ x^{2r-4} ≤ Λ ρ` on the support (the hypothesis `hρ`
  of `scat_korn_glob_loc`); `integral_eq_sum_pou` is the partition step of H-pou
  (`Σ φ_j² = 1` on the support) and `sum_setIntegral_le_mul` the bounded-overlap step of H-ovl.
  `weight_ge_neighbour` is the neighbour ratio H-ovl needs: on any box meeting box `j` (relative
  `x`-width `δ < 1`), `x^{2r-4} ≥ ρⱼ / neighbourΛ δ (2r-4)` with `ρⱼ` box `j`'s lower weight, from
  `x_mem_neighbour` (`(1-δ)²/(1+δ) xⱼ ≤ x ≤ (1+δ)²/(1-δ) xⱼ`; control `not_neighbour_in_one_box`).
* **C5, density.** `exists_contDiff_eLpNorm_sub_le`: for a measure `μ` carried by an open `W`
  (`μ Wᶜ = 0`) and finite on compacts inside `W`, every `g ∈ L²(μ)` is approximated by smooth
  compactly supported `w` with `tsupport w ⊆ W`. `measureF_compl_region` and
  `measureF_lt_top_of_isCompact` instantiate it for `μ_r` and the region
  (`exists_contDiff_eLpNorm_sub_le_measureF`); `μ_r` is not finite on compacts of `ℝ³`
  (the weight blows up at the boundary), so Mathlib's `MemLp.exist_eLpNorm_sub_le` does not
  apply directly.

## Scope

Not here: extending the lower bound of `FrozenStarOp` (#1692) from Schwartz to `C¹_c` fields,
which needs #1692's and #1689's definitions on one branch, and the `H¹` IMS bound H-out
(C4, owned by 4f-A). The convolution and correlation conventions (`G(x - y)` against `K(y - x)`)
are converted by #1692's `frozenNormalKernel_neg`, not on this branch. Mathematics classical;
no novelty claimed.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.TensorRigidityConversions3D

open MeasureTheory Real SchwartzMap LineDeriv Set Filter Topology Metric
open scoped ComplexInnerProductSpace ComplexConjugate ContDiff ENNReal NNReal
open MathlibExt.Analysis.Scattering.FreezingMultiplierCZ3D (H1Ball)
open MathlibExt.Analysis.Scattering.FourierH1WeakPairing3D
open MathlibExt.Analysis.Scattering.HalfSobolevDomainWiring3D (halfWeight wSq WInt)
open MathlibExt.Analysis.Scattering.ScatTensorDefs3D (ScatChart)

/-- Euclidean `ℝ³`. -/
local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- `L²(ℝ³; ℂ)`. -/
local notation "L2" => Lp (α := E3) ℂ 2

/-! ### C1: the two `H¹` weights -/

/-- The weight of SCAT-2b's `h1SobolevNormSq6` and of `FrozenStarOp`: `F² + 4π²|ν|²`. -/
def weightF (F : ℝ) (ν : E3) : ℝ := F ^ 2 + 4 * π ^ 2 * ‖ν‖ ^ 2

theorem halfWeight_one_sq (ν : E3) : halfWeight 1 ν ^ 2 = 1 + π ^ 2 * ‖ν‖ ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- SCAT-2b writes the weight in coordinates: `(2πν₀)² + (2πν₁)² + (2πν₂)² = 4π²|ν|²`. -/
theorem sum_sq_two_pi_mul (ν : E3) :
    (2 * π * ν 0) ^ 2 + (2 * π * ν 1) ^ 2 + (2 * π * ν 2) ^ 2 = 4 * π ^ 2 * ‖ν‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  ring

/-- `weightF` is SCAT-2b's weight as written in `h1SobolevNormSq6`:
`F² + (2πν₀)² + (2πν₁)² + (2πν₂)²`. -/
theorem weightF_eq_coords (F : ℝ) (ν : E3) :
    weightF F ν = F ^ 2 + (2 * π * ν 0) ^ 2 + (2 * π * ν 1) ^ 2 + (2 * π * ν 2) ^ 2 := by
  rw [weightF, add_assoc, add_assoc, ← add_assoc ((2 * π * ν 0) ^ 2), sum_sq_two_pi_mul]

/-- **Lower weight conversion** (`F ≥ 1`): `1 + π²|ν|² ≤ F² + 4π²|ν|²`. -/
theorem halfWeight_one_sq_le_weightF {F : ℝ} (hF : 1 ≤ F) (ν : E3) :
    halfWeight 1 ν ^ 2 ≤ weightF F ν := by
  rw [halfWeight_one_sq, weightF]
  have h1 : 1 ≤ F ^ 2 := by nlinarith
  have hp : 0 ≤ π ^ 2 * ‖ν‖ ^ 2 := by positivity
  linarith

/-- **Upper weight conversion** (every `F`): `F² + 4π²|ν|² ≤ max(F², 4) (1 + π²|ν|²)`. -/
theorem weightF_le_max_mul (F : ℝ) (ν : E3) :
    weightF F ν ≤ max (F ^ 2) 4 * halfWeight 1 ν ^ 2 := by
  rw [halfWeight_one_sq, weightF]
  have hm1 : F ^ 2 ≤ max (F ^ 2) 4 := le_max_left _ _
  have hm4 : 4 ≤ max (F ^ 2) 4 := le_max_right _ _
  have hp : 0 ≤ π ^ 2 * ‖ν‖ ^ 2 := by positivity
  nlinarith

/-- `max(F², 4) = max(F, 2)²` for `F ≥ 0`. -/
theorem max_sq_four {F : ℝ} (hF : 0 ≤ F) : max (F ^ 2) 4 = max F 2 ^ 2 := by
  rcases le_total F 2 with h | h
  · rw [max_eq_right h, max_eq_right (by nlinarith)]; norm_num
  · rw [max_eq_left h, max_eq_left (by nlinarith)]

/-- **Control: the factor cannot be `F²` alone.** At `F = 1` and `|ν| = 1`,
`1 + 4π² > 1 + π²`. -/
theorem not_weightF_le_sq_mul :
    ¬ ∀ ν : E3, weightF 1 ν ≤ 1 ^ 2 * halfWeight 1 ν ^ 2 := by
  intro h
  have := h (EuclideanSpace.single 0 1)
  have hn : ‖(EuclideanSpace.single 0 1 : E3)‖ = 1 := by simp
  rw [halfWeight_one_sq, weightF, hn] at this
  nlinarith [pi_pos]

/-- **Control: the lower conversion needs `F ≥ 1`.** At `F = 0`, `ν = 0` it reads `1 ≤ 0`. -/
theorem not_halfWeight_one_sq_le_weightF_zero :
    ¬ ∀ ν : E3, halfWeight 1 ν ^ 2 ≤ weightF 0 ν := by
  intro h
  have := h 0
  rw [halfWeight_one_sq, weightF] at this
  norm_num at this

theorem measurable_weightF (F : ℝ) : Measurable (weightF F) := by
  unfold weightF; fun_prop

theorem measurable_halfWeight_one_sq : Measurable fun ν : E3 => halfWeight 1 ν ^ 2 := by
  simp_rw [halfWeight_one_sq]; fun_prop

theorem aestronglyMeasurable_weighted {w : E3 → ℝ} (hw : Measurable w) (g : L2) :
    AEStronglyMeasurable (fun ν => w ν * ‖(g : E3 → ℂ) ν‖ ^ 2) volume :=
  hw.aestronglyMeasurable.mul ((Lp.aestronglyMeasurable g).norm.pow 2)

/-- `WInt (halfWeight 1) g` gives the integrability of the `F`-weighted integrand. -/
theorem integrable_weightF_of_wInt (F : ℝ) {g : L2} (hg : WInt (halfWeight 1) g) :
    Integrable fun ν => weightF F ν * ‖(g : E3 → ℂ) ν‖ ^ 2 := by
  refine (hg.const_mul (max (F ^ 2) 4)).mono' (aestronglyMeasurable_weighted
    (measurable_weightF F) g) (Eventually.of_forall fun ν => ?_)
  have h0 : 0 ≤ weightF F ν := by unfold weightF; positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (weightF_le_max_mul F ν) (by positivity)

/-- The integrability of the `F`-weighted integrand gives `WInt (halfWeight 1) g` (`F ≥ 1`). -/
theorem wInt_of_integrable_weightF {F : ℝ} (hF : 1 ≤ F) {g : L2}
    (hg : Integrable fun ν => weightF F ν * ‖(g : E3 → ℂ) ν‖ ^ 2) :
    WInt (halfWeight 1) g := by
  refine hg.mono' (aestronglyMeasurable_weighted measurable_halfWeight_one_sq g)
    (Eventually.of_forall fun ν => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right (halfWeight_one_sq_le_weightF hF ν) (by positivity)

/-- **Integral form, lower** (`F ≥ 1`): `wSq (halfWeight 1) g ≤ ∫ (F² + 4π²|ν|²) |g|²`. -/
theorem wSq_le_integral_weightF {F : ℝ} (hF : 1 ≤ F) {g : L2}
    (hg : Integrable fun ν => weightF F ν * ‖(g : E3 → ℂ) ν‖ ^ 2) :
    wSq (halfWeight 1) g ≤ ∫ ν, weightF F ν * ‖(g : E3 → ℂ) ν‖ ^ 2 :=
  integral_mono_of_nonneg (Eventually.of_forall fun ν => by positivity) hg
    (Eventually.of_forall fun ν =>
      mul_le_mul_of_nonneg_right (halfWeight_one_sq_le_weightF hF ν) (by positivity))

/-- **Integral form, upper**: `∫ (F² + 4π²|ν|²) |g|² ≤ max(F², 4) · wSq (halfWeight 1) g`. -/
theorem integral_weightF_le (F : ℝ) {g : L2} (hg : WInt (halfWeight 1) g) :
    ∫ ν, weightF F ν * ‖(g : E3 → ℂ) ν‖ ^ 2 ≤ max (F ^ 2) 4 * wSq (halfWeight 1) g := by
  rw [wSq, ← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun ν => ?_) (hg.const_mul _)
    (Eventually.of_forall fun ν => ?_)
  · have : 0 ≤ weightF F ν := by unfold weightF; positivity
    positivity
  · simp only
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (weightF_le_max_mul F ν) (by positivity)

/-- **Norm form** (`F ≥ 0`): the `F`-weighted `H¹` norm is at most `max(F, 2)` times the
`halfWeight 1` norm. -/
theorem sqrt_integral_weightF_le {F : ℝ} (hF : 0 ≤ F) {g : L2} (hg : WInt (halfWeight 1) g) :
    √(∫ ν, weightF F ν * ‖(g : E3 → ℂ) ν‖ ^ 2) ≤ max F 2 * √(wSq (halfWeight 1) g) := by
  have h := integral_weightF_le F hg
  rw [max_sq_four hF] at h
  have hm : 0 ≤ max F 2 := le_max_of_le_right zero_le_two
  calc √(∫ ν, weightF F ν * ‖(g : E3 → ℂ) ν‖ ^ 2) ≤ √(max F 2 ^ 2 * wSq (halfWeight 1) g) :=
        Real.sqrt_le_sqrt h
    _ = max F 2 * √(wSq (halfWeight 1) g) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hm]

/-! ### C2: real and imaginary parts of a complex weak bound -/

/-- The real part of a complex `L²` function. -/
def reL2 (g : L2) : E3 → ℝ := fun x => ((g : E3 → ℂ) x).re

/-- The imaginary part of a complex `L²` function. -/
def imL2 (g : L2) : E3 → ℝ := fun x => ((g : E3 → ℂ) x).im

theorem memLp_reL2 (g : L2) : MemLp (reL2 g) 2 := (Lp.memLp g).re

theorem memLp_imL2 (g : L2) : MemLp (imL2 g) 2 := (Lp.memLp g).im

theorem integrable_norm_sq_L2 (g : L2) : Integrable fun x => ‖(g : E3 → ℂ) x‖ ^ 2 :=
  (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).1 (Lp.memLp g)

/-- `√(∫ (Re g)²) ≤ ‖g‖₂`. -/
theorem sqrt_integral_reL2_sq_le (g : L2) : √(∫ x, reL2 g x ^ 2) ≤ ‖g‖ := by
  rw [← Real.sqrt_sq (norm_nonneg g), norm_sq_L2]
  refine Real.sqrt_le_sqrt (integral_mono (memLp_reL2 g).integrable_sq (integrable_norm_sq_L2 g)
    fun x => ?_)
  rw [reL2, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2

/-- `√(∫ (Im g)²) ≤ ‖g‖₂`. -/
theorem sqrt_integral_imL2_sq_le (g : L2) : √(∫ x, imL2 g x ^ 2) ≤ ‖g‖ := by
  rw [← Real.sqrt_sq (norm_nonneg g), norm_sq_L2]
  refine Real.sqrt_le_sqrt (integral_mono (memLp_imL2 g).integrable_sq (integrable_norm_sq_L2 g)
    fun x => ?_)
  rw [imL2, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2

/-- Pairing a real smooth test with a complex `g`: the real part is `∫ (Re g) ∂ᵥφ`. -/
theorem re_inner_lineDeriv (g : L2) {φ : E3 → ℝ} (hc : HasCompactSupport φ)
    (hs : ContDiff ℝ ∞ φ) (v : E3) :
    (⟪(∂_{v} (schwartzOfReal hc hs)).toLp 2, g⟫).re = ∫ x, reL2 g x * fderiv ℝ φ x v := by
  rw [MeasureTheory.L2.inner_def, ← RCLike.re_to_complex, ← integral_re (L2.integrable_inner _ g)]
  refine integral_congr_ae ?_
  filter_upwards [(∂_{v} (schwartzOfReal hc hs)).coeFn_toLp 2 volume] with x h1
  rw [h1, lineDeriv_schwartzOfReal, reL2]
  simp [inner, Complex.conj_ofReal, mul_comm]

/-- Pairing a real smooth test with a complex `g`: the imaginary part is `∫ (Im g) ∂ᵥφ`. -/
theorem im_inner_lineDeriv (g : L2) {φ : E3 → ℝ} (hc : HasCompactSupport φ)
    (hs : ContDiff ℝ ∞ φ) (v : E3) :
    (⟪(∂_{v} (schwartzOfReal hc hs)).toLp 2, g⟫).im = ∫ x, imL2 g x * fderiv ℝ φ x v := by
  rw [MeasureTheory.L2.inner_def, ← RCLike.im_to_complex, ← integral_im (L2.integrable_inner _ g)]
  refine integral_congr_ae ?_
  filter_upwards [(∂_{v} (schwartzOfReal hc hs)).coeFn_toLp 2 volume] with x h1
  rw [h1, lineDeriv_schwartzOfReal, imL2]
  simp [inner, Complex.conj_ofReal, mul_comm]

/-- **Re / Im to `H1Ball`.** If `|⟨∂ᵥψ, g⟩| ≤ B ‖v‖ ‖ψ‖₂` for every complex Schwartz `ψ`, then
`Re g ∈ H1Ball L ‖g‖₂ B`. -/
theorem h1Ball_re_of_weak {L A B : ℝ} (g : L2) (hA : ‖g‖ ≤ A)
    (hW : ∀ (v : E3) (ψ : 𝓢(E3, ℂ)), ‖⟪(∂_{v} ψ).toLp 2, g⟫‖ ≤ B * ‖v‖ * ‖ψ.toLp 2‖) :
    H1Ball L A B (reL2 g) := by
  refine ⟨(memLp_reL2 g).restrict _, ((sqrt_setIntegral_ball_le (memLp_reL2 g)).trans
    (sqrt_integral_reL2_sq_le g)).trans hA, fun φ hφ hsupp v => ?_⟩
  refine abs_integral_le_of_C1_of_smooth (memLp_reL2 g) (fun ϕ hc hs => ?_) hφ
    (hasCompactSupport_of_tsupport_subset_ball hsupp)
  rw [← re_inner_lineDeriv g hc hs v, ← norm_toLp_schwartzOfReal hc hs]
  exact (Complex.abs_re_le_norm _).trans (hW v _)

/-- **Re / Im to `H1Ball`**, imaginary part. -/
theorem h1Ball_im_of_weak {L A B : ℝ} (g : L2) (hA : ‖g‖ ≤ A)
    (hW : ∀ (v : E3) (ψ : 𝓢(E3, ℂ)), ‖⟪(∂_{v} ψ).toLp 2, g⟫‖ ≤ B * ‖v‖ * ‖ψ.toLp 2‖) :
    H1Ball L A B (imL2 g) := by
  refine ⟨(memLp_imL2 g).restrict _, ((sqrt_setIntegral_ball_le (memLp_imL2 g)).trans
    (sqrt_integral_imL2_sq_le g)).trans hA, fun φ hφ hsupp v => ?_⟩
  refine abs_integral_le_of_C1_of_smooth (memLp_imL2 g) (fun ϕ hc hs => ?_) hφ
    (hasCompactSupport_of_tsupport_subset_ball hsupp)
  rw [← im_inner_lineDeriv g hc hs v, ← norm_toLp_schwartzOfReal hc hs]
  exact (Complex.abs_im_le_norm _).trans (hW v _)

/-- `‖↑w‖₂ = √(∫ w²)` for a real `w ∈ L²`. -/
theorem norm_toL2C {w : E3 → ℝ} (hw : MemLp w 2) : ‖toL2C hw‖ = √(∫ x, w x ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_L2]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [(hw.ofReal (K := ℂ)).coeFn_toLp] with x h
  rw [toL2C, h]
  simp [sq_abs]

open Classical in
/-- The real operator `w ↦ Re (T ↑w)` (zero off `L²`), an entry `Kr a a'` of
`freezing_assembly_entries`. -/
def reOp (T : L2 → L2) (w : E3 → ℝ) : E3 → ℝ :=
  if hw : MemLp w 2 then reL2 (T (toL2C hw)) else 0

open Classical in
/-- The real operator `w ↦ Im (T ↑w)` (zero off `L²`). -/
def imOp (T : L2 → L2) (w : E3 → ℝ) : E3 → ℝ :=
  if hw : MemLp w 2 then imL2 (T (toL2C hw)) else 0

/-- **`hKr` of `freezing_assembly_entries`** from a complex operator with the bounds of #1692's
`frozenEntry_l2_h1`: `‖T u‖ ≤ κ ‖u‖` and `|⟨∂ᵥψ, T u⟩| ≤ κ ‖v‖ ‖u‖ ‖ψ‖₂`. -/
theorem h1Ball_reOp {L κ : ℝ} {T : L2 → L2} (hT0 : ∀ u, ‖T u‖ ≤ κ * ‖u‖)
    (hTW : ∀ u (v : E3) (ψ : 𝓢(E3, ℂ)), ‖⟪(∂_{v} ψ).toLp 2, T u⟫‖ ≤ κ * ‖v‖ * ‖u‖ * ‖ψ.toLp 2‖)
    (w : E3 → ℝ) (hw : MemLp w 2) :
    H1Ball L (κ * √(∫ x, w x ^ 2)) (κ * √(∫ x, w x ^ 2)) (reOp T w) := by
  simp only [reOp, hw, ↓reduceDIte]
  rw [← norm_toL2C hw]
  exact h1Ball_re_of_weak _ (hT0 _) fun v ψ => (hTW _ v ψ).trans_eq (by ring)

/-- **`hKi` of `freezing_assembly_entries`**, imaginary part. -/
theorem h1Ball_imOp {L κ : ℝ} {T : L2 → L2} (hT0 : ∀ u, ‖T u‖ ≤ κ * ‖u‖)
    (hTW : ∀ u (v : E3) (ψ : 𝓢(E3, ℂ)), ‖⟪(∂_{v} ψ).toLp 2, T u⟫‖ ≤ κ * ‖v‖ * ‖u‖ * ‖ψ.toLp 2‖)
    (w : E3 → ℝ) (hw : MemLp w 2) :
    H1Ball L (κ * √(∫ x, w x ^ 2)) (κ * √(∫ x, w x ^ 2)) (imOp T w) := by
  simp only [imOp, hw, ↓reduceDIte]
  rw [← norm_toL2C hw]
  exact h1Ball_im_of_weak _ (hT0 _) fun v ψ => (hTW _ v ψ).trans_eq (by ring)

/-! ### C3: measures -/

section Measures

variable (ch : ScatChart)

/-- `∫ h dμ_r = ∫ x^{2r-4} h` for a real `h` vanishing off the region. -/
theorem integral_measureF_real (r : ℝ) {h : E3 → ℝ} (h0 : ∀ z ∉ ch.region, h z = 0) :
    ∫ z, h z ∂ch.measureF r = ∫ z, ch.weight r z * h z := by
  rw [ScatChart.measureF, integral_withDensity_eq_integral_smul (ch.measurable_dens r)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ ch.region
  · simp only [ScatChart.dens, indicator_of_mem hz, NNReal.smul_def, Real.coe_toNNReal _
      (ch.weight_pos r hz).le, smul_eq_mul]
  · simp [h0 z hz]

/-- **Measure ratio, upper.** If `h ≥ 0` vanishes off `S ⊆ region` and `x^{2r-4} ≤ Λ ρ` on `S`,
then `∫ h dμ_r ≤ Λ ρ ∫ h`. -/
theorem integral_measureF_le (r : ℝ) {S : Set E3} (hS : S ⊆ ch.region) {ρ Λ : ℝ}
    {h : E3 → ℝ} (hh0 : ∀ z, 0 ≤ h z) (hS0 : ∀ z ∉ S, h z = 0)
    (hup : ∀ z ∈ S, ch.weight r z ≤ Λ * ρ) (hint : Integrable h) :
    ∫ z, h z ∂ch.measureF r ≤ Λ * ρ * ∫ z, h z := by
  rw [integral_measureF_real ch r fun z hz => hS0 z fun h' => hz (hS h'), ← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun z => ?_) (hint.const_mul _)
    (Eventually.of_forall fun z => ?_)
  · by_cases hz : z ∈ S
    · exact mul_nonneg (ch.weight_pos r (hS hz)).le (hh0 z)
    · simp [hS0 z hz]
  · by_cases hz : z ∈ S
    · exact mul_le_mul_of_nonneg_right (hup z hz) (hh0 z)
    · simp [hS0 z hz]

/-- **Measure ratio, lower.** If `h ≥ 0` vanishes off `S ⊆ region` and `ρ ≤ x^{2r-4}` on `S`,
then `ρ ∫ h ≤ ∫ h dμ_r`. -/
theorem le_integral_measureF (r : ℝ) {S : Set E3} (hS : S ⊆ ch.region) {ρ : ℝ}
    {h : E3 → ℝ} (hh0 : ∀ z, 0 ≤ h z) (hS0 : ∀ z ∉ S, h z = 0)
    (hlo : ∀ z ∈ S, ρ ≤ ch.weight r z) (hint : Integrable h)
    (hintw : Integrable fun z => ch.weight r z * h z) :
    ρ * ∫ z, h z ≤ ∫ z, h z ∂ch.measureF r := by
  rw [integral_measureF_real ch r fun z hz => hS0 z fun h' => hz (hS h'), ← integral_const_mul]
  refine integral_mono (hint.const_mul _) hintw fun z => ?_
  by_cases hz : z ∈ S
  · exact mul_le_mul_of_nonneg_right (hlo z hz) (hh0 z)
  · simp [hS0 z hz]

end Measures

/-- **Partition step of H-pou.** If `Σ_{j ∈ s} φ_j² = 1` wherever `h ≠ 0`, then
`∫ h = Σ_{j ∈ s} ∫ φ_j² h` (any measure). -/
theorem integral_eq_sum_pou {ι : Type*} (s : Finset ι) (φ : ι → E3 → ℝ) {μ : Measure E3}
    {h : E3 → ℝ} (hsum : ∀ z, h z ≠ 0 → ∑ j ∈ s, φ j z ^ 2 = 1)
    (hint : ∀ j ∈ s, Integrable (fun z => φ j z ^ 2 * h z) μ) :
    ∫ z, h z ∂μ = ∑ j ∈ s, ∫ z, φ j z ^ 2 * h z ∂μ := by
  rw [← integral_finsetSum s hint]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  by_cases hz : h z = 0
  · simp [hz]
  · simp only
    rw [← Finset.sum_mul, hsum z hz, one_mul]

/-- **Bounded-overlap step of H-ovl.** If every point lies in at most `M` of the sets `N_j`
(`j ∈ s`) and `h ≥ 0`, then `Σ_{j ∈ s} ∫_{N_j} h ≤ M ∫ h` (any measure). -/
theorem sum_setIntegral_le_mul {ι : Type*} (s : Finset ι) (N : ι → Set E3)
    (hN : ∀ j, MeasurableSet (N j)) {μ : Measure E3} {M : ℝ}
    (hM : ∀ z, ∑ j ∈ s, (N j).indicator (fun _ => (1 : ℝ)) z ≤ M)
    {h : E3 → ℝ} (hh0 : ∀ z, 0 ≤ h z) (hint : Integrable h μ) :
    ∑ j ∈ s, ∫ z in N j, h z ∂μ ≤ M * ∫ z, h z ∂μ := by
  simp_rw [← integral_indicator (hN _)]
  rw [← integral_finsetSum s fun j _ => hint.indicator (hN j), ← integral_const_mul]
  have hM0 : ∀ z, ∑ j ∈ s, (N j).indicator h z = (∑ j ∈ s, (N j).indicator
      (fun _ => (1 : ℝ)) z) * h z := by
    intro z
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hz : z ∈ N j <;> simp [hz]
  refine integral_mono (integrable_finsetSum s fun j _ => hint.indicator (hN j))
    (hint.const_mul _) fun z => ?_
  rw [hM0]
  exact mul_le_mul_of_nonneg_right (hM z) (hh0 z)

/-! ### C3′: the neighbour weight ratio (for H-ovl) -/

/-- `t^e ≥ min(lo^e, hi^e)` for `t ∈ [lo, hi]`, `lo > 0`, any real exponent `e`. -/
theorem min_rpow_le_rpow {lo hi t e : ℝ} (hlo : 0 < lo) (h1 : lo ≤ t) (h2 : t ≤ hi) :
    min (lo ^ e) (hi ^ e) ≤ t ^ e := by
  rcases le_total 0 e with he | he
  · exact (min_le_left _ _).trans (Real.rpow_le_rpow hlo.le h1 he)
  · exact (min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos (hlo.trans_le h1) h2 he)

/-- **Whitney neighbour comparability.** Boxes with relative `x`-width `δ < 1`: if `w` lies in
box `j` and box `j'` (`|x w - xⱼ| ≤ δ xⱼ`, `|x w - xⱼ'| ≤ δ xⱼ'`) and `z` lies in box `j'`, then
`(1-δ)²/(1+δ) · xⱼ ≤ x z ≤ (1+δ)²/(1-δ) · xⱼ`. -/
theorem x_mem_neighbour {δ xj xj' xw xz : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hxj : 0 < xj)
    (hw : |xw - xj| ≤ δ * xj) (hw' : |xw - xj'| ≤ δ * xj') (hz : |xz - xj'| ≤ δ * xj') :
    (1 - δ) ^ 2 / (1 + δ) * xj ≤ xz ∧ xz ≤ (1 + δ) ^ 2 / (1 - δ) * xj := by
  obtain ⟨hw1, hw2⟩ := abs_le.1 hw
  obtain ⟨hw1', hw2'⟩ := abs_le.1 hw'
  obtain ⟨hz1, hz2⟩ := abs_le.1 hz
  have h1δ : 0 < 1 - δ := by linarith
  have h1δ' : 0 < 1 + δ := by linarith
  have hxw : (1 - δ) * xj ≤ xw := by linarith
  have hxj' : 0 < xj' := by nlinarith
  -- `xⱼ'` against `xⱼ`
  have hlo' : (1 - δ) * xj ≤ (1 + δ) * xj' := by linarith
  have hhi' : (1 - δ) * xj' ≤ (1 + δ) * xj := by linarith
  constructor
  · rw [div_mul_eq_mul_div, div_le_iff₀ h1δ']
    have : (1 - δ) * xj' ≤ xz := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hlo' h1δ.le]
  · rw [div_mul_eq_mul_div, le_div_iff₀ h1δ]
    have : xz ≤ (1 + δ) * xj' := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hhi' h1δ'.le]

/-- The neighbour ratio `Λ'(δ, e) = max((1-δ)^e, (1+δ)^e) / min(lo^e, hi^e)` with
`lo = (1-δ)²/(1+δ)`, `hi = (1+δ)²/(1-δ)`: the weight `x^e` on any box meeting box `j` is at least
`ρⱼ / Λ'`, where `ρⱼ = min(((1-δ)xⱼ)^e, ((1+δ)xⱼ)^e)` is box `j`'s lower weight (the `ρlo` that
`polar_korn_partition` feeds to `scat_korn_glob_loc`; `δ = 1/34` there). -/
def neighbourΛ (δ e : ℝ) : ℝ :=
  max ((1 - δ) ^ e) ((1 + δ) ^ e) /
    min (((1 - δ) ^ 2 / (1 + δ)) ^ e) (((1 + δ) ^ 2 / (1 - δ)) ^ e)

theorem neighbourΛ_pos {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (e : ℝ) : 0 < neighbourΛ δ e := by
  have h1δ : 0 < 1 - δ := by linarith
  have h1δ' : 0 < 1 + δ := by linarith
  unfold neighbourΛ
  refine div_pos (lt_max_of_lt_left (Real.rpow_pos_of_pos h1δ _)) (lt_min ?_ ?_) <;>
    exact Real.rpow_pos_of_pos (by positivity) _

/-- **Neighbour weight ratio (real form).** In the setting of `x_mem_neighbour`, with `xz > 0`,
`ρⱼ / Λ'(δ, e) ≤ xz ^ e` for `ρⱼ = min(((1-δ)xⱼ)^e, ((1+δ)xⱼ)^e)`. -/
theorem rpow_ge_neighbour {δ e xj xj' xw xz : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hxj : 0 < xj)
    (hw : |xw - xj| ≤ δ * xj) (hw' : |xw - xj'| ≤ δ * xj') (hz : |xz - xj'| ≤ δ * xj') :
    min (((1 - δ) * xj) ^ e) (((1 + δ) * xj) ^ e) / neighbourΛ δ e ≤ xz ^ e := by
  have h1δ : 0 < 1 - δ := by linarith
  have h1δ' : 0 < 1 + δ := by linarith
  obtain ⟨hz1, hz2⟩ := x_mem_neighbour hδ0 hδ1 hxj hw hw' hz
  have hlo : 0 < (1 - δ) ^ 2 / (1 + δ) := by positivity
  set m := min (((1 - δ) ^ 2 / (1 + δ)) ^ e) (((1 + δ) ^ 2 / (1 - δ)) ^ e) with hm
  set M := max ((1 - δ) ^ e) ((1 + δ) ^ e) with hM
  have hm0 : 0 < m := lt_min (Real.rpow_pos_of_pos hlo _) (Real.rpow_pos_of_pos (by positivity) _)
  have hM0 : 0 < M := lt_max_of_lt_left (Real.rpow_pos_of_pos h1δ _)
  have hxje : 0 < xj ^ e := Real.rpow_pos_of_pos hxj _
  -- `xz / xⱼ ∈ [lo, hi]`
  have ht := min_rpow_le_rpow (e := e) hlo ((le_div_iff₀ hxj).2 hz1) ((div_le_iff₀ hxj).2 hz2)
  have hxz0 : 0 ≤ xz := (mul_pos hlo hxj).le.trans hz1
  rw [Real.div_rpow hxz0 hxj.le, le_div_iff₀ hxje] at ht
  -- `ρⱼ ≤ M xⱼ^e`
  have hρ : min (((1 - δ) * xj) ^ e) (((1 + δ) * xj) ^ e) ≤ M * xj ^ e := by
    rw [Real.mul_rpow h1δ.le hxj.le]
    exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hxje.le)
  unfold neighbourΛ
  rw [← hm, ← hM, div_div_eq_mul_div, div_le_iff₀ hM0]
  calc min (((1 - δ) * xj) ^ e) (((1 + δ) * xj) ^ e) * m ≤ M * xj ^ e * m :=
        mul_le_mul_of_nonneg_right hρ hm0.le
    _ = M * (m * xj ^ e) := by ring
    _ ≤ M * xz ^ e := mul_le_mul_of_nonneg_left ht hM0.le
    _ = xz ^ e * M := mul_comm _ _

/-- **Neighbour weight ratio for `μ_r`.** If `w` lies in box `j` and in box `j'`
(`|x w - xⱼ| ≤ δ xⱼ`, `|x w - xⱼ'| ≤ δ xⱼ'`, `δ < 1`), then on box `j'` the weight is at least
`ρⱼ / Λ'(δ, 2r - 4)`: the hypothesis `hlo` of `le_integral_measureF` with `S = nbrs j`. -/
theorem weight_ge_neighbour (ch : ScatChart) (r : ℝ) {δ xj xj' : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hxj : 0 < xj) {w z : E3} (hw : |ch.x w - xj| ≤ δ * xj) (hw' : |ch.x w - xj'| ≤ δ * xj')
    (hz : |ch.x z - xj'| ≤ δ * xj') :
    min (((1 - δ) * xj) ^ (2 * r - 4)) (((1 + δ) * xj) ^ (2 * r - 4)) /
      neighbourΛ δ (2 * r - 4) ≤ ch.weight r z :=
  rpow_ge_neighbour hδ0 hδ1 hxj hw hw' hz

/-- **Control: a neighbour box is not inside box `j`'s weight range.** At `δ = 1/2`, `xⱼ = 1`,
a neighbour point has `x = 1/6 < (1 - δ) xⱼ` (and `1/6 = (1-δ)²/(1+δ)`, so `x_mem_neighbour` is
sharp there): box `j`'s own lower bound cannot be used on its neighbours. -/
theorem not_neighbour_in_one_box :
    ¬ ∀ xj' xw xz : ℝ, |xw - 1| ≤ 1 / 2 * 1 → |xw - xj'| ≤ 1 / 2 * xj' →
      |xz - xj'| ≤ 1 / 2 * xj' → min ((1 - 1 / 2) * (1 : ℝ)) ((1 + 1 / 2) * 1) ≤ xz := by
  intro h
  have := h (1 / 3) (1 / 2) (1 / 6) (by norm_num [abs_le]) (by norm_num [abs_le])
    (by norm_num [abs_le])
  norm_num at this

/-! ### C5: density of smooth compactly supported fields -/

section Density

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The compact exhaustion `K_n = F_n ∩ closedBall 0 n` of an open `W`. -/
theorem exists_compact_exhaustion {W : Set E3} (hW : IsOpen W) :
    ∃ K : ℕ → Set E3, (∀ n, IsCompact (K n)) ∧ (∀ n, K n ⊆ W) ∧ (⋃ n, K n) = W ∧ Monotone K := by
  obtain ⟨F, hFc, hFW, hFU, hFm⟩ := hW.exists_iUnion_isClosed
  refine ⟨fun n => F n ∩ closedBall 0 n, fun n => (isCompact_closedBall 0 _).inter_left (hFc n),
    fun n => inter_subset_left.trans (hFW n), ?_, fun m n hmn => inter_subset_inter (hFm hmn)
      (closedBall_subset_closedBall (by exact_mod_cast hmn))⟩
  refine Subset.antisymm (iUnion_subset fun n => inter_subset_left.trans (hFW n)) fun z hz => ?_
  rw [← hFU, mem_iUnion] at hz
  obtain ⟨m, hm⟩ := hz
  obtain ⟨k, hk⟩ := exists_nat_ge ‖z‖
  refine mem_iUnion.2 ⟨max m k, hFm (le_max_left _ _) hm, ?_⟩
  rw [mem_closedBall, dist_zero_right]
  exact hk.trans (by exact_mod_cast le_max_right m k)

omit [NormedSpace ℝ G] in
/-- The tail `‖1_{Kₙᶜ} g‖₂ → 0` along a compact exhaustion of a set carrying `μ`. -/
theorem tendsto_eLpNorm_indicator_compl {μ : Measure E3} {W : Set E3} (hμW : μ Wᶜ = 0)
    {K : ℕ → Set E3} (hKm : ∀ n, MeasurableSet (K n)) (hKU : (⋃ n, K n) = W) (hmono : Monotone K)
    {g : E3 → G} (hg : MemLp g 2 μ) :
    Tendsto (fun n => eLpNorm ((K n)ᶜ.indicator g) 2 μ) atTop (𝓝 0) := by
  have hmeas : ∀ n, AEStronglyMeasurable ((K n)ᶜ.indicator g) μ := fun n =>
    hg.aestronglyMeasurable.indicator (hKm n).compl
  have hrw : ∀ n, eLpNorm ((K n)ᶜ.indicator g) 2 μ =
      (∫⁻ x, ‖(K n)ᶜ.indicator g x‖ₑ ^ (2 : ℝ≥0∞).toReal ∂μ) ^ (1 / (2 : ℝ≥0∞).toReal) :=
    fun n => eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top (hmeas n)
  simp_rw [hrw]
  have hI : Tendsto (fun n => ∫⁻ x, ‖(K n)ᶜ.indicator g x‖ₑ ^ (2 : ℝ≥0∞).toReal ∂μ) atTop
      (𝓝 0) := by
    have hfin : ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ≥0∞).toReal ∂μ ≠ ⊤ :=
      (lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
        hg.eLpNorm_lt_top).ne
    have h0 : (0 : ℝ≥0∞) = ∫⁻ _, 0 ∂μ := lintegral_zero.symm
    rw [h0]
    refine tendsto_lintegral_of_dominated_convergence' (fun x => ‖g x‖ₑ ^ (2 : ℝ≥0∞).toReal)
      (fun n => (hmeas n).eNorm.pow_const _)
      (fun n => Eventually.of_forall fun x => ?_) hfin ?_
    · dsimp only
      by_cases hx : x ∈ (K n)ᶜ
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx]; simp
    · have hW : ∀ᵐ x ∂μ, x ∈ W := by
        rw [ae_iff]; exact hμW
      filter_upwards [hW] with x hx
      rw [← hKU, mem_iUnion] at hx
      obtain ⟨m, hm⟩ := hx
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop m] with n hn
      rw [indicator_of_notMem (not_not.2 (hmono hn hm))]
      simp
  have hc := (ENNReal.continuous_rpow_const (y := 1 / (2 : ℝ≥0∞).toReal)).tendsto 0
  rw [ENNReal.zero_rpow_of_pos (by norm_num)] at hc
  exact hc.comp hI

/-- **Density (C5).** Let `μ` be carried by an open `W` (`μ Wᶜ = 0`) and finite on compacts inside
`W`. Every `g ∈ L²(μ)` is approximated by smooth compactly supported `w` with `tsupport w ⊆ W`:
`‖g - w‖_{L²(μ)} ≤ ε`. -/
theorem exists_contDiff_eLpNorm_sub_le {μ : Measure E3} {W : Set E3} (hW : IsOpen W)
    (hμW : μ Wᶜ = 0) (hfin : ∀ K, IsCompact K → K ⊆ W → μ K < ⊤) {g : E3 → G}
    (hg : MemLp g 2 μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ w : E3 → G, HasCompactSupport w ∧ ContDiff ℝ ∞ w ∧ tsupport w ⊆ W ∧
      eLpNorm (g - w) 2 μ ≤ ENNReal.ofReal ε := by
  obtain ⟨K, hKc, hKW, hKU, hKm⟩ := exists_compact_exhaustion hW
  have hε2 : 0 < ε / 2 := half_pos hε
  -- a compact `Kₙ` carrying `g` up to `ε / 2`
  obtain ⟨n, hn⟩ := ((tendsto_order.1 (tendsto_eLpNorm_indicator_compl hμW
    (fun n => (hKc n).isClosed.measurableSet) hKU hKm hg)).2 _
    (ENNReal.ofReal_pos.2 hε2)).exists
  set Kn := K n
  have hKnm : MeasurableSet Kn := (hKc n).isClosed.measurableSet
  -- an open `V` with `Kₙ ⊆ V`, `closure V ⊆ W` compact
  obtain ⟨V, hVo, hKV, hVW, hVc⟩ := exists_open_between_and_isCompact_closure (hKc n) hW (hKW n)
  -- approximate `1_{Kₙ} g` in the finite measure `μ` on `closure V`
  set μC := μ.restrict (closure V)
  have : IsFiniteMeasure μC := isFiniteMeasure_restrict.2 (hfin _ hVc hVW).ne
  have hg1 : MemLp (Kn.indicator g) 2 μC := (MemLp.indicator hKnm.nullMeasurableSet hg).restrict _
  obtain ⟨h, hhc, hhs, hh⟩ := hg1.exist_eLpNorm_sub_le ENNReal.ofNat_ne_top one_le_two hε2
  -- a smooth cut-off `χ = 1` on `Kₙ`, supported in `V`
  obtain ⟨χ, hχs, hχr, hχsupp, hχ1⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) hVo (hKc n).isClosed hKV
  have hχts : tsupport χ ⊆ closure V := by rw [tsupport, hχsupp]
  have hχc : HasCompactSupport χ := hVc.of_isClosed_subset (isClosed_tsupport χ) hχts
  have hχb : ∀ z, ‖χ z‖ ≤ 1 := fun z => by
    have := hχr (mem_range_self z)
    rw [Real.norm_eq_abs, abs_of_nonneg this.1]; exact this.2
  refine ⟨fun z => χ z • h z, hχc.smul_right, hχs.smul hhs,
    (tsupport_smul_subset_left _ _).trans (hχts.trans hVW), ?_⟩
  -- `g - χ h = 1_{Kₙᶜ} g + χ (1_{Kₙ} g - h)`
  have hsplit : g - (fun z => χ z • h z) =
      (Kn)ᶜ.indicator g + fun z => χ z • (Kn.indicator g - h) z := by
    funext z
    simp only [Pi.sub_apply, Pi.add_apply, smul_sub]
    by_cases hz : z ∈ Kn
    · rw [indicator_of_notMem (not_not.2 hz), indicator_of_mem hz, (hχ1 z).1 hz]
      simp only [one_smul, zero_add]
    · rw [indicator_of_mem hz, indicator_of_notMem hz]
      simp only [smul_zero, zero_sub]
      abel
  have hm2 : AEStronglyMeasurable (fun z => χ z • (Kn.indicator g - h) z) μ :=
    hχs.continuous.aestronglyMeasurable.smul
      ((hg.aestronglyMeasurable.indicator hKnm).sub hhs.continuous.aestronglyMeasurable)
  have hsupp2 : (fun z => χ z • (Kn.indicator g - h) z).support ⊆ closure V := fun z hz => by
    refine hχts (subset_tsupport _ ?_)
    intro h0; exact hz (by simp [h0])
  have h2 : eLpNorm (fun z => χ z • (Kn.indicator g - h) z) 2 μ ≤ ENNReal.ofReal (ε / 2) := by
    rw [← eLpNorm_restrict_eq_of_support_subset hm2 hsupp2]
    refine (eLpNorm_mono hm2.restrict fun z => ?_).trans hh
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hχb z)
  rw [hsplit]
  refine (eLpNorm_add_le one_le_two).trans ?_
  calc eLpNorm (Knᶜ.indicator g) 2 μ + eLpNorm (fun z => χ z • (Kn.indicator g - h) z) 2 μ
      ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add hn.le h2
    _ = ENNReal.ofReal ε := by rw [← ENNReal.ofReal_add hε2.le hε2.le, add_halves]

variable (ch : ScatChart)

/-- `μ_r` is carried by the region. -/
theorem measureF_compl_region (r : ℝ) : ch.measureF r ch.regionᶜ = 0 := by
  rw [ScatChart.measureF, withDensity_apply _ ch.isOpen_region.measurableSet.compl]
  refine (setLIntegral_eq_zero_iff ch.isOpen_region.measurableSet.compl
    (ch.measurable_dens r).coe_nnreal_ennreal).2 (Eventually.of_forall fun z hz => ?_)
  simp [ScatChart.dens, indicator_of_notMem hz]

/-- `μ_r` is finite on compacts inside the region (the weight is continuous there). -/
theorem measureF_lt_top_of_isCompact (r : ℝ) {K : Set E3} (hK : IsCompact K)
    (hKr : K ⊆ ch.region) : ch.measureF r K < ⊤ := by
  have hcont : ContinuousOn (ch.weight r) ch.region :=
    ch.contDiffOn_x.continuousOn.rpow_const fun z hz => Or.inl (ch.x_pos z hz).ne'
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hcont.mono hKr)
  rw [ScatChart.measureF, withDensity_apply _ hK.isClosed.measurableSet]
  calc ∫⁻ z in K, (ch.dens r z : ℝ≥0∞) ≤ ∫⁻ _ in K, ENNReal.ofReal C := by
        refine setLIntegral_mono measurable_const fun z hz => ?_
        rw [ScatChart.dens, indicator_of_mem (hKr hz)]
        change ((ch.weight r z).toNNReal : ℝ≥0∞) ≤ (C.toNNReal : ℝ≥0∞)
        refine ENNReal.coe_le_coe.2 ?_
        have := hC z hz
        rw [Real.norm_eq_abs] at this
        exact Real.toNNReal_le_toNNReal ((le_abs_self _).trans this)
    _ < ⊤ := by
        rw [setLIntegral_const]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top

/-- **Density for `L2F` (C5).** Every `g ∈ L²(μ_r)` is approximated by smooth compactly supported
fields supported in the region. -/
theorem exists_contDiff_eLpNorm_sub_le_measureF (r : ℝ) {g : E3 → G}
    (hg : MemLp g 2 (ch.measureF r)) {ε : ℝ} (hε : 0 < ε) :
    ∃ w : E3 → G, HasCompactSupport w ∧ ContDiff ℝ ∞ w ∧ tsupport w ⊆ ch.region ∧
      eLpNorm (g - w) 2 (ch.measureF r) ≤ ENNReal.ofReal ε :=
  exists_contDiff_eLpNorm_sub_le ch.isOpen_region (measureF_compl_region ch r)
    (fun _ hK hKr => measureF_lt_top_of_isCompact ch r hK hKr) hg hε

end Density

end MathlibExt.Analysis.Scattering.TensorRigidityConversions3D
