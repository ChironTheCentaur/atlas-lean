/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.FrameVariationSob3D
public import MathlibExt.Analysis.Scattering.FrameVariationLink3D

/-!
# The `E_frame` symbol has size `x_j R` at scale `R` (tensor rigidity, E_frame piece 4b-iii)

The last link of route (ii-a) for the frame part of the freezing error. `FrameVariationLink3D`
identifies the `E_frame` operator on a box with `knOp` of the symbol

  `b(Z, ν) = φ(Z)·[c(Z) · symP(Q(Z), 2πν) − symP(Q_j, 2πν)]`,
  `c = a⁻² Λ_a(i) Λ_a(j)`, `Q(Z) = frameParam a(Z) (kerParam4 p(Z))`, `Q_j = kerParam4 p_j`,

and `FrameVariationSob3D` turns `SymbolScale b R ε C` into `L²`/`H¹` bounds of size `Cε`. Here we
prove `SymbolScale b R (x_j R) C′` from chart data of the box (cut-off `φ` at scale `R`, chart
derivatives `‖D^m Q‖, ‖D^m c‖ ≤ (K x_j)^m`, `|Q − Q_j|, |c − 1| ≤ K x_j R`, `x_j R ≤ 1`) and the
symbol bound `ParamSymbolBound` (piece 3), with `C′ = 776 · G · max(K,1)⁶ · C₀`.

The joint continuity of `(q, ζ) ↦ symP` and `(q, ζ) ↦ D_q symP` that `SymbolScale.cont`/`cont_d`
need is NOT an extra input: it follows from `ParamSymbolBound` (Lipschitz in `q` uniformly in `ζ`,
from the `k = 1, 2` bounds on a convex `U`) and the `ζ`-continuity of `symP` at frame-admissible
parameters (a Fourier transform of an integrable kernel, `fourier_frameKernel`). For `D_q symP` the
`ζ`-continuity at fixed `q` comes from difference quotients converging uniformly in `ζ`.

## Main results

* `continuousOn_uncurry_of_lipschitz`, `continuous_fderiv_param`: the abstract joint-continuity
  lemmas.
* `continuous_symP_frame`: `ζ ↦ symP q ζ` is continuous at frame-admissible `q`.
* `symP_jointC1`: joint continuity of `symP` and of `D_q symP` on `U × E3`.
* `eFrameSym_symbolScale`: **piece 4b-iii**.

No mathematical novelty is claimed.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.FrameVariationChart3D

open MeasureTheory Real Set Filter Topology
open scoped FourierTransform RealInnerProductSpace
open MathlibExt.Analysis.Scattering.ScatteringTensorSymbol3D
open MathlibExt.Analysis.Scattering.ScatteringTensorFrozenKernel3D
open MathlibExt.Analysis.Scattering.FrameVariationSymbol3D
open MathlibExt.Analysis.Scattering.FrameVariationKN3D
open MathlibExt.Analysis.Scattering.FrameVariationLink3D
open MathlibExt.Analysis.Scattering.FrameVariationSob3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ## Abstract joint continuity -/

section Abstract

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {X : Type*} [TopologicalSpace X]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedSpace ℝ P] [NormedSpace ℝ F] in
/-- Lipschitz in the parameter uniformly in `ζ`, continuous in `ζ` ⇒ jointly continuous. -/
theorem continuousOn_uncurry_of_lipschitz {g : P → X → F} {U : Set P} {L : ℝ}
    (hL : ∀ ζ, ∀ q ∈ U, ∀ q' ∈ U, ‖g q' ζ - g q ζ‖ ≤ L * ‖q' - q‖)
    (hc : ∀ q ∈ U, Continuous (g q)) :
    ContinuousOn (fun p : P × X => g p.1 p.2) (U ×ˢ univ) := by
  rintro ⟨q0, ζ0⟩ ⟨hq0, -⟩
  have ht : Tendsto (fun p : P × X => L * ‖p.1 - q0‖) (𝓝[U ×ˢ univ] (q0, ζ0)) (𝓝 0) := by
    have : Tendsto (fun p : P × X => L * ‖p.1 - q0‖) (𝓝 (q0, ζ0)) (𝓝 (L * ‖q0 - q0‖)) :=
      (((continuous_fst.sub continuous_const).norm.const_mul L).tendsto _)
    simpa using this.mono_left nhdsWithin_le_nhds
  have h1 : Tendsto (fun p : P × X => g p.1 p.2 - g q0 p.2) (𝓝[U ×ˢ univ] (q0, ζ0)) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ ht
    filter_upwards [self_mem_nhdsWithin] with p hp
    exact hL p.2 q0 hq0 p.1 hp.1
  have h2 : Tendsto (fun p : P × X => g q0 p.2) (𝓝[U ×ˢ univ] (q0, ζ0)) (𝓝 (g q0 ζ0)) :=
    ((hc q0 hq0).tendsto ζ0).comp ((continuous_snd.tendsto _).mono_left nhdsWithin_le_nhds)
  have := h1.add h2
  simp only [sub_add_cancel, zero_add] at this
  exact this

/-- Mean value: a `C¹` map with `‖D f‖ ≤ M` on a convex open set is `M`-Lipschitz there. -/
theorem norm_sub_le_of_iteratedFDeriv_one {f : P → F} {U : Set P} (hUo : IsOpen U)
    (hUc : Convex ℝ U) (hf : ContDiffOn ℝ 1 f U) {M : ℝ}
    (hM : ∀ q ∈ U, ‖iteratedFDeriv ℝ 1 f q‖ ≤ M) :
    ∀ q ∈ U, ∀ q' ∈ U, ‖f q' - f q‖ ≤ M * ‖q' - q‖ := by
  intro q hq q' hq'
  refine Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun x hx => (hf.differentiableOn one_ne_zero x hx).differentiableAt (hUo.mem_nhds hx))
    (fun x hx => ?_) hUc hq hq'
  rw [← norm_iteratedFDeriv_one]; exact hM x hx

/-- The derivative of a `C²` map with `‖D² f‖ ≤ M` on a convex open set is `M`-Lipschitz. -/
theorem norm_fderiv_sub_le {f : P → F} {U : Set P} (hUo : IsOpen U) (hUc : Convex ℝ U)
    (hf : ContDiffOn ℝ 2 f U) {M : ℝ} (hM : ∀ q ∈ U, ‖iteratedFDeriv ℝ 2 f q‖ ≤ M) :
    ∀ q ∈ U, ∀ q' ∈ U, ‖fderiv ℝ f q' - fderiv ℝ f q‖ ≤ M * ‖q' - q‖ := by
  refine norm_sub_le_of_iteratedFDeriv_one hUo hUc (hf.fderiv_of_isOpen hUo (by norm_num))
    fun q hq => ?_
  rw [norm_iteratedFDeriv_fderiv]; exact hM q hq

/-- **Difference quotients converge uniformly**: `‖t⁻¹(f(q + t e) − f q) − Df(q) e‖ ≤ M t ‖e‖²`
when the closed ball of radius `t‖e‖` about `q` lies in `U`. -/
theorem norm_diffQuot_sub_le {f : P → F} {U : Set P} (hUo : IsOpen U) (hUc : Convex ℝ U)
    (hf : ContDiffOn ℝ 2 f U) {M : ℝ} (hM : ∀ q ∈ U, ‖iteratedFDeriv ℝ 2 f q‖ ≤ M)
    {q e : P} {t : ℝ} (ht : 0 < t) (hball : Metric.closedBall q (t * ‖e‖) ⊆ U) :
    ‖t⁻¹ • (f (q + t • e) - f q) - fderiv ℝ f q e‖ ≤ M * t * ‖e‖ ^ 2 := by
  have hq : q ∈ U := hball (Metric.mem_closedBall_self (by positivity))
  have hlip := norm_fderiv_sub_le hUo hUc hf hM
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM q hq)
  have hy : q + t • e ∈ Metric.closedBall q (t * ‖e‖) := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg ht.le]
  have key := Convex.norm_image_sub_le_of_norm_fderiv_le' (f := f) (φ := fderiv ℝ f q)
    (s := Metric.closedBall q (t * ‖e‖)) (C := M * (t * ‖e‖))
    (fun x hx => (hf.differentiableOn (by norm_num) x (hball hx)).differentiableAt
      (hUo.mem_nhds (hball hx)))
    (fun x hx => by
      refine (hlip q hq x (hball hx)).trans ?_
      have : ‖x - q‖ ≤ t * ‖e‖ := by rw [← dist_eq_norm]; exact hx
      exact mul_le_mul_of_nonneg_left this hM0)
    (convex_closedBall q _) (Metric.mem_closedBall_self (by positivity)) hy
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le] at key
  have e1 : t⁻¹ • (f (q + t • e) - f q) - fderiv ℝ f q e =
      t⁻¹ • (f (q + t • e) - f q - fderiv ℝ f q (t • e)) := by
    rw [map_smul, smul_sub, smul_sub, smul_sub, inv_smul_smul₀ ht.ne']
  rw [e1, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht.le)]
  calc t⁻¹ * ‖f (q + t • e) - f q - fderiv ℝ f q (t • e)‖
      ≤ t⁻¹ * (M * (t * ‖e‖) * (t * ‖e‖)) := mul_le_mul_of_nonneg_left key (by positivity)
    _ = M * t * ‖e‖ ^ 2 := by field_simp

/-- **`ζ`-continuity of the parameter derivative.** If `q ↦ f q ζ` is `C²` on a convex open `U`
with `‖D² f‖ ≤ M` uniformly in `ζ`, and `f q` is continuous for each `q ∈ U`, then
`ζ ↦ D_q f(q, ζ)` is continuous (uniform limit of continuous difference quotients). -/
theorem continuous_fderiv_param [FiniteDimensional ℝ P] {f : P → X → F} {U : Set P}
    (hUo : IsOpen U) (hUc : Convex ℝ U) {M : ℝ}
    (hf : ∀ ζ, ContDiffOn ℝ 2 (fun q => f q ζ) U)
    (hM : ∀ ζ, ∀ q ∈ U, ‖iteratedFDeriv ℝ 2 (fun q => f q ζ) q‖ ≤ M)
    (hc : ∀ q ∈ U, Continuous (f q)) {q : P} (hq : q ∈ U) :
    Continuous (fun ζ => fderiv ℝ (fun q => f q ζ) q) := by
  rw [continuous_clm_apply]
  intro e
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hUo q hq
  set h : ℕ → ℝ := fun n => r / (2 * (‖e‖ + 1) * ((n : ℝ) + 1)) with hh
  have hpos : ∀ n, 0 < h n := fun n => by simp only [hh]; positivity
  have hsub : ∀ n, Metric.closedBall q (h n * ‖e‖) ⊆ U := by
    intro n
    refine (Metric.closedBall_subset_ball ?_).trans hball
    have h1 : h n * ‖e‖ ≤ r / 2 := by
      simp only [hh]
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [n.cast_nonneg (α := ℝ)]
      nlinarith [norm_nonneg e, mul_le_mul_of_nonneg_left this (norm_nonneg e)]
    linarith
  set D : ℕ → X → F := fun n ζ => (h n)⁻¹ • (f (q + h n • e) ζ - f q ζ) with hD
  have hDc : ∀ n, Continuous (D n) := fun n =>
    ((hc _ (hsub n (by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (hpos n).le]))).sub (hc q hq)).const_smul _
  refine TendstoUniformly.continuous (F := D) (p := atTop) ?_ (Frequently.of_forall hDc)
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have hT : Tendsto (fun n => M * h n * ‖e‖ ^ 2) atTop (𝓝 0) := by
    have : Tendsto (fun n : ℕ => r / (2 * (‖e‖ + 1)) * (1 / ((n : ℝ) + 1))) atTop
        (𝓝 (r / (2 * (‖e‖ + 1)) * 0)) := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul _
    have h2 := (this.const_mul M).mul_const (‖e‖ ^ 2)
    simp only [mul_zero, zero_mul] at h2
    refine h2.congr fun n => ?_
    simp only [hh]; field_simp
  filter_upwards [(tendsto_order.1 hT).2 ε hε] with n hn ζ
  rw [dist_eq_norm, norm_sub_rev]
  exact (norm_diffQuot_sub_le hUo hUc (hf ζ) (hM ζ) (hpos n) (hsub n)).trans_lt hn

end Abstract

/-! ## `symP`: `ζ`-continuity and joint continuity (no new input) -/

/-- Parameters reached by a frame change `a > 0` of admissible kernel parameters. -/
def FrameAdmissible (q : Fin 5 → ℝ) : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∃ p : Fin 4 → ℝ, KerAdmissible p ∧ q = frameParam a (kerParam4 p)

theorem frameDiag_ne_zero {a : ℝ} (ha : a ≠ 0) (i : Fin 6) : frameDiag a i ≠ 0 := by
  fin_cases i <;> simp [frameDiag, ha]

/-- **`ζ ↦ symP q ζ` is continuous** at frame-admissible `q`: by `fourier_frameKernel` it is a
nonzero multiple of the Fourier transform of an integrable kernel, at `ζ / 2π`. -/
theorem continuous_symP_frame {S : ℝ} (hS : 0 < S) {χ : ℝ → ℝ} (hχ : Continuous χ)
    {q : Fin 5 → ℝ} (hq : FrameAdmissible q) (i j : Fin 6) :
    Continuous (fun ζ : E3 => symP S χ q ζ i j) := by
  obtain ⟨a, ha, p, hp, rfl⟩ := hq
  have hK := integrable_frameKernel ha hp S hS hχ i j
  have hg : Continuous (fun ν : E3 => ∫ Δ, ((frameKernel a (p 0) (p 1) (p 2) (p 3) S χ i j Δ : ℝ)
      : ℂ) * (𝐞 ⟪Δ, ν⟫ : ℂ)) := by
    refine continuous_of_dominated (bound := fun Δ => ‖((frameKernel a (p 0) (p 1) (p 2) (p 3) S χ
        i j Δ : ℝ) : ℂ)‖) (fun ν => (integrable_char_mul hK ν).aestronglyMeasurable)
      (fun ν => ae_of_all _ fun Δ => ?_) hK.norm (ae_of_all _ fun Δ => ?_)
    · rw [norm_mul, Circle.norm_coe, mul_one]
    · exact continuous_const.mul (continuous_subtype_val.comp
        (Real.continuous_fourierChar.comp (continuous_const.inner continuous_id)))
  obtain ⟨hF, κ₀, κ₁, hκ, hb⟩ := hp
  have hc0 : ((a⁻¹ ^ 2 * frameDiag a i * frameDiag a j : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (inv_ne_zero ha.ne'))
      (frameDiag_ne_zero ha.ne' i)) (frameDiag_ne_zero ha.ne' j))
  have key : ∀ ζ : E3, symP S χ (frameParam a (kerParam4 p)) ζ i j =
      ((a⁻¹ ^ 2 * frameDiag a i * frameDiag a j : ℝ) : ℂ)⁻¹ *
        ∫ Δ, ((frameKernel a (p 0) (p 1) (p 2) (p 3) S χ i j Δ : ℝ) : ℂ) *
          (𝐞 ⟪Δ, (2 * Real.pi)⁻¹ • ζ⟫ : ℂ) := by
    intro ζ
    rw [fourier_frameKernel ha hF hκ hS hb hχ i j, smul_smul,
      mul_inv_cancel₀ (by positivity), one_smul, inv_mul_cancel_left₀ hc0]
    rfl
  simp_rw [key]
  exact continuous_const.mul (hg.comp (continuous_const_smul _))

theorem le_max_div {C A : ℝ} (hA : 1 ≤ A) : C / A ≤ max C 0 := by
  rcases le_total 0 C with h | h
  · exact (div_le_self h hA).trans (le_max_left _ _)
  · exact (div_nonpos_of_nonpos_of_nonneg h (by linarith)).trans (le_max_right _ _)

theorem one_le_jw (ζ : E3) : 1 ≤ √(1 + ‖ζ‖ ^ 2) :=
  Real.one_le_sqrt.2 (by nlinarith [sq_nonneg ‖ζ‖])

/-- **Joint continuity of `symP` and of `D_q symP` on `U × E3`, from `ParamSymbolBound`** (what
the handoff called `SymPJointC1`; a lemma, not an input). Needs `U` convex and inside the
frame-admissible set. -/
theorem symP_jointC1 {S : ℝ} (hS : 0 < S) {χ : ℝ → ℝ} (hχ : Continuous χ)
    {U : Set (Fin 5 → ℝ)} {C₀ : ℝ} (hB : ParamSymbolBound S χ U C₀) (hUc : Convex ℝ U)
    (hUA : ∀ q ∈ U, FrameAdmissible q) (i j : Fin 6) :
    ContinuousOn (fun p : (Fin 5 → ℝ) × E3 => symP S χ p.1 p.2 i j) (U ×ˢ univ) ∧
      ContinuousOn (fun p : (Fin 5 → ℝ) × E3 => fderiv ℝ (fun q => symP S χ q p.2 i j) p.1)
        (U ×ˢ univ) := by
  obtain ⟨hUo, hB⟩ := hB
  have hbd : ∀ ζ, ∀ q ∈ U, ∀ k ≤ 3,
      ‖iteratedFDeriv ℝ k (fun q => symP S χ q ζ i j) q‖ ≤ max C₀ 0 :=
    fun ζ q hq k hk => ((hB ζ i j).2 q hq k hk).trans (le_max_div (one_le_jw ζ))
  have hc : ∀ q ∈ U, Continuous (fun ζ => symP S χ q ζ i j) :=
    fun q hq => continuous_symP_frame hS hχ (hUA q hq) i j
  refine ⟨continuousOn_uncurry_of_lipschitz (g := fun q ζ => symP S χ q ζ i j)
    (fun ζ => norm_sub_le_of_iteratedFDeriv_one hUo hUc ((hB ζ i j).1.of_le (by norm_num))
      fun q hq => hbd ζ q hq 1 (by norm_num)) hc, ?_⟩
  refine continuousOn_uncurry_of_lipschitz
    (g := fun q ζ => fderiv ℝ (fun q => symP S χ q ζ i j) q)
    (fun ζ => norm_fderiv_sub_le hUo hUc ((hB ζ i j).1.of_le (by norm_num))
      fun q hq => hbd ζ q hq 2 (by norm_num)) fun q hq => ?_
  exact continuous_fderiv_param (f := fun q ζ => symP S χ q ζ i j) hUo hUc
    (fun ζ => (hB ζ i j).1.of_le (by norm_num)) (fun ζ q hq => hbd ζ q hq 2 (by norm_num)) hc hq

end MathlibExt.Analysis.Scattering.FrameVariationChart3D
