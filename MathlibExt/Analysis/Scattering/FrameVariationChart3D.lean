/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.FrameVariationSob3D
public import MathlibExt.Analysis.Scattering.FrameVariationLink3D
public import MathlibExt.Analysis.Scattering.ParamSymbolBound3D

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
open MathlibExt.Analysis.Scattering.ParamSymbolBound3D
  (paramSet exists_paramSymbolBound convex_paramSet)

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

/-! ## Scale bounds `‖D^n f‖ ≤ A / R^n` on an open set -/

section Scale

variable {V : Set E3} {R : ℝ}

/-- `f` has derivatives `‖D^n f‖ ≤ A / R^n` (`n ≤ 3`) on `V` (within `V`). -/
def ScaleBd (V : Set E3) (R : ℝ) (f : E3 → ℂ) (A : ℝ) : Prop :=
  ∀ Z ∈ V, ∀ n : ℕ, n ≤ 3 → ‖iteratedFDerivWithin ℝ n f V Z‖ ≤ A / R ^ n

theorem ScaleBd.mono {f : E3 → ℂ} {A A' : ℝ} (hR : 0 < R) (h : ScaleBd V R f A) (hA : A ≤ A') :
    ScaleBd V R f A' := fun Z hZ n hn =>
  (h Z hZ n hn).trans (div_le_div_of_nonneg_right hA (by positivity))

/-- Leibniz at scale `R`: `ScaleBd f A`, `ScaleBd g B` ⇒ `ScaleBd (f g) (8 A B)`. -/
theorem ScaleBd.mul {f g : E3 → ℂ} {A B : ℝ} (hR : 0 < R) (hV : UniqueDiffOn ℝ V)
    (hf : ContDiffOn ℝ 3 f V) (hg : ContDiffOn ℝ 3 g V) (hfA : ScaleBd V R f A)
    (hgB : ScaleBd V R g B) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ScaleBd V R (fun Z => f Z * g Z) (8 * A * B) := by
  intro Z hZ n hn
  refine (norm_iteratedFDerivWithin_mul_le hf hg hV hZ (by exact_mod_cast hn)).trans ?_
  calc ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i f V Z‖ *
          ‖iteratedFDerivWithin ℝ (n - i) g V Z‖
      ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (A / R ^ i) * (B / R ^ (n - i)) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hin : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        gcongr
        · exact hfA Z hZ i (hin.trans hn)
        · exact hgB Z hZ (n - i) ((Nat.sub_le n i).trans hn)
    _ = ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (A * B / R ^ n) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hin : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        rw [mul_assoc, div_mul_div_comm, ← pow_add, Nat.add_sub_cancel' hin]
    _ = 2 ^ n * (A * B / R ^ n) := by
        rw [← Finset.sum_mul]; congr 1; exact_mod_cast Nat.sum_range_choose n
    _ ≤ 8 * (A * B / R ^ n) := by
        have h8 : (2 : ℝ) ^ n ≤ 8 := by
          calc (2 : ℝ) ^ n ≤ 2 ^ 3 := pow_le_pow_right₀ (by norm_num) hn
            _ = 8 := by norm_num
        exact mul_le_mul_of_nonneg_right h8 (by positivity)
    _ = 8 * A * B / R ^ n := by ring

theorem ScaleBd.add {f g : E3 → ℂ} {A B : ℝ} (hV : UniqueDiffOn ℝ V) (hf : ContDiffOn ℝ 3 f V)
    (hg : ContDiffOn ℝ 3 g V) (hfA : ScaleBd V R f A) (hgB : ScaleBd V R g B) :
    ScaleBd V R (fun Z => f Z + g Z) (A + B) := by
  intro Z hZ n hn
  rw [show (fun Z => f Z + g Z) = f + g from rfl,
    iteratedFDerivWithin_add_apply ((hf Z hZ).of_le (by exact_mod_cast hn))
    ((hg Z hZ).of_le (by exact_mod_cast hn)) hV hZ, add_div]
  exact (norm_add_le _ _).trans (add_le_add (hfA Z hZ n hn) (hgB Z hZ n hn))

theorem ScaleBd.const (hR : 0 < R) (w : ℂ) : ScaleBd V R (fun _ => w) ‖w‖ := by
  intro Z hZ n hn
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · simp [norm_iteratedFDerivWithin_zero]
  · rw [iteratedFDerivWithin_const_of_ne hn0.ne' w V, Pi.zero_apply, norm_zero]
    positivity

/-- Real-valued functions, read in `ℂ`. -/
theorem ScaleBd.ofReal {f : E3 → ℝ} {A : ℝ} (hV : UniqueDiffOn ℝ V) (hf : ContDiffOn ℝ 3 f V)
    (h : ∀ Z ∈ V, ∀ n : ℕ, n ≤ 3 → ‖iteratedFDerivWithin ℝ n f V Z‖ ≤ A / R ^ n) :
    ScaleBd V R (fun Z => (f Z : ℂ)) A := by
  intro Z hZ n hn
  have := Complex.ofRealLI.norm_iteratedFDerivWithin_comp_left (hf Z hZ) hV hZ (i := n)
    (by exact_mod_cast hn)
  rw [show (fun Z => (f Z : ℂ)) = Complex.ofRealLI ∘ f from rfl, this]
  exact h Z hZ n hn

/-- Subtracting a constant does not change derivatives of order `≥ 1`. -/
theorem iteratedFDerivWithin_sub_const_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E3 → F} (w : F) (hf : ContDiffOn ℝ 3 f V) (hV : UniqueDiffOn ℝ V) {Z : E3} (hZ : Z ∈ V)
    {n : ℕ} (hn : n ≤ 3) (hn0 : n ≠ 0) :
    iteratedFDerivWithin ℝ n (fun Z => f Z - w) V Z = iteratedFDerivWithin ℝ n f V Z := by
  rw [show (fun Z => f Z - w) = f - fun _ => w from rfl,
    iteratedFDerivWithin_sub_apply ((hf Z hZ).of_le (by exact_mod_cast hn))
    contDiffWithinAt_const hV hZ, iteratedFDerivWithin_const_of_ne hn0 w V, Pi.zero_apply,
    sub_zero]

end Scale

/-! ## Piece 4b-iii: chart data and `ParamSymbolBound` give `SymbolScale` for `eFrameSym` -/

/-- The chart parameter map `Q(Z) = frameParam a(Z) (kerParam4 p(Z))`. -/
def frameQ (aZ : E3 → ℝ) (pZ : E3 → Fin 4 → ℝ) (Z : E3) : Fin 5 → ℝ :=
  frameParam (aZ Z) (kerParam4 (pZ Z))

/-- The diagonal factor `c(Z) = a(Z)⁻² Λ_a(i) Λ_a(j)`. -/
def frameC (aZ : E3 → ℝ) (i j : Fin 6) (Z : E3) : ℝ :=
  (aZ Z)⁻¹ ^ 2 * frameDiag (aZ Z) i * frameDiag (aZ Z) j

theorem eFrameSym_eq (S : ℝ) (χ : ℝ → ℝ) (φ aZ : E3 → ℝ) (pZ : E3 → Fin 4 → ℝ)
    (pj : Fin 4 → ℝ) (i j : Fin 6) (Z ν : E3) :
    eFrameSym S χ φ aZ pZ pj i j Z ν = (φ Z : ℂ) * ((frameC aZ i j Z : ℂ) *
      symP S χ (frameQ aZ pZ Z) ((2 * Real.pi) • ν) i j -
        symP S χ (kerParam4 pj) ((2 * Real.pi) • ν) i j) := rfl

/-- Arithmetic: `(K x_j)^n ≤ max(K,1)³ (x_j R) / R^n` for `1 ≤ n ≤ 3` and `x_j R ≤ 1`. -/
theorem chart_pow_le {K xj R : ℝ} (hK : 0 ≤ K) (hx : 0 < xj) (hR : 0 < R) (hxR : xj * R ≤ 1)
    {n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ 3) :
    (K * xj) ^ n ≤ max K 1 ^ 3 * (xj * R) / R ^ n := by
  have hK1 : 1 ≤ max K 1 := le_max_right _ _
  have e : xj ^ n = (xj * R) ^ n / R ^ n := by
    rw [mul_pow, mul_div_cancel_right₀ _ (pow_ne_zero n hR.ne')]
  have hε : (xj * R) ^ n ≤ xj * R := pow_le_of_le_one (by positivity) hxR (by omega)
  calc (K * xj) ^ n ≤ (max K 1 * xj) ^ n :=
        pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (le_max_left _ _) hx.le) n
    _ = max K 1 ^ n * ((xj * R) ^ n / R ^ n) := by rw [mul_pow, e]
    _ ≤ max K 1 ^ 3 * ((xj * R) / R ^ n) :=
        mul_le_mul (pow_le_pow_right₀ hK1 hn) (div_le_div_of_nonneg_right hε (by positivity))
          (by positivity) (by positivity)
    _ = max K 1 ^ 3 * (xj * R) / R ^ n := by ring

/-- Gluing: continuous on `V × E3` and zero for `‖Z‖ > R`, with `closedBall 0 R ⊆ V` open. -/
theorem continuous_of_continuousOn_of_zero {f : E3 × E3 → ℂ} {V : Set E3} {R : ℝ}
    (hVo : IsOpen V) (hBV : Metric.closedBall 0 R ⊆ V) (hf : ContinuousOn f (V ×ˢ univ))
    (h0 : ∀ p : E3 × E3, R < ‖p.1‖ → f p = 0) : Continuous f := by
  rw [continuous_iff_continuousAt]
  rintro ⟨Z, ν⟩
  by_cases hZ : Z ∈ V
  · exact hf.continuousAt (prod_mem_nhds (hVo.mem_nhds hZ) univ_mem)
  · have hR : R < ‖Z‖ := by
      by_contra h
      exact hZ (hBV (by rw [Metric.mem_closedBall, dist_zero_right]; exact not_lt.1 h))
    have hev : f =ᶠ[𝓝 (Z, ν)] fun _ => 0 :=
      eventually_of_mem ((isOpen_lt continuous_const (continuous_norm.comp continuous_fst)).mem_nhds
        (show R < ‖(Z, ν).1‖ from hR)) fun p hp => h0 p hp
    exact continuousAt_const.congr hev.symm

/-- Per frequency: `C³` on `V` and the scale bound. -/
theorem eFrameSym_core {S : ℝ} (_hS : 0 < S) {χ : ℝ → ℝ} (_hχ : Continuous χ)
    {U : Set (Fin 5 → ℝ)} {C₀ : ℝ} (hB : ParamSymbolBound S χ U C₀) (hUc : Convex ℝ U)
    (_hUA : ∀ q ∈ U, FrameAdmissible q)
    {R xj G K : ℝ} (hR : 0 < R) (hx : 0 < xj) (hxR : xj * R ≤ 1) (hG : 0 ≤ G) (hK : 0 ≤ K)
    {φ aZ : E3 → ℝ} {pZ : E3 → Fin 4 → ℝ} {pj : Fin 4 → ℝ} (i j : Fin 6)
    {V : Set E3} (hVo : IsOpen V) (hBV : Metric.closedBall 0 R ⊆ V)
    (hφ : ContDiff ℝ 3 φ) (hφs : ∀ Z, R < ‖Z‖ → φ Z = 0)
    (hφd : ∀ Z, ∀ m : ℕ, m ≤ 3 → ‖iteratedFDeriv ℝ m φ Z‖ ≤ G / R ^ m)
    (hQ : ContDiffOn ℝ 3 (frameQ aZ pZ) V) (hQU : ∀ Z ∈ V, frameQ aZ pZ Z ∈ U)
    (hQd : ∀ Z ∈ V, ∀ m : ℕ, 1 ≤ m → m ≤ 3 →
      ‖iteratedFDeriv ℝ m (frameQ aZ pZ) Z‖ ≤ (K * xj) ^ m)
    (hQj : kerParam4 pj ∈ U) (hQ0 : ∀ Z ∈ V, ‖frameQ aZ pZ Z - kerParam4 pj‖ ≤ K * xj * R)
    (hc : ContDiffOn ℝ 3 (frameC aZ i j) V) (hc0 : ∀ Z ∈ V, |frameC aZ i j Z - 1| ≤ K * xj * R)
    (hcd : ∀ Z ∈ V, ∀ m : ℕ, 1 ≤ m → m ≤ 3 →
      ‖iteratedFDeriv ℝ m (frameC aZ i j) Z‖ ≤ (K * xj) ^ m) :
    ∀ ν : E3, ContDiffOn ℝ 3 (fun Z => eFrameSym S χ φ aZ pZ pj i j Z ν) V ∧
      ScaleBd V R (fun Z => eFrameSym S χ φ aZ pZ pj i j Z ν)
        (832 * G * max K 1 ^ 6 * (max C₀ 0 / √(1 + ‖ν‖ ^ 2)) * (xj * R)) := by
  have hV : UniqueDiffOn ℝ V := hVo.uniqueDiffOn
  have hUo : IsOpen U := hB.1
  have hK1 : 1 ≤ max K 1 := le_max_right _ _
  have hK3 : K ≤ max K 1 ^ 3 := (le_max_left K 1).trans (le_self_pow₀ hK1 (by norm_num))
  have hK36 : max K 1 ^ 3 ≤ max K 1 ^ 6 := pow_le_pow_right₀ hK1 (by norm_num)
  have hK30 : (1 : ℝ) ≤ max K 1 ^ 3 := one_le_pow₀ hK1
  have hε0 : 0 < xj * R := by positivity
  have hout : ∀ Z, Z ∉ V → R < ‖Z‖ := fun Z hZ => by
    by_contra h
    exact hZ (hBV (by rw [Metric.mem_closedBall, dist_zero_right]; exact not_lt.1 h))
  have hopen : IsOpen {Z : E3 | R < ‖Z‖} := isOpen_lt continuous_const continuous_norm
  have hb0 : ∀ ν Z, R < ‖Z‖ → eFrameSym S χ φ aZ pZ pj i j Z ν = 0 := fun ν Z hZ => by
    simp [eFrameSym, hφs Z hZ]
  have hev : ∀ ν Z, R < ‖Z‖ →
      (fun Z' => eFrameSym S χ φ aZ pZ pj i j Z' ν) =ᶠ[𝓝 Z] fun _ => 0 :=
    fun ν Z hZ => eventually_of_mem (hopen.mem_nhds hZ) fun Z' hZ' => hb0 ν Z' hZ'
  intro ν
  have hM0 : 0 ≤ max C₀ 0 / √(1 + ‖ν‖ ^ 2) := div_nonneg (le_max_right _ _) (Real.sqrt_nonneg _)
  have hsC : ContDiffOn ℝ 3 (fun q => symP S χ q ((2 * Real.pi) • ν) i j) U :=
    (hB.2 _ i j).1
  have hsM : ∀ q ∈ U, ∀ k ≤ 3,
      ‖iteratedFDeriv ℝ k (fun q => symP S χ q ((2 * Real.pi) • ν) i j) q‖ ≤
        max C₀ 0 / √(1 + ‖ν‖ ^ 2) := by
    intro q hq k hk
    refine ((hB.2 _ i j).2 q hq k hk).trans ?_
    have h2 : ‖ν‖ ≤ ‖(2 * Real.pi) • ν‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      nlinarith [Real.two_le_pi, norm_nonneg ν]
    calc C₀ / √(1 + ‖(2 * Real.pi) • ν‖ ^ 2)
        ≤ max C₀ 0 / √(1 + ‖(2 * Real.pi) • ν‖ ^ 2) :=
          div_le_div_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
      _ ≤ max C₀ 0 / √(1 + ‖ν‖ ^ 2) := by
          have := le_max_right C₀ 0
          gcongr
  have hsQ : ContDiffOn ℝ 3
      (fun Z => symP S χ (frameQ aZ pZ Z) ((2 * Real.pi) • ν) i j) V := hsC.comp hQ hQU
  have hφC : ContDiffOn ℝ 3 (fun Z => (φ Z : ℂ)) V :=
    (Complex.ofRealCLM.contDiff.comp hφ).contDiffOn
  have hcC : ContDiffOn ℝ 3 (fun Z => (frameC aZ i j Z : ℂ)) V :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn hc
  have hcmC : ContDiffOn ℝ 3 (fun Z => ((frameC aZ i j Z - 1 : ℝ) : ℂ)) V :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (hc.sub contDiffOn_const)
  have hhC : ContDiffOn ℝ 3 (fun Z => symP S χ (frameQ aZ pZ Z) ((2 * Real.pi) • ν) i j -
      symP S χ (kerParam4 pj) ((2 * Real.pi) • ν) i j) V := hsQ.sub contDiffOn_const
  have hsjC : ContDiffOn ℝ 3 (fun _ : E3 => symP S χ (kerParam4 pj) ((2 * Real.pi) • ν) i j) V :=
    contDiffOn_const
  have bφ : ScaleBd V R (fun Z => (φ Z : ℂ)) G := ScaleBd.ofReal hV hφ.contDiffOn
    fun Z hZ n hn => by rw [iteratedFDerivWithin_of_isOpen n hVo hZ]; exact hφd Z n hn
  have bc : ScaleBd V R (fun Z => (frameC aZ i j Z : ℂ)) (2 * max K 1 ^ 3) :=
    ScaleBd.ofReal hV hc fun Z hZ n hn => by
    rw [iteratedFDerivWithin_of_isOpen n hVo hZ]
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, pow_zero, div_one]
      have h1 := hc0 Z hZ
      have h2 : K * xj * R ≤ max K 1 ^ 3 := by
        calc K * xj * R = K * (xj * R) := by ring
          _ ≤ max K 1 ^ 3 * 1 := mul_le_mul hK3 hxR hε0.le (by positivity)
          _ = max K 1 ^ 3 := mul_one _
      calc |frameC aZ i j Z| = |(frameC aZ i j Z - 1) + 1| := by ring_nf
        _ ≤ |frameC aZ i j Z - 1| + |1| := abs_add_le _ _
        _ ≤ 2 * max K 1 ^ 3 := by rw [abs_one]; linarith
    · refine (hcd Z hZ n hn0 hn).trans ((chart_pow_le hK hx hR hxR hn0 hn).trans ?_)
      have : max K 1 ^ 3 * (xj * R) ≤ 2 * max K 1 ^ 3 := by nlinarith
      exact div_le_div_of_nonneg_right this (by positivity)
  have bcm : ScaleBd V R (fun Z => ((frameC aZ i j Z - 1 : ℝ) : ℂ)) (max K 1 ^ 3 * (xj * R)) :=
    ScaleBd.ofReal hV (hc.sub contDiffOn_const) fun Z hZ n hn => by
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · rw [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs, pow_zero, div_one]
      refine (hc0 Z hZ).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right hK3 hε0.le
    · rw [iteratedFDerivWithin_sub_const_eq 1 hc hV hZ hn hn0.ne',
        iteratedFDerivWithin_of_isOpen n hVo hZ]
      exact (hcd Z hZ n hn0 hn).trans (chart_pow_le hK hx hR hxR hn0 hn)
  have bh : ScaleBd V R (fun Z => symP S χ (frameQ aZ pZ Z) ((2 * Real.pi) • ν) i j -
      symP S χ (kerParam4 pj) ((2 * Real.pi) • ν) i j)
      (6 * (max C₀ 0 / √(1 + ‖ν‖ ^ 2)) * max K 1 ^ 3 * (xj * R)) := by
    intro Z hZ n hn
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · rw [norm_iteratedFDerivWithin_zero, pow_zero, div_one]
      have hlip := norm_sub_le_of_iteratedFDeriv_one hUo hUc (hsC.of_le (by norm_num))
        (fun q hq => hsM q hq 1 (by norm_num)) _ hQj _ (hQU Z hZ)
      refine hlip.trans ?_
      have h3 : ‖frameQ aZ pZ Z - kerParam4 pj‖ ≤ max K 1 ^ 3 * (xj * R) := by
        refine (hQ0 Z hZ).trans ?_
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hK3 hε0.le
      have h4 := mul_le_mul_of_nonneg_left h3 hM0
      nlinarith [mul_nonneg hM0 (mul_nonneg (by positivity : (0 : ℝ) ≤ max K 1 ^ 3) hε0.le)]
    · rw [iteratedFDerivWithin_sub_const_eq _ hsQ hV hZ hn hn0.ne']
      have hcomp := norm_iteratedFDerivWithin_comp_le hsC hQ (n := n) (by exact_mod_cast hn)
        hUo.uniqueDiffOn hV hQU hZ (C := max C₀ 0 / √(1 + ‖ν‖ ^ 2)) (D := K * xj)
        (fun k hk => by
          rw [iteratedFDerivWithin_of_isOpen k hUo (hQU Z hZ)]
          exact hsM _ (hQU Z hZ) k (hk.trans hn))
        (fun k hk1 hk => by
          rw [iteratedFDerivWithin_of_isOpen k hVo hZ]
          exact hQd Z hZ k hk1 (hk.trans hn))
      refine hcomp.trans ?_
      have hfac : (n.factorial : ℝ) ≤ 6 := by
        interval_cases n <;> norm_num [Nat.factorial]
      have hp := chart_pow_le hK hx hR hxR hn0 hn
      calc (n.factorial : ℝ) * (max C₀ 0 / √(1 + ‖ν‖ ^ 2)) * (K * xj) ^ n
          ≤ 6 * (max C₀ 0 / √(1 + ‖ν‖ ^ 2)) * (max K 1 ^ 3 * (xj * R) / R ^ n) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hfac hM0) hp (by positivity) (by positivity)
        _ = 6 * (max C₀ 0 / √(1 + ‖ν‖ ^ 2)) * max K 1 ^ 3 * (xj * R) / R ^ n := by ring
  have bsj : ScaleBd V R (fun _ : E3 => symP S χ (kerParam4 pj) ((2 * Real.pi) • ν) i j)
      (max C₀ 0 / √(1 + ‖ν‖ ^ 2)) := (ScaleBd.const hR _).mono hR
    (by simpa [norm_iteratedFDeriv_zero] using hsM _ hQj 0 (by norm_num))
  -- assemble `φ·(c·(s∘Q − s_j) + (c − 1)·s_j)`
  have b1 := ScaleBd.mul hR hV hcC hhC bc bh (by positivity) (by positivity)
  have b2 := ScaleBd.mul hR hV hcmC hsjC bcm bsj (by positivity) hM0
  have hin := (hcC.mul hhC).add (hcmC.mul hsjC)
  have b12 := (ScaleBd.add hV (hcC.mul hhC) (hcmC.mul hsjC) b1 b2).mono hR
    (show 8 * (2 * max K 1 ^ 3) * (6 * (max C₀ 0 / √(1 + ‖ν‖ ^ 2)) * max K 1 ^ 3 * (xj * R)) +
        8 * (max K 1 ^ 3 * (xj * R)) * (max C₀ 0 / √(1 + ‖ν‖ ^ 2)) ≤
      104 * max K 1 ^ 6 * (max C₀ 0 / √(1 + ‖ν‖ ^ 2)) * (xj * R) by
      have := mul_le_mul_of_nonneg_right hK36 (mul_nonneg hM0 hε0.le)
      nlinarith)
  have b3 := ScaleBd.mul hR hV hφC hin bφ b12 hG (by positivity)
  have heq : (fun Z => eFrameSym S χ φ aZ pZ pj i j Z ν) = fun Z => (φ Z : ℂ) *
      ((frameC aZ i j Z : ℂ) * (symP S χ (frameQ aZ pZ Z) ((2 * Real.pi) • ν) i j -
        symP S χ (kerParam4 pj) ((2 * Real.pi) • ν) i j) +
      ((frameC aZ i j Z - 1 : ℝ) : ℂ) * symP S χ (kerParam4 pj) ((2 * Real.pi) • ν) i j) := by
    funext Z
    rw [eFrameSym_eq]
    push_cast; ring
  rw [heq]
  exact ⟨hφC.mul hin, b3.mono hR (le_of_eq (by ring))⟩

/-- Joint continuity of `∂_k b`. -/
theorem eFrameSym_cont_d {S : ℝ} (hS : 0 < S) {χ : ℝ → ℝ} (hχ : Continuous χ)
    {U : Set (Fin 5 → ℝ)} {C₀ : ℝ} (hB : ParamSymbolBound S χ U C₀) (hUc : Convex ℝ U)
    (hUA : ∀ q ∈ U, FrameAdmissible q)
    {R xj G K : ℝ} (hR : 0 < R) (hx : 0 < xj) (_hxR : xj * R ≤ 1) (_hG : 0 ≤ G) (_hK : 0 ≤ K)
    {φ aZ : E3 → ℝ} {pZ : E3 → Fin 4 → ℝ} {pj : Fin 4 → ℝ} (i j : Fin 6)
    {V : Set E3} (hVo : IsOpen V) (hBV : Metric.closedBall 0 R ⊆ V)
    (hφ : ContDiff ℝ 3 φ) (hφs : ∀ Z, R < ‖Z‖ → φ Z = 0)
    (_hφd : ∀ Z, ∀ m : ℕ, m ≤ 3 → ‖iteratedFDeriv ℝ m φ Z‖ ≤ G / R ^ m)
    (hQ : ContDiffOn ℝ 3 (frameQ aZ pZ) V) (hQU : ∀ Z ∈ V, frameQ aZ pZ Z ∈ U)
    (_hQd : ∀ Z ∈ V, ∀ m : ℕ, 1 ≤ m → m ≤ 3 →
      ‖iteratedFDeriv ℝ m (frameQ aZ pZ) Z‖ ≤ (K * xj) ^ m)
    (hQj : kerParam4 pj ∈ U) (_hQ0 : ∀ Z ∈ V, ‖frameQ aZ pZ Z - kerParam4 pj‖ ≤ K * xj * R)
    (hc : ContDiffOn ℝ 3 (frameC aZ i j) V) (_hc0 : ∀ Z ∈ V, |frameC aZ i j Z - 1| ≤ K * xj * R)
    (_hcd : ∀ Z ∈ V, ∀ m : ℕ, 1 ≤ m → m ≤ 3 →
      ‖iteratedFDeriv ℝ m (frameC aZ i j) Z‖ ≤ (K * xj) ^ m) (k : Fin 3) :
    Continuous (Function.uncurry fun Z ν =>
      dirD k (fun Z' => eFrameSym S χ φ aZ pZ pj i j Z' ν) Z) := by
  have hV : UniqueDiffOn ℝ V := hVo.uniqueDiffOn
  have hUo : IsOpen U := hB.1
  have hK1 : 1 ≤ max K 1 := le_max_right _ _
  have hK3 : K ≤ max K 1 ^ 3 := (le_max_left K 1).trans (le_self_pow₀ hK1 (by norm_num))
  have hK36 : max K 1 ^ 3 ≤ max K 1 ^ 6 := pow_le_pow_right₀ hK1 (by norm_num)
  have hK30 : (1 : ℝ) ≤ max K 1 ^ 3 := one_le_pow₀ hK1
  have hε0 : 0 < xj * R := by positivity
  have hout : ∀ Z, Z ∉ V → R < ‖Z‖ := fun Z hZ => by
    by_contra h
    exact hZ (hBV (by rw [Metric.mem_closedBall, dist_zero_right]; exact not_lt.1 h))
  have hopen : IsOpen {Z : E3 | R < ‖Z‖} := isOpen_lt continuous_const continuous_norm
  have hb0 : ∀ ν Z, R < ‖Z‖ → eFrameSym S χ φ aZ pZ pj i j Z ν = 0 := fun ν Z hZ => by
    simp [eFrameSym, hφs Z hZ]
  have hev : ∀ ν Z, R < ‖Z‖ →
      (fun Z' => eFrameSym S χ φ aZ pZ pj i j Z' ν) =ᶠ[𝓝 Z] fun _ => 0 :=
    fun ν Z hZ => eventually_of_mem (hopen.mem_nhds hZ) fun Z' hZ' => hb0 ν Z' hZ'
  have hjc := symP_jointC1 hS hχ hB hUc hUA i j
  have hfst : MapsTo Prod.fst (V ×ˢ (univ : Set E3)) V := fun p hp => hp.1
  have hQc : ContinuousOn (fun p : E3 × E3 => (frameQ aZ pZ p.1, (2 * Real.pi) • p.2))
      (V ×ˢ univ) :=
    (hQ.continuousOn.comp continuousOn_fst hfst).prodMk
      (show Continuous fun p : E3 × E3 => (2 * Real.pi) • p.2 by fun_prop).continuousOn
  have hQm : MapsTo (fun p : E3 × E3 => (frameQ aZ pZ p.1, (2 * Real.pi) • p.2)) (V ×ˢ univ)
      (U ×ˢ univ) := fun p hp => ⟨hQU _ hp.1, mem_univ _⟩
  have hs1 : ContinuousOn
      (fun p : E3 × E3 => symP S χ (frameQ aZ pZ p.1) ((2 * Real.pi) • p.2) i j) (V ×ˢ univ) :=
    by simpa only [Function.comp_def] using hjc.1.comp hQc hQm
  have hs2 : Continuous (fun p : E3 × E3 => symP S χ (kerParam4 pj) ((2 * Real.pi) • p.2) i j) :=
    (continuous_symP_frame hS hχ (hUA _ hQj) i j).comp
      (f := fun p : E3 × E3 => (2 * Real.pi) • p.2) (by fun_prop)
  have hcc : ContinuousOn (fun p : E3 × E3 => (frameC aZ i j p.1 : ℂ)) (V ×ˢ univ) :=
    Complex.continuous_ofReal.comp_continuousOn
      (hc.continuousOn.comp continuousOn_fst hfst)
  have hφc : Continuous (fun p : E3 × E3 => (φ p.1 : ℂ)) :=
    Complex.continuous_ofReal.comp (hφ.continuous.comp continuous_fst)
  refine continuous_of_continuousOn_of_zero hVo hBV ?_ fun p hp => ?_
  · -- the explicit formula on `V`
    have hdφ : Continuous (fun p : E3 × E3 => fderiv ℝ (fun Z => (φ Z : ℂ)) p.1 (eDir k)) :=
      (((Complex.ofRealCLM.contDiff.comp hφ).continuous_fderiv (by norm_num)).comp
        continuous_fst).clm_apply continuous_const
    have hdc : ContinuousOn
        (fun p : E3 × E3 => fderiv ℝ (fun Z => (frameC aZ i j Z : ℂ)) p.1 (eDir k)) (V ×ˢ univ) :=
      (((Complex.ofRealCLM.contDiff.comp_contDiffOn hc).continuousOn_fderiv_of_isOpen hVo
        (by norm_num)).comp continuousOn_fst hfst).clm_apply continuousOn_const
    have hdQ : ContinuousOn (fun p : E3 × E3 => fderiv ℝ (frameQ aZ pZ) p.1 (eDir k))
        (V ×ˢ univ) :=
      ((hQ.continuousOn_fderiv_of_isOpen hVo (by norm_num)).comp continuousOn_fst
        hfst).clm_apply continuousOn_const
    have hds : ContinuousOn (fun p : E3 × E3 =>
        fderiv ℝ (fun q => symP S χ q ((2 * Real.pi) • p.2) i j) (frameQ aZ pZ p.1)
          (fderiv ℝ (frameQ aZ pZ) p.1 (eDir k))) (V ×ˢ univ) :=
      (by simpa only [Function.comp_def] using hjc.2.comp hQc hQm :
        ContinuousOn (fun p : E3 × E3 => fderiv ℝ (fun q => symP S χ q ((2 * Real.pi) • p.2) i j)
          (frameQ aZ pZ p.1)) (V ×ˢ univ)).clm_apply hdQ
    refine ((hφc.continuousOn.mul ((hcc.mul hds).add (hs1.mul hdc))).add
      (((hcc.mul hs1).sub hs2.continuousOn).mul hdφ.continuousOn)).congr fun p hp => ?_
    obtain ⟨Z, ν⟩ := p
    have hZ : Z ∈ V := hp.1
    have hZn : V ∈ 𝓝 Z := hVo.mem_nhds hZ
    have hφd' : HasFDerivAt (fun Z => (φ Z : ℂ)) (fderiv ℝ (fun Z => (φ Z : ℂ)) Z) Z :=
      ((Complex.ofRealCLM.contDiff.comp hφ).differentiable (by norm_num) Z).hasFDerivAt
    have hcd' : HasFDerivAt (fun Z => (frameC aZ i j Z : ℂ))
        (fderiv ℝ (fun Z => (frameC aZ i j Z : ℂ)) Z) Z :=
      (((Complex.ofRealCLM.contDiff.comp_contDiffOn hc).differentiableOn (by norm_num) Z
        hZ).differentiableAt hZn).hasFDerivAt
    have hQd' : HasFDerivAt (frameQ aZ pZ) (fderiv ℝ (frameQ aZ pZ) Z) Z :=
      ((hQ.differentiableOn (by norm_num) Z hZ).differentiableAt hZn).hasFDerivAt
    have hsd' : HasFDerivAt (fun q => symP S χ q ((2 * Real.pi) • ν) i j)
        (fderiv ℝ (fun q => symP S χ q ((2 * Real.pi) • ν) i j) (frameQ aZ pZ Z))
        (frameQ aZ pZ Z) :=
      ((((hB.2 _ i j).1).differentiableOn (by norm_num) _ (hQU Z hZ)).differentiableAt
        (hUo.mem_nhds (hQU Z hZ))).hasFDerivAt
    have hall := hφd'.mul ((hcd'.mul (hsd'.comp Z hQd')).sub_const
      (symP S χ (kerParam4 pj) ((2 * Real.pi) • ν) i j))
    have hfun : (fun Z' => eFrameSym S χ φ aZ pZ pj i j Z' ν) = fun Z' => (φ Z' : ℂ) *
        ((frameC aZ i j Z' : ℂ) * ((fun q => symP S χ q ((2 * Real.pi) • ν) i j) ∘
          frameQ aZ pZ) Z' - symP S χ (kerParam4 pj) ((2 * Real.pi) • ν) i j) := by
      funext Z'; rw [eFrameSym_eq]; rfl
    have hall' := hall.congr_of_eventuallyEq
      (f₁ := fun Z' => eFrameSym S χ φ aZ pZ pj i j Z' ν)
      (Eventually.of_forall fun Z' => by rw [hfun]; rfl)
    simp only [Function.uncurry_apply_pair, dirD, Pi.mul_apply, Pi.add_apply, Pi.sub_apply]
    rw [hall'.fderiv]
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.coe_comp, Function.comp_apply, smul_eq_mul, Pi.mul_apply]
  · -- zero off the box
    obtain ⟨Z, ν⟩ := p
    simp only [Function.uncurry_apply_pair, dirD]
    rw [(hev ν Z hp).fderiv_eq]
    simp

/-- **Piece 4b-iii.** On a box of size `R` with frame ratio scale `x_j` (`x_j R ≤ 1`), a cut-off
`φ` at scale `R` (`‖D^m φ‖ ≤ G R⁻ᵐ`), chart data `Q`, `c` with `‖D^m Q‖, ‖D^m c‖ ≤ (K x_j)^m`
(`1 ≤ m ≤ 3`) and `‖Q − Q_j‖, |c − 1| ≤ K x_j R` on an open `V ⊇ B̄_R`, and the symbol bound
`ParamSymbolBound S χ U C₀` on a convex `U` of frame-admissible parameters containing `Q(V)` and
`Q_j`: the `E_frame` symbol has size `x_j R` at scale `R`, with
`C′ = 832 · G · max(K,1)⁶ · max(C₀,0)`. `C′` does not depend on `R` or `x_j`. -/
theorem eFrameSym_symbolScale {S : ℝ} (hS : 0 < S) {χ : ℝ → ℝ} (hχ : Continuous χ)
    {U : Set (Fin 5 → ℝ)} {C₀ : ℝ} (hB : ParamSymbolBound S χ U C₀) (hUc : Convex ℝ U)
    (hUA : ∀ q ∈ U, FrameAdmissible q)
    {R xj G K : ℝ} (hR : 0 < R) (hx : 0 < xj) (hxR : xj * R ≤ 1) (hG : 0 ≤ G) (hK : 0 ≤ K)
    {φ aZ : E3 → ℝ} {pZ : E3 → Fin 4 → ℝ} {pj : Fin 4 → ℝ} (i j : Fin 6)
    {V : Set E3} (hVo : IsOpen V) (hBV : Metric.closedBall 0 R ⊆ V)
    (hφ : ContDiff ℝ 3 φ) (hφs : ∀ Z, R < ‖Z‖ → φ Z = 0)
    (hφd : ∀ Z, ∀ m : ℕ, m ≤ 3 → ‖iteratedFDeriv ℝ m φ Z‖ ≤ G / R ^ m)
    (hQ : ContDiffOn ℝ 3 (frameQ aZ pZ) V) (hQU : ∀ Z ∈ V, frameQ aZ pZ Z ∈ U)
    (hQd : ∀ Z ∈ V, ∀ m : ℕ, 1 ≤ m → m ≤ 3 →
      ‖iteratedFDeriv ℝ m (frameQ aZ pZ) Z‖ ≤ (K * xj) ^ m)
    (hQj : kerParam4 pj ∈ U) (hQ0 : ∀ Z ∈ V, ‖frameQ aZ pZ Z - kerParam4 pj‖ ≤ K * xj * R)
    (hc : ContDiffOn ℝ 3 (frameC aZ i j) V) (hc0 : ∀ Z ∈ V, |frameC aZ i j Z - 1| ≤ K * xj * R)
    (hcd : ∀ Z ∈ V, ∀ m : ℕ, 1 ≤ m → m ≤ 3 →
      ‖iteratedFDeriv ℝ m (frameC aZ i j) Z‖ ≤ (K * xj) ^ m) :
    SymbolScale (eFrameSym S χ φ aZ pZ pj i j) R (xj * R)
      (832 * G * max K 1 ^ 6 * max C₀ 0) := by
  have hV : UniqueDiffOn ℝ V := hVo.uniqueDiffOn
  have hUo : IsOpen U := hB.1
  have hK1 : 1 ≤ max K 1 := le_max_right _ _
  have hK3 : K ≤ max K 1 ^ 3 := (le_max_left K 1).trans (le_self_pow₀ hK1 (by norm_num))
  have hK36 : max K 1 ^ 3 ≤ max K 1 ^ 6 := pow_le_pow_right₀ hK1 (by norm_num)
  have hK30 : (1 : ℝ) ≤ max K 1 ^ 3 := one_le_pow₀ hK1
  have hε0 : 0 < xj * R := by positivity
  have hout : ∀ Z, Z ∉ V → R < ‖Z‖ := fun Z hZ => by
    by_contra h
    exact hZ (hBV (by rw [Metric.mem_closedBall, dist_zero_right]; exact not_lt.1 h))
  have hopen : IsOpen {Z : E3 | R < ‖Z‖} := isOpen_lt continuous_const continuous_norm
  have hb0 : ∀ ν Z, R < ‖Z‖ → eFrameSym S χ φ aZ pZ pj i j Z ν = 0 := fun ν Z hZ => by
    simp [eFrameSym, hφs Z hZ]
  have hev : ∀ ν Z, R < ‖Z‖ →
      (fun Z' => eFrameSym S χ φ aZ pZ pj i j Z' ν) =ᶠ[𝓝 Z] fun _ => 0 :=
    fun ν Z hZ => eventually_of_mem (hopen.mem_nhds hZ) fun Z' hZ' => hb0 ν Z' hZ'
  have core := eFrameSym_core hS hχ hB hUc hUA hR hx hxR hG hK i j hVo hBV hφ hφs hφd hQ hQU hQd
    hQj hQ0 hc hc0 hcd
  have hjc := symP_jointC1 hS hχ hB hUc hUA i j
  have hfst : MapsTo Prod.fst (V ×ˢ (univ : Set E3)) V := fun p hp => hp.1
  have hQc : ContinuousOn (fun p : E3 × E3 => (frameQ aZ pZ p.1, (2 * Real.pi) • p.2))
      (V ×ˢ univ) :=
    (hQ.continuousOn.comp continuousOn_fst hfst).prodMk
      (show Continuous fun p : E3 × E3 => (2 * Real.pi) • p.2 by fun_prop).continuousOn
  have hQm : MapsTo (fun p : E3 × E3 => (frameQ aZ pZ p.1, (2 * Real.pi) • p.2)) (V ×ˢ univ)
      (U ×ˢ univ) := fun p hp => ⟨hQU _ hp.1, mem_univ _⟩
  have hs1 : ContinuousOn
      (fun p : E3 × E3 => symP S χ (frameQ aZ pZ p.1) ((2 * Real.pi) • p.2) i j) (V ×ˢ univ) :=
    by simpa only [Function.comp_def] using hjc.1.comp hQc hQm
  have hs2 : Continuous (fun p : E3 × E3 => symP S χ (kerParam4 pj) ((2 * Real.pi) • p.2) i j) :=
    (continuous_symP_frame hS hχ (hUA _ hQj) i j).comp
      (f := fun p : E3 × E3 => (2 * Real.pi) • p.2) (by fun_prop)
  have hcc : ContinuousOn (fun p : E3 × E3 => (frameC aZ i j p.1 : ℂ)) (V ×ˢ univ) :=
    Complex.continuous_ofReal.comp_continuousOn
      (hc.continuousOn.comp continuousOn_fst hfst)
  have hφc : Continuous (fun p : E3 × E3 => (φ p.1 : ℂ)) :=
    Complex.continuous_ofReal.comp (hφ.continuous.comp continuous_fst)
  refine ⟨hR, ?_, fun k => ?_, fun Z ν hZ => hb0 ν Z hZ, fun ν => ?_, fun ν Z n hn => ?_⟩
  · -- joint continuity
    refine continuous_of_continuousOn_of_zero hVo hBV ?_ fun p hp => hb0 p.2 p.1 hp
    exact (hφc.continuousOn.mul ((hcc.mul hs1).sub hs2.continuousOn)).congr fun p _ => rfl
  · exact eFrameSym_cont_d hS hχ hB hUc hUA hR hx hxR hG hK i j hVo hBV hφ hφs hφd hQ hQU hQd
      hQj hQ0 hc hc0 hcd k
  · -- `C³` in `Z`
    rw [contDiff_iff_contDiffAt]
    intro Z
    by_cases hZ : Z ∈ V
    · exact (core ν).1.contDiffAt (hVo.mem_nhds hZ)
    · exact contDiffAt_const.congr_of_eventuallyEq (hev ν Z (hout Z hZ))
  · -- the derivative bounds
    by_cases hZ : Z ∈ V
    · rw [← iteratedFDerivWithin_of_isOpen n hVo hZ]
      refine ((core ν).2 Z hZ n hn).trans (le_of_eq ?_)
      ring
    · rw [((hev ν Z (hout Z hZ)).iteratedFDeriv ℝ n).eq_of_nhds]
      have h0 : ‖iteratedFDeriv ℝ n (fun _ : E3 => (0 : ℂ)) Z‖ = 0 := by
        rcases Nat.eq_zero_or_pos n with rfl | hn0
        · simp
        · rw [iteratedFDeriv_const_of_ne hn0.ne', Pi.zero_apply, norm_zero]
      rw [h0]
      have : 0 ≤ max C₀ 0 := le_max_right _ _
      positivity

/-- A symbol of size `ε` has every larger size `ε′` (used by the gate's non-control: the
conclusion with `ε = 1` needs no lower bound on `x_j R`). -/
theorem SymbolScale.mono_eps {b : E3 → E3 → ℂ} {R ε ε' C : ℝ} (h : SymbolScale b R ε C)
    (hC : 0 ≤ C) (he : ε ≤ ε') : SymbolScale b R ε' C := by
  have hR := h.pos
  refine { h with deriv := fun ν Z n hn => (h.deriv ν Z n hn).trans ?_ }
  gcongr

/-! ## Wiring: piece 3's parameter set (`ParamSymbolBound3D`, #1705) -/

/-- Every parameter of piece 3's set `paramSet Flo Fhi κmin κmax` (`Flo, κmin > 0`) is
frame-admissible: `q = frameParam a (kerParam4 p)` with `p = (q₁, q₂, q₃, q₄)`, `a = √(q₁/q₀)`. -/
theorem paramSet_subset_frameAdmissible {Flo Fhi κmin κmax : ℝ} (hFlo : 0 < Flo)
    (hκmin : 0 < κmin) : ∀ q ∈ paramSet Flo Fhi κmin κmax, FrameAdmissible q := by
  rintro q ⟨h0, -, h1, -, hb⟩
  have hq0 : 0 < q 0 := hFlo.trans h0
  have hq1 : 0 < q 1 := hFlo.trans h1
  refine ⟨√(q 1 / q 0), Real.sqrt_pos.2 (div_pos hq1 hq0), ![q 1, q 2, q 3, q 4],
    ⟨by simpa using hq1, κmin, κmax, hκmin, fun θ => ?_⟩, ?_⟩
  · simpa using ⟨(hb θ).1.le, (hb θ).2.le⟩
  · have ha : √(q 1 / q 0) ^ 2 = q 1 / q 0 := Real.sq_sqrt (div_pos hq1 hq0).le
    funext k
    fin_cases k <;> simp [frameParam, kerParam4, kerParam, ha]
    field_simp

/-- **Piece 4b-iii with piece 3 plugged in.** On piece 3's parameter set the symbol bound is a
theorem (`exists_paramSymbolBound`), so the frame symbol has size `x_j R` with no symbol input left:
some `C₀` (depending on `S, χ, Flo, Fhi, κmin, κmax` only) works. -/
theorem eFrameSym_symbolScale_paramSet {S : ℝ} (hS : 0 < S) {χ : ℝ → ℝ} (hχ : Continuous χ)
    {Flo Fhi κmin κmax : ℝ} (hFlo : 0 < Flo) (hκmin : 0 < κmin) (hκ : κmin ≤ κmax) :
    ∃ C₀ : ℝ, ∀ {R xj G K : ℝ} (_hR : 0 < R) (_hx : 0 < xj) (_hxR : xj * R ≤ 1) (_hG : 0 ≤ G)
      (_hK : 0 ≤ K) {φ aZ : E3 → ℝ} {pZ : E3 → Fin 4 → ℝ} {pj : Fin 4 → ℝ} (i j : Fin 6)
      {V : Set E3} (_hVo : IsOpen V) (_hBV : Metric.closedBall 0 R ⊆ V)
      (_hφ : ContDiff ℝ 3 φ) (_hφs : ∀ Z, R < ‖Z‖ → φ Z = 0)
      (_hφd : ∀ Z, ∀ m : ℕ, m ≤ 3 → ‖iteratedFDeriv ℝ m φ Z‖ ≤ G / R ^ m)
      (_hQ : ContDiffOn ℝ 3 (frameQ aZ pZ) V)
      (_hQU : ∀ Z ∈ V, frameQ aZ pZ Z ∈ paramSet Flo Fhi κmin κmax)
      (_hQd : ∀ Z ∈ V, ∀ m : ℕ, 1 ≤ m → m ≤ 3 →
        ‖iteratedFDeriv ℝ m (frameQ aZ pZ) Z‖ ≤ (K * xj) ^ m)
      (_hQj : kerParam4 pj ∈ paramSet Flo Fhi κmin κmax)
      (_hQ0 : ∀ Z ∈ V, ‖frameQ aZ pZ Z - kerParam4 pj‖ ≤ K * xj * R)
      (_hc : ContDiffOn ℝ 3 (frameC aZ i j) V)
      (_hc0 : ∀ Z ∈ V, |frameC aZ i j Z - 1| ≤ K * xj * R)
      (_hcd : ∀ Z ∈ V, ∀ m : ℕ, 1 ≤ m → m ≤ 3 →
        ‖iteratedFDeriv ℝ m (frameC aZ i j) Z‖ ≤ (K * xj) ^ m),
      SymbolScale (eFrameSym S χ φ aZ pZ pj i j) R (xj * R)
        (832 * G * max K 1 ^ 6 * max C₀ 0) := by
  obtain ⟨C₀, hB⟩ := exists_paramSymbolBound (Fhi := Fhi) hS hχ hFlo hκmin hκ
  exact ⟨C₀, fun {R xj G K} hR hx hxR hG hK {φ aZ pZ pj} i j {V} hVo hBV hφ hφs hφd hQ hQU hQd
      hQj hQ0 hc hc0 hcd =>
    eFrameSym_symbolScale hS hχ hB (convex_paramSet _ _ _ _)
      (paramSet_subset_frameAdmissible hFlo hκmin) hR hx hxR hG hK i j hVo hBV hφ hφs hφd hQ hQU
      hQd hQj hQ0 hc hc0 hcd⟩

end MathlibExt.Analysis.Scattering.FrameVariationChart3D
