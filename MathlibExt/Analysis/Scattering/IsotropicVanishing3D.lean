/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.IsotropicLowFrequency3D
public import MathlibExt.Analysis.Scattering.IsotropicSliceInjective3D
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Small unseen perturbations of an isotropic conductivity vanish

Let `y_l` be smooth solutions of `div (γ² ∇y_l) = 0` on a cube whose gradients span, and let `H` be
a continuous symmetric field, supported in a ball inside the cube, with `div (H ∇y_l) = 0`. If the
boundary data do not see `γ² · 1 + H` and `γ⁻² H` is small in the norm
`∑ ∫ (1 + |κ|⁵) |M̂(κ)|² dκ`, then `H = 0`.

## Route

Suppose not. Take nonzero `H_n` whose norms tend to zero and a weak limit `Z` in `L²` of
`H_n / ‖H_n‖`. The data condition is quadratic, so `Z` is in the kernel of the linearized problem;
it is symmetric and satisfies the divergence condition, so `Z = 0` by `slice_injective`. Then the
transform of `γ⁻² H_n / ‖H_n‖` tends to zero at every frequency and, being bounded, in `L²` of any
ball of frequencies. This contradicts `low_frequencies`.

The size of the neighbourhood is not explicit.

## Main results

* `DataBound`: the data condition, for the weak solutions with `C²` boundary data.
* `eq_zero_of_unseen`: the statement above.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff InnerProductSpace Matrix

namespace MathlibExt.Analysis.Scattering.IsotropicVanishing3D

open MathlibExt.LinearAlgebra.Matrix.AdjugateLinearizedMetric3
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D (b3)
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D hiding closedBox3 isCompact_closedBox3
open MathlibExt.Analysis.Scattering.LinearizedNonCTAAnisoCalderon3D
open MathlibExt.Analysis.Scattering.LinearizedGaugeSolenoidalSplit3D
open MathlibExt.Analysis.Scattering.LinearizedGaugeWeakSplit3D
open MathlibExt.Analysis.Scattering.InteriorGaugeKernelSubCube3D
open MathlibExt.Analysis.Scattering.IsotropicSliceInjective3D
open MathlibExt.Analysis.Scattering.NearConstantCorrector3D
open MathlibExt.Analysis.Scattering.NearConstantFourier3D
open MathlibExt.Analysis.Scattering.NearConstantVanishing3D
open MathlibExt.Analysis.Scattering.IsotropicCorrector3D (pd)
open MathlibExt.Analysis.Scattering.IsotropicPairing3D
open MathlibExt.Analysis.Scattering.IsotropicAmplitude3D
open MathlibExt.Analysis.Scattering.IsotropicHighFrequency3D
open MathlibExt.Analysis.Scattering.IsotropicLowFrequency3D

/-- `ℝ³` as Euclidean space. -/
local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! ### Weak limits -/

/-- Bounded sequences in a separable real Hilbert space have weakly convergent subsequences. -/
theorem exists_weak_subseq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [TopologicalSpace.SeparableSpace E] (x : ℕ → E) {C : ℝ}
    (hx : ∀ n, ‖x n‖ ≤ C) : ∃ y : E, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ z : E, Tendsto (fun n => ⟪x (φ n), z⟫_ℝ) atTop (𝓝 ⟪y, z⟫_ℝ) := by
  let ψ : ℕ → WeakDual ℝ E := fun n => StrongDual.toWeakDual (InnerProductSpace.toDual ℝ E (x n))
  have hmem : ∀ n, ψ n ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ E) C := by
    intro n
    simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right, ψ]
    rw [show WeakDual.toStrongDual (StrongDual.toWeakDual (InnerProductSpace.toDual ℝ E (x n))) =
      InnerProductSpace.toDual ℝ E (x n) from rfl, LinearIsometryEquiv.norm_map]
    exact hx n
  obtain ⟨ψ₀, -, φ, hφ, hlim⟩ := WeakDual.isSeqCompact_closedBall ℝ E 0 C hmem
  refine ⟨(InnerProductSpace.toDual ℝ E).symm (WeakDual.toStrongDual ψ₀), φ, hφ, fun z => ?_⟩
  have h := (WeakDual.eval_continuous z).continuousAt.tendsto.comp hlim
  simp only [Function.comp_def, ψ] at h
  rw [InnerProductSpace.toDual_symm_apply]
  exact h

/-! ### Continuous fields as elements of `L²` -/

theorem continuous_toE9 {W : R3 → M3} (hW : Continuous W) : Continuous fun x => toE9 (W x) := by
  simp_rw [toE9_eq_sum]
  exact continuous_finsetSum _ fun p _ => (hW.matrix_elem p.1 p.2).smul continuous_const

/-- A continuous matrix field as an element of `L²` of the cube. -/
def fieldL2 (L : ℝ) {W : R3 → M3} (hW : Continuous W) : L2M L :=
  (memLp_two_μBox3_of_continuous L (continuous_toE9 hW)).toLp _

theorem coeFn_fieldL2 (L : ℝ) {W : R3 → M3} (hW : Continuous W) :
    (fieldL2 L hW : R3 → E9) =ᵐ[μBox3 L] fun x => toE9 (W x) := MemLp.coeFn_toLp _

theorem frob_comm' (A B : M3) : frob A B = frob B A := by
  simp only [frob, mul_comm]

theorem inner_fieldL2_right {L : ℝ} (Z : L2M L) {W : R3 → M3} (hW : Continuous W) :
    ⟪Z, fieldL2 L hW⟫_ℝ = ∫ x, frob (ofE9 (Z x)) (W x) ∂(μBox3 L) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_fieldL2 L hW] with x hx
  rw [hx, real_inner_comm, inner_toE9_left, frob_comm']

theorem inner_fieldL2_left {L : ℝ} {W : R3 → M3} (hW : Continuous W) (Z : L2M L) :
    ⟪fieldL2 L hW, Z⟫_ℝ = ∫ x, frob (W x) (ofE9 (Z x)) ∂(μBox3 L) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_fieldL2 L hW] with x hx
  rw [hx, inner_toE9_left]

theorem inner_fieldL2 {L : ℝ} {W V : R3 → M3} (hW : Continuous W) (hV : Continuous V) :
    ⟪fieldL2 L hW, fieldL2 L hV⟫_ℝ = ∫ x, frob (W x) (V x) ∂(μBox3 L) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_fieldL2 L hW, coeFn_fieldL2 L hV] with x hx hx'
  rw [hx, hx', inner_toE9]

theorem norm_fieldL2_le {L B : ℝ} (hB : 0 ≤ B) {W : R3 → M3} (hW : Continuous W)
    (h : ∀ x ∈ boxSetND b3 L, ∀ i j, |W x i j| ≤ B) :
    ‖fieldL2 L hW‖ ≤ (μBox3 L).real univ ^ ((2 : ℝ≥0∞).toReal)⁻¹ * (9 * B) := by
  refine Lp.norm_le_of_ae_bound (by positivity) ?_
  filter_upwards [coeFn_fieldL2 L hW, ae_restrict_mem (measurableSet_boxSetND b3 L)] with x hx hx'
  rw [hx]
  exact norm_toE9_le (h x hx')

theorem closedBall_subset_box {R L : ℝ} (h : 2 * R < L) :
    Metric.closedBall (0 : R3) R ⊆ boxSetND b3 L :=
  (Metric.closedBall_subset_ball (show R < L / 2 by linarith)).trans
    (IsotropicExponentials3D.ball_subset_boxSetND (by linarith))

theorem norm_sq_fieldL2 {L R : ℝ} (h : 2 * R < L) {H : R3 → M3} (hH : Continuous H)
    (hHs : ∀ x, x ∉ Metric.closedBall (0 : R3) R → H x = 0) :
    ‖fieldL2 L hH‖ ^ 2 = ∫ x, frobSq (H x) := by
  rw [← real_inner_self_eq_norm_sq, inner_fieldL2]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
    simp [frob, hHs x fun h' => hx (closedBall_subset_box h h')]]
  simp only [frob, frobSq, sq]

/-! ### The data condition -/

/-- The boundary data do not see `A₀ + H` to first order: on weak `A₀`-solutions with `C²` data the
form of `H` is at most `D sup |H| ‖H‖`, with `D` depending on the data only. -/
def DataBound (L' : ℝ) {L c C : ℝ} (hL : 0 < L) (hc : 0 < c) {A₀ : AnisoMatR 3}
    (hA : ∀ i j, ContDiff ℝ 1 fun x => A₀ x i j) (hE : IsAnisoElliptic c C A₀)
    (D : (R3 → ℝ) → (R3 → ℝ) → ℝ) (H : R3 → M3) : Prop :=
  ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h) (δ : ℝ), 0 ≤ δ →
    (∀ x, frobSq (H x) ≤ δ ^ 2) →
      |∫ x, frob (H x) (ofE9 (liftData L' hL hc hA hE hg hh x)) ∂(μBox3 L')| ≤
        D g h * δ * √(∫ x, frobSq (H x))

/-! ### Bounds for one perturbation -/

/-- The norm controls the supremum. -/
theorem exists_sup_bound {γ : R3 → ℝ} (hγ : ContDiff ℝ ∞ γ) (hpos : ∀ x, 0 < γ x) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H : R3 → M3, Continuous H →
      (∀ x, x ∉ Metric.closedBall (0 : R3) R → H x = 0) → ∀ ε : ℝ, 0 < ε → SmallNorm γ H ε →
        ∀ x, frobSq (H x) ≤ (C * √ε) ^ 2 := by
  obtain ⟨g, hg1, hg⟩ := exists_sq_bounds hγ hpos R
  have hg0 : 0 < g := by linarith
  have hc0 := c0_nonneg
  refine ⟨g * (3 * ((1 + c0) / 2)), by positivity, fun H hH hHs ε hε hsm x => ?_⟩
  obtain ⟨hint, hsmall⟩ := hsm
  set r := √ε
  have hr : 0 < r := Real.sqrt_pos.2 hε
  have hrr : r ^ 2 = ε := Real.sq_sqrt hε.le
  set M := divSq γ H
  have hMe : ∀ i j, |M x i j| ≤ (1 + c0) / 2 * r := fun i j => by
    set f : R3 → ℂ := fun x => (M x i j : ℂ)
    have hfc : Continuous f := Complex.continuous_ofReal.comp (by
      simp only [M, divSq, Matrix.of_apply]
      exact (hH.matrix_elem i j).div (hγ.continuous.pow 2) fun x => (pow_pos (hpos x) 2).ne')
    have hfs : HasCompactSupport f :=
      HasCompactSupport.intro (isCompact_closedBall (0 : R3) R) fun x hx => by
        simp [f, M, divSq, hHs x hx]
    have hf1 := hfc.integrable_of_hasCompactSupport (μ := volume) hfs
    have hFc := continuous_hat hf1
    have hint' : Integrable fun κ => (1 + ‖κ‖ ^ 5) * ‖hat f κ‖ ^ 2 := hint i j
    have hF2 : Integrable fun κ => ‖hat f κ‖ ^ 2 :=
      hint'.mono' (hFc.norm.pow 2).aestronglyMeasurable (Eventually.of_forall fun κ => by
        rw [Real.norm_of_nonneg (by positivity)]
        exact le_mul_of_one_le_left (by positivity) (by linarith [pow_nonneg (norm_nonneg κ) 5]))
    have hF5 : Integrable fun κ => ‖κ‖ ^ 5 * ‖hat f κ‖ ^ 2 :=
      hint'.mono' ((continuous_norm.pow 5).mul (hFc.norm.pow 2)).aestronglyMeasurable
        (Eventually.of_forall fun κ => by
          rw [Real.norm_of_nonneg (by positivity)]
          gcongr; linarith)
    have hle : (∫ κ, ‖hat f κ‖ ^ 2) + ∫ κ, ‖κ‖ ^ 5 * ‖hat f κ‖ ^ 2 ≤ r ^ 2 := by
      rw [← integral_add hF2 hF5, hrr]
      refine le_trans (le_of_eq ?_) ((Finset.single_le_sum (f := fun j => ∫ κ, (1 + ‖κ‖ ^ 5) *
        ‖hatH M κ i j‖ ^ 2) (fun j _ => integral_nonneg fun κ => by positivity)
        (Finset.mem_univ j)).trans ((Finset.single_le_sum (f := fun i => ∑ j, ∫ κ,
          (1 + ‖κ‖ ^ 5) * ‖hatH M κ i j‖ ^ 2) (fun i _ => Finset.sum_nonneg fun j _ =>
            integral_nonneg fun κ => by positivity) (Finset.mem_univ i)).trans hsmall))
      refine integral_congr_ae (Eventually.of_forall fun κ => ?_)
      change _ = (1 + ‖κ‖ ^ 5) * ‖hat f κ‖ ^ 2
      ring
    obtain ⟨hi, hb⟩ := integral_norm_le hFc hF2 hF5 one_pos (inv_pos.2 hr)
    have h1 := (norm_le_integral_hat hfc hf1 hi x).trans hb
    have h3 : ‖f x‖ = |M x i j| := by simp [f]
    rw [← h3]
    refine h1.trans ?_
    calc (r⁻¹ * ((∫ κ, ‖hat f κ‖ ^ 2) + (∫ κ, ‖κ‖ ^ 5 * ‖hat f κ‖ ^ 2) / 1 ^ 5) +
          r⁻¹⁻¹ * (1 ^ 3 * c0)) / 2 ≤ (r⁻¹ * r ^ 2 + r⁻¹⁻¹ * (1 ^ 3 * c0)) / 2 := by
          rw [one_pow, div_one]; gcongr
      _ = (1 + c0) / 2 * r := by field_simp
  calc frobSq (H x) ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, (g * ((1 + c0) / 2 * r)) ^ 2 := by
        unfold frobSq
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (((entry_le hpos hg hHs i j x).1).trans
          (mul_le_mul_of_nonneg_left (hMe i j) hg0.le)) 2
    _ = _ := by simp; ring

theorem integral_frobSq_pos {R : ℝ} {H : R3 → M3} (hH : Continuous H)
    (hHs : ∀ x, x ∉ Metric.closedBall (0 : R3) R → H x = 0) (h0 : H ≠ 0) :
    0 < ∫ x, frobSq (H x) := by
  have hcont : Continuous fun x => frobSq (H x) := by
    unfold frobSq
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (hH.matrix_elem i j).pow 2
  have hcs : HasCompactSupport fun x => frobSq (H x) :=
    HasCompactSupport.intro (isCompact_closedBall (0 : R3) R) fun x hx => by
      simp [frobSq, hHs x hx]
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hi
  have hj' : H x i j ≠ 0 := hj
  refine hcont.integral_pos_of_hasCompactSupport_nonneg_ne_zero hcs
    (fun x => by unfold frobSq; positivity) (x := x) (ne_of_gt ?_)
  unfold frobSq
  exact Finset.sum_pos' (fun i _ => by positivity)
    ⟨i, Finset.mem_univ i, Finset.sum_pos' (fun j _ => by positivity)
      ⟨j, Finset.mem_univ j, by positivity⟩⟩

/-! ### Linear conditions on a perturbation as orthogonality -/

/-- The test field `γ⁻² c E_ij`. -/
def testField (γ c : R3 → ℝ) (i j : Fin 3) (x : R3) : M3 :=
  Matrix.of fun k l => if k = i ∧ l = j then (γ x ^ 2)⁻¹ * c x else 0

theorem continuous_testField {γ c : R3 → ℝ} (hγ : ContDiff ℝ ∞ γ) (hpos : ∀ x, 0 < γ x)
    (hc : Continuous c) (i j : Fin 3) : Continuous (testField γ c i j) := by
  refine continuous_matrix fun k l => ?_
  simp only [testField, Matrix.of_apply]
  split_ifs
  · exact ((hγ.continuous.pow 2).inv₀ fun x => (pow_pos (hpos x) 2).ne').mul hc
  · exact continuous_const

theorem frob_testField (γ c : R3 → ℝ) (i j : Fin 3) (A : M3) (x : R3) :
    frob A (testField γ c i j x) = A i j * ((γ x ^ 2)⁻¹ * c x) := by
  simp only [frob, testField, Matrix.of_apply, mul_ite, mul_zero, ite_and]
  simp

/-- The transform of `γ⁻² H` as a pair of inner products. -/
theorem hatH_eq_inner {L R : ℝ} (h : 2 * R < L) {γ : R3 → ℝ} (hγ : ContDiff ℝ ∞ γ)
    (hpos : ∀ x, 0 < γ x) {H : R3 → M3} (hH : Continuous H)
    (hHs : ∀ x, x ∉ Metric.closedBall (0 : R3) R → H x = 0) (κ : R3) (i j : Fin 3)
    (hre : Continuous fun x => (ew (cvec 0 (-κ)) x).re)
    (him : Continuous fun x => (ew (cvec 0 (-κ)) x).im) :
    hatH (divSq γ H) κ i j =
      (⟪fieldL2 L hH, fieldL2 L (continuous_testField hγ hpos hre i j)⟫_ℝ : ℂ) +
        (⟪fieldL2 L hH, fieldL2 L (continuous_testField hγ hpos him i j)⟫_ℝ : ℂ) * Complex.I := by
  have hz : ∀ (c : R3 → ℝ) x, x ∉ boxSetND b3 L → frob (H x) (testField γ c i j x) = 0 :=
    fun c x hx => by simp [frob, hHs x fun h' => hx (closedBall_subset_box h h')]
  have hint : ∀ c : R3 → ℝ, Continuous c →
      Integrable fun x => H x i j * ((γ x ^ 2)⁻¹ * c x) := fun c hc =>
    ((hH.matrix_elem i j).mul (((hγ.continuous.pow 2).inv₀ fun x =>
      (pow_pos (hpos x) 2).ne').mul hc)).integrable_of_hasCompactSupport
        (HasCompactSupport.intro (isCompact_closedBall (0 : R3) R) fun x hx => by simp [hHs x hx])
  rw [inner_fieldL2, inner_fieldL2, setIntegral_eq_integral_of_forall_compl_eq_zero (hz _),
    setIntegral_eq_integral_of_forall_compl_eq_zero (hz _)]
  simp only [frob_testField]
  rw [← integral_complex_ofReal, ← integral_complex_ofReal, ← integral_mul_const,
    ← integral_add (hint _ hre).ofReal ((hint _ him).ofReal.mul_const _)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [divSq_eq]
  conv_lhs => rw [← Complex.re_add_im (ew (cvec 0 (-κ)) x)]
  push_cast
  ring

/-- The normalisation as orthogonality to the fields `∇ψ ⊗ ∇y_l`. -/
theorem inner_slice_eq_zero {ι : Type*} {y : ι → R3 → ℝ} (hy : ∀ l, ContDiff ℝ ∞ (y l)) {L R : ℝ}
    (h : 2 * R < L) {H : R3 → M3} (hH : Continuous H)
    (hHs : ∀ x, x ∉ Metric.closedBall (0 : R3) R → H x = 0) (hg : InGauge y H) (l : ι)
    {ψ : R3 → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ)
    (hW : Continuous fun x => (Matrix.of fun i j => gradVec ψ x i * gradVec (y l) x j : M3)) :
    ⟪fieldL2 L hH, fieldL2 L hW⟫_ℝ = 0 := by
  have hφ : ContDiff ℝ 1 fun x => (ψ x : ℂ) := Complex.ofRealCLM.contDiff.comp hψ
  have hφc : HasCompactSupport fun x => (ψ x : ℂ) :=
    hψc.comp_left (g := fun t : ℝ => (t : ℂ)) Complex.ofReal_zero
  have hdy : ∀ k, Continuous fun x => gradVec (y l) x k :=
    continuous_gradVec_coord_h1 ((hy l).of_le (by simp))
  have hdψ : ∀ k, Continuous fun x => gradVec ψ x k := continuous_gradVec_coord_h1 hψ
  have hci : ∀ i, Continuous fun x => ∑ k, H x i k * gradVec (y l) x k := fun i =>
    continuous_finsetSum _ fun k _ => (hH.matrix_elem i k).mul (hdy k)
  have hsi : ∀ i, HasCompactSupport fun x => ∑ k, H x i k * gradVec (y l) x k := fun i =>
    HasCompactSupport.intro (isCompact_closedBall (0 : R3) R) fun x hx => by simp [hHs x hx]
  have hF : ∀ i, Integrable fun x => ∑ k, (H x i k : ℂ) * (pd (y l) k x : ℂ) := fun i => by
    refine (((hci i).integrable_of_hasCompactSupport (hsi i)).ofReal (𝕜 := ℂ)).congr
      (Eventually.of_forall fun x => ?_)
    simp [pd, gradVec]
  have h0 := IsWeakDivFree.c1 (hg l) hF hφ hφc
  have hd : ∀ x i, fderiv ℝ (fun x => (ψ x : ℂ)) x (EuclideanSpace.single i (1 : ℝ)) =
      (gradVec ψ x i : ℂ) := fun x i => by
    have := (Complex.ofRealCLM.hasFDerivAt.comp x
      (hψ.differentiable (by simp) x).hasFDerivAt).fderiv
    rw [show (fun x => (ψ x : ℂ)) = Complex.ofRealCLM ∘ ψ from rfl, this]
    rfl
  have hint : ∀ i, Integrable fun x => (∑ k, H x i k * gradVec (y l) x k) * gradVec ψ x i :=
    fun i => ((hci i).mul (hdψ i)).integrable_of_hasCompactSupport (hsi i).mul_right
  rw [inner_fieldL2, setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
    simp [frob, hHs x fun h' => hx (closedBall_subset_box h h')]]
  have h1 : ((∑ i, ∫ x, (∑ k, H x i k * gradVec (y l) x k) * gradVec ψ x i : ℝ) : ℂ) = 0 := by
    rw [← h0]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [hd]
    push_cast
    rfl
  rw [← Complex.ofReal_eq_zero.1 h1, ← integral_finsetSum _ fun i _ => hint i]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [frob, Matrix.of_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-! ### The theorem -/

/-- **Small unseen perturbations vanish.** -/
theorem eq_zero_of_unseen {ι : Type*} [Finite ι] {L' L c C : ℝ} (hL : 0 < L) (hL' : 0 < L')
    (hL'L : L' < L) (hc : 0 < c) {γ : R3 → ℝ} (hγ : ContDiff ℝ ∞ γ) (hpos : ∀ x, 0 < γ x)
    (hA : ∀ i j, ContDiff ℝ 1 fun x => ((γ x) ^ 2 • (1 : M3)) i j)
    (hE : IsAnisoElliptic c C fun x => (γ x) ^ 2 • (1 : M3)) {KA : ℝ≥0}
    (hAL : ∀ i j, LipschitzWith KA fun x => ((γ x) ^ 2 • (1 : M3)) i j)
    {y : ι → R3 → ℝ} (hy : ∀ l, ContDiff ℝ ∞ (y l))
    (hsol : ∀ l, ∀ x ∈ boxSetND b3 L',
      ∑ j, gradVec (fun z => (γ z) ^ 2 * gradVec (y l) z j) x j = 0)
    (hspan : Spanning L' y) {R R' : ℝ} (hR : 0 ≤ R) (hRR : R < R') (hRL : 2 * R < L')
    (D : (R3 → ℝ) → (R3 → ℝ) → ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ H : R3 → M3, Unseen y γ R R' H → SmallNorm γ H ε →
      DataBound L' hL hc hA hE D H → H = 0 := by
  cases nonempty_fintype ι
  obtain ⟨a, ha⟩ := exists_frame hy hR (show R < L' / 2 by linarith) fun x hx v hv => by
    have := hspan x (InteriorGaugeKernelSubCube3D.boxSetND_subset_closedBox3 L'
      (IsotropicExponentials3D.ball_subset_boxSetND (by linarith) hx)) (WithLp.toLp 2 v) hv
    simpa using this
  obtain ⟨ε₀, K, c', hε₀, hc', hlow⟩ := low_frequencies hy hR hRR ha hγ hpos
  obtain ⟨S, hS, hsup⟩ := exists_sup_bound hγ hpos R
  by_contra hcon
  push Not at hcon
  have hεn : ∀ n : ℕ, 0 < min ε₀ (1 / ((n : ℝ) + 1)) := fun n => lt_min hε₀ (by positivity)
  choose H hU hN hB h0 using fun n : ℕ => hcon _ (hεn n)
  set Y : ℕ → ℝ := fun n => ∫ x, frobSq (H n x)
  have hY : ∀ n, 0 < Y n := fun n => integral_frobSq_pos (hU n).cont (hU n).zero_off (h0 n)
  have hs : ∀ n, 0 < √(Y n) := fun n => Real.sqrt_pos.2 (hY n)
  set z : ℕ → L2M L' := fun n => (√(Y n))⁻¹ • fieldL2 L' (hU n).cont
  have hzn : ∀ n, ‖z n‖ ≤ 1 := fun n => by
    have h1 : ‖fieldL2 L' (hU n).cont‖ = √(Y n) := by
      rw [← Real.sqrt_sq (norm_nonneg (fieldL2 L' (hU n).cont)),
        norm_sq_fieldL2 hRL _ (hU n).zero_off]
    simp only [z]
    rw [norm_smul, h1, Real.norm_of_nonneg (by have := hs n; positivity),
      inv_mul_cancel₀ (hs n).ne']
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  obtain ⟨Z, φ, hφ, hlim⟩ := exists_weak_subseq z hzn
  have hz0 : ∀ W : L2M L', (∀ n, ⟪z n, W⟫_ℝ = 0) → ⟪Z, W⟫_ℝ = 0 := fun W hW =>
    tendsto_nhds_unique (hlim W) (by simp [hW])
  -- the weak limit is symmetric
  have hsym : ∀ᵐ x ∂(μBox3 L'), (ofE9 (Z x))ᵀ = ofE9 (Z x) := by
    have hent : ∀ i j, MemLp (fun x => ofE9 (Z x) i j) 2 (μBox3 L') := fun i j =>
      (Lp.memLp Z).continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) (i, j))
    have hm : MemLp (fun x => toE9 (ofE9 (Z x) - (ofE9 (Z x))ᵀ)) 2 (μBox3 L') :=
      memLp_toE9_of_entries fun i j => (hent i j).sub (hent j i)
    have h1 : ⟪Z, hm.toLp _⟫_ℝ = 0 := hz0 _ fun n => by
      simp only [z]
      rw [inner_smul_left, inner_fieldL2_left]
      refine mul_eq_zero_of_right _ (integral_eq_zero_of_ae ?_)
      filter_upwards [hm.coeFn_toLp] with x hx
      rw [hx]
      have hS := fun i j => (hU n).symm x |>.apply i j
      simp only [frob, ofE9_toE9, Matrix.sub_apply, Matrix.transpose_apply, Fin.sum_univ_three,
        Pi.zero_apply]
      rw [hS 0 1, hS 0 2, hS 1 2]
      ring
    rw [L2.inner_def] at h1
    have h2 : ∀ᵐ x ∂(μBox3 L'), ⟪Z x, hm.toLp _ x⟫_ℝ =
        (∑ i, ∑ j, (ofE9 (Z x) i j - ofE9 (Z x) j i) ^ 2) / 2 := by
      filter_upwards [hm.coeFn_toLp] with x hx
      rw [hx, real_inner_comm, inner_toE9_left]
      simp only [frob, Matrix.sub_apply, Matrix.transpose_apply, Fin.sum_univ_three]
      ring
    rw [integral_congr_ae h2] at h1
    have h3 := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun x => by
      simp only [Pi.zero_apply]; positivity) ((L2.integrable_inner Z _).congr h2)).1 h1
    filter_upwards [h3] with x hx
    ext i j
    simp only [Pi.zero_apply, div_eq_zero_iff, OfNat.ofNat_ne_zero, or_false] at hx
    have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      sq_nonneg _).1 hx j (Finset.mem_univ j)
    have h5 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).1 h4 i (Finset.mem_univ i)
    rw [Matrix.transpose_apply]
    exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h5)
  -- it satisfies the divergence condition
  have hslice : InSlice L' y Z := fun l ψ hψ hψc => by
    have hW : Continuous fun x =>
        (Matrix.of fun i j => gradVec ψ x i * gradVec (y l) x j : M3) :=
      continuous_matrix fun i j => (continuous_gradVec_coord_h1 hψ i).mul
        (continuous_gradVec_coord_h1 ((hy l).of_le (by simp)) j)
    have h1 := hz0 (fieldL2 L' hW) fun n => by
      simp only [z]
      rw [inner_smul_left, inner_slice_eq_zero hy hRL (hU n).cont (hU n).zero_off (hU n).gauge l
        hψ hψc hW, mul_zero]
    rw [inner_fieldL2_right] at h1
    rw [← h1]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [frob, Matrix.of_apply]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  -- it is in the kernel of the linearized problem
  have hdata : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h),
      ⟪Z, liftData L' hL hc hA hE hg hh⟫_ℝ = 0 := fun g h hg hh => by
    set W := liftData L' hL hc hA hE hg hh
    set e : ℕ → ℝ := fun n => min ε₀ (1 / ((n : ℝ) + 1))
    have he : Tendsto e atTop (𝓝 0) := by
      refine squeeze_zero (fun n => (hεn n).le) (fun n => min_le_right _ _) ?_
      exact tendsto_one_div_add_atTop_nhds_zero_nat
    have h1 : ∀ n, |⟪z n, W⟫_ℝ| ≤ D g h * (S * √(e n)) := fun n => by
      have h2 := hB n g h hg hh (S * √(e n)) (by positivity)
        (hsup _ (hU n).cont (hU n).zero_off _ (hεn n) (hN n))
      simp only [z]
      rw [inner_smul_left, inner_fieldL2_left, abs_mul]
      have h3 : |(starRingEnd ℝ) (√(Y n))⁻¹| = (√(Y n))⁻¹ := by
        rw [conj_trivial, abs_of_pos (inv_pos.2 (hs n))]
      rw [h3, inv_mul_le_iff₀ (hs n), mul_comm (√(Y n))]
      exact h2
    have h4 : Tendsto (fun n => D g h * (S * √(e n))) atTop (𝓝 0) := by
      have h5 := (Real.continuous_sqrt.tendsto 0).comp he
      rw [Real.sqrt_zero] at h5
      simpa using (h5.const_mul S).const_mul (D g h)
    have h6 : Tendsto (fun n => ⟪z n, W⟫_ℝ) atTop (𝓝 0) :=
      squeeze_zero_norm (fun n => (Real.norm_eq_abs _).trans_le (h1 n)) h4
    exact tendsto_nhds_unique (hlim W) (h6.comp hφ.tendsto_atTop)
  have hZ : Z = 0 := slice_injective hL hL' hL'L hc hγ hpos hA hE hAL
    (fun l => (hy l).of_le (by simp)) hsol hspan Z hsym hdata hslice
  -- so the low frequencies tend to zero
  have hre : ∀ κ : R3, Continuous fun x => (ew (cvec 0 (-κ)) x).re := fun κ =>
    Complex.continuous_re.comp (contDiff_ew _).continuous
  have him : ∀ κ : R3, Continuous fun x => (ew (cvec 0 (-κ)) x).im := fun κ =>
    Complex.continuous_im.comp (contDiff_ew _).continuous
  set F : ℕ → Fin 3 → Fin 3 → R3 → ℂ := fun n i j κ =>
    (((√(Y (φ n)))⁻¹ : ℝ) : ℂ) * hatH (divSq γ (H (φ n))) κ i j
  have hFe : ∀ n i j κ, F n i j κ =
      (⟪z (φ n), fieldL2 L' (continuous_testField hγ hpos (hre κ) i j)⟫_ℝ : ℂ) +
        (⟪z (φ n), fieldL2 L' (continuous_testField hγ hpos (him κ) i j)⟫_ℝ : ℂ) * Complex.I :=
    fun n i j κ => by
      simp only [F, z]
      rw [hatH_eq_inner hRL hγ hpos (hU (φ n)).cont (hU (φ n)).zero_off κ i j (hre κ) (him κ),
        real_inner_smul_left, real_inner_smul_left]
      push_cast
      ring
  have hFt : ∀ i j κ, Tendsto (fun n => F n i j κ) atTop (𝓝 0) := fun i j κ => by
    simp only [hFe]
    have h1 := hlim (fieldL2 L' (continuous_testField hγ hpos (hre κ) i j))
    have h2 := hlim (fieldL2 L' (continuous_testField hγ hpos (him κ) i j))
    rw [hZ, inner_zero_left] at h1 h2
    have h3 := ((Complex.continuous_ofReal.tendsto 0).comp h1).add
      (((Complex.continuous_ofReal.tendsto 0).comp h2).mul_const Complex.I)
    simpa using h3
  obtain ⟨G, hG⟩ := (isCompact_closedBox3 L').exists_bound_of_continuousOn
    (f := fun x => (γ x ^ 2)⁻¹)
    ((hγ.continuous.pow 2).inv₀ fun x => (pow_pos (hpos x) 2).ne').continuousOn
  set G' := max G 0
  have hG' : 0 ≤ G' := le_max_right _ _
  set B := (μBox3 L').real univ ^ ((2 : ℝ≥0∞).toReal)⁻¹ * (9 * G')
  have hB0 : 0 ≤ B := by positivity
  have hWb : ∀ (i j : Fin 3) {t : R3 → ℝ} (ht : Continuous t), (∀ x, |t x| ≤ 1) →
      ‖fieldL2 L' (continuous_testField hγ hpos ht i j)‖ ≤ B := fun i j t ht h1 => by
    refine norm_fieldL2_le hG' _ fun x hx k l => ?_
    simp only [testField, Matrix.of_apply]
    split_ifs
    · rw [abs_mul]
      calc _ ≤ G' * 1 := mul_le_mul
              ((hG x (InteriorGaugeKernelSubCube3D.boxSetND_subset_closedBox3 L' hx)).trans
              (le_max_left _ _)) (h1 x) (abs_nonneg _) hG'
        _ = G' := mul_one _
    · simpa using hG'
  have hFb : ∀ n i j κ, ‖F n i j κ‖ ≤ 2 * B := fun n i j κ => by
    have hb : ∀ W : L2M L', ‖W‖ ≤ B → ‖((⟪z (φ n), W⟫_ℝ : ℝ) : ℂ)‖ ≤ B := fun W hW => by
      rw [Complex.norm_real]
      refine (norm_inner_le_norm _ _).trans ?_
      calc _ ≤ 1 * B := mul_le_mul (hzn _) hW (norm_nonneg _) zero_le_one
        _ = B := one_mul B
    rw [hFe, two_mul]
    refine (norm_add_le _ _).trans (add_le_add (hb _ (hWb i j (hre κ) fun x =>
      (Complex.abs_re_le_norm _).trans_eq (norm_ew_imag _ x))) ?_)
    rw [norm_mul, Complex.norm_I, mul_one]
    exact hb _ (hWb i j (him κ) fun x =>
      (Complex.abs_im_le_norm _).trans_eq (norm_ew_imag _ x))
  have hFc : ∀ n i j, Continuous (F n i j) := fun n i j => by
    refine continuous_const.mul ?_
    have hf : Continuous fun x => (divSq γ (H (φ n)) x i j : ℂ) :=
        Complex.continuous_ofReal.comp (by
      simp only [divSq, Matrix.of_apply]
      exact ((hU (φ n)).cont.matrix_elem i j).div (hγ.continuous.pow 2)
        fun x => (pow_pos (hpos x) 2).ne')
    exact continuous_hat (hf.integrable_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_closedBall (0 : R3) R) fun x hx => by
        simp [divSq, (hU (φ n)).zero_off x hx]))
  have hI : ∀ i j, Tendsto (fun n => ∫ κ in Metric.closedBall (0 : R3) K, ‖F n i j κ‖ ^ 2) atTop
      (𝓝 0) := fun i j => by
    have h1 := tendsto_integral_of_dominated_convergence
      (μ := volume.restrict (Metric.closedBall (0 : R3) K)) (F := fun n κ => ‖F n i j κ‖ ^ 2)
      (f := fun _ => (0 : ℝ)) (fun _ => (2 * B) ^ 2)
      (fun n => ((hFc n i j).norm.pow 2).aestronglyMeasurable)
      (integrableOn_const measure_closedBall_lt_top.ne)
      (fun n => Eventually.of_forall fun κ => by
        rw [Real.norm_of_nonneg (by positivity)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hFb n i j κ) 2)
      (Eventually.of_forall fun κ => by simpa using (hFt i j κ).norm.pow 2)
    simpa using h1
  have hsum : Tendsto (fun n => ∑ i, ∑ j, ∫ κ in Metric.closedBall (0 : R3) K, ‖F n i j κ‖ ^ 2)
      atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun i _ =>
      tendsto_finsetSum Finset.univ fun j _ => hI i j
  refine absurd (ge_of_tendsto' hsum fun n => ?_) (not_le.2 hc')
  have h1 := hlow (H (φ n)) (hU _) ((hN _).mono (min_le_left _ _))
  have h2 : ∀ i j, ∫ κ in Metric.closedBall (0 : R3) K, ‖F n i j κ‖ ^ 2 =
      (Y (φ n))⁻¹ * ∫ κ in Metric.closedBall (0 : R3) K,
        ‖hatH (divSq γ (H (φ n))) κ i j‖ ^ 2 := fun i j => by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun κ => ?_)
    simp only [F]
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (hs _).le),
      inv_pow, Real.sq_sqrt (hY _).le]
  simp only [h2, ← Finset.mul_sum]
  rw [← div_eq_inv_mul, le_div_iff₀ (hY _)]
  exact h1

end MathlibExt.Analysis.Scattering.IsotropicVanishing3D
