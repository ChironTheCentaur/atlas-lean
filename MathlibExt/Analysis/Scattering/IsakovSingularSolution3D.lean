/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.IsakovMonotonicityExclusion3D
public import MathlibExt.Analysis.Scattering.LInfLayeredCalderonAndRunge3D

/-!
# The singular solution `G₂ = Φ(· - y) + V_y` for a jump conductivity (AH86, rung 3)

For Isakov's argument in the monotonicity form (`IsakovMonotonicityExclusion3D`) we need, for
`γ₂ = 1` outside an inclusion `D₂` and a pole `y` at distance `≥ d` from `D₂`, a solution of
`div(γ₂ ∇G) = 0` of the form `G = Φ(· - y) + V_y`, with the energy of the correction bounded
uniformly in `y`. Since `Φ(· - y)` is harmonic off `y`, `G` solves the equation exactly when
`div(γ₂ ∇V) = -div((γ₂ - 1) ∇Φ(· - y))`, whose source lives on `D₂`, where `∇Φ(· - y)` is
bounded by `1/(4π d²)`. Lax–Milgram on `H¹₀(Q_L)` (`exists_h10_weak_solution`, AH68) solves it.

* `embedGrad`: `ℝ³ → ℝ⁴` into the gradient slots, an isometry with
  `⟪embedGrad v, w⟫ = ⟪v, gradProjCLM w⟫`.
* `isoMat`, `isMeasurableAnisoElliptic_isoMat`: the isotropic tensor `γ I` is elliptic.
* `corrSourceLp`: the source `-(γ - 1) ∇Φ(· - y)` as an element of `L²(Q_L; ℝ⁴)`, with
  `norm_corrSourceLp_sq_le` (uniform in `y`) and `inner_corrSourceLp`.
* `exists_singular_correction`: the correction `V_y ∈ H¹₀(Q_L)` with the weak equation
  `∫ γ ∇V_y · ∇e = -∫ (γ - 1) ∇Φ(· - y) · ∇e` for all `e ∈ H¹₀(Q_L)` and
  `∫_{Q_L} |∇V_y|² ≤ corrConst L λ Λ d`, a constant independent of `y`.

## Not proved here
That `Φ(· - y)` is weakly harmonic on `Q_L \ {y}` (classical), hence that `G = Φ + V_y` solves
`div(γ ∇G) = 0` there; the Runge step; the topology step.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.IsakovSingularSolution3D

open MeasureTheory Filter Topology Metric Set Real
open scoped RealInnerProductSpace
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D
open MathlibExt.Analysis.Scattering.LInfLayeredCalderonAndRunge3D
open MathlibExt.Analysis.Scattering.IsakovMonotonicityExclusion3D (gradFund norm_gradFund_sq)

/-! ### Embedding a gradient into the jet space -/

/-- `ℝ³ → ℝ⁴`, `v ↦ (0, v₀, v₁, v₂)`: put a vector into the gradient slots of a jet. -/
def embedGradₗ : R3 →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) where
  toFun v := WithLp.toLp 2 (Fin.cases 0 fun j : Fin 3 => v j)
  map_add' v w := by
    ext k; refine Fin.cases ?_ (fun j => ?_) k <;> simp
  map_smul' c v := by
    ext k; refine Fin.cases ?_ (fun j => ?_) k <;> simp

/-- `embedGradₗ` as a continuous linear map. -/
def embedGrad : R3 →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearMap.toContinuousLinearMap embedGradₗ

theorem embedGrad_apply_zero (v : R3) : embedGrad v 0 = 0 := rfl

theorem embedGrad_apply_succ (v : R3) (j : Fin 3) : embedGrad v j.succ = v j := rfl

theorem inner_embedGrad (v : R3) (w : EuclideanSpace ℝ (Fin 4)) :
    ⟪embedGrad v, w⟫ = ⟪v, gradProjCLM w⟫ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct]
  rw [Fin.sum_univ_succ]
  have e0 : (embedGrad v).ofLp 0 = 0 := rfl
  have es : ∀ i : Fin 3, (embedGrad v).ofLp i.succ = v.ofLp i := fun _ => rfl
  have gs : ∀ i : Fin 3, (gradProjCLM w).ofLp i = w.ofLp i.succ := fun _ => rfl
  simp only [e0, es, gs, mul_zero, zero_add]

theorem norm_embedGrad (v : R3) : ‖embedGrad v‖ = ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_succ]
  simp [embedGrad, embedGradₗ]

/-! ### The isotropic tensor -/

/-- The isotropic conductivity tensor `γ I`. -/
def isoMat (γ : R3 → ℝ) : AnisoMatR 3 := fun x => γ x • (1 : Matrix (Fin 3) (Fin 3) ℝ)

theorem dotProduct_isoMat (γ : R3 → ℝ) (x : R3) (v w : Fin 3 → ℝ) :
    dotProduct v ((isoMat γ x).mulVec w) = γ x * ∑ i : Fin 3, v i * w i := by
  simp only [isoMat, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct, Pi.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem isMeasurableAnisoElliptic_isoMat {L lam Lam : ℝ} {γ : R3 → ℝ}
    (hm : AEStronglyMeasurable γ (μBox3 L)) (hb : ∀ᵐ x ∂(μBox3 L), lam ≤ γ x ∧ γ x ≤ Lam) :
    IsMeasurableAnisoElliptic L lam Lam (isoMat γ) := by
  refine ⟨fun i j => ?_, ?_⟩
  · simp only [isoMat, Matrix.smul_apply, smul_eq_mul]
    exact hm.mul aestronglyMeasurable_const
  · filter_upwards [hb] with x hx
    refine ⟨?_, fun v => ?_⟩
    · simp [isoMat, Matrix.IsSymm, Matrix.transpose_smul]
    · rw [dotProduct_isoMat]
      have h0 : 0 ≤ ∑ i : Fin 3, v i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      simp only [← sq]
      constructor <;> nlinarith [hx.1, hx.2]

/-! ### The source term -/

/-- Pointwise source `-(γ(x) - 1) ∇Φ(x - y)`, in the gradient slots. -/
def corrSource (γ : R3 → ℝ) (y x : R3) : EuclideanSpace ℝ (Fin 4) :=
  (-(γ x - 1)) • embedGrad (gradFund y x)

theorem measurable_gradFund (y : R3) : Measurable (gradFund y) := by
  unfold gradFund; fun_prop

/-- Hypotheses on the background conductivity: measurable, between `λ` and `Λ` on `Q_L`, equal to
`1` outside `D₂`, and the pole `y` at distance `≥ d` from `D₂`. -/
structure SingularSetup (L lam Lam d : ℝ) (γ : R3 → ℝ) (D₂ : Set R3) (y : R3) : Prop where
  hL : 0 < L
  hlam : 0 < lam
  hd : 0 < d
  hm : AEStronglyMeasurable γ (μBox3 L)
  hb : ∀ᵐ x ∂(μBox3 L), lam ≤ γ x ∧ γ x ≤ Lam
  hone : ∀ x, x ∉ D₂ → γ x = 1
  hfar : ∀ x ∈ D₂, d ≤ dist x y

/-- The uniform pointwise bound `(Λ + 1)/(4π d²)` of the source. -/
def srcBound (Lam d : ℝ) : ℝ := (|Lam| + 1) / (4 * π * d ^ 2)

theorem norm_gradFund (y x : R3) : ‖gradFund y x‖ = (4 * π)⁻¹ * (‖x - y‖ ^ 2)⁻¹ := by
  rcases eq_or_ne x y with rfl | hxy
  · simp [gradFund]
  have h0 : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  rw [gradFund, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
  field_simp

theorem norm_corrSource_le {L lam Lam d : ℝ} {γ : R3 → ℝ} {D₂ : Set R3} {y : R3}
    (h : SingularSetup L lam Lam d γ D₂ y) :
    ∀ᵐ x ∂(μBox3 L), ‖corrSource γ y x‖ ≤ srcBound Lam d := by
  filter_upwards [h.hb] with x hx
  have hd := h.hd
  have hS : 0 ≤ srcBound Lam d := by unfold srcBound; positivity
  by_cases hxD : x ∈ D₂
  · have hxy : d ≤ ‖x - y‖ := by rw [← dist_eq_norm]; exact h.hfar x hxD
    have hpos : 0 < ‖x - y‖ := hd.trans_le hxy
    rw [corrSource, norm_smul, norm_embedGrad, norm_gradFund, norm_neg, Real.norm_eq_abs, srcBound]
    have h1 : |γ x - 1| ≤ |Lam| + 1 := by
      rw [abs_le]; constructor <;> nlinarith [le_abs_self Lam, h.hlam, hx.1, hx.2]
    have h2 : (4 * π)⁻¹ * (‖x - y‖ ^ 2)⁻¹ ≤ 1 / (4 * π * d ^ 2) := by
      rw [← mul_inv, one_div]
      exact inv_anti₀ (by positivity) (by gcongr)
    calc |γ x - 1| * ((4 * π)⁻¹ * (‖x - y‖ ^ 2)⁻¹) ≤ (|Lam| + 1) * (1 / (4 * π * d ^ 2)) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = _ := by ring
  · simp [corrSource, h.hone x hxD, hS]

theorem memLp_corrSource {L lam Lam d : ℝ} {γ : R3 → ℝ} {D₂ : Set R3} {y : R3}
    (h : SingularSetup L lam Lam d γ D₂ y) : MemLp (corrSource γ y) 2 (μBox3 L) := by
  refine MemLp.of_bound ?_ (srcBound Lam d) (norm_corrSource_le h)
  exact ((h.hm.sub aestronglyMeasurable_const).neg).smul
    (embedGrad.continuous.comp_aestronglyMeasurable (measurable_gradFund y).aestronglyMeasurable)

/-- The source as an element of `L²(Q_L; ℝ⁴)`. -/
def corrSourceLp {L lam Lam d : ℝ} {γ : R3 → ℝ} {D₂ : Set R3} {y : R3}
    (h : SingularSetup L lam Lam d γ D₂ y) : H1Ambient L :=
  (memLp_corrSource h).toLp _

/-- The uniform bound `‖F_y‖² ≤ L³ (srcBound Λ d)²`, independent of the pole. -/
theorem norm_corrSourceLp_sq_le {L lam Lam d : ℝ} {γ : R3 → ℝ} {D₂ : Set R3} {y : R3}
    (h : SingularSetup L lam Lam d γ D₂ y) :
    ‖corrSourceLp h‖ ^ 2 ≤ L ^ 3 * srcBound Lam d ^ 2 := by
  have hS : 0 ≤ srcBound Lam d := by have := h.hd; unfold srcBound; positivity
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  have hae := (memLp_corrSource h).coeFn_toLp
  calc ∫ x, ⟪corrSourceLp h x, corrSourceLp h x⟫ ∂(μBox3 L)
      ≤ ∫ _x, srcBound Lam d ^ 2 ∂(μBox3 L) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun x => real_inner_self_nonneg)
          (integrable_const _) ?_
        filter_upwards [hae, norm_corrSource_le h] with x hx hb
        rw [corrSourceLp, hx, real_inner_self_eq_norm_sq]
        exact pow_le_pow_left₀ (norm_nonneg _) hb 2
    _ = L ^ 3 * srcBound Lam d ^ 2 := by
        rw [integral_const, smul_eq_mul, measureReal_def, Measure.restrict_apply_univ,
          volume_boxSetND_b3 h.hL, ENNReal.toReal_ofReal (by have := h.hL; positivity)]

/-- `⟪F_y, U⟫ = -∫ (γ - 1) ∇Φ(· - y) · ∇U`. -/
theorem inner_corrSourceLp {L lam Lam d : ℝ} {γ : R3 → ℝ} {D₂ : Set R3} {y : R3}
    (h : SingularSetup L lam Lam d γ D₂ y) (U : H1Box3 L) :
    ⟪corrSourceLp h, U.1⟫ = -∫ x, (γ x - 1) * ⟪gradFund y x, h1GradLp L U x⟫ ∂(μBox3 L) := by
  rw [MeasureTheory.L2.inner_def, ← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_corrSource h).coeFn_toLp, gradProjCLM.coeFn_compLp U.1] with x hx hg
  change ⟪((memLp_corrSource h).toLp _) x, U.1 x⟫ = _
  have hg' : h1GradLp L U x = gradProjCLM (U.1 x) := hg
  rw [hx, hg', corrSource, inner_smul_left, inner_embedGrad]
  simp only [conj_trivial]
  ring

/-! ### The correction -/

/-- The uniform energy constant `(1 + L²/12) L³ (srcBound Λ d)² / λ²`. -/
def corrConst (L lam Lam d : ℝ) : ℝ := (1 + L ^ 2 / 12) * (L ^ 3 * srcBound Lam d ^ 2) / lam ^ 2

/-- **The singular-solution correction.** Under `SingularSetup`, there is `V ∈ H¹₀(Q_L)` with
`∫ γ ∇V · ∇e = -∫ (γ - 1) ∇Φ(· - y) · ∇e` for every `e ∈ H¹₀(Q_L)`, and
`‖∇V‖²_{L²(Q_L)} ≤ corrConst L λ Λ d`, a bound that does not depend on the pole `y`. -/
theorem exists_singular_correction {L lam Lam d : ℝ} {γ : R3 → ℝ} {D₂ : Set R3} {y : R3}
    (h : SingularSetup L lam Lam d γ D₂ y) :
    ∃ V ∈ H10Box3 L h.hL,
      (∀ e ∈ H10Box3 L h.hL, h1AnisoBilin L (isoMat γ) V e =
        -∫ x, (γ x - 1) * ⟪gradFund y x, h1GradLp L e x⟫ ∂(μBox3 L)) ∧
      h1GradNormSq L V ≤ corrConst L lam Lam d := by
  have hE := isMeasurableAnisoElliptic_isoMat h.hm h.hb
  obtain ⟨V, hV, hweak⟩ := exists_h10_weak_solution h.hL h.hlam hE (corrSourceLp h)
  refine ⟨V, hV, fun e he => by rw [hweak e he, inner_corrSourceLp], ?_⟩
  -- coercivity: `λ g ≤ B(V,V) = ⟪F,V⟫ ≤ ‖F‖ ‖V‖`, Poincaré `‖V‖² ≤ K g`
  set g := h1GradNormSq L V
  set K := 1 + L ^ 2 / 12
  have hg0 : 0 ≤ g := sq_nonneg _
  have hK : 0 < K := by positivity
  have hcoer := h1AnisoBilin_ge_elliptic_meas h.hL h.hlam hE V
  rw [hweak V hV] at hcoer
  have hcs : ⟪corrSourceLp h, V.1⟫ ≤ ‖corrSourceLp h‖ * ‖V‖ := real_inner_le_norm _ _
  have hpoin : ‖V‖ ^ 2 ≤ K * g := h10_norm_sq_le_grad h.hL hV
  have hF := norm_corrSourceLp_sq_le h
  have hlam := h.hlam
  -- square: `λ² g² ≤ ‖F‖² ‖V‖² ≤ ‖F‖² K g`
  have hsq : (lam * g) ^ 2 ≤ ‖corrSourceLp h‖ ^ 2 * (K * g) := by
    have h1 : lam * g ≤ ‖corrSourceLp h‖ * ‖V‖ := hcoer.trans hcs
    have h2 : 0 ≤ lam * g := by positivity
    calc (lam * g) ^ 2 ≤ (‖corrSourceLp h‖ * ‖V‖) ^ 2 := pow_le_pow_left₀ h2 h1 2
      _ = ‖corrSourceLp h‖ ^ 2 * ‖V‖ ^ 2 := by ring
      _ ≤ ‖corrSourceLp h‖ ^ 2 * (K * g) := by gcongr
  unfold corrConst
  rw [le_div_iff₀ (by positivity)]
  rcases hg0.eq_or_lt with hg | hg
  · rw [← hg, zero_mul]; exact mul_nonneg hK.le (mul_nonneg (pow_nonneg h.hL.le 3) (sq_nonneg _))
  · have : lam ^ 2 * g ≤ ‖corrSourceLp h‖ ^ 2 * K := by
      have := hsq; rw [mul_pow] at this; nlinarith
    calc g * lam ^ 2 = lam ^ 2 * g := by ring
      _ ≤ ‖corrSourceLp h‖ ^ 2 * K := this
      _ ≤ (L ^ 3 * srcBound Lam d ^ 2) * K := by gcongr
      _ = K * (L ^ 3 * srcBound Lam d ^ 2) := by ring

/-! ### Feeding `IsakovNearFarData` -/

/-- The weak gradient energy on any part `A` of the cube is at most the full `‖∇u‖²`. -/
theorem lintegral_grad_sq_le {L : ℝ} (u : H1Box3 L) {A : Set R3} (hA : A ⊆ boxSetND b3 L) :
    ∫⁻ x in A, ENNReal.ofReal (‖h1GradLp L u x‖ ^ 2) ≤ ENNReal.ofReal (h1GradNormSq L u) := by
  set f := h1GradLp L u
  have hint : Integrable (fun x => ‖f x‖ ^ 2) (μBox3 L) := by
    simpa using (Lp.memLp f).integrable_norm_pow (p := 2) two_ne_zero
  have heq : h1GradNormSq L u = ∫ x, ‖f x‖ ^ 2 ∂(μBox3 L) := by
    unfold h1GradNormSq
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]; rfl
  rw [heq, integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => by positivity)
    hint.aestronglyMeasurable, ENNReal.ofReal_toReal hint.lintegral_lt_top.ne]
  exact lintegral_mono_set hA

/-- **The correction field of `IsakovNearFarData`.** For every pole `y` at distance `≥ d` from
`D₂` there is a correction `V_y ∈ H¹₀(Q_L)` solving the weak equation, whose gradient energy on
any `A ⊆ Q_L` (in particular `D₁ ∩ B(x₀, r)`) is bounded by `corrConst L λ Λ d`: the `hcorr` field,
uniformly in the pole. -/
theorem exists_singular_correction_hcorr {L lam Lam d : ℝ} {γ : R3 → ℝ} {D₂ : Set R3} {y : R3}
    (h : SingularSetup L lam Lam d γ D₂ y) {A : Set R3} (hA : A ⊆ boxSetND b3 L) :
    ∃ V ∈ H10Box3 L h.hL,
      (∀ e ∈ H10Box3 L h.hL, h1AnisoBilin L (isoMat γ) V e =
        -∫ x, (γ x - 1) * ⟪gradFund y x, h1GradLp L e x⟫ ∂(μBox3 L)) ∧
      ∫⁻ x in A, ENNReal.ofReal (‖h1GradLp L V x‖ ^ 2) ≤
        ENNReal.ofReal (corrConst L lam Lam d) := by
  obtain ⟨V, hV, hw, hg⟩ := exists_singular_correction h
  exact ⟨V, hV, hw, (lintegral_grad_sq_le V hA).trans (ENNReal.ofReal_le_ofReal hg)⟩

end MathlibExt.Analysis.Scattering.IsakovSingularSolution3D
