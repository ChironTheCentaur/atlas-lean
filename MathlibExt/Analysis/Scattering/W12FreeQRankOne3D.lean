/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.W12FreeKernel3D
public import MathlibExt.Analysis.Scattering.W12TraceIdentity3D

/-!
# The free response `freeQ` is a rank-one integral (RC1 rung R3b, part 2)

Chen–Jiang–Liu–Tao, arXiv:2612.17170v3, Section 3. The pairing of two plane-wave superpositions
(`W12FreeKernel3D.matched_pertPair_planes`) splits, before any Fubini, into ten terms
`cⱼ(x) · ⟪k, uⱼ(x)⟫ · ⟪vⱼ(x), g⟫` with `uⱼ(x) = bⱼ e^{i⟪k₂(·), x⟫}` (output side) and
`vⱼ(x) = conj (aⱼ e^{i⟪k₁(·), x⟫})` (input side), `aⱼ, bⱼ ∈ {1, modeA, modeB}`, `cⱼ ∈ {r, -Gₘ, V}`.

* `toW` (bounded continuous functions as `Weights`), `waveU`, `waveV`, `inner_waveU`,
  `inner_waveV`, `norm_waveU_le`, `norm_waveV_le`.
* `inner_freeQ_rankOne`: `⟪k, freeQ g⟫ = ∑ⱼ ∫ cⱼ ⟪k, uⱼ⟫ ⟪vⱼ, g⟫`, ten terms
  (`J = Fin 3 ⊕ Fin 3 ⊕ Fin 3 ⊕ Unit`), `‖uⱼ‖, ‖vⱼ‖ ≤ 1 + 5|τ|`.
* Hence, by `W12TraceIdentity3D` (`trace_freeQ`, `trNormW_freeQ_le`): for every bounded `Z`, the
  trace series of `Z ∘ freeQ` is summable, `trW (Z ∘ freeQ) = ∑ⱼ ∫ cⱼ ⟪vⱼ, Z uⱼ⟫`, and
  `trNormW freeQ ≤ (1 + 5|τ|)² (‖r‖₁ + 2 ∑ₘ ‖Gₘ‖₁ + ‖V‖₁)`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.W12FreeQRankOne3D

open MeasureTheory Filter
open scoped ENNReal _root_.InnerProductSpace ComplexConjugate

open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D
open MathlibExt.Analysis.Scattering.HabermanCGOSobolev3D
open MathlibExt.Analysis.Scattering.W12PartialInverseOps3D
open MathlibExt.Analysis.Scattering.W12SourceOps3D
open MathlibExt.Analysis.Scattering.W12RealiseSol3D
open MathlibExt.Analysis.Scattering.W12FixedPointWeakEq3D
open MathlibExt.Analysis.Scattering.W12PairingExpand3D
open MathlibExt.Analysis.Scattering.W12PairingOps3D
open MathlibExt.Analysis.Scattering.W12FreeKernel3D
open MathlibExt.Analysis.Scattering.W12TraceIdentity3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! ## Section 1: plane waves as weights -/

/-- A function on the circle as an element of `Weights` (the zero class if it is not `L²`). -/
def toW (f : ℝ → ℂ) : Weights :=
  open Classical in if hf : MemLp f 2 circleMeasure then hf.toLp f else 0

theorem memLp_of_bdd {f : ℝ → ℂ} (hf : Continuous f) {M : ℝ} (hM : ∀ θ, ‖f θ‖ ≤ M) :
    MemLp f 2 circleMeasure :=
  MemLp.of_bound hf.aestronglyMeasurable M (Eventually.of_forall hM)

theorem coeFn_toW {f : ℝ → ℂ} (hf : Continuous f) {M : ℝ} (hM : ∀ θ, ‖f θ‖ ≤ M) :
    (toW f : ℝ → ℂ) =ᵐ[circleMeasure] f := by
  have h := memLp_of_bdd hf hM
  simp only [toW, h, dite_true]
  exact h.coeFn_toLp

theorem norm_toW_le {f : ℝ → ℂ} (hf : Continuous f) {M : ℝ} (hM : ∀ θ, ‖f θ‖ ≤ M) :
    ‖toW f‖ ≤ M := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have h := Lp.norm_le_of_ae_bound (f := toW f) hM0
    (by filter_upwards [coeFn_toW hf hM] with θ hθ; rw [hθ]; exact hM θ)
  simpa [measureUnivNNReal] using h

/-- Output-side wave `u(x) = b(·) e^{i⟪k(·), x⟫}`. -/
def waveU (b : ℝ → ℂ) (k : ℝ → R3) (x : R3) : Weights := toW fun θ => b θ * pw (k θ) x

/-- Input-side wave `v(x) = conj (a(·) e^{i⟪k(·), x⟫})`. -/
def waveV (a : ℝ → ℂ) (k : ℝ → R3) (x : R3) : Weights := toW fun θ => conj (a θ * pw (k θ) x)

variable {a b : ℝ → ℂ} {k : ℝ → R3} {M : ℝ}

theorem continuous_pw_comp (hk : Continuous k) (x : R3) : Continuous fun θ => pw (k θ) x := by
  unfold pw
  fun_prop

theorem bound_wave (hb : ∀ θ, ‖b θ‖ ≤ M) (x : R3) (θ : ℝ) : ‖b θ * pw (k θ) x‖ ≤ M := by
  rw [norm_mul, norm_pw, mul_one]
  exact hb θ

theorem norm_waveU_le (hb : Continuous b) (hM : ∀ θ, ‖b θ‖ ≤ M) (hk : Continuous k) (x : R3) :
    ‖waveU b k x‖ ≤ M :=
  norm_toW_le (hb.mul (continuous_pw_comp hk x)) (bound_wave hM x)

theorem norm_waveV_le (ha : Continuous a) (hM : ∀ θ, ‖a θ‖ ≤ M) (hk : Continuous k) (x : R3) :
    ‖waveV a k x‖ ≤ M :=
  norm_toW_le (Complex.continuous_conj.comp (ha.mul (continuous_pw_comp hk x)))
    (fun θ => by rw [Function.comp_apply, Complex.norm_conj]; exact bound_wave hM x θ)

/-- `⟪h, u(x)⟫ = ∫ b e^{i⟪k, x⟫} conj h`. -/
theorem inner_waveU (hb : Continuous b) (hM : ∀ θ, ‖b θ‖ ≤ M) (hk : Continuous k) (h : Weights)
    (x : R3) : ⟪h, waveU b k x⟫_ℂ = modeInt b k ⇑(star h) x := by
  rw [MeasureTheory.L2.inner_def, modeInt]
  refine integral_congr_ae ?_
  have hU : (waveU b k x : ℝ → ℂ) =ᵐ[circleMeasure] fun θ => b θ * pw (k θ) x :=
    coeFn_toW (f := fun θ => b θ * pw (k θ) x) (hb.mul (continuous_pw_comp hk x)) (bound_wave hM x)
  filter_upwards [hU, Lp.coeFn_star h] with θ h1 h2
  rw [h1, h2, Pi.star_apply, RCLike.inner_apply, Complex.star_def]

/-- `⟪v(x), g⟫ = ∫ a e^{i⟪k, x⟫} g`. -/
theorem inner_waveV (ha : Continuous a) (hM : ∀ θ, ‖a θ‖ ≤ M) (hk : Continuous k) (g : Weights)
    (x : R3) : ⟪waveV a k x, g⟫_ℂ = modeInt a k ⇑g x := by
  rw [MeasureTheory.L2.inner_def, modeInt]
  refine integral_congr_ae ?_
  have hV : (waveV a k x : ℝ → ℂ) =ᵐ[circleMeasure] fun θ => conj (a θ * pw (k θ) x) :=
    coeFn_toW (f := fun θ => conj (a θ * pw (k θ) x))
      (Complex.continuous_conj.comp (ha.mul (continuous_pw_comp hk x)))
      (fun θ => by rw [Complex.norm_conj]; exact bound_wave hM x θ)
  filter_upwards [hV] with θ h1
  rw [h1, RCLike.inner_apply, Complex.conj_conj]
  ring

/-- `x ↦ ∫ a e^{i⟪k, x⟫} g` is a.e.-strongly measurable. -/
theorem aestronglyMeasurable_modeInt (ha : Continuous a) (hk : Continuous k) (g : Weights) :
    AEStronglyMeasurable (modeInt a k ⇑g) (volume : Measure R3) := by
  have hj : AEStronglyMeasurable (fun p : R3 × ℝ => a p.2 * pw (k p.2) p.1 * g p.2)
      ((volume : Measure R3).prod circleMeasure) := by
    have hc : Continuous fun p : R3 × ℝ => a p.2 * pw (k p.2) p.1 := by
      unfold pw
      fun_prop
    exact hc.aestronglyMeasurable.mul (Lp.aestronglyMeasurable g).comp_snd
  exact hj.integral_prod_right'

/-! ## Section 2: the ten terms -/

/-- The index of the ten terms. -/
abbrev J10 : Type := Fin 3 ⊕ Fin 3 ⊕ Fin 3 ⊕ Unit

variable (ζ : Fin 3 → ℂ) (r V : R3 → ℂ) (G : Fin 3 → R3 → ℂ) (k₁ k₂ : ℝ → R3)

/-- The scalar weights `cⱼ ∈ {r, -Gₘ, -Gₘ, V}`. -/
def cJ : J10 → R3 → ℂ :=
  Sum.elim (fun _ => r) (Sum.elim (fun m x => -G m x) (Sum.elim (fun m x => -G m x)
    (fun _ => V)))

/-- The input-side symbols `aⱼ ∈ {modeA, 1, modeA, 1}`. -/
def aJ : J10 → ℝ → ℂ :=
  Sum.elim (fun m => modeA ζ k₁ m) (Sum.elim (fun _ _ => 1) (Sum.elim (fun m => modeA ζ k₁ m)
    (fun _ _ => 1)))

/-- The output-side symbols `bⱼ ∈ {modeB, modeB, 1, 1}`. -/
def bJ : J10 → ℝ → ℂ :=
  Sum.elim (fun m => modeB ζ k₂ m) (Sum.elim (fun m => modeB ζ k₂ m) (Sum.elim (fun _ _ => 1)
    (fun _ _ => 1)))

variable {ζ r V G k₁ k₂} {Kb : ℝ}

theorem continuous_aJ (hk₁ : Continuous k₁) (j : J10) : Continuous (aJ ζ k₁ j) := by
  rcases j with m | m | m | u
  · exact continuous_modeA hk₁ ζ m
  · exact continuous_const
  · exact continuous_modeA hk₁ ζ m
  · exact continuous_const

theorem continuous_bJ (hk₂ : Continuous k₂) (j : J10) : Continuous (bJ ζ k₂ j) := by
  rcases j with m | m | m | u
  · exact continuous_modeB hk₂ ζ m
  · exact continuous_modeB hk₂ ζ m
  · exact continuous_const
  · exact continuous_const

theorem integrable_cJ (hr : Integrable r) (hV : Integrable V) (hG : ∀ m, Integrable (G m))
    (j : J10) : Integrable (cJ r V G j) := by
  rcases j with m | m | m | u
  · exact hr
  · exact (hG m).neg
  · exact (hG m).neg
  · exact hV

/-- **Pointwise splitting** of the pairing of two superpositions into the ten terms. -/
theorem pertPair_planes_eq_sum (hk₁ : Continuous k₁) (hk₂ : Continuous k₂)
    (hK₁ : ∀ θ, ‖k₁ θ‖ ≤ Kb) (hK₂ : ∀ θ, ‖k₂ θ‖ ≤ Kb) (g h : Weights) (x : R3) :
    pertPair ζ r V G (planeFun k₁ circleMeasure g)
        (fun m x => fderiv ℝ (planeFun k₁ circleMeasure g) x (unitE m))
        (planeFun k₂ circleMeasure h)
        (fun m x => fderiv ℝ (planeFun k₂ circleMeasure h) x (unitE m)) x =
      ∑ j, cJ r V G j x * (modeInt (bJ ζ k₂ j) k₂ h x * modeInt (aJ ζ k₁ j) k₁ g x) := by
  have hu : planeFun k₁ circleMeasure g x = modeInt (fun _ => 1) k₁ g x := planeFun_eq_modeInt g x
  have hu' : planeFun k₂ circleMeasure h x = modeInt (fun _ => 1) k₂ h x :=
    planeFun_eq_modeInt h x
  have hA : ∀ m, fderiv ℝ (planeFun k₁ circleMeasure g) x (unitE m) +
      ζ m * modeInt (fun _ => 1) k₁ g x = modeInt (modeA ζ k₁ m) k₁ g x :=
    fun m => shift_plus hk₁ hK₁ g ζ m x
  have hB : ∀ m, fderiv ℝ (planeFun k₂ circleMeasure h) x (unitE m) -
      ζ m * modeInt (fun _ => 1) k₂ h x = modeInt (modeB ζ k₂ m) k₂ h x :=
    fun m => shift_minus hk₂ hK₂ h ζ m x
  simp only [pertPair, hu, hu', hA, hB, Fintype.sum_sum_type, cJ, aJ, bJ, Sum.elim_inl,
    Sum.elim_inr, Fintype.univ_unit, Finset.sum_singleton, Fin.sum_univ_three]
  ring

/-- **The pairing as a rank-one integral** (generic frequencies). -/
theorem integral_pertPair_planes_rankOne (hr : Integrable r) (hV : Integrable V)
    (hG : ∀ m, Integrable (G m)) (hk₁ : Continuous k₁) (hk₂ : Continuous k₂)
    (hK₁ : ∀ θ, ‖k₁ θ‖ ≤ Kb) (hK₂ : ∀ θ, ‖k₂ θ‖ ≤ Kb) {Ma : ℝ}
    (hMa : ∀ j θ, ‖aJ ζ k₁ j θ‖ ≤ Ma) (hMb : ∀ j θ, ‖bJ ζ k₂ j θ‖ ≤ Ma) (k g : Weights) :
    ∫ x, pertPair ζ r V G (planeFun k₁ circleMeasure g)
        (fun m x => fderiv ℝ (planeFun k₁ circleMeasure g) x (unitE m))
        (planeFun k₂ circleMeasure ⇑(star k : Weights))
        (fun m x => fderiv ℝ (planeFun k₂ circleMeasure ⇑(star k : Weights)) x (unitE m)) x =
      ∑ j, ∫ x, cJ r V G j x * (⟪k, waveU (bJ ζ k₂ j) k₂ x⟫_ℂ * ⟪waveV (aJ ζ k₁ j) k₁ x, g⟫_ℂ) := by
  simp only [pertPair_planes_eq_sum hk₁ hk₂ hK₁ hK₂ g (star k)]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun j _ => integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [inner_waveU (continuous_bJ hk₂ j) (hMb j) hk₂, inner_waveV (continuous_aJ hk₁ j) (hMa j) hk₁]
  · intro j _
    have := (matched_term (integrable_cJ hr hV hG j) (continuous_aJ hk₁ j) (hMa j)
      (continuous_bJ hk₂ j) (hMb j) hk₁ hk₂ g (star k)).1
    refine this.congr (Eventually.of_forall fun x => ?_)
    simp only
    ring

/-! ## Section 3: `freeQ` -/

section FreeQ

variable {τ : ℝ} (F : HabFrame) {η : R3 → ℂ} (hη : Continuous η)
  (hηc : HasCompactSupport η) {e3 : R3} (he3 : ‖e3‖ = 1)
  (r V : Lp ℂ ∞ (volume : Measure R3)) (G : Fin 3 → Lp ℂ ∞ (volume : Measure R3))

/-- The output waves of `freeQ` (frame `F.neg`). -/
def uQ (τ : ℝ) (F : HabFrame) (e3 : R3) (j : J10) (x : R3) : Weights :=
  waveU (bJ (habZeta τ F) (circleFreq τ F.neg e3) j) (circleFreq τ F.neg e3) x

/-- The input waves of `freeQ` (frame `F`). -/
def vQ (τ : ℝ) (F : HabFrame) (e3 : R3) (j : J10) (x : R3) : Weights :=
  waveV (aJ (habZeta τ F) (circleFreq τ F e3) j) (circleFreq τ F e3) x

/-- The scalar weights of `freeQ`. -/
def cQ (j : J10) : R3 → ℂ := cJ (fun x => r x) (fun x => V x) (fun m x => G m x) j

include he3 in
theorem norm_aJ_free_le (j : J10) (θ : ℝ) :
    ‖aJ (habZeta τ F) (circleFreq τ F e3) j θ‖ ≤ 1 + 5 * |τ| := by
  rcases j with m | m | m | u
  · exact (norm_modeA_free_le F he3 m θ).trans (by linarith)
  · simp [aJ, abs_nonneg]
  · exact (norm_modeA_free_le F he3 m θ).trans (by linarith)
  · simp [aJ, abs_nonneg]

include he3 in
theorem norm_bJ_free_le (j : J10) (θ : ℝ) :
    ‖bJ (habZeta τ F) (circleFreq τ F.neg e3) j θ‖ ≤ 1 + 5 * |τ| := by
  rcases j with m | m | m | u
  · exact (norm_modeB_free_le F he3 m θ).trans (by linarith)
  · exact (norm_modeB_free_le F he3 m θ).trans (by linarith)
  · simp [bJ, abs_nonneg]
  · simp [bJ, abs_nonneg]

include he3 in
theorem norm_uQ_le (j : J10) (x : R3) : ‖uQ τ F e3 j x‖ ≤ 1 + 5 * |τ| :=
  norm_waveU_le (continuous_bJ (continuous_circleFreq τ F.neg e3) j) (norm_bJ_free_le F he3 j)
    (continuous_circleFreq τ F.neg e3) x

include he3 in
theorem norm_vQ_le (j : J10) (x : R3) : ‖vQ τ F e3 j x‖ ≤ 1 + 5 * |τ| :=
  norm_waveV_le (continuous_aJ (continuous_circleFreq τ F e3) j) (norm_aJ_free_le F he3 j)
    (continuous_circleFreq τ F e3) x

include he3 in
theorem aesm_inner_uQ (j : J10) (y : Weights) :
    AEStronglyMeasurable (fun x => ⟪y, uQ τ F e3 j x⟫_ℂ) (volume : Measure R3) := by
  simp only [uQ, inner_waveU (continuous_bJ (continuous_circleFreq τ F.neg e3) j)
    (norm_bJ_free_le F he3 j) (continuous_circleFreq τ F.neg e3)]
  exact aestronglyMeasurable_modeInt (continuous_bJ (continuous_circleFreq τ F.neg e3) j)
    (continuous_circleFreq τ F.neg e3) (star y)

include he3 in
theorem aesm_inner_vQ (j : J10) (y : Weights) :
    AEStronglyMeasurable (fun x => ⟪vQ τ F e3 j x, y⟫_ℂ) (volume : Measure R3) := by
  simp only [vQ, inner_waveV (continuous_aJ (continuous_circleFreq τ F e3) j)
    (norm_aJ_free_le F he3 j) (continuous_circleFreq τ F e3)]
  exact aestronglyMeasurable_modeInt (continuous_aJ (continuous_circleFreq τ F e3) j)
    (continuous_circleFreq τ F e3) y

variable (hηr : ∀ᵐ x ∂(volume : Measure R3),
      conj (η x) * η x = 1 ∨ (r x = 0 ∧ V x = 0 ∧ ∀ m, G m x = 0))
  (hr : Integrable (fun x => r x)) (hV : Integrable (fun x => V x))
  (hG : ∀ m, Integrable (fun x => G m x))

include hηr hr hV hG in
/-- **`freeQ` is a rank-one integral**: `⟪k, freeQ g⟫ = ∑ⱼ ∫ cⱼ ⟪k, uⱼ⟫ ⟪vⱼ, g⟫`. -/
theorem inner_freeQ_rankOne (k g : Weights) :
    ⟪k, freeQ (τ := τ) F hη hηc he3 r V G g⟫_ℂ =
      ∑ j, ∫ x, cQ r V G j x * (⟪k, uQ τ F e3 j x⟫_ℂ * ⟪vQ τ F e3 j x, g⟫_ℂ) := by
  rw [(inner_freeQ_eq F hη hηc he3 r V G hηr k g).1]
  exact integral_pertPair_planes_rankOne hr hV hG (continuous_circleFreq τ F e3)
    (continuous_circleFreq τ F.neg e3) (norm_circleFreq_le τ F he3) (norm_circleFreq_le τ F.neg he3)
    (norm_aJ_free_le F he3) (norm_bJ_free_le F he3) k g

include hηr hr hV hG in
/-- **Trace identity for `freeQ`**: for every bounded `Z`, the trace series of `Z ∘ freeQ` is
summable and `trW (Z ∘ freeQ) = ∑ⱼ ∫ cⱼ ⟪vⱼ, Z uⱼ⟫`. -/
theorem trace_freeQ (Z : Weights →L[ℂ] Weights) :
    Summable (fun i => ⟪wBasis i, (Z ∘L freeQ (τ := τ) F hη hηc he3 r V G) (wBasis i)⟫_ℂ) ∧
      trW (Z ∘L freeQ (τ := τ) F hη hηc he3 r V G) =
        ∑ j, ∫ x, cQ r V G j x * ⟪vQ τ F e3 j x, Z (uQ τ F e3 j x)⟫_ℂ :=
  trace_rankOneInt wBasis (cQ r V G) (integrable_cJ hr hV hG) (uQ τ F e3) (vQ τ F e3)
    (norm_uQ_le F he3) (norm_vQ_le F he3) (aesm_inner_uQ F he3) (aesm_inner_vQ F he3) _
    (inner_freeQ_rankOne F hη hηc he3 r V G hηr hr hV hG) Z

include hηr hr hV hG in
/-- **Trace-norm bound for `freeQ`**: `trNormW freeQ ≤ (1 + 5|τ|)² ∑ⱼ ‖cⱼ‖₁`. -/
theorem trNormW_freeQ_le :
    trNormW (freeQ (τ := τ) F hη hηc he3 r V G) ≤
      ENNReal.ofReal ((1 + 5 * |τ|) ^ 2 * ∑ j, ∫ x, ‖cQ r V G j x‖) :=
  trNormB_rankOneInt_le wBasis (cQ r V G) (integrable_cJ hr hV hG) (uQ τ F e3) (vQ τ F e3)
    (by positivity) (norm_uQ_le F he3) (norm_vQ_le F he3) (aesm_inner_uQ F he3)
    (aesm_inner_vQ F he3) _ (inner_freeQ_rankOne F hη hηc he3 r V G hηr hr hV hG)

end FreeQ

end MathlibExt.Analysis.Scattering.W12FreeQRankOne3D
