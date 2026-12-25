/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.W12RotationHaar3D
public import MathlibExt.Analysis.Scattering.W12MollifiedLimits3D

/-!
# Recovery from averaged trace decay (RC1 rung R3c, part 3c-2): Lemma 3.4

Chen–Jiang–Liu–Tao, arXiv:2612.17170v3, Lemma 3.4, for two conductivities `γⱼ = e^{2hⱼ}` with
`hⱼ` bounded, vanishing off `B_R`, in `L²`, with weak gradient `aⱼ ∈ L²`.

* The response of the mollified family is `Q_T = freeQ(r₁,V₁,G₁) - freeQ(r₂,V₂,G₂)` at the
  coefficients `molR/molV/molG T γⱼ hⱼ` (`QT`), its trace norm `trNormQT`, and the named input
  `W12TraceDecay` (Lemma 3.2's conclusion, interface `r3/TRACE_DECAY_INTERFACE.md` §4).
* `symK_eq_of_traceDecay`: `W12TraceDecay` forces equal limit symbols,
  `symK 0 w₁ g₁ = symK 0 w₂ g₂` with `gⱼ = ∇hⱼ = aⱼ` and `wⱼ = |aⱼ|²`
  (`W12RotationHaar3D.symbol_eq_zero_of_traceDecay` applied to the difference kernel).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.W12RotationRecover3D

open MeasureTheory Filter Set Metric Real Topology
open scoped ENNReal _root_.InnerProductSpace ComplexConjugate

open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanCGOSobolev3D (unitE)
open MathlibExt.Analysis.Scattering.W12SourceOps3D
open MathlibExt.Analysis.Scattering.W12PairingExpand3D
open MathlibExt.Analysis.Scattering.W12PairingOps3D
open MathlibExt.Analysis.Scattering.W12FreeKernel3D
open MathlibExt.Analysis.Scattering.W12TraceIdentity3D
open MathlibExt.Analysis.Scattering.W12FreeQRankOne3D
open MathlibExt.Analysis.Scattering.W12RotationTest3D
open MathlibExt.Analysis.Scattering.W12RotationLimit3D
open MathlibExt.Analysis.Scattering.W12WindowLemma3D
open MathlibExt.Analysis.Scattering.W12RotationHaar3D
open MathlibExt.Analysis.Scattering.W12MollifiedFamily3D
open MathlibExt.Analysis.Scattering.W12MollifiedGrad3D
open MathlibExt.Analysis.Scattering.W12MollifiedLimits3D
open MathlibExt.Analysis.Scattering.WeakGradZeroR3

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! ## Section 1: trace additivity -/

/-- `trW` is additive on summable pieces. -/
theorem trW_comp_sub (Z X Y : Weights →L[ℂ] Weights)
    (hX : Summable fun i => ⟪wBasis i, (Z ∘L X) (wBasis i)⟫_ℂ)
    (hY : Summable fun i => ⟪wBasis i, (Z ∘L Y) (wBasis i)⟫_ℂ) :
    trW (Z ∘L (X - Y)) = trW (Z ∘L X) - trW (Z ∘L Y) := by
  unfold trW trB
  rw [← hX.tsum_sub hY]
  congr 1
  funext i
  simp [inner_sub_right]

/-! ## Section 2: the mollified coefficients of one conductivity -/

/-- `γ = e^{2h}`. -/
def expW (h : R3 → ℝ) : R3 → ℝ := fun y => Real.exp (2 * h y)

/-- An `L^∞` function vanishing a.e. off a ball is integrable. -/
theorem integrable_of_memLp_top_far {f : R3 → ℂ} (hf : MemLp f ∞ volume) {S : ℝ}
    (h0 : ∀ᵐ x ∂(volume : Measure R3), S < ‖x‖ → f x = 0) : Integrable f := by
  have hfin : (volume : Measure R3) (closedBall (0 : R3) S) ≠ ⊤ := measure_closedBall_lt_top.ne
  have : IsFiniteMeasure ((volume : Measure R3).restrict (closedBall (0 : R3) S)) :=
    isFiniteMeasure_restrict.2 hfin
  have hon : IntegrableOn f (closedBall (0 : R3) S) := (hf.restrict _).integrable le_top
  refine (hon.integrable_indicator isClosed_closedBall.measurableSet).congr ?_
  filter_upwards [h0] with x hx
  by_cases hxS : x ∈ closedBall (0 : R3) S
  · simp [indicator_of_mem hxS]
  · have hlt : S < ‖x‖ := by
      rw [mem_closedBall, dist_zero_right, not_le] at hxS; exact hxS
    simp [hxS, hx hlt]

section One

variable {h : R3 → ℝ} {a : R3 → R3} {B R : ℝ}

theorem aesm_expW (hh : MemLp h 2 volume) : AEStronglyMeasurable (expW h) volume :=
  Real.continuous_exp.comp_aestronglyMeasurable (hh.aestronglyMeasurable.const_mul 2)

theorem abs_expW_le (hB : ∀ x, |h x| ≤ B) :
    ∀ᵐ x ∂(volume : Measure R3), |expW h x| ≤ Real.exp (2 * B) :=
  Eventually.of_forall fun x => by
    rw [expW, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.2 (by linarith [(abs_le.1 (hB x)).2])

theorem expW_eq_one_of_far (hR : ∀ y, R < ‖y‖ → h y = 0) : ∀ y, R < ‖y‖ → expW h y = 1 :=
  fun y hy => by simp [expW, hR y hy]

theorem molCoef_ae' (T : ℝ) (hh : MemLp h 2 volume) (hB : ∀ x, |h x| ≤ B)
    (hR : ∀ y, R < ‖y‖ → h y = 0) :
    ∀ᵐ x ∂(volume : Measure R3), molR T (expW h) h x = coefR (expW h) (molChi T h) x ∧
      molV T (expW h) h x = coefV (expW h) (molChi T h) x ∧
        ∀ m, molG T (expW h) h m x = coefG (expW h) (molChi T h) m x :=
  molCoef_ae T (aesm_expW hh) (abs_expW_le hB) (hh.locallyIntegrable (by norm_num)) hR

/-- The `L^∞` coefficients vanish a.e. off `B_{R+1}`. -/
theorem molCoef_far (T : ℝ) (hh : MemLp h 2 volume) (hB : ∀ x, |h x| ≤ B)
    (hR : ∀ y, R < ‖y‖ → h y = 0) :
    ∀ᵐ x ∂(volume : Measure R3), R + 1 < ‖x‖ → molR T (expW h) h x = 0 ∧
      molV T (expW h) h x = 0 ∧ ∀ m, molG T (expW h) h m x = 0 := by
  filter_upwards [molCoef_ae' T hh hB hR] with x ⟨e1, e2, e3⟩ hx
  have hx' : R + molEps T < ‖x‖ := by linarith [molEps_le_one T]
  obtain ⟨z1, z2, z3⟩ := coef_eq_zero_of_far T (expW_eq_one_of_far hR) hR hx'
  exact ⟨e1.trans z1, e2.trans z2, fun m => (e3 m).trans (z3 m)⟩

theorem integrable_molR (T : ℝ) (hh : MemLp h 2 volume) (hB : ∀ x, |h x| ≤ B)
    (hR : ∀ y, R < ‖y‖ → h y = 0) : Integrable fun x => molR T (expW h) h x :=
  integrable_of_memLp_top_far (Lp.memLp _) (S := R + 1)
    ((molCoef_far T hh hB hR).mono fun _ hx hlt => (hx hlt).1)

theorem integrable_molV (T : ℝ) (hh : MemLp h 2 volume) (hB : ∀ x, |h x| ≤ B)
    (hR : ∀ y, R < ‖y‖ → h y = 0) : Integrable fun x => molV T (expW h) h x :=
  integrable_of_memLp_top_far (Lp.memLp _) (S := R + 1)
    ((molCoef_far T hh hB hR).mono fun _ hx hlt => (hx hlt).2.1)

theorem integrable_molG (T : ℝ) (hh : MemLp h 2 volume) (hB : ∀ x, |h x| ≤ B)
    (hR : ∀ y, R < ‖y‖ → h y = 0) (m : Fin 3) : Integrable fun x => molG T (expW h) h m x :=
  integrable_of_memLp_top_far (Lp.memLp _) (S := R + 1)
    ((molCoef_far T hh hB hR).mono fun _ hx hlt => (hx hlt).2.2 m)

/-- The cut-off condition `hηr` of `freeQ` for the mollified coefficients. -/
theorem molCoef_hηr (T : ℝ) (hh : MemLp h 2 volume) (hB : ∀ x, |h x| ≤ B)
    (hR : ∀ y, R < ‖y‖ → h y = 0) {η : R3 → ℂ} (hη1 : ∀ x, ‖x‖ ≤ R + 1 → conj (η x) * η x = 1) :
    ∀ᵐ x ∂(volume : Measure R3), conj (η x) * η x = 1 ∨ (molR T (expW h) h x = 0 ∧
      molV T (expW h) h x = 0 ∧ ∀ m, molG T (expW h) h m x = 0) := by
  filter_upwards [molCoef_far T hh hB hR] with x hx
  by_cases hxR : ‖x‖ ≤ R + 1
  · exact Or.inl (hη1 x hxR)
  · exact Or.inr (hx (not_le.1 hxR))

/-- The limit symbol's coefficients: `gₘ = ⟪a, eₘ⟫` and `w = |a|²`. -/
def limG (a : R3 → R3) (m : Fin 3) (x : R3) : ℂ := ((inner ℝ (a x) (unitE m) : ℝ) : ℂ)

def limW (a : R3 → R3) (x : R3) : ℂ := ((∑ m, (inner ℝ (a x) (unitE m)) ^ 2 : ℝ) : ℂ)

theorem integrable_limG (hh : MemLp h 2 volume) (hR : ∀ y, R < ‖y‖ → h y = 0)
    (hw : HasWeakGrad h a) (ha : MemLp a 2 volume) (m : Fin 3) : Integrable (limG a m) := by
  have hl : LocallyIntegrable h := hh.locallyIntegrable (by norm_num)
  have ham2 : MemLp (fun x => inner ℝ (a x) (unitE m)) 2 volume := ha.inner_const _
  have ham0 := ae_inner_eq_zero_of_far hR hl hw ha (unitE m)
  have hamS : ∀ᵐ x, x ∉ closedBall (0 : R3) (R + 1) → inner ℝ (a x) (unitE m) = 0 := by
    filter_upwards [ham0] with x hx hxS using hx (not_mem_ball hxS)
  have hami : Integrable fun x => inner ℝ (a x) (unitE m) :=
    integrable_of_sq measurableSet_ball' volume_ball_ne_top ham2.aestronglyMeasurable
      (by simpa [sq_abs] using ham2.norm.integrable_sq) hamS
  exact hami.ofReal

theorem integrable_limW (ha : MemLp a 2 volume) : Integrable (limW a) := by
  have : Integrable fun x => ∑ m, (inner ℝ (a x) (unitE m)) ^ 2 :=
    integrable_finsetSum _ fun m _ => by
      have h2 : MemLp (fun x => inner ℝ (a x) (unitE m)) 2 volume := ha.inner_const _
      simpa [sq_abs] using h2.norm.integrable_sq
  exact this.ofReal

theorem tendsto_molR (hh : MemLp h 2 volume) (hB : ∀ x, |h x| ≤ B)
    (hR : ∀ y, R < ‖y‖ → h y = 0) :
    Tendsto (fun T => ∫ x, ‖molR T (expW h) h x‖) atTop (𝓝 0) := by
  refine (tendsto_coefR hh hB hR).congr fun T => integral_congr_ae ?_
  filter_upwards [molCoef_ae' T hh hB hR] with x hx
  rw [hx.1]; rfl

theorem tendsto_molV (hh : MemLp h 2 volume) (hB : ∀ x, |h x| ≤ B)
    (hR : ∀ y, R < ‖y‖ → h y = 0) (hw : HasWeakGrad h a) (ha : MemLp a 2 volume) :
    Tendsto (fun T => ∫ x, ‖molV T (expW h) h x - limW a x‖) atTop (𝓝 0) := by
  refine (tendsto_coefV hh hB hw ha).congr fun T => integral_congr_ae ?_
  filter_upwards [molCoef_ae' T hh hB hR] with x hx
  rw [hx.2.1]; rfl

theorem tendsto_molG (hh : MemLp h 2 volume) (hB : ∀ x, |h x| ≤ B)
    (hR : ∀ y, R < ‖y‖ → h y = 0) (hw : HasWeakGrad h a) (ha : MemLp a 2 volume) (m : Fin 3) :
    Tendsto (fun T => ∫ x, ‖molG T (expW h) h m x - limG a m x‖) atTop (𝓝 0) := by
  refine (tendsto_coefG hh hB hR hw ha m).congr fun T => integral_congr_ae ?_
  filter_upwards [molCoef_ae' T hh hB hR] with x hx
  rw [hx.2.2 m]; rfl

end One

/-! ## Section 3: the response, its trace norm, and the named input -/

section Response

variable {η : R3 → ℂ} (hη : Continuous η) (hηc : HasCompactSupport η)

/-- **The mollified response** `Q_T(τ, F, e₃) = freeQ(γ₁, χ₁T) - freeQ(γ₂, χ₂T)`. -/
def QT (h₁ h₂ : R3 → ℝ) (T τ : ℝ) (F : HabFrame) {e3 : R3} (he3 : ‖e3‖ = 1) :
    Weights →L[ℂ] Weights :=
  freeQ (τ := τ) F hη hηc he3 (molR T (expW h₁) h₁) (molV T (expW h₁) h₁) (molG T (expW h₁) h₁) -
    freeQ (τ := τ) F hη hηc he3 (molR T (expW h₂) h₂) (molV T (expW h₂) h₂) (molG T (expW h₂) h₂)

/-- Its trace norm, `0` off unit `e₃` (the integrand of `dirAvg`). -/
def trNormQT (h₁ h₂ : R3 → ℝ) (T τ : ℝ) (F : HabFrame) (e3 : R3) : ℝ≥0∞ :=
  if he3 : ‖e3‖ = 1 then trNormW (QT hη hηc h₁ h₂ T τ F he3) else 0

/-- **The named input (Lemma 3.2's conclusion)**: the `τ`- and direction-averaged trace norm of
the mollified response tends to `0`. -/
def W12TraceDecay (h₁ h₂ : R3 → ℝ) (F : HabFrame) (e3 : R3) : Prop :=
  Tendsto (fun T => avgT T (fun τ => dirAvg (trNormQT hη hηc h₁ h₂ T τ) F e3)) atTop (𝓝 0)

/-- The difference kernel of `Q_T`. -/
def kerQT (h₁ h₂ : R3 → ℝ) (T τ : ℝ) (F : HabFrame) (e3 : R3) (θ' θ : ℝ) : ℂ :=
  freeKerQ τ F e3 (fun x => molR T (expW h₁) h₁ x) (fun x => molV T (expW h₁) h₁ x)
      (fun m x => molG T (expW h₁) h₁ m x) θ' θ -
    freeKerQ τ F e3 (fun x => molR T (expW h₂) h₂ x) (fun x => molV T (expW h₂) h₂ x)
      (fun m x => molG T (expW h₂) h₂ m x) θ' θ

variable {h₁ h₂ : R3 → ℝ} {a₁ a₂ : R3 → R3} {B R : ℝ}
  (hh₁ : MemLp h₁ 2 volume) (hB₁ : ∀ x, |h₁ x| ≤ B) (hR₁ : ∀ y, R < ‖y‖ → h₁ y = 0)
  (hh₂ : MemLp h₂ 2 volume) (hB₂ : ∀ x, |h₂ x| ≤ B) (hR₂ : ∀ y, R < ‖y‖ → h₂ y = 0)
  (hη1 : ∀ x, ‖x‖ ≤ R + 1 → conj (η x) * η x = 1)

include hh₁ hB₁ hR₁ hh₂ hB₂ hR₂ hη1 in
/-- **The tested-trace bound** for the mollified response. -/
theorem link_QT (T τ : ℝ) (F : HabFrame) {e3 : R3} (he3 : ‖e3‖ = 1) {m : ℝ → ℂ} {M : ℝ}
    (hm : Continuous m) (hM : ∀ θ, ‖m θ‖ ≤ M) (s : ℝ) :
    Integrable (fun θ => m θ * kerQT h₁ h₂ T τ F e3 (circMap s θ) θ) circleMeasure ∧
      ‖∫ θ, m θ * kerQT h₁ h₂ T τ F e3 (circMap s θ) θ ∂circleMeasure‖ₑ ≤
        ENNReal.ofReal M * trNormQT hη hηc h₁ h₂ T τ F e3 := by
  have A₁ := trW_rotTest_freeQ (τ := τ) F hη hηc he3 (molR T (expW h₁) h₁) (molV T (expW h₁) h₁)
    (molG T (expW h₁) h₁) (molCoef_hηr T hh₁ hB₁ hR₁ hη1) (integrable_molR T hh₁ hB₁ hR₁)
    (integrable_molV T hh₁ hB₁ hR₁) (integrable_molG T hh₁ hB₁ hR₁) hm hM s
  have A₂ := trW_rotTest_freeQ (τ := τ) F hη hηc he3 (molR T (expW h₂) h₂) (molV T (expW h₂) h₂)
    (molG T (expW h₂) h₂) (molCoef_hηr T hh₂ hB₂ hR₂ hη1) (integrable_molR T hh₂ hB₂ hR₂)
    (integrable_molV T hh₂ hB₂ hR₂) (integrable_molG T hh₂ hB₂ hR₂) hm hM s
  have S₁ := (trace_freeQ (τ := τ) F hη hηc he3 (molR T (expW h₁) h₁) (molV T (expW h₁) h₁)
    (molG T (expW h₁) h₁) (molCoef_hηr T hh₁ hB₁ hR₁ hη1) (integrable_molR T hh₁ hB₁ hR₁)
    (integrable_molV T hh₁ hB₁ hR₁) (integrable_molG T hh₁ hB₁ hR₁) (rotTest m s)).1
  have S₂ := (trace_freeQ (τ := τ) F hη hηc he3 (molR T (expW h₂) h₂) (molV T (expW h₂) h₂)
    (molG T (expW h₂) h₂) (molCoef_hηr T hh₂ hB₂ hR₂ hη1) (integrable_molR T hh₂ hB₂ hR₂)
    (integrable_molV T hh₂ hB₂ hR₂) (integrable_molG T hh₂ hB₂ hR₂) (rotTest m s)).1
  have hfun : (fun θ => m θ * kerQT h₁ h₂ T τ F e3 (circMap s θ) θ) =
      fun θ => m θ * freeKerQ τ F e3 (fun x => molR T (expW h₁) h₁ x)
          (fun x => molV T (expW h₁) h₁ x) (fun m x => molG T (expW h₁) h₁ m x) (circMap s θ) θ -
        m θ * freeKerQ τ F e3 (fun x => molR T (expW h₂) h₂ x)
          (fun x => molV T (expW h₂) h₂ x) (fun m x => molG T (expW h₂) h₂ m x) (circMap s θ) θ := by
    funext θ; simp only [kerQT, mul_sub]
  refine ⟨hfun ▸ A₁.1.sub A₂.1, ?_⟩
  have htr : ∫ θ, m θ * kerQT h₁ h₂ T τ F e3 (circMap s θ) θ ∂circleMeasure =
      trW (rotTest m s ∘L QT hη hηc h₁ h₂ T τ F he3) := by
    rw [hfun, integral_sub A₁.1 A₂.1, ← A₁.2, ← A₂.2, QT, trW_comp_sub _ _ _ S₁ S₂]
  simp only [htr, trNormQT, he3, ↓reduceDIte]
  refine (enorm_trW_comp_le _ _).trans ?_
  have hZ : ‖rotTest m s‖ₑ ≤ ENNReal.ofReal M := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (norm_rotTest_le hm hM s)
  gcongr

variable (hw₁ : HasWeakGrad h₁ a₁) (ha₁ : MemLp a₁ 2 volume)
  (hw₂ : HasWeakGrad h₂ a₂) (ha₂ : MemLp a₂ 2 volume)

/-- The limit symbol of `Q_T`. -/
def limSym (a₁ a₂ : R3 → R3) (ξ : R3) : ℂ :=
  symK (fun _ => 0) (limW a₁) (limG a₁) ξ - symK (fun _ => 0) (limW a₂) (limG a₂) ξ

include hh₁ hR₁ hh₂ hR₂ hw₁ ha₁ hw₂ ha₂ in
theorem continuous_limSym : Continuous (limSym a₁ a₂) :=
  (continuous_symK (integrable_zero R3 ℂ volume) (integrable_limW ha₁)
      (integrable_limG hh₁ hR₁ hw₁ ha₁)).sub
    (continuous_symK (integrable_zero R3 ℂ volume) (integrable_limW ha₂)
      (integrable_limG hh₂ hR₂ hw₂ ha₂))

include hh₁ hB₁ hR₁ hh₂ hB₂ hR₂ hw₁ ha₁ hw₂ ha₂ in
/-- **The uniform limit** of the difference kernel on the rotation graphs. -/
theorem lim_kerQT (lam ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ T in atTop, ∀ τ ∈ Icc T (2 * T), ∀ (F : HabFrame) (e3 : R3), ‖e3‖ = 1 →
      inner ℝ F.e1 e3 = 0 → inner ℝ F.e2 e3 = 0 → ∀ θ : ℝ,
        ‖kerQT h₁ h₂ T τ F e3 (circMap (lam / τ) θ) θ - limSym a₁ a₂ (lam • circB' F e3 θ)‖ ≤
          ε := by
  have L₁ := rotKernel_uniform_limit (rT := fun T x => molR T (expW h₁) h₁ x)
    (VT := fun T x => molV T (expW h₁) h₁ x) (GT := fun T m x => molG T (expW h₁) h₁ m x)
    (fun T => integrable_molR T hh₁ hB₁ hR₁) (fun T => integrable_molV T hh₁ hB₁ hR₁)
    (fun T => integrable_molG T hh₁ hB₁ hR₁) (integrable_limW ha₁)
    (integrable_limG hh₁ hR₁ hw₁ ha₁) (tendsto_molR hh₁ hB₁ hR₁)
    (tendsto_molV hh₁ hB₁ hR₁ hw₁ ha₁) (tendsto_molG hh₁ hB₁ hR₁ hw₁ ha₁) lam (half_pos hε)
  have L₂ := rotKernel_uniform_limit (rT := fun T x => molR T (expW h₂) h₂ x)
    (VT := fun T x => molV T (expW h₂) h₂ x) (GT := fun T m x => molG T (expW h₂) h₂ m x)
    (fun T => integrable_molR T hh₂ hB₂ hR₂) (fun T => integrable_molV T hh₂ hB₂ hR₂)
    (fun T => integrable_molG T hh₂ hB₂ hR₂) (integrable_limW ha₂)
    (integrable_limG hh₂ hR₂ hw₂ ha₂) (tendsto_molR hh₂ hB₂ hR₂)
    (tendsto_molV hh₂ hB₂ hR₂ hw₂ ha₂) (tendsto_molG hh₂ hB₂ hR₂ hw₂ ha₂) lam (half_pos hε)
  filter_upwards [L₁, L₂] with T h1 h2
  intro τ hτ F e3 n o1 o2 θ
  have e1 := h1 τ hτ F e3 n o1 o2 θ
  have e2 := h2 τ hτ F e3 n o1 o2 θ
  set A := freeKerQ τ F e3 (fun x => molR T (expW h₁) h₁ x) (fun x => molV T (expW h₁) h₁ x)
    (fun m x => molG T (expW h₁) h₁ m x) (circMap (lam / τ) θ) θ
  set B := freeKerQ τ F e3 (fun x => molR T (expW h₂) h₂ x) (fun x => molV T (expW h₂) h₂ x)
    (fun m x => molG T (expW h₂) h₂ m x) (circMap (lam / τ) θ) θ
  set a := symK (fun _ => 0) (limW a₁) (limG a₁) (lam • circB' F e3 θ)
  set b := symK (fun _ => 0) (limW a₂) (limG a₂) (lam • circB' F e3 θ)
  have e : kerQT h₁ h₂ T τ F e3 (circMap (lam / τ) θ) θ - limSym a₁ a₂ (lam • circB' F e3 θ) =
      (A - a) - (B - b) := by
    simp only [kerQT, limSym, A, B, a, b]; ring
  rw [e]
  exact (norm_sub_le _ _).trans (by linarith)

include hh₁ hB₁ hR₁ hh₂ hB₂ hR₂ hη1 hw₁ ha₁ hw₂ ha₂ in
/-- **Lemma 3.4 (recovery)**: averaged trace decay of the mollified response forces equal limit
symbols, `symK 0 |a₁|² a₁ = symK 0 |a₂|² a₂`. -/
theorem symK_eq_of_traceDecay (F : HabFrame) {e3 : R3} (he3 : ‖e3‖ = 1)
    (h13 : inner ℝ F.e1 e3 = 0) (h23 : inner ℝ F.e2 e3 = 0)
    (hdecay : W12TraceDecay hη hηc h₁ h₂ F e3) :
    symK (fun _ => 0) (limW a₁) (limG a₁) = symK (fun _ => 0) (limW a₂) (limG a₂) := by
  have h0 := symbol_eq_zero_of_traceDecay
    (continuous_limSym hh₁ hR₁ hh₂ hR₂ hw₁ ha₁ hw₂ ha₂)
    (K := kerQT h₁ h₂) (Φ := trNormQT hη hηc h₁ h₂)
    (fun T τ F' e3' n _ _ m M hm hM s =>
      link_QT hη hηc hh₁ hB₁ hR₁ hh₂ hB₂ hR₂ hη1 T τ F' n hm hM s)
    (fun lam ε hε => lim_kerQT hh₁ hB₁ hR₁ hh₂ hB₂ hR₂ hw₁ ha₁ hw₂ ha₂ lam ε hε)
    F he3 h13 h23 hdecay
  funext ξ
  have := congrFun h0 ξ
  simpa [limSym, sub_eq_zero] using this

end Response

end MathlibExt.Analysis.Scattering.W12RotationRecover3D
