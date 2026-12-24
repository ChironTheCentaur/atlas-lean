/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.ProductFourier
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.SchwartzTensor
public import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Products of Tests are Dense in the Schwartz Space

The products `f₁ ⊗ ⋯ ⊗ f_k` of Schwartz functions on `ℝ^d` span a dense subspace of the Schwartz
space of `(ℝ^d)^k` (`dense_span_tensorS`). There is a version with supports: a Schwartz function
supported in `A^k` is a limit of combinations of products of tests supported in `A`, for `A` the
whole space or a half space (`mem_closure_span_tensorS`, `Fat`).

A continuous linear functional `L` satisfies

  `∫ F y • L (Φ(· - y)) dy = ∫ Φ z • L (F(· - z)) dz`   (`integral_smul_translate_comm`):

both sides are `L (F * Φ)`. If `L` vanishes on products, take for `Φ` a product of bumps: the left
side is zero, and the right side is close to `L F`, up to the integral of `Φ`. The identity is clear
for the evaluations of derivatives, `L F = D^j F(x)`. A general `L` is bounded by a Schwartz norm,
so by the Hahn–Banach theorem it extends to the Banach space of the tuples of bounded functions
`(|x|^i D^j F(x))`, `i, j ≤ p`, where the integrals exist and the evaluations separate points.
-/

@[expose] public section

namespace StatMech.SchwartzKernel

open MeasureTheory Filter Topology SchwartzMap Finset
open scoped BoundedContinuousFunction

/-! ## Translations -/

section Translate

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

lemma iteratedFDeriv_translate (F : 𝓢(W, ℝ)) (y x : W) (n : ℕ) :
    iteratedFDeriv ℝ n (compSubConstCLM ℝ y F) x = iteratedFDeriv ℝ n F (x - y) :=
  iteratedFDeriv_comp_sub n y x

lemma seminorm_le_schwartzNorm (F : 𝓢(W, ℝ)) {p i j : ℕ} (hi : i ≤ p) (hj : j ≤ p) :
    SchwartzMap.seminorm ℝ i j F ≤ schwartzNorm p F :=
  Seminorm.le_def.mp (Finset.le_sup (f := fun m : ℕ × ℕ => SchwartzMap.seminorm ℝ m.1 m.2)
    (Finset.mem_Iic.mpr (Prod.mk_le_mk.mpr ⟨hi, hj⟩))) F

lemma schwartzNorm_le {F : 𝓢(W, ℝ)} {p : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i ≤ p, ∀ j ≤ p, ∀ x, ‖x‖ ^ i * ‖iteratedFDeriv ℝ j F x‖ ≤ C) : schwartzNorm p F ≤ C :=
  Seminorm.finset_sup_apply_le hC fun m hm => by
    have := Prod.mk_le_mk.mp (Finset.mem_Iic.mp hm)
    exact SchwartzMap.seminorm_le_bound ℝ m.1 m.2 F hC (h _ this.1 _ this.2)

lemma one_add_pow_mul_le (F : 𝓢(W, ℝ)) {p j : ℕ} (hj : j ≤ p) (x : W) :
    (1 + ‖x‖) ^ p * ‖iteratedFDeriv ℝ j F x‖ ≤ 2 ^ p * schwartzNorm p F :=
  one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (p, p)) le_rfl hj F x

/-- Translations grow polynomially. -/
lemma schwartzNorm_translate_le (p : ℕ) (F : 𝓢(W, ℝ)) (y : W) :
    schwartzNorm p (compSubConstCLM ℝ y F) ≤ 2 ^ p * schwartzNorm p F * (1 + ‖y‖) ^ p := by
  have h0 := schwartzNorm_nonneg p F
  refine schwartzNorm_le (by positivity) fun i hi j hj x => ?_
  rw [iteratedFDeriv_translate]
  have h1 : ‖x‖ ^ i ≤ (1 + ‖x - y‖) ^ p * (1 + ‖y‖) ^ p := by
    have a1 : 1 + ‖x‖ ≤ (1 + ‖x - y‖) * (1 + ‖y‖) := by
      have := norm_add_le (x - y) y
      rw [sub_add_cancel] at this
      nlinarith [norm_nonneg (x - y), norm_nonneg y]
    rw [← mul_pow]
    calc ‖x‖ ^ i ≤ (1 + ‖x‖) ^ i := pow_le_pow_left₀ (norm_nonneg _) (by linarith) i
      _ ≤ (1 + ‖x‖) ^ p := pow_le_pow_right₀ (by linarith [norm_nonneg x]) hi
      _ ≤ _ := pow_le_pow_left₀ (by positivity) a1 p
  calc _ ≤ (1 + ‖x - y‖) ^ p * (1 + ‖y‖) ^ p * ‖iteratedFDeriv ℝ j F (x - y)‖ := by gcongr
    _ = (1 + ‖x - y‖) ^ p * ‖iteratedFDeriv ℝ j F (x - y)‖ * (1 + ‖y‖) ^ p := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (one_add_pow_mul_le F hj _) (by positivity)

lemma schwartzNorm_translate_sub_le (p : ℕ) (F : 𝓢(W, ℝ)) {z : W} (hz : ‖z‖ ≤ 1) :
    schwartzNorm p (compSubConstCLM ℝ z F - F) ≤
      2 ^ (p + 1) * (2 ^ (p + 1) * schwartzNorm (p + 1) F) * ‖z‖ := by
  have h0 := schwartzNorm_nonneg (p + 1) F
  refine schwartzNorm_le (by positivity) fun i hi j hj x => ?_
  set M := 2 ^ (p + 1) * schwartzNorm (p + 1) F
  have hM : 0 ≤ M := by positivity
  have h1 : iteratedFDeriv ℝ j (⇑(compSubConstCLM ℝ z F - F)) x =
      iteratedFDeriv ℝ j F (x - z) - iteratedFDeriv ℝ j F x := by
    have := iteratedFDeriv_sub_apply (𝕜 := ℝ) (i := j)
      ((compSubConstCLM ℝ z F).smooth j).contDiffAt (F.smooth j).contDiffAt (x := x)
    rw [iteratedFDeriv_translate] at this
    exact this
  have hx0 : 0 < 1 + ‖x‖ := by positivity
  -- the mean value inequality on the ball of radius `1`
  have h2 : ∀ y ∈ Metric.closedBall x 1, ‖fderiv ℝ (iteratedFDeriv ℝ j F) y‖ ≤
      2 ^ (p + 1) * M / (1 + ‖x‖) ^ (p + 1) := fun y hy => by
    rw [norm_fderiv_iteratedFDeriv, le_div_iff₀ (by positivity)]
    have a1 : 1 + ‖x‖ ≤ 2 * (1 + ‖y‖) := by
      have a2 : ‖x - y‖ ≤ 1 := by rw [← dist_eq_norm, dist_comm]; exact hy
      have a3 := norm_add_le (x - y) y
      rw [sub_add_cancel] at a3
      linarith [norm_nonneg y]
    calc _ ≤ ‖iteratedFDeriv ℝ (j + 1) F y‖ * (2 * (1 + ‖y‖)) ^ (p + 1) := by gcongr
      _ = 2 ^ (p + 1) * ((1 + ‖y‖) ^ (p + 1) * ‖iteratedFDeriv ℝ (j + 1) F y‖) := by
          rw [mul_pow]; ring
      _ ≤ _ := by gcongr; exact one_add_pow_mul_le F (Nat.succ_le_succ hj) y
  have h3 := (convex_closedBall x 1).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (f := iteratedFDeriv ℝ j F) (x := x) (y := x - z)
    (fun y _ => ((F.smooth (j + 1)).differentiable_iteratedFDeriv
      (by exact_mod_cast Nat.lt_succ_self j)).differentiableAt) h2
    (Metric.mem_closedBall_self zero_le_one)
    (by rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hz)
  rw [sub_sub_cancel_left, norm_neg] at h3
  rw [h1]
  have h4 : ‖x‖ ^ i ≤ (1 + ‖x‖) ^ (p + 1) :=
    (pow_le_pow_left₀ (norm_nonneg _) (by linarith) i).trans
      (pow_le_pow_right₀ (by linarith [norm_nonneg x]) (by omega))
  calc _ ≤ (1 + ‖x‖) ^ (p + 1) * (2 ^ (p + 1) * M / (1 + ‖x‖) ^ (p + 1) * ‖z‖) := by gcongr
    _ = _ := by field_simp

/-- A continuous linear map is bounded by a Schwartz norm. -/
lemma exists_schwartzNorm_bound {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : 𝓢(W, ℝ) →L[ℝ] G) : ∃ (p : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ F, ‖L F‖ ≤ C * schwartzNorm p F := by
  obtain ⟨s, C, -, hC⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℝ W ℝ)
    ((normSeminorm ℝ G).comp L.toLinearMap) (continuous_norm.comp L.continuous)
  refine ⟨s.sup fun m => max m.1 m.2, C, C.2, fun F => ?_⟩
  refine (Seminorm.le_def.mp hC F).trans ?_
  change (C : ℝ) * (s.sup (schwartzSeminormFamily ℝ W ℝ)) F ≤ _
  refine mul_le_mul_of_nonneg_left (Seminorm.finset_sup_apply_le (schwartzNorm_nonneg _ _)
    fun m hm => ?_) C.2
  have := Finset.le_sup (f := fun m : ℕ × ℕ => max m.1 m.2) hm
  exact seminorm_le_schwartzNorm F ((le_max_left _ _).trans this) ((le_max_right _ _).trans this)

/-- `L (F(· - z))` is continuous in `z`. -/
lemma continuous_translate {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : 𝓢(W, ℝ) →L[ℝ] G) (F : 𝓢(W, ℝ)) : Continuous fun z => L (compSubConstCLM ℝ z F) := by
  obtain ⟨p, C, hC, hL⟩ := exists_schwartzNorm_bound L
  refine continuous_iff_continuousAt.mpr fun w => ?_
  set F' := compSubConstCLM ℝ w F
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have hlim : Tendsto (fun z => C * (2 ^ (p + 1) * (2 ^ (p + 1) * schwartzNorm (p + 1) F') *
      ‖z - w‖)) (𝓝 w) (𝓝 0) := by
    have : Continuous fun z => C * (2 ^ (p + 1) * (2 ^ (p + 1) * schwartzNorm (p + 1) F') *
      ‖z - w‖) := by fun_prop
    simpa using this.tendsto w
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [Metric.closedBall_mem_nhds w one_pos] with z hz
  rw [Metric.mem_closedBall, dist_eq_norm] at hz
  have e : compSubConstCLM ℝ z F = compSubConstCLM ℝ (z - w) F' := by
    rw [compSubConstCLM_comp, add_sub_cancel]
  rw [e, ← map_sub]
  exact (hL _).trans (mul_le_mul_of_nonneg_left (schwartzNorm_translate_sub_le p F' hz) hC)

/-- The derivatives of a Schwartz function are bounded. -/
lemma norm_iteratedFDeriv_le_schwartzNorm (F : 𝓢(W, ℝ)) (j : ℕ) (x : W) :
    ‖iteratedFDeriv ℝ j F x‖ ≤ SchwartzMap.seminorm ℝ 0 j F := by
  simpa using SchwartzMap.le_seminorm ℝ 0 j F x

lemma continuous_iteratedFDeriv_schwartz (F : 𝓢(W, ℝ)) (j : ℕ) :
    Continuous (iteratedFDeriv ℝ j F) := (F.smooth j).continuous_iteratedFDeriv le_rfl

/-- The Banach space of the tuples `(|x|^i D^j F(x))`, `i, j ≤ p`. -/
def JetSpace (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] (p : ℕ) : Type _ :=
  ∀ m : Finset.Iic (p, p), W →ᵇ (W [×m.1.2]→L[ℝ] ℝ)

noncomputable instance (p : ℕ) : NormedAddCommGroup (JetSpace W p) :=
  inferInstanceAs (NormedAddCommGroup (∀ m : Finset.Iic (p, p), W →ᵇ (W [×m.1.2]→L[ℝ] ℝ)))

noncomputable instance (p : ℕ) : NormedSpace ℝ (JetSpace W p) :=
  inferInstanceAs (NormedSpace ℝ (∀ m : Finset.Iic (p, p), W →ᵇ (W [×m.1.2]→L[ℝ] ℝ)))

instance (p : ℕ) : CompleteSpace (JetSpace W p) :=
  inferInstanceAs (CompleteSpace (∀ m : Finset.Iic (p, p), W →ᵇ (W [×m.1.2]→L[ℝ] ℝ)))

/-- The value at `x` of the component `m` of a tuple. -/
noncomputable def jetEval {p : ℕ} (m : Finset.Iic (p, p)) (x : W) :
    JetSpace W p →L[ℝ] (W [×m.1.2]→L[ℝ] ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun v => v m x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } 1 fun v => by
    rw [one_mul]
    exact ((v m).norm_coe_le_norm x).trans
      (norm_le_pi_norm (show ∀ m : Finset.Iic (p, p), W →ᵇ (W [×m.1.2]→L[ℝ] ℝ) from v) m)

lemma norm_jetEval_le {p : ℕ} (m : Finset.Iic (p, p)) (x : W) (v : JetSpace W p) :
    ‖jetEval m x v‖ ≤ ‖v‖ :=
  ((v m).norm_coe_le_norm x).trans
    (norm_le_pi_norm (show ∀ m : Finset.Iic (p, p), W →ᵇ (W [×m.1.2]→L[ℝ] ℝ) from v) m)

lemma jetSpace_ext {p : ℕ} {v w : JetSpace W p} (h : ∀ m x, jetEval m x v = jetEval m x w) :
    v = w := funext fun m => BoundedContinuousFunction.ext fun x => h m x

/-- The component `x ↦ |x|^i D^j F(x)`. -/
noncomputable def jet (F : 𝓢(W, ℝ)) (i j : ℕ) : W →ᵇ (W [×j]→L[ℝ] ℝ) :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => ‖x‖ ^ i • iteratedFDeriv ℝ j F x)
    ((continuous_norm.pow i).smul (continuous_iteratedFDeriv_schwartz F j))
    (SchwartzMap.seminorm ℝ i j F) fun x => by
      rw [norm_smul, norm_pow, norm_norm]
      exact SchwartzMap.le_seminorm ℝ i j F x

lemma jet_apply (F : 𝓢(W, ℝ)) (i j : ℕ) (x : W) :
    jet F i j x = ‖x‖ ^ i • iteratedFDeriv ℝ j F x := rfl

lemma iteratedFDeriv_schwartz_add (F Φ : 𝓢(W, ℝ)) (j : ℕ) (x : W) :
    iteratedFDeriv ℝ j (⇑(F + Φ)) x = iteratedFDeriv ℝ j F x + iteratedFDeriv ℝ j Φ x :=
  iteratedFDeriv_add_apply (F.smooth j).contDiffAt (Φ.smooth j).contDiffAt

lemma iteratedFDeriv_schwartz_smul (r : ℝ) (F : 𝓢(W, ℝ)) (j : ℕ) (x : W) :
    iteratedFDeriv ℝ j (⇑(r • F)) x = r • iteratedFDeriv ℝ j F x :=
  iteratedFDeriv_const_smul_apply (F.smooth j).contDiffAt

/-- The embedding of the Schwartz space in `JetSpace`. -/
noncomputable def jetCLM (p : ℕ) : 𝓢(W, ℝ) →L[ℝ] JetSpace W p :=
  mkCLMtoNormedSpace (fun F => (fun m => jet F m.1.1 m.1.2 : JetSpace W p))
    (fun F Φ => by
      refine jetSpace_ext fun m x => ?_
      change ‖x‖ ^ m.1.1 • iteratedFDeriv ℝ m.1.2 (⇑(F + Φ)) x =
        ‖x‖ ^ m.1.1 • iteratedFDeriv ℝ m.1.2 F x + ‖x‖ ^ m.1.1 • iteratedFDeriv ℝ m.1.2 Φ x
      rw [iteratedFDeriv_schwartz_add, smul_add])
    (fun r F => by
      refine jetSpace_ext fun m x => ?_
      change ‖x‖ ^ m.1.1 • iteratedFDeriv ℝ m.1.2 (⇑(r • F)) x =
        r • ‖x‖ ^ m.1.1 • iteratedFDeriv ℝ m.1.2 F x
      rw [iteratedFDeriv_schwartz_smul, smul_comm])
    ⟨Finset.Iic (p, p), 1, zero_le_one, fun F => by
      rw [one_mul]
      refine (pi_norm_le_iff_of_nonneg (schwartzNorm_nonneg p F)).mpr fun m => ?_
      refine (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (apply_nonneg _ _) _).trans
        ?_
      have := Prod.mk_le_mk.mp (Finset.mem_Iic.mp m.2)
      exact seminorm_le_schwartzNorm F this.1 this.2⟩

lemma jetCLM_apply (p : ℕ) (F : 𝓢(W, ℝ)) (m : Finset.Iic (p, p)) (x : W) :
    jetEval m x (jetCLM p F) = ‖x‖ ^ m.1.1 • iteratedFDeriv ℝ m.1.2 F x := rfl

lemma schwartzNorm_le_norm_jetCLM (p : ℕ) (F : 𝓢(W, ℝ)) : schwartzNorm p F ≤ ‖jetCLM p F‖ :=
  schwartzNorm_le (norm_nonneg _) fun i hi j hj x => by
    let m : Finset.Iic (p, p) := ⟨(i, j), Finset.mem_Iic.mpr (Prod.mk_le_mk.mpr ⟨hi, hj⟩)⟩
    have h1 : ‖jetEval m x (jetCLM p F)‖ = ‖x‖ ^ i * ‖iteratedFDeriv ℝ j F x‖ := by
      rw [jetCLM_apply, norm_smul, norm_pow, norm_norm]
    rw [← h1]
    exact norm_jetEval_le m x _

variable [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] {ν : Measure W}
  [ν.IsAddHaarMeasure]

lemma integrable_mul_pow (F : 𝓢(W, ℝ)) (p : ℕ) : Integrable (fun y => ‖F y‖ * (1 + ‖y‖) ^ p) ν := by
  have h : Integrable (fun y => ∑ m ∈ range (p + 1), (p.choose m : ℝ) * (‖y‖ ^ m * ‖F y‖)) ν :=
    integrable_finsetSum _ fun m _ => (F.integrable_pow_mul ν m).const_mul _
  refine h.congr (Eventually.of_forall fun y => ?_)
  beta_reduce
  rw [add_comm 1 ‖y‖, add_pow, mul_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [one_pow]; ring

end Translate

/-! ## Exchange of the test function and the mollifier -/

section Swap

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W] {ν : Measure W} [ν.IsAddHaarMeasure]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

lemma integrable_smul_translate (L : 𝓢(W, ℝ) →L[ℝ] G) (F Φ : 𝓢(W, ℝ)) :
    Integrable (fun y => F y • L (compSubConstCLM ℝ y Φ)) ν := by
  obtain ⟨p, C, hC, hL⟩ := exists_schwartzNorm_bound L
  refine ((integrable_mul_pow F p).mul_const (C * (2 ^ p * schwartzNorm p Φ))).mono'
    (F.continuous.smul (continuous_translate L Φ)).aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  rw [norm_smul]
  calc _ ≤ ‖F y‖ * (C * (2 ^ p * schwartzNorm p Φ * (1 + ‖y‖) ^ p)) :=
        mul_le_mul_of_nonneg_left ((hL _).trans (mul_le_mul_of_nonneg_left
          (schwartzNorm_translate_le p Φ y) hC)) (norm_nonneg _)
    _ = _ := by ring

lemma integrable_smul_iteratedFDeriv (F Φ : 𝓢(W, ℝ)) (j : ℕ) (x : W) :
    Integrable (fun y => F y • iteratedFDeriv ℝ j Φ (x - y)) ν := by
  refine (F.integrable (μ := ν)).smul_bdd (SchwartzMap.seminorm ℝ 0 j Φ) ?_
    (Eventually.of_forall fun y => norm_iteratedFDeriv_le_schwartzNorm Φ j _)
  exact ((continuous_iteratedFDeriv_schwartz Φ j).comp (continuous_const.sub
    continuous_id)).aestronglyMeasurable

lemma hasFDerivAt_integral_iteratedFDeriv (F Φ : 𝓢(W, ℝ)) (j : ℕ) (x : W) :
    HasFDerivAt (fun x => ∫ y, F y • iteratedFDeriv ℝ j Φ (x - y) ∂ν)
      (∫ y, F y • fderiv ℝ (iteratedFDeriv ℝ j Φ) (x - y) ∂ν) x := by
  have hd : Differentiable ℝ (iteratedFDeriv ℝ j Φ) :=
    (Φ.smooth (j + 1)).differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self j)
  let I := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => W) ℝ)
  have hI : (fun y => F y • fderiv ℝ (iteratedFDeriv ℝ j Φ) (x - y)) =
      fun y => I (F y • iteratedFDeriv ℝ (j + 1) Φ (x - y)) := funext fun y => by
    rw [map_smul, iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
    exact congrArg _ (I.apply_symm_apply _).symm
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (s := Set.univ) univ_mem
    (bound := fun y => ‖F y‖ * SchwartzMap.seminorm ℝ 0 (j + 1) Φ)
    (F := fun x y => F y • iteratedFDeriv ℝ j Φ (x - y))
    (F' := fun x y => F y • fderiv ℝ (iteratedFDeriv ℝ j Φ) (x - y))
    (Eventually.of_forall fun x => (integrable_smul_iteratedFDeriv F Φ j x).aestronglyMeasurable)
    (integrable_smul_iteratedFDeriv F Φ j x)
    (hI ▸ I.continuous.comp_aestronglyMeasurable
      (integrable_smul_iteratedFDeriv F Φ (j + 1) x).aestronglyMeasurable)
    (Eventually.of_forall fun y x _ => ?_) ((F.integrable (μ := ν)).norm.mul_const _)
    (Eventually.of_forall fun y x _ => ?_)
  · rw [norm_smul, norm_fderiv_iteratedFDeriv]
    exact mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_le_schwartzNorm Φ _ _) (norm_nonneg _)
  · have := (hasFDerivAt_comp_sub (𝕜 := ℝ) (f := iteratedFDeriv ℝ j Φ) (x := x) y).mpr
      (hd (x - y)).hasFDerivAt
    exact this.const_smul (F y)

/-- Both sides are `D^j (F * Φ)`. -/
lemma integral_smul_iteratedFDeriv_comm (F Φ : 𝓢(W, ℝ)) (j : ℕ) : ∀ x : W,
    ∫ y, F y • iteratedFDeriv ℝ j Φ (x - y) ∂ν = ∫ z, Φ z • iteratedFDeriv ℝ j F (x - z) ∂ν := by
  induction j with
  | zero =>
    intro x
    rw [← integral_sub_left_eq_self (fun y => F y • iteratedFDeriv ℝ 0 Φ (x - y)) ν x]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    ext m
    simp only [_root_.smul_apply, iteratedFDeriv_zero_apply, sub_sub_cancel, smul_eq_mul]
    ring
  | succ j ih =>
    intro x
    have h1 := (hasFDerivAt_integral_iteratedFDeriv (ν := ν) F Φ j x).unique
      ((hasFDerivAt_integral_iteratedFDeriv (ν := ν) Φ F j x).congr_of_eventuallyEq
        (Eventually.of_forall ih))
    let I := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => W) ℝ).symm
    have h2 : ∀ A B : 𝓢(W, ℝ), ∫ y, A y • iteratedFDeriv ℝ (j + 1) B (x - y) ∂ν =
        I (∫ y, A y • fderiv ℝ (iteratedFDeriv ℝ j B) (x - y) ∂ν) := fun A B => by
      have h3 := LinearIsometry.integral_comp_comm (μ := ν) (𝕜 := ℝ)
        (E := W →L[ℝ] (W [×j]→L[ℝ] ℝ)) (F := W [×(j + 1)]→L[ℝ] ℝ) I.toLinearIsometry
        fun y => A y • fderiv ℝ (iteratedFDeriv ℝ j B) (x - y)
      refine Eq.trans ?_ h3
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      beta_reduce
      rw [map_smul]; rfl
    rw [h2, h2, h1]

/-- The identity in `JetSpace`. -/
lemma integral_smul_jetCLM_comm (p : ℕ) (F Φ : 𝓢(W, ℝ)) :
    ∫ y, F y • jetCLM p (compSubConstCLM ℝ y Φ) ∂ν =
      ∫ z, Φ z • jetCLM p (compSubConstCLM ℝ z F) ∂ν := by
  refine jetSpace_ext fun m x => ?_
  have h : ∀ A B : 𝓢(W, ℝ), jetEval m x (∫ y, A y • jetCLM p (compSubConstCLM ℝ y B) ∂ν) =
      ‖x‖ ^ m.1.1 • ∫ y, A y • iteratedFDeriv ℝ m.1.2 B (x - y) ∂ν := fun A B => by
    rw [← (jetEval m x).integral_comp_comm (integrable_smul_translate (jetCLM p) A B),
      ← integral_smul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    beta_reduce
    rw [map_smul, jetCLM_apply, iteratedFDeriv_translate, smul_comm]
  rw [h, h, integral_smul_iteratedFDeriv_comm]

/-- **Exchange of the test function and the mollifier**, for every continuous linear functional on
the Schwartz space: both sides are `L (F * Φ)`. -/
theorem integral_smul_translate_comm (L : 𝓢(W, ℝ) →L[ℝ] ℝ) (F Φ : 𝓢(W, ℝ)) :
    ∫ y, F y • L (compSubConstCLM ℝ y Φ) ∂ν = ∫ z, Φ z • L (compSubConstCLM ℝ z F) ∂ν := by
  obtain ⟨p, C, hC, hL⟩ := exists_schwartzNorm_bound L
  let ι : 𝓢(W, ℝ) →ₗ[ℝ] JetSpace W p := (jetCLM p).toLinearMap
  have hι : ∀ F, ‖L F‖ ≤ C * ‖ι F‖ := fun F =>
    (hL F).trans (mul_le_mul_of_nonneg_left (schwartzNorm_le_norm_jetCLM p F) hC)
  have hinj : Function.Injective ι := by
    rw [injective_iff_map_eq_zero]
    intro F hF
    have h1 := schwartzNorm_le_norm_jetCLM p F
    have h2 : jetCLM p F = 0 := hF
    rw [h2, norm_zero] at h1
    ext x
    have h3 := (SchwartzMap.norm_le_seminorm ℝ F x).trans
      ((seminorm_le_schwartzNorm F (Nat.zero_le p) (Nat.zero_le p)).trans h1)
    exact norm_le_zero_iff.mp h3
  let e := LinearEquiv.ofInjective ι hinj
  let f : StrongDual ℝ (LinearMap.range ι) :=
    (L.toLinearMap.comp e.symm.toLinearMap).mkContinuous C fun v => by
      have h1 := hι (e.symm v)
      have h2 : ι (e.symm v) = v := congrArg Subtype.val (e.apply_symm_apply v)
      rw [h2] at h1
      exact h1
  obtain ⟨g, hg, -⟩ := exists_extension_norm_eq _ f
  have hgL : ∀ F, g (jetCLM p F) = L F := fun F => by
    have h1 := hg (e F)
    have h2 : f (e F) = L (e.symm (e F)) := rfl
    rw [h2, e.symm_apply_apply] at h1
    exact h1
  have h : ∀ A B : 𝓢(W, ℝ), ∫ y, A y • L (compSubConstCLM ℝ y B) ∂ν =
      g (∫ y, A y • jetCLM p (compSubConstCLM ℝ y B) ∂ν) := fun A B => by
    rw [← g.integral_comp_comm (integrable_smul_translate (jetCLM p) A B)]
    exact integral_congr_ae (Eventually.of_forall fun y => by
      beta_reduce; rw [map_smul, hgL])
  rw [h, h, integral_smul_jetCLM_comm]

end Swap

/-! ## Density of products -/

section Density

variable {k d : ℕ}

/-- `A` contains, with every point, small balls around it moved in a fixed direction. This holds for
the whole space and for half spaces. -/
def Fat (A : Set (Fin d → ℝ)) : Prop :=
  ∀ ε > 0, ∃ (c : Fin d → ℝ) (r : ℝ), 0 < r ∧ ‖c‖ + r ≤ ε ∧ ∀ a ∈ A, ∀ w, ‖w - c‖ ≤ r → a + w ∈ A

lemma fat_univ : Fat (Set.univ : Set (Fin d → ℝ)) := fun ε hε =>
  ⟨0, ε, hε, by simp, fun _ _ _ _ => Set.mem_univ _⟩

lemma fat_halfSpace {u : Fin d → ℝ} (hu : u ⬝ᵥ u = 1) (c : ℝ) :
    Fat {z : Fin d → ℝ | c ≤ u ⬝ᵥ z} := by
  intro ε hε
  set M := ∑ i, |u i|
  have hM : 0 ≤ M := sum_nonneg fun _ _ => abs_nonneg _
  have hd : ∀ v : Fin d → ℝ, |u ⬝ᵥ v| ≤ M * ‖v‖ := fun v => by
    rw [dotProduct, sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v i) (abs_nonneg _)
  -- move by `t u`, with a ball of radius `t / (M + 1)`
  let t := ε / (‖u‖ + 1)
  have hu0 := norm_nonneg u
  have ht : 0 < t := by positivity
  refine ⟨t • u, t / (M + 1), by positivity, ?_, fun a ha w hw => ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg ht.le]
    have h1 : t / (M + 1) ≤ t := div_le_self ht.le (by linarith)
    have h2 : t * (‖u‖ + 1) = ε := div_mul_cancel₀ _ (by positivity)
    linarith
  · have h1 := hd (w - t • u)
    have h2 : M * ‖w - t • u‖ ≤ t := by
      calc _ ≤ M * (t / (M + 1)) := mul_le_mul_of_nonneg_left hw hM
        _ = t * (M / (M + 1)) := by ring
        _ ≤ t * 1 := mul_le_mul_of_nonneg_left
            ((div_le_one (by positivity)).mpr (by linarith)) ht.le
        _ = t := mul_one t
    rw [dotProduct_sub, dotProduct_smul, hu, smul_eq_mul, mul_one] at h1
    have h3 := (abs_le.mp (h1.trans h2)).1
    change c ≤ u ⬝ᵥ (a + w)
    rw [dotProduct_add]
    have : c ≤ u ⬝ᵥ a := ha
    linarith

/-- **Products of tests determine the functional**, also with supports in `A`. -/
theorem eq_zero_of_tensorS (L : 𝓢(Fin k → Fin d → ℝ, ℝ) →L[ℝ] ℝ)
    {A : Set (Fin d → ℝ)} (hA : Fat A)
    (h : ∀ f : Fin k → 𝓢(Fin d → ℝ, ℝ), (∀ i z, f i z ≠ 0 → z ∈ A) → L (tensorS f) = 0)
    {F : 𝓢(Fin k → Fin d → ℝ, ℝ)} (hF : ∀ x, F x ≠ 0 → ∀ i, x i ∈ A) : L F = 0 := by
  by_contra hne
  let g : (Fin k → Fin d → ℝ) → ℝ := fun z => L (compSubConstCLM ℝ z F)
  have hg : Continuous g := continuous_translate L F
  have hg0 : g 0 = L F := by simp [g]
  have hpos : 0 < |L F| / 2 := by positivity
  obtain ⟨δ, hδ, hδg⟩ := Metric.continuous_iff.mp hg 0 _ hpos
  obtain ⟨c, r, hr, hcr, hAr⟩ := hA (δ / 2) (by positivity)
  let b : ContDiffBump c := ⟨r / 2, r, by positivity, by linarith⟩
  let φ : 𝓢(Fin d → ℝ, ℝ) := b.hasCompactSupport.toSchwartzMap b.contDiff
  have hφ : ∀ z, φ z = b z := fun _ => rfl
  have hφs : ∀ z, φ z ≠ 0 → ‖z - c‖ < r := fun z hz => by
    have : z ∈ Function.support b := hz
    rw [b.support_eq, Metric.mem_ball, dist_eq_norm] at this
    exact this
  let Φ : 𝓢(Fin k → Fin d → ℝ, ℝ) := tensorS fun _ => φ
  have hΦ0 : ∀ z, 0 ≤ Φ z := fun z => 
    show 0 ≤ ∏ i, φ (z i) from prod_nonneg fun i _ => b.nonneg
  have hΦs : ∀ z, Φ z ≠ 0 → dist z 0 < δ := fun z hz => by
    have h1 : ∀ i, φ (z i) ≠ 0 := fun i h0 => hz (prod_eq_zero (mem_univ i) h0)
    rw [dist_zero_right]
    refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_)
      (half_lt_self hδ)
    have h2 := norm_add_le (z i - c) c
    rw [sub_add_cancel] at h2
    linarith [hφs _ (h1 i)]
  -- the left side vanishes
  have h1 : ∫ y, F y • L (compSubConstCLM ℝ y Φ) = 0 := by
    refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
    by_cases hy : F y = 0
    · simp [hy]
    have e : compSubConstCLM ℝ y Φ = tensorS fun i => compSubConstCLM ℝ (y i) φ := by
      ext x; rfl
    have : L (compSubConstCLM ℝ y Φ) = 0 := by
      rw [e]
      refine h _ fun i z hz => ?_
      have h2 := hAr (y i) (hF y hy i) (z - y i) (hφs _ hz).le
      rwa [add_sub_cancel] at h2
    simp [this]
  rw [integral_smul_translate_comm L F Φ] at h1
  have hiΦ : Integrable Φ := by
    rw [← integrable_norm_iff Φ.continuous.aestronglyMeasurable]
    simpa using integrable_mul_pow (ν := volume) Φ 0
  have hiΦg : Integrable fun z => Φ z * g z := integrable_smul_translate L Φ F
  have hint : 0 < ∫ z, Φ z := by
    have e : ∫ z, Φ z = ∏ _i : Fin k, ∫ y, φ y :=
      integral_fintype_prod_volume_eq_prod fun (_ : Fin k) y => φ y
    rw [e]
    exact prod_pos fun _ _ => b.integral_pos
  have h2 : |L F| * ∫ z, Φ z ≤ |L F| / 2 * ∫ z, Φ z := by
    calc |L F| * ∫ z, Φ z = |∫ z, Φ z * (g 0 - g z)| := by
          simp only [mul_sub]
          rw [integral_sub (hiΦ.mul_const _) hiΦg, integral_mul_const, hg0]
          have : ∫ z, Φ z * g z = 0 := h1
          rw [this, sub_zero, abs_mul, abs_of_pos hint, mul_comm]
      _ ≤ ∫ z, |L F| / 2 * Φ z := by
          rw [← Real.norm_eq_abs]
          refine norm_integral_le_of_norm_le (hiΦ.const_mul _) (Eventually.of_forall fun z => ?_)
          rw [norm_mul, Real.norm_of_nonneg (hΦ0 z), mul_comm]
          by_cases hz : Φ z = 0
          · simp [hz]
          have := (hδg z (hΦs z hz)).le
          rw [dist_comm, Real.dist_eq] at this
          exact mul_le_mul_of_nonneg_right this (hΦ0 z)
      _ = _ := integral_const_mul _ _
  nlinarith

/-- **Density with supports**: a Schwartz function supported in `A^k` is a limit of linear
combinations of products of tests supported in `A`. -/
theorem mem_closure_span_tensorS {A : Set (Fin d → ℝ)} (hA : Fat A)
    {F : 𝓢(Fin k → Fin d → ℝ, ℝ)} (hF : ∀ x, F x ≠ 0 → ∀ i, x i ∈ A) :
    F ∈ closure (Submodule.span ℝ {G : 𝓢(Fin k → Fin d → ℝ, ℝ) |
      ∃ f : Fin k → 𝓢(Fin d → ℝ, ℝ), (∀ i z, f i z ≠ 0 → z ∈ A) ∧ tensorS f = G} :
        Set 𝓢(Fin k → Fin d → ℝ, ℝ)) := by
  set V := Submodule.span ℝ {G : 𝓢(Fin k → Fin d → ℝ, ℝ) |
      ∃ f : Fin k → 𝓢(Fin d → ℝ, ℝ), (∀ i z, f i z ≠ 0 → z ∈ A) ∧ tensorS f = G}
  by_contra hne
  obtain ⟨L, u, h1, h2⟩ := geometric_hahn_banach_point_closed V.convex.closure isClosed_closure hne
  have h0 : ∀ G ∈ V, L G = 0 := fun G hG => by
    by_contra hG0
    have h3 := h2 (((u - 1) / L G) • G) (subset_closure (V.smul_mem _ hG))
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hG0] at h3
    linarith
  have h3 : L F = 0 := eq_zero_of_tensorS L hA
    (fun f hf => h0 _ (Submodule.subset_span ⟨f, hf, rfl⟩)) hF
  have h4 := h2 0 (subset_closure V.zero_mem)
  rw [map_zero] at h4
  linarith

/-- **Products of tests span a dense subspace of the Schwartz space.** -/
theorem dense_span_tensorS : Dense (Submodule.span ℝ (Set.range
    fun f : Fin k → 𝓢(Fin d → ℝ, ℝ) => tensorS f) : Set 𝓢(Fin k → Fin d → ℝ, ℝ)) := fun F => by
  refine closure_mono (Submodule.span_mono ?_)
    (mem_closure_span_tensorS fat_univ (F := F) fun _ _ _ => Set.mem_univ _)
  rintro _ ⟨f, -, rfl⟩
  exact ⟨f, rfl⟩

/-- A continuous linear map on the Schwartz space of `(ℝ^d)^k` is determined by its values on
products of tests. -/
theorem clm_ext_tensorS {G : Type*} [AddCommGroup G] [Module ℝ G] [TopologicalSpace G] [T2Space G]
    {L M : 𝓢(Fin k → Fin d → ℝ, ℝ) →L[ℝ] G} (h : ∀ f, L (tensorS f) = M (tensorS f)) : L = M :=
  ContinuousLinearMap.ext_on dense_span_tensorS fun _ ⟨f, hf⟩ => hf ▸ h f

end Density

end StatMech.SchwartzKernel
