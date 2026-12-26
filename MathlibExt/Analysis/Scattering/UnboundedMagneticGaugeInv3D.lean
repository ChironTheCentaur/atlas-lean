/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D

/-!
# Gauge invariance of the weak data (MS8 rung G4)

Rung G4 of MS8 (the gauge step of Theorem A, `haberman-mag-stab-3d/ms8/HANDOFF_MS8.md`). Wording:
Theorem A is **possibly new**; this file proves one lemma on the way, not the theorem.

For a **real** smooth `ψ` with compact support in `B = ball 0 1`, put `e = e^{-iψ}` and
`P' = (A + ∇ψ, g₀, g)` (`MagPot.gauge`). The main result `MagDataErrLe.gauge` says: if the weak data
error of `(P₁, P₂)` is `≤ δ` then that of `(P₁, P₂')` is `≤ δ`, with the **same** `δ`. The proof:

* `magIntegrand_gauge`: `Q_{A+∇ψ}(e u, w) = Q_A(u, e w)` pointwise (product-rule gradients);
* product rules for weak gradients with a smooth bounded multiplier, in `H¹(B)` (`IsH1B.mul`) and
  in `H¹₀(B)` (`IsH10B.mul`), and `IsH1B.mul_isH10B`: a cut-off with compact support in `B` times an
  `H¹(B)` function is in `H¹₀(B)`;
* the solution `v₂` for `P₂` becomes `e v₂` for `P₂'`; the trace is kept because
  `(1 − e) v₂ ∈ H¹₀(B)` (as `ψ = 0` near `∂B`); and `Q₂(v₂, e w) = Q₂(v₂, w)` because
  `(1 − e) w ∈ H¹₀(B)` and `v₂` is a solution.

`ψ` is only assumed smooth, real and compactly supported in `B`: no bound on `ψ` or `∇ψ` enters `δ`.
The extra hypotheses `A₂, g₀, gⱼ ∈ L³(B)` are used only to split `Q₂(v₂, ·)` linearly.
`magDataErrLe_gauge_self` is the sanity case: gauge-equivalent potentials have data error `0`.
-/

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D

open MeasureTheory Set Filter Metric
open scoped ENNReal ContDiff
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D

/-! ## Products with smooth multipliers -/

/-- A continuous compactly supported function with support in `B`, times an `L²(B)` function, is
integrable on `ℝ³`. -/
theorem integrable_mul_of_tsupport {u f : R3 → ℂ} (hu : MemLp u 2 μB) (hf : Continuous f)
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ ball (0 : R3) 1) :
    Integrable (fun x => u x * f x) volume := by
  obtain ⟨C, hC⟩ := hf.bounded_above_of_compact_support hc
  have h1 : IntegrableOn (fun x => u x * f x) (ball (0 : R3) 1) volume :=
    (hu.integrable one_le_two).mul_bdd hf.aestronglyMeasurable
      (Eventually.of_forall hC)
  refine h1.integrable_of_forall_notMem_eq_zero fun x hx => ?_
  rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hs h)), mul_zero]

theorem pd_mul {m φ : R3 → ℂ} (hm : Differentiable ℝ m) (hφ : Differentiable ℝ φ) (j : Fin 3)
    (x : R3) : pd j (fun y => m y * φ y) x = m x * pd j φ x + pd j m x * φ x := by
  unfold pd
  rw [fderiv_fun_mul (hm x) (hφ x)]
  simp [mul_comm]

/-- The product rule for a weak gradient in `B`, tested against `φ` with `mφ` a test in `B`. -/
theorem integral_mul_pd_eq {u m φ : R3 → ℂ} {G : Fin 3 → R3 → ℂ} (hu : HasWeakGradIn 1 u G)
    (hm : ContDiff ℝ ∞ m) (hφ : ContDiff ℝ ∞ φ) (hmφ : IsTestIn 1 (fun x => m x * φ x)) (j : Fin 3)
    (hc : HasCompactSupport (fun x => pd j m x * φ x))
    (hs : tsupport (fun x => pd j m x * φ x) ⊆ ball (0 : R3) 1) :
    ∫ x, m x * u x * pd j φ x = -∫ x, (m x * G j x + pd j m x * u x) * φ x := by
  have hmd : Differentiable ℝ m := hm.differentiable (by simp)
  have hφd : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hpdm : Continuous (pd j m) := (hm.continuous_fderiv (by simp)).clm_apply continuous_const
  have hK : Continuous (fun x => pd j m x * φ x) := hpdm.mul hφ.continuous
  obtain ⟨hs1, hc1, hsub1⟩ := hmφ
  have hpdK : Continuous (pd j (fun x => m x * φ x)) :=
    (hs1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hcK : HasCompactSupport (pd j (fun x => m x * φ x)) := hc1.fderiv_apply (𝕜 := ℝ) _
  have hsK : tsupport (pd j (fun x => m x * φ x)) ⊆ ball (0 : R3) 1 :=
    (tsupport_fderiv_apply_subset (𝕜 := ℝ) _).trans hsub1
  have i1 := integrable_mul_of_tsupport hu.1 hpdK hcK hsK
  have i2 := integrable_mul_of_tsupport hu.1 hK hc hs
  have i3 := integrable_mul_of_tsupport (hu.2.1 j) hs1.continuous hc1 hsub1
  have hw := hu.2.2 _ ⟨hs1, hc1, hsub1⟩ j
  have e1 : (fun x => m x * u x * pd j φ x) =
      fun x => u x * pd j (fun y => m y * φ y) x - u x * (pd j m x * φ x) := by
    ext x; rw [pd_mul hmd hφd]; ring
  have e2 : (fun x => (m x * G j x + pd j m x * u x) * φ x) =
      fun x => G j x * (m x * φ x) + u x * (pd j m x * φ x) := by
    ext x; ring
  rw [e1, e2, integral_sub i1 i2, integral_add i3 i2, hw]
  ring

/-- Multiplication by a bounded measurable function keeps `Lᵖ`. -/
theorem memLp_mul_bdd {μ : Measure R3} {p : ℝ≥0∞} {m u : R3 → ℂ} {C : ℝ} (hu : MemLp u p μ)
    (hm : Continuous m) (hC : ∀ x, ‖m x‖ ≤ C) : MemLp (fun x => m x * u x) p μ :=
  hu.of_le_mul (hm.aestronglyMeasurable.mul hu.aestronglyMeasurable)
    (Eventually.of_forall fun x => by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _))

theorem continuous_pd {m : R3 → ℂ} (hm : ContDiff ℝ ∞ m) (j : Fin 3) : Continuous (pd j m) :=
  (hm.continuous_fderiv (by simp)).clm_apply continuous_const

theorem contDiff_pd {m : R3 → ℂ} (hm : ContDiff ℝ ∞ m) (j : Fin 3) : ContDiff ℝ ∞ (pd j m) := by
  unfold pd
  exact (hm.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

/-- **Weak product rule in `B`**: `∂ⱼ(m u) = m ∂ⱼu + ∂ⱼm u` for a smooth multiplier `m` with `m` and
`∇m` bounded. -/
theorem HasWeakGradIn.mul {u m : R3 → ℂ} {G : Fin 3 → R3 → ℂ} (hu : HasWeakGradIn 1 u G)
    (hm : ContDiff ℝ ∞ m) {C : ℝ} (hmb : ∀ x, ‖m x‖ ≤ C) (hdm : ∀ j x, ‖pd j m x‖ ≤ C) :
    HasWeakGradIn 1 (fun x => m x * u x) (fun j x => m x * G j x + pd j m x * u x) := by
  refine ⟨memLp_mul_bdd hu.1 hm.continuous hmb, fun j =>
    (memLp_mul_bdd (hu.2.1 j) hm.continuous hmb).add
      (memLp_mul_bdd hu.1 (continuous_pd hm j) (hdm j)), fun φ hφ j => ?_⟩
  obtain ⟨hs, hc, hsub⟩ := hφ
  exact integral_mul_pd_eq hu hm hs ⟨hm.mul hs, hc.mul_left,
      tsupport_mul_subset_right.trans hsub⟩ j hc.mul_left
    (tsupport_mul_subset_right.trans hsub)

theorem IsH1B.mul {u m : R3 → ℂ} {G : Fin 3 → R3 → ℂ} (hu : IsH1B u G)
    (hm : ContDiff ℝ ∞ m) {C : ℝ} (hmb : ∀ x, ‖m x‖ ≤ C) (hdm : ∀ j x, ‖pd j m x‖ ≤ C) :
    IsH1B (fun x => m x * u x) (fun j x => m x * G j x + pd j m x * u x) :=
  ⟨HasWeakGradIn.mul hu.1 hm hmb hdm, memLp_mul_bdd hu.2 hm.continuous hmb⟩

/-- A function in `Lᵖ(B)` vanishing off `B` is in `Lᵖ(ℝ³)`. -/
theorem memLp_of_μB {p : ℝ≥0∞} {f : R3 → ℂ} (hf : MemLp f p μB)
    (h0 : ∀ x, x ∉ ball (0 : R3) 1 → f x = 0) : MemLp f p volume := by
  have := (memLp_indicator_iff_restrict (μ := volume) (f := f) (p := p)
    measurableSet_ball.nullMeasurableSet).2 hf
  convert this using 1
  ext x
  by_cases hx : x ∈ ball (0 : R3) 1
  · simp [hx]
  · simp [hx, h0 x hx]

/-- Whole-space product rule against a test `φ`, for `w, Gw ∈ L²(ℝ³)`. -/
theorem integral_mul_pd_eq_of_isH10B {w m φ : R3 → ℂ} {Gw : Fin 3 → R3 → ℂ} (hw : IsH10B w Gw)
    (hm : ContDiff ℝ ∞ m) (hφ : IsTest φ) (j : Fin 3) :
    ∫ x, m x * w x * pd j φ x = -∫ x, (m x * Gw j x + pd j m x * w x) * φ x := by
  obtain ⟨hs, hc⟩ := hφ
  have hmd : Differentiable ℝ m := hm.differentiable (by simp)
  have hφd : Differentiable ℝ φ := hs.differentiable (by simp)
  have hmφ : IsTest (fun x => m x * φ x) := ⟨hm.mul hs, hc.mul_left⟩
  have hK : Continuous (fun x => pd j m x * φ x) := (continuous_pd hm j).mul hs.continuous
  have hKc : HasCompactSupport (fun x => pd j m x * φ x) := hc.mul_left
  have hpdK : Continuous (pd j (fun x => m x * φ x)) := continuous_pd hmφ.1 j
  have hcK : HasCompactSupport (pd j (fun x => m x * φ x)) := hmφ.2.fderiv_apply (𝕜 := ℝ) _
  have i1 : Integrable (fun x => w x * pd j (fun y => m y * φ y) x) volume :=
    integrable_mul_two hw.1 (hpdK.memLp_of_hasCompactSupport hcK)
  have i2 : Integrable (fun x => w x * (pd j m x * φ x)) volume :=
    integrable_mul_two hw.1 (hK.memLp_of_hasCompactSupport hKc)
  have i3 : Integrable (fun x => Gw j x * (m x * φ x)) volume :=
    integrable_mul_two (hw.2.2.1 j) (hmφ.1.continuous.memLp_of_hasCompactSupport hmφ.2)
  have hw' := hw.2.2.2.1 _ hmφ j
  have e1 : (fun x => m x * w x * pd j φ x) =
      fun x => w x * pd j (fun y => m y * φ y) x - w x * (pd j m x * φ x) := by
    ext x; rw [pd_mul hmd hφd]; ring
  have e2 : (fun x => (m x * Gw j x + pd j m x * w x) * φ x) =
      fun x => Gw j x * (m x * φ x) + w x * (pd j m x * φ x) := by
    ext x; ring
  rw [e1, e2, integral_sub i1 i2, integral_add i3 i2, hw']
  ring

/-- **`H¹₀(B)` is stable under bounded smooth multipliers.** -/
theorem IsH10B.mul {w m : R3 → ℂ} {Gw : Fin 3 → R3 → ℂ} (hw : IsH10B w Gw)
    (hm : ContDiff ℝ ∞ m) {C : ℝ} (hmb : ∀ x, ‖m x‖ ≤ C) (hdm : ∀ j x, ‖pd j m x‖ ≤ C) :
    IsH10B (fun x => m x * w x) (fun j x => m x * Gw j x + pd j m x * w x) := by
  refine ⟨memLp_mul_bdd hw.1 hm.continuous hmb, memLp_mul_bdd hw.2.1 hm.continuous hmb,
    fun j => (memLp_mul_bdd (hw.2.2.1 j) hm.continuous hmb).add
      (memLp_mul_bdd hw.1 (continuous_pd hm j) (hdm j)),
    fun φ hφ j => integral_mul_pd_eq_of_isH10B hw hm hφ j, ?_⟩
  filter_upwards [hw.2.2.2.2] with x hx h
  rw [hx h, mul_zero]

/-- **A cut-off times an `H¹(B)` function is in `H¹₀(B)`**, for a smooth `m` with compact support
in `B`. -/
theorem IsH1B.mul_isH10B {u m : R3 → ℂ} {G : Fin 3 → R3 → ℂ} (hu : IsH1B u G)
    (hm : ContDiff ℝ ∞ m) (hmc : HasCompactSupport m) (hms : tsupport m ⊆ ball (0 : R3) 1) :
    IsH10B (fun x => m x * u x) (fun j x => m x * G j x + pd j m x * u x) := by
  obtain ⟨C1, hC1⟩ := hm.continuous.bounded_above_of_compact_support hmc
  have hdc : ∀ j, HasCompactSupport (pd j m) := fun j => hmc.fderiv_apply (𝕜 := ℝ) _
  have hds : ∀ j, tsupport (pd j m) ⊆ ball (0 : R3) 1 := fun j =>
    (tsupport_fderiv_apply_subset (𝕜 := ℝ) _).trans hms
  have hdb : ∀ j, ∃ C, ∀ x, ‖pd j m x‖ ≤ C := fun j =>
    (continuous_pd hm j).bounded_above_of_compact_support (hdc j)
  choose C2 hC2 using hdb
  set C := max C1 (∑ j, |C2 j|)
  have hmb : ∀ x, ‖m x‖ ≤ C := fun x => (hC1 x).trans (le_max_left _ _)
  have hdm : ∀ j x, ‖pd j m x‖ ≤ C := fun j x => by
    refine (hC2 j x).trans ((le_abs_self _).trans ((?_ : |C2 j| ≤ ∑ j, |C2 j|).trans
      (le_max_right _ _)))
    exact Finset.single_le_sum (f := fun j => |C2 j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  have hloc := HasWeakGradIn.mul hu.1 hm hmb hdm
  have z0 : ∀ x, x ∉ ball (0 : R3) 1 → m x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport (fun h => hx (hms h))
  have z1 : ∀ j x, x ∉ ball (0 : R3) 1 → pd j m x = 0 := fun j x hx =>
    image_eq_zero_of_notMem_tsupport (fun h => hx (hds j h))
  refine ⟨memLp_of_μB hloc.1 (fun x hx => by simp [z0 x hx]),
    memLp_of_μB (memLp_mul_bdd hu.2 hm.continuous hmb) (fun x hx => by simp [z0 x hx]),
    fun j => memLp_of_μB (hloc.2.1 j) (fun x hx => by simp [z0 x hx, z1 j x hx]),
    fun φ hφ j => integral_mul_pd_eq hu.1 hm hφ.1 ⟨hm.mul hφ.1, hmc.mul_right,
      tsupport_mul_subset_left.trans hms⟩ j (hdc j).mul_right
      (tsupport_mul_subset_left.trans (hds j)),
    Eventually.of_forall fun x hx => by simp [z0 x hx]⟩

/-- `H¹₀(B)` is closed under addition. -/
theorem IsH10B.add {w w' : R3 → ℂ} {G G' : Fin 3 → R3 → ℂ} (h : IsH10B w G) (h' : IsH10B w' G') :
    IsH10B (fun x => w x + w' x) (fun j x => G j x + G' j x) := by
  refine ⟨h.1.add h'.1, h.2.1.add h'.2.1, fun j => (h.2.2.1 j).add (h'.2.2.1 j),
    fun φ hφ j => ?_, ?_⟩
  · have hpd : MemLp (pd j φ) 2 volume :=
      (continuous_pd hφ.1 j).memLp_of_hasCompactSupport (hφ.2.fderiv_apply (𝕜 := ℝ) _)
    have hφ2 : MemLp φ 2 volume := hφ.1.continuous.memLp_of_hasCompactSupport hφ.2
    have e1 : (fun x => (w x + w' x) * pd j φ x) = fun x => w x * pd j φ x + w' x * pd j φ x := by
      ext x; ring
    have e2 : (fun x => (G j x + G' j x) * φ x) = fun x => G j x * φ x + G' j x * φ x := by
      ext x; ring
    rw [e1, e2, integral_add (integrable_mul_two h.1 hpd) (integrable_mul_two h'.1 hpd),
      integral_add (integrable_mul_two (h.2.2.1 j) hφ2) (integrable_mul_two (h'.2.2.1 j) hφ2),
      h.2.2.2.1 φ hφ j, h'.2.2.2.1 φ hφ j]
    ring
  · filter_upwards [h.2.2.2.2, h'.2.2.2.2] with x hx hx' hb
    rw [hx hb, hx' hb, add_zero]

/-! ## The gauge factor `e^{-iψ}` -/

/-- The real partial derivative `∂ⱼψ` of a real function. -/
def pdR (j : Fin 3) (ψ : R3 → ℝ) (x : R3) : ℝ := fderiv ℝ ψ x (EuclideanSpace.single j 1)

/-- The gauge factor `e^{-iψ}`. -/
def gaugeE (ψ : R3 → ℝ) (x : R3) : ℂ := Complex.exp (-(Complex.I * (ψ x : ℂ)))

/-- The gauged potential `(A + ∇ψ, g₀, g)`. -/
def MagPot.gauge (P : MagPot) (ψ : R3 → ℝ) : MagPot :=
  ⟨fun j x => P.A j x + pdR j ψ x, P.g0, P.g⟩

theorem norm_gaugeE (ψ : R3 → ℝ) (x : R3) : ‖gaugeE ψ x‖ = 1 := by
  simp [gaugeE, Complex.norm_exp]

theorem contDiff_gaugeE {ψ : R3 → ℝ} (hψ : ContDiff ℝ ∞ ψ) : ContDiff ℝ ∞ (gaugeE ψ) :=
  Complex.contDiff_exp.comp ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hψ)).neg)

theorem pd_gaugeE {ψ : R3 → ℝ} (hψ : Differentiable ℝ ψ) (j : Fin 3) (x : R3) :
    pd j (gaugeE ψ) x = -(Complex.I * (pdR j ψ x : ℂ)) * gaugeE ψ x := by
  have h1 : HasFDerivAt (fun y => (ψ y : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ ψ x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x (hψ x).hasFDerivAt
  have h3 : HasFDerivAt (fun y => Complex.exp (-(Complex.I * (ψ y : ℂ)))) _ x :=
    ((h1.const_mul Complex.I).neg).cexp
  unfold pd gaugeE
  rw [h3.fderiv]
  simp [pdR]
  ring

theorem pd_one_sub_gaugeE (ψ : R3 → ℝ) (j : Fin 3) (x : R3) :
    pd j (fun y => 1 - gaugeE ψ y) x = -pd j (gaugeE ψ) x := by
  unfold pd
  rw [fderiv_const_sub]
  simp

theorem one_sub_gaugeE_eq_zero {ψ : R3 → ℝ} {x : R3} (hx : ψ x = 0) : 1 - gaugeE ψ x = 0 := by
  simp [gaugeE, hx]

theorem hasCompactSupport_one_sub_gaugeE {ψ : R3 → ℝ} (hψc : HasCompactSupport ψ) :
    HasCompactSupport (fun y => 1 - gaugeE ψ y) :=
  hψc.mono' fun _ hx => subset_closure (fun h => hx (one_sub_gaugeE_eq_zero h))

theorem tsupport_one_sub_gaugeE (ψ : R3 → ℝ) :
    tsupport (fun y => 1 - gaugeE ψ y) ⊆ tsupport ψ :=
  closure_mono fun _ hx h => hx (one_sub_gaugeE_eq_zero h)

/-- Uniform bounds: `‖e^{-iψ}‖, ‖1 − e^{-iψ}‖, ‖∂ⱼ e^{-iψ}‖, ‖∂ⱼ(1 − e^{-iψ})‖ ≤ C`. -/
theorem exists_bound_gaugeE {ψ : R3 → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) :
    ∃ C, (∀ x, ‖gaugeE ψ x‖ ≤ C) ∧ (∀ x, ‖1 - gaugeE ψ x‖ ≤ C) ∧
      (∀ j x, ‖pd j (gaugeE ψ) x‖ ≤ C) ∧ ∀ j x, ‖pd j (fun y => 1 - gaugeE ψ y) x‖ ≤ C := by
  have hψd : Differentiable ℝ ψ := hψ.differentiable (by simp)
  have hb : ∀ j, ∃ C, ∀ x, ‖pdR j ψ x‖ ≤ C := fun j =>
    ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const).bounded_above_of_compact_support
      (hψc.fderiv_apply (𝕜 := ℝ) _)
  choose C2 hC2 using hb
  refine ⟨max 2 (∑ j, |C2 j|), fun _ => ?_, fun _ => ?_, fun j x => ?_, fun j x => ?_⟩
  · rw [norm_gaugeE]; exact (by norm_num : (1 : ℝ) ≤ 2).trans (le_max_left _ _)
  · refine (norm_sub_le _ _).trans ?_
    rw [norm_gaugeE, norm_one]; norm_num
  · have : ‖pd j (gaugeE ψ) x‖ = ‖pdR j ψ x‖ := by
      rw [pd_gaugeE hψd, norm_mul, norm_gaugeE, norm_neg, norm_mul, Complex.norm_I,
        Complex.norm_real]; ring
    rw [this]
    refine (hC2 j x).trans ((le_abs_self _).trans (((?_ : |C2 j| ≤ ∑ j, |C2 j|)).trans
      (le_max_right _ _)))
    exact Finset.single_le_sum (f := fun j => |C2 j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  · rw [pd_one_sub_gaugeE ψ, norm_neg]
    have : ‖pd j (gaugeE ψ) x‖ = ‖pdR j ψ x‖ := by
      rw [pd_gaugeE hψd, norm_mul, norm_gaugeE, norm_neg, norm_mul, Complex.norm_I,
        Complex.norm_real]; ring
    rw [this]
    refine (hC2 j x).trans ((le_abs_self _).trans (((?_ : |C2 j| ≤ ∑ j, |C2 j|)).trans
      (le_max_right _ _)))
    exact Finset.single_le_sum (f := fun j => |C2 j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)

/-! ## The gauge identity and invariance of the data -/

/-- **Pointwise gauge identity.** With `e = e^{-iψ}` and `A' = A + ∇ψ`:
`Q_{A'}(e u, w) = Q_A(u, e w)` pointwise, gradients by the product rule. -/
theorem magIntegrand_gauge (P : MagPot) {ψ : R3 → ℝ} (hψ : Differentiable ℝ ψ) (u : R3 → ℂ)
    (G : Fin 3 → R3 → ℂ) (w : R3 → ℂ) (Gw : Fin 3 → R3 → ℂ) (x : R3) :
    magIntegrand (P.gauge ψ) (fun y => gaugeE ψ y * u y)
        (fun j y => gaugeE ψ y * G j y + pd j (gaugeE ψ) y * u y) w Gw x =
      magIntegrand P u G (fun y => gaugeE ψ y * w y)
        (fun j y => gaugeE ψ y * Gw j y + pd j (gaugeE ψ) y * w y) x := by
  simp only [magIntegrand, MagPot.gauge, pd_gaugeE hψ, Fin.sum_univ_three, Complex.ofReal_add]
  ring

/-- The integrand is linear in the test pair. -/
theorem magIntegrand_sub_right (P : MagPot) (u : R3 → ℂ) (G : Fin 3 → R3 → ℂ) (w w' : R3 → ℂ)
    (Gw Gw' : Fin 3 → R3 → ℂ) (x : R3) :
    magIntegrand P u G (fun y => w y - w' y) (fun j y => Gw j y - Gw' j y) x =
      magIntegrand P u G w Gw x - magIntegrand P u G w' Gw' x := by
  simp only [magIntegrand, Fin.sum_univ_three]
  ring

/-- **Gauge invariance of the weak data error (MS8 G4).** If the data error of `(P₁, P₂)` is
`≤ δ`, then so is that of `(P₁, P₂')` with `P₂' = (A₂ + ∇ψ, g₀, g)`, for every real smooth `ψ`
with compact support in `B` (same `δ`, no loss). `A₂, g₀, gⱼ ∈ L³(B)` is used only to split the
form `Q₂(v₂, ·)` linearly. -/
theorem MagDataErrLe.gauge {P₁ P₂ : MagPot} {δ : ℝ} (h : MagDataErrLe P₁ P₂ δ) {ψ : R3 → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (hψs : tsupport ψ ⊆ ball (0 : R3) 1)
    (hA : ∀ j, MemLp (fun x => (P₂.A j x : ℂ)) 3 μB) (hg0 : MemLp P₂.g0 3 μB)
    (hg : ∀ j, MemLp (P₂.g j) 3 μB) : MagDataErrLe P₁ (P₂.gauge ψ) δ := by
  have hψd : Differentiable ℝ ψ := hψ.differentiable (by simp)
  have he := contDiff_gaugeE hψ
  have hm1 : ContDiff ℝ ∞ (fun y => 1 - gaugeE ψ y) := contDiff_const.sub he
  have hm1c := hasCompactSupport_one_sub_gaugeE hψc
  have hm1s := (tsupport_one_sub_gaugeE ψ).trans hψs
  obtain ⟨C, hCe, hCm, hCde, hCdm⟩ := exists_bound_gaugeE hψ hψc
  intro u₁ G₁ hu₁
  obtain ⟨v₂, G₂, hv₂, ⟨w₀, Gw₀, hw₀, hw₀e, hGw₀e⟩, hb⟩ := h u₁ G₁ hu₁
  refine ⟨fun x => gaugeE ψ x * v₂ x, fun j x => gaugeE ψ x * G₂ j x + pd j (gaugeE ψ) x * v₂ x,
    ⟨hv₂.1.mul he hCe hCde, fun w Gw hw => ?_⟩, ?_, fun w Gw hw => ?_⟩
  · simp only [magForm, magIntegrand_gauge P₂ hψd]
    exact hv₂.2 _ _ (hw.mul he hCe hCde)
  · refine ⟨_, _, hw₀.add (hv₂.1.mul_isH10B hm1 hm1c hm1s), ?_, fun j => ?_⟩
    · filter_upwards [hw₀e] with x hx
      rw [hx]; ring
    · filter_upwards [hGw₀e j] with x hx
      rw [hx, pd_one_sub_gaugeE ψ]; ring
  · have hcut := hw.mul_isH10B hm1 hm1c hm1s
    have hloc := HasWeakGradIn.mul hw.1 hm1 hCm hCdm
    have key : magForm (P₂.gauge ψ) (fun x => gaugeE ψ x * v₂ x)
        (fun j x => gaugeE ψ x * G₂ j x + pd j (gaugeE ψ) x * v₂ x) w Gw =
        magForm P₂ v₂ G₂ w Gw := by
      simp only [magForm, magIntegrand_gauge P₂ hψd]
      have e1 : ∀ x, magIntegrand P₂ v₂ G₂ (fun y => gaugeE ψ y * w y)
          (fun j y => gaugeE ψ y * Gw j y + pd j (gaugeE ψ) y * w y) x =
          magIntegrand P₂ v₂ G₂ w Gw x - magIntegrand P₂ v₂ G₂ (fun y => (1 - gaugeE ψ y) * w y)
            (fun j y => (1 - gaugeE ψ y) * Gw j y + pd j (fun y => 1 - gaugeE ψ y) y * w y) x := by
        intro x
        rw [← magIntegrand_sub_right]
        congr 1
        · funext y; ring
        · funext j y; rw [pd_one_sub_gaugeE ψ]; ring
      simp only [e1]
      rw [integral_sub (integrable_magIntegrand P₂ hA hg0 hg hv₂.1.2 hw.2 hv₂.1.1.2.1 hw.1.2.1)
        (integrable_magIntegrand P₂ hA hg0 hg hv₂.1.2 (memLp_mul_bdd hw.2 hm1.continuous hCm)
          hv₂.1.1.2.1 hloc.2.1)]
      have h0 := hv₂.2 _ _ hcut
      simp only [magForm] at h0
      rw [h0, sub_zero]
    rw [key]
    exact hb w Gw hw

/-- **Sanity:** a potential and its gauge transform have weak data error `0`. -/
theorem magDataErrLe_gauge_self (P : MagPot) {ψ : R3 → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψs : tsupport ψ ⊆ ball (0 : R3) 1)
    (hA : ∀ j, MemLp (fun x => (P.A j x : ℂ)) 3 μB) (hg0 : MemLp P.g0 3 μB)
    (hg : ∀ j, MemLp (P.g j) 3 μB) : MagDataErrLe P (P.gauge ψ) 0 :=
  (magDataErrLe_refl P).gauge hψ hψc hψs hA hg0 hg

end MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
