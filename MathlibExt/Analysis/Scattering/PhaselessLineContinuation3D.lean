/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.RellichVolumePotential3DND
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Continuation of a volume potential along a line (3D)

Rung 1 of the separation lemma (`PhaselessSeparationStatement3D`). For a source `s` that is
integrable and vanishes outside `closedBall 0 R`, the outgoing potential
`v(x) = ∫ G_k(x - y) s(y) dy` is restricted to a line `t ↦ z + t e` (`‖e‖ = 1`). Writing
`‖z + t e - y‖² = (t + a)² + b` with `a = ⟪z - y, e⟫` and `b = ‖z - y‖² - a²`, the restriction
extends to the complex function

  `lineF k s z e t = ∫ exp(i k r) / (4π r) s(y) dy`, `r = ((t + a)² + b)^{1/2}`,

which is **holomorphic on the strip `|Im t| < η`** whenever `b ≥ m > η²` for every `y` where
`s y ≠ 0` (the line keeps distance `√m` from the support).

## Main results

* `lineF_ofReal`: on real `t`, `lineF` is the potential at `z + t e`.
* `differentiableOn_lineF`: holomorphy on the strip.
* `lineF_zero_of_eventually`: if the potential vanishes at `z + t e` for every large real `t`,
  then it vanishes at `z` (identity theorem on the strip).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.PhaselessLineContinuation3D

open MeasureTheory Filter Topology Metric Set
open scoped RealInnerProductSpace
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering (R3 helmholtzGreen3D)
open MathlibExt.Analysis.Scattering.RellichVolumePotential3DND (rellich_volumePotential3D)

/-- `a = ⟪z - y, e⟫`. -/
def la (z e y : R3) : ℝ := ⟪z - y, e⟫

/-- `b = ‖z - y‖² - ⟪z - y, e⟫²`, the squared distance from `y` to the line (for `‖e‖ = 1`). -/
def lb (z e y : R3) : ℝ := ‖z - y‖ ^ 2 - ⟪z - y, e⟫ ^ 2

/-- `(t + a)² + b`. -/
def lw (z e y : R3) (t : ℂ) : ℂ := (t + (la z e y : ℂ)) ^ 2 + (lb z e y : ℂ)

/-- The complex distance `((t + a)² + b)^{1/2}`. -/
def lr (z e y : R3) (t : ℂ) : ℂ := lw z e y t ^ (1 / 2 : ℂ)

/-- The continued kernel `exp(i k r) / (4π r)`. -/
def lK (k : ℝ) (z e y : R3) (t : ℂ) : ℂ :=
  Complex.exp (Complex.I * (k : ℂ) * lr z e y t) / (4 * (Real.pi : ℂ) * lr z e y t)

/-- Its `t`-derivative. -/
def lKd (k : ℝ) (z e y : R3) (t : ℂ) : ℂ :=
  (Complex.exp (Complex.I * (k : ℂ) * lr z e y t) *
      (Complex.I * (k : ℂ) * ((1 / 2 : ℂ) * lw z e y t ^ ((1 / 2 : ℂ) - 1) *
        (2 * (t + (la z e y : ℂ))))) * (4 * (Real.pi : ℂ) * lr z e y t) -
    Complex.exp (Complex.I * (k : ℂ) * lr z e y t) *
      (4 * (Real.pi : ℂ) * ((1 / 2 : ℂ) * lw z e y t ^ ((1 / 2 : ℂ) - 1) *
        (2 * (t + (la z e y : ℂ)))))) / (4 * (Real.pi : ℂ) * lr z e y t) ^ 2

/-- The continued potential along the line. -/
def lineF (k : ℝ) (s : R3 → ℂ) (z e : R3) (t : ℂ) : ℂ := ∫ y, lK k z e y t * s y

/-! ### Real `t` -/

theorem lw_ofReal {e : R3} (he : ‖e‖ = 1) (z y : R3) (t : ℝ) :
    lw z e y t = ((‖z + t • e - y‖ ^ 2 : ℝ) : ℂ) := by
  have h : z + t • e - y = (z - y) + t • e := by abel
  rw [h, norm_add_sq_real, norm_smul, real_inner_smul_right, he, lw, la, lb]
  simp only [Real.norm_eq_abs, mul_one, sq_abs]
  push_cast
  ring

theorem lr_ofReal {e : R3} (he : ‖e‖ = 1) (z y : R3) (t : ℝ) :
    lr z e y t = ((‖z + t • e - y‖ : ℝ) : ℂ) := by
  rw [lr, lw_ofReal he, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow (sq_nonneg _), ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)]

theorem lK_ofReal (k : ℝ) {e : R3} (he : ‖e‖ = 1) (z y : R3) (t : ℝ) :
    lK k z e y t = helmholtzGreen3D k (z + t • e - y) := by
  rw [lK, lr_ofReal he, helmholtzGreen3D]
  push_cast
  ring_nf

theorem lineF_ofReal (k : ℝ) (s : R3 → ℂ) {e : R3} (he : ‖e‖ = 1) (z : R3) (t : ℝ) :
    lineF k s z e t = ∫ y, helmholtzGreen3D k (z + t • e - y) * s y := by
  rw [lineF]
  exact integral_congr_ae (Eventually.of_forall fun y => by simp only; rw [lK_ofReal k he])

/-! ### The strip -/

theorem re_lw (z e y : R3) (t : ℂ) :
    (lw z e y t).re = (t.re + la z e y) ^ 2 - t.im ^ 2 + lb z e y := by
  simp only [lw, sq, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.add_im,
    Complex.ofReal_im, add_zero]

theorem re_lw_pos {z e y : R3} {t : ℂ} {m : ℝ} (hb : m ≤ lb z e y) (ht : t.im ^ 2 < m) :
    0 < (lw z e y t).re := by
  rw [re_lw]; nlinarith [sq_nonneg (t.re + la z e y)]

theorem lw_mem_slitPlane {z e y : R3} {t : ℂ} {m : ℝ} (hb : m ≤ lb z e y) (ht : t.im ^ 2 < m) :
    lw z e y t ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.2 (Or.inl (re_lw_pos hb ht))

theorem lr_ne_zero {z e y : R3} {t : ℂ} (h : lw z e y t ∈ Complex.slitPlane) : lr z e y t ≠ 0 := by
  rw [lr, Ne, Complex.cpow_eq_zero_iff]
  exact fun h' => Complex.slitPlane_ne_zero h h'.1

theorem hasDerivAt_lK (k : ℝ) {z e y : R3} {t : ℂ} (h : lw z e y t ∈ Complex.slitPlane) :
    HasDerivAt (lK k z e y) (lKd k z e y t) t := by
  have hw : HasDerivAt (lw z e y) (2 * (t + (la z e y : ℂ))) t := by
    have h1 := (((hasDerivAt_id t).add_const (la z e y : ℂ)).pow 2).add_const (lb z e y : ℂ)
    refine h1.congr_deriv ?_
    simp
  have hr : HasDerivAt (lr z e y)
      ((1 / 2 : ℂ) * lw z e y t ^ ((1 / 2 : ℂ) - 1) * (2 * (t + (la z e y : ℂ)))) t :=
    hw.cpow_const h
  have hE := (hr.const_mul (Complex.I * (k : ℂ))).cexp
  have hD := hr.const_mul (4 * (Real.pi : ℂ))
  have hne : 4 * (Real.pi : ℂ) * lr z e y t ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.2 Real.pi_ne_zero))
      (lr_ne_zero h)
  exact hE.div hD hne

theorem continuous_la (z e : R3) : Continuous fun p : ℂ × R3 => ((la z e p.2 : ℝ) : ℂ) := by
  unfold la; fun_prop

theorem continuous_lb (z e : R3) : Continuous fun y : R3 => lb z e y := by
  unfold lb; fun_prop

theorem continuous_lw (z e : R3) : Continuous fun p : ℂ × R3 => lw z e p.2 p.1 := by
  have h2 : Continuous fun p : ℂ × R3 => ((lb z e p.2 : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp ((continuous_lb z e).comp continuous_snd)
  unfold lw
  exact ((continuous_fst.add (continuous_la z e)).pow 2).add h2

theorem continuousAt_lK_lKd (k : ℝ) (z e : R3) {p : ℂ × R3}
    (hp : lw z e p.2 p.1 ∈ Complex.slitPlane) :
    ContinuousAt (fun q : ℂ × R3 => lK k z e q.2 q.1) p ∧
      ContinuousAt (fun q : ℂ × R3 => lKd k z e q.2 q.1) p := by
  have hr : ContinuousAt (fun q : ℂ × R3 => lr z e q.2 q.1) p :=
    ContinuousAt.comp (g := fun w : ℂ => w ^ (1 / 2 : ℂ)) (f := fun q : ℂ × R3 => lw z e q.2 q.1)
      (x := p) (continuousAt_cpow_const hp) (continuous_lw z e).continuousAt
  have hr' : ContinuousAt (fun q : ℂ × R3 => lw z e q.2 q.1 ^ ((1 / 2 : ℂ) - 1)) p :=
    ContinuousAt.comp (g := fun w : ℂ => w ^ ((1 / 2 : ℂ) - 1))
      (f := fun q : ℂ × R3 => lw z e q.2 q.1) (x := p) (continuousAt_cpow_const hp)
      (continuous_lw z e).continuousAt
  have hla := (continuous_la z e).continuousAt (x := p)
  have hne : 4 * (Real.pi : ℂ) * lr z e p.2 p.1 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.2 Real.pi_ne_zero))
      (lr_ne_zero hp)
  have hE : ContinuousAt (fun q : ℂ × R3 =>
      Complex.exp (Complex.I * (k : ℂ) * lr z e q.2 q.1)) p :=
    Complex.continuous_exp.continuousAt.comp (continuousAt_const.mul hr)
  have hD : ContinuousAt (fun q : ℂ × R3 => 4 * (Real.pi : ℂ) * lr z e q.2 q.1) p :=
    continuousAt_const.mul hr
  refine ⟨hE.div hD hne, ?_⟩
  have hd' : ContinuousAt (fun q : ℂ × R3 => (1 / 2 : ℂ) * lw z e q.2 q.1 ^ ((1 / 2 : ℂ) - 1) *
      (2 * (q.1 + (la z e q.2 : ℂ)))) p :=
    (continuousAt_const.mul hr').mul (continuousAt_const.mul (continuousAt_fst.add hla))
  exact (((hE.mul (continuousAt_const.mul hd')).mul hD).sub
    (hE.mul (continuousAt_const.mul hd'))).div (hD.pow 2) (pow_ne_zero 2 hne)

theorem measurable_lK (k : ℝ) (z e : R3) (t : ℂ) : Measurable fun y : R3 => lK k z e y t := by
  unfold lK lr lw la lb; fun_prop

theorem measurable_lKd (k : ℝ) (z e : R3) (t : ℂ) : Measurable fun y : R3 => lKd k z e y t := by
  unfold lKd lr lw la lb; fun_prop

/-- **Holomorphy on the strip.** If every `y` with `s y ≠ 0` has `‖y‖ ≤ R` and `m ≤ lb z e y`,
and `η² < m`, then `lineF k s z e` is holomorphic on `|Im t| < η`. -/
theorem differentiableOn_lineF (k : ℝ) {s : R3 → ℂ} (hs : Integrable s) {z e : R3}
    {R m η : ℝ} (hηm : η ^ 2 < m)
    (hsupp : ∀ y : R3, s y ≠ 0 → ‖y‖ ≤ R ∧ m ≤ lb z e y) :
    DifferentiableOn ℂ (lineF k s z e) {t : ℂ | |t.im| < η} := by
  intro t₀ ht₀
  simp only [mem_ofPred_eq] at ht₀
  set ρ : ℝ := (η - |t₀.im|) / 2 with hρ
  have hρpos : 0 < ρ := by rw [hρ]; linarith
  set T : Set R3 := closedBall (0 : R3) R ∩ {y | m ≤ lb z e y}
  set S : Set (ℂ × R3) := closedBall t₀ ρ ×ˢ T
  have hScpt : IsCompact S :=
    (isCompact_closedBall t₀ ρ).prod
      ((isCompact_closedBall (0 : R3) R).inter_right (isClosed_le continuous_const
        (continuous_lb z e)))
  have him : ∀ t ∈ closedBall t₀ ρ, t.im ^ 2 < m := fun t ht => by
    have h1 : |t.im - t₀.im| ≤ ρ := by
      rw [mem_closedBall, dist_eq_norm] at ht
      have := Complex.abs_im_le_norm (t - t₀)
      rw [Complex.sub_im] at this
      linarith
    have h2 : |t.im| < η := by
      have := abs_sub_abs_le_abs_sub t.im t₀.im
      linarith
    have h3 : t.im ^ 2 < η ^ 2 := by
      rw [← sq_abs t.im]
      exact pow_lt_pow_left₀ h2 (abs_nonneg _) two_ne_zero
    linarith
  have hslit : ∀ p ∈ S, lw z e p.2 p.1 ∈ Complex.slitPlane := fun p hp =>
    lw_mem_slitPlane hp.2.2 (him p.1 hp.1)
  obtain ⟨C₀, hC₀⟩ := hScpt.exists_bound_of_continuousOn (f := fun q : ℂ × R3 => lK k z e q.2 q.1)
    fun p hp => ((continuousAt_lK_lKd k z e (hslit p hp)).1).continuousWithinAt
  obtain ⟨C₁, hC₁⟩ := hScpt.exists_bound_of_continuousOn
    (f := fun q : ℂ × R3 => lKd k z e q.2 q.1)
    fun p hp => ((continuousAt_lK_lKd k z e (hslit p hp)).2).continuousWithinAt
  have hmemS : ∀ t ∈ closedBall t₀ ρ, ∀ y, s y ≠ 0 → ((t, y) : ℂ × R3) ∈ S := fun t ht y hy =>
    ⟨ht, by rw [mem_closedBall, dist_zero_right]; exact (hsupp y hy).1, (hsupp y hy).2⟩
  have hball : ball t₀ ρ ⊆ closedBall t₀ ρ := ball_subset_closedBall
  set F : ℂ → R3 → ℂ := fun t y => lK k z e y t * s y
  set F' : ℂ → R3 → ℂ := fun t y => lKd k z e y t * s y
  have hmeas : ∀ t, AEStronglyMeasurable (F t) volume := fun t =>
    (measurable_lK k z e t).aestronglyMeasurable.mul hs.aestronglyMeasurable
  have hF'meas : AEStronglyMeasurable (F' t₀) volume :=
    (measurable_lKd k z e t₀).aestronglyMeasurable.mul hs.aestronglyMeasurable
  have hFint : Integrable (F t₀) volume := by
    refine (hs.norm.const_mul C₀).mono' (hmeas t₀) (Eventually.of_forall fun y => ?_)
    by_cases hy : s y = 0
    · simp [F, hy]
    · simp only [F, norm_mul]
      have h := hC₀ (t₀, y) (hmemS t₀ (mem_closedBall_self hρpos.le) y hy)
      exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
  have hbound : ∀ᵐ y ∂(volume : Measure R3), ∀ t ∈ ball t₀ ρ, ‖F' t y‖ ≤ C₁ * ‖s y‖ := by
    refine Eventually.of_forall fun y t ht => ?_
    by_cases hy : s y = 0
    · simp [F', hy]
    · simp only [F', norm_mul]
      have h := hC₁ (t, y) (hmemS t (hball ht) y hy)
      exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
  have hderiv : ∀ᵐ y ∂(volume : Measure R3), ∀ t ∈ ball t₀ ρ,
      HasDerivAt (fun w => F w y) (F' t y) t := by
    refine Eventually.of_forall fun y t ht => ?_
    by_cases hy : s y = 0
    · simp only [F, F', hy, mul_zero]; exact hasDerivAt_const _ _
    · exact (hasDerivAt_lK k (hslit _ (hmemS t (hball ht) y hy))).mul_const (s y)
  have := hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds t₀ hρpos)
    (Eventually.of_forall hmeas) hFint hF'meas hbound (hs.norm.const_mul C₁) hderiv
  exact this.2.differentiableAt.differentiableWithinAt

theorem convex_strip (η : ℝ) : Convex ℝ {t : ℂ | |t.im| < η} := by
  intro x hx y hy a b ha hb hab
  simp only [mem_ofPred_eq, Complex.add_im, Complex.smul_im, smul_eq_mul] at hx hy ⊢
  calc |a * x.im + b * y.im| ≤ |a * x.im| + |b * y.im| := abs_add_le _ _
    _ = a * |x.im| + b * |y.im| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ < η := by
      rcases eq_or_lt_of_le ha with h | h
      · subst h; simp at hab; subst hab; simpa using hy
      · have h1 := mul_lt_mul_of_pos_left hx h
        have h2 := mul_le_mul_of_nonneg_left hy.le hb
        have h3 : a * η + b * η = η := by rw [← add_mul, hab, one_mul]
        linarith

/-- **Identity theorem on the strip.** If `lineF` is holomorphic on `|Im t| < η` (`η > 0`) and
vanishes at every large real `t`, it vanishes at `0`. -/
theorem lineF_zero_eq_zero {f : ℂ → ℂ} {η : ℝ} (hη : 0 < η)
    (hf : DifferentiableOn ℂ f {t : ℂ | |t.im| < η}) {T : ℝ}
    (hT : ∀ t : ℝ, T ≤ t → f t = 0) : f 0 = 0 := by
  set U : Set ℂ := {t : ℂ | |t.im| < η}
  have hUo : IsOpen U :=
    isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  have han : AnalyticOnNhd ℂ f U := hf.analyticOnNhd hUo
  have hTU : (T : ℂ) ∈ U := by simp [U, hη]
  have hseq : Tendsto (fun n : ℕ => ((T + 1 / (n + 1) : ℝ) : ℂ)) atTop (𝓝[≠] (T : ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun n => ?_⟩
    · have h1 := tendsto_one_div_add_atTop_nhds_zero_nat.const_add T
      rw [add_zero] at h1
      exact (Complex.continuous_ofReal.tendsto T).comp h1
    · simp only [mem_compl_iff, mem_singleton_iff, Complex.ofReal_inj]
      have : (0 : ℝ) < 1 / (n + 1) := by positivity
      linarith
  have hfreq : ∃ᶠ w in 𝓝[≠] (T : ℂ), f w = 0 :=
    hseq.frequently (Eventually.of_forall fun n => hT _ (by
      have : (0 : ℝ) < 1 / (n + 1) := by positivity
      linarith)).frequently
  exact han.eqOn_zero_of_preconnected_of_frequently_eq_zero (convex_strip η).isPreconnected hTU
    hfreq (by simp [U, hη])

/-! ### Geometry: a line avoiding two balls -/

/-- Two vectors of `ℝ³` have a common unit normal. -/
theorem exists_unit_perp (u v : R3) : ∃ e : R3, ‖e‖ = 1 ∧ ⟪u, e⟫ = 0 ∧ ⟪v, e⟫ = 0 := by
  set W : Submodule ℝ R3 := Submodule.span ℝ (Set.range ![u, v])
  have hW : Module.finrank ℝ W ≤ 2 := by
    exact (finrank_range_le_card (R := ℝ) (b := ![u, v])).trans (by simp)
  have hsum := Submodule.finrank_add_finrank_orthogonal W
  rw [finrank_euclideanSpace_fin] at hsum
  have hne : Wᗮ ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hsum
    omega
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hu : ⟪u, w⟫ = 0 := (Submodule.mem_orthogonal W w).1 hw u
    (Submodule.subset_span ⟨0, by simp⟩)
  have hv : ⟪v, w⟫ = 0 := (Submodule.mem_orthogonal W w).1 hw v
    (Submodule.subset_span ⟨1, by simp⟩)
  refine ⟨‖w‖⁻¹ • w, ?_, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hw0)]
  · rw [real_inner_smul_right, hu, mul_zero]
  · rw [real_inner_smul_right, hv, mul_zero]

theorem norm_sub_inner_smul_sq {e : R3} (he : ‖e‖ = 1) (u : R3) :
    ‖u - ⟪u, e⟫ • e‖ ^ 2 = ‖u‖ ^ 2 - ⟪u, e⟫ ^ 2 := by
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, he, Real.norm_eq_abs]
  rw [mul_one, sq_abs]
  ring

/-- A point `y` of `closedBall c r` is at distance at least `‖z - c‖ - r` from the line
`z + ℝ e` when `e ⊥ z - c`. -/
theorem sq_le_lb {e : R3} (he : ‖e‖ = 1) {z c y : R3} {r : ℝ} (hzc : ⟪z - c, e⟫ = 0)
    (hy : ‖y - c‖ ≤ r) (hr : r ≤ ‖z - c‖) : (‖z - c‖ - r) ^ 2 ≤ lb z e y := by
  have hP : (z - y) - ⟪z - y, e⟫ • e = (z - c) - ((y - c) - ⟪y - c, e⟫ • e) := by
    have : ⟪z - y, e⟫ = ⟪z - c, e⟫ - ⟪y - c, e⟫ := by
      rw [← inner_sub_left]; congr 1; abel
    rw [this, hzc, zero_sub, neg_smul]
    abel
  have hlb : lb z e y = ‖(z - y) - ⟪z - y, e⟫ • e‖ ^ 2 := by
    rw [norm_sub_inner_smul_sq he, lb]
  have hQ : ‖(y - c) - ⟪y - c, e⟫ • e‖ ≤ r := by
    have h1 : ‖(y - c) - ⟪y - c, e⟫ • e‖ ^ 2 ≤ ‖y - c‖ ^ 2 := by
      rw [norm_sub_inner_smul_sq he]; nlinarith [sq_nonneg ⟪y - c, e⟫]
    have h2 : ‖(y - c) - ⟪y - c, e⟫ • e‖ ≤ ‖y - c‖ :=
      (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h1
    linarith
  rw [hlb, hP]
  have h0 : 0 ≤ ‖z - c‖ - r := by linarith
  have h3 : ‖z - c‖ - r ≤ ‖(z - c) - ((y - c) - ⟪y - c, e⟫ • e)‖ := by
    have := norm_sub_norm_le (z - c) ((y - c) - ⟪y - c, e⟫ • e)
    linarith
  exact pow_le_pow_left₀ h0 h3 2

/-! ### The potential vanishes off the two balls -/

/-- **Line continuation.** A source `s ∈ L¹ ∩ L²` with `s y ≠ 0` only in
`closedBall c₁ r₁ ∪ closedBall c₂ r₂`, whose far field vanishes on the unit sphere at `k > 0`,
has potential `0` at every point outside both balls. -/
theorem potential_eq_zero_off_balls {k : ℝ} (hk : 0 < k) {s : R3 → ℂ} (hs : Integrable s)
    (hs2 : MemLp s 2) {c₁ c₂ : R3} {r₁ r₂ : ℝ}
    (hsupp : ∀ y : R3, s y ≠ 0 → ‖y - c₁‖ ≤ r₁ ∨ ‖y - c₂‖ ≤ r₂)
    (hff : ∀ ω : R3, ‖ω‖ = 1 → ∫ y, Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ))) * s y = 0)
    {z : R3} (hz₁ : r₁ < ‖z - c₁‖) (hz₂ : r₂ < ‖z - c₂‖) :
    ∫ y, helmholtzGreen3D k (z - y) * s y = 0 := by
  set R : ℝ := max (max (‖c₁‖ + r₁) (‖c₂‖ + r₂)) 0
  have hR : 0 ≤ R := le_max_right _ _
  have hsR : ∀ y : R3, s y ≠ 0 → ‖y‖ ≤ R := fun y hy => by
    rcases hsupp y hy with h | h
    · have := norm_le_insert' y c₁
      have h' : ‖y‖ ≤ ‖c₁‖ + r₁ := by
        have := norm_sub_norm_le y c₁; linarith
      exact h'.trans ((le_max_left _ _).trans (le_max_left _ _))
    · have h' : ‖y‖ ≤ ‖c₂‖ + r₂ := by
        have := norm_sub_norm_le y c₂; linarith
      exact h'.trans ((le_max_right _ _).trans (le_max_left _ _))
  have hsupp0 : ∀ y : R3, R < ‖y‖ → s y = 0 := fun y hy => by
    by_contra h; exact absurd (hsR y h) (not_le.2 hy)
  obtain ⟨e, he, he₁, he₂⟩ := exists_unit_perp (z - c₁) (z - c₂)
  set d : ℝ := min (‖z - c₁‖ - r₁) (‖z - c₂‖ - r₂)
  have hd : 0 < d := lt_min (by linarith) (by linarith)
  set m : ℝ := d ^ 2
  set η : ℝ := d / 2
  have hη : 0 < η := by positivity
  have hηm : η ^ 2 < m := by
    simp only [η, m]; nlinarith
  have hsupp' : ∀ y : R3, s y ≠ 0 → ‖y‖ ≤ R ∧ m ≤ lb z e y := fun y hy => by
    refine ⟨hsR y hy, ?_⟩
    rcases hsupp y hy with h | h
    · have h1 := sq_le_lb he he₁ h hz₁.le
      have h2 : d ≤ ‖z - c₁‖ - r₁ := min_le_left _ _
      have h3 : d ^ 2 ≤ (‖z - c₁‖ - r₁) ^ 2 := pow_le_pow_left₀ hd.le h2 2
      linarith
    · have h1 := sq_le_lb he he₂ h hz₂.le
      have h2 : d ≤ ‖z - c₂‖ - r₂ := min_le_right _ _
      have h3 : d ^ 2 ≤ (‖z - c₂‖ - r₂) ^ 2 := pow_le_pow_left₀ hd.le h2 2
      linarith
  have hdiff := differentiableOn_lineF k hs hηm hsupp'
  have h0 := lineF_zero_eq_zero hη hdiff (T := R + ‖z‖ + 1) fun t ht => by
    rw [lineF_ofReal k s he z t]
    have hx : R < ‖z + t • e‖ := by
      have h1 : ‖t • e‖ = t := by
        rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_nonneg (by linarith [norm_nonneg z])]
      have h2 := norm_sub_norm_le (t • e) (-z)
      rw [sub_neg_eq_add, norm_neg, add_comm] at h2
      linarith
    have h := rellich_volumePotential3D hk hs hs2 hR hsupp0 hff hx
    simpa only [add_sub_right_comm] using h
  have h00 := lineF_ofReal k s he z 0
  rw [Complex.ofReal_zero] at h00
  rw [h00] at h0
  simpa using h0

end MathlibExt.Analysis.Scattering.PhaselessLineContinuation3D
