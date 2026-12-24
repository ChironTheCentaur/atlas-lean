/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.EvenOrder
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.KernelSum
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The Per-Block Cost of `sec:two` (Qiu, piece 2d-6f)

Z. Qiu, *Universal rotational invariance of three-dimensional spin models* (arXiv:2612.26587),
`angle.tex`, Section `sec:two`: "For indices `i,j,p,q ∈ ℤ²` integrate over `v` the expression
`𝓑(D(B_{-,i+p})^T W⁻_i, K_{p,q} D(B_{+,j+q}) W⁺_j)` [...] Sum over all four indices. [...] On
`|Im z| < Y₀ - 1`, summing absolute values and integrating over `v` costs at most
`C h^{-4} J^{o(1)} e^{-c(log R - Y)²}` per block. This gives local normal convergence."

This file proves that sentence from the four-index sum (piece 2d-6c) and the kernel bound in the
shape of eq. `(kbound)`, and so discharges the cost field of `EvenOrder.DyadicChart`.
* `differentiableOn_setIntegral_of_bound`: a parameter integral `z ↦ ∫_{[a,b]} f(z, v) dv` of
  functions holomorphic in `z` on an open `U`, continuous in `v`, bounded by a constant, is
  holomorphic on `U` (Cauchy estimate for `∂_z f` + dominated differentiation).
* `blockFn`: the block `G(z) = ∫_{R/4}^{3R} ∑_{i,j,p,q} 𝓑(a_{ip}(z), K_{p⊕q}(z,v) b_{jq}(z)) dv`.
* `blockFn_holo`, `norm_blockFn_le` (headline): if `‖a_{ip}(z)‖ ≤ A wN(i)^{-r} wN(i+p)^s`,
  `‖b_{jq}(z)‖ ≤ B wN(j)^{-r} wN(j+q)^s` (the growth of `D(B_{±,m})` and the decay of `W^±`),
  `‖K_n(z,v)‖ ≤ C₄ (1+∑|n_i|)^{-l} R⁻¹ e^{-c(log R - |Im z|)²}` (eq. `(kbound)`, the shape of
  `KernelDerivative.kbound_qiu`), `0 ≤ s`, `r > s + 2`, `l > 2s + 4`, then `G` is holomorphic and
  `‖G(z)‖ ≤ (11/4) A B C₄ S e^{-c(log R - |Im z|)²}` with `S` the constant of `fourSum_le`. The
  length `11R/4` of the `v`-range cancels the `R⁻¹` of the kernel.
* `dyadicChart_of_blocks`: blocks at every dyadic scale `R = 2^j` with `A_j B_j ≤ K₀ h_j^{-4}`
  (`h_j` from eq. `(heven)`) form a `DyadicChart` with `K_b = (11/4) K₀ C₄ S`.
* `eq_two_of_blocks`: `EvenOrder.eq_two` with the cost field discharged: eq. `(two)` from block
  data at every frame, height and scale, plus the real-axis identity (hypothesis `hreal`).
* `BlockHypW`, `BlockHypW.blockFn_holo`, `BlockHypW.norm_blockFn_le`, `dyadicChart_of_blocksW`,
  `eq_two_of_blocksW`: the same with `s = 0` and edge bounds `A w(i)`, `B w(j)` for any summable
  weight `w ≥ 0` (constant `sumConstW w l = (∑ w)² ∑ wJ^{-l}`, from
  `KernelSum.fourSum_le_of_weights`). This is the form eq. `(cost)` takes with the offset Fourier
  weight `fourierWeight` of 2d-5D.

Following Qiu's proof (credit: Z. Qiu).
-/

@[expose] public section

namespace StatMech.Ising.Scaling.BlockCost

open Complex Set Filter Topology MeasureTheory Metric
open StatMech.Ising.Scaling.KernelSum StatMech.Ising.Scaling.EvenOrder
open StatMech.Ising.Scaling.DyadicGaussianSum StatMech.Ising.Scaling.SlabCost

/-! ### A holomorphic parameter integral -/

section ParamIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **Holomorphic parameter integrals**: if `f(·, v)` is holomorphic on the open set `U` for every
`v ∈ [a, b]`, `f(z, ·)` is continuous on `[a, b]` for every `z ∈ U`, and `‖f‖ ≤ M` on
`U × [a, b]`, then `z ↦ ∫_{[a,b]} f(z, v) dv` is holomorphic on `U`. -/
theorem differentiableOn_setIntegral_of_bound {U : Set ℂ} (hU : IsOpen U) {a b : ℝ}
    {f : ℂ → ℝ → E} {M : ℝ} (hcont : ∀ z ∈ U, ContinuousOn (f z) (Icc a b))
    (hd : ∀ v ∈ Icc a b, DifferentiableOn ℂ (fun z => f z v) U)
    (hb : ∀ v ∈ Icc a b, ∀ z ∈ U, ‖f z v‖ ≤ M) :
    DifferentiableOn ℂ (fun z => ∫ v in Icc a b, f z v) U := by
  intro x₀ hx₀
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  have hε2 : 0 < ε / 2 := by positivity
  have hε4 : 0 < ε / 4 := by positivity
  set μ : Measure ℝ := volume.restrict (Icc a b)
  -- the Cauchy bound for `∂_z f` on `ball x₀ (ε/2)`
  have hderiv : ∀ v ∈ Icc a b, ∀ x ∈ ball x₀ (ε / 2),
      ‖deriv (fun z => f z v) x‖ ≤ M / (ε / 4) := by
    intro v hv x hx
    have hsub : closedBall x (ε / 4) ⊆ U := by
      intro w hw
      apply hball
      rw [mem_ball] at hx ⊢
      rw [mem_closedBall] at hw
      calc dist w x₀ ≤ dist w x + dist x x₀ := dist_triangle _ _ _
        _ < ε := by linarith
    have hdc : DiffContOnCl ℂ (fun z => f z v) (ball x (ε / 4)) := by
      apply DifferentiableOn.diffContOnCl
      rw [closure_ball x hε4.ne']
      exact (hd v hv).mono hsub
    exact norm_deriv_le_of_forall_mem_sphere_norm_le hε4 hdc
      (fun w hw => hb v hv w (hsub (sphere_subset_closedBall hw)))
  have hdiffAt : ∀ v ∈ Icc a b, ∀ x ∈ ball x₀ ε,
      HasDerivAt (fun z => f z v) (deriv (fun z => f z v) x) x := fun v hv x hx =>
    ((hd v hv x (hball hx)).differentiableAt (hU.mem_nhds (hball hx))).hasDerivAt
  have hmeas : ∀ z ∈ U, AEStronglyMeasurable (f z) μ := fun z hz =>
    (hcont z hz).aestronglyMeasurable measurableSet_Icc
  have hint : Integrable (f x₀) μ :=
    Integrable.mono' (integrable_const M) (hmeas x₀ hx₀)
      ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun v hv => hb v hv x₀ hx₀))
  -- measurability of `∂_z f(x₀, ·)` from difference quotients
  set t : ℕ → ℂ := fun n => ((ε / 2 * (1 / ((n : ℝ) + 1)) : ℝ) : ℂ)
  have ht0 : ∀ n, t n ≠ 0 := fun n => by
    simp only [t, ne_eq, ofReal_eq_zero]; positivity
  have htball : ∀ n, x₀ + t n ∈ ball x₀ ε := fun n => by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
    simp only [t, norm_real, Real.norm_eq_abs]
    rw [abs_of_pos (by positivity)]
    have : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]
    nlinarith
  have htlim : Tendsto t atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall ht0⟩
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (ε / 2)
    rw [mul_zero] at h
    exact (continuous_ofReal.tendsto 0).comp h |>.trans (by simp)
  have hF'meas : AEStronglyMeasurable (fun v => deriv (fun z => f z v) x₀) μ := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun n v => (t n)⁻¹ • (f (x₀ + t n) v - f x₀ v)) (fun n => ?_) ?_
    · exact ((hmeas _ (hball (htball n))).sub (hmeas x₀ hx₀)).const_smul _
    · refine (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun v hv => ?_)
      exact (hasDerivAt_iff_tendsto_slope_zero.mp (hdiffAt v hv x₀ (mem_ball_self hε))).comp htlim
  have hsmall : ball x₀ (ε / 2) ⊆ ball x₀ ε := ball_subset_ball (by linarith)
  obtain ⟨-, h⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun z v => f z v) (F' := fun z v => deriv (fun w => f w v) z) (x₀ := x₀)
    (bound := fun _ => M / (ε / 4)) (ball_mem_nhds x₀ hε2)
    (Eventually.mono (ball_mem_nhds x₀ hε) fun z hz => hmeas z (hball hz)) hint hF'meas
    ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun v hv x hx =>
      hderiv v hv x hx))
    (integrable_const _)
    ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun v hv x hx =>
      hdiffAt v hv x (hsmall hx)))
  exact h.differentiableAt.differentiableWithinAt

end ParamIntegral

/-! ### The block of one dyadic scale -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The four-index summand `𝓑(a_{ip}(z), K_{p⊕q}(z,v) b_{jq}(z))` at `x = ((i,j),(p,q))`. -/
noncomputable def term (B : E →L[ℂ] E →L[ℂ] ℂ) (a b : (Fin 2 → ℤ) → (Fin 2 → ℤ) → ℂ → E)
    (K : (Fin 4 → ℤ) → ℂ → ℝ → E →L[ℂ] E) (x : Idx) (z : ℂ) (v : ℝ) : ℂ :=
  B (a x.1.1 x.2.1 z) (K (Fin.append x.2.1 x.2.2) z v (b x.1.2 x.2.2 z))

/-- **The block** of scale `R`: `G(z) = ∫_{R/4}^{3R} ∑_{i,j,p,q} 𝓑(a_{ip}, K_{p⊕q} b_{jq}) dv`. -/
noncomputable def blockFn (B : E →L[ℂ] E →L[ℂ] ℂ) (a b : (Fin 2 → ℤ) → (Fin 2 → ℤ) → ℂ → E)
    (K : (Fin 4 → ℤ) → ℂ → ℝ → E →L[ℂ] E) (R : ℝ) (z : ℂ) : ℂ :=
  ∫ v in Icc (R / 4) (3 * R), ∑' x : Idx, term B a b K x z v

/-- The constant of `fourSum_le`: `(∑ wN^{-(r-s)})² ∑ wJ^{-(l-2s)}`. -/
noncomputable def sumConst (r s : ℝ) (l : ℕ) : ℝ :=
  (∑' m : Fin 2 → ℤ, wN m ^ (-(r - s))) ^ 2 *
    ∑' x : (Fin 2 → ℤ) × (Fin 2 → ℤ), wJ x.1 x.2 ^ (-((l : ℝ) - 2 * s))

theorem norm_term_le {B : E →L[ℂ] E →L[ℂ] ℂ} (hB : ‖B‖ ≤ 1)
    (a b : (Fin 2 → ℤ) → (Fin 2 → ℤ) → ℂ → E) (K : (Fin 4 → ℤ) → ℂ → ℝ → E →L[ℂ] E)
    (x : Idx) (z : ℂ) (v : ℝ) :
    ‖term B a b K x z v‖ ≤
      ‖a x.1.1 x.2.1 z‖ * ‖K (Fin.append x.2.1 x.2.2) z v‖ * ‖b x.1.2 x.2.2 z‖ := by
  unfold term
  calc ‖B (a x.1.1 x.2.1 z) (K (Fin.append x.2.1 x.2.2) z v (b x.1.2 x.2.2 z))‖
      ≤ ‖B‖ * ‖a x.1.1 x.2.1 z‖ * ‖K (Fin.append x.2.1 x.2.2) z v (b x.1.2 x.2.2 z)‖ :=
        B.le_opNorm₂ _ _
    _ ≤ 1 * ‖a x.1.1 x.2.1 z‖ * (‖K (Fin.append x.2.1 x.2.2) z v‖ * ‖b x.1.2 x.2.2 z‖) := by
        gcongr
        exact (K _ z v).le_opNorm _
    _ = _ := by ring

/-- The hypotheses of the block cost, at one dyadic scale `R` (Qiu `sec:two`). -/
structure BlockHyp (U : Set ℂ) (B : E →L[ℂ] E →L[ℂ] ℂ)
    (a b : (Fin 2 → ℤ) → (Fin 2 → ℤ) → ℂ → E) (K : (Fin 4 → ℤ) → ℂ → ℝ → E →L[ℂ] E)
    (R c A Bc C₄ r s : ℝ) (l : ℕ) : Prop where
  hB : ‖B‖ ≤ 1
  hR : 0 < R
  hA : 0 ≤ A
  hBc : 0 ≤ Bc
  hC : 0 ≤ C₄
  hc : 0 ≤ c
  hs : 0 ≤ s
  hr : s + 2 < r
  hl : 2 * s + 4 < l
  /-- `a_{ip} = D(B_{-,i+p})^T W⁻_i`, holomorphic in the angle. -/
  ha : ∀ i p, DifferentiableOn ℂ (a i p) U
  /-- `b_{jq} = D(B_{+,j+q}) W⁺_j`, holomorphic in the angle. -/
  hb : ∀ j q, DifferentiableOn ℂ (b j q) U
  hKz : ∀ n, ∀ v ∈ Icc (R / 4) (3 * R), DifferentiableOn ℂ (fun z => K n z v) U
  hKv : ∀ n, ∀ z ∈ U, ContinuousOn (K n z) (Icc (R / 4) (3 * R))
  norm_a : ∀ i p, ∀ z ∈ U, ‖a i p z‖ ≤ A * wN i ^ (-r) * wN (i + p) ^ s
  norm_b : ∀ j q, ∀ z ∈ U, ‖b j q z‖ ≤ Bc * wN j ^ (-r) * wN (j + q) ^ s
  /-- Eq. `(kbound)` on the `v`-range, in the shape of `kbound_qiu`. -/
  norm_K : ∀ n, ∀ z ∈ U, ∀ v ∈ Icc (R / 4) (3 * R), ‖K n z v‖ ≤
    C₄ / (1 + ∑ i, |(n i : ℝ)|) ^ l * (R⁻¹ * Real.exp (-c * (Real.log R - |z.im|) ^ 2))

namespace BlockHyp

variable {U : Set ℂ} {B : E →L[ℂ] E →L[ℂ] ℂ} {a b : (Fin 2 → ℤ) → (Fin 2 → ℤ) → ℂ → E}
  {K : (Fin 4 → ℤ) → ℂ → ℝ → E →L[ℂ] E} {R c A Bc C₄ r s : ℝ} {l : ℕ}

/-- The pointwise four-index bound: `∑ ‖term‖ ≤ A B C₄ S R⁻¹ e^{-c(log R - |Im z|)²}`. -/
theorem summable_and_le (H : BlockHyp U B a b K R c A Bc C₄ r s l) {z : ℂ} (hz : z ∈ U)
    {v : ℝ} (hv : v ∈ Icc (R / 4) (3 * R)) :
    Summable (fun x : Idx => ‖term B a b K x z v‖) ∧
      ∑' x : Idx, ‖term B a b K x z v‖ ≤ A * Bc *
        (C₄ * (R⁻¹ * Real.exp (-c * (Real.log R - |z.im|) ^ 2))) * sumConst r s l := by
  have hg : 0 ≤ R⁻¹ * Real.exp (-c * (Real.log R - |z.im|) ^ 2) :=
    mul_nonneg (inv_nonneg.mpr H.hR.le) (Real.exp_pos _).le
  obtain ⟨h1, h2⟩ := fourSum_le_of_kbound (X := fun i p => ‖a i p z‖)
    (Y := fun j q => ‖b j q z‖) (K₄ := fun n => K n z v)
    (C₄ := C₄ * (R⁻¹ * Real.exp (-c * (Real.log R - |z.im|) ^ 2))) H.hA H.hBc
    (mul_nonneg H.hC hg) H.hs H.hr H.hl
    (fun i p => by rw [abs_norm]; exact H.norm_a i p z hz)
    (fun j q => by rw [abs_norm]; exact H.norm_b j q z hz)
    (fun n => (H.norm_K n z hz v hv).trans_eq (by ring))
  have hle : ∀ x : Idx, ‖term B a b K x z v‖ ≤
      |‖a x.1.1 x.2.1 z‖ * ‖K (Fin.append x.2.1 x.2.2) z v‖ * ‖b x.1.2 x.2.2 z‖| := fun x =>
    (norm_term_le H.hB a b K x z v).trans (le_abs_self _)
  have hs : Summable (fun x : Idx => ‖term B a b K x z v‖) :=
    h1.of_nonneg_of_le (fun _ => norm_nonneg _) hle
  refine ⟨hs, (Summable.tsum_le_tsum hle hs h1).trans (h2.trans_eq ?_)⟩
  unfold sumConst; ring

/-- A majorant of the four-index summands, uniform in `z ∈ U` and `v` in the range. -/
theorem summable_majorant (H : BlockHyp U B a b K R c A Bc C₄ r s l) :
    ∃ m : Idx → ℝ, Summable m ∧ (∑' x, m x ≤ A * Bc * (C₄ * R⁻¹) * sumConst r s l) ∧
      ∀ x, ∀ z ∈ U, ∀ v ∈ Icc (R / 4) (3 * R), ‖term B a b K x z v‖ ≤ m x := by
  set X : (Fin 2 → ℤ) → (Fin 2 → ℤ) → ℝ := fun i p => A * wN i ^ (-r) * wN (i + p) ^ s
  set Y : (Fin 2 → ℤ) → (Fin 2 → ℤ) → ℝ := fun j q => Bc * wN j ^ (-r) * wN (j + q) ^ s
  set K' : (Fin 4 → ℤ) → ℝ := fun n => C₄ * R⁻¹ / (1 + ∑ i, |(n i : ℝ)|) ^ l
  have hX0 : ∀ i p, 0 ≤ X i p := fun i p => by
    have := wN_pos i; have := wN_pos (i + p); have := H.hA; simp only [X]; positivity
  have hY0 : ∀ j q, 0 ≤ Y j q := fun j q => by
    have := wN_pos j; have := wN_pos (j + q); have := H.hBc; simp only [Y]; positivity
  have hK0 : ∀ n, 0 ≤ K' n := fun n => by
    have := H.hC; have := H.hR; simp only [K']; positivity
  obtain ⟨h1, h2⟩ := fourSum_le_of_kbound (X := X) (Y := Y) (K₄ := K') (C₄ := C₄ * R⁻¹)
    H.hA H.hBc (mul_nonneg H.hC (inv_nonneg.mpr H.hR.le)) H.hs H.hr H.hl
    (fun i p => (abs_of_nonneg (hX0 i p)).le) (fun j q => (abs_of_nonneg (hY0 j q)).le)
    (fun n => (Real.norm_of_nonneg (hK0 n)).le)
  refine ⟨_, h1, h2.trans_eq (by unfold sumConst; ring), fun x z hz v hv => ?_⟩
  refine (norm_term_le H.hB a b K x z v).trans ?_
  rw [Real.norm_of_nonneg (hK0 _), abs_of_nonneg (mul_nonneg (mul_nonneg (hX0 _ _) (hK0 _))
    (hY0 _ _))]
  have hexp : Real.exp (-c * (Real.log R - |z.im|) ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [H.hc, sq_nonneg (Real.log R - |z.im|)])
  have hKle : ‖K (Fin.append x.2.1 x.2.2) z v‖ ≤ K' (Fin.append x.2.1 x.2.2) := by
    refine (H.norm_K _ z hz v hv).trans ?_
    simp only [K']
    have hd : 0 ≤ C₄ / (1 + ∑ i, |((Fin.append x.2.1 x.2.2 : Fin 4 → ℤ) i : ℝ)|) ^ l := by
      have := H.hC; positivity
    calc C₄ / (1 + ∑ i, |((Fin.append x.2.1 x.2.2 : Fin 4 → ℤ) i : ℝ)|) ^ l *
          (R⁻¹ * Real.exp (-c * (Real.log R - |z.im|) ^ 2))
        ≤ C₄ / (1 + ∑ i, |((Fin.append x.2.1 x.2.2 : Fin 4 → ℤ) i : ℝ)|) ^ l * (R⁻¹ * 1) := by
          gcongr
          exact inv_nonneg.mpr H.hR.le
      _ = _ := by ring
  exact mul_le_mul (mul_le_mul (H.norm_a _ _ z hz) hKle (norm_nonneg _) (hX0 _ _))
    (H.norm_b _ _ z hz) (norm_nonneg _) (mul_nonneg (hX0 _ _) (hK0 _))

/-- **The block is holomorphic** on `U` (local normal convergence of the four-index sum, then the
holomorphic parameter integral over `v`). -/
theorem blockFn_holo (H : BlockHyp U B a b K R c A Bc C₄ r s l) (hU : IsOpen U) :
    DifferentiableOn ℂ (blockFn B a b K R) U := by
  obtain ⟨m, hm, hmle, hmb⟩ := H.summable_majorant
  have htz : ∀ x, ∀ v ∈ Icc (R / 4) (3 * R), DifferentiableOn ℂ (fun z => term B a b K x z v) U :=
    fun x v hv => (B.differentiable.comp_differentiableOn (H.ha _ _)).clm_apply
      ((H.hKz _ v hv).clm_apply (H.hb _ _))
  have htv : ∀ x, ∀ z ∈ U, ContinuousOn (term B a b K x z) (Icc (R / 4) (3 * R)) :=
    fun x z hz => (B (a x.1.1 x.2.1 z)).continuous.comp_continuousOn
      ((H.hKv _ z hz).clm_apply continuousOn_const)
  refine differentiableOn_setIntegral_of_bound hU (M := ∑' x, m x)
    (fun z hz => continuousOn_tsum (fun x => htv x z hz) hm (fun x v hv => hmb x z hz v hv))
    (fun v hv => differentiableOn_tsum_of_summable_norm hm (fun x => htz x v hv) hU
      (fun x z hz => hmb x z hz v hv))
    (fun v hv z hz => ?_)
  have hs : Summable (fun x => ‖term B a b K x z v‖) :=
    hm.of_nonneg_of_le (fun _ => norm_nonneg _) (fun x => hmb x z hz v hv)
  exact (norm_tsum_le_tsum_norm hs).trans
    (Summable.tsum_le_tsum (fun x => hmb x z hz v hv) hs hm)

/-- **The per-block cost** (Qiu `sec:two`): `‖G(z)‖ ≤ (11/4) A B C₄ S e^{-c(log R - |Im z|)²}`;
the `v`-range of length `11R/4` cancels the `R⁻¹` of eq. `(kbound)`. -/
theorem norm_blockFn_le (H : BlockHyp U B a b K R c A Bc C₄ r s l) {z : ℂ} (hz : z ∈ U) :
    ‖blockFn B a b K R z‖ ≤ 11 / 4 * (A * Bc * C₄ * sumConst r s l) *
      Real.exp (-c * (Real.log R - |z.im|) ^ 2) := by
  unfold blockFn
  have hR := H.hR
  have hle : ∀ v ∈ Icc (R / 4) (3 * R), ‖∑' x : Idx, term B a b K x z v‖ ≤
      A * Bc * (C₄ * (R⁻¹ * Real.exp (-c * (Real.log R - |z.im|) ^ 2))) * sumConst r s l :=
    fun v hv => (norm_tsum_le_tsum_norm (H.summable_and_le hz hv).1).trans
      (H.summable_and_le hz hv).2
  refine (norm_setIntegral_le_of_norm_le_const (by simp) hle).trans_eq ?_
  rw [Real.volume_real_Icc_of_le (by linarith)]
  field_simp
  ring

end BlockHyp

/-! ### Blocks at every dyadic scale form a `DyadicChart` -/

/-- **The cost field of `DyadicChart` from block data** (Qiu `sec:two`): blocks at every dyadic
scale `R = 2^j`, holomorphic on `|Re z| < a₀`, `|Im z| < Y₀ - 1`, with `A_j B_j ≤ K₀ h_j^{-4}`
(`h_j` from eq. `(heven)`, the `h^{-4}` growth of the slab actions), form a `DyadicChart` with
`K_b = (11/4) K₀ C₄ S`. -/
noncomputable def dyadicChart_of_blocks {a₀ μ cs c Y₀ K₀ C₄ r s Kb : ℝ} {l : ℕ}
    (Bf : ℤ → E →L[ℂ] E →L[ℂ] ℂ) (af bf : ℤ → (Fin 2 → ℤ) → (Fin 2 → ℤ) → ℂ → E)
    (Kf : ℤ → (Fin 4 → ℤ) → ℂ → ℝ → E →L[ℂ] E) (A Bc : ℤ → ℝ)
    (H : ∀ j, BlockHyp (rect a₀ (Y₀ - 1)) (Bf j) (af j) (bf j) (Kf j) ((2 : ℝ) ^ j) c (A j) (Bc j)
      C₄ r s l)
    (hAB : ∀ j, A j * Bc j ≤ K₀ * (hEven cs μ (Y₀ - 2) ((2 : ℝ) ^ j))⁻¹ ^ 4)
    (hcs : 0 < cs) (hKb : 11 / 4 * K₀ * C₄ * sumConst r s l ≤ Kb) :
    DyadicChart a₀ μ cs c Kb Y₀ where
  G := fun j => blockFn (Bf j) (af j) (bf j) (Kf j) ((2 : ℝ) ^ j)
  hG := fun j => (H j).blockFn_holo (isOpen_Ioo.reProdIm isOpen_Ioo)
  norm_G := fun j z hz => by
    refine ((H j).norm_blockFn_le hz).trans ?_
    have hS : 0 ≤ sumConst r s l := by
      unfold sumConst
      refine mul_nonneg (sq_nonneg _) (tsum_nonneg fun x => ?_)
      exact Real.rpow_nonneg (wJ_pos x.1 x.2).le _
    have hC := (H j).hC
    have he := (Real.exp_pos (-c * (Real.log ((2 : ℝ) ^ j) - |z.im|) ^ 2)).le
    calc 11 / 4 * (A j * Bc j * C₄ * sumConst r s l) *
          Real.exp (-c * (Real.log ((2 : ℝ) ^ j) - |z.im|) ^ 2)
        = 11 / 4 * (A j * Bc j) * (C₄ * sumConst r s l) *
          Real.exp (-c * (Real.log ((2 : ℝ) ^ j) - |z.im|) ^ 2) := by ring
      _ ≤ 11 / 4 * (K₀ * (hEven cs μ (Y₀ - 2) ((2 : ℝ) ^ j))⁻¹ ^ 4) * (C₄ * sumConst r s l) *
          Real.exp (-c * (Real.log ((2 : ℝ) ^ j) - |z.im|) ^ 2) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hAB j) (by norm_num)) (mul_nonneg hC hS)) he
      _ = 11 / 4 * K₀ * C₄ * sumConst r s l * (hEven cs μ (Y₀ - 2) ((2 : ℝ) ^ j))⁻¹ ^ 4 *
          Real.exp (-c * (Real.log ((2 : ℝ) ^ j) - |z.im|) ^ 2) := by ring
      _ ≤ _ := by
          have := hEven_pos (μ := μ) (Y := Y₀ - 2) hcs (zpow_pos two_pos j)
          gcongr

theorem sumConst_pos {r s : ℝ} {l : ℕ} (hr : s + 2 < r) (hl : 2 * s + 4 < l) :
    0 < sumConst r s l := by
  have h1 : 0 < ∑' m : Fin 2 → ℤ, wN m ^ (-(r - s)) :=
    (summable_wN_rpow (d := 2) (t := r - s) (by push_cast; linarith)).tsum_pos
      (fun m => Real.rpow_nonneg (wN_pos m).le _) 0 (Real.rpow_pos_of_pos (wN_pos 0) _)
  have h2 : 0 < ∑' x : (Fin 2 → ℤ) × (Fin 2 → ℤ), wJ x.1 x.2 ^ (-((l : ℝ) - 2 * s)) :=
    (summable_wJ_rpow (t := (l : ℝ) - 2 * s) (by linarith)).tsum_pos
      (fun x => Real.rpow_nonneg (wJ_pos x.1 x.2).le _) 0 (Real.rpow_pos_of_pos (wJ_pos _ _) _)
  unfold sumConst
  positivity

/-! ### Eq. `(two)` from block data -/

/-- **Eq. `(two)` from block data** (Qiu `sec:two`): `OddOrder`-style heights `Y₀(k) → ∞`,
`μ ≥ 1`, `a₀ > π/8`; for every frame `α`, height `k` and dyadic scale `R = 2^j`, block data
satisfying `BlockHyp` on `|Re z| < a₀`, `|Im z| < Y₀(k) - 1` with constants `C₄, r, s, l`
uniform and `A B ≤ K a_k h^{-4}` (`h` from eq. `(heven)`, `log a_k = o(Y₀(k))`). If the
dyadic sum of the blocks equals `Q_g(α + x)` on the real chart, then `Q_g` is the restriction of
an entire `F` with `|F(θ)| ≤ exp((4μ + o(1))Y)` on `|Im θ| = Y = Y₀ - 2`. -/
theorem eq_two_of_blocks {Q : ℝ → ℂ} {μ a₀ cs c K C₄ r s : ℝ} {l : ℕ} (hμ : 1 ≤ μ)
    (ha₀ : Real.pi / 8 < a₀) (hcs : 0 < cs) (hc : 0 < c) (hK : 0 < K) (hC₄ : 0 < C₄)
    (hr : s + 2 < r) (hl : 2 * s + 4 < l)
    {Y₀ : ℕ → ℝ} (hY₀2 : ∀ k, 2 ≤ Y₀ k) (hY₀ : Tendsto Y₀ atTop atTop)
    {a : ℕ → ℝ} (ha : ∀ k, 0 < a k) (hlog : Tendsto (fun k => Real.log (a k) / Y₀ k) atTop (𝓝 0))
    (Bf : ℝ → ℕ → ℤ → E →L[ℂ] E →L[ℂ] ℂ) (af bf : ℝ → ℕ → ℤ → (Fin 2 → ℤ) → (Fin 2 → ℤ) → ℂ → E)
    (Kf : ℝ → ℕ → ℤ → (Fin 4 → ℤ) → ℂ → ℝ → E →L[ℂ] E) (A Bc : ℝ → ℕ → ℤ → ℝ)
    (H : ∀ α k j, BlockHyp (rect a₀ (Y₀ k - 1)) (Bf α k j) (af α k j) (bf α k j) (Kf α k j)
      ((2 : ℝ) ^ j) c (A α k j) (Bc α k j) C₄ r s l)
    (hAB : ∀ α k j, A α k j * Bc α k j ≤
      K * a k * (hEven cs μ (Y₀ k - 2) ((2 : ℝ) ^ j))⁻¹ ^ 4)
    (hreal : ∀ α ∈ OddOrder.frames, ∀ k, ∀ x ∈ Ioo (-a₀) a₀,
      ∑' j : ℤ, blockFn (Bf α k j) (af α k j) (bf α k j) (Kf α k j) ((2 : ℝ) ^ j) x = Q (α + x)) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ (∀ x : ℝ, F x = Q x) ∧
      ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ k in atTop, ∀ θ : ℂ, |θ.im| = Y₀ k - 2 →
        ‖F θ‖ ≤ Real.exp ((4 * μ + ε k) * (Y₀ k - 2)) := by
  have hS := sumConst_pos hr hl
  exact eq_two (K := 11 / 4 * K * C₄ * sumConst r s l) hμ ha₀ hcs hc (by positivity) hY₀2 hY₀
    ha hlog (fun α k => dyadicChart_of_blocks (K₀ := K * a k) (Bf α k) (af α k) (bf α k) (Kf α k)
      (A α k) (Bc α k) (H α k) (hAB α k) hcs (le_of_eq (by ring))) hreal

/-! ### The block cost with summable outer weights (`s = 0`)

Qiu's eq. `(cost)` bounds the edge vectors uniformly in the block index (`s = 0`). With `s = 0`
the four-index sum needs only a summable weight on the outer indices, so the edge bounds may be
stated with any such weight; eq. `(two)` uses the offset Fourier weight `fourierWeight` of
2d-5D. -/

/-- The constant of `fourSum_le_of_weights`: `(∑ w)² ∑ wJ^{-l}`. -/
noncomputable def sumConstW (w : (Fin 2 → ℤ) → ℝ) (l : ℕ) : ℝ :=
  (∑' m : Fin 2 → ℤ, w m) ^ 2 *
    ∑' x : (Fin 2 → ℤ) × (Fin 2 → ℤ), wJ x.1 x.2 ^ (-(l : ℝ))

/-- The hypotheses of the block cost at one dyadic scale `R`, with edge bounds `A w(i)`, `B w(j)`
for a summable weight `w` (Qiu `sec:two`, `s = 0`). -/
structure BlockHypW (U : Set ℂ) (B : E →L[ℂ] E →L[ℂ] ℂ)
    (a b : (Fin 2 → ℤ) → (Fin 2 → ℤ) → ℂ → E) (K : (Fin 4 → ℤ) → ℂ → ℝ → E →L[ℂ] E)
    (R c A Bc C₄ : ℝ) (w : (Fin 2 → ℤ) → ℝ) (l : ℕ) : Prop where
  hB : ‖B‖ ≤ 1
  hR : 0 < R
  hA : 0 ≤ A
  hBc : 0 ≤ Bc
  hC : 0 ≤ C₄
  hc : 0 ≤ c
  hw0 : ∀ m, 0 ≤ w m
  hw : Summable w
  hl : 4 < l
  ha : ∀ i p, DifferentiableOn ℂ (a i p) U
  hb : ∀ j q, DifferentiableOn ℂ (b j q) U
  hKz : ∀ n, ∀ v ∈ Icc (R / 4) (3 * R), DifferentiableOn ℂ (fun z => K n z v) U
  hKv : ∀ n, ∀ z ∈ U, ContinuousOn (K n z) (Icc (R / 4) (3 * R))
  norm_a : ∀ i p, ∀ z ∈ U, ‖a i p z‖ ≤ A * w i
  norm_b : ∀ j q, ∀ z ∈ U, ‖b j q z‖ ≤ Bc * w j
  norm_K : ∀ n, ∀ z ∈ U, ∀ v ∈ Icc (R / 4) (3 * R), ‖K n z v‖ ≤
    C₄ / (1 + ∑ i, |(n i : ℝ)|) ^ l * (R⁻¹ * Real.exp (-c * (Real.log R - |z.im|) ^ 2))

namespace BlockHypW

variable {U : Set ℂ} {B : E →L[ℂ] E →L[ℂ] ℂ} {a b : (Fin 2 → ℤ) → (Fin 2 → ℤ) → ℂ → E}
  {K : (Fin 4 → ℤ) → ℂ → ℝ → E →L[ℂ] E} {R c A Bc C₄ : ℝ} {w : (Fin 2 → ℤ) → ℝ} {l : ℕ}

theorem summable_and_le (H : BlockHypW U B a b K R c A Bc C₄ w l) {z : ℂ} (hz : z ∈ U)
    {v : ℝ} (hv : v ∈ Icc (R / 4) (3 * R)) :
    Summable (fun x : Idx => ‖term B a b K x z v‖) ∧
      ∑' x : Idx, ‖term B a b K x z v‖ ≤ A * Bc *
        (C₄ * (R⁻¹ * Real.exp (-c * (Real.log R - |z.im|) ^ 2))) * sumConstW w l := by
  have hg : 0 ≤ R⁻¹ * Real.exp (-c * (Real.log R - |z.im|) ^ 2) :=
    mul_nonneg (inv_nonneg.mpr H.hR.le) (Real.exp_pos _).le
  obtain ⟨h1, h2⟩ := fourSum_le_of_weights_kbound (X := fun i p => ‖a i p z‖)
    (Y := fun j q => ‖b j q z‖) (K₄ := fun n => K n z v)
    (C₄ := C₄ * (R⁻¹ * Real.exp (-c * (Real.log R - |z.im|) ^ 2))) H.hw0 H.hw H.hA H.hBc
    (mul_nonneg H.hC hg) H.hl
    (fun i p => by rw [abs_norm]; exact H.norm_a i p z hz)
    (fun j q => by rw [abs_norm]; exact H.norm_b j q z hz)
    (fun n => (H.norm_K n z hz v hv).trans_eq (by ring))
  have hle : ∀ x : Idx, ‖term B a b K x z v‖ ≤
      |‖a x.1.1 x.2.1 z‖ * ‖K (Fin.append x.2.1 x.2.2) z v‖ * ‖b x.1.2 x.2.2 z‖| := fun x =>
    (norm_term_le H.hB a b K x z v).trans (le_abs_self _)
  have hs : Summable (fun x : Idx => ‖term B a b K x z v‖) :=
    h1.of_nonneg_of_le (fun _ => norm_nonneg _) hle
  refine ⟨hs, (Summable.tsum_le_tsum hle hs h1).trans (h2.trans_eq ?_)⟩
  unfold sumConstW; ring

theorem summable_majorant (H : BlockHypW U B a b K R c A Bc C₄ w l) :
    ∃ m : Idx → ℝ, Summable m ∧ (∑' x, m x ≤ A * Bc * (C₄ * R⁻¹) * sumConstW w l) ∧
      ∀ x, ∀ z ∈ U, ∀ v ∈ Icc (R / 4) (3 * R), ‖term B a b K x z v‖ ≤ m x := by
  set X : (Fin 2 → ℤ) → (Fin 2 → ℤ) → ℝ := fun i _ => A * w i
  set Y : (Fin 2 → ℤ) → (Fin 2 → ℤ) → ℝ := fun j _ => Bc * w j
  set K' : (Fin 4 → ℤ) → ℝ := fun n => C₄ * R⁻¹ / (1 + ∑ i, |(n i : ℝ)|) ^ l
  have hX0 : ∀ i p, 0 ≤ X i p := fun i _ => mul_nonneg H.hA (H.hw0 i)
  have hY0 : ∀ j q, 0 ≤ Y j q := fun j _ => mul_nonneg H.hBc (H.hw0 j)
  have hK0 : ∀ n, 0 ≤ K' n := fun n => by
    have := H.hC; have := H.hR; simp only [K']; positivity
  obtain ⟨h1, h2⟩ := fourSum_le_of_weights_kbound (X := X) (Y := Y) (K₄ := K') (C₄ := C₄ * R⁻¹)
    H.hw0 H.hw H.hA H.hBc (mul_nonneg H.hC (inv_nonneg.mpr H.hR.le)) H.hl
    (fun i p => (abs_of_nonneg (hX0 i p)).le.trans_eq rfl)
    (fun j q => (abs_of_nonneg (hY0 j q)).le.trans_eq rfl)
    (fun n => (Real.norm_of_nonneg (hK0 n)).le)
  refine ⟨_, h1, h2.trans_eq (by unfold sumConstW; ring), fun x z hz v hv => ?_⟩
  refine (norm_term_le H.hB a b K x z v).trans ?_
  rw [Real.norm_of_nonneg (hK0 _), abs_of_nonneg (mul_nonneg (mul_nonneg (hX0 x.1.1 x.2.1) (hK0 _))
    (hY0 x.1.2 x.2.2))]
  have hexp : Real.exp (-c * (Real.log R - |z.im|) ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [H.hc, sq_nonneg (Real.log R - |z.im|)])
  have hKle : ‖K (Fin.append x.2.1 x.2.2) z v‖ ≤ K' (Fin.append x.2.1 x.2.2) := by
    refine (H.norm_K _ z hz v hv).trans ?_
    simp only [K']
    have hd : 0 ≤ C₄ / (1 + ∑ i, |((Fin.append x.2.1 x.2.2 : Fin 4 → ℤ) i : ℝ)|) ^ l := by
      have := H.hC; positivity
    calc C₄ / (1 + ∑ i, |((Fin.append x.2.1 x.2.2 : Fin 4 → ℤ) i : ℝ)|) ^ l *
          (R⁻¹ * Real.exp (-c * (Real.log R - |z.im|) ^ 2))
        ≤ C₄ / (1 + ∑ i, |((Fin.append x.2.1 x.2.2 : Fin 4 → ℤ) i : ℝ)|) ^ l * (R⁻¹ * 1) := by
          gcongr
          exact inv_nonneg.mpr H.hR.le
      _ = _ := by ring
  exact mul_le_mul (mul_le_mul (H.norm_a _ _ z hz) hKle (norm_nonneg _) (hX0 x.1.1 x.2.1))
    (H.norm_b _ _ z hz) (norm_nonneg _) (mul_nonneg (hX0 x.1.1 x.2.1) (hK0 _))

/-- **The block is holomorphic** on `U` (weighted form). -/
theorem blockFn_holo (H : BlockHypW U B a b K R c A Bc C₄ w l) (hU : IsOpen U) :
    DifferentiableOn ℂ (blockFn B a b K R) U := by
  obtain ⟨m, hm, hmle, hmb⟩ := H.summable_majorant
  have htz : ∀ x, ∀ v ∈ Icc (R / 4) (3 * R), DifferentiableOn ℂ (fun z => term B a b K x z v) U :=
    fun x v hv => (B.differentiable.comp_differentiableOn (H.ha _ _)).clm_apply
      ((H.hKz _ v hv).clm_apply (H.hb _ _))
  have htv : ∀ x, ∀ z ∈ U, ContinuousOn (term B a b K x z) (Icc (R / 4) (3 * R)) :=
    fun x z hz => (B (a x.1.1 x.2.1 z)).continuous.comp_continuousOn
      ((H.hKv _ z hz).clm_apply continuousOn_const)
  refine differentiableOn_setIntegral_of_bound hU (M := ∑' x, m x)
    (fun z hz => continuousOn_tsum (fun x => htv x z hz) hm (fun x v hv => hmb x z hz v hv))
    (fun v hv => differentiableOn_tsum_of_summable_norm hm (fun x => htz x v hv) hU
      (fun x z hz => hmb x z hz v hv))
    (fun v hv z hz => ?_)
  have hs : Summable (fun x => ‖term B a b K x z v‖) :=
    hm.of_nonneg_of_le (fun _ => norm_nonneg _) (fun x => hmb x z hz v hv)
  exact (norm_tsum_le_tsum_norm hs).trans
    (Summable.tsum_le_tsum (fun x => hmb x z hz v hv) hs hm)

/-- **The per-block cost** (weighted form): `‖G(z)‖ ≤ (11/4) A B C₄ S_w e^{-c(log R - |Im z|)²}`. -/
theorem norm_blockFn_le (H : BlockHypW U B a b K R c A Bc C₄ w l) {z : ℂ} (hz : z ∈ U) :
    ‖blockFn B a b K R z‖ ≤ 11 / 4 * (A * Bc * C₄ * sumConstW w l) *
      Real.exp (-c * (Real.log R - |z.im|) ^ 2) := by
  unfold blockFn
  have hR := H.hR
  have hle : ∀ v ∈ Icc (R / 4) (3 * R), ‖∑' x : Idx, term B a b K x z v‖ ≤
      A * Bc * (C₄ * (R⁻¹ * Real.exp (-c * (Real.log R - |z.im|) ^ 2))) * sumConstW w l :=
    fun v hv => (norm_tsum_le_tsum_norm (H.summable_and_le hz hv).1).trans
      (H.summable_and_le hz hv).2
  refine (norm_setIntegral_le_of_norm_le_const (by simp) hle).trans_eq ?_
  rw [Real.volume_real_Icc_of_le (by linarith)]
  field_simp
  ring

end BlockHypW

theorem sumConstW_nonneg (w : (Fin 2 → ℤ) → ℝ) (l : ℕ) :
    0 ≤ sumConstW w l := by
  unfold sumConstW
  exact mul_nonneg (sq_nonneg _) (tsum_nonneg fun x => Real.rpow_nonneg (wJ_pos x.1 x.2).le _)

theorem sumConstW_pos {w : (Fin 2 → ℤ) → ℝ} (hw0 : ∀ m, 0 ≤ w m) (hw : Summable w)
    (hw1 : 0 < w 0) {l : ℕ} (hl : 4 < l) : 0 < sumConstW w l := by
  have h1 : 0 < ∑' m : Fin 2 → ℤ, w m := hw.tsum_pos hw0 0 hw1
  have h2 : 0 < ∑' x : (Fin 2 → ℤ) × (Fin 2 → ℤ), wJ x.1 x.2 ^ (-(l : ℝ)) :=
    (summable_wJ_rpow (t := (l : ℝ)) (by exact_mod_cast hl)).tsum_pos
      (fun x => Real.rpow_nonneg (wJ_pos x.1 x.2).le _) 0 (Real.rpow_pos_of_pos (wJ_pos _ _) _)
  unfold sumConstW
  positivity

/-- **`dyadicChart_of_blocks`, weighted form**: blocks at every dyadic scale with weighted edge
bounds and `A_j B_j ≤ K₀ h_j^{-4}` form a `DyadicChart` with `K_b = (11/4) K₀ C₄ S_w`. -/
noncomputable def dyadicChart_of_blocksW {a₀ μ cs c Y₀ K₀ C₄ Kb : ℝ} {w : (Fin 2 → ℤ) → ℝ}
    {l : ℕ} (Bf : ℤ → E →L[ℂ] E →L[ℂ] ℂ) (af bf : ℤ → (Fin 2 → ℤ) → (Fin 2 → ℤ) → ℂ → E)
    (Kf : ℤ → (Fin 4 → ℤ) → ℂ → ℝ → E →L[ℂ] E) (A Bc : ℤ → ℝ)
    (H : ∀ j, BlockHypW (rect a₀ (Y₀ - 1)) (Bf j) (af j) (bf j) (Kf j) ((2 : ℝ) ^ j) c (A j)
      (Bc j) C₄ w l)
    (hAB : ∀ j, A j * Bc j ≤ K₀ * (hEven cs μ (Y₀ - 2) ((2 : ℝ) ^ j))⁻¹ ^ 4)
    (hcs : 0 < cs) (hKb : 11 / 4 * K₀ * C₄ * sumConstW w l ≤ Kb) :
    DyadicChart a₀ μ cs c Kb Y₀ where
  G := fun j => blockFn (Bf j) (af j) (bf j) (Kf j) ((2 : ℝ) ^ j)
  hG := fun j => (H j).blockFn_holo (isOpen_Ioo.reProdIm isOpen_Ioo)
  norm_G := fun j z hz => by
    refine ((H j).norm_blockFn_le hz).trans ?_
    have hS : 0 ≤ sumConstW w l := sumConstW_nonneg w l
    have hC := (H j).hC
    have he := (Real.exp_pos (-c * (Real.log ((2 : ℝ) ^ j) - |z.im|) ^ 2)).le
    calc 11 / 4 * (A j * Bc j * C₄ * sumConstW w l) *
          Real.exp (-c * (Real.log ((2 : ℝ) ^ j) - |z.im|) ^ 2)
        = 11 / 4 * (A j * Bc j) * (C₄ * sumConstW w l) *
          Real.exp (-c * (Real.log ((2 : ℝ) ^ j) - |z.im|) ^ 2) := by ring
      _ ≤ 11 / 4 * (K₀ * (hEven cs μ (Y₀ - 2) ((2 : ℝ) ^ j))⁻¹ ^ 4) * (C₄ * sumConstW w l) *
          Real.exp (-c * (Real.log ((2 : ℝ) ^ j) - |z.im|) ^ 2) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hAB j) (by norm_num)) (mul_nonneg hC hS)) he
      _ = 11 / 4 * K₀ * C₄ * sumConstW w l * (hEven cs μ (Y₀ - 2) ((2 : ℝ) ^ j))⁻¹ ^ 4 *
          Real.exp (-c * (Real.log ((2 : ℝ) ^ j) - |z.im|) ^ 2) := by ring
      _ ≤ _ := by
          have := hEven_pos (μ := μ) (Y := Y₀ - 2) hcs (zpow_pos two_pos j)
          gcongr

/-- **Eq. `(two)` from weighted block data** (Qiu `sec:two`, `s = 0`): `eq_two_of_blocks` with
edge bounds `A w(i)`, `B w(j)` for one summable weight `w ≥ 0` with `w 0 > 0`. -/
theorem eq_two_of_blocksW {Q : ℝ → ℂ} {μ a₀ cs c K C₄ : ℝ} {w : (Fin 2 → ℤ) → ℝ} {l : ℕ}
    (hμ : 1 ≤ μ) (ha₀ : Real.pi / 8 < a₀) (hcs : 0 < cs) (hc : 0 < c) (hK : 0 < K)
    (hC₄ : 0 < C₄) (hw0 : ∀ m, 0 ≤ w m) (hw : Summable w) (hw1 : 0 < w 0) (hl : 4 < l)
    {Y₀ : ℕ → ℝ} (hY₀2 : ∀ k, 2 ≤ Y₀ k) (hY₀ : Tendsto Y₀ atTop atTop)
    {a : ℕ → ℝ} (ha : ∀ k, 0 < a k) (hlog : Tendsto (fun k => Real.log (a k) / Y₀ k) atTop (𝓝 0))
    (Bf : ℝ → ℕ → ℤ → E →L[ℂ] E →L[ℂ] ℂ) (af bf : ℝ → ℕ → ℤ → (Fin 2 → ℤ) → (Fin 2 → ℤ) → ℂ → E)
    (Kf : ℝ → ℕ → ℤ → (Fin 4 → ℤ) → ℂ → ℝ → E →L[ℂ] E) (A Bc : ℝ → ℕ → ℤ → ℝ)
    (H : ∀ α k j, BlockHypW (rect a₀ (Y₀ k - 1)) (Bf α k j) (af α k j) (bf α k j) (Kf α k j)
      ((2 : ℝ) ^ j) c (A α k j) (Bc α k j) C₄ w l)
    (hAB : ∀ α k j, A α k j * Bc α k j ≤
      K * a k * (hEven cs μ (Y₀ k - 2) ((2 : ℝ) ^ j))⁻¹ ^ 4)
    (hreal : ∀ α ∈ OddOrder.frames, ∀ k, ∀ x ∈ Ioo (-a₀) a₀,
      ∑' j : ℤ, blockFn (Bf α k j) (af α k j) (bf α k j) (Kf α k j) ((2 : ℝ) ^ j) x = Q (α + x)) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ (∀ x : ℝ, F x = Q x) ∧
      ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ k in atTop, ∀ θ : ℂ, |θ.im| = Y₀ k - 2 →
        ‖F θ‖ ≤ Real.exp ((4 * μ + ε k) * (Y₀ k - 2)) := by
  have hS := sumConstW_pos hw0 hw hw1 hl
  exact eq_two (K := 11 / 4 * K * C₄ * sumConstW w l) hμ ha₀ hcs hc (by positivity) hY₀2 hY₀
    ha hlog (fun α k => dyadicChart_of_blocksW (K₀ := K * a k) (Bf α k) (af α k) (bf α k)
      (Kf α k) (A α k) (Bc α k) (H α k) (hAB α k) hcs (le_of_eq (by ring))) hreal

end StatMech.Ising.Scaling.BlockCost
