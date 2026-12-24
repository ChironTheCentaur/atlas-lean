/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.KernelChart
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.EvenRealAxis

/-!
# Qiu's Kernel Meets the Kernel Hypotheses of Eq. `(two)` (Qiu, `sec:two`, rungs K3 and K4)

Z. Qiu, *Universal rotational invariance of three-dimensional spin models* (arXiv:2612.26587),
`angle.tex`, Section `sec:two`: the kernel `K(A,B) = η(u/R) b_z(u) P(t - 4h) U(v)` with
`b_z(u) = g(log u - log sin z)/u` and the change of variables eq. `(correction)`, cut off by
`χ(A,B)`, is expanded in a Fourier series on the offset torus, `K = ∑ K_{p,q} e(p·A + q·B)`; the
coefficients are holomorphic in `z` on eq. `(chart)` `π/32 < Re z < a₀`, and on real angles the
series resums to `K` on the support of `ρ ⊗ ρ` ("Fourier inversion").

`OffCentreCharts.eq_two_of_cost_offCentre` (rung K1) asks of the kernel coefficients three things on
`offRect b a₀ (Y₀ - 1)`: holomorphy in `z` (`hKz`), continuity in `v` (`hKv`) and eq. `(kbound)`
(`hKb`, rung K2 `KernelChart.kbound_qiu_offRect`). The real-axis identity needs, besides, the kernel
resummation at real `x ∈ (b, a₀)`. This file proves the first two and the resummation for Qiu's
kernel `qiuKernel`, and wires all three kernel hypotheses into eq. `(two)`.

* `differentiableOn_integral_of_bound`: holomorphic parameter integrals `z ↦ ∫ f(z,x) dμ(x)` over
  any measure, with an integrable dominating function (generalises
  `BlockCost.differentiableOn_setIntegral_of_bound`, which is `[a,b]` with a constant bound).
* `qiuKernelFn`, `qiuKernel`: Qiu's cut-off kernel and its torus coefficients, exactly the
  expression bounded by `KernelChart.kbound_qiu_chart`.
* `norm_qiuKernelFn_le`: on the chart `b ≤ Re z ≤ a₀`, `|Im z| ≤ Y₀`, the cut-off kernel is bounded
  by `kernConst · R⁻¹` on `[-2,2]⁴` and vanishes off it, uniformly in `z`, `v`, `h`.
* **K3** `differentiableOn_qiuKernel` (`hKz`: every `v`), `continuous_qiuKernel` (`hKv`: continuous
  in `v ∈ ℝ` at each chart point).
* **K4** `KernelResumOn` (`EvenRealAxis.KernelResum` on any set of real angles; on `Ioo (-a₀) a₀` it
  is `KernelResum`, `kernelResum_iff_on`), `kernelResumOn_of_torus`, and `kernelResumOn_qiu`:
  for `tsupport χ ⊆ [-c,c]⁴`, `c < 2`, `l > 4`, the coefficients of Qiu's kernel resum on
  `b < x < a₀` to the cut-off kernel itself; `summable_qiuKernel` (summability at real angles);
  `qiuKernelFn_eq_of_cutoff_eq_one`: where the cutoff is `1` (Qiu: on `supp ρ ⊗ ρ`) the resummed
  kernel is `b_x(u) P(t - 4h) U(v)`.
* `eq_two_of_cost_offCentre_qiu` (headline): `eq_two_of_cost_offCentre` with
  `K = qiuKernel` and `hKz`, `hKv`, `hKb` discharged; what is left are the `lem:cost` inputs and
  the real-axis identity.

None of this mentions the middle insertions `D^∓`: the kernel facts are per frame, height and
scale, so they plug unchanged into the per-truncation statements of the truncated route
(`TruncatedCharts`, the slab operators `D_L` of the truncated block, `L → ∞`), whose block data
`BlockHyp` is the same at each `L`.

Following Qiu's proof (credit: Z. Qiu).
-/

@[expose] public section

namespace StatMech.Ising.Scaling.KernelWiring

open Complex Set Filter Topology MeasureTheory Metric
open StatMech.Ising.Scaling.KernelGaussian StatMech.Ising.Scaling.TorusFourierDecay
open StatMech.Ising.Scaling.TorusInversion StatMech.Ising.Scaling.KernelDerivative
open StatMech.Ising.Scaling.KernelChart StatMech.Ising.Scaling.OffCentreCharts
open StatMech.Ising.Scaling.EvenRealAxis
open scoped Real

/-! ### Holomorphic parameter integrals with an integrable bound -/

section ParamIntegral

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **Holomorphic parameter integrals**: if `f(·, x)` is holomorphic on the open set `U` for every
`x`, `f(z, ·)` is a.e. strongly measurable for every `z ∈ U`, and `‖f(z, x)‖ ≤ bd(x)` on `U` with
`bd` integrable, then `z ↦ ∫ f(z, x) dμ(x)` is holomorphic on `U`. -/
theorem differentiableOn_integral_of_bound {μ : Measure α} {U : Set ℂ} (hU : IsOpen U)
    {f : ℂ → α → E} {bd : α → ℝ} (hmeas : ∀ z ∈ U, AEStronglyMeasurable (f z) μ)
    (hd : ∀ x, DifferentiableOn ℂ (fun z => f z x) U) (hb : ∀ x, ∀ z ∈ U, ‖f z x‖ ≤ bd x)
    (hbd : Integrable bd μ) :
    DifferentiableOn ℂ (fun z => ∫ x, f z x ∂μ) U := by
  intro x₀ hx₀
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  have hε2 : 0 < ε / 2 := by positivity
  have hε4 : 0 < ε / 4 := by positivity
  have hderiv : ∀ y, ∀ x ∈ ball x₀ (ε / 2),
      ‖deriv (fun z => f z y) x‖ ≤ bd y / (ε / 4) := by
    intro y x hx
    have hsub : closedBall x (ε / 4) ⊆ U := by
      intro w hw
      apply hball
      rw [mem_ball] at hx ⊢
      rw [mem_closedBall] at hw
      calc dist w x₀ ≤ dist w x + dist x x₀ := dist_triangle _ _ _
        _ < ε := by linarith
    have hdc : DiffContOnCl ℂ (fun z => f z y) (ball x (ε / 4)) := by
      apply DifferentiableOn.diffContOnCl
      rw [closure_ball x hε4.ne']
      exact (hd y).mono hsub
    exact norm_deriv_le_of_forall_mem_sphere_norm_le hε4 hdc
      (fun w hw => hb y w (hsub (sphere_subset_closedBall hw)))
  have hdiffAt : ∀ y, ∀ x ∈ ball x₀ ε,
      HasDerivAt (fun z => f z y) (deriv (fun z => f z y) x) x := fun y x hx =>
    ((hd y x (hball hx)).differentiableAt (hU.mem_nhds (hball hx))).hasDerivAt
  have hint : Integrable (f x₀) μ :=
    Integrable.mono' hbd (hmeas x₀ hx₀) (Eventually.of_forall fun y => hb y x₀ hx₀)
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
  have hF'meas : AEStronglyMeasurable (fun y => deriv (fun z => f z y) x₀) μ := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun n y => (t n)⁻¹ • (f (x₀ + t n) y - f x₀ y)) (fun n => ?_) ?_
    · exact ((hmeas _ (hball (htball n))).sub (hmeas x₀ hx₀)).const_smul _
    · exact Eventually.of_forall fun y =>
        (hasDerivAt_iff_tendsto_slope_zero.mp (hdiffAt y x₀ (mem_ball_self hε))).comp htlim
  have hsmall : ball x₀ (ε / 2) ⊆ ball x₀ ε := ball_subset_ball (by linarith)
  obtain ⟨-, h⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun z y => f z y) (F' := fun z y => deriv (fun w => f w y) z) (x₀ := x₀)
    (bound := fun y => bd y / (ε / 4)) (ball_mem_nhds x₀ hε2)
    (Eventually.mono (ball_mem_nhds x₀ hε) fun z hz => hmeas z (hball hz)) hint hF'meas
    (Eventually.of_forall fun y x hx => hderiv y x hx) (hbd.div_const _)
    (Eventually.of_forall fun y x hx => hdiffAt y x (hsmall hx))
  exact h.differentiableAt.differentiableWithinAt

end ParamIntegral

/-! ### Kernel resummation on any set of real angles -/

section Resum

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- **Kernel resummation on a set `S` of real angles** (`EvenRealAxis.KernelResum` with the real
chart `Ioo (-a₀) a₀` replaced by `S`; Qiu's kernel needs `S = Ioo b a₀`, eq. `(chart)`). -/
def KernelResumOn (S : Set ℝ) (ρ : ℝ × ℝ → ℝ) (K : (Fin 4 → ℤ) → ℂ → ℝ → F)
    (Kf : ℝ → ℝ → (ℝ × ℝ) × (ℝ × ℝ) → F) (R : ℝ) : Prop :=
  ∀ x ∈ S, ∀ v ∈ Icc (R / 4) (3 * R), ∀ P : (ℝ × ℝ) × (ℝ × ℝ), ρ P.1 ≠ 0 →
    ρ P.2 ≠ 0 → HasSum (fun n => kerChar n P • K n x v) (Kf x v P)

theorem kernelResum_iff_on {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ρ : ℝ × ℝ → ℝ} {K : (Fin 4 → ℤ) → ℂ → ℝ → H →L[ℂ] H}
    {Kf : ℝ → ℝ → (ℝ × ℝ) × (ℝ × ℝ) → H →L[ℂ] H} {R a₀ : ℝ} :
    KernelResum ρ K Kf R a₀ ↔ KernelResumOn (Ioo (-a₀) a₀) ρ K Kf R := Iff.rfl

theorem KernelResumOn.mono {S T : Set ℝ} {ρ : ℝ × ℝ → ℝ} {K : (Fin 4 → ℤ) → ℂ → ℝ → F}
    {Kf : ℝ → ℝ → (ℝ × ℝ) × (ℝ × ℝ) → F} {R : ℝ} (h : KernelResumOn S ρ K Kf R)
    (hT : T ⊆ S) : KernelResumOn T ρ K Kf R := fun x hx => h x (hT hx)

/-- **Kernel resummation from torus inversion on any set of real angles**
(`EvenRealAxis.kernelResum_of_torus` with `Ioo (-a₀) a₀` replaced by `S`). -/
theorem kernelResumOn_of_torus [CompleteSpace F] {S : Set ℝ} {ρ : ℝ × ℝ → ℝ}
    (hρs : ∀ A, ρ A ≠ 0 → |A.1| < 2 ∧ |A.2| < 2)
    {K : (Fin 4 → ℤ) → ℂ → ℝ → F} {F : ℝ → ℝ → (Fin 4 → ℝ) → F} {R c : ℝ}
    (hc : c < 2) (hF : ∀ x ∈ S, ∀ v ∈ Icc (R / 4) (3 * R), Continuous (F x v) ∧
      Function.support (F x v) ⊆ cBox 4 c ∧ Summable (fun n => ‖torusCoeff (F x v) n‖) ∧
      ∀ n, K n x v = torusCoeff (F x v) n) :
    KernelResumOn S ρ K (fun x v P => F x v (toFin4 P)) R := by
  intro x hx v hv P h1 h2
  obtain ⟨hFc, hFs, hFsum, hK⟩ := hF x hx v hv
  obtain ⟨a1, a2⟩ := hρs P.1 h1
  obtain ⟨b1, b2⟩ := hρs P.2 h2
  have hy : ∀ i, |toFin4 P i| < 2 := by
    intro i; fin_cases i <;> simpa [toFin4]
  have h := hasSum_torusCoeff hFc hc hFs hFsum hy
  simp only [kerChar, hK]
  exact h

end Resum

/-! ### The chart -/

/-- On Qiu's chart `b ≤ Re z ≤ a₀`, `|Im z| ≤ Y₀` (`0 < b`, `a₀ < π/2`): `Re sin z > 0` (so
`log sin z` is holomorphic), and `ρ ≤ Re cot z`, `‖cot z‖ ≤ 1/sin b` with
`ρ = sin b cos a₀ e^{-2Y₀}`. -/
theorem chart_facts {b a₀ Y0 : ℝ} (hb : 0 < b) (ha₀ : a₀ < π / 2) {z : ℂ} (hx0 : b ≤ z.re)
    (hx1 : z.re ≤ a₀) (hYY : |z.im| ≤ Y0) :
    0 < (Complex.sin z).re ∧ 0 < Real.sin b * Real.cos a₀ * Real.exp (-(2 * Y0)) ∧
      Real.sin b * Real.cos a₀ * Real.exp (-(2 * Y0)) ≤ (Complex.cos z / Complex.sin z).re ∧
      ‖Complex.cos z / Complex.sin z‖ ≤ 1 / Real.sin b ∧ Complex.sin z ≠ 0 := by
  have hpi := Real.pi_pos
  have hsb : 0 < Real.sin b := Real.sin_pos_of_pos_of_lt_pi hb (by linarith)
  have hsbx : Real.sin b ≤ Real.sin z.re :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) hx0
  have hs : 0 < Real.sin z.re := hsb.trans_le hsbx
  have hca : 0 < Real.cos a₀ := Real.cos_pos_of_mem_Ioo ⟨by linarith, ha₀⟩
  have hcax : Real.cos a₀ ≤ Real.cos z.re :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) hx1
  have hs0 : Complex.sin z ≠ 0 := sin_ne_zero_of_sin_re_pos hs
  refine ⟨?_, by positivity, ?_, ?_, hs0⟩
  · have hre : (Complex.sin z).re = Real.sin z.re * Real.cosh z.im := by
      rw [Complex.sin_eq, ← ofReal_sin, ← ofReal_cosh, ← ofReal_cos, ← ofReal_sinh]
      simp [Complex.sin_ofReal_re]
    rw [hre]; exact mul_pos hs (Real.cosh_pos _)
  · refine le_trans ?_ (re_cot_ge (mul_pos hs (hca.trans_le hcax)).le hs0)
    exact mul_le_mul (mul_le_mul hsbx hcax hca.le hs.le)
      (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le (mul_pos hs (hca.trans_le hcax)).le
  · exact (norm_cot_le hs).trans (one_div_le_one_div_of_le hsb hsbx)

theorem offRect_facts {b a₀ Y0 : ℝ} {z : ℂ} (hz : z ∈ offRect b a₀ Y0) :
    b ≤ z.re ∧ z.re ≤ a₀ ∧ |z.im| ≤ Y0 := by
  simp only [offRect, mem_reProdIm, mem_Ioo] at hz
  exact ⟨hz.1.1.le, hz.1.2.le, (abs_lt.2 hz.2).le⟩

/-! ### Qiu's kernel -/

section Qiu

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- **Qiu's cut-off kernel** `χ(A,B) η(u/R) b_z(u) P(t - 4h) U(v)` with eq. `(correction)`
(`u = v + h(B_y - A_y)`, `t - 4h = u cot z - h(B_t - A_t) - 4h`), at the angle `z` and the
`v`-variable `v`, as a function of the offsets `x = (A_t, A_y, B_t, B_y)`. -/
noncomputable def qiuKernelFn (Φ : ℂ → E) (χ : (Fin 4 → ℝ) → ℂ)
    (η : ℝ → ℂ) (σ m h R : ℝ) (z : ℂ) (v : ℝ) :
    (Fin 4 → ℝ) → E :=
  kernelFn (cutoff χ η v h R) ((2 * σ ^ 2)⁻¹) (Complex.log (Complex.sin z) + m) v (corrU h)
    Φ ((v : ℂ) * (Complex.cos z / Complex.sin z) - 4 * h)
    (corrS h (Complex.cos z / Complex.sin z))

/-- **Qiu's kernel coefficients** `K_{p,q}(z, v)` (torus coefficients of period four in the
offsets, `n = p ⊕ q`). -/
noncomputable def qiuKernel (Φ : ℂ → E) (χ : (Fin 4 → ℝ) → ℂ)
    (η : ℝ → ℂ) (σ m h R : ℝ) (n : Fin 4 → ℤ) (z : ℂ) (v : ℝ) :
    E :=
  torusCoeff (qiuKernelFn Φ χ η σ m h R z v) n

/-- The constant of `norm_qiuKernelFn_le`. -/
noncomputable def kernConst (l : ℕ) (Mχ Mη σ m b NU : ℝ) : ℝ :=
  derivConst l (2 ^ l * (Mχ * Mη)) (1 + 1 / Real.sin b) ((2 * σ ^ 2)⁻¹) NU *
    weightConstL σ m 2 (Real.log 4 + 1 - Real.log (Real.sin b)) l

omit [CompleteSpace E] in
/-- Where the cutoff is `1` (Qiu: on `supp ρ ⊗ ρ`), the cut-off kernel is
`b_z(u) P(t - 4h) U(v)`. -/
theorem qiuKernelFn_eq_of_cutoff_eq_one (Φ : ℂ → E)
    {χ : (Fin 4 → ℝ) → ℂ} {η : ℝ → ℂ} {σ m h R v : ℝ} {z : ℂ} {x : Fin 4 → ℝ}
    (h1 : cutoff χ η v h R x = 1) :
    qiuKernelFn Φ χ η σ m h R z v x =
      KernelDerivative.gaussLog ((2 * σ ^ 2)⁻¹) (Complex.log (Complex.sin z) + m)
          ((v + corrU h x : ℝ) : ℂ) •
        Φ ((v : ℂ) * (Complex.cos z / Complex.sin z) - 4 * h +
          corrS h (Complex.cos z / Complex.sin z) x) := by
  simp [qiuKernelFn, kernelFn, h1]

/-- On the support of the cutoff, at any angle of the chart and any `v`, the hypotheses of
`kernelDerivBound_of` hold (`u ∈ [R/2, 2R]`, `Re(t - 4h) > 0`, and the linear parts are
controlled). -/
theorem qiu_support {χ : (Fin 4 → ℝ) → ℂ} {η : ℝ → ℂ} (hχbox : tsupport χ ⊆ torusBox 4)
    (hηsupp : tsupport η ⊆ Icc (1 / 2) 2) {b a₀ Y0 : ℝ} (hb : 0 < b) (ha₀ : a₀ < π / 2)
    {z : ℂ} (hx0 : b ≤ z.re) (hx1 : z.re ≤ a₀) (hYY : |z.im| ≤ Y0) {v h R : ℝ} (hR : 0 < R)
    (hh : 0 ≤ h) (hhR : 32 * h ≤ Real.sin b * Real.cos a₀ * Real.exp (-(2 * Y0)) * R)
    {x : Fin 4 → ℝ} (hx : x ∈ tsupport (cutoff χ η v h R)) :
    x ∈ torusBox 4 ∧ v + corrU h x ∈ Icc (R / 2) (2 * R) ∧
      0 < ((v : ℂ) * (Complex.cos z / Complex.sin z) - 4 * h +
        corrS h (Complex.cos z / Complex.sin z) x).re ∧
      ‖corrU h‖ ≤ (1 + 1 / Real.sin b) * (v + corrU h x) ∧
      ‖corrS h (Complex.cos z / Complex.sin z)‖ ≤ (1 + 1 / Real.sin b) *
        ((v : ℂ) * (Complex.cos z / Complex.sin z) - 4 * h +
          corrS h (Complex.cos z / Complex.sin z) x).re := by
  obtain ⟨-, hρ, hρc, hK, -⟩ := chart_facts hb ha₀ hx0 hx1 hYY
  have hx' := tsupport_cutoff_subset χ η v h R hx
  have hη' := hηsupp hx'.2
  have hu : v + corrU h x ∈ Icc (R / 2) (2 * R) := by
    constructor
    · have := hη'.1; rw [le_div_iff₀ hR] at this; linarith
    · have := hη'.2; rw [div_le_iff₀ hR] at this; linarith
  exact ⟨hχbox hx'.1, hu, corr_support hρ hρc hK hh hhR hR (hχbox hx'.1) hu⟩

/-- `KernelDerivBound` for Qiu's kernel on the chart (the content of `kbound_qiu_chart`). -/
theorem kernelDerivBound_qiu (Φ : ℂ → E) (hΦ : DifferentiableOn ℂ Φ {w | 0 < w.re}) {CΦ : ℝ}
    (hΦb : ∀ w : ℂ, 0 < w.re → ‖Φ w‖ ≤ CΦ) {l : ℕ}
    {χ : (Fin 4 → ℝ) → ℂ} {η : ℝ → ℂ} (hχ : ContDiff ℝ l χ) (hη : ContDiff ℝ l η) {Mχ Mη : ℝ}
    (hMχ : ∀ i ≤ l, ∀ x, ‖iteratedFDeriv ℝ i χ x‖ ≤ Mχ)
    (hMη : ∀ i ≤ l, ∀ t, ‖iteratedFDeriv ℝ i η t‖ ≤ Mη)
    (hχbox : tsupport χ ⊆ torusBox 4) (hηsupp : tsupport η ⊆ Icc (1 / 2) 2)
    {σ m : ℝ} {b a₀ : ℝ} (hb : 0 < b) (ha₀ : a₀ < π / 2) {z : ℂ}
    (hx0 : b ≤ z.re) (hx1 : z.re ≤ a₀) {Y0 : ℝ} (hYY : |z.im| ≤ Y0) {v h R : ℝ} (hR : 0 < R)
    (hh : 0 ≤ h) (hhR : 32 * h ≤ Real.sin b * Real.cos a₀ * Real.exp (-(2 * Y0)) * R) :
    KernelDerivBound (qiuKernelFn Φ χ η σ m h R z v) l σ m 2 R
      (derivConst l (2 ^ l * (Mχ * Mη)) (1 + 1 / Real.sin b) ((2 * σ ^ 2)⁻¹) CΦ) z := by
  obtain ⟨-, hρ, -, -, -⟩ := chart_facts hb ha₀ hx0 hx1 hYY
  have hρ1 : Real.sin b * Real.cos a₀ * Real.exp (-(2 * Y0)) ≤ 1 := by
    have h1 : Real.sin b * Real.cos a₀ ≤ 1 := by
      have hca : 0 < Real.cos a₀ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos,
        hx0, hx1], ha₀⟩
      nlinarith [Real.sin_le_one b, Real.cos_le_one a₀, Real.sin_pos_of_pos_of_lt_pi hb
        (by linarith [Real.pi_pos] : b < π)]
    have h2 : Real.exp (-(2 * Y0)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [abs_nonneg z.im])
    calc Real.sin b * Real.cos a₀ * Real.exp (-(2 * Y0)) ≤ 1 * 1 :=
          mul_le_mul h1 h2 (by positivity) zero_le_one
      _ = 1 := one_mul 1
  have h2R : 2 * h ≤ R := by nlinarith
  have hsb : 0 < Real.sin b := Real.sin_pos_of_pos_of_lt_pi hb (by linarith [Real.pi_pos])
  have hβ : 0 ≤ 1 + 1 / Real.sin b := add_nonneg zero_le_one (one_div_nonneg.2 hsb.le)
  exact kernelDerivBound_of (contDiff_cutoff hχ hη v h R)
    (fun i hi x => norm_iteratedFDeriv_cutoff_le hχ hη hMχ hMη hh hR h2R hi x)
    ((tsupport_cutoff_subset χ η v h R).trans (inter_subset_left.trans hχbox))
    (σ := σ) (m := m) (z := z) (by norm_num : (1 : ℝ) ≤ 2) hR hβ hΦ hΦb
    (fun x hx => (qiu_support hχbox hηsupp hb ha₀ hx0 hx1 hYY hR hh hhR hx).2)

/-- **A uniform bound for the cut-off kernel** on the chart: `‖K_z(v; x)‖ ≤ kernConst · R⁻¹` on
`[-2,2]⁴` and `0` off it, uniformly in `z`, `v`, `h`, `Y₀`. -/
theorem norm_qiuKernelFn_le (Φ : ℂ → E) (hΦ : DifferentiableOn ℂ Φ {w | 0 < w.re}) {CΦ : ℝ}
    (hΦb : ∀ w : ℂ, 0 < w.re → ‖Φ w‖ ≤ CΦ) {l : ℕ}
    {χ : (Fin 4 → ℝ) → ℂ} {η : ℝ → ℂ} (hχ : ContDiff ℝ l χ) (hη : ContDiff ℝ l η) {Mχ Mη : ℝ}
    (hMχ : ∀ i ≤ l, ∀ x, ‖iteratedFDeriv ℝ i χ x‖ ≤ Mχ)
    (hMη : ∀ i ≤ l, ∀ t, ‖iteratedFDeriv ℝ i η t‖ ≤ Mη)
    (hχbox : tsupport χ ⊆ torusBox 4) (hηsupp : tsupport η ⊆ Icc (1 / 2) 2)
    {σ m : ℝ} (hσ : σ ≠ 0) {b a₀ : ℝ} (hb : 0 < b) (ha₀ : a₀ < π / 2) {z : ℂ}
    (hx0 : b ≤ z.re) (hx1 : z.re ≤ a₀) {Y0 : ℝ} (hYY : |z.im| ≤ Y0) {v h R : ℝ} (hR : 0 < R)
    (hh : 0 ≤ h) (hhR : 32 * h ≤ Real.sin b * Real.cos a₀ * Real.exp (-(2 * Y0)) * R)
    (x : Fin 4 → ℝ) :
    ‖qiuKernelFn Φ χ η σ m h R z v x‖ ≤
      (torusBox 4).indicator (fun _ => kernConst l Mχ Mη σ m b CΦ * R⁻¹) x := by
  have hkd := kernelDerivBound_qiu Φ hΦ hΦb (σ := σ) (m := m) (v := v) hχ hη hMχ hMη hχbox hηsupp
    hb ha₀ hx0 hx1 hYY hR hh hhR
  have hpi := Real.pi_pos
  have hsb : 0 < Real.sin b := Real.sin_pos_of_pos_of_lt_pi hb (by linarith)
  have hsbx : Real.sin b ≤ Real.sin z.re :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) hx0
  have hs : 0 < Real.sin z.re := hsb.trans_le hsbx
  have hL : abs (Real.log ‖Complex.sin z‖ - |z.im|) ≤
      Real.log 4 + 1 - Real.log (Real.sin b) := by
    refine (abs_log_norm_sin_sub_le_of_sin_re hs).trans ?_
    linarith [Real.log_le_log hsb hsbx]
  have hβ : 0 ≤ 1 + 1 / Real.sin b := add_nonneg zero_le_one (one_div_nonneg.2 hsb.le)
  have hM0 : 0 ≤ 2 ^ l * (Mχ * Mη) := mul_nonneg (by positivity)
    (mul_nonneg ((norm_nonneg _).trans (hMχ 0 (Nat.zero_le _) 0))
      ((norm_nonneg _).trans (hMη 0 (Nat.zero_le _) 0)))
  have hD := derivConst_nonneg (l := l) (a := (2 * σ ^ 2)⁻¹) hM0 hβ
    ((norm_nonneg _).trans (hΦb 1 (by simp)))
  by_cases hx : x ∈ torusBox 4
  · rw [indicator_of_mem hx]
    obtain ⟨u, hu, h0, -⟩ := hkd.dom x
    have hw := kernelWeight_le_of l hσ (by norm_num : (1 : ℝ) ≤ 2) hR hu hL (m := m)
    have he : Real.exp (-(Real.log R - |z.im|) ^ 2 / (8 * σ ^ 2)) ≤ 1 := by
      rw [Real.exp_le_one_iff, neg_div]
      exact neg_nonpos.2 (by positivity)
    have hwc := weightConstL_nonneg σ m (by norm_num : (0 : ℝ) ≤ 2)
      (Real.log 4 + 1 - Real.log (Real.sin b)) l
    have hRi : 0 ≤ R⁻¹ := inv_nonneg.2 hR.le
    calc ‖qiuKernelFn Φ χ η σ m h R z v x‖
        ≤ _ * kernelWeight σ m l u z := h0
      _ ≤ _ * (weightConstL σ m 2 (Real.log 4 + 1 - Real.log (Real.sin b)) l * R⁻¹ *
            Real.exp (-(Real.log R - |z.im|) ^ 2 / (8 * σ ^ 2))) :=
          mul_le_mul_of_nonneg_left hw hD
      _ ≤ _ * (weightConstL σ m 2 (Real.log 4 + 1 - Real.log (Real.sin b)) l * R⁻¹ * 1) := by
          gcongr
      _ = kernConst l Mχ Mη σ m b CΦ * R⁻¹ := by unfold kernConst; ring
  · rw [indicator_of_notMem hx, norm_le_zero_iff]
    by_contra h0
    exact hx (hkd.support_subset h0)

/-- **Eq. `(kbound)` for Qiu's kernel on the chart** with any `Φ` holomorphic and bounded by
`C_Φ` on `Re s > 0` (`KernelChart.kbound_qiu_chart` is `Φ(s) = P(s) U(v)`, `C_Φ = ‖U‖`; the
abstract `Φ` lets the target space be any Hilbert space, e.g. `L²` of the limit law). -/
theorem kbound_qiuKernel (Φ : ℂ → E) (hΦ : DifferentiableOn ℂ Φ {w | 0 < w.re}) {CΦ : ℝ}
    (hΦb : ∀ w : ℂ, 0 < w.re → ‖Φ w‖ ≤ CΦ) {l : ℕ}
    {χ : (Fin 4 → ℝ) → ℂ} {η : ℝ → ℂ} (hχ : ContDiff ℝ l χ) (hη : ContDiff ℝ l η) {Mχ Mη : ℝ}
    (hMχ : ∀ i ≤ l, ∀ x, ‖iteratedFDeriv ℝ i χ x‖ ≤ Mχ)
    (hMη : ∀ i ≤ l, ∀ t, ‖iteratedFDeriv ℝ i η t‖ ≤ Mη)
    (hχbox : tsupport χ ⊆ torusBox 4) (hηsupp : tsupport η ⊆ Icc (1 / 2) 2)
    {σ m : ℝ} (hσ : σ ≠ 0) {b a₀ : ℝ} (hb : 0 < b) (ha₀ : a₀ < π / 2) {z : ℂ}
    (hx0 : b ≤ z.re) (hx1 : z.re ≤ a₀) {Y0 : ℝ} (hYY : |z.im| ≤ Y0) {v h R : ℝ} (hR : 0 < R)
    (hh : 0 ≤ h) (hhR : 32 * h ≤ Real.sin b * Real.cos a₀ * Real.exp (-(2 * Y0)) * R)
    (n : Fin 4 → ℤ) :
    ‖qiuKernel Φ χ η σ m h R n z v‖ ≤ chartConst l Mχ Mη σ m b CΦ / (1 + ∑ i, |(n i : ℝ)|) ^ l *
      (R⁻¹ * Real.exp (-(1 / (8 * σ ^ 2)) * (Real.log R - |z.im|) ^ 2)) := by
  have hkd := kernelDerivBound_qiu Φ hΦ hΦb (σ := σ) (m := m) (v := v) hχ hη hMχ hMη hχbox hηsupp
    hb ha₀ hx0 hx1 hYY hR hh hhR
  have hpi := Real.pi_pos
  have hsb : 0 < Real.sin b := Real.sin_pos_of_pos_of_lt_pi hb (by linarith)
  have hsbx : Real.sin b ≤ Real.sin z.re :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) hx0
  have hs : 0 < Real.sin z.re := hsb.trans_le hsbx
  have hL : abs (Real.log ‖Complex.sin z‖ - |z.im|) ≤
      Real.log 4 + 1 - Real.log (Real.sin b) := by
    refine (abs_log_norm_sin_sub_le_of_sin_re hs).trans ?_
    linarith [Real.log_le_log hsb hsbx]
  have hβ : 0 ≤ 1 + 1 / Real.sin b := add_nonneg zero_le_one (one_div_nonneg.2 hsb.le)
  have hM0 : 0 ≤ 2 ^ l * (Mχ * Mη) := mul_nonneg (by positivity)
    (mul_nonneg ((norm_nonneg _).trans (hMχ 0 (Nat.zero_le _) 0))
      ((norm_nonneg _).trans (hMη 0 (Nat.zero_le _) 0)))
  have hD := derivConst_nonneg (l := l) (a := (2 * σ ^ 2)⁻¹) hM0 hβ
    ((norm_nonneg _).trans (hΦb 1 (by simp)))
  refine (kbound_of hkd hσ (by norm_num) hR hD hL n).trans_eq ?_
  rw [show -(Real.log R - |z.im|) ^ 2 / (8 * σ ^ 2) =
    -(1 / (8 * σ ^ 2)) * (Real.log R - |z.im|) ^ 2 by ring]
  unfold chartConst
  ring

/-! ### K3: holomorphy in `z` and continuity in `v` -/

theorem integrable_box_indicator (C : ℝ) :
    Integrable ((torusBox 4).indicator (fun _ : Fin 4 → ℝ => C)) := by
  unfold torusBox
  rw [integrable_indicator_iff measurableSet_Icc]
  exact integrableOn_const (isCompact_Icc.measure_lt_top).ne

omit [CompleteSpace E] in
/-- Pointwise holomorphy in `z` of the cut-off kernel on the chart. -/
theorem differentiableOn_qiuKernelFn (Φ : ℂ → E) (hΦ : DifferentiableOn ℂ Φ {w | 0 < w.re})
    {χ : (Fin 4 → ℝ) → ℂ} {η : ℝ → ℂ} (hχbox : tsupport χ ⊆ torusBox 4)
    (hηsupp : tsupport η ⊆ Icc (1 / 2) 2) (σ m : ℝ) {b a₀ Y0 : ℝ} (hb : 0 < b)
    (ha₀ : a₀ < π / 2) {v h R : ℝ} (hR : 0 < R) (hh : 0 ≤ h)
    (hhR : 32 * h ≤ Real.sin b * Real.cos a₀ * Real.exp (-(2 * Y0)) * R) (x : Fin 4 → ℝ) :
    DifferentiableOn ℂ (fun z => qiuKernelFn Φ χ η σ m h R z v x) (offRect b a₀ Y0) := by
  by_cases hx : x ∈ tsupport (cutoff χ η v h R)
  · have hcot : DifferentiableOn ℂ (fun z => Complex.cos z / Complex.sin z) (offRect b a₀ Y0) :=
      fun z hz => by
        obtain ⟨h0, h1, h2⟩ := offRect_facts hz
        exact (Complex.differentiable_cos z).differentiableWithinAt.div
          (Complex.differentiable_sin z).differentiableWithinAt
          (chart_facts hb ha₀ h0 h1 h2).2.2.2.2
    have hlog : DifferentiableOn ℂ (fun z => Complex.log (Complex.sin z) + m)
        (offRect b a₀ Y0) := fun z hz => by
      obtain ⟨h0, h1, h2⟩ := offRect_facts hz
      exact (((Complex.differentiable_sin z).clog
        (Complex.mem_slitPlane_iff.2 (Or.inl (chart_facts hb ha₀ h0 h1 h2).1)))
        |>.differentiableWithinAt
        (s := offRect b a₀ Y0)).add_const (m : ℂ)
    have hg : DifferentiableOn ℂ (fun z => KernelDerivative.gaussLog ((2 * σ ^ 2)⁻¹)
        (Complex.log (Complex.sin z) + m) ((v + corrU h x : ℝ) : ℂ)) (offRect b a₀ Y0) := by
      unfold KernelDerivative.gaussLog
      refine DifferentiableOn.div_const ?_ _
      refine DifferentiableOn.cexp ?_
      exact ((hlog.const_sub _).pow 2).const_mul _
    have hs : DifferentiableOn ℂ (fun z => (v : ℂ) * (Complex.cos z / Complex.sin z) - 4 * h +
        corrS h (Complex.cos z / Complex.sin z) x) (offRect b a₀ Y0) := by
      simp_rw [corrS_apply]
      exact (((hcot.const_mul _).sub_const _).add ((hcot.mul_const _).sub_const _))
    have hPhi : DifferentiableOn ℂ (fun z => Φ ((v : ℂ) * (Complex.cos z / Complex.sin z) -
        4 * h + corrS h (Complex.cos z / Complex.sin z) x)) (offRect b a₀ Y0) := by
      refine hΦ.comp hs fun z hz => ?_
      obtain ⟨h0, h1, h2⟩ := offRect_facts hz
      exact (qiu_support hχbox hηsupp hb ha₀ h0 h1 h2 hR hh hhR hx).2.2.1
    refine DifferentiableOn.congr ((hg.smul hPhi).const_smul (cutoff χ η v h R x)) fun z _ => ?_
    simp [qiuKernelFn, kernelFn]
  · have h0 : ∀ z, qiuKernelFn Φ χ η σ m h R z v x = 0 := fun z => by
      simp [qiuKernelFn, kernelFn, image_eq_zero_of_notMem_tsupport hx]
    simp_rw [h0]
    exact differentiableOn_const 0

/-- **K3, `hKz`**: Qiu's kernel coefficients are holomorphic in `z` on the off-centre chart, for
every `v`, once `32 h ≤ sin b cos a₀ e^{-2Y₀} R`. -/
theorem differentiableOn_qiuKernel (Φ : ℂ → E) (hΦ : DifferentiableOn ℂ Φ {w | 0 < w.re}) {CΦ : ℝ}
    (hΦb : ∀ w : ℂ, 0 < w.re → ‖Φ w‖ ≤ CΦ) {l : ℕ}
    {χ : (Fin 4 → ℝ) → ℂ} {η : ℝ → ℂ} (hχ : ContDiff ℝ l χ) (hη : ContDiff ℝ l η) {Mχ Mη : ℝ}
    (hMχ : ∀ i ≤ l, ∀ x, ‖iteratedFDeriv ℝ i χ x‖ ≤ Mχ)
    (hMη : ∀ i ≤ l, ∀ t, ‖iteratedFDeriv ℝ i η t‖ ≤ Mη)
    (hχbox : tsupport χ ⊆ torusBox 4) (hηsupp : tsupport η ⊆ Icc (1 / 2) 2)
    {σ m : ℝ} (hσ : σ ≠ 0) {b a₀ Y0 : ℝ} (hb : 0 < b) (ha₀ : a₀ < π / 2) {v h R : ℝ}
    (hR : 0 < R) (hh : 0 ≤ h) (hhR : 32 * h ≤ Real.sin b * Real.cos a₀ * Real.exp (-(2 * Y0)) * R)
    (n : Fin 4 → ℤ) :
    DifferentiableOn ℂ (fun z => qiuKernel Φ χ η σ m h R n z v) (offRect b a₀ Y0) := by
  unfold qiuKernel torusCoeff
  refine DifferentiableOn.const_smul (c := ((4 : ℝ) ^ 4)⁻¹) ?_
  refine differentiableOn_integral_of_bound (isOpen_offRect b a₀ Y0)
    (bd := (torusBox 4).indicator (fun _ => kernConst l Mχ Mη σ m b CΦ * R⁻¹))
    (fun z hz => ?_) (fun x => ?_) (fun x z hz => ?_) (integrable_box_indicator _)
  · obtain ⟨h0, h1, h2⟩ := offRect_facts hz
    exact ((continuous_torusChar n).smul (kernelDerivBound_qiu Φ hΦ hΦb (σ := σ) (m := m) (v := v)
      hχ hη hMχ hMη hχbox hηsupp hb ha₀ h0 h1 h2 hR hh hhR).contDiff.continuous)
      |>.aestronglyMeasurable
  · exact (differentiableOn_qiuKernelFn Φ hΦ hχbox hηsupp σ m hb ha₀ hR hh hhR x).const_smul
      (torusChar n x)
  · obtain ⟨h0, h1, h2⟩ := offRect_facts hz
    rw [norm_smul, norm_torusChar, one_mul]
    exact norm_qiuKernelFn_le Φ hΦ hΦb hχ hη hMχ hMη hχbox hηsupp hσ hb ha₀ h0 h1 h2 hR hh hhR x

omit [CompleteSpace E] in
/-- The cut-off kernel jointly in `(v, x)`, as one `kernelFn` on `ℝ × ℝ⁴`. -/
theorem qiuKernelFn_joint (Φ : ℂ → E) (χ : (Fin 4 → ℝ) → ℂ)
    (η : ℝ → ℂ) (σ m h R : ℝ) (z : ℂ) (p : ℝ × (Fin 4 → ℝ)) :
    qiuKernelFn Φ χ η σ m h R z p.1 p.2 =
      kernelFn (fun p : ℝ × (Fin 4 → ℝ) => cutoff χ η p.1 h R p.2) ((2 * σ ^ 2)⁻¹)
        (Complex.log (Complex.sin z) + m) 0
        (ContinuousLinearMap.fst ℝ ℝ (Fin 4 → ℝ) +
          (corrU h).comp (ContinuousLinearMap.snd ℝ ℝ (Fin 4 → ℝ)))
        Φ (-(4 * h : ℂ))
        ((Complex.cos z / Complex.sin z) • (ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ
          (Fin 4 → ℝ))) + (corrS h (Complex.cos z / Complex.sin z)).comp
            (ContinuousLinearMap.snd ℝ ℝ (Fin 4 → ℝ))) p := by
  simp only [qiuKernelFn, kernelFn, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_apply,
    ofRealCLM_apply, smul_eq_mul, zero_add]
  congr 3
  ring

/-- **K3, `hKv`**: at every point of the chart, Qiu's kernel coefficients are continuous in
`v ∈ ℝ` (dominated convergence; the cut-off kernel is jointly continuous in `(v, x)`). -/
theorem continuous_qiuKernel (Φ : ℂ → E) (hΦ : DifferentiableOn ℂ Φ {w | 0 < w.re}) {CΦ : ℝ}
    (hΦb : ∀ w : ℂ, 0 < w.re → ‖Φ w‖ ≤ CΦ) {l : ℕ}
    {χ : (Fin 4 → ℝ) → ℂ} {η : ℝ → ℂ} (hχ : ContDiff ℝ l χ) (hη : ContDiff ℝ l η) {Mχ Mη : ℝ}
    (hMχ : ∀ i ≤ l, ∀ x, ‖iteratedFDeriv ℝ i χ x‖ ≤ Mχ)
    (hMη : ∀ i ≤ l, ∀ t, ‖iteratedFDeriv ℝ i η t‖ ≤ Mη)
    (hχbox : tsupport χ ⊆ torusBox 4) (hηsupp : tsupport η ⊆ Icc (1 / 2) 2)
    {σ m : ℝ} (hσ : σ ≠ 0) {b a₀ : ℝ} (hb : 0 < b) (ha₀ : a₀ < π / 2) {z : ℂ}
    (hx0 : b ≤ z.re) (hx1 : z.re ≤ a₀) {Y0 : ℝ} (hYY : |z.im| ≤ Y0) {h R : ℝ} (hR : 0 < R)
    (hh : 0 ≤ h) (hhR : 32 * h ≤ Real.sin b * Real.cos a₀ * Real.exp (-(2 * Y0)) * R)
    (n : Fin 4 → ℤ) :
    Continuous (fun v => qiuKernel Φ χ η σ m h R n z v) := by
  -- joint continuity of the cut-off kernel
  set ζ : ℝ × (Fin 4 → ℝ) → ℂ := fun p => cutoff χ η p.1 h R p.2 with hζ
  have hζc : Continuous ζ := by
    simp only [hζ, cutoff]
    have : Continuous fun p : ℝ × (Fin 4 → ℝ) => (p.1 + corrU h p.2) / R :=
      (continuous_fst.add ((corrU h).continuous.comp continuous_snd)).div_const _
    exact (hχ.continuous.comp continuous_snd).mul (hη.continuous.comp this)
  have hts : tsupport ζ ⊆ {p | p.2 ∈ tsupport χ ∧ (p.1 + corrU h p.2) / R ∈ tsupport η} := by
    refine closure_minimal ?_ ?_
    · intro p hp
      have hp' : χ p.2 * η ((p.1 + corrU h p.2) / R) ≠ 0 := hp
      exact ⟨subset_tsupport _ (left_ne_zero_of_mul hp'),
        subset_tsupport _ (right_ne_zero_of_mul hp')⟩
    · exact ((isClosed_tsupport χ).preimage continuous_snd).inter
        ((isClosed_tsupport η).preimage
          ((continuous_fst.add ((corrU h).continuous.comp continuous_snd)).div_const _))
  have hjoint : Continuous fun p : ℝ × (Fin 4 → ℝ) => qiuKernelFn Φ χ η σ m h R z p.1 p.2 := by
    simp_rw [qiuKernelFn_joint Φ χ η σ m h R z]
    refine (contDiff_kernelFn (l := 0) (contDiff_zero.2 hζc) hΦ ?_).continuous
    intro p hp
    obtain ⟨h1, h2⟩ := hts hp
    have hη' := hηsupp h2
    have hu : p.1 + corrU h p.2 ∈ Icc (R / 2) (2 * R) := by
      constructor
      · have := hη'.1; rw [le_div_iff₀ hR] at this; linarith
      · have := hη'.2; rw [div_le_iff₀ hR] at this; linarith
    obtain ⟨-, hρ, hρc, hK, -⟩ := chart_facts hb ha₀ hx0 hx1 hYY
    have hc := (corr_support hρ hρc hK hh hhR hR (hχbox h1) hu).1
    refine ⟨?_, ?_⟩
    · simp only [add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', zero_add]
      linarith [hu.1]
    · convert hc using 2
      simp only [add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_apply,
        ofRealCLM_apply, smul_eq_mul]
      ring
  -- dominated convergence
  unfold qiuKernel torusCoeff
  refine Continuous.const_smul (c := ((4 : ℝ) ^ 4)⁻¹) ?_
  refine continuous_of_dominated (bound := (torusBox 4).indicator
    (fun _ => kernConst l Mχ Mη σ m b CΦ * R⁻¹)) (fun v => ?_) (fun v => ?_)
    (integrable_box_indicator _) (Eventually.of_forall fun x => ?_)
  · exact ((continuous_torusChar n).smul (hjoint.comp (Continuous.prodMk_right v)))
      |>.aestronglyMeasurable
  · refine Eventually.of_forall fun x => ?_
    rw [norm_smul, norm_torusChar, one_mul]
    exact norm_qiuKernelFn_le Φ hΦ hΦb hχ hη hMχ hMη hχbox hηsupp hσ hb ha₀ hx0 hx1 hYY hR hh hhR x
  · exact (hjoint.comp (Continuous.prodMk_left x)).const_smul (torusChar n x)

/-! ### K4: summability and resummation at real angles -/

/-- **Summability of Qiu's kernel coefficients at real angles** `b ≤ x ≤ a₀` (eq. `(kbound)` at
`Im z = 0`, `l > 4`), for every `v`. -/
theorem summable_qiuKernel (Φ : ℂ → E) (hΦ : DifferentiableOn ℂ Φ {w | 0 < w.re}) {CΦ : ℝ}
    (hΦb : ∀ w : ℂ, 0 < w.re → ‖Φ w‖ ≤ CΦ) {l : ℕ} (hl : 4 < l)
    {χ : (Fin 4 → ℝ) → ℂ} {η : ℝ → ℂ} (hχ : ContDiff ℝ l χ) (hη : ContDiff ℝ l η) {Mχ Mη : ℝ}
    (hMχ : ∀ i ≤ l, ∀ x, ‖iteratedFDeriv ℝ i χ x‖ ≤ Mχ)
    (hMη : ∀ i ≤ l, ∀ t, ‖iteratedFDeriv ℝ i η t‖ ≤ Mη)
    (hχbox : tsupport χ ⊆ torusBox 4) (hηsupp : tsupport η ⊆ Icc (1 / 2) 2)
    {σ m : ℝ} (hσ : σ ≠ 0) {b a₀ : ℝ} (hb : 0 < b) (ha₀ : a₀ < π / 2) {x : ℝ} (hx : x ∈ Icc b a₀)
    {Y0 : ℝ} (hY0 : 0 ≤ Y0) {v h R : ℝ} (hR : 0 < R) (hh : 0 ≤ h)
    (hhR : 32 * h ≤ Real.sin b * Real.cos a₀ * Real.exp (-(2 * Y0)) * R) :
    Summable fun n => ‖qiuKernel Φ χ η σ m h R n x v‖ := by
  have hKb := fun n => kbound_qiuKernel Φ hΦ hΦb hχ hη hMχ hMη hχbox hηsupp hσ (m := m) (v := v)
    hb ha₀ (z := x) (by simpa using hx.1) (by simpa using hx.2) (by simpa using hY0) hR hh hhR n
  have hs := KernelSum.summable_wN_rpow (d := 4) (t := l) (by exact_mod_cast hl)
  refine Summable.of_norm_bounded ((hs.mul_left (chartConst l Mχ Mη σ m b CΦ)).mul_right
    (R⁻¹ * Real.exp (-(1 / (8 * σ ^ 2)) * (Real.log R - |(x : ℂ).im|) ^ 2))) fun n => ?_
  rw [norm_norm]
  refine (hKb n).trans_eq ?_
  rw [Real.rpow_neg (KernelSum.wN_pos n).le, Real.rpow_natCast, KernelSum.wN, div_eq_mul_inv]

/-- **K4: Fourier inversion on the off-centre chart.** For a cutoff `χ` supported in `[-c,c]⁴`,
`c < 2`, `l > 4`, and `ρ` living in `(-2,2)²`, the coefficients of Qiu's kernel resum at every
real angle `b < x < a₀` and every `v` to the cut-off kernel itself, `Kf(x, v; A, B) = K_x(v; A, B)`
(by `qiuKernelFn_eq_of_cutoff_eq_one`, `b_x(u) P(t - 4h) U(v)` where the cutoff is `1`). -/
theorem kernelResumOn_qiu (Φ : ℂ → E) (hΦ : DifferentiableOn ℂ Φ {w | 0 < w.re}) {CΦ : ℝ}
    (hΦb : ∀ w : ℂ, 0 < w.re → ‖Φ w‖ ≤ CΦ) {l : ℕ} (hl : 4 < l)
    {χ : (Fin 4 → ℝ) → ℂ} {η : ℝ → ℂ} (hχ : ContDiff ℝ l χ) (hη : ContDiff ℝ l η) {Mχ Mη : ℝ}
    (hMχ : ∀ i ≤ l, ∀ x, ‖iteratedFDeriv ℝ i χ x‖ ≤ Mχ)
    (hMη : ∀ i ≤ l, ∀ t, ‖iteratedFDeriv ℝ i η t‖ ≤ Mη) {c : ℝ} (hc : c < 2)
    (hχc : tsupport χ ⊆ cBox 4 c) (hηsupp : tsupport η ⊆ Icc (1 / 2) 2)
    {σ m : ℝ} (hσ : σ ≠ 0) {b a₀ : ℝ} (hb : 0 < b) (ha₀ : a₀ < π / 2)
    {Y0 : ℝ} (hY0 : 0 ≤ Y0) {h R : ℝ} (hR : 0 < R) (hh : 0 ≤ h)
    (hhR : 32 * h ≤ Real.sin b * Real.cos a₀ * Real.exp (-(2 * Y0)) * R)
    {ρ : ℝ × ℝ → ℝ} (hρs : ∀ A, ρ A ≠ 0 → |A.1| < 2 ∧ |A.2| < 2) :
    KernelResumOn (Ioo b a₀) ρ (qiuKernel Φ χ η σ m h R)
      (fun x v P => qiuKernelFn Φ χ η σ m h R x v (toFin4 P)) R := by
  have hχbox : tsupport χ ⊆ torusBox 4 := hχc.trans (subset_of_cBox hc)
  refine kernelResumOn_of_torus hρs hc fun x hx v _ => ⟨?_, ?_, ?_, fun n => rfl⟩
  · exact (kernelDerivBound_qiu Φ hΦ hΦb (σ := σ) (m := m) (v := v) hχ hη hMχ hMη hχbox hηsupp hb
      ha₀
      (z := x) (by simpa using hx.1.le) (by simpa using hx.2.le) (by simpa using hY0) hR hh
      hhR).contDiff.continuous
  · intro y hy
    apply hχc
    have h0 : cutoff χ η v h R y ≠ 0 := by
      intro h0
      apply hy
      simp [qiuKernelFn, kernelFn, h0]
    exact (tsupport_cutoff_subset χ η v h R (subset_tsupport _ h0)).1
  · exact summable_qiuKernel Φ hΦ hΦb hl hχ hη hMχ hMη hχbox hηsupp hσ hb ha₀ ⟨hx.1.le, hx.2.le⟩ hY0
      hR hh hhR

end Qiu

/-! ### Eq. `(two)` with Qiu's kernel -/

section Headline

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem chartConst_eq_mul (l : ℕ) (Mχ Mη σ m b NU : ℝ) :
    chartConst l Mχ Mη σ m b NU = NU * chartConst l Mχ Mη σ m b 1 := by
  unfold chartConst derivConst; ring

theorem chartConst_one_nonneg {l : ℕ} {Mχ Mη : ℝ} (hM : 0 ≤ Mχ * Mη) (σ m : ℝ) {b : ℝ}
    (hb : 0 < Real.sin b) : 0 ≤ chartConst l Mχ Mη σ m b 1 := by
  unfold chartConst
  refine mul_nonneg (pow_nonneg (le_max_of_le_left zero_le_one) _) (mul_nonneg ?_
    (weightConstL_nonneg σ m (by norm_num) _ l))
  exact derivConst_nonneg (mul_nonneg (by positivity) hM)
    (add_nonneg zero_le_one (one_div_nonneg.2 hb.le)) zero_le_one

/-- **Eq. `(two)` with Qiu's kernel** (Qiu `sec:two`, eqs. `(chart)`, `(kernel)`, `(kbound)`):
`OffCentreCharts.eq_two_of_cost_offCentre` with the kernel coefficients of Qiu's kernel at every
frame, height `k` and scale `R = 2^j` (cutoff data `χ`, `η`, step `h_{α,k,j}` with
`32 h ≤ sin b cos a₀ e^{-2(Y₀(k)-1)} 2^j`, bounded `U_{α,k,j}`), and the three kernel
hypotheses `hKz`, `hKv`, `hKb` discharged (`c = 1/(8σ²)`). Left: the `lem:cost` inputs and the
real-axis identity `hreal`. -/
theorem eq_two_of_cost_offCentre_qiu {Q : ℝ → ℂ} {μ b a₀ cs C C₀ C₁ K₀ : ℝ} {l : ℕ}
    (hμ : 1 ≤ μ) (hb0 : 0 < b) (ha₀π : a₀ < π / 2) (hb : -a₀ ≤ b) (hba : π / 4 < a₀ - b)
    (ha₀' : a₀ ≤ π / (2 * μ)) (hcs : 0 < cs) (hC : 0 < C) (hC₀ : 0 < C₀) (hl : 4 < l)
    (hK : 1 ≤ K₀ * Real.cos (μ * a₀) * (1 - Real.exp (-(2 * μ))))
    {Y₀ : ℕ → ℝ} (hY₀2 : ∀ k, 2 ≤ Y₀ k) (hY₀ : Tendsto Y₀ atTop atTop)
    {N : ℕ → ℕ} (hNK : ∀ k, K₀ * Real.exp (μ * Y₀ k) ≤ N k)
    {a : ℕ → ℝ} (ha : ∀ k, 0 < a k) (hlog : Tendsto (fun k => Real.log (a k) / Y₀ k) atTop (𝓝 0))
    (B : ℝ → H →L[ℂ] H →L[ℂ] ℂ) (hB : ∀ α, ‖B α‖ ≤ 1)
    (Dm Dp : ℝ → ℕ → ℤ → ℤ × ℤ → H →L[ℂ] H)
    (Wm Wp : ℝ → ℕ → ℤ → ℤ × ℤ → ℂ → H)
    (hWm : ∀ α k j, BlockInputs.CoeffDecay (Wm α k j) (π / (2 * μ)) (Y₀ k) C₀)
    (hWp : ∀ α k j, BlockInputs.CoeffDecay (Wp α k j) (π / (2 * μ)) (Y₀ k) C₀)
    (hcm : ∀ α k j, BlockInputs.CostRealInputW (Dm α k j) (Wm α k j) (π / (2 * μ)) (N k)
      (BlockInputs.costM C cs μ (Y₀ k) (a k) j) C₁)
    (hcp : ∀ α k j, BlockInputs.CostRealInputW (Dp α k j) (Wp α k j) (π / (2 * μ)) (N k)
      (BlockInputs.costM C cs μ (Y₀ k) (a k) j) C₁)
    (Φ : ℝ → ℕ → ℤ → ℂ → H →L[ℂ] H) (hΦ : ∀ α k j, DifferentiableOn ℂ (Φ α k j) {w | 0 < w.re})
    {CΦ : ℝ} (hΦb : ∀ α k j, ∀ w : ℂ, 0 < w.re → ‖Φ α k j w‖ ≤ CΦ)
    {χ : (Fin 4 → ℝ) → ℂ} {η : ℝ → ℂ} (hχ : ContDiff ℝ l χ) (hη : ContDiff ℝ l η) {Mχ Mη : ℝ}
    (hMχ : ∀ i ≤ l, ∀ x, ‖iteratedFDeriv ℝ i χ x‖ ≤ Mχ)
    (hMη : ∀ i ≤ l, ∀ t, ‖iteratedFDeriv ℝ i η t‖ ≤ Mη)
    (hχbox : tsupport χ ⊆ torusBox 4) (hηsupp : tsupport η ⊆ Icc (1 / 2) 2)
    {σ m : ℝ} (hσ : σ ≠ 0) (h : ℝ → ℕ → ℤ → ℝ) (hh : ∀ α k j, 0 ≤ h α k j)
    (hhR : ∀ α k j, 32 * h α k j ≤
      Real.sin b * Real.cos a₀ * Real.exp (-(2 * (Y₀ k - 1))) * (2 : ℝ) ^ j)
    (hreal : ∀ α ∈ OddOrder.frames, ∀ k, ∀ x ∈ Ioo b a₀,
      ∑' j : ℤ, BlockCost.blockFn (B α) (BlockInputs.edge (Dm α k j) (Wm α k j))
        (BlockInputs.edge (Dp α k j) (Wp α k j))
        (qiuKernel (Φ α k j) χ η σ m (h α k j) ((2 : ℝ) ^ j)) ((2 : ℝ) ^ j) x = Q (α + x)) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ (∀ x : ℝ, F x = Q x) ∧
      ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ k in atTop, ∀ θ : ℂ, |θ.im| = Y₀ k - 2 →
        ‖F θ‖ ≤ Real.exp ((4 * μ + ε k) * (Y₀ k - 2)) := by
  have hsb : 0 < Real.sin b := Real.sin_pos_of_pos_of_lt_pi hb0 (by linarith [Real.pi_pos])
  have hM : 0 ≤ Mχ * Mη := mul_nonneg ((norm_nonneg _).trans (hMχ 0 (Nat.zero_le _) 0))
    ((norm_nonneg _).trans (hMη 0 (Nat.zero_le _) 0))
  have hc1 := chartConst_one_nonneg (l := l) hM σ m hsb
  have hNU : 0 ≤ CΦ := (norm_nonneg _).trans (hΦb 0 0 0 1 (by simp))
  have hC₄ : 0 < chartConst l Mχ Mη σ m b CΦ + 1 := by
    rw [chartConst_eq_mul]; positivity
  have hR : ∀ j : ℤ, (0 : ℝ) < (2 : ℝ) ^ j := fun j => zpow_pos two_pos j
  refine eq_two_of_cost_offCentre (c := 1 / (8 * σ ^ 2))
    (C₄ := chartConst l Mχ Mη σ m b CΦ + 1) hμ hb hba ha₀' hcs (by positivity) hC hC₀ hC₄ hl hK
    hY₀2 hY₀ hNK ha hlog B hB Dm Dp Wm Wp
    (fun α k j => qiuKernel (Φ α k j) χ η σ m (h α k j) ((2 : ℝ) ^ j)) hWm hWp hcm hcp
    (fun α k j n v _ => differentiableOn_qiuKernel (Φ α k j) (hΦ α k j) (hΦb α k j) hχ hη hMχ hMη
      hχbox hηsupp hσ hb0
      ha₀π (hR j) (hh α k j) (hhR α k j) n)
    (fun α k j n z hz => by
      obtain ⟨h0, h1, h2⟩ := offRect_facts hz
      exact (continuous_qiuKernel (Φ α k j) (hΦ α k j) (hΦb α k j) hχ hη hMχ hMη hχbox hηsupp hσ hb0
        ha₀π h0 h1 h2
        (hR j) (hh α k j) (hhR α k j) n).continuousOn)
    (fun α k j n z hz v _ => ?_) hreal
  obtain ⟨h0, h1, h2⟩ := offRect_facts hz
  refine (kbound_qiuKernel (Φ α k j) (hΦ α k j) (hΦb α k j) hχ hη hMχ hMη hχbox hηsupp hσ hb0 ha₀π
    h0 h1 h2 (hR j) (hh α k j) (hhR α k j) n).trans ?_
  have hR0 := hR j
  gcongr
  linarith

end Headline

end StatMech.Ising.Scaling.KernelWiring
