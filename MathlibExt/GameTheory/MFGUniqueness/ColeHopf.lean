/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib
public import MathlibExt.GameTheory.MeanFieldGameSystem
public import MathlibExt.GameTheory.MFGUniqueness.TimeIdentity
public import MathlibExt.GameTheory.MFGUniqueness.Averaging

/-!
# The Cole–Hopf density `ψ = m e^{u/2}` of a classical MFG solution, and its Gaussian bound

Rung V1 of the unconditional route. For a classical solution `(u, m)` of the mean field game
system put `ψ := m e^{u/2}`. Pointwise (only the chain and product rules at a point are used),
`∂ₜψ = Δψ - (F/2) ψ` on `ℝᵈ × (0, T)` (`colePsi_deriv_time`), so with `λ = C₀/2` and
`F ≥ -C₀` the function `z = e^{-λt} ψ ≥ 0` is a pointwise subsolution of the heat equation,
`∂ₜz ≤ Δz`. Clamping the time argument to `[0, T]` makes `z` continuous on all of
`ℝᵈ × ℝ`, and `∫ m(·, t) = 1` gives `∫₀^{T'} ∫ z < ∞`. Then `le_initTerm` (rung V3) applies on
every `[0, T']` with `T' < T`:

  `e^{-λt} ψ(x, t) ≤ (Γ_t * ψ(·, 0))(x)` for `0 < t < T` (`colePsi_le_initTerm`).

The initial density is bounded (`bounded_of_holder_integral`: Hölder + `∫ m₀ = 1`), which is the
bound on `z(·, 0)` that `le_initTerm` needs.
-/

@[expose] public section

open Real Set Filter Topology MeasureTheory
open MathlibExt.Probability.FokkerPlanck MathlibExt.GameTheory.MeanFieldGameSystem
open scoped ENNReal

namespace MathlibExt.GameTheory.MFGUniqueness

variable {d : ℕ}

/-! ### Pointwise algebra at a fixed time -/

/-- `M e^{U/2}`. -/
noncomputable def mulHalfExp (U M : (Fin d → ℝ) → ℝ) (y : Fin d → ℝ) : ℝ :=
  M y * Real.exp (U y / 2)

theorem hasFDerivAt_mulHalfExp {U M : (Fin d → ℝ) → ℝ} {y : Fin d → ℝ}
    (hU : DifferentiableAt ℝ U y) (hM : DifferentiableAt ℝ M y) :
    HasFDerivAt (mulHalfExp U M)
      (M y • (Real.exp (U y / 2) • ((1 / 2 : ℝ) • fderiv ℝ U y)) +
        Real.exp (U y / 2) • fderiv ℝ M y) y := by
  have hE : HasFDerivAt (fun y => Real.exp (U y / 2))
      (Real.exp (U y / 2) • ((1 / 2 : ℝ) • fderiv ℝ U y)) y := by
    have h1 : HasFDerivAt (fun y => U y / 2) ((1 / 2 : ℝ) • fderiv ℝ U y) y := by
      have := hU.hasFDerivAt.const_smul (1 / 2 : ℝ)
      refine this.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
      simp [smul_eq_mul]; ring
    exact h1.exp
  exact hM.hasFDerivAt.mul hE

theorem pderiv_mulHalfExp {U M : (Fin d → ℝ) → ℝ} {y : Fin d → ℝ} (i : Fin d)
    (hU : DifferentiableAt ℝ U y) (hM : DifferentiableAt ℝ M y) :
    pderiv i (mulHalfExp U M) y =
      Real.exp (U y / 2) * (pderiv i M y + M y * pderiv i U y / 2) := by
  rw [pderiv, (hasFDerivAt_mulHalfExp hU hM).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, pderiv]
  ring

theorem pderiv_mulHalfExp_fun {U M : (Fin d → ℝ) → ℝ} (i : Fin d)
    (hU : Differentiable ℝ U) (hM : Differentiable ℝ M) :
    pderiv i (mulHalfExp U M) = fun y =>
      Real.exp (U y / 2) * (pderiv i M y + M y * pderiv i U y / 2) :=
  funext fun y => pderiv_mulHalfExp i (hU y) (hM y)

theorem contDiff_mulHalfExp {U M : (Fin d → ℝ) → ℝ} {k : WithTop ℕ∞}
    (hU : ContDiff ℝ k U) (hM : ContDiff ℝ k M) : ContDiff ℝ k (mulHalfExp U M) :=
  hM.mul ((hU.div_const 2).exp)

/-- Product rule for `pderiv`. -/
theorem pderiv_mul' {f g : (Fin d → ℝ) → ℝ} {y : Fin d → ℝ} (i : Fin d)
    (hf : DifferentiableAt ℝ f y) (hg : DifferentiableAt ℝ g y) :
    pderiv i (fun y => f y * g y) y = pderiv i f y * g y + f y * pderiv i g y := by
  simp only [pderiv, fderiv_fun_mul hf hg, add_apply,
    smul_apply, smul_eq_mul]
  ring

/-- Second partials of `M e^{U/2}`. -/
theorem pderiv_pderiv_mulHalfExp {U M : (Fin d → ℝ) → ℝ} (hU : ContDiff ℝ 2 U)
    (hM : ContDiff ℝ 2 M) (i : Fin d) (x : Fin d → ℝ) :
    pderiv i (pderiv i (mulHalfExp U M)) x =
      Real.exp (U x / 2) * (pderiv i (pderiv i M) x + pderiv i M x * pderiv i U x +
        M x * pderiv i U x ^ 2 / 4 + M x * pderiv i (pderiv i U) x / 2) := by
  have hU1 : Differentiable ℝ U := hU.differentiable (by norm_num)
  have hM1 : Differentiable ℝ M := hM.differentiable (by norm_num)
  have hUi : Differentiable ℝ (pderiv i U) :=
    (contDiff_pderiv (n := 1) i hU).differentiable (by norm_num)
  have hMi : Differentiable ℝ (pderiv i M) :=
    (contDiff_pderiv (n := 1) i hM).differentiable (by norm_num)
  have hE : Differentiable ℝ (fun y => Real.exp (U y / 2)) := by fun_prop
  rw [pderiv_mulHalfExp_fun i hU1 hM1]
  have hA : Differentiable ℝ (fun y => pderiv i M y + M y * pderiv i U y / 2) :=
    by fun_prop
  rw [pderiv_mul' i (hE x) (hA x)]
  have hEd : pderiv i (fun y => Real.exp (U y / 2)) x =
      Real.exp (U x / 2) * (pderiv i U x / 2) := by
    have h1 : (fun y => Real.exp (U y / 2)) = mulHalfExp U (fun _ => (1 : ℝ)) := by
      funext y; simp [mulHalfExp]
    rw [h1, pderiv_mulHalfExp i (hU1 x) (differentiableAt_const _)]
    simp [pderiv]
  have hAd : pderiv i (fun y => pderiv i M y + M y * pderiv i U y / 2) x =
      pderiv i (pderiv i M) x + (pderiv i M x * pderiv i U x +
        M x * pderiv i (pderiv i U) x) / 2 := by
    have h1 : (fun y => pderiv i M y + M y * pderiv i U y / 2) =
        fun y => pderiv i M y + (1 / 2 : ℝ) * (M y * pderiv i U y) := by
      funext y; ring
    have hMU : DifferentiableAt ℝ (fun y => M y * pderiv i U y) x := (hM1 x).mul (hUi x)
    rw [h1, pderiv_add' i (hMi x) (hMU.const_mul _), pderiv_const_mul' i _ hMU,
      pderiv_mul' i (hM1 x) (hUi x)]
    ring
  rw [hEd, hAd]
  ring

/-- `Δ(M e^{U/2}) = e^{U/2} (ΔM + ∇M·∇U + M |∇U|²/4 + M ΔU/2)`. -/
theorem lap_mulHalfExp {U M : (Fin d → ℝ) → ℝ} (hU : ContDiff ℝ 2 U) (hM : ContDiff ℝ 2 M)
    (x : Fin d → ℝ) :
    divergence (grad (mulHalfExp U M)) x =
      Real.exp (U x / 2) * (divergence (grad M) x + ∑ i, pderiv i M x * pderiv i U x +
        M x * (∑ i, grad U x i ^ 2) / 4 + M x * divergence (grad U) x / 2) := by
  simp only [divergence, grad]
  simp_rw [pderiv_pderiv_mulHalfExp hU hM]
  rw [← Finset.mul_sum]
  congr 1
  simp only [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_div]

/-- The Fokker–Planck operator with drift `-∇U`, expanded. -/
theorem fokkerPlanckOp_neg_grad {U M : (Fin d → ℝ) → ℝ} (hU : ContDiff ℝ 2 U)
    (hM : ContDiff ℝ 2 M) (x : Fin d → ℝ) :
    fokkerPlanckOp 1 (fun y => -grad U y) M x =
      divergence (grad M) x + ∑ i, pderiv i M x * pderiv i U x +
        M x * divergence (grad U) x := by
  have hU1 : Differentiable ℝ U := hU.differentiable (by norm_num)
  have hM1 : Differentiable ℝ M := hM.differentiable (by norm_num)
  have hUi : ∀ i, Differentiable ℝ (pderiv i U) := fun i =>
    (contDiff_pderiv (n := 1) i hU).differentiable (by norm_num)
  have hMi : ∀ i, Differentiable ℝ (pderiv i M) := fun i =>
    (contDiff_pderiv (n := 1) i hM).differentiable (by norm_num)
  simp only [fokkerPlanckOp, divergence, grad]
  simp_rw [flux_neg_grad_apply]
  rw [← Finset.sum_neg_distrib]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : pderiv i (fun y => -(pderiv i U y * M y) - pderiv i M y) x =
      -(pderiv i (pderiv i U) x * M x + pderiv i U x * pderiv i M x) -
        pderiv i (pderiv i M) x := by
    have ha := hUi i
    have hb := hMi i
    generalize pderiv i U = a at ha ⊢
    generalize hbd : pderiv i M = b at hb ⊢
    have H := (((ha x).hasFDerivAt.mul (hM1 x).hasFDerivAt).neg.sub (hb x).hasFDerivAt)
    simp only [pderiv]
    rw [show (fun y => -(a y * M y) - b y) = -(a * M) - b from rfl, H.fderiv]
    simp only [sub_apply, neg_apply, add_apply, smul_apply, smul_eq_mul]
    rw [← hbd, pderiv]
    ring
  rw [h1]
  ring

/-- **Cole–Hopf identity at a point**: if `∂ₜm = FP(m)` and `∂ₜu = -Δu + |∇u|²/2 - f`, then
`∂ₜ(m e^{u/2}) = Δ(m e^{u/2}) - (f/2) m e^{u/2}`. -/
theorem coleHopf_algebra {U M : (Fin d → ℝ) → ℝ} (hU : ContDiff ℝ 2 U) (hM : ContDiff ℝ 2 M)
    (x : Fin d → ℝ) (ut mt f : ℝ)
    (hu : -ut - divergence (grad U) x + (∑ i, grad U x i ^ 2) / 2 = f)
    (hm : mt = fokkerPlanckOp 1 (fun y => -grad U y) M x) :
    mt * Real.exp (U x / 2) + M x * (Real.exp (U x / 2) * (ut / 2)) =
      divergence (grad (mulHalfExp U M)) x - f / 2 * mulHalfExp U M x := by
  rw [lap_mulHalfExp hU hM, hm, fokkerPlanckOp_neg_grad hU hM, mulHalfExp, ← hu]
  ring

/-- `Δ(c f) = c Δf` for a `C²` function. -/
theorem lap_const_mul {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (c : ℝ) (x : Fin d → ℝ) :
    divergence (grad fun y => c * f y) x = c * divergence (grad f) x := by
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hfi : ∀ i, Differentiable ℝ (pderiv i f) := fun i =>
    (contDiff_pderiv (n := 1) i hf).differentiable (by norm_num)
  simp only [divergence, grad, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : pderiv i (fun y => c * f y) = fun y => c * pderiv i f y :=
    funext fun y => pderiv_const_mul' i c (hf1 y)
  rw [h1, pderiv_const_mul' i c (hfi i x)]

/-- A `C²` function is `Reg2` at every point. -/
theorem reg2_of_contDiff {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (x : Fin d → ℝ) :
    Reg2 f x :=
  ⟨Eventually.of_forall fun y => hf.differentiable (by norm_num) y, fun k =>
    (contDiff_pderiv (n := 1) k hf).differentiable (by norm_num) x⟩

/-! ### The Cole–Hopf density of a solution -/

/-- `ψ = m e^{u/2}`. -/
noncomputable def colePsi (u m : (Fin d → ℝ) → ℝ → ℝ) (x : Fin d → ℝ) (t : ℝ) : ℝ :=
  m x t * Real.exp (u x t / 2)

/-- Time clamped to `[0, T]`. -/
noncomputable def clampT (T s : ℝ) : ℝ := max 0 (min s T)

lemma clampT_mem {T : ℝ} (hT : 0 ≤ T) (s : ℝ) : clampT T s ∈ Icc 0 T :=
  ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩

lemma clampT_of_mem {T s : ℝ} (hs : s ∈ Icc 0 T) : clampT T s = s := by
  simp [clampT, min_eq_left hs.2, max_eq_right hs.1]

lemma continuous_clampT (T : ℝ) : Continuous (clampT T) := by
  unfold clampT; fun_prop

/-- `z = e^{-λt} ψ`, with the time clamped to `[0, T]` so that `z` is defined and continuous on
all of `ℝᵈ × ℝ`. -/
noncomputable def coleZ (lam T : ℝ) (u m : (Fin d → ℝ) → ℝ → ℝ) (x : Fin d → ℝ) (s : ℝ) : ℝ :=
  Real.exp (-lam * clampT T s) * colePsi u m x (clampT T s)

lemma coleZ_of_mem {lam T : ℝ} {u m : (Fin d → ℝ) → ℝ → ℝ} {x : Fin d → ℝ} {s : ℝ}
    (hs : s ∈ Icc 0 T) : coleZ lam T u m x s = Real.exp (-lam * s) * colePsi u m x s := by
  simp [coleZ, clampT_of_mem hs]

section Sol

variable {F G : (Fin d → ℝ) → ProbabilityMeasure (Fin d → ℝ) → ℝ} {m₀ : (Fin d → ℝ) → ℝ}
  {T : ℝ} {u m : (Fin d → ℝ) → ℝ → ℝ} {μ : ℝ → ProbabilityMeasure (Fin d → ℝ)}

theorem coleZ_nonneg (h : IsMFGClassicalSolution F G m₀ T u m μ) (hT : 0 ≤ T) (lam : ℝ)
    (x : Fin d → ℝ) (s : ℝ) : 0 ≤ coleZ lam T u m x s :=
  mul_nonneg (Real.exp_pos _).le
    (mul_nonneg ((h.2.2.2.2.1 _ (clampT_mem hT s)).1 x) (Real.exp_pos _).le)

theorem continuous_coleZ (h : IsMFGClassicalSolution F G m₀ T u m μ) (hT : 0 ≤ T) (lam : ℝ) :
    Continuous fun q : (Fin d → ℝ) × ℝ => coleZ lam T u m q.1 q.2 := by
  have hu := h.1
  have hm := h.2.1
  have hpsi : ContinuousOn (fun q : (Fin d → ℝ) × ℝ => colePsi u m q.1 q.2) (univ ×ˢ Icc 0 T) :=
    hm.mul ((hu.div_const 2).rexp)
  have hc : Continuous fun q : (Fin d → ℝ) × ℝ => (q.1, clampT T q.2) := by
    have := continuous_clampT T; fun_prop
  have hmaps : ∀ q : (Fin d → ℝ) × ℝ, (q.1, clampT T q.2) ∈ univ ×ˢ Icc 0 T :=
    fun q => ⟨mem_univ _, clampT_mem hT _⟩
  have h2 := hpsi.comp_continuous hc hmaps
  have h3 : Continuous fun q : (Fin d → ℝ) × ℝ => Real.exp (-lam * clampT T q.2) := by
    have := continuous_clampT T; fun_prop
  exact h3.mul h2

/-- At an interior time, `z(·, t)` is `C²`. -/
theorem contDiff_coleZ_space (h : IsMFGClassicalSolution F G m₀ T u m μ) (lam : ℝ) {t : ℝ}
    (ht : t ∈ Ioo 0 T) :
    ContDiff ℝ 2 (fun y => coleZ lam T u m y t) := by
  have hts : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
  have : (fun y => coleZ lam T u m y t) =
      fun y => Real.exp (-lam * t) * mulHalfExp (fun y => u y t) (fun y => m y t) y := by
    funext y; rw [coleZ_of_mem hts]; rfl
  rw [this]
  exact contDiff_const.mul (contDiff_mulHalfExp (h.2.2.1 t ht).1 (h.2.2.1 t ht).2)

/-- The time derivative of `z` at an interior time. -/
theorem hasDerivAt_coleZ_time (h : IsMFGClassicalSolution F G m₀ T u m μ) (lam : ℝ)
    (x : Fin d → ℝ) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (coleZ lam T u m x)
      (Real.exp (-lam * t) * (deriv (m x) t * Real.exp (u x t / 2) +
          m x t * (Real.exp (u x t / 2) * (deriv (u x) t / 2))) -
        lam * (Real.exp (-lam * t) * colePsi u m x t)) t := by
  have hev : coleZ lam T u m x =ᶠ[𝓝 t] fun s => Real.exp (-lam * s) * colePsi u m x s := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact coleZ_of_mem (Ioo_subset_Icc_self hs)
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have hE : HasDerivAt (fun s => Real.exp (-lam * s)) (Real.exp (-lam * t) * (-lam)) t := by
    have := ((hasDerivAt_id t).const_mul (-lam)).exp
    simpa using this
  have hU : HasDerivAt (fun s => Real.exp (u x s / 2))
      (Real.exp (u x t / 2) * (deriv (u x) t / 2)) t :=
    ((sol_hasDerivAt_u h x ht).div_const 2).exp
  have hP : HasDerivAt (colePsi u m x)
      (deriv (m x) t * Real.exp (u x t / 2) + m x t * (Real.exp (u x t / 2) *
        (deriv (u x) t / 2))) t :=
    (sol_hasDerivAt_m h x ht).mul hU
  convert hE.mul hP using 1
  ring

/-- **The Cole–Hopf equation**: `∂ₜψ = Δψ - (F/2) ψ`, in the form for `z = e^{-λt}ψ`:
`∂ₜz = Δz - (λ + F/2) z`. -/
theorem deriv_coleZ_eq (h : IsMFGClassicalSolution F G m₀ T u m μ) (lam : ℝ)
    (x : Fin d → ℝ) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    deriv (coleZ lam T u m x) t =
      divergence (grad fun y => coleZ lam T u m y t) x -
        (lam + F x (μ t) / 2) * coleZ lam T u m x t := by
  have hts : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
  rw [(hasDerivAt_coleZ_time h lam x ht).deriv]
  have hfun : (fun y => coleZ lam T u m y t) =
      fun y => Real.exp (-lam * t) * mulHalfExp (fun y => u y t) (fun y => m y t) y := by
    funext y; rw [coleZ_of_mem hts]; rfl
  have hU := (h.2.2.1 t ht).1
  have hM := (h.2.2.1 t ht).2
  rw [hfun, lap_const_mul (contDiff_mulHalfExp hU hM), coleZ_of_mem hts]
  have key := coleHopf_algebra hU hM x (deriv (u x) t) (deriv (m x) t) (F x (μ t))
    (h.2.2.2.2.2.1 t ht x) (h.2.2.2.2.2.2.1 t ht x)
  rw [key]
  simp only [colePsi, mulHalfExp]
  ring

/-- `z = e^{-λt} ψ` is a pointwise subsolution of the heat equation when `λ + F/2 ≥ 0`. -/
theorem deriv_coleZ_le (h : IsMFGClassicalSolution F G m₀ T u m μ) (hT : 0 ≤ T) {lam : ℝ}
    (hlam : ∀ x, ∀ t ∈ Ioo 0 T, 0 ≤ lam + F x (μ t) / 2)
    (x : Fin d → ℝ) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    deriv (coleZ lam T u m x) t ≤ divergence (grad fun y => coleZ lam T u m y t) x := by
  rw [deriv_coleZ_eq h lam x ht]
  have := mul_nonneg (hlam x t ht) (coleZ_nonneg h hT lam x t)
  linarith

/-- `∫ m(·, t) = 1` as a lower integral. -/
theorem lintegral_sol_m (h : IsMFGClassicalSolution F G m₀ T u m μ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∫⁻ x, ENNReal.ofReal (m x t) = 1 := by
  have h1 := (h.2.2.2.2.1 t ht).2.1
  have h2 : (μ t : Measure (Fin d → ℝ)) univ = 1 := measure_univ
  rw [h1, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h2
  exact h2

/-- `z ≤ e^{B/2} m` on `[0, T]` when `λ ≥ 0` and `|u| ≤ B`. -/
theorem coleZ_le (h : IsMFGClassicalSolution F G m₀ T u m μ) {lam : ℝ} (hlam : 0 ≤ lam) {B : ℝ}
    (hB : ∀ x, ∀ t ∈ Icc 0 T, |u x t| ≤ B) (x : Fin d → ℝ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    coleZ lam T u m x t ≤ Real.exp (B / 2) * m x t := by
  rw [coleZ_of_mem ht, colePsi]
  have hm := (h.2.2.2.2.1 t ht).1 x
  have h1 : Real.exp (-lam * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [ht.1])
  have h2 : Real.exp (u x t / 2) ≤ Real.exp (B / 2) :=
    Real.exp_le_exp.2 (by linarith [(abs_le.1 (hB x t ht)).2])
  calc Real.exp (-lam * t) * (m x t * Real.exp (u x t / 2))
      ≤ 1 * (m x t * Real.exp (B / 2)) := by
        gcongr
    _ = Real.exp (B / 2) * m x t := by ring

/-- `∫₀^{T'} ∫ z < ∞`. -/
theorem integrableOn_coleZ (h : IsMFGClassicalSolution F G m₀ T u m μ) (hT : 0 ≤ T) {lam : ℝ}
    (hlam : 0 ≤ lam) {B : ℝ} (hB : ∀ x, ∀ t ∈ Icc 0 T, |u x t| ≤ B) {T' : ℝ} (hT' : T' ≤ T) :
    IntegrableOn (fun q : (Fin d → ℝ) × ℝ => coleZ lam T u m q.1 q.2) (univ ×ˢ Icc 0 T') := by
  have hc := continuous_coleZ h hT lam
  refine ⟨hc.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun q => coleZ_nonneg h hT lam _ _)]
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod_symm _ (hc.measurable.ennreal_ofReal.aemeasurable)]
  have hin : ∀ t ∈ Icc 0 T', ∫⁻ x in univ, ENNReal.ofReal (coleZ lam T u m x t) ≤
      ENNReal.ofReal (Real.exp (B / 2)) := by
    intro t ht
    have ht' : t ∈ Icc 0 T := ⟨ht.1, ht.2.trans hT'⟩
    rw [Measure.restrict_univ]
    calc ∫⁻ x, ENNReal.ofReal (coleZ lam T u m x t)
        ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (B / 2)) * ENNReal.ofReal (m x t) := by
          refine lintegral_mono fun x => ?_
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
          exact ENNReal.ofReal_le_ofReal (coleZ_le h hlam hB x ht')
      _ = ENNReal.ofReal (Real.exp (B / 2)) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_sol_m h ht', mul_one]
  calc ∫⁻ t in Icc 0 T', ∫⁻ x in univ, ENNReal.ofReal (coleZ lam T u m x t)
      ≤ ∫⁻ t in Icc 0 T', ENNReal.ofReal (Real.exp (B / 2)) :=
        setLIntegral_mono' measurableSet_Icc hin
    _ < ∞ := by
        rw [setLIntegral_const]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simp)

end Sol

/-! ### Bounded initial density -/

/-- A nonnegative Hölder function with `∫ m₀ = 1` is bounded: `m₀ ≤ |C| + 1`. -/
theorem le_of_holder_integral {m₀ : (Fin d → ℝ) → ℝ} (h0 : ∀ x, 0 ≤ m₀ x)
    (hint : ∫ x, m₀ x = 1) {α C : ℝ} (hα : 0 < α)
    (hC : ∀ x y, |m₀ x - m₀ y| ≤ C * ‖x - y‖ ^ α) (x : Fin d → ℝ) : m₀ x ≤ |C| + 1 := by
  by_contra hcon
  push Not at hcon
  have hI : Integrable m₀ := Integrable.of_integral_ne_zero (by rw [hint]; norm_num)
  set a := m₀ x - |C| with ha
  have hlow : ∀ y ∈ Metric.ball x 1, a ≤ m₀ y := by
    intro y hy
    have hy1 : ‖y - x‖ < 1 := by simpa [dist_eq_norm] using hy
    have hp : ‖x - y‖ ^ α ≤ 1 := by
      rw [norm_sub_rev]
      exact Real.rpow_le_one (norm_nonneg _) hy1.le hα.le
    have hp0 : 0 ≤ ‖x - y‖ ^ α := Real.rpow_nonneg (norm_nonneg _) _
    have h1 := hC x y
    have h2 : C * ‖x - y‖ ^ α ≤ |C| := by
      calc C * ‖x - y‖ ^ α ≤ |C| * ‖x - y‖ ^ α := by gcongr; exact le_abs_self C
        _ ≤ |C| * 1 := by gcongr
        _ = |C| := mul_one _
    have := (abs_le.1 h1).2
    linarith
  have hvol : (volume : Measure (Fin d → ℝ)) (Metric.ball x 1) =
      ENNReal.ofReal ((2 * 1) ^ d) := by
    rw [Real.volume_pi_ball x one_pos, Fintype.card_fin]
  have hvolr : (volume : Measure (Fin d → ℝ)).real (Metric.ball x 1) = 2 ^ d := by
    rw [Measure.real, hvol, ENNReal.toReal_ofReal (by positivity)]; norm_num
  have h1 : a * (volume : Measure (Fin d → ℝ)).real (Metric.ball x 1) ≤
      ∫ y in Metric.ball x 1, m₀ y :=
    setIntegral_ge_of_const_le_real Metric.isOpen_ball.measurableSet
      (by rw [hvol]; exact ENNReal.ofReal_ne_top) hlow hI.integrableOn
  have h2 : ∫ y in Metric.ball x 1, m₀ y ≤ ∫ y, m₀ y :=
    setIntegral_le_integral hI (ae_of_all _ h0)
  rw [hvolr, hint] at *
  have h3 : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
  nlinarith

/-! ### The Gaussian upper bound for `ψ` -/

/-- **Gaussian upper bound for the Cole–Hopf density** (rung V1 = U4_SCOPE Step A for a classical
MFG solution): with `F ≥ -C₀`, `|u| ≤ B` and `m₀ ≤ M₀`,
`e^{-C₀ t/2} ψ(x, t) ≤ (Γ_t * ψ(·, 0))(x)` for `0 < t < T`. -/
theorem colePsi_le_initTerm {n : ℕ}
    {F G : (Fin (n + 1) → ℝ) → ProbabilityMeasure (Fin (n + 1) → ℝ) → ℝ}
    {m₀ : (Fin (n + 1) → ℝ) → ℝ} {T : ℝ} {u m : (Fin (n + 1) → ℝ) → ℝ → ℝ}
    {μ : ℝ → ProbabilityMeasure (Fin (n + 1) → ℝ)}
    (h : IsMFGClassicalSolution F G m₀ T u m μ) (hT : 0 < T) {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hF : ∀ x, ∀ t ∈ Ioo 0 T, -C₀ ≤ F x (μ t)) {B : ℝ}
    (hB : ∀ x, ∀ t ∈ Icc 0 T, |u x t| ≤ B) {M₀ : ℝ} (hm₀ : ∀ y, m₀ y ≤ M₀) :
    ∀ x, ∀ t ∈ Ioo 0 T,
      Real.exp (-(C₀ / 2) * t) * colePsi u m x t ≤ initTerm (fun y => colePsi u m y 0) x t := by
  intro x t ht
  set T' := (t + T) / 2 with hT'
  have hT'T : T' ≤ T := by rw [hT']; linarith [ht.2]
  have hT'pos : 0 < T' := by rw [hT']; linarith [ht.1]
  have hsub : ∀ s ∈ Ioc 0 T', s ∈ Ioo 0 T := fun s hs =>
    ⟨hs.1, lt_of_le_of_lt hs.2 (by rw [hT']; linarith [ht.2])⟩
  have hlam : (0 : ℝ) ≤ C₀ / 2 := by linarith
  have hc := continuous_coleZ h hT.le (C₀ / 2)
  have h0 : ∀ y, coleZ (C₀ / 2) T u m y 0 = colePsi u m y 0 := by
    intro y; rw [coleZ_of_mem ⟨le_rfl, hT.le⟩]; simp
  have hM : ∀ y, |coleZ (C₀ / 2) T u m y 0| ≤ M₀ * Real.exp (B / 2) := by
    intro y
    rw [abs_of_nonneg (coleZ_nonneg h hT.le _ _ _), h0, colePsi, h.2.2.2.2.2.2.2.1 y]
    have hm0 : 0 ≤ m₀ y := by
      rw [← h.2.2.2.2.2.2.2.1 y]; exact (h.2.2.2.2.1 0 ⟨le_rfl, hT.le⟩).1 y
    have h2 : Real.exp (u y 0 / 2) ≤ Real.exp (B / 2) :=
      Real.exp_le_exp.2 (by linarith [(abs_le.1 (hB y 0 ⟨le_rfl, hT.le⟩)).2])
    exact mul_le_mul (hm₀ y) h2 (Real.exp_pos _).le (hm0.trans (hm₀ y))
  have key := le_initTerm (T := T') (z := coleZ (C₀ / 2) T u m) hT'pos
    (coleZ_nonneg h hT.le _) hc.measurable hc.continuousOn
    (fun y s hs => reg2_of_contDiff (contDiff_coleZ_space h _ (hsub s hs)) y)
    (fun y s hs => (hasDerivAt_coleZ_time h _ y (hsub s hs)).differentiableAt)
    (fun y s hs => deriv_coleZ_le h hT.le
      (fun x' t' ht' => by linarith [hF x' t' ht']) y (hsub s hs))
    (integrableOn_coleZ h hT.le hlam hB hT'T) hM x t ⟨ht.1, by rw [hT']; linarith [ht.2]⟩
  rw [coleZ_of_mem (Ioo_subset_Icc_self ht)] at key
  simpa only [h0] using key

/-- `colePsi_le_initTerm` from the hypotheses of the Wanted statement
(`MeanFieldGameSystemWanted.isMFGClassicalSolution_unique`), verbatim: `hFb`, `hm₀`, `hbd`. -/
theorem colePsi_le_initTerm_of_wanted {n : ℕ}
    {F G : (Fin (n + 1) → ℝ) → ProbabilityMeasure (Fin (n + 1) → ℝ) → ℝ}
    {m₀ : (Fin (n + 1) → ℝ) → ℝ} {T : ℝ} {u m : (Fin (n + 1) → ℝ) → ℝ → ℝ}
    {μ : ℝ → ProbabilityMeasure (Fin (n + 1) → ℝ)}
    (h : IsMFGClassicalSolution F G m₀ T u m μ) (hT : 0 < T) (C₀ : ℝ)
    (hFb : ∀ x (μ : ProbabilityMeasure (Fin (n + 1) → ℝ)),
      Integrable (fun y => ‖y‖) (μ : Measure (Fin (n + 1) → ℝ)) → |F x μ| ≤ C₀)
    (hm₀ : (∀ x, 0 ≤ m₀ x) ∧ ∫ x, m₀ x = 1 ∧
      (∃ α ∈ Ioc (0 : ℝ) 1, ∃ C, ∀ x y, |m₀ x - m₀ y| ≤ C * ‖x - y‖ ^ α) ∧
      Integrable (fun x => ‖x‖ ^ 2 * m₀ x))
    (hbd : ∃ B, ∀ x, (∀ t ∈ Icc 0 T, |u x t| ≤ B) ∧
      ∀ t ∈ Ioo 0 T, ‖grad (fun y => u y t) x‖ ≤ B) :
    ∀ x, ∀ t ∈ Ioo 0 T,
      Real.exp (-(C₀ / 2) * t) * colePsi u m x t ≤ initTerm (fun y => colePsi u m y 0) x t := by
  obtain ⟨B, hB⟩ := hbd
  obtain ⟨h0, hint, ⟨α, hα, C, hC⟩, -⟩ := hm₀
  have hFt : ∀ x, ∀ t ∈ Ioo 0 T, |F x (μ t)| ≤ C₀ := fun x t ht =>
    hFb x (μ t) (h.2.2.2.2.1 t (Ioo_subset_Icc_self ht)).2.2
  have hC₀ : 0 ≤ C₀ :=
    (abs_nonneg _).trans (hFt 0 (T / 2) ⟨by linarith, by linarith⟩)
  exact colePsi_le_initTerm h hT hC₀ (fun x t ht => (abs_le.1 (hFt x t ht)).1)
    (fun x t ht => (hB x).1 t ht) (le_of_holder_integral h0 hint hα.1 hC)

end MathlibExt.GameTheory.MFGUniqueness
