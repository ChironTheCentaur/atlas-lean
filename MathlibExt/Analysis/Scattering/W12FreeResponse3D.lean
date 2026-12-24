/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.W12MollifiedIdentity3D
public import MathlibExt.Analysis.Scattering.HabermanBrownWronskian3D
public import MathlibExt.Analysis.Scattering.HabermanLogRatioTest3D

/-!
# The free response for harmonic tests (RC1 rung 1a, part 2)

Chen–Jiang–Liu–Tao, arXiv:2612.17170v3, Proposition 2.3 identity (2.4) in the form (3.4).

* `integral_mul_grad_grad_eq` : integration by parts against two harmonic-type tests: if `f`
  has weak gradient `df`, both vanish off a ball, and `E₁` is `C²` with `Δ E₁ = 0`, then
  `∫ f ∇E₁·∇E₂ = -∫ E₂ (df · ∇E₁)`.
* `conjForm_iso_embH1_eq` : for a conductivity `γ = 1` off a ball inside `Q_L` with weak gradient
  `dγ`, a smooth cutoff `χ = 1` off that ball, and harmonic `C²` tests `E₁, E₂`,

    `B_χ(E₁, E₂) = ∫_{Q_L} ∇E₁·∇E₂ - ½ ∫ χ² dγ · ∇(E₁E₂) + ∫ γ |∇χ|² E₁ E₂`.

  With `χ = e^{-H}`, `½ χ² dγ = a ∇h` (`a = γχ²`, `h = ½ log γ`) and `γ|∇χ|² = a|∇H|² = V`,
  so the difference of two such forms is the paper's `⟨div(a₁∇h₁ - a₂∇h₂) + V₁ - V₂, E₁E₂⟩`;
  the `∫ ∇E₁·∇E₂` terms cancel (`conjForm_iso_embH1_sub_eq`).
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.W12FreeResponse3D

open MeasureTheory Filter Topology Real Metric Set
open scoped RealInnerProductSpace ContDiff
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.BoxCutoffMul3D
open MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D
open MathlibExt.Analysis.Scattering.WeakGradZeroR3
open MathlibExt.Analysis.Scattering.HabermanBrownProduct3D
open MathlibExt.Analysis.Scattering.HabermanBrownWronskian3D
open MathlibExt.Analysis.Scattering.W12MollifiedIdentity3D

local notation "E4" => EuclideanSpace ℝ (Fin 4)

/-- The `k`-th unit vector of `ℝ³`. -/
noncomputable abbrev ek (k : Fin 3) : R3 := EuclideanSpace.single k 1

/-- The Laplacian of a `C²` function, as the trace of its Hessian in the standard basis. -/
noncomputable def lap (E : R3 → ℝ) (x : R3) : ℝ :=
  ∑ k : Fin 3, fderiv ℝ (fun y => gradVec E y k) x (ek k)

/-! ## Section 1: integrability of compactly supported products -/

theorem integrable_of_out {g : R3 → ℝ} {R₀ : ℝ} (hg : IntegrableOn g (closedBall 0 R₀))
    (h0 : ∀ x, R₀ < ‖x‖ → g x = 0) : Integrable g := by
  refine (integrableOn_iff_integrable_of_support_subset ?_).1 hg
  intro x hx
  by_contra h
  exact hx (h0 x (by simpa using h))

theorem integrableOn_mul_continuous {f g : R3 → ℝ} (hf : LocallyIntegrable f) (hg : Continuous g)
    (R₀ : ℝ) : IntegrableOn (fun x => f x * g x) (closedBall 0 R₀) :=
  (hf.integrableOn_isCompact (isCompact_closedBall 0 R₀)).mul_continuousOn hg.continuousOn
    (isCompact_closedBall 0 R₀)

theorem locallyIntegrable_coord {a : R3 → R3} (ha : LocallyIntegrable a) (k : Fin 3) :
    LocallyIntegrable (fun x => a x k) := by
  intro x
  obtain ⟨U, hU, hi⟩ := ha x
  exact ⟨U, hU, (EuclideanSpace.proj k : R3 →L[ℝ] ℝ).integrable_comp hi⟩

/-! ## Section 2: integration by parts against a harmonic test -/

theorem contDiff_gradVec {E : R3 → ℝ} (h : ContDiff ℝ 2 E) (k : Fin 3) :
    ContDiff ℝ 1 (fun y => gradVec E y k) :=
  (h.fderiv_right (by norm_num)).clm_apply contDiff_const

/-- **Integration by parts against a harmonic test.** -/
theorem integral_mul_grad_grad_eq {f : R3 → ℝ} {df : R3 → R3} (hfw : HasWeakGrad f df)
    (hfl : LocallyIntegrable f) (hdfl : LocallyIntegrable df) {R₀ : ℝ}
    (hf0 : ∀ x, R₀ < ‖x‖ → f x = 0) (hdf0 : ∀ x, R₀ < ‖x‖ → df x = 0)
    {E₁ E₂ : R3 → ℝ} (h₁ : ContDiff ℝ 2 E₁) (h₂ : ContDiff ℝ 1 E₂) (harm : ∀ x, lap E₁ x = 0) :
    ∫ x, f x * ∑ k : Fin 3, gradVec E₁ x k * gradVec E₂ x k =
      -∫ x, E₂ x * ∑ k : Fin 3, df x k * gradVec E₁ x k := by
  -- the cutoff `ψ = 1` on `closedBall 0 (|R₀| + 1)`
  let ψb : ContDiffBump (0 : R3) := ⟨|R₀| + 1, |R₀| + 2, by positivity, by linarith⟩
  set ψ : R3 → ℝ := ⇑ψb
  have hψ : ContDiff ℝ ∞ ψ := ψb.contDiff
  have hψc : HasCompactSupport ψ := ψb.hasCompactSupport
  have hψ1 : ∀ x, ‖x‖ < |R₀| + 1 → ψ =ᶠ[𝓝 x] fun _ => 1 := by
    intro x hx
    filter_upwards [isOpen_ball.mem_nhds (show x ∈ ball (0 : R3) (|R₀| + 1) by simpa using hx)]
      with y hy
    exact ψb.one_of_mem_closedBall (by simpa using (mem_ball.1 hy).le)
  have hR : ∀ x : R3, ¬ R₀ < ‖x‖ → ‖x‖ < |R₀| + 1 := fun x hx => by
    have h1 : ‖x‖ ≤ R₀ := not_lt.1 hx
    have h2 : R₀ ≤ |R₀| := le_abs_self R₀
    linarith
  set g : Fin 3 → R3 → ℝ := fun k y => gradVec E₁ y k
  have hg : ∀ k, ContDiff ℝ 1 (g k) := contDiff_gradVec h₁
  set φ : Fin 3 → R3 → ℝ := fun k y => ψ y * (E₂ y * g k y)
  have hφ : ∀ k, ContDiff ℝ 1 (φ k) := fun k =>
    (hψ.of_le (by exact_mod_cast le_top)).mul (h₂.mul (hg k))
  have hφc : ∀ k, HasCompactSupport (φ k) := fun k => hψc.mul_right
  -- near the support, `φ k = E₂ g_k`
  have hloc : ∀ k x, ‖x‖ < |R₀| + 1 → φ k =ᶠ[𝓝 x] fun y => E₂ y * g k y := by
    intro k x hx
    filter_upwards [hψ1 x hx] with y hy
    simp only [φ, hy, one_mul]
  have hder : ∀ k x, ‖x‖ < |R₀| + 1 → fderiv ℝ (φ k) x (ek k) =
      gradVec E₂ x k * g k x + E₂ x * fderiv ℝ (g k) x (ek k) := by
    intro k x hx
    rw [(hloc k x hx).fderiv_eq, fderiv_fun_mul ((h₂.differentiable one_ne_zero) x)
      (((hg k).differentiable one_ne_zero) x)]
    simp only [add_apply, smul_apply, smul_eq_mul]
    unfold gradVec; ring
  -- the weak identity in direction `k`
  have hk : ∀ k, ∫ x, f x * (gradVec E₂ x k * g k x + E₂ x * fderiv ℝ (g k) x (ek k)) =
      -∫ x, df x k * (E₂ x * g k x) := by
    intro k
    have h := HasWeakGrad.apply_C1 hfl hfw hdfl (hφ k) (hφc k) (ek k)
    have l1 : ∀ x, f x * fderiv ℝ (φ k) x (ek k) =
        f x * (gradVec E₂ x k * g k x + E₂ x * fderiv ℝ (g k) x (ek k)) := by
      intro x
      by_cases hx : R₀ < ‖x‖
      · simp [hf0 x hx]
      · rw [hder k x (hR x hx)]
    have l2 : ∀ x, inner ℝ (df x) (ek k) * φ k x = df x k * (E₂ x * g k x) := by
      intro x
      by_cases hx : R₀ < ‖x‖
      · simp [hdf0 x hx]
      · have hψx : ψ x = 1 := (hψ1 x (hR x hx)).self_of_nhds
        simp only [φ, hψx, one_mul, ek, EuclideanSpace.inner_single_right, one_mul,
          conj_trivial]
    simp only [l1, l2] at h
    exact h
  -- integrability of each piece
  have hI1 : ∀ k, Integrable (fun x => f x * (gradVec E₂ x k * g k x)) := fun k =>
    integrable_of_out (integrableOn_mul_continuous hfl
      ((continuous_gradVec_coord_h1 h₂ k).mul (hg k).continuous) R₀)
      (fun x hx => by simp [hf0 x hx])
  have hI2 : ∀ k, Integrable (fun x => f x * (E₂ x * fderiv ℝ (g k) x (ek k))) := fun k =>
    integrable_of_out (integrableOn_mul_continuous hfl
      (h₂.continuous.mul (((hg k).continuous_fderiv one_ne_zero).clm_apply continuous_const)) R₀)
      (fun x hx => by simp [hf0 x hx])
  have hI3 : ∀ k, Integrable (fun x => df x k * (E₂ x * g k x)) := fun k =>
    integrable_of_out (integrableOn_mul_continuous (locallyIntegrable_coord hdfl k)
      (h₂.continuous.mul (hg k).continuous) R₀)
      (fun x hx => by simp [hdf0 x hx])
  -- sum over `k`
  have hsum := congrArg (fun F : Fin 3 → ℝ => ∑ k, F k) (funext hk)
  simp only at hsum
  have eL : ∑ k : Fin 3, ∫ x, f x * (gradVec E₂ x k * g k x + E₂ x * fderiv ℝ (g k) x (ek k)) =
      ∫ x, f x * ∑ k : Fin 3, gradVec E₁ x k * gradVec E₂ x k := by
    have hI12 : ∀ k, Integrable
        (fun x => f x * (gradVec E₂ x k * g k x + E₂ x * fderiv ℝ (g k) x (ek k))) := fun k =>
      ((hI1 k).add (hI2 k)).congr (Eventually.of_forall fun x => by simp only [Pi.add_apply]; ring)
    rw [← integral_finsetSum _ (fun k _ => hI12 k)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have hl := harm x
    simp only [lap] at hl
    simp only [g, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hl, mul_zero, mul_zero, add_zero,
      ← Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => by ring
  have eR : ∑ k : Fin 3, -∫ x, df x k * (E₂ x * g k x) =
      -∫ x, E₂ x * ∑ k : Fin 3, df x k * gradVec E₁ x k := by
    rw [Finset.sum_neg_distrib, ← integral_finsetSum _ (fun k _ => hI3 k)]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [g, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [← eL, ← eR]
  exact hsum

/-! ## Section 3: the free response of the conjugated isotropic form -/

theorem locallyIntegrable_mul_continuous {f g : R3 → ℝ} (hf : LocallyIntegrable f)
    (hg : Continuous g) : LocallyIntegrable (fun x => f x * g x) :=
  locallyIntegrable_iff.2 fun _ hK =>
    (hf.integrableOn_isCompact hK).mul_continuousOn hg.continuousOn hK

theorem locallyIntegrable_smul_continuous {f : R3 → ℝ} {g : R3 → R3} (hf : LocallyIntegrable f)
    (hg : Continuous g) : LocallyIntegrable (fun x => f x • g x) :=
  locallyIntegrable_iff.2 fun _ hK =>
    (hf.integrableOn_isCompact hK).smul_continuousOn hg.continuousOn hK

theorem locallyIntegrable_continuous_smul {f : R3 → ℝ} {g : R3 → R3} (hg : LocallyIntegrable g)
    (hf : Continuous f) : LocallyIntegrable (fun x => f x • g x) :=
  locallyIntegrable_iff.2 fun _ hK =>
    (hg.integrableOn_isCompact hK).continuousOn_smul hf.continuousOn hK

theorem gradVec_eq_inner_gradient (χ : R3 → ℝ) (x : R3) (i : Fin 3) :
    gradVec χ x i = (gradient χ x) i := by
  have h := inner_gradient_eq_fderiv χ x (ek i)
  simp only [ek, EuclideanSpace.inner_single_right, one_mul, conj_trivial] at h
  unfold gradVec; rw [← h]

theorem gradVec_sq {χ : R3 → ℝ} (hχ : ContDiff ℝ 1 χ) (x : R3) (i : Fin 3) :
    gradVec (fun y => χ y ^ 2) x i = 2 * χ x * gradVec χ x i := by
  have h := gradVec_mul hχ hχ x i
  simp only [sq]
  rw [h]; ring

theorem gradVec_eq_zero_of_eventually_const {χ : R3 → ℝ} {x : R3} {c : ℝ}
    (h : χ =ᶠ[𝓝 x] fun _ => c) (i : Fin 3) : gradVec χ x i = 0 := by
  unfold gradVec; rw [h.fderiv_eq]; simp

theorem closedBall_subset_box' {L R : ℝ} (b : OrthonormalBasis (Fin 3) ℝ R3) (hRL : R < L / 2) :
    closedBall (0 : R3) R ⊆ boxSetND b L := by
  intro x hx
  have hx' : ‖x‖ ≤ R := by simpa using hx
  intro j
  have h := abs_real_inner_le_norm (b j) x
  rw [OrthonormalBasis.norm_eq_one, one_mul] at h
  have := abs_le.1 (h.trans hx')
  constructor <;> linarith

/-- **Identity (2.4)/(3.4) of arXiv:2612.17170 for one medium.** For harmonic `C²` tests `E₁, E₂`,
`B_χ(E₁, E₂) = ∫_{Q_L} ∇E₁·∇E₂ - ½ ∫ χ² dγ·∇(E₁E₂) + ∫ γ|∇χ|² E₁E₂`. -/
theorem conjForm_iso_embH1_eq {L : ℝ} (hL : 0 < L) {γ : R3 → ℝ} {dγ : R3 → R3}
    (hγl : LocallyIntegrable γ) (hγw : HasWeakGrad γ dγ) (hdγl : LocallyIntegrable dγ)
    {χ : R3 → ℝ} {M : ℝ} (hc : IsCut χ M) (hχ : ContDiff ℝ ∞ χ) {R₀ : ℝ} (hR₀ : R₀ < L / 2)
    (hγ1 : ∀ x, R₀ < ‖x‖ → γ x = 1) (hdγ0 : ∀ x, R₀ < ‖x‖ → dγ x = 0)
    (hχ1 : ∀ x, R₀ < ‖x‖ → χ x = 1)
    {E₁ E₂ : R3 → ℝ} (h₁ : ContDiff ℝ 2 E₁) (h₂ : ContDiff ℝ 2 E₂)
    (harm₁ : ∀ x, lap E₁ x = 0) (harm₂ : ∀ x, lap E₂ x = 0) :
    conjForm (isoMat3 γ) hc (embH1 L hL E₁ (h₁.of_le (by norm_num)))
        (embH1 L hL E₂ (h₂.of_le (by norm_num))) =
      (∫ x, ∑ i : Fin 3, gradVec E₁ x i * gradVec E₂ x i ∂(μBox3 L)) +
      ∫ x, (-(1 / 2) * χ x ^ 2 *
          ∑ i : Fin 3, dγ x i * (gradVec E₁ x i * E₂ x + E₁ x * gradVec E₂ x i) +
        γ x * (∑ i : Fin 3, gradVec χ x i ^ 2) * (E₁ x * E₂ x)) := by
  have h₁' : ContDiff ℝ 1 E₁ := h₁.of_le (by norm_num)
  have h₂' : ContDiff ℝ 1 E₂ := h₂.of_le (by norm_num)
  -- `χ` is locally constant off the ball, so `∇χ = 0` there
  have hopen : ∀ x : R3, R₀ < ‖x‖ → χ =ᶠ[𝓝 x] fun _ => 1 := fun x hx => by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
    exact hχ1 y hy
  have hgχ0 : ∀ x : R3, R₀ < ‖x‖ → ∀ i, gradVec χ x i = 0 := fun x hx i =>
    gradVec_eq_zero_of_eventually_const (hopen x hx) i
  -- the principal perturbation `f = γχ² - 1` and its weak gradient
  set f : R3 → ℝ := fun x => χ x ^ 2 * γ x - 1 with hf_def
  set df : R3 → R3 := fun x => χ x ^ 2 • dγ x + γ x • gradient (fun y => χ y ^ 2) x with hdf_def
  have hχ2 : ContDiff ℝ ∞ (fun y => χ y ^ 2) := hχ.pow 2
  have hgrad_cont : Continuous (gradient (fun y => χ y ^ 2)) :=
    (InnerProductSpace.toDual ℝ R3).symm.continuous.comp
      (hχ2.continuous_fderiv (by simp))
  have hprod_l : LocallyIntegrable (fun x => χ x ^ 2 * γ x) :=
    (locallyIntegrable_mul_continuous hγl hχ2.continuous).congr
      (Eventually.of_forall fun x => by ring) |>.mono_measure le_rfl
  have hfl : LocallyIntegrable f := hprod_l.sub (locallyIntegrable_const 1)
  have hdfl : LocallyIntegrable df :=
    (locallyIntegrable_continuous_smul hdγl hχ2.continuous).add
      (locallyIntegrable_smul_continuous hγl hgrad_cont)
  have hfw : HasWeakGrad f df := by
    have h := hasWeakGrad_smooth_mul hχ2 hγl hdγl hγw
    intro φ hφ hφc e
    have hφ1 := continuous_fderiv_apply hφ e
    have hφ1c := hasCompactSupport_fderiv_apply hφc e
    have hint : ∫ x, (1 : ℝ) * fderiv ℝ φ x e = 0 := by
      rw [integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (f := fun _ => (1 : ℝ)) (g := φ)
        (by simp) ((hφ1.integrable_of_hasCompactSupport hφ1c).const_mul 1)
        ((hφ.continuous.integrable_of_hasCompactSupport hφc).const_mul 1)
        (fun x _ => differentiableAt_const _) (fun x _ => hφ.differentiable (by simp) x)]
      simp
    have I1 : Integrable (fun x => χ x ^ 2 * γ x * fderiv ℝ φ x e) :=
      hprod_l.integrable_smul_right_of_hasCompactSupport hφ1 hφ1c |>.congr
        (Eventually.of_forall fun x => by simp [smul_eq_mul])
    have I2 : Integrable (fun x => (1 : ℝ) * fderiv ℝ φ x e) :=
      (hφ1.integrable_of_hasCompactSupport hφ1c).const_mul 1
    calc ∫ x, f x * fderiv ℝ φ x e
        = (∫ x, χ x ^ 2 * γ x * fderiv ℝ φ x e) - ∫ x, (1 : ℝ) * fderiv ℝ φ x e := by
          rw [← integral_sub I1 I2]; congr 1; funext x; simp only [hf_def]; ring
      _ = -∫ x, inner ℝ (df x) e * φ x := by
          rw [hint, sub_zero, h φ hφ hφc e]
  -- vanishing off the ball
  have hf0 : ∀ x : R3, R₀ < ‖x‖ → f x = 0 := fun x hx => by
    simp only [hf_def, hχ1 x hx, hγ1 x hx]; norm_num
  have hdf0 : ∀ x : R3, R₀ < ‖x‖ → df x = 0 := fun x hx => by
    have hev : (fun y => χ y ^ 2) =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
      filter_upwards [hopen x hx] with y hy; rw [hy]; norm_num
    have hg0 : gradient (fun y => χ y ^ 2) x = 0 := by
      unfold gradient; rw [hev.fderiv_eq]; simp
    simp only [hdf_def, hdγ0 x hx, hg0, smul_zero, add_zero]
  -- coordinates of `df`
  have hdfi : ∀ x i, df x i = χ x ^ 2 * dγ x i + γ x * (2 * χ x * gradVec χ x i) := by
    intro x i
    rw [← gradVec_sq hc.c1 x i, gradVec_eq_inner_gradient]
    simp [hdf_def, smul_eq_mul]
  -- the two integrations by parts
  have hA := integral_mul_grad_grad_eq hfw hfl hdfl hf0 hdf0 h₁ h₂' harm₁
  have hB := integral_mul_grad_grad_eq hfw hfl hdfl hf0 hdf0 h₂ h₁' harm₂
  have hcomm : ∀ x, f x * ∑ k : Fin 3, gradVec E₂ x k * gradVec E₁ x k =
      f x * ∑ k : Fin 3, gradVec E₁ x k * gradVec E₂ x k := fun x => by
    congr 1; exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  simp only [hcomm] at hB
  -- continuity facts
  have cg₁ : ∀ i, Continuous fun x => gradVec E₁ x i := continuous_gradVec_coord_h1 h₁'
  have cg₂ : ∀ i, Continuous fun x => gradVec E₂ x i := continuous_gradVec_coord_h1 h₂'
  have cgχ : ∀ i, Continuous fun x => gradVec χ x i := continuous_gradVec_coord_h1 hc.c1
  have cS : Continuous fun x => ∑ i : Fin 3, gradVec E₁ x i * gradVec E₂ x i :=
    continuous_finsetSum _ fun i _ => (cg₁ i).mul (cg₂ i)
  -- the pieces
  set A : R3 → ℝ := fun x => E₂ x * ∑ k : Fin 3, df x k * gradVec E₁ x k with hA_def
  set B : R3 → ℝ := fun x => E₁ x * ∑ k : Fin 3, df x k * gradVec E₂ x k with hB_def
  set Rr : R3 → ℝ := fun x => γ x * (χ x * ∑ i : Fin 3, gradVec χ x i *
      (E₁ x * gradVec E₂ x i + E₂ x * gradVec E₁ x i) +
      (∑ i : Fin 3, gradVec χ x i ^ 2) * (E₁ x * E₂ x)) with hRr_def
  set F : R3 → ℝ := fun x => f x * ∑ k : Fin 3, gradVec E₁ x k * gradVec E₂ x k with hF_def
  have iF : Integrable F := integrable_of_out (integrableOn_mul_continuous hfl cS R₀)
    (fun x hx => by simp [hF_def, hf0 x hx])
  have iA : Integrable A := by
    have : ∀ k, Integrable fun x => df x k * (E₂ x * gradVec E₁ x k) := fun k =>
      integrable_of_out (integrableOn_mul_continuous (locallyIntegrable_coord hdfl k)
        (h₂.continuous.mul (cg₁ k)) R₀) (fun x hx => by simp [hdf0 x hx])
    refine (integrable_finsetSum Finset.univ fun k _ => this k).congr (Eventually.of_forall fun x => ?_)
    simp only [hA_def, Finset.sum_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have iB : Integrable B := by
    have : ∀ k, Integrable fun x => df x k * (E₁ x * gradVec E₂ x k) := fun k =>
      integrable_of_out (integrableOn_mul_continuous (locallyIntegrable_coord hdfl k)
        (h₁.continuous.mul (cg₂ k)) R₀) (fun x hx => by simp [hdf0 x hx])
    refine (integrable_finsetSum Finset.univ fun k _ => this k).congr (Eventually.of_forall fun x => ?_)
    simp only [hB_def, Finset.sum_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have iRr : Integrable Rr := integrable_of_out (integrableOn_mul_continuous hγl
    ((hc.c1.continuous.mul (continuous_finsetSum _ fun i _ => (cgχ i).mul
      ((h₁.continuous.mul (cg₂ i)).add (h₂.continuous.mul (cg₁ i))))).add
      ((continuous_finsetSum _ fun i _ => (cgχ i).pow 2).mul
        (h₁.continuous.mul h₂.continuous))) R₀)
    (fun x hx => by simp [hRr_def, hgχ0 x hx])
  -- the target integrand is `-½ A - ½ B + Rr`
  have hT : ∀ x, (-(1 / 2) * χ x ^ 2 *
        ∑ i : Fin 3, dγ x i * (gradVec E₁ x i * E₂ x + E₁ x * gradVec E₂ x i) +
      γ x * (∑ i : Fin 3, gradVec χ x i ^ 2) * (E₁ x * E₂ x)) =
      -(1 / 2) * A x - (1 / 2) * B x + Rr x := by
    intro x
    simp only [hA_def, hB_def, hRr_def, hdfi, Fin.sum_univ_three]
    ring
  simp only [hT]
  have iA2 : Integrable (fun x => -(1 / 2 : ℝ) * A x) := iA.const_mul _
  have iB2 : Integrable (fun x => (1 / 2 : ℝ) * B x) := iB.const_mul _
  have iAB : Integrable (fun x => -(1 / 2 : ℝ) * A x - (1 / 2) * B x) := iA2.sub iB2
  rw [integral_add iAB iRr, integral_sub iA2 iB2, integral_const_mul, integral_const_mul]
  have hA' : ∫ x, A x = -∫ x, F x := by rw [hF_def, hA]; simp [hA_def]
  have hB' : ∫ x, B x = -∫ x, F x := by rw [hF_def, hB]; simp [hB_def]
  rw [hA', hB']
  -- the left side
  rw [conjForm_iso_eq_integral]
  have hj₁ := (memLp_two_μBox3_of_continuous L (continuous_jet4 h₁')).coeFn_toLp
  have hj₂ := (memLp_two_μBox3_of_continuous L (continuous_jet4 h₂')).coeFn_toLp
  have hQ : ∀ x, (γ x * χ x ^ 2 * ∑ i : Fin 3, gradVec E₁ x i * gradVec E₂ x i
        + γ x * χ x * ∑ i : Fin 3, gradVec χ x i * (E₁ x * gradVec E₂ x i + E₂ x * gradVec E₁ x i)
        + γ x * (∑ i : Fin 3, gradVec χ x i ^ 2) * (E₁ x * E₂ x)) =
      (∑ i : Fin 3, gradVec E₁ x i * gradVec E₂ x i) + (F x + Rr x) := by
    intro x; simp only [hF_def, hRr_def, hf_def]; ring
  rw [integral_congr_ae (g := fun x => (∑ i : Fin 3, gradVec E₁ x i * gradVec E₂ x i) +
      (F x + Rr x)) ?_]
  · have iS : Integrable (fun x => ∑ i : Fin 3, gradVec E₁ x i * gradVec E₂ x i) (μBox3 L) :=
      (cS.continuousOn.integrableOn_compact (isCompact_closedBox3 L)).mono_set
        (boxSetND_subset_closedBox3 L)
    have iFR : Integrable (fun x => F x + Rr x) (μBox3 L) := (iF.add iRr).integrableOn
    rw [integral_add iS iFR,
      setIntegral_eq_integral_of_forall_compl_eq_zero (f := fun x => F x + Rr x) (fun x hx => ?_),
      integral_add iF iRr]
    · ring
    · have hx' : R₀ < ‖x‖ := by
        by_contra h
        exact hx (closedBall_subset_box' _ hR₀ (by simpa using not_lt.1 h))
      simp [hF_def, hRr_def, hf0 x hx', hgχ0 x hx']
  · filter_upwards [hj₁, hj₂] with x hx₁ hx₂
    rw [← hQ x]
    change _ = _
    simp only [embH1] at *
    rw [hx₁, hx₂]
    simp only [jet4, WithLp.ofLp_toLp, Fin.cases_zero, Fin.cases_succ]

end MathlibExt.Analysis.Scattering.W12FreeResponse3D
