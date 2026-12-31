/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CurveShapeRateKernel3D
public import MathlibExt.Analysis.Scattering.ScatCommutatorBound3D
public import MathlibExt.Analysis.Scattering.ScatStarSolJoins3D

/-!
# From rate-kernel bounds to the operator bound `NormalFreezeOwn` (tensor rigidity, lane A2)

#1713's `NormalFreezeOwn C x N nown` asks, per box `j`, `nown j ≤ C x_j √(N_j)` with
`nown j = ‖φ_j (N - N_{p(·)}) u‖_{H¹_{F,j}}`. The box-kernel line (K2B-3/4) gives KERNEL bounds:
in box `j`'s chart, each entry of the `6 × 6` near-part difference kernel is `g(Z, Y) / |Z - Y|²`
with `g` satisfying the hypotheses of #1694's `curveShape_rate_C1` (`RateNumerator` below), at
`ε = C_ε x_j`, `B' = C_B x_j`. This file turns those into the operator bound.

* `RateNumerator g ε B' c`: exactly the hypotheses of `curveShape_rate_C1`, as one structure.
* `RateNumerator.expKernel`: `rk g = g / |Δ|²` is in rung 4c's class (#1678's `ExpKernel`) with
  constant `B' + 8ε` and rate `c / 2`. Measurability is derived (continuity off the diagonal).
* `ExpKernel.cutoff`: multiplying by a cut-off `φ(Z)` (`CutOff φ M G`, #1685) stays in the class,
  with constant `A (M + 2G/c)` and rate `c / 2`; `cutoff_op_ae`: its operator is `φ · T`.
* `h1FSq F f = 4 ∫ (F²/4 + π²|ξ|²) |𝓕 f|²`, which is `‖∇f‖² + F² ‖f‖²` (Mathlib's `𝓕`, phase
  `e^{-2πi⟨x,ξ⟩}`): ruling 6.1's `H¹_{F,j}` (INTERFACE_4F). `h1FNorm` for `ℂ⁶`-valued fields.
* `ExpKernel.h1FSq_le`: `h1FSq F (T u) ≤ (opConst c F · A ‖u‖)²`, `opConst c F = 4πF/c² + 8π/c`.
* `h1FNorm_sum_le`: `6 × 6` systems, constant `6 opConst c F A`.
* `normalFreezeOwn_of_rate` (headline): for a family of boxes, kernel-given operators
  `T j a b` with kernel `φ_j(Z) g_{jab}(Z, Y)/|Z - Y|²`, `RateNumerator` at `ε = C_ε x_j`,
  `B' = C_B x_j`, kernels vanishing for `Y ∉ S_j`, and `Σ_b ∫_{S_j} |u_{jb}|² ≤ N_j`:
  `NormalFreezeOwn (freezeOwnConst c F M G C_ε C_B) x N nown`, `nown j = h1FNorm F (T_j u_j)`,
  verbatim #1713's definition. The constant is `6 opConst (c/4) F (C_B + 8 C_ε)(M + 4G/c)`:
  a function of the class data (`c`, `C_ε`, `C_B`, the cut-off bounds) and `F` (END_THEOREM_PLAN
  01:30Z: `F` is fixed first, so this constant feeds no `F`-threshold).

## Scope, stated openly

Everything is in box `j`'s chart, `L²(ℝ³; ℂ)` with Lebesgue measure: the one-measure transport
`T_j` (REVIEW_1714 W4) is folded into the kernel by K2B-4 (agreed 20:07Z), so no density ratio
appears here. The box map is the plan owner's (b′) form (RULING_C2_BOXCOORD); this file does not
see it. What is NOT here: the kernel bounds themselves (K2B-3/4, `RateNumerator` is their
statement), the far part (4f-B2's `far_h1_sum`), the identification of `T j a b` with
`φ_j (N - N_p)` in the chart (the instantiation join, "Assemble solenoidal bound"), and the
Plancherel identity `h1FSq F f = ‖∇f‖² + F²‖f‖²` (only the Fourier side is used downstream).

No mathematical novelty is claimed. The route follows P. Stefanov, G. Uhlmann, A. Vasy,
*Inverting the local geodesic X-ray transform on tensors*, J. Anal. Math. 136 (2018); the Schur
test is classical (G. B. Folland, *Introduction to Partial Differential Equations*, Chapter 0).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.NormalFreezeOwnBridge3D

open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D (E3)
open MathlibExt.Analysis.Scattering.KernelL2ToH1Schur3D
open MathlibExt.Analysis.Scattering.ScatCommutatorBound3D (CutOff)
open MathlibExt.Analysis.Scattering.HalfSobolevDomainWiring3D (wSq WInt halfWeight norm_sq_L2)
open MathlibExt.Analysis.Scattering.WeakDerivToFourierH1_3D (wSq_le_of_weak ej)
open MathlibExt.Analysis.Scattering.ScatStarSolJoins3D (NormalFreezeOwn)
open MeasureTheory Real Filter Topology Set
open SchwartzMap LineDeriv
open scoped ComplexInnerProductSpace ComplexConjugate

local notation "L2" => Lp (α := E3) ℂ 2

local notation "𝓕₂" => Lp.fourierTransformₗᵢ E3 ℂ

/-! ## The rate numerator -/

/-- **The box-kernel output (K2B-3/4)**: the hypotheses of #1694's `curveShape_rate_C1` on the
numerator `g` of a kernel `g(Z, Y) / |Z - Y|²`. -/
structure RateNumerator (g : E3 × E3 → ℝ) (ε B' c : ℝ) : Prop where
  ε_nonneg : 0 ≤ ε
  B'_nonneg : 0 ≤ B'
  c_pos : 0 < c
  smooth : ∀ p : E3 × E3, p.1 ≠ p.2 → ContDiffAt ℝ 1 g p
  diag : ∀ x, g (x, x) = 0
  cont : ∀ x ω : E3, ‖ω‖ = 1 → ContinuousOn (fun r : ℝ => g (x, x - r • ω)) (Ici 0)
  size : ∀ x ω : E3, ‖ω‖ = 1 → ∀ r : ℝ, 0 < r →
    |deriv (fun r : ℝ => g (x, x - r • ω)) r| ≤ ε * rexp (-(c * r))
  lim : ∀ x ω : E3, ‖ω‖ = 1 → Tendsto (fun r : ℝ => g (x, x - r • ω)) atTop (𝓝 0)
  grad : ∀ p : E3 × E3, p.1 ≠ p.2 → ‖fderiv ℝ g p‖ ≤ B' * rexp (-(c / 2 * ‖p.1 - p.2‖))

/-- The kernel `g / |Δ|²` on pairs. -/
def rkP (g : E3 × E3 → ℝ) (q : E3 × E3) : ℝ := g q * (‖q.1 - q.2‖ ^ 2)⁻¹

/-- The kernel `g(Z, Y) / |Z - Y|²` (`0` on the diagonal, since `0⁻¹ = 0`). -/
def rk (g : E3 × E3 → ℝ) (x y : E3) : ℝ := rkP g (x, y)

/-- Its `x`-derivative: the pair derivative restricted to the first slot. -/
def rk' (g : E3 × E3 → ℝ) (x y : E3) : E3 →L[ℝ] ℝ :=
  (fderiv ℝ (rkP g) (x, y)).comp (ContinuousLinearMap.inl ℝ E3 E3)

namespace RateNumerator

variable {g : E3 × E3 → ℝ} {ε B' c : ℝ}

theorem mono (h : RateNumerator g ε B' c) {ε₁ B₁ : ℝ} (hε : ε ≤ ε₁) (hB : B' ≤ B₁) :
    RateNumerator g ε₁ B₁ c where
  ε_nonneg := h.ε_nonneg.trans hε
  B'_nonneg := h.B'_nonneg.trans hB
  c_pos := h.c_pos
  smooth := h.smooth
  diag := h.diag
  cont := h.cont
  size := fun x ω hω r hr => (h.size x ω hω r hr).trans
    (mul_le_mul_of_nonneg_right hε (exp_pos _).le)
  lim := h.lim
  grad := fun p hp => (h.grad p hp).trans (mul_le_mul_of_nonneg_right hB (exp_pos _).le)

theorem measurable (h : RateNumerator g ε B' c) : Measurable g := by
  classical
  have hs : IsOpen (diagonal E3)ᶜ := isClosed_diagonal.isOpen_compl
  have hc : ContinuousOn g (diagonal E3)ᶜ := fun p hp =>
    ((h.smooth p hp).continuousAt).continuousWithinAt
  have e : g = (diagonal E3)ᶜ.piecewise g (fun _ => 0) := by
    funext p
    by_cases hp : p ∈ (diagonal E3)ᶜ
    · simp [hp]
    · have : p.1 = p.2 := by simpa using hp
      rw [Set.piecewise_eq_of_notMem _ _ _ hp]
      have hp' : p = (p.1, p.1) := by ext <;> simp [this]
      rw [hp', h.diag]
  rw [e]
  exact hc.measurable_piecewise continuousOn_const hs.measurableSet

/-- **Step 1**: the rate kernel is in rung 4c's class, constant `B' + 8ε`, rate `c / 2`. -/
theorem expKernel (h : RateNumerator g ε B' c) :
    ExpKernel (rk g) (rk' g) (B' + 4 * (2 * ε)) (c / 2) := by
  obtain ⟨hA, hsm, hle, hle'⟩ := CurveShapeRateKernel3D.curveShape_rate_C1 h.ε_nonneg
    h.B'_nonneg h.c_pos h.smooth h.diag h.cont h.size h.lim h.grad
  have hc2 : 0 < c / 2 := half_pos h.c_pos
  have hmP : Measurable (rkP g) :=
    h.measurable.mul ((continuous_fst.sub continuous_snd).norm.pow 2).measurable.inv
  refine ⟨hc2, hA, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [rk] using hmP
  · intro v
    simpa [rk'] using measurable_fderiv_apply_const ℝ (rkP g) (ContinuousLinearMap.inl ℝ E3 E3 v)
  · intro x y hxy
    have hd : DifferentiableAt ℝ (rkP g) (x, y) :=
      (hsm (x, y) hxy).differentiableAt (by norm_num)
    exact hd.hasFDerivAt.comp x (hasFDerivAt_prodMk_left x y)
  · intro x y
    by_cases hxy : x = y
    · subst hxy
      simp only [rk, rkP, sub_self, norm_zero]
      rw [h.diag]; simp only [zero_mul, abs_zero]
      exact mul_nonneg hA (decayProf_nonneg _ _ _)
    · have := hle (x, y) hxy
      refine this.trans_eq ?_
      simp only [decayProf, Real.rpow_neg_one]
      ring_nf
  · intro x y hxy
    have hz : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
    calc ‖rk' g x y‖ ≤ ‖fderiv ℝ (rkP g) (x, y)‖ * ‖ContinuousLinearMap.inl ℝ E3 E3‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖fderiv ℝ (rkP g) (x, y)‖ * 1 :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_inl_le_one ℝ E3 E3)
            (norm_nonneg _)
      _ ≤ _ := by
          rw [mul_one]
          refine (hle' (x, y) hxy).trans_eq ?_
          simp only [decayProf]
          rw [Real.rpow_neg hz.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          ring_nf

end RateNumerator

/-! ## Cut-offs -/

/-- `r e^{-cr} ≤ (2/c) e^{-(c/2) r}`. -/
theorem mul_exp_le {c : ℝ} (hc : 0 < c) (r : ℝ) :
    r * rexp (-c * r) ≤ 2 / c * rexp (-(c / 2) * r) := by
  have h1 : c / 2 * r ≤ rexp (c / 2 * r) := by
    have := Real.add_one_le_exp (c / 2 * r); linarith
  have hp := Real.exp_pos (c / 2 * r)
  have h2 : r * rexp (-(c / 2) * r) ≤ 2 / c := by
    rw [show -(c / 2) * r = -(c / 2 * r) by ring, Real.exp_neg, ← div_eq_mul_inv,
      div_le_iff₀ hp, div_mul_eq_mul_div, le_div_iff₀ hc]
    nlinarith
  calc r * rexp (-c * r) = r * rexp (-(c / 2) * r) * rexp (-(c / 2) * r) := by
        rw [mul_assoc, ← Real.exp_add]; ring_nf
    _ ≤ 2 / c * rexp (-(c / 2) * r) := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le

theorem decayProf_mono {c c' p : ℝ} (hcc : c' ≤ c) (z : E3) :
    decayProf c p z ≤ decayProf c' p z := by
  unfold decayProf
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg _) _)
  exact Real.exp_le_exp.2 (by nlinarith [norm_nonneg z])

theorem decayProf_one_le {c : ℝ} (hc : 0 < c) (z : E3) :
    decayProf c 1 z ≤ 2 / c * decayProf (c / 2) 2 z := by
  rw [decayProf_one_eq]
  unfold decayProf
  have h := mul_exp_le hc ‖z‖
  have hp := Real.rpow_nonneg (norm_nonneg z) (-2)
  calc ‖z‖ * (rexp (-c * ‖z‖) * ‖z‖ ^ (-2 : ℝ)) = ‖z‖ * rexp (-c * ‖z‖) * ‖z‖ ^ (-2 : ℝ) := by
        ring
    _ ≤ 2 / c * rexp (-(c / 2) * ‖z‖) * ‖z‖ ^ (-2 : ℝ) := mul_le_mul_of_nonneg_right h hp
    _ = _ := by ring

section CutKernel

variable {K : E3 → E3 → ℝ} {K' : E3 → E3 → (E3 →L[ℝ] ℝ)} {A c : ℝ}

/-- The cut kernel `φ(x) K(x, y)`. -/
def cutK (φ : E3 → ℝ) (K : E3 → E3 → ℝ) (x y : E3) : ℝ := φ x * K x y

/-- Its `x`-derivative, by the product rule. -/
def cutK' (φ : E3 → ℝ) (K : E3 → E3 → ℝ) (K' : E3 → E3 → (E3 →L[ℝ] ℝ)) (x y : E3) :
    E3 →L[ℝ] ℝ :=
  φ x • K' x y + K x y • fderiv ℝ φ x

/-- **Step 2**: a cut-off in the output variable stays in the class, constant `A (M + 2G/c)`,
rate `c / 2`. -/
theorem expKernel_cutoff (h : ExpKernel K K' A c) {φ : E3 → ℝ} {M G : ℝ} (hφ : CutOff φ M G) :
    ExpKernel (cutK φ K) (cutK' φ K K') (A * (M + 2 * G / c)) (c / 2) := by
  have hc := h.c_pos
  have hA := h.A_nonneg
  have hG := hφ.G_nonneg
  have hM : 0 ≤ M := (abs_nonneg _).trans (hφ.bound 0)
  have hMG : M ≤ M + 2 * G / c := le_add_of_nonneg_right (by positivity)
  refine ⟨half_pos hc, by positivity, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hφ.measurable.comp measurable_fst).mul h.meas
  · intro v
    change Measurable fun p : E3 × E3 => φ p.1 * K' p.1 p.2 v + K p.1 p.2 * fderiv ℝ φ p.1 v
    exact ((hφ.measurable.comp measurable_fst).mul (h.meas' v)).add
      (h.meas.mul ((measurable_fderiv_apply_const ℝ φ v).comp measurable_fst))
  · intro x y hxy
    exact (hφ.diff x).hasFDerivAt.mul (h.deriv x y hxy)
  · intro x y
    simp only [cutK, abs_mul]
    calc |φ x| * |K x y| ≤ M * (A * decayProf c 1 (x - y)) :=
          mul_le_mul (hφ.bound x) (h.le x y) (abs_nonneg _) hM
      _ ≤ (M + 2 * G / c) * (A * decayProf (c / 2) 1 (x - y)) := by
          gcongr
          · exact mul_nonneg hA (decayProf_nonneg _ _ _)
          · exact decayProf_mono (by linarith) _
      _ = _ := by ring
  · intro x y hxy
    have hP2 := decayProf_nonneg c 2 (x - y)
    calc ‖cutK' φ K K' x y‖ ≤ ‖φ x • K' x y‖ + ‖K x y • fderiv ℝ φ x‖ := norm_add_le _ _
      _ = |φ x| * ‖K' x y‖ + |K x y| * ‖fderiv ℝ φ x‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ M * (A * decayProf c 2 (x - y)) + A * (2 / c * decayProf (c / 2) 2 (x - y)) * G :=
          add_le_add (mul_le_mul (hφ.bound x) (h.le' x y hxy) (norm_nonneg _) hM)
            (mul_le_mul ((h.le x y).trans (mul_le_mul_of_nonneg_left (decayProf_one_le hc _) hA))
              (hφ.grad x) (norm_nonneg _)
              (mul_nonneg hA (mul_nonneg (by positivity) (decayProf_nonneg _ _ _))))
      _ ≤ M * (A * decayProf (c / 2) 2 (x - y)) +
            A * (2 / c * decayProf (c / 2) 2 (x - y)) * G := by
          gcongr; exact decayProf_mono (by linarith) _
      _ = _ := by ring

/-- The cut operator is `φ · T` (a.e.). -/
theorem cutoff_op_ae (h : ExpKernel K K' A c) {φ : E3 → ℝ} {M G : ℝ} (hφ : CutOff φ M G)
    (u : L2) : (expKernel_cutoff h hφ).op u =ᵐ[volume] fun x => (φ x : ℂ) * h.op u x := by
  filter_upwards [(expKernel_cutoff h hφ).op_ae u, h.op_ae u] with x h1 h2
  rw [h1, h2, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [cutK]; push_cast; ring

end CutKernel

/-! ## The `F`-weighted `H¹` norm -/

/-- `‖f‖²_{H¹_F} = ‖∇f‖² + F² ‖f‖²` on the Fourier side (Mathlib's `𝓕`, so `∇ ↔ 2πiξ`):
`4 ∫ (F²/4 + π²|ξ|²) |𝓕 f|² = ∫ (F² + 4π²|ξ|²) |𝓕 f|²`. -/
def h1FSq (F : ℝ) (f : L2) : ℝ := 4 * wSq (halfWeight (F ^ 2 / 4)) (𝓕₂ f)

/-- `H¹_F` norm of a `ℂ⁶`-valued field (ruling 6.1's `H¹_{F,j}` in the box chart). -/
def h1FNorm (F : ℝ) (f : Fin 6 → L2) : ℝ := √(∑ i, h1FSq F (f i))

/-- The operator constant `4πF/c² + 8π/c`. -/
def opConst (c F : ℝ) : ℝ := F * (4 * π / c ^ 2) + 2 * (4 * π / c)

theorem opConst_nonneg {c F : ℝ} (hc : 0 < c) (hF : 0 ≤ F) : 0 ≤ opConst c F := by
  unfold opConst; positivity

/-- From an `L²` bound `a` and coordinate weak bounds `b`: `h1FSq F f ≤ (F a + 2 b)²`. -/
theorem h1FSq_le_of_weak {F : ℝ} (f : L2) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h0 : ‖f‖ ≤ a) (hW : ∀ j (ψ : 𝓢(E3, ℂ)), ‖⟪(∂_{ej j} ψ).toLp 2, f⟫‖ ≤ b * ‖ψ.toLp 2‖)
    (hF : 0 ≤ F) : WInt (halfWeight (F ^ 2 / 4)) (𝓕₂ f) ∧ h1FSq F f ≤ (F * a + 2 * b) ^ 2 := by
  have hW' := wSq_le_of_weak (lam := F ^ 2 / 4) (by positivity) f (C := fun _ => b)
    (fun _ => hb) hW
  refine ⟨hW'.1, ?_⟩
  unfold h1FSq
  have h2 : ‖f‖ ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h0 2
  have e : (∑ _j : Fin 3, b ^ 2) = 3 * b ^ 2 := by simp
  rw [e] at hW'
  have hFa : 0 ≤ F * a := mul_nonneg hF ha
  nlinarith [hW'.2, mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ F ^ 2)]

theorem norm_ej (j : Fin 3) : ‖ej j‖ = 1 := by simp [ej]

section OneEntry

variable {K : E3 → E3 → ℝ} {K' : E3 → E3 → (E3 →L[ℝ] ℝ)} {A c : ℝ}

/-- **Step 3, one entry**: `‖T u‖²_{H¹_F} ≤ (opConst c F · A ‖u‖)²`. -/
theorem expKernel_h1FSq_le (h : ExpKernel K K' A c) {F : ℝ} (hF : 0 ≤ F) (u : L2) :
    h1FSq F (h.op u) ≤ (opConst c F * A * ‖u‖) ^ 2 := by
  have hc := h.c_pos
  have hA := h.A_nonneg
  have := h1FSq_le_of_weak (F := F) (h.op u) (a := 4 * π / c ^ 2 * A * ‖u‖)
    (b := 4 * π / c * A * ‖u‖) (by positivity) (by positivity) (h.norm_op_le u)
    (fun j ψ => (h.weak_bound (ej j) u ψ).trans_eq (by rw [norm_ej]; ring)) hF
  refine this.2.trans_eq ?_
  unfold opConst; ring

end OneEntry

/-- **Step 3, `6 × 6` systems**: if every entry kernel is in the class with `A`, `c`, then
`‖(Σ_b T_{ab} u_b)_a‖_{H¹_F} ≤ 6 opConst c F A (Σ_b ‖u_b‖²)^{1/2}`. -/
theorem h1FNorm_sum_le {K : Fin 6 → Fin 6 → E3 → E3 → ℝ}
    {K' : Fin 6 → Fin 6 → E3 → E3 → (E3 →L[ℝ] ℝ)} {A c F : ℝ}
    (h : ∀ a b, ExpKernel (K a b) (K' a b) A c) (hF : 0 ≤ F) (u : Fin 6 → L2) :
    h1FNorm F (fun a => ∑ b, (h a b).op (u b)) ≤
      6 * opConst c F * A * √(∑ b, ‖u b‖ ^ 2) := by
  have hc := (h 0 0).c_pos
  have hA := (h 0 0).A_nonneg
  set S := ∑ b, ‖u b‖ with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun b _ => norm_nonneg _
  have hrow : ∀ a, h1FSq F (∑ b, (h a b).op (u b)) ≤ (opConst c F * A * S) ^ 2 := by
    intro a
    have h0 : ‖∑ b, (h a b).op (u b)‖ ≤ 4 * π / c ^ 2 * A * S := by
      refine (norm_sum_le _ _).trans ?_
      rw [hS, Finset.mul_sum]
      exact Finset.sum_le_sum fun b _ => (h a b).norm_op_le (u b)
    have hW : ∀ j (ψ : 𝓢(E3, ℂ)), ‖⟪(∂_{ej j} ψ).toLp 2, ∑ b, (h a b).op (u b)⟫‖ ≤
        4 * π / c * A * S * ‖ψ.toLp 2‖ := by
      intro j ψ
      rw [inner_sum]
      refine (norm_sum_le _ _).trans ?_
      rw [hS, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_le_sum fun b _ => ?_
      exact ((h a b).weak_bound (ej j) (u b) ψ).trans_eq (by rw [norm_ej]; ring)
    have := h1FSq_le_of_weak (F := F) _ (by positivity) (by positivity) h0 hW hF
    refine this.2.trans_eq ?_
    unfold opConst; ring
  have hS2 : S ^ 2 ≤ 6 * ∑ b, ‖u b‖ ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun b : Fin 6 => ‖u b‖)
    simpa using this
  have hO := opConst_nonneg hc hF
  unfold h1FNorm
  rw [show 6 * opConst c F * A * √(∑ b, ‖u b‖ ^ 2) =
      √((6 * opConst c F * A) ^ 2 * ∑ b, ‖u b‖ ^ 2) by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ a, h1FSq F (∑ b, (h a b).op (u b)) ≤ ∑ _a : Fin 6, (opConst c F * A * S) ^ 2 :=
        Finset.sum_le_sum fun a _ => hrow a
    _ = 6 * (opConst c F * A) ^ 2 * S ^ 2 := by simp; ring
    _ ≤ 6 * (opConst c F * A) ^ 2 * (6 * ∑ b, ‖u b‖ ^ 2) := by gcongr
    _ = _ := by ring

/-! ## The input cut: kernels vanishing off `S` -/

/-- The field cut to `S`, in `L²`. -/
def cutL2 (S : Set E3) (hS : MeasurableSet S) (u : L2) : L2 :=
  (MemLp.indicator hS.nullMeasurableSet (Lp.memLp u)).toLp _

theorem norm_cutL2_sq (S : Set E3) (hS : MeasurableSet S) (u : L2) :
    ‖cutL2 S hS u‖ ^ 2 = ∫ Z in S, ‖u Z‖ ^ 2 := by
  rw [norm_sq_L2, ← integral_indicator hS]
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp (MemLp.indicator hS.nullMeasurableSet (Lp.memLp u))] with Z hZ
  simp only [cutL2]
  rw [hZ]
  by_cases h : Z ∈ S <;> simp [h]

/-- A kernel operator whose kernel vanishes for `y ∉ S` only sees `u` on `S`. -/
theorem kernel_cut_eq {k : E3 → E3 → ℝ} {S : Set E3} (hS : MeasurableSet S)
    (hk : ∀ x y, y ∉ S → k x y = 0) (T : L2 →L[ℂ] L2)
    (hT : ∀ w : L2, T w =ᵐ[volume] fun x => ∫ y, (k x y : ℂ) * w y) (u : L2) :
    T u = T (cutL2 S hS u) := by
  refine Lp.ext ?_
  filter_upwards [hT u, hT (cutL2 S hS u)] with x h1 h2
  rw [h1, h2]
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp (MemLp.indicator hS.nullMeasurableSet (Lp.memLp u))] with y hy
  simp only [cutL2] at hy ⊢
  rw [hy]
  by_cases h : y ∈ S
  · simp [h]
  · simp [h, hk x y h]

/-! ## The headline -/

/-- The constant of `NormalFreezeOwn`: `6 opConst (c/4) F (C_B + 8 C_ε)(M + 4G/c)`. -/
def freezeOwnConst (c F M G Cε CB : ℝ) : ℝ :=
  6 * opConst (c / 2 / 2) F * ((CB + 4 * (2 * Cε)) * (M + 2 * G / (c / 2)))

/-- **`NormalFreezeOwn` from the box-kernel bounds.** For each box `j`: operators `T j a b`
whose kernel in the box chart is `φ_j(Z) g_{jab}(Z, Y) / |Z - Y|²`, with every numerator a
`RateNumerator` at `ε = C_ε x_j`, `B' = C_B x_j` and one rate `c`, vanishing for `Y ∉ S_j`, and
inputs `u_j` with `Σ_b ∫_{S_j} |u_{jb}|² ≤ N_j`. Then #1713's `NormalFreezeOwn` holds with
`nown j = ‖(Σ_b T_{jab} u_{jb})_a‖_{H¹_F}`. -/
theorem normalFreezeOwn_of_rate {ι : Type*} {F c M G Cε CB : ℝ} (hF : 0 ≤ F)
    {x N : ι → ℝ} {φ : ι → E3 → ℝ} (hφ : ∀ j, CutOff (φ j) M G)
    {g : ι → Fin 6 → Fin 6 → E3 × E3 → ℝ}
    (hg : ∀ j a b, RateNumerator (g j a b) (Cε * x j) (CB * x j) c)
    {S : ι → Set E3} (hS : ∀ j, MeasurableSet (S j))
    (hsupp : ∀ j a b Z Y, Y ∉ S j → g j a b (Z, Y) = 0)
    (T : ι → Fin 6 → Fin 6 → (L2 →L[ℂ] L2))
    (hT : ∀ j a b (w : L2), T j a b w =ᵐ[volume]
      fun Z => ∫ Y, ((φ j Z * rk (g j a b) Z Y : ℝ) : ℂ) * w Y)
    (u : ι → Fin 6 → L2) (hN : ∀ j, ∑ b, ∫ Z in S j, ‖u j b Z‖ ^ 2 ≤ N j) :
    NormalFreezeOwn (freezeOwnConst c F M G Cε CB) x N
      (fun j => h1FNorm F (fun a => ∑ b, T j a b (u j b))) := by
  intro j
  have hk := fun a b => expKernel_cutoff (hg j a b).expKernel (hφ j)
  have hTop : ∀ a b w, T j a b w = (hk a b).op w := by
    intro a b w
    refine Lp.ext ?_
    filter_upwards [hT j a b w, (hk a b).op_ae w] with Z h1 h2
    rw [h1, h2]; rfl
  have hcut : ∀ a b, T j a b (u j b) = T j a b (cutL2 (S j) (hS j) (u j b)) := by
    intro a b
    refine kernel_cut_eq (hS j) (k := fun Z Y => φ j Z * rk (g j a b) Z Y) ?_ _ (hT j a b) _
    intro Z Y hY
    simp [rk, rkP, hsupp j a b Z Y hY]
  have hmain := h1FNorm_sum_le hk hF (fun b => cutL2 (S j) (hS j) (u j b))
  have e : (fun a => ∑ b, T j a b (u j b)) =
      fun a => ∑ b, (hk a b).op (cutL2 (S j) (hS j) (u j b)) := by
    funext a; refine Finset.sum_congr rfl fun b _ => ?_; rw [hcut, hTop]
  simp only [e]
  refine hmain.trans ?_
  have hc := (hg j 0 0).c_pos
  have hCε : 0 ≤ Cε * x j := (hg j 0 0).ε_nonneg
  have hCB : 0 ≤ CB * x j := (hg j 0 0).B'_nonneg
  have hM : 0 ≤ M := (abs_nonneg _).trans ((hφ j).bound 0)
  have hG := (hφ j).G_nonneg
  have hO := opConst_nonneg (c := c / 2 / 2) (by positivity) hF
  have hsq : √(∑ b, ‖cutL2 (S j) (hS j) (u j b)‖ ^ 2) ≤ √(N j) := by
    refine Real.sqrt_le_sqrt ?_
    simp only [norm_cutL2_sq]; exact hN j
  have hA : 0 ≤ (CB * x j + 4 * (2 * (Cε * x j))) * (M + 2 * G / (c / 2)) := by positivity
  calc 6 * opConst (c / 2 / 2) F * ((CB * x j + 4 * (2 * (Cε * x j))) * (M + 2 * G / (c / 2))) *
        √(∑ b, ‖cutL2 (S j) (hS j) (u j b)‖ ^ 2)
      ≤ 6 * opConst (c / 2 / 2) F * ((CB * x j + 4 * (2 * (Cε * x j))) * (M + 2 * G / (c / 2))) *
        √(N j) := by gcongr
    _ = freezeOwnConst c F M G Cε CB * x j * √(N j) := by unfold freezeOwnConst; ring

end MathlibExt.Analysis.Scattering.NormalFreezeOwnBridge3D
