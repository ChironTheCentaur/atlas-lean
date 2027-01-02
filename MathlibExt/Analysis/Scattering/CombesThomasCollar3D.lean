/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib

/-!
# Combes–Thomas decay in the collar (tensor rigidity, rung 5a)

An abstract Combes–Thomas estimate for the form `q(v) = ‖T v‖²` (in the application `T = dsF`,
the conjugated symmetric gradient, on `H¹` fields with Dirichlet data on `Σ₂`): a weak solution
beyond `{ρ = t₁}` decays like `e^{-a ρ}` with the rate allowed by coercivity.

## Main results

* `CTSetting`: fields over a measure space, the domain `D`, the operator `T`, the weight `ρ` and
  `B v`, the symbol of `T` at `dρ` applied to `v` (`‖B v‖ ≤ C_f ‖v‖`), with the Leibniz rule
  `T (f(ρ) v) = f(ρ) T v + f'(ρ) B v` for `C¹` bounded profiles `f` as part of the setting.
* `CTSetting.ims`: if `v` solves `∫ ⟨T v, T w⟩ = 0` for all `w ∈ D` vanishing on `{ρ ≤ t₁}`, and
  `F = 0` on `(-∞, t₁]`, then `∫ ‖T (F(ρ) v)‖² = ∫ F'(ρ)² ‖B v‖²` (test with `w = F(ρ)² v`).
* `eN`: the truncated weight `e^{a t} / (1 + e^{a t} / N)`, with `|e_N'| ≤ a e_N`, `e_N ≤ N`, and
  `e_N ↑ e^{a t}`.
* `CTSetting.bounds_N`: with coercivity `c₀ ∫ ‖w‖² ≤ ∫ ‖T w‖²` on fields vanishing on
  `{ρ ≤ t₁}` (a hypothesis, to be discharged by rungs 3b/5b) and `4 C_f² a² ≤ c₀`, the weighted
  norms of `v` and `T v` with weight `e_N(ρ) h(ρ)` are bounded by the collar integral
  `J = ∫_{t₁ ≤ ρ ≤ t₁'} ‖v‖²`, uniformly in `N`.
* `CTSetting.collar_decay` (headline): for every `t₂ ≥ t₁'`,
  `∫_{ρ ≥ t₂} e^{2a(ρ - t₂)} ‖v‖² ≤ e^{-2a(t₂ - t₁')} (4 C_f² H_c² / c₀) J` and the same for
  `‖T v‖²` with the constant `8 C_f² H_c² (4 C_f² a² / c₀ + 1)` (`N → ∞` by monotone convergence,
  in `ℝ≥0∞`). The constants do not depend on `t₁`, `t₁'`, `t₂` or `N`. In particular
  `‖T v‖_{L²(ρ ≥ t₂)} ≤ C e^{-a(t₂ - t₁')} ‖v‖_{L²(t₁ ≤ ρ ≤ t₁')}`.
* Control `collar_decay_control`: in the model `T v = v' + λ v` on `(0, ∞)` (`ρ = id`, `C_f = 1`)
  the pure exponential `e^{-λ t}` solves the equation, `T` is coercive with `c₀ = λ²`, and for
  `a ≥ λ` the weighted norm is infinite. The theorem allows `a ≤ λ / 2`, so the rate is sharp up to
  the factor `2`.

## Notes

* Coercivity is used in its `L²` form, and the conclusion bounds `v` and `T v`; for `T = dsF` the
  `T v` part is the `H¹`-type quantity of the dispatch. The dispatch's `μ₀ = c₀ / (4 C_frame)`
  corresponds here to `a ≤ √c₀ / (2 C_f)`, the form this argument gives.
* The dispatch's collar `[t₁, 2t₁]` is the general `[t₁, t₁']` here.
* Fields need no smoothness here: only the Leibniz rule, which is part of `CTSetting`.

No mathematical novelty is claimed. The method follows P. Stefanov, G. Uhlmann, A. Vasy
(J. Anal. Math. 136 (2018), arXiv:1410.5145) and G. Uhlmann, A. Vasy (Invent. Math. 205 (2016)).
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Set Filter Topology

namespace MathlibExt.Analysis.Scattering.CombesThomasCollar3D

/-- A profile: a `C¹` function `f : ℝ → ℝ` with derivative `f'`, both bounded. -/
def IsProfile (f f' : ℝ → ℝ) : Prop :=
  (∀ t, HasDerivAt f (f' t) t) ∧ (∃ C, ∀ t, |f t| ≤ C) ∧ (∃ C, ∀ t, |f' t| ≤ C)

/-- The square of a profile is a profile, with derivative `2 f f'`. -/
theorem IsProfile.sq {f f' : ℝ → ℝ} (hf : IsProfile f f') :
    IsProfile (fun t => f t ^ 2) (fun t => 2 * f t * f' t) := by
  obtain ⟨hd, ⟨C, hC⟩, ⟨C', hC'⟩⟩ := hf
  refine ⟨fun t => ?_, ⟨C ^ 2, fun t => ?_⟩, ⟨2 * C * C', fun t => ?_⟩⟩
  · convert (hd t).mul (hd t) using 1
    · funext s; simp only [Pi.mul_apply]; ring
    · ring
  · rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hC t) 2
  · rw [abs_mul, abs_mul, abs_two]
    have h0 : 0 ≤ C := (abs_nonneg _).trans (hC t)
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hC t) zero_le_two) (hC' t) (abs_nonneg _)
      (by positivity)

/-- The product of two profiles is a profile. -/
theorem IsProfile.mul {f f' g g' : ℝ → ℝ} (hf : IsProfile f f') (hg : IsProfile g g') :
    IsProfile (fun t => f t * g t) (fun t => f' t * g t + f t * g' t) := by
  obtain ⟨hd, ⟨C, hC⟩, ⟨C', hC'⟩⟩ := hf
  obtain ⟨hd2, ⟨D, hD⟩, ⟨D', hD'⟩⟩ := hg
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hC'0 : 0 ≤ C' := (abs_nonneg _).trans (hC' 0)
  refine ⟨fun t => (hd t).mul (hd2 t), ⟨C * D, fun t => ?_⟩, ⟨C' * D + C * D', fun t => ?_⟩⟩
  · rw [abs_mul]; exact mul_le_mul (hC t) (hD t) (abs_nonneg _) hC0
  · refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
    · exact mul_le_mul (hC' t) (hD t) (abs_nonneg _) hC'0
    · exact mul_le_mul (hC t) (hD' t) (abs_nonneg _) hC0

variable {X : Type*} [MeasurableSpace X]

/-- **The abstract Combes–Thomas setting.** Fields `X → V` and tensors `X → W` over a measure
space; a domain `D` of fields (in the application: `H¹` fields vanishing on `Σ₂`); the operator
`T` (in the application `dsF`); a weight `ρ` (the function `Φ`); and `B v`, the symbol of `T` at
`dρ` applied to `v`, bounded by `Cf ‖v‖` (`ρ` is `1`-Lipschitz in the scattering frame and `Cf`
bounds the symbol). The Leibniz rule for functions of `ρ` is part of the setting:
`T ((f ∘ ρ) v) = (f ∘ ρ) T v + (f' ∘ ρ) B v`. -/
structure CTSetting (μ : Measure X) (V W : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] where
  /-- The domain. -/
  D : (X → V) → Prop
  /-- The operator. -/
  T : (X → V) → X → W
  /-- The symbol of `T` at `dρ`, applied to a field. -/
  B : (X → V) → X → W
  /-- The weight. -/
  ρ : X → ℝ
  /-- The bound on the symbol. -/
  Cf : ℝ
  measurable_ρ : Measurable ρ
  memLp_of_D : ∀ v, D v → MemLp v 2 μ ∧ MemLp (T v) 2 μ
  aesm_B : ∀ v, D v → AEStronglyMeasurable (B v) μ
  norm_B_le : ∀ v, D v → ∀ z, ‖B v z‖ ≤ Cf * ‖v z‖
  leibniz : ∀ v, D v → ∀ f f' : ℝ → ℝ, IsProfile f f' →
    D (fun z => f (ρ z) • v z) ∧
      T (fun z => f (ρ z) • v z) = fun z => f (ρ z) • T v z + f' (ρ z) • B v z

variable {μ : Measure X} {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- The pointwise inner product of two `L²` functions is integrable. -/
theorem integrable_inner_of_memLp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f g : X → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun z => inner ℝ (f z) (g z)) μ := by
  have hn : Integrable (fun z => ‖f z‖ * ‖g z‖) μ := hf.norm.integrable_mul hg.norm
  refine hn.mono (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable)
    (Eventually.of_forall fun z => ?_)
  calc ‖inner ℝ (f z) (g z)‖ ≤ ‖f z‖ * ‖g z‖ := norm_inner_le_norm _ _
    _ = ‖‖f z‖ * ‖g z‖‖ := by rw [norm_mul, norm_norm, norm_norm]

theorem CTSetting.memLp_B (S : CTSetting μ V W) {v : X → V} (hv : S.D v) : MemLp (S.B v) 2 μ :=
  (S.memLp_of_D v hv).1.of_le_mul (c := S.Cf) (S.aesm_B v hv)
    (Eventually.of_forall fun z => S.norm_B_le v hv z)

theorem profile_comp_aesm {f f' : ℝ → ℝ} (hf : IsProfile f f') {ρ : X → ℝ} (hρ : Measurable ρ) :
    AEStronglyMeasurable (fun z => f (ρ z)) μ :=
  (continuous_iff_continuousAt.2 fun t => (hf.1 t).continuousAt).measurable.comp hρ
    |>.aestronglyMeasurable

theorem profile_deriv_aesm {f' : ℝ → ℝ} (hf'm : Measurable f')
    {ρ : X → ℝ} (hρ : Measurable ρ) : AEStronglyMeasurable (fun z => f' (ρ z)) μ :=
  (hf'm.comp hρ).aestronglyMeasurable

/-- **The IMS identity.** If `v` solves the weak equation against fields vanishing on
`{ρ ≤ t₁}`, and the profile `F` vanishes on `(-∞, t₁]`, then
`∫ ‖T (F(ρ) v)‖² = ∫ F'(ρ)² ‖B v‖²`. -/
theorem CTSetting.ims (S : CTSetting μ V W) {v : X → V} (hv : S.D v) {t₁ : ℝ}
    (hsol : ∀ w, S.D w → (∀ z, S.ρ z ≤ t₁ → w z = 0) →
      ∫ z, inner ℝ (S.T v z) (S.T w z) ∂μ = 0)
    {F F' : ℝ → ℝ} (hF : IsProfile F F') (hF'm : Measurable F') (hF0 : ∀ t ≤ t₁, F t = 0) :
    ∫ z, ‖S.T (fun z => F (S.ρ z) • v z) z‖ ^ 2 ∂μ =
      ∫ z, F' (S.ρ z) ^ 2 * ‖S.B v z‖ ^ 2 ∂μ := by
  obtain ⟨hD1, hT1⟩ := S.leibniz v hv F F' hF
  obtain ⟨hD2, hT2⟩ := S.leibniz v hv _ _ hF.sq
  have hw0 : ∀ z, S.ρ z ≤ t₁ → (fun z => F (S.ρ z) ^ 2 • v z) z = 0 := fun z hz => by
    simp [hF0 _ hz]
  have h0 := hsol _ hD2 hw0
  rw [hT2] at h0
  -- the pointwise identity
  have hpt : ∀ z, ‖S.T (fun z => F (S.ρ z) • v z) z‖ ^ 2 =
      inner ℝ (S.T v z) (F (S.ρ z) ^ 2 • S.T v z + (2 * F (S.ρ z) * F' (S.ρ z)) • S.B v z) +
        F' (S.ρ z) ^ 2 * ‖S.B v z‖ ^ 2 := by
    intro z
    rw [hT1]
    simp only
    rw [norm_add_sq_real, norm_smul, norm_smul, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs,
      sq_abs]
    ring
  have hTv := (S.memLp_of_D v hv).2
  have hBv := S.memLp_B hv
  have hTw := (S.memLp_of_D _ hD2).2
  rw [hT2] at hTw
  have hi1 : Integrable (fun z => inner ℝ (S.T v z)
      (F (S.ρ z) ^ 2 • S.T v z + (2 * F (S.ρ z) * F' (S.ρ z)) • S.B v z)) μ :=
    integrable_inner_of_memLp hTv hTw
  obtain ⟨C', hC'⟩ := hF.2.2
  have hi2 : Integrable (fun z => F' (S.ρ z) ^ 2 * ‖S.B v z‖ ^ 2) μ := by
    refine (memLp_two_iff_integrable_sq_norm hBv.aestronglyMeasurable).1 hBv
      |>.bdd_mul (c := C' ^ 2)
      ((profile_deriv_aesm hF'm S.measurable_ρ).pow 2) (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hC' _) 2
  simp_rw [hpt]
  rw [integral_add hi1 hi2, h0, zero_add]

/-! ## The truncated exponential weight -/

/-- The truncated weight `e_N(t) = e^{a t} / (1 + e^{a t} / N)`: smooth, `≤ N`, and `↑ e^{a t}`. -/
def eN (a N t : ℝ) : ℝ := exp (a * t) / (1 + exp (a * t) / N)

/-- Its derivative, `a e^{a t} / (1 + e^{a t} / N)²`. -/
def eN' (a N t : ℝ) : ℝ := a * exp (a * t) / (1 + exp (a * t) / N) ^ 2

theorem one_add_pos {N t a : ℝ} (hN : 0 < N) : 0 < 1 + exp (a * t) / N := by positivity

theorem hasDerivAt_eN (a : ℝ) {N : ℝ} (hN : 0 < N) (t : ℝ) : HasDerivAt (eN a N) (eN' a N t) t := by
  have hE : HasDerivAt (fun t => exp (a * t)) (exp (a * t) * a) t := by
    simpa using ((hasDerivAt_id t).const_mul a).exp
  have hG : HasDerivAt (fun t => 1 + exp (a * t) / N) (exp (a * t) * a / N) t :=
    (hE.div_const N).const_add 1
  have hne := (one_add_pos (a := a) (t := t) hN).ne'
  refine (hE.div hG hne).congr_deriv ?_
  unfold eN'
  field_simp
  ring

theorem eN_pos (a : ℝ) {N : ℝ} (hN : 0 < N) (t : ℝ) : 0 < eN a N t :=
  div_pos (exp_pos _) (one_add_pos hN)

theorem eN_le_N (a : ℝ) {N : ℝ} (hN : 0 < N) (t : ℝ) : eN a N t ≤ N := by
  unfold eN
  rw [div_le_iff₀ (one_add_pos hN), mul_add, mul_one, mul_div_cancel₀ _ hN.ne']
  linarith [exp_pos (a * t)]

theorem eN_le_exp (a : ℝ) {N : ℝ} (hN : 0 < N) (t : ℝ) : eN a N t ≤ exp (a * t) := by
  unfold eN
  rw [div_le_iff₀ (one_add_pos hN)]
  have : 0 ≤ exp (a * t) * (exp (a * t) / N) := by positivity
  nlinarith

theorem eN'_eq (a : ℝ) {N : ℝ} (hN : 0 < N) (t : ℝ) :
    eN' a N t = a * eN a N t / (1 + exp (a * t) / N) := by
  unfold eN' eN
  have := (one_add_pos (a := a) (t := t) hN).ne'
  field_simp

theorem abs_eN'_le {a : ℝ} (ha : 0 ≤ a) {N : ℝ} (hN : 0 < N) (t : ℝ) :
    |eN' a N t| ≤ a * eN a N t := by
  rw [eN'_eq a hN, abs_of_nonneg (div_nonneg (mul_nonneg ha (eN_pos a hN t).le)
    (one_add_pos hN).le)]
  refine div_le_self (mul_nonneg ha (eN_pos a hN t).le) ?_
  have : 0 ≤ exp (a * t) / N := by positivity
  linarith

theorem isProfile_eN {a : ℝ} (ha : 0 ≤ a) {N : ℝ} (hN : 0 < N) : IsProfile (eN a N) (eN' a N) := by
  refine ⟨hasDerivAt_eN a hN, ⟨N, fun t => ?_⟩, ⟨a * N, fun t => ?_⟩⟩
  · rw [abs_of_pos (eN_pos a hN t)]; exact eN_le_N a hN t
  · exact (abs_eN'_le ha hN t).trans (mul_le_mul_of_nonneg_left (eN_le_N a hN t) ha)

theorem continuous_eN (a : ℝ) {N : ℝ} (hN : 0 < N) : Continuous (eN a N) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_eN a hN t).continuousAt

theorem continuous_eN' (a : ℝ) {N : ℝ} (hN : 0 < N) : Continuous (eN' a N) := by
  unfold eN'
  refine Continuous.div (by fun_prop) (by fun_prop) fun t => ?_
  exact pow_ne_zero 2 (one_add_pos hN).ne'

theorem eN_mono (a t : ℝ) {N N' : ℝ} (hN : 0 < N) (hNN : N ≤ N') : eN a N t ≤ eN a N' t := by
  unfold eN
  refine div_le_div_of_nonneg_left (exp_pos _).le (one_add_pos (hN.trans_le hNN)) ?_
  have := div_le_div_of_nonneg_left (exp_pos (a * t)).le hN hNN
  linarith

theorem tendsto_eN (a t : ℝ) :
    Tendsto (fun n : ℕ => eN a ((n : ℝ) + 1) t) atTop (𝓝 (exp (a * t))) := by
  have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n : ℕ => exp (a * t) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    h1.const_div_atTop _ |>.congr fun n => rfl
  have h3 := (tendsto_const_nhds (x := exp (a * t))).div (h2.const_add 1) (by norm_num)
  rw [add_zero, div_one] at h3
  exact h3.congr fun n => rfl

/-! ## The estimate at a fixed truncation -/

/-- A cutoff in the collar `[t₁, t₁']`: a profile that is `0` below `t₁` and `1` above `t₁'`,
whose derivative is supported in the collar and bounded by `Hc`. -/
structure IsCollarCutoff (h h' : ℝ → ℝ) (t₁ t₁' Hc : ℝ) : Prop where
  profile : IsProfile h h'
  measurable_deriv : Measurable h'
  eq_zero : ∀ t ≤ t₁, h t = 0
  eq_one : ∀ t, t₁' ≤ t → h t = 1
  deriv_support : ∀ t, h' t ≠ 0 → t₁ ≤ t ∧ t ≤ t₁'
  abs_deriv_le : ∀ t, |h' t| ≤ Hc

theorem IsProfile.continuous {f f' : ℝ → ℝ} (hf : IsProfile f f') : Continuous f :=
  continuous_iff_continuousAt.2 fun t => (hf.1 t).continuousAt

/-- The collar integral `∫_{t₁ ≤ ρ ≤ t₁'} ‖v‖²`. -/
def collarInt (μ : Measure X) (ρ : X → ℝ) (v : X → V) (t₁ t₁' : ℝ) : ℝ :=
  ∫ z, (Icc t₁ t₁').indicator (fun _ => (1 : ℝ)) (ρ z) * ‖v z‖ ^ 2 ∂μ

omit [InnerProductSpace ℝ V] in
theorem integrable_sq_norm {f : X → V} (hf : MemLp f 2 μ) : Integrable (fun z => ‖f z‖ ^ 2) μ :=
  (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf

omit [InnerProductSpace ℝ V] in
theorem integrable_bdd_mul_sq {f : X → V} (hf : MemLp f 2 μ) {g : X → ℝ}
    (hg : AEStronglyMeasurable g μ) {C : ℝ} (hC : ∀ z, |g z| ≤ C) :
    Integrable (fun z => g z * ‖f z‖ ^ 2) μ :=
  (integrable_sq_norm hf).bdd_mul hg (Eventually.of_forall fun z => by
    rw [Real.norm_eq_abs]; exact hC z)

/-- **The Combes–Thomas estimate at truncation `N`.** With `F_N = e_N · h`, both
`∫ F_N(ρ)² ‖v‖²` and `∫ F_N(ρ)² ‖T v‖²` are bounded by the collar integral, uniformly in `N`. -/
theorem CTSetting.bounds_N (S : CTSetting μ V W) {v : X → V} (hv : S.D v)
    {t₁ t₁' c₀ a Hc N : ℝ} (hc₀ : 0 < c₀) (ha : 0 ≤ a) (hN : 0 < N)
    (hμ : 4 * S.Cf ^ 2 * a ^ 2 ≤ c₀)
    (hsol : ∀ w, S.D w → (∀ z, S.ρ z ≤ t₁ → w z = 0) →
      ∫ z, inner ℝ (S.T v z) (S.T w z) ∂μ = 0)
    (hcoer : ∀ w, S.D w → (∀ z, S.ρ z ≤ t₁ → w z = 0) →
      c₀ * ∫ z, ‖w z‖ ^ 2 ∂μ ≤ ∫ z, ‖S.T w z‖ ^ 2 ∂μ)
    {h h' : ℝ → ℝ} (hh : IsCollarCutoff h h' t₁ t₁' Hc) :
    ∫ z, (eN a N (S.ρ z) * h (S.ρ z)) ^ 2 * ‖v z‖ ^ 2 ∂μ ≤
        4 * S.Cf ^ 2 * Hc ^ 2 / c₀ * exp (2 * a * t₁') * collarInt μ S.ρ v t₁ t₁' ∧
      ∫ z, (eN a N (S.ρ z) * h (S.ρ z)) ^ 2 * ‖S.T v z‖ ^ 2 ∂μ ≤
        8 * S.Cf ^ 2 * (a ^ 2 * (4 * S.Cf ^ 2 * Hc ^ 2 / c₀ * exp (2 * a * t₁') *
          collarInt μ S.ρ v t₁ t₁') + exp (2 * a * t₁') * Hc ^ 2 * collarInt μ S.ρ v t₁ t₁') := by
  set F : ℝ → ℝ := fun t => eN a N t * h t with hFdef
  set F' : ℝ → ℝ := fun t => eN' a N t * h t + eN a N t * h' t with hF'def
  have hF : IsProfile F F' := (isProfile_eN ha hN).mul hh.profile
  have hF'm : Measurable F' :=
    ((continuous_eN' a hN).measurable.mul hh.profile.continuous.measurable).add
      ((continuous_eN a hN).measurable.mul hh.measurable_deriv)
  have hF0 : ∀ t ≤ t₁, F t = 0 := fun t ht => by simp [hFdef, hh.eq_zero t ht]
  obtain ⟨hDw, hT1⟩ := S.leibniz v hv F F' hF
  have hw0 : ∀ z, S.ρ z ≤ t₁ → (fun z => F (S.ρ z) • v z) z = 0 := fun z hz => by
    simp [hF0 _ hz]
  have hco := hcoer _ hDw hw0
  have hims := S.ims hv hsol hF hF'm hF0
  rw [hims] at hco
  have hnw : ∀ z, ‖(fun z => F (S.ρ z) • v z) z‖ ^ 2 = F (S.ρ z) ^ 2 * ‖v z‖ ^ 2 := fun z => by
    simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  simp_rw [hnw] at hco
  -- integrability
  have hv2 := (S.memLp_of_D v hv).1
  have hBv := S.memLp_B hv
  obtain ⟨CF, hCF⟩ := hF.2.1
  obtain ⟨CF', hCF'⟩ := hF.2.2
  have hFm : AEStronglyMeasurable (fun z => F (S.ρ z) ^ 2) μ :=
    ((hF.continuous.measurable.comp S.measurable_ρ).pow_const 2).aestronglyMeasurable
  have hI : Integrable (fun z => F (S.ρ z) ^ 2 * ‖v z‖ ^ 2) μ :=
    integrable_bdd_mul_sq hv2 hFm (C := CF ^ 2) fun z => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hCF _) 2
  have hindm :
      AEStronglyMeasurable (fun z => (Icc t₁ t₁').indicator (fun _ => (1 : ℝ)) (S.ρ z)) μ :=
    ((measurable_const.indicator measurableSet_Icc).comp S.measurable_ρ).aestronglyMeasurable
  have hJ : Integrable (fun z => (Icc t₁ t₁').indicator (fun _ => (1 : ℝ)) (S.ρ z) * ‖v z‖ ^ 2) μ :=
    integrable_bdd_mul_sq hv2 hindm (C := 1) fun z => by
      by_cases hz : S.ρ z ∈ Icc t₁ t₁' <;> simp [indicator_of_mem, indicator_of_notMem, hz]
  have hL : Integrable (fun z => F' (S.ρ z) ^ 2 * ‖S.B v z‖ ^ 2) μ :=
    integrable_bdd_mul_sq hBv ((hF'm.comp S.measurable_ρ).pow_const 2).aestronglyMeasurable
      (C := CF' ^ 2) fun z => by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hCF' _) 2
  -- the pointwise bound
  set K := exp (2 * a * t₁') with hK
  have hpt : ∀ z, F' (S.ρ z) ^ 2 * ‖S.B v z‖ ^ 2 ≤
      2 * S.Cf ^ 2 * a ^ 2 * (F (S.ρ z) ^ 2 * ‖v z‖ ^ 2) +
        2 * S.Cf ^ 2 * K * Hc ^ 2 *
          ((Icc t₁ t₁').indicator (fun _ => (1 : ℝ)) (S.ρ z) * ‖v z‖ ^ 2) := by
    intro z
    set t := S.ρ z
    have hB2 : ‖S.B v z‖ ^ 2 ≤ S.Cf ^ 2 * ‖v z‖ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (S.norm_B_le v hv z) 2
    have hEpos := eN_pos a hN t
    have hF'abs : |F' t| ≤ a * |F t| + eN a N t * |h' t| := by
      simp only [hF'def, hFdef]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_mul, abs_of_pos hEpos, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (abs_eN'_le ha hN t) (abs_nonneg _)
      · rw [abs_mul, abs_of_pos hEpos]
    have hcol : (eN a N t * |h' t|) ^ 2 ≤
        K * Hc ^ 2 * (Icc t₁ t₁').indicator (fun _ => (1 : ℝ)) t := by
      by_cases h0 : h' t = 0
      · rw [h0, abs_zero, mul_zero, zero_pow two_ne_zero]
        exact mul_nonneg (mul_nonneg (exp_pos _).le (sq_nonneg _))
          (indicator_nonneg (fun _ _ => zero_le_one) _)
      · have hmem := hh.deriv_support t h0
        rw [indicator_of_mem (show t ∈ Icc t₁ t₁' from hmem), mul_one, mul_pow]
        refine mul_le_mul ?_ ?_ (sq_nonneg _) (exp_pos _).le
        · have h1 : eN a N t ≤ exp (a * t₁') :=
            (eN_le_exp a hN t).trans (exp_le_exp.2 (mul_le_mul_of_nonneg_left hmem.2 ha))
          calc eN a N t ^ 2 ≤ exp (a * t₁') ^ 2 := pow_le_pow_left₀ hEpos.le h1 2
            _ = K := by rw [hK, sq, ← exp_add]; ring_nf
        · rw [sq_abs]
          have := hh.abs_deriv_le t
          rw [← sq_abs (h' t)]
          exact pow_le_pow_left₀ (abs_nonneg _) this 2
    have hF'2 : F' t ^ 2 ≤ 2 * a ^ 2 * F t ^ 2 + 2 * (K * Hc ^ 2 *
        (Icc t₁ t₁').indicator (fun _ => (1 : ℝ)) t) := by
      have h1 : F' t ^ 2 ≤ (a * |F t| + eN a N t * |h' t|) ^ 2 := by
        rw [← sq_abs (F' t)]; exact pow_le_pow_left₀ (abs_nonneg _) hF'abs 2
      have h2 : (a * |F t| + eN a N t * |h' t|) ^ 2 ≤
          2 * (a * |F t|) ^ 2 + 2 * (eN a N t * |h' t|) ^ 2 := by
        nlinarith [sq_nonneg (a * |F t| - eN a N t * |h' t|)]
      rw [mul_pow, sq_abs] at h2
      linarith
    have hv0 : 0 ≤ ‖v z‖ ^ 2 := sq_nonneg _
    calc F' t ^ 2 * ‖S.B v z‖ ^ 2 ≤ F' t ^ 2 * (S.Cf ^ 2 * ‖v z‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hB2 (sq_nonneg _)
      _ ≤ (2 * a ^ 2 * F t ^ 2 + 2 * (K * Hc ^ 2 *
            (Icc t₁ t₁').indicator (fun _ => (1 : ℝ)) t)) * (S.Cf ^ 2 * ‖v z‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hF'2 (mul_nonneg (sq_nonneg _) hv0)
      _ = _ := by ring
  have hR : Integrable (fun z => 2 * S.Cf ^ 2 * a ^ 2 * (F (S.ρ z) ^ 2 * ‖v z‖ ^ 2) +
        2 * S.Cf ^ 2 * K * Hc ^ 2 *
          ((Icc t₁ t₁').indicator (fun _ => (1 : ℝ)) (S.ρ z) * ‖v z‖ ^ 2)) μ :=
    (hI.const_mul _).add (hJ.const_mul _)
  have hint := integral_mono hL hR hpt
  rw [integral_add (hI.const_mul _) (hJ.const_mul _), integral_const_mul, integral_const_mul]
    at hint
  -- absorb
  set Iv := ∫ z, F (S.ρ z) ^ 2 * ‖v z‖ ^ 2 ∂μ
  have hX0 : 0 ≤ Iv := integral_nonneg fun z => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hJdef : collarInt μ S.ρ v t₁ t₁' =
      ∫ z, (Icc t₁ t₁').indicator (fun _ => (1 : ℝ)) (S.ρ z) * ‖v z‖ ^ 2 ∂μ := rfl
  rw [← hJdef] at hint
  have hre : 4 * S.Cf ^ 2 * Hc ^ 2 / c₀ * K * collarInt μ S.ρ v t₁ t₁' =
      (4 * S.Cf ^ 2 * Hc ^ 2 * K * collarInt μ S.ρ v t₁ t₁') / c₀ := by ring
  have hIv : Iv ≤ 4 * S.Cf ^ 2 * Hc ^ 2 / c₀ * K * collarInt μ S.ρ v t₁ t₁' := by
    rw [hre, le_div_iff₀ hc₀]
    have hk : 2 * S.Cf ^ 2 * a ^ 2 * Iv ≤ c₀ / 2 * Iv :=
      mul_le_mul_of_nonneg_right (by linarith) hX0
    nlinarith
  refine ⟨hIv, ?_⟩
  -- the `T` part: `F T v = T (F v) - F' B v`
  have hTv := (S.memLp_of_D v hv).2
  have hTw := (S.memLp_of_D _ hDw).2
  have hFT : Integrable (fun z => F (S.ρ z) ^ 2 * ‖S.T v z‖ ^ 2) μ :=
    integrable_bdd_mul_sq hTv hFm (C := CF ^ 2) fun z => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hCF _) 2
  have hTw2 := integrable_sq_norm hTw
  have hptT : ∀ z, F (S.ρ z) ^ 2 * ‖S.T v z‖ ^ 2 ≤
      2 * ‖S.T (fun z => F (S.ρ z) • v z) z‖ ^ 2 + 2 * (F' (S.ρ z) ^ 2 * ‖S.B v z‖ ^ 2) := by
    intro z
    have e : F (S.ρ z) • S.T v z =
        S.T (fun z => F (S.ρ z) • v z) z - F' (S.ρ z) • S.B v z := by
      rw [hT1]; simp
    have h1 : ‖F (S.ρ z) • S.T v z‖ ≤
        ‖S.T (fun z => F (S.ρ z) • v z) z‖ + ‖F' (S.ρ z) • S.B v z‖ := e ▸ norm_sub_le _ _
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs] at h1
    have h2 : 0 ≤ |F (S.ρ z)| * ‖S.T v z‖ := by positivity
    have h3 : (|F (S.ρ z)| * ‖S.T v z‖) ^ 2 ≤
        (‖S.T (fun z => F (S.ρ z) • v z) z‖ + |F' (S.ρ z)| * ‖S.B v z‖) ^ 2 :=
      pow_le_pow_left₀ h2 h1 2
    rw [mul_pow, sq_abs] at h3
    have h4 : F' (S.ρ z) ^ 2 * ‖S.B v z‖ ^ 2 = (|F' (S.ρ z)| * ‖S.B v z‖) ^ 2 := by
      rw [mul_pow, sq_abs]
    rw [h4]
    nlinarith [sq_nonneg (‖S.T (fun z => F (S.ρ z) • v z) z‖ - |F' (S.ρ z)| * ‖S.B v z‖)]
  have hRT : Integrable (fun z => 2 * ‖S.T (fun z => F (S.ρ z) • v z) z‖ ^ 2 +
      2 * (F' (S.ρ z) ^ 2 * ‖S.B v z‖ ^ 2)) μ := (hTw2.const_mul _).add (hL.const_mul _)
  have hintT := integral_mono hFT hRT hptT
  rw [integral_add (hTw2.const_mul _) (hL.const_mul _), integral_const_mul, integral_const_mul,
    hims] at hintT
  have hK0 : 0 ≤ 2 * S.Cf ^ 2 * a ^ 2 := by positivity
  calc ∫ z, F (S.ρ z) ^ 2 * ‖S.T v z‖ ^ 2 ∂μ
      ≤ 4 * ∫ z, F' (S.ρ z) ^ 2 * ‖S.B v z‖ ^ 2 ∂μ := by linarith
    _ ≤ 4 * (2 * S.Cf ^ 2 * a ^ 2 * Iv + 2 * S.Cf ^ 2 * K * Hc ^ 2 * collarInt μ S.ρ v t₁ t₁') := by
        linarith
    _ ≤ 4 * (2 * S.Cf ^ 2 * a ^ 2 * (4 * S.Cf ^ 2 * Hc ^ 2 / c₀ * K * collarInt μ S.ρ v t₁ t₁') +
          2 * S.Cf ^ 2 * K * Hc ^ 2 * collarInt μ S.ρ v t₁ t₁') := by
        nlinarith [mul_le_mul_of_nonneg_left hIv hK0]
    _ = _ := by ring

/-! ## Removing the truncation -/

/-- From bounds uniform in the truncation to the weighted bound on `{ρ ≥ t₂}` (monotone
convergence, in `ℝ≥0∞`). -/
theorem decay_of_bounds {g : X → ℝ} (hg0 : ∀ z, 0 ≤ g z) (hgi : Integrable g μ) {ρ : X → ℝ}
    (hρ : Measurable ρ) {a t₁ t₁' t₂ Hc K₀ : ℝ} {h h' : ℝ → ℝ}
    (hh : IsCollarCutoff h h' t₁ t₁' Hc) (ht₂ : t₁' ≤ t₂)
    (hN : ∀ n : ℕ, ∫ z, (eN a ((n : ℝ) + 1) (ρ z) * h (ρ z)) ^ 2 * g z ∂μ ≤ K₀) :
    ∫⁻ z in {z | t₂ ≤ ρ z}, ENNReal.ofReal (exp (2 * a * (ρ z - t₂)) * g z) ∂μ ≤
      ENNReal.ofReal (exp (-(2 * a * t₂)) * K₀) := by
  obtain ⟨Ch, hCh⟩ := hh.profile.2.1
  have hNpos : ∀ n : ℕ, (0 : ℝ) < (n : ℝ) + 1 := fun n => by positivity
  set G : ℕ → X → ℝ := fun n z => (eN a ((n : ℝ) + 1) (ρ z) * h (ρ z)) ^ 2 * g z with hGdef
  have hGm : ∀ n : ℕ, AEStronglyMeasurable (fun z => (eN a ((n : ℝ) + 1) (ρ z) * h (ρ z)) ^ 2) μ :=
    fun n => ((((continuous_eN a (hNpos n)).measurable.comp hρ).mul
      (hh.profile.continuous.measurable.comp hρ)).pow_const 2).aestronglyMeasurable
  have hGi : ∀ n, Integrable (G n) μ := fun n =>
    hgi.bdd_mul (c := (((n : ℝ) + 1) * Ch) ^ 2) (hGm n) (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_pow, abs_mul, abs_of_pos (eN_pos a (hNpos n) _)]
      have hCh0 : 0 ≤ Ch := (abs_nonneg _).trans (hCh 0)
      exact pow_le_pow_left₀ (mul_nonneg (eN_pos a (hNpos n) _).le (abs_nonneg _))
        (mul_le_mul (eN_le_N a (hNpos n) _) (hCh _) (abs_nonneg _) (hNpos n).le) 2)
  -- the limit function
  set Φ : X → ℝ := fun z => (exp (a * ρ z) * h (ρ z)) ^ 2 * g z with hΦdef
  have hlim : ∫⁻ z, ENNReal.ofReal (Φ z) ∂μ ≤ ENNReal.ofReal K₀ := by
    have ht := lintegral_tendsto_of_tendsto_of_monotone (μ := μ)
      (f := fun n z => ENNReal.ofReal (G n z)) (F := fun z => ENNReal.ofReal (Φ z))
      (fun n => (hGi n).aestronglyMeasurable.aemeasurable.ennreal_ofReal)
      (Eventually.of_forall fun z => fun n m hnm => by
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (hg0 z))
        rw [mul_pow, mul_pow]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        exact pow_le_pow_left₀ (eN_pos a (hNpos n) _).le
          (eN_mono a _ (hNpos n) (by exact_mod_cast Nat.add_le_add_right hnm 1)) 2)
      (Eventually.of_forall fun z => by
        refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
        exact (((tendsto_eN a (ρ z)).mul_const (h (ρ z))).pow 2).mul_const (g z))
    refine le_of_tendsto' ht fun n => ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hGi n)
      (Eventually.of_forall fun z => mul_nonneg (sq_nonneg _) (hg0 z))]
    exact ENNReal.ofReal_le_ofReal (hN n)
  -- restrict to `{ρ ≥ t₂}`, where `h = 1`
  have hpt : ∀ z ∈ {z | t₂ ≤ ρ z}, ENNReal.ofReal (exp (2 * a * (ρ z - t₂)) * g z) =
      ENNReal.ofReal (exp (-(2 * a * t₂))) * ENNReal.ofReal (Φ z) := by
    intro z hz
    rw [← ENNReal.ofReal_mul (exp_pos _).le]
    congr 1
    simp only [hΦdef, hh.eq_one _ (ht₂.trans hz), mul_pow]
    rw [← exp_nat_mul, one_pow, mul_one, ← mul_assoc, ← exp_add]
    congr 2
    push_cast
    ring
  calc ∫⁻ z in {z | t₂ ≤ ρ z}, ENNReal.ofReal (exp (2 * a * (ρ z - t₂)) * g z) ∂μ
      = ∫⁻ z in {z | t₂ ≤ ρ z}, ENNReal.ofReal (exp (-(2 * a * t₂))) * ENNReal.ofReal (Φ z) ∂μ :=
        setLIntegral_congr_fun (measurableSet_le measurable_const hρ) hpt
    _ ≤ ∫⁻ z, ENNReal.ofReal (exp (-(2 * a * t₂))) * ENNReal.ofReal (Φ z) ∂μ :=
        setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (exp (-(2 * a * t₂))) * ∫⁻ z, ENNReal.ofReal (Φ z) ∂μ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (exp (-(2 * a * t₂))) * ENNReal.ofReal K₀ := by gcongr
    _ = ENNReal.ofReal (exp (-(2 * a * t₂)) * K₀) := (ENNReal.ofReal_mul (exp_pos _).le).symm

/-- **Combes–Thomas decay in the collar (rung 5a).** In the abstract setting `CTSetting`, let `v`
solve the weak equation `∫ ⟨T v, T w⟩ = 0` for every `w ∈ D` vanishing on `{ρ ≤ t₁}`, let `T` be
coercive there (`c₀ ∫ ‖w‖² ≤ ∫ ‖T w‖²`, a hypothesis to be discharged by rungs 3b/5b), and let
`4 C_f² a² ≤ c₀`. For a cutoff `h` with `h' ` supported in the collar `[t₁, t₁']` and `|h'| ≤ H_c`,
and every `t₂ ≥ t₁'`:
`∫_{ρ ≥ t₂} e^{2a(ρ - t₂)} ‖v‖² ≤ e^{-2a(t₂ - t₁')} (4 C_f² H_c² / c₀) J` and
`∫_{ρ ≥ t₂} e^{2a(ρ - t₂)} ‖T v‖² ≤ e^{-2a(t₂ - t₁')} 8 C_f² H_c² (4 C_f² a² / c₀ + 1) J`, where
`J = ∫_{t₁ ≤ ρ ≤ t₁'} ‖v‖²`. The constants do not depend on `t₁`, `t₁'` or `t₂`. -/
theorem CTSetting.collar_decay (S : CTSetting μ V W) {v : X → V} (hv : S.D v)
    {t₁ t₁' t₂ c₀ a Hc : ℝ} (hc₀ : 0 < c₀) (ha : 0 ≤ a) (hμ : 4 * S.Cf ^ 2 * a ^ 2 ≤ c₀)
    (hsol : ∀ w, S.D w → (∀ z, S.ρ z ≤ t₁ → w z = 0) →
      ∫ z, inner ℝ (S.T v z) (S.T w z) ∂μ = 0)
    (hcoer : ∀ w, S.D w → (∀ z, S.ρ z ≤ t₁ → w z = 0) →
      c₀ * ∫ z, ‖w z‖ ^ 2 ∂μ ≤ ∫ z, ‖S.T w z‖ ^ 2 ∂μ)
    {h h' : ℝ → ℝ} (hh : IsCollarCutoff h h' t₁ t₁' Hc) (ht₂ : t₁' ≤ t₂) :
    ∫⁻ z in {z | t₂ ≤ S.ρ z}, ENNReal.ofReal (exp (2 * a * (S.ρ z - t₂)) * ‖v z‖ ^ 2) ∂μ ≤
        ENNReal.ofReal (exp (-(2 * a * (t₂ - t₁'))) * (4 * S.Cf ^ 2 * Hc ^ 2 / c₀) *
          collarInt μ S.ρ v t₁ t₁') ∧
      ∫⁻ z in {z | t₂ ≤ S.ρ z}, ENNReal.ofReal (exp (2 * a * (S.ρ z - t₂)) * ‖S.T v z‖ ^ 2) ∂μ ≤
        ENNReal.ofReal (exp (-(2 * a * (t₂ - t₁'))) *
          (8 * S.Cf ^ 2 * Hc ^ 2 * (4 * S.Cf ^ 2 * a ^ 2 / c₀ + 1)) *
          collarInt μ S.ρ v t₁ t₁') := by
  have hNpos : ∀ n : ℕ, (0 : ℝ) < (n : ℝ) + 1 := fun n => by positivity
  have hb := fun n : ℕ => S.bounds_N hv hc₀ ha (hNpos n) hμ hsol hcoer hh
  have hexp : exp (-(2 * a * t₂)) * exp (2 * a * t₁') = exp (-(2 * a * (t₂ - t₁'))) := by
    rw [← exp_add]; ring_nf
  constructor
  · have := decay_of_bounds (fun z => sq_nonneg ‖v z‖)
      (integrable_sq_norm (S.memLp_of_D v hv).1) S.measurable_ρ hh ht₂ fun n => (hb n).1
    refine this.trans_eq (congrArg ENNReal.ofReal ?_)
    rw [← hexp]; ring
  · have := decay_of_bounds (fun z => sq_nonneg ‖S.T v z‖)
      (integrable_sq_norm (S.memLp_of_D v hv).2) S.measurable_ρ hh ht₂ fun n => (hb n).2
    refine this.trans_eq (congrArg ENNReal.ofReal ?_)
    rw [← hexp]; field_simp

/-! ## Control: a one-dimensional model with a pure exponential solution -/

/-- The model measure, Lebesgue measure on `(0, ∞)`. -/
abbrev μhalf : Measure ℝ := volume.restrict (Ioi 0)

/-- The model operator `T v = v' + λ v`. -/
def modelT (lam : ℝ) (v : ℝ → ℝ) (t : ℝ) : ℝ := deriv v t + lam * v t

/-- The model domain: differentiable `L²(0, ∞)` functions with `T v ∈ L²`, tending to `0`. -/
def modelD (lam : ℝ) (v : ℝ → ℝ) : Prop :=
  Differentiable ℝ v ∧ MemLp v 2 μhalf ∧ MemLp (modelT lam v) 2 μhalf ∧ Tendsto v atTop (𝓝 0)

theorem IsProfile.deriv_eq {f f' : ℝ → ℝ} (hf : IsProfile f f') : f' = deriv f :=
  funext fun t => (hf.1 t).deriv.symm

theorem model_leibniz (lam : ℝ) (v : ℝ → ℝ) (hv : modelD lam v) (f f' : ℝ → ℝ)
    (hf : IsProfile f f') :
    modelD lam (fun z => f (id z) • v z) ∧
      modelT lam (fun z => f (id z) • v z) =
        fun z => f (id z) • modelT lam v z + f' (id z) • v z := by
  obtain ⟨hd, hv2, hT2, hlim⟩ := hv
  obtain ⟨-, ⟨C, hC⟩, ⟨C', hC'⟩⟩ := id hf
  have hder : ∀ t, deriv (fun z => f z * v z) t = f' t * v t + f t * deriv v t := fun t =>
    ((hf.1 t).mul (hd t).hasDerivAt).deriv
  have hT : modelT lam (fun z => f (id z) • v z) =
      fun z => f (id z) • modelT lam v z + f' (id z) • v z := by
    funext t; simp only [modelT, id, smul_eq_mul, hder]; ring
  refine ⟨⟨fun t => ((hf.1 t).differentiableAt.mul (hd t)), ?_, ?_, ?_⟩, hT⟩
  · exact hv2.of_le_mul (c := C) (hf.continuous.aestronglyMeasurable.mul hv2.aestronglyMeasurable)
      (Eventually.of_forall fun z => by
        simp only [id, smul_eq_mul, norm_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hC z) (abs_nonneg _))
  · rw [hT]
    have hf'm : Measurable f' := by rw [hf.deriv_eq]; exact measurable_deriv f
    refine (hT2.of_le_mul (c := C) (hf.continuous.aestronglyMeasurable.mul
      hT2.aestronglyMeasurable) (Eventually.of_forall fun z => ?_)).add
      (hv2.of_le_mul (c := C') (hf'm.aestronglyMeasurable.mul hv2.aestronglyMeasurable)
        (Eventually.of_forall fun z => ?_))
    · simp only [Pi.mul_apply, norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hC z) (abs_nonneg _)
    · simp only [id, smul_eq_mul, norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hC' z) (abs_nonneg _)
  · refine squeeze_zero_norm (a := fun z => C * ‖v z‖) (fun z => ?_) ?_
    · simp only [id, smul_eq_mul, norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hC z) (abs_nonneg _)
    · simpa using (hlim.norm.const_mul C)

/-- The model as a Combes–Thomas setting: `ρ = id`, `B v = v`, `C_f = 1`. -/
def modelSetting (lam : ℝ) : CTSetting μhalf ℝ ℝ where
  D := modelD lam
  T := modelT lam
  B := fun v => v
  ρ := id
  Cf := 1
  measurable_ρ := measurable_id
  memLp_of_D := fun _ hv => ⟨hv.2.1, hv.2.2.1⟩
  aesm_B := fun _ hv => hv.2.1.aestronglyMeasurable
  norm_B_le := fun _ _ z => by simp
  leibniz := model_leibniz lam

/-- **Coercivity of the model**: `λ² ∫ w² ≤ ∫ (w' + λ w)²` for `w` in the domain vanishing on
`(-∞, t₁]`, `t₁ ≥ 0` (integrate `(w²)' = 2 w w'` over `(0, ∞)`). -/
theorem model_coercive {lam t₁ : ℝ} (ht₁ : 0 ≤ t₁) (w : ℝ → ℝ)
    (hw : modelD lam w) (hw0 : ∀ z, id z ≤ t₁ → w z = 0) :
    lam ^ 2 * ∫ z, ‖w z‖ ^ 2 ∂μhalf ≤ ∫ z, ‖modelT lam w z‖ ^ 2 ∂μhalf := by
  obtain ⟨hd, hw2, hT2, hlim⟩ := hw
  have hw' : MemLp (deriv w) 2 μhalf := by
    have := hT2.sub (hw2.const_mul lam)
    refine this.congr_norm (measurable_deriv w).aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    simp [modelT]
  have hww' : Integrable (fun z => 2 * (w z * deriv w z)) μhalf :=
    (hw2.integrable_mul hw').const_mul 2
  have hftc : ∫ z, 2 * (w z * deriv w z) ∂μhalf = 0 := by
    have := integral_Ioi_of_hasDerivAt_of_tendsto (f := fun t => w t ^ 2)
      (f' := fun t => 2 * (w t * deriv w t)) (a := 0) (m := 0)
      (hd.continuous.pow 2).continuousWithinAt
      (fun x _ => by
        have := ((hd x).hasDerivAt).pow 2
        convert this using 1; simp; ring)
      hww' (by simpa using hlim.pow 2)
    rw [this, hw0 0 ht₁]; simp
  have hTi := integrable_sq_norm hT2
  have hwi := integrable_sq_norm hw2
  have hle : ∫ z, (lam ^ 2 * ‖w z‖ ^ 2 + lam * (2 * (w z * deriv w z))) ∂μhalf ≤
      ∫ z, ‖modelT lam w z‖ ^ 2 ∂μhalf := by
    refine integral_mono ((hwi.const_mul _).add (hww'.const_mul _)) hTi fun z => ?_
    simp only [modelT, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (deriv w z)]
  rw [integral_add (hwi.const_mul _) (hww'.const_mul _), integral_const_mul, integral_const_mul,
    hftc, mul_zero, add_zero] at hle
  exact hle

/-- The pure exponential `v₀ t = e^{-λ t}`. -/
def v₀ (lam : ℝ) (t : ℝ) : ℝ := exp (-lam * t)

theorem modelT_v₀ (lam : ℝ) : modelT lam (v₀ lam) = fun _ => 0 := by
  funext t
  have : HasDerivAt (v₀ lam) (exp (-lam * t) * -lam) t := by
    unfold v₀
    have h := ((hasDerivAt_id t).const_mul (-lam)).exp
    simp only [id_eq, mul_one] at h
    exact h
  simp only [modelT, this.deriv, v₀]; ring

theorem v₀_mem (lam : ℝ) (hlam : 0 < lam) : modelD lam (v₀ lam) := by
  refine ⟨fun t => ?_, ?_, ?_, ?_⟩
  · unfold v₀; fun_prop
  · have hm : AEStronglyMeasurable (v₀ lam) μhalf := by
      unfold v₀; exact (by fun_prop : Continuous fun t => exp (-lam * t)).aestronglyMeasurable
    refine (memLp_two_iff_integrable_sq hm).2 ?_
    have := exp_neg_integrableOn_Ioi 0 (show 0 < 2 * lam by linarith)
    refine this.congr_fun (fun t _ => ?_) measurableSet_Ioi
    simp only [v₀]; rw [← exp_nat_mul]; push_cast; ring_nf
  · rw [modelT_v₀]; exact MemLp.zero
  · have : Tendsto (fun t => -lam * t) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (by linarith)
    exact tendsto_exp_atBot.comp this

/-- In the model, the weighted norm of `v₀` on `{ρ ≥ t₂}` is infinite once `a ≥ λ`. -/
theorem model_weighted_eq_top {lam a t₂ : ℝ} (ha : lam ≤ a) (ht₂ : 0 ≤ t₂) :
    ∫⁻ z in {z | t₂ ≤ id z}, ENNReal.ofReal (exp (2 * a * (id z - t₂)) * ‖v₀ lam z‖ ^ 2) ∂μhalf =
      ⊤ := by
  have hmeas : MeasurableSet {z : ℝ | t₂ ≤ id z} := measurableSet_le measurable_const measurable_id
  have hlow : ∀ z ∈ {z : ℝ | t₂ ≤ id z},
      ENNReal.ofReal (exp (-(2 * a * t₂))) ≤
        ENNReal.ofReal (exp (2 * a * (id z - t₂)) * ‖v₀ lam z‖ ^ 2) := by
    intro z hz
    simp only [Set.mem_ofPred_eq, id] at hz
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [v₀, id, Real.norm_eq_abs, sq_abs, ← exp_nat_mul, ← exp_add]
    refine exp_le_exp.2 ?_
    push_cast
    nlinarith
  have hvol : μhalf {z : ℝ | t₂ ≤ id z} = ⊤ := by
    rw [Measure.restrict_apply hmeas]
    refine top_le_iff.1 ?_
    calc (⊤ : ENNReal) = volume (Ioi (t₂ + 1)) := (Real.volume_Ioi).symm
      _ ≤ volume ({z : ℝ | t₂ ≤ id z} ∩ Ioi 0) := by
        refine measure_mono fun z hz => ⟨?_, ?_⟩
        · simp only [Set.mem_ofPred_eq, id]; exact (mem_Ioi.1 hz).le.trans' (by linarith)
        · exact mem_Ioi.2 (by linarith [mem_Ioi.1 hz])
  refine top_le_iff.1 ?_
  calc (⊤ : ENNReal) = ENNReal.ofReal (exp (-(2 * a * t₂))) * μhalf {z : ℝ | t₂ ≤ id z} := by
        rw [hvol, ENNReal.mul_top (ENNReal.ofReal_pos.2 (exp_pos _)).ne']
    _ = ∫⁻ z in {z | t₂ ≤ id z}, ENNReal.ofReal (exp (-(2 * a * t₂))) ∂μhalf :=
        (setLIntegral_const _ _).symm
    _ ≤ _ := setLIntegral_mono' hmeas hlow

/-- **Control for rung 5a.** In the model `T v = v' + λ v` on `(0, ∞)` (`ρ = id`, `C_f = 1`),
`v₀ = e^{-λ t}` is in the domain and solves the weak equation, and `T` is coercive with
`c₀ = λ²` beyond any `t₁ ≥ 0`. So every hypothesis of `collar_decay` holds except
`4 C_f² a² ≤ c₀`, i.e. `a ≤ λ / 2`; and for `a ≥ λ` its conclusion fails: the weighted norm is
infinite. The admissible rate is sharp up to the factor `2`. -/
theorem collar_decay_control {lam : ℝ} (hlam : 0 < lam) :
    (modelSetting lam).D (v₀ lam) ∧
      (∀ t₁ : ℝ, ∀ w, (modelSetting lam).D w → (∀ z, (modelSetting lam).ρ z ≤ t₁ → w z = 0) →
        ∫ z, inner ℝ ((modelSetting lam).T (v₀ lam) z) ((modelSetting lam).T w z) ∂μhalf = 0) ∧
      (∀ t₁ : ℝ, 0 ≤ t₁ → ∀ w, (modelSetting lam).D w →
        (∀ z, (modelSetting lam).ρ z ≤ t₁ → w z = 0) →
        lam ^ 2 * ∫ z, ‖w z‖ ^ 2 ∂μhalf ≤ ∫ z, ‖(modelSetting lam).T w z‖ ^ 2 ∂μhalf) ∧
      (∀ a t₂ : ℝ, lam ≤ a → 0 ≤ t₂ →
        ∫⁻ z in {z | t₂ ≤ (modelSetting lam).ρ z},
          ENNReal.ofReal (exp (2 * a * ((modelSetting lam).ρ z - t₂)) * ‖v₀ lam z‖ ^ 2) ∂μhalf =
          ⊤) := by
  refine ⟨v₀_mem lam hlam, fun t₁ w _ _ => ?_, fun t₁ ht₁ w hw hw0 => model_coercive ht₁ w hw hw0,
    fun a t₂ ha ht₂ => model_weighted_eq_top ha ht₂⟩
  change ∫ z, inner ℝ (modelT lam (v₀ lam) z) (modelT lam w z) ∂μhalf = 0
  simp [modelT_v₀]

end MathlibExt.Analysis.Scattering.CombesThomasCollar3D
