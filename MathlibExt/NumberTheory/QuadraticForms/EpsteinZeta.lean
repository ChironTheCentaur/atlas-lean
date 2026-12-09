/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.BinaryTheta
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.NumberTheory.LSeries.MellinEqDirichlet

/-!
# The functional equation of the binary Epstein zeta function

For `z` in the upper half-plane let `Q_z(m, n) = |m + nz|² / Im z`
(`MetaMathlibExt.binaryQuadForm`). The Epstein zeta function of `Q_z` is
`Z_z(s) = ∑_{(m, n) ≠ (0, 0)} Q_z(m, n)^{-s}`, convergent for `Re s > 1`.

The completed function `Λ_z(s) = π^{-s} Γ(s) Z_z(s)` is the `Λ` of the functional-equation pair
`MetaMathlibExt.binaryThetaFEPair` built from the theta function `Θ_z` of `Q_z`: for `Re s > 1`
it is the Mellin transform of `Θ_z - 1`, which is summed term by term
(`MetaMathlibExt.hasSum_epsteinCompleted`). Mathlib's abstract Mellin functional equation
(`WeakFEPair`) then gives the continuation of `Λ_z`, its simple poles at `0` and `1` with
residues `-1` and `1`, and `Λ_z(s) = Λ_z(1 - s)`. Dividing by `π^{-s} Γ(s)`, written with the
entire function `1 / Γ(s + 1)`, gives the continuation `MetaMathlibExt.epsteinZeta` of `Z_z`,
analytic except for a simple pole at `1` of residue `π`, with `Z_z(0) = -1`.

## Main results

* `MetaMathlibExt.summable_one_div_binaryQuadForm_rpow`: `∑ Q_z(m, n)^{-σ}` converges for `σ > 1`.
* `MetaMathlibExt.hasSum_epsteinZeta`: for `Re s > 1`, `∑' Q_z^{-s} = Z_z(s)`.
* `MetaMathlibExt.epsteinZeta_binary_functionalEquation`: the full statement of Siegel's
  Chapter 1, Theorem 3, for binary forms.

## References

* C. L. Siegel, *Lectures on advanced analytic number theory*, Tata Institute of Fundamental
  Research Lectures on Mathematics 23 (1961), Chapter 1, Theorem 3 (p. 47) and the binary form
  `Q(x₁, x₂) = y⁻¹ |x₁ + x₂ z|²` (p. 48).
-/

@[expose] public section

set_option autoImplicit false

open Complex Filter
open scoped Topology

namespace MetaMathlibExt

/-- For $\operatorname{Im} z > 0$ and $(m, n) \ne (0, 0)$, $Q_z(m, n) > 0$. -/
theorem binaryQuadForm_pos {z : ℂ} (hz : 0 < z.im) {p : ℤ × ℤ} (hp : p ≠ (0, 0)) :
    0 < binaryQuadForm z p :=
  lt_of_lt_of_le (mul_pos (binaryQuadFormConst_pos hz) (by linarith [one_le_sq_add_sq hp]))
    (le_binaryQuadForm hz p)

/-- For $\operatorname{Im} z > 0$, $Q_z(m, n) = 0$ only at $(m, n) = (0, 0)$. -/
theorem binaryQuadForm_eq_zero_iff {z : ℂ} (hz : 0 < z.im) (p : ℤ × ℤ) :
    binaryQuadForm z p = 0 ↔ p = (0, 0) := by
  refine ⟨fun h => by_contra fun hp => (binaryQuadForm_pos hz hp).ne' h, fun h => ?_⟩
  subst h
  simp [binaryQuadForm]

/-- **Convergence of the binary Epstein zeta series.** For $\operatorname{Im} z > 0$ and
$\sigma > 1$, $\sum_{(m, n)} Q_z(m, n)^{-\sigma}$ converges (the term at $(0, 0)$ is $1/0 = 0$).
The proof compares with $\sum \|(n, m)\|_\infty^{-2\sigma}$ (Mathlib's
`EisensteinSeries.summable_one_div_norm_rpow`). -/
theorem summable_one_div_binaryQuadForm_rpow {z : ℂ} (hz : 0 < z.im) {σ : ℝ} (hσ : 1 < σ) :
    Summable fun p : ℤ × ℤ => 1 / binaryQuadForm z p ^ σ := by
  set c := binaryQuadFormConst z hz
  have hc : 0 < c := binaryQuadFormConst_pos hz
  let e : ℤ × ℤ ≃ (Fin 2 → ℤ) := (Equiv.prodComm ℤ ℤ).trans (finTwoArrowEquiv ℤ).symm
  have hs : Summable fun p : ℤ × ℤ => ‖e p‖ ^ (-(2 * σ)) :=
    (EisensteinSeries.summable_one_div_norm_rpow (by linarith)).comp_injective e.injective
  refine Summable.of_nonneg_of_le
    (fun p => div_nonneg zero_le_one (Real.rpow_nonneg (binaryQuadForm_nonneg hz p) _))
    (fun p => ?_) (hs.mul_left (c ^ (-σ)))
  by_cases hp : p = (0, 0)
  · subst hp
    rw [(binaryQuadForm_eq_zero_iff hz _).2 rfl, Real.zero_rpow (by linarith), div_zero]
    positivity
  have hQ := binaryQuadForm_pos hz hp
  have hep : e p = ![p.2, p.1] := rfl
  have hne : e p ≠ 0 := by
    intro h
    apply hp
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    rw [hep] at h0 h1
    exact Prod.ext (by simpa using h1) (by simpa using h0)
  have hnpos : 0 < ‖e p‖ := norm_pos_iff.2 hne
  have hnorm : ‖e p‖ ^ 2 ≤ (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 := by
    have hle : ‖e p‖ ≤ Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) := by
      rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
      intro i
      rw [Int.norm_eq_abs]
      fin_cases i
      · simp only [hep, Fin.zero_eta, Matrix.cons_val_zero]
        exact Real.abs_le_sqrt (by nlinarith)
      · simp only [hep, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
        exact Real.abs_le_sqrt (by nlinarith)
    calc ‖e p‖ ^ 2 ≤ Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hle 2
      _ = _ := Real.sq_sqrt (by positivity)
  have hlow : c * ‖e p‖ ^ 2 ≤ binaryQuadForm z p :=
    le_trans (mul_le_mul_of_nonneg_left hnorm hc.le) (le_binaryQuadForm hz p)
  rw [one_div, ← Real.rpow_neg hQ.le]
  calc binaryQuadForm z p ^ (-σ) ≤ (c * ‖e p‖ ^ 2) ^ (-σ) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hlow (by linarith)
    _ = c ^ (-σ) * ‖e p‖ ^ (-(2 * σ)) := by
        rw [Real.mul_rpow hc.le (by positivity), show -(2 * σ) = ((2 : ℕ) : ℝ) * (-σ) by
          push_cast; ring, Real.rpow_natCast_mul (norm_nonneg _)]

/-- For $t > 0$, $\Theta_z(t) - 1 = \sum_{(m, n) \ne (0, 0)} e^{-\pi Q_z(m, n) t}$, written as a
sum over $\mathbb{Z}^2$ whose term vanishes where $Q_z = 0$, i.e. at $(0, 0)$. -/
theorem hasSum_binaryTheta_sub_one {z : ℂ} (hz : 0 < z.im) {t : ℝ} (ht : 0 < t) :
    HasSum (fun p : ℤ × ℤ => if binaryQuadForm z p = 0 then 0 else
      (1 : ℂ) * (Real.exp (-Real.pi * binaryQuadForm z p * t) : ℂ)) (binaryTheta z t - 1) := by
  have h := (Complex.summable_ofReal.2 (summable_exp_neg_binaryQuadForm hz ht)).hasSum
  convert h.update (0, 0) 0 using 1
  · funext p
    by_cases hp : p = (0, 0)
    · subst hp
      simp [binaryQuadForm]
    · simp only [(binaryQuadForm_eq_zero_iff hz p).not.2 hp, ↓reduceIte,
        Function.update_of_ne hp, one_mul]
      congr 2
      ring
  · simp [binaryTheta, binaryQuadForm]
    ring

/-- **The completed Epstein zeta function as a Dirichlet series.** For $\operatorname{Re} s > 1$,
the $\Lambda$ of the theta pair `binaryThetaFEPair` is
$\sum_{(m, n)} \pi^{-s} \Gamma(s) Q_z(m, n)^{-s}$ (the term at $(0, 0)$ is $0$): the Mellin
transform of $\Theta_z - 1$ (`WeakFEPair.hasMellin`), summed term by term (Mathlib's
`hasSum_mellin_pi_mul₀`). -/
theorem hasSum_epsteinCompleted {z : ℂ} (hz : 0 < z.im) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun p : ℤ × ℤ => (Real.pi : ℂ) ^ (-s) * Gamma s * 1 / (binaryQuadForm z p : ℂ) ^ s)
      ((binaryThetaFEPair z hz).Λ s) := by
  have hM := ((binaryThetaFEPair z hz).hasMellin (s := s) (by simpa [binaryThetaFEPair])).2
  rw [← hM]
  refine hasSum_mellin_pi_mul₀ (binaryQuadForm_nonneg hz) (by linarith)
    (fun t ht => hasSum_binaryTheta_sub_one hz ht) ?_
  simpa using summable_one_div_binaryQuadForm_rpow hz hs

/-- The completed binary Epstein zeta function $\Lambda_z(s) = \pi^{-s} \Gamma(s) Z_z(s)$, as the
$\Lambda$ of the theta pair `binaryThetaFEPair`: for $\operatorname{Re} s > 1$ it is the
Dirichlet series `hasSum_epsteinCompleted`, and it continues meromorphically to $\mathbb{C}$. -/
noncomputable def epsteinCompleted (z : ℂ) (hz : 0 < z.im) : ℂ → ℂ :=
  (binaryThetaFEPair z hz).Λ

/-- **The binary Epstein zeta function** $Z_z(s)$, continued to $\mathbb{C}$ as
$\pi^s (s \Lambda_0(s) - 1 - s/(1 - s)) / \Gamma(s + 1)$, where $\Lambda_0$ is the entire part of
the theta pair; away from $s = 0, 1$ this is $\pi^s \Lambda_z(s) / \Gamma(s)$. -/
noncomputable def epsteinZeta (z : ℂ) (hz : 0 < z.im) (s : ℂ) : ℂ :=
  (Real.pi : ℂ) ^ s * (s * (binaryThetaFEPair z hz).Λ₀ s - 1 - s / (1 - s)) * (Gamma (s + 1))⁻¹

/-- $\Lambda_z(s) = \Lambda_0(s) - 1/s - 1/(1 - s)$. -/
theorem epsteinCompleted_eq (z : ℂ) (hz : 0 < z.im) (s : ℂ) :
    epsteinCompleted z hz s = (binaryThetaFEPair z hz).Λ₀ s - 1 / s - 1 / (1 - s) := by
  simp [epsteinCompleted, WeakFEPair.Λ, binaryThetaFEPair]

/-- For $s \ne 0$, $Z_z(s) = \pi^s \cdot s \Lambda_z(s) / \Gamma(s + 1)$. -/
theorem epsteinZeta_eq_of_ne_zero (z : ℂ) (hz : 0 < z.im) {s : ℂ} (hs : s ≠ 0) :
    epsteinZeta z hz s = (Real.pi : ℂ) ^ s * (s * epsteinCompleted z hz s) *
      (Gamma (s + 1))⁻¹ := by
  rw [epsteinZeta, epsteinCompleted_eq]
  congr 2
  rw [mul_sub, mul_sub, mul_one_div_cancel hs, mul_one_div]

/-- Away from $s = 1$ and the poles of $\Gamma$, $\Lambda_z(s) = \pi^{-s} \Gamma(s) Z_z(s)$. -/
theorem epsteinCompleted_eq_mul (z : ℂ) (hz : 0 < z.im) {s : ℂ} (hn : ∀ n : ℕ, s ≠ -(n : ℂ)) :
    epsteinCompleted z hz s = (Real.pi : ℂ) ^ (-s) * Gamma s * epsteinZeta z hz s := by
  have hs0 : s ≠ 0 := by simpa using hn 0
  have hΓ : Gamma s ≠ 0 := Complex.Gamma_ne_zero hn
  have hπ : (Real.pi : ℂ) ^ s ≠ 0 :=
    (cpow_ne_zero_iff).2 (Or.inl (ofReal_ne_zero.2 Real.pi_ne_zero))
  rw [epsteinZeta_eq_of_ne_zero z hz hs0, Complex.Gamma_add_one s hs0, cpow_neg]
  field_simp

/-- **The Epstein zeta series.** For $\operatorname{Re} s > 1$,
$\sum_{(m, n) \ne (0, 0)} Q_z(m, n)^{-s} = Z_z(s)$. -/
theorem hasSum_epsteinZeta {z : ℂ} (hz : 0 < z.im) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun p : {p : ℤ × ℤ // p ≠ (0, 0)} =>
      ((binaryQuadForm z p.val : ℝ) : ℂ) ^ (-s)) (epsteinZeta z hz s) := by
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs; linarith
  have hn : ∀ n : ℕ, s ≠ -(n : ℂ) := fun n h => by
    have := congrArg Complex.re h
    simp at this
    linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  have hΓ : Gamma s ≠ 0 := Complex.Gamma_ne_zero hn
  have hπ : (Real.pi : ℂ) ^ s ≠ 0 :=
    (cpow_ne_zero_iff).2 (Or.inl (ofReal_ne_zero.2 Real.pi_ne_zero))
  have h := (hasSum_epsteinCompleted hz hs).mul_left ((Real.pi : ℂ) ^ s * (Gamma s)⁻¹)
  have hval : (Real.pi : ℂ) ^ s * (Gamma s)⁻¹ * (binaryThetaFEPair z hz).Λ s =
      epsteinZeta z hz s := by
    rw [epsteinZeta_eq_of_ne_zero z hz hs0, Complex.Gamma_add_one s hs0]
    simp only [epsteinCompleted]
    field_simp
  rw [hval] at h
  have hfun : (fun p : ℤ × ℤ => (Real.pi : ℂ) ^ s * (Gamma s)⁻¹ *
      ((Real.pi : ℂ) ^ (-s) * Gamma s * 1 / (binaryQuadForm z p : ℂ) ^ s)) =
      fun p => ((binaryQuadForm z p : ℝ) : ℂ) ^ (-s) := by
    funext p
    rw [cpow_neg, cpow_neg]
    field_simp
  rw [hfun] at h
  refine (hasSum_subtype_iff_of_support_subset (s := {p : ℤ × ℤ | p ≠ (0, 0)}) ?_).2 h
  intro p hp
  by_contra h0
  apply hp
  have h0' : p = (0, 0) := by simpa using h0
  subst h0'
  simp [binaryQuadForm, zero_cpow (neg_ne_zero.2 hs0)]

/-- $Z_z$ is analytic away from $s = 1$. -/
theorem analyticAt_epsteinZeta (z : ℂ) (hz : 0 < z.im) {s : ℂ} (hs : s ≠ 1) :
    AnalyticAt ℂ (epsteinZeta z hz) s := by
  rw [analyticAt_iff_eventually_differentiableAt]
  filter_upwards [isOpen_ne.mem_nhds hs] with w hw
  have h1 : (1 : ℂ) - w ≠ 0 := sub_ne_zero.2 (Ne.symm hw)
  have hΛ₀ := (binaryThetaFEPair z hz).differentiable_Λ₀ w
  have hπ : DifferentiableAt ℂ (fun w : ℂ => (Real.pi : ℂ) ^ w) w :=
    (differentiableAt_id.const_cpow (Or.inl (ofReal_ne_zero.2 Real.pi_ne_zero)))
  have hΓ : DifferentiableAt ℂ (fun w : ℂ => (Gamma (w + 1))⁻¹) w :=
    DifferentiableAt.comp (g := fun s : ℂ => (Gamma s)⁻¹) (f := fun w : ℂ => w + 1) w
      (Complex.differentiable_one_div_Gamma (w + 1)) (differentiableAt_id.add_const (1 : ℂ))
  unfold epsteinZeta
  exact (hπ.mul (((differentiableAt_id.mul hΛ₀).sub_const 1).sub
    (differentiableAt_id.div ((differentiableAt_const 1).sub differentiableAt_id) h1))).mul hΓ

/-- $Z_z(0) = -1$. -/
theorem epsteinZeta_zero (z : ℂ) (hz : 0 < z.im) : epsteinZeta z hz 0 = -1 := by
  simp [epsteinZeta, Complex.Gamma_one]

/-- **The residue of $Z_z$ at $s = 1$ is $\pi$.** -/
theorem tendsto_sub_one_mul_epsteinZeta (z : ℂ) (hz : 0 < z.im) :
    Tendsto (fun s => (s - 1) * epsteinZeta z hz s) (𝓝[≠] 1) (𝓝 (Real.pi : ℂ)) := by
  set P := binaryThetaFEPair z hz
  let G : ℂ → ℂ := fun s =>
    (Real.pi : ℂ) ^ s * (s * (s - 1) * P.Λ₀ s - (s - 1) + s) * (Gamma (s + 1))⁻¹
  have hG : Continuous G := by
    have hπ : Continuous fun w : ℂ => (Real.pi : ℂ) ^ w :=
      continuous_id.const_cpow (Or.inl (ofReal_ne_zero.2 Real.pi_ne_zero))
    have hΓ : Continuous fun w : ℂ => (Gamma (w + 1))⁻¹ :=
      Complex.differentiable_one_div_Gamma.continuous.comp (continuous_id.add continuous_const)
    exact (hπ.mul ((((continuous_id.mul (continuous_id.sub continuous_const)).mul
      P.differentiable_Λ₀.continuous).sub (continuous_id.sub continuous_const)).add
      continuous_id)).mul hΓ
  have hG1 : G 1 = Real.pi := by
    simp only [G, sub_self, mul_zero, zero_mul, zero_add, cpow_one, mul_one]
    rw [Complex.Gamma_add_one 1 one_ne_zero, Complex.Gamma_one, mul_one, inv_one, mul_one]
  rw [← hG1]
  refine (hG.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 1)
  have h1 : (1 : ℂ) - s ≠ 0 := sub_ne_zero.2 (Ne.symm hs)
  simp only [G, epsteinZeta]
  field_simp
  ring

/-- $\Lambda_z$ is analytic away from $s = 0, 1$. -/
theorem analyticAt_epsteinCompleted (z : ℂ) (hz : 0 < z.im) {s : ℂ} (hs0 : s ≠ 0)
    (hs1 : s ≠ 1) : AnalyticAt ℂ (epsteinCompleted z hz) s := by
  rw [analyticAt_iff_eventually_differentiableAt]
  filter_upwards [isOpen_ne.mem_nhds hs0, isOpen_ne.mem_nhds hs1] with w hw0 hw1
  exact (binaryThetaFEPair z hz).differentiableAt_Λ (Or.inl hw0)
    (Or.inl (by simpa [binaryThetaFEPair] using hw1))

/-- The residue of $\Lambda_z$ at $s = 0$ is $-1$. -/
theorem tendsto_mul_epsteinCompleted_zero (z : ℂ) (hz : 0 < z.im) :
    Tendsto (fun s => s * epsteinCompleted z hz s) (𝓝[≠] 0) (𝓝 (-1)) := by
  simpa [epsteinCompleted, binaryThetaFEPair] using (binaryThetaFEPair z hz).Λ_residue_zero

/-- The residue of $\Lambda_z$ at $s = 1$ is $1$. -/
theorem tendsto_sub_one_mul_epsteinCompleted (z : ℂ) (hz : 0 < z.im) :
    Tendsto (fun s => (s - 1) * epsteinCompleted z hz s) (𝓝[≠] 1) (𝓝 1) := by
  simpa [epsteinCompleted, binaryThetaFEPair] using (binaryThetaFEPair z hz).Λ_residue_k

/-- The theta pair is its own dual: $f = g$ and $\varepsilon = 1$. -/
theorem binaryThetaFEPair_symm (z : ℂ) (hz : 0 < z.im) :
    (binaryThetaFEPair z hz).symm = binaryThetaFEPair z hz := by
  unfold WeakFEPair.symm binaryThetaFEPair
  congr 1
  exact inv_one

/-- **The functional equation** $\Lambda_z(s) = \Lambda_z(1 - s)$. -/
theorem epsteinCompleted_one_sub (z : ℂ) (hz : 0 < z.im) (s : ℂ) :
    epsteinCompleted z hz (1 - s) = epsteinCompleted z hz s := by
  have h := (binaryThetaFEPair z hz).functional_equation s
  rw [binaryThetaFEPair_symm] at h
  simpa [epsteinCompleted, binaryThetaFEPair] using h

/-- **Binary Epstein zeta functional equation.** For $\operatorname{Im} z > 0$, the sum of
$Q_z(m,n)^{-s}$ over all nonzero integer pairs, with $Q_z(m,n) = |m+nz|^2/\operatorname{Im} z$,
converges for $\operatorname{Re} s > 1$. Its meromorphic continuation $Z$ has only a simple pole
at $1$ of residue $\pi$, and $Z(0)=-1$.

The completed function $\Lambda$ agrees with $\pi^{-s}\Gamma(s) Z(s)$ where the factors are
regular, and continues across the negative integers. Its only poles are simple, at $0$ and $1$,
with residues $-1$ and $1$ respectively. Away from those poles, $\Lambda(s)=\Lambda(1-s)$.
The Lean functions need not take any particular value at their actual poles.

Source: C. L. Siegel, *Lectures on advanced analytic number theory*, TIFR Lectures on
Mathematics 23, Chapter 1, Theorem 3 (p. 47) and the binary specialization (p. 48). -/
theorem epsteinZeta_binary_functionalEquation (z : ℂ) (hz : 0 < z.im) :
    ∃ Z Λ : ℂ → ℂ,
      (∀ s : ℂ, 1 < s.re →
        HasSum (fun p : {p : ℤ × ℤ // p ≠ (0, 0)} ↦
          Complex.cpow ((Complex.normSq ((p.val.1 : ℂ) + (p.val.2 : ℂ) * z) / z.im : ℝ) : ℂ)
            (-s)) (Z s)) ∧
      (∀ s : ℂ, s ≠ 1 → AnalyticAt ℂ Z s) ∧
      Tendsto (fun s ↦ (s - 1) * Z s) (𝓝[≠] 1) (𝓝 (Real.pi : ℂ)) ∧
      Z 0 = -1 ∧
      (∀ s : ℂ, s ≠ 0 → s ≠ 1 → AnalyticAt ℂ Λ s) ∧
      Tendsto (fun s ↦ s * Λ s) (𝓝[≠] 0) (𝓝 (-1)) ∧
      Tendsto (fun s ↦ (s - 1) * Λ s) (𝓝[≠] 1) (𝓝 1) ∧
      (∀ s : ℂ, s ≠ 1 → (∀ n : ℕ, s ≠ -(n : ℂ)) →
        Λ s = Complex.cpow (Real.pi : ℂ) (-s) * Complex.Gamma s * Z s) ∧
      (∀ s : ℂ, s ≠ 0 → s ≠ 1 → Λ s = Λ (1 - s)) :=
  ⟨epsteinZeta z hz, epsteinCompleted z hz, fun _ hs => hasSum_epsteinZeta hz hs,
    fun _ hs => analyticAt_epsteinZeta z hz hs, tendsto_sub_one_mul_epsteinZeta z hz,
    epsteinZeta_zero z hz, fun _ hs0 hs1 => analyticAt_epsteinCompleted z hz hs0 hs1,
    tendsto_mul_epsteinCompleted_zero z hz, tendsto_sub_one_mul_epsteinCompleted z hz,
    fun _ _ hn => epsteinCompleted_eq_mul z hz hn,
    fun s _ _ => (epsteinCompleted_one_sub z hz s).symm⟩

end MetaMathlibExt

end
