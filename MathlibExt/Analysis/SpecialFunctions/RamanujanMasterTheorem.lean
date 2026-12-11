/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.RamanujanMaster.MellinG
public import MathlibExt.Analysis.SpecialFunctions.RamanujanMaster.MellinH

/-!
# Ramanujan's master theorem

`MetaMathlibExt.Ramanujan_master_theorem`: if `φ` is holomorphic on `Re z > -b` with
`|φ(u + iv)| ≤ C e^{P |v|}` (`P < π`), `F(x) = ∑ φ(k) (-x)^k / k!` and `x^{s-1} F(x)` is integrable on
`(0, ∞)` for some `0 < Re s < b`, then `∫₀^∞ x^{s-1} F(x) dx = Γ(s) φ(-s)`.

The proof does not use the Mellin–Barnes integral of `Γ(z) φ(-z)` itself, which diverges for
`π/2 ≤ P < π`. It smooths with Hardy's weight `e^{-t} t^m` (`m ≥ b`): with
`G(y) = ∫₀^∞ e^{-t} t^m F(y t) dt` and the kernel `K(z) = Γ(z) Γ(m + 1 - z) φ(-z)`, which decays like
`e^{-(π - P) |Im z|}`,

* `2π G(y) = ∫ K(c + it) y^{-(c + it)} dt` for `0 < y < 1` by residues and term-by-term integration
  (`RamanujanMaster.Residues`, `RamanujanMaster.Series`), and for all `y > 0` by the identity theorem in
  `log y` (`RamanujanMaster.Continuation`);
* the Mellin transform of the left side is `2π Γ(m + 1 - s) ∫₀^∞ x^{s-1} F(x) dx`
  (`RamanujanMaster.MellinG`), that of the right side is `2π K(s)` (`RamanujanMaster.MellinH`);
* `Γ(m + 1 - s) ≠ 0` cancels.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Ramanujan's master theorem.** Let $a$ and $b$ be real numbers with $0 < a < b$, and let
$s$ be a complex number with $a < \operatorname{Re} s < b$. Let $\varphi$ be a function from
$\mathbb{C}$ to $\mathbb{C}$ that is analytic on the half-plane $\operatorname{Re} z > -b$, and
suppose there are real constants $C > 0$ and $P < \pi$ such that
$|\varphi(u + iv)| \le C e^{P|v|}$ for all real $u$ and $v$ with $u > -b$. Let $F$ be a function
from $\mathbb{R}$ to $\mathbb{C}$ such that for every real $x > 0$ the series
$\sum_{k=0}^{\infty} \varphi(k)\,(-x)^k / k!$ converges unconditionally to $F(x)$, and suppose
that $x \mapsto x^{s-1} F(x)$ is Lebesgue integrable on $(0, \infty)$, where
$x^{s-1} = e^{(s-1)\log x}$. Then

$$\int_0^\infty x^{s-1} F(x)\,dx = \Gamma(s)\,\varphi(-s).$$

This is a specialization of the theorem: the growth bound on $\varphi$ is uniform in
$\operatorname{Re} z$, and integrability of $x^{s-1} F(x)$ is assumed rather than derived.

Source: https://en.wikipedia.org/wiki/Ramanujan%27s_master_theorem
(Raw: `int_0^infty x^{s-1} sum_k phi(k)(-x)^k/k! dx = Gamma(s) phi(-s)`.) -/
theorem Ramanujan_master_theorem
    (φ : ℂ → ℂ) (F : ℝ → ℂ) (a b : ℝ) (s : ℂ)
    (ha : 0 < a) (hab : a < b)
    (hs : a < s.re ∧ s.re < b)
    (hφ : AnalyticOn ℂ φ {z : ℂ | -b < z.re})
    (hgrowth : ∃ C : ℝ, 0 < C ∧ ∃ P : ℝ, P < Real.pi ∧
      ∀ u v : ℝ, -b < u → ‖φ (Complex.mk u v)‖ ≤ C * Real.exp (P * |v|))
    (hF : ∀ x : ℝ, 0 < x →
      HasSum (fun k : ℕ => φ (k : ℂ) * (-(x : ℂ)) ^ k / (k.factorial : ℂ)) (F x))
    (hint : MeasureTheory.IntegrableOn
      (fun x : ℝ => ((x : ℂ) ^ (s - 1) * F x : ℂ))
      (Set.Ioi (0 : ℝ)) MeasureTheory.volume)
    : ∫ x in Set.Ioi (0 : ℝ), ((x : ℂ) ^ (s - 1) * F x) ∂MeasureTheory.volume
      = Complex.Gamma s * φ (-s)
    := by
  have _hab := hab
  obtain ⟨C, hC, P, hP, hbd⟩ := hgrowth
  have hb : 0 < b := by linarith
  have H : RamanujanMaster.Hyp φ b C P :=
    { hb := hb
      hdiff := hφ.differentiableOn
      hC := hC
      hP := hP
      hbound := fun z hz => by simpa using hbd z.re z.im hz }
  set m := ⌈b⌉₊
  have hm : b ≤ m := Nat.le_ceil b
  have hφk : ∀ k : ℕ, ‖φ k‖ ≤ C := fun k => by
    have := H.hbound k (by
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      simp; linarith)
    simpa using this
  have hFc := RamanujanMaster.continuousOn_of_hasSum hF hφk
  have hFm : MeasureTheory.AEStronglyMeasurable F (MeasureTheory.volume.restrict (Set.Ioi 0)) :=
    hFc.aestronglyMeasurable measurableSet_Ioi
  have hFi : MeasureTheory.IntegrableOn (fun x : ℝ => x ^ (s.re - 1) * ‖F x‖) (Set.Ioi 0) := by
    refine MeasureTheory.IntegrableOn.congr_fun hint.norm (fun x hx => ?_) measurableSet_Ioi
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx]
    simp
  have h1 := RamanujanMaster.integral_cpow_mul_Gfun (m := m) hFc (by linarith) hint
  have h2 := H.integral_cpow_mul_two_pi_Gfun hm hF (σ := s.re) (by linarith) hFm hFi
    (by linarith) hs.2
  have h3 : ∫ y in Set.Ioi (0 : ℝ), (y : ℂ) ^ (s - 1) * (2 * Real.pi * RamanujanMaster.Gfun F m y) =
      2 * Real.pi * ∫ y in Set.Ioi (0 : ℝ), (y : ℂ) ^ (s - 1) * RamanujanMaster.Gfun F m y := by
    rw [← MeasureTheory.integral_const_mul]
    congr 1; funext y; ring
  rw [h3, h1] at h2
  unfold RamanujanMaster.kernel at h2
  have hΓ : Complex.Gamma ((m : ℂ) + 1 - s) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hπ : (2 * Real.pi : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero]
  apply mul_left_cancel₀ (mul_ne_zero hπ hΓ)
  linear_combination h2

end

end MetaMathlibExt
