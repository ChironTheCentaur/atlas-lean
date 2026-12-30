/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib
public import MathlibExt.Analysis.Scattering.FixedLambdaAnisoCutoffScalarNormal3D

/-!
# Absorbing a symmetric remainder in the `H^{-1/2}` form, and the frozen `L² → H¹` bound (BR-9b-2a)

First half of the curved-vs-frozen comparison in the Uhlmann–Vasy (Invent. Math. 205 (2016) 83–120,
arXiv 1210.2084, §3) scalar argument at ONE fixed `λ`, avoiding pseudodifferential calculus.

**The absorption lemma.** If `R` is symmetric and `‖Λ R u‖ ≤ ε ‖u‖`, `Λ = (λ² - Δ)^{1/2}`, then
`|⟨f, R f⟩| ≤ ε ‖Λ^{-1/2} f‖²`, so an error with this bound is absorbed by the `H^{-1/2}` lower
bound of `FixedLambdaAnisoCutoffScalarNormal3D`. It is proved abstractly:
* `norm_apply_le_of_iterate`: a symmetric `T` on an inner product space with
  `‖T^m u‖ ≤ C ε^m M(u)` for all `m` has `‖T u‖ ≤ ε ‖u‖` (iterated Cauchy–Schwarz
  `‖T^k u‖² ≤ ‖u‖ ‖T^{2k} u‖`, `2^n`-th roots, `n → ∞`);
* `norm_inner_le_halfNorm`: for symmetric `R` and a symmetric invertible `P` (the role of `Λ^{1/2}`)
  with inverse `Q`, `‖Q u‖ ≤ q ‖u‖` and `‖P (P (R u))‖ ≤ ε ‖u‖`, one has `|⟨R f, f⟩| ≤ ε ‖Q f‖²`
  (apply the first to `T = P R P = Q (P P R) P`).
The space `E` is any common domain of `P`, `Q`, `R` (for instance the `H^∞` functions); producing
it for the curved remainder is part of BR-9b-2b, not this file.

**The frozen operator is smoothing of order one.** For #1535's anisotropic cut-off operator with an
invertible frame (`a₀ |ξ'|² ≤ |Aᵀ ξ'|²`, `a₀ > 0`; `det_sq_le` gives `a₀ = det A² / ‖A‖²_F`):
* `AnisoAdm.symbol_upper`: `σ(ξ) ≤ 3π² / √(κ_min m / K · (λ + π² ‖ξ‖²))`, `m = min K (min 1 a₀)`;
* `fourier_genOp`: `𝓕 (N f) = σ · 𝓕 f` for every Schwartz `f` and every weighted line family;
* `AnisoAdm.aniso_normal_op_H1` (headline):
  `∫ (λ + π² ‖ξ‖²) ‖𝓕 (N f)‖² ≤ 9 π⁴ K / (κ_min m) ∫ ‖𝓕 f‖²`, with the left side integrable.
`frame_lower` supplies the hypothesis on `A` from `det A ≠ 0`. For a degenerate `A` the symbol does
not decay along `ker Aᵀ × {0}`, so no `H¹` gain is expected there (not formalized).

## Scope

Nothing here is about the curved operator: whether the curved-minus-frozen remainder satisfies
`‖Λ R u‖ ≤ ε ‖u‖` with small `ε` is BR-9b-2b. Symmetry of `R` is essential: without it the
argument gives only `ε ‖f‖_{L²} ‖f‖_{H^{-1}}`. UV's conjugated operator need not be symmetric, so
BR-9b-2b must show `R` is symmetric, or use `(R + R*) / 2`, which needs the bound for `R*` too.
The `H^{-1/2}` norm here is `‖Λ^{-1/2} f‖` with `Λ = (λ² - Δ)^{1/2}`: it pairs with #1535's
`AnisoAdm.aniso_normal_op_Hminushalf` (`λ ≥ 1`), and the remainder is absorbed when `ε` is below
that lower-bound constant. Mathematics classical (iterated Cauchy–Schwarz /
Heinz-type interpolation; X-ray normal operators are of order `-1`); first formalization here.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.FixedLambdaHalfSobolevRemainderBound3D

open MeasureTheory Real RCLike
open scoped SchwartzMap FourierTransform
open MathlibExt.Analysis.Scattering.FixedLambdaAnisoCutoffScalarNormal3D
open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D

/-! ## The absorption lemma (abstract) -/

section Abstract

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
local notation "⟪" x ", " y "⟫" => inner 𝕜 x y

theorem norm_iterate_sq_le (T : E →ₗ[𝕜] E) (hT : ∀ u v, ⟪T u, v⟫ = ⟪u, T v⟫) (k : ℕ) (u : E) :
    ‖(T ^ k) u‖ ^ 2 ≤ ‖u‖ * ‖(T ^ (2 * k)) u‖ := by
  have hsym : ∀ j : ℕ, ∀ v w, ⟪(T ^ j) v, w⟫ = ⟪v, (T ^ j) w⟫ := by
    intro j; induction j with
    | zero => simp
    | succ j ih =>
      intro v w
      calc ⟪(T ^ (j + 1)) v, w⟫ = ⟪T ((T ^ j) v), w⟫ := by rw [pow_succ', mul_apply_eq_comp]
        _ = ⟪v, (T ^ j) (T w)⟫ := by rw [hT, ih]
        _ = ⟪v, (T ^ (j + 1)) w⟫ := by rw [pow_succ, mul_apply_eq_comp]
  have h1 : ‖(T ^ k) u‖ ^ 2 = re ⟪u, (T ^ (2 * k)) u⟫ := by
    rw [two_mul, pow_add, mul_apply_eq_comp, ← hsym, ← inner_self_eq_norm_sq (𝕜 := 𝕜)]
  rw [h1]
  exact (re_le_norm _).trans (norm_inner_le_norm _ _)

theorem norm_pow_two_pow_le (T : E →ₗ[𝕜] E) (hT : ∀ u v, ⟪T u, v⟫ = ⟪u, T v⟫) (n : ℕ) (u : E) :
    ‖T u‖ ^ (2 ^ n) ≤ ‖u‖ ^ (2 ^ n - 1) * ‖(T ^ (2 ^ n)) u‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hs := norm_iterate_sq_le T hT (2 ^ n) u
    have hp : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    calc ‖T u‖ ^ (2 ^ (n + 1)) = (‖T u‖ ^ (2 ^ n)) ^ 2 := by rw [← pow_mul, pow_succ]
      _ ≤ (‖u‖ ^ (2 ^ n - 1) * ‖(T ^ (2 ^ n)) u‖) ^ 2 :=
          pow_le_pow_left₀ (by positivity) ih 2
      _ = (‖u‖ ^ (2 ^ n - 1)) ^ 2 * ‖(T ^ (2 ^ n)) u‖ ^ 2 := by ring
      _ ≤ (‖u‖ ^ (2 ^ n - 1)) ^ 2 * (‖u‖ * ‖(T ^ (2 * 2 ^ n)) u‖) :=
          mul_le_mul_of_nonneg_left hs (by positivity)
      _ = ‖u‖ ^ (2 ^ (n + 1) - 1) * ‖(T ^ (2 ^ (n + 1))) u‖ := by
          rw [show 2 * 2 ^ n = 2 ^ (n + 1) by ring, ← pow_mul, ← mul_assoc, ← pow_succ]
          congr 2; rw [pow_succ]; omega

/-- **Iterated Cauchy–Schwarz.** A symmetric `T` whose powers grow at most like `C ε ^ m M(u)`
has operator norm at most `ε` (the elementary form of `‖T‖ = spectral radius` for symmetric `T`). -/
theorem norm_apply_le_of_iterate (T : E →ₗ[𝕜] E) (hT : ∀ u v, ⟪T u, v⟫ = ⟪u, T v⟫)
    {ε C : ℝ} (hε : 0 ≤ ε) (M : E → ℝ) (hM : ∀ (m : ℕ) u, ‖(T ^ m) u‖ ≤ C * ε ^ m * M u) (u : E) :
    ‖T u‖ ≤ ε * ‖u‖ := by
  by_contra hlt
  push Not at hlt
  have hTu : 0 < ‖T u‖ := lt_of_le_of_lt (by positivity) hlt
  have hb : ∀ n : ℕ, ‖T u‖ ^ (2 ^ n) ≤ (ε * ‖u‖) ^ (2 ^ n) * (C * M u / ‖u‖) ∨ u = 0 := by
    intro n
    rcases eq_or_ne u 0 with h0 | h0
    · exact Or.inr h0
    left
    have hu : 0 < ‖u‖ := norm_pos_iff.2 h0
    have h := (norm_pow_two_pow_le T hT n u).trans
      (mul_le_mul_of_nonneg_left (hM _ u) (by positivity))
    have hp : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have he : ‖u‖ ^ (2 ^ n - 1) = ‖u‖ ^ (2 ^ n) / ‖u‖ := by
      rw [eq_div_iff hu.ne', ← pow_succ]; congr 1; omega
    rw [he] at h
    calc ‖T u‖ ^ (2 ^ n) ≤ ‖u‖ ^ (2 ^ n) / ‖u‖ * (C * ε ^ 2 ^ n * M u) := h
      _ = (ε * ‖u‖) ^ (2 ^ n) * (C * M u / ‖u‖) := by rw [mul_pow]; ring
  rcases eq_or_ne u 0 with h0 | h0
  · subst h0; simp at hTu
  have hu : 0 < ‖u‖ := norm_pos_iff.2 h0
  have hεu : 0 < ε * ‖u‖ := by
    rcases hε.lt_or_eq with h | h
    · positivity
    · exfalso
      rcases hb 0 with h1 | h1
      · rw [← h] at h1; simp at h1
        have := (norm_pow_two_pow_le T hT 0 u).trans
          (mul_le_mul_of_nonneg_left (hM 1 u) (by positivity))
        simp [← h] at this
        simp [this] at hTu
      · exact h0 h1
  set a := ‖T u‖ / (ε * ‖u‖)
  have ha : 1 < a := (one_lt_div hεu).2 hlt
  set K := C * M u / ‖u‖
  have hK : ∀ n : ℕ, a ^ (2 ^ n) ≤ K := by
    intro n
    rcases hb n with h1 | h1
    · rw [div_pow, div_le_iff₀ (by positivity)]; linarith
    · exact absurd h1 h0
  obtain ⟨n, hn⟩ := exists_nat_gt (K / (a - 1))
  have hbern := one_add_mul_le_pow (show (-2 : ℝ) ≤ a - 1 by linarith) (2 ^ n)
  have h2n : (n : ℝ) ≤ (2 ^ n : ℕ) := by exact_mod_cast (Nat.lt_two_pow_self).le
  have : K < (2 ^ n : ℕ) * (a - 1) := by
    rw [div_lt_iff₀ (by linarith)] at hn; nlinarith
  have := hK n
  simp only [add_sub_cancel] at hbern
  push_cast at *
  nlinarith

theorem abs_re_inner_le_of_iterate (T : E →ₗ[𝕜] E) (hT : ∀ u v, ⟪T u, v⟫ = ⟪u, T v⟫)
    {ε C : ℝ} (hε : 0 ≤ ε) (M : E → ℝ) (hM : ∀ (m : ℕ) u, ‖(T ^ m) u‖ ≤ C * ε ^ m * M u) (u : E) :
    ‖⟪T u, u⟫‖ ≤ ε * ‖u‖ ^ 2 :=
  (norm_inner_le_norm _ _).trans (by
    have := norm_apply_le_of_iterate T hT hε M hM u
    nlinarith [norm_nonneg u])

theorem norm_inner_le_halfNorm (R P Q : E →ₗ[𝕜] E) (hR : ∀ u v, ⟪R u, v⟫ = ⟪u, R v⟫)
    (hP : ∀ u v, ⟪P u, v⟫ = ⟪u, P v⟫) (hPQ : ∀ u, P (Q u) = u) (hQP : ∀ u, Q (P u) = u)
    {q ε : ℝ} (hq : 0 ≤ q) (hQ : ∀ u, ‖Q u‖ ≤ q * ‖u‖) (hε : 0 ≤ ε)
    (hRP : ∀ u, ‖P (P (R u))‖ ≤ ε * ‖u‖) (f : E) : ‖⟪R f, f⟫‖ ≤ ε * ‖Q f‖ ^ 2 := by
  set T : E →ₗ[𝕜] E := P ∘ₗ R ∘ₗ P with hTdef
  set S : E →ₗ[𝕜] E := P ∘ₗ P ∘ₗ R with hSdef
  have hT : ∀ u v, ⟪T u, v⟫ = ⟪u, T v⟫ := by
    intro u v; simp only [hTdef, LinearMap.comp_apply]; rw [hP, hR, hP]
  have hS : ∀ (m : ℕ) v, ‖(S ^ m) v‖ ≤ ε ^ m * ‖v‖ := by
    intro m; induction m with
    | zero => intro v; simp
    | succ m ih =>
      intro v
      rw [pow_succ', mul_apply_eq_comp]
      calc ‖S ((S ^ m) v)‖ ≤ ε * ‖(S ^ m) v‖ := hRP _
        _ ≤ ε * (ε ^ m * ‖v‖) := mul_le_mul_of_nonneg_left (ih v) hε
        _ = ε ^ (m + 1) * ‖v‖ := by ring
  have hTm : ∀ (m : ℕ) u, (T ^ m) u = Q ((S ^ m) (P u)) := by
    intro m; induction m with
    | zero => intro u; simp [hQP]
    | succ m ih =>
      intro u
      rw [pow_succ', mul_apply_eq_comp, ih, pow_succ', mul_apply_eq_comp]
      simp only [hTdef, hSdef, LinearMap.comp_apply, hPQ, hQP]
  have hM : ∀ (m : ℕ) u, ‖(T ^ m) u‖ ≤ q * ε ^ m * ‖P u‖ := by
    intro m u
    rw [hTm]
    calc ‖Q ((S ^ m) (P u))‖ ≤ q * ‖(S ^ m) (P u)‖ := hQ _
      _ ≤ q * (ε ^ m * ‖P u‖) := mul_le_mul_of_nonneg_left (hS m _) hq
      _ = q * ε ^ m * ‖P u‖ := by ring
  have key := abs_re_inner_le_of_iterate T hT hε (fun u => ‖P u‖) hM (Q f)
  have e : ⟪T (Q f), Q f⟫ = ⟪R f, f⟫ := by
    simp only [hTdef, LinearMap.comp_apply, hPQ]; rw [hP, hPQ]
  rwa [e] at key

end Abstract

/-! ## Algebra for the constants -/

theorem alg_upper {lam κm K x r2 a₀ y0 y1 y2 : ℝ} (hlam : 0 < lam) (hκm : 0 < κm) (hK : κm ≤ K)
    (ha₀ : 0 < a₀) (hy0 : 0 ≤ y0) (hy1 : 0 ≤ y1) (hy2 : 0 ≤ y2) (hx : x = π ^ 2 * y2)
    (hr : a₀ * (y0 + y1) ≤ r2) :
    √(κm * min K (min 1 a₀) / K * (lam + π ^ 2 * (y0 + y1 + y2))) ≤
      √(lam * κm + x) * √(1 + π ^ 2 / (lam * K + x) * r2) := by
  have hpi := Real.pi_pos
  have hKpos : 0 < K := hκm.trans_le hK
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have hr0 : 0 ≤ r2 := le_trans (by positivity) hr
  rw [← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_sqrt ?_
  set m := min K (min 1 a₀) with hm
  have hm1 : m ≤ K := min_le_left _ _
  have hm2 : m ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hm3 : m ≤ a₀ := (min_le_right _ _).trans (min_le_right _ _)
  have hm0 : 0 < m := lt_min hKpos (lt_min one_pos ha₀)
  set E : ℝ := lam * K + x with hE
  have hEpos : 0 < E := by positivity
  have h1 : κm / K * E ≤ lam * κm + x := by
    rw [hE, div_mul_eq_mul_div, div_le_iff₀ hKpos]
    nlinarith [mul_le_mul_of_nonneg_left hK hx0]
  have h2 : m * (lam + π ^ 2 * (y0 + y1 + y2)) ≤ E + π ^ 2 * r2 := by
    rw [hE, hx]
    have := mul_le_mul_of_nonneg_left hr (sq_nonneg π)
    nlinarith [mul_le_mul_of_nonneg_right hm1 hlam.le, mul_le_mul_of_nonneg_right hm2
      (mul_nonneg (sq_nonneg π) hy2), mul_le_mul_of_nonneg_right hm3
      (mul_nonneg (sq_nonneg π) (add_nonneg hy0 hy1))]
  have e : (1 + π ^ 2 / E * r2) = (E + π ^ 2 * r2) / E := by field_simp
  rw [e]
  calc κm * m / K * (lam + π ^ 2 * (y0 + y1 + y2))
      = κm / K * (m * (lam + π ^ 2 * (y0 + y1 + y2))) := by ring
    _ ≤ κm / K * (E + π ^ 2 * r2) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = κm / K * E * ((E + π ^ 2 * r2) / E) := by field_simp
    _ ≤ (lam * κm + x) * ((E + π ^ 2 * r2) / E) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)

theorem det_sq_le (a b c d x y : ℝ) :
    (a * d - b * c) ^ 2 * (x ^ 2 + y ^ 2) ≤
      (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) * ((x * a + y * c) ^ 2 + (x * b + y * d) ^ 2) := by
  nlinarith [sq_nonneg (a * (x * a + y * c) + b * (x * b + y * d)),
    sq_nonneg (c * (x * a + y * c) + d * (x * b + y * d)),
    sq_nonneg (a*y - c*x), sq_nonneg (b*y-d*x), sq_nonneg (a*x+c*y), sq_nonneg (b*x+d*y)]

/-- An invertible frame satisfies the lower bound used below with `a₀ = det A² / ‖A‖²_F`. -/
theorem frame_lower (A : Matrix (Fin 2) (Fin 2) ℝ) (hF : 0 < frobSq A) (ξ : E3) :
    (A 0 0 * A 1 1 - A 0 1 * A 1 0) ^ 2 / frobSq A * (ξ 0 ^ 2 + ξ 1 ^ 2) ≤
      etaX A ξ ^ 2 + etaY A ξ ^ 2 := by
  rw [div_mul_eq_mul_div, div_le_iff₀ hF, mul_comm (etaX A ξ ^ 2 + etaY A ξ ^ 2)]
  have := det_sq_le (A 0 0) (A 0 1) (A 1 0) (A 1 1) (ξ 0) (ξ 1)
  unfold frobSq etaX etaY
  linarith

/-! ## The Fourier multiplier of a weighted line family -/

section Generic

variable {W : ℝ × ℝ × ℝ → ℝ} {D : ℝ → ℝ → E3}

theorem integrable_genOp_prod (hW0 : ∀ p, 0 ≤ W p) (hWc : Continuous W)
    (hWi : Integrable W paramMeasure) (hDc : Continuous fun q : ℝ × ℝ => D q.1 q.2)
    (f : 𝓢(E3, ℂ)) :
    Integrable (fun q : E3 × (ℝ × ℝ × ℝ) => (W q.2 : ℂ) * f (q.1 + q.2.2.2 • D q.2.1 q.2.2.1))
      (volume.prod paramMeasure) := by
  have hshift : Continuous fun q : E3 × (ℝ × ℝ × ℝ) => q.1 + q.2.2.2 • D q.2.1 q.2.2.1 := by
    have hd : Continuous fun q : E3 × (ℝ × ℝ × ℝ) => D q.2.1 q.2.2.1 :=
      hDc.comp (by fun_prop : Continuous fun q : E3 × (ℝ × ℝ × ℝ) => (q.2.1, q.2.2.1))
    fun_prop
  have hmeas : AEStronglyMeasurable (fun q : E3 × (ℝ × ℝ × ℝ) =>
      (W q.2 : ℂ) * f (q.1 + q.2.2.2 • D q.2.1 q.2.2.1)) (volume.prod paramMeasure) :=
    ((Complex.continuous_ofReal.comp (hWc.comp continuous_snd)).mul
      (f.continuous.comp hshift)).aestronglyMeasurable
  rw [integrable_prod_iff' hmeas]
  refine ⟨Filter.Eventually.of_forall fun p => ?_, ?_⟩
  · simp only
    exact (f.integrable.comp_add_right (p.2.2 • D p.1 p.2.1)).const_mul _
  · have he : ∀ p : ℝ × ℝ × ℝ, ∫ z, ‖(W p : ℂ) * f (z + p.2.2 • D p.1 p.2.1)‖ =
        W p * ∫ z, ‖f z‖ := by
      intro p
      simp_rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hW0 p)]
      rw [MeasureTheory.integral_const_mul,
        integral_add_right_eq_self (fun z => ‖f z‖) (p.2.2 • D p.1 p.2.1)]
    simp_rw [he]
    exact hWi.mul_const _

theorem fourier_genOp (hW0 : ∀ p, 0 ≤ W p) (hWc : Continuous W)
    (hWi : Integrable W paramMeasure) (hDc : Continuous fun q : ℝ × ℝ => D q.1 q.2)
    (f : 𝓢(E3, ℂ)) (ξ : E3) :
    𝓕 (genOp W D (f : E3 → ℂ)) ξ = genSymbol W D ξ * 𝓕 (f : E3 → ℂ) ξ := by
  have hint := integrable_genOp_prod hW0 hWc hWi hDc f
  have hint' : Integrable (fun q : E3 × (ℝ × ℝ × ℝ) =>
      Complex.exp (↑(-2 * π * inner ℝ q.1 ξ) * Complex.I) *
        ((W q.2 : ℂ) * f (q.1 + q.2.2.2 • D q.2.1 q.2.2.1))) (volume.prod paramMeasure) := by
    refine hint.norm.mono' ?_ (Filter.Eventually.of_forall fun q => ?_)
    · exact ((by fun_prop : Continuous fun q : E3 × (ℝ × ℝ × ℝ) =>
        Complex.exp (↑(-2 * π * inner ℝ q.1 ξ) * Complex.I)).aestronglyMeasurable).mul
        hint.aestronglyMeasurable
    · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  set F : ℂ := ∫ z, Complex.exp (↑(-2 * π * inner ℝ z ξ) * Complex.I) * f z with hF
  rw [Real.fourier_eq', Real.fourier_eq']
  simp only [smul_eq_mul]
  rw [← hF]
  unfold genOp genSymbol
  simp_rw [← MeasureTheory.integral_const_mul]
  rw [integral_integral_swap hint', ← MeasureTheory.integral_mul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  simp only
  have hsub := integral_add_right_eq_self (μ := (volume : Measure E3))
    (fun z => Complex.exp (↑(-2 * π * inner ℝ (z - p.2.2 • D p.1 p.2.1) ξ) * Complex.I) *
      ((W p : ℂ) * f z)) (p.2.2 • D p.1 p.2.1)
  simp only [add_sub_cancel_right] at hsub
  rw [hsub, hF, ← MeasureTheory.integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only [genPhase, inner_sub_left, real_inner_smul_left]
  rw [show (W p : ℂ) * Complex.exp (2 * π * Complex.I * (p.2.2 * inner ℝ (D p.1 p.2.1) ξ)) *
      (Complex.exp (↑(-2 * π * inner ℝ z ξ) * Complex.I) * f z) =
      (Complex.exp (2 * π * Complex.I * (p.2.2 * inner ℝ (D p.1 p.2.1) ξ)) *
      Complex.exp (↑(-2 * π * inner ℝ z ξ) * Complex.I)) * ((W p : ℂ) * f z) by ring,
    ← Complex.exp_add]
  congr 2
  push_cast; ring

end Generic

/-! ## The frozen symbol decays like `|ξ|⁻¹` -/

namespace AnisoAdm
variable {lam κm K : ℝ} {κ χ : ℝ → ℝ} (h : AnisoAdm lam κm K κ χ)
include h

theorem inner_upper (A : Matrix (Fin 2) (Fin 2) ℝ) (ξ : E3) (θ : ℝ) :
    ∫ s : ℝ, χ s * sProfile lam κ A ξ θ s ≤
      π / √(lam * κm + π ^ 2 * ξ 2 ^ 2) *
        Real.exp (-(π ^ 2 / (lam * K + π ^ 2 * ξ 2 ^ 2)) *
          (etaX A ξ * Real.cos θ + etaY A ξ * Real.sin θ) ^ 2) := by
  set a : ℝ := etaX A ξ * Real.cos θ + etaY A ξ * Real.sin θ with ha
  set x : ℝ := π ^ 2 * ξ 2 ^ 2 with hx
  set L : ℝ := lam * κ θ with hLdef
  have hL : 0 < L := h.L_pos θ
  have hx0 : 0 ≤ x := by positivity
  have hpi := Real.pi_pos
  have hG : ∀ s, sProfile lam κ A ξ θ s =
      √(π / L) * Real.exp (-π ^ 2 * (a + s * ξ 2) ^ 2 / L) := fun s => rfl
  have hGc : Continuous fun s => sProfile lam κ A ξ θ s := by
    unfold sProfile; fun_prop
  have hGb := sProfile_le (lam := lam) (κ := κ) A ξ hL
  have hint1 : Integrable fun s => Real.exp (-1 * s ^ 2) * sProfile lam κ A ξ θ s := by
    refine ((integrable_exp_neg_mul_sq one_pos).mul_const (√(π / L))).mono'
      ((by fun_prop : Continuous fun s : ℝ => Real.exp (-1 * s ^ 2)).mul hGc).aestronglyMeasurable
      (Filter.Eventually.of_forall fun s => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le
      (sProfile_nonneg _ _ _ _ _ _))]
    exact mul_le_mul_of_nonneg_left (hGb s) (Real.exp_pos _).le
  have hintχ : Integrable fun s => χ s * sProfile lam κ A ξ θ s := by
    refine hint1.mono' (h.χ_cont.mul hGc).aestronglyMeasurable
      (Filter.Eventually.of_forall fun s => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (h.χ_nonneg s)
      (sProfile_nonneg _ _ _ _ _ _))]
    have := h.χ_le s
    simpa using mul_le_mul_of_nonneg_right this (sProfile_nonneg lam κ A ξ θ s)
  have hmono : ∫ s : ℝ, χ s * sProfile lam κ A ξ θ s ≤
      ∫ s : ℝ, Real.exp (-1 * s ^ 2) * sProfile lam κ A ξ θ s :=
    integral_mono hintχ hint1 (fun s => by
      have := h.χ_le s
      have e : Real.exp (-1 * s ^ 2) = Real.exp (-s ^ 2) := by ring_nf
      rw [e]; exact mul_le_mul_of_nonneg_right this (sProfile_nonneg lam κ A ξ θ s))
  have hc1 : ∫ s : ℝ, Real.exp (-1 * s ^ 2) * sProfile lam κ A ξ θ s =
      π / √(L + x) * Real.exp (-π ^ 2 * a ^ 2 / (L + x)) := by
    have hs := gaussian_s_integral_coef one_pos hL a (ξ 2)
    simp_rw [hG, mul_left_comm (Real.exp (-1 * _ ^ 2)) (√(π / L))]
    rw [MeasureTheory.integral_const_mul, hs]
    have hsq : √(π / L) * √(π * L / (1 * L + π ^ 2 * ξ 2 ^ 2)) = π / √(L + x) := by
      rw [← Real.sqrt_mul (by positivity), hx, one_mul,
        show π / L * (π * L / (L + π ^ 2 * ξ 2 ^ 2)) = π ^ 2 / (L + π ^ 2 * ξ 2 ^ 2) by
          field_simp,
        Real.sqrt_div (by positivity), Real.sqrt_sq hpi.le]
    rw [← mul_assoc, hsq, hx, one_mul]; congr 2; ring
  rw [hc1] at hmono
  refine hmono.trans ?_
  have hKL : L ≤ lam * K := mul_le_mul_of_nonneg_left (h.κ_hi θ) h.lam_pos.le
  have hmL : lam * κm ≤ L := mul_le_mul_of_nonneg_left (h.κ_lo θ) h.lam_pos.le
  have hmpos : 0 < lam * κm := mul_pos h.lam_pos h.κm_pos
  have e1 : π / √(L + x) ≤ π / √(lam * κm + x) :=
    div_le_div_of_nonneg_left hpi.le (Real.sqrt_pos.2 (by linarith))
      (Real.sqrt_le_sqrt (by linarith))
  have e2 : Real.exp (-π ^ 2 * a ^ 2 / (L + x)) ≤ Real.exp (-(π ^ 2 / (lam * K + x)) * a ^ 2) := by
    refine Real.exp_le_exp.2 ?_
    have : π ^ 2 / (lam * K + x) * a ^ 2 ≤ π ^ 2 * a ^ 2 / (L + x) := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
    have e : -π ^ 2 * a ^ 2 / (L + x) = -(π ^ 2 * a ^ 2 / (L + x)) := by ring
    rw [e]; linarith
  exact mul_le_mul e1 e2 (Real.exp_pos _).le (by positivity)

theorem symbol_upper_raw (A : Matrix (Fin 2) (Fin 2) ℝ) (ξ : E3) :
    anisoSymbol lam κ χ A ξ ≤
      π / √(lam * κm + π ^ 2 * ξ 2 ^ 2) *
        (3 * π / √(1 + π ^ 2 / (lam * K + π ^ 2 * ξ 2 ^ 2) *
          (etaX A ξ ^ 2 + etaY A ξ ^ 2))) := by
  have hpi := Real.pi_pos
  set x : ℝ := π ^ 2 * ξ 2 ^ 2 with hx
  set B : ℝ := π ^ 2 / (lam * K + x) with hB
  have hKpos : 0 < lam * K := mul_pos h.lam_pos (h.κm_pos.trans_le h.κm_le_K)
  have hBpos : 0 ≤ B := by positivity
  set ex : ℝ := etaX A ξ
  set ey : ℝ := etaY A ξ
  set r2 : ℝ := ex ^ 2 + ey ^ 2 with hr2
  set c1 : ℝ := π / √(lam * κm + x) with hc1
  set g : ℝ → ℝ := fun θ => Real.exp (-B * (ex * Real.cos θ + ey * Real.sin θ) ^ 2) with hg
  have hgc : Continuous g := by rw [hg]; fun_prop
  have hmono : anisoSymbol lam κ χ A ξ ≤ ∫ θ in (0 : ℝ)..(2 * π), c1 * g θ := by
    refine intervalIntegral.integral_mono_on (by positivity) (h.intervalIntegrable_inner A ξ)
      ((continuous_const.mul hgc).intervalIntegrable (μ := volume) _ _) (fun θ _ => ?_)
    simpa only [hg, hc1, neg_mul] using inner_upper h A ξ θ
  rw [intervalIntegral.integral_const_mul] at hmono
  have hup : ∫ θ in (0 : ℝ)..(2 * π), g θ ≤ 3 * π / √(1 + B * r2) := by
    have hrot := integral_rotate (fun u => Real.exp (-B * u ^ 2)) ex ey
    have hrot' : ∫ θ in (0 : ℝ)..(2 * π), g θ =
        ∫ θ in (0 : ℝ)..(2 * π), Real.exp (-B * (√(ex ^ 2 + ey ^ 2) * Real.cos θ) ^ 2) := hrot
    rw [hrot']
    have hf : (fun θ : ℝ => Real.exp (-B * (√(ex ^ 2 + ey ^ 2) * Real.cos θ) ^ 2)) =
        fun θ => Real.exp (-(B * r2) * Real.cos θ ^ 2) := by
      funext θ; rw [mul_pow, Real.sq_sqrt (by positivity), ← hr2]; ring_nf
    rw [hf]
    exact angular_gaussian_upper (by positivity)
  exact hmono.trans (mul_le_mul_of_nonneg_left hup (by positivity))


theorem symbol_nonneg (A : Matrix (Fin 2) (Fin 2) ℝ) (ξ : E3) : 0 ≤ anisoSymbol lam κ χ A ξ :=
  intervalIntegral.integral_nonneg (by positivity) fun θ _ =>
    integral_nonneg fun s => mul_nonneg (h.χ_nonneg s) (sProfile_nonneg _ _ _ _ _ _)

/-- **Upper bound for the frozen symbol** (invertible frame): it decays like `|ξ|⁻¹`. -/
theorem symbol_upper (A : Matrix (Fin 2) (Fin 2) ℝ) {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hA : ∀ ξ : E3, a₀ * (ξ 0 ^ 2 + ξ 1 ^ 2) ≤ etaX A ξ ^ 2 + etaY A ξ ^ 2) (ξ : E3) :
    anisoSymbol lam κ χ A ξ ≤
      3 * π ^ 2 / √(κm * min K (min 1 a₀) / K * (lam + π ^ 2 * ‖ξ‖ ^ 2)) := by
  have hpi := Real.pi_pos
  have hKpos : 0 < K := h.κm_pos.trans_le h.κm_le_K
  have hm0 : 0 < min K (min 1 a₀) := lt_min hKpos (lt_min one_pos ha₀)
  have hraw := symbol_upper_raw h A ξ
  have halg := alg_upper (x := π ^ 2 * ξ 2 ^ 2) (r2 := etaX A ξ ^ 2 + etaY A ξ ^ 2)
    (y0 := ξ 0 ^ 2) (y1 := ξ 1 ^ 2) (y2 := ξ 2 ^ 2) h.lam_pos h.κm_pos h.κm_le_K ha₀
    (by positivity) (by positivity) (by positivity) rfl (hA ξ)
  rw [norm_sq_E3]
  refine hraw.trans (le_of_eq_of_le ?_ (div_le_div_of_nonneg_left (by positivity)
    (Real.sqrt_pos.2 (mul_pos (div_pos (mul_pos h.κm_pos hm0) hKpos)
      (by have := h.lam_pos; positivity))) halg))
  have h1 : 0 < √(lam * κm + π ^ 2 * ξ 2 ^ 2) :=
    Real.sqrt_pos.2 (by have := mul_pos h.lam_pos h.κm_pos; positivity)
  have h2 : 0 < √(1 + π ^ 2 / (lam * K + π ^ 2 * ξ 2 ^ 2) * (etaX A ξ ^ 2 + etaY A ξ ^ 2)) :=
    Real.sqrt_pos.2 (by have := mul_pos h.lam_pos hKpos; positivity)
  field_simp

/-- **The frozen operator maps `L²` to `H¹`** (headline, invertible frame): for every Schwartz `f`,
`∫ (λ + π² ‖ξ‖²) ‖𝓕 (N f) ξ‖² ≤ 9 π⁴ K / (κ_min m) ∫ ‖𝓕 f ξ‖²`, `m = min K (min 1 a₀)`,
and the left integrand is integrable. -/
theorem aniso_normal_op_H1 (A : Matrix (Fin 2) (Fin 2) ℝ) {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hA : ∀ ξ : E3, a₀ * (ξ 0 ^ 2 + ξ 1 ^ 2) ≤ etaX A ξ ^ 2 + etaY A ξ ^ 2) (f : 𝓢(E3, ℂ)) :
    Integrable (fun ξ : E3 => (lam + π ^ 2 * ‖ξ‖ ^ 2) *
      ‖𝓕 (anisoNormalOp lam κ χ A (f : E3 → ℂ)) ξ‖ ^ 2) ∧
    ∫ ξ : E3, (lam + π ^ 2 * ‖ξ‖ ^ 2) * ‖𝓕 (anisoNormalOp lam κ χ A (f : E3 → ℂ)) ξ‖ ^ 2 ≤
      9 * π ^ 4 * K / (κm * min K (min 1 a₀)) * ∫ ξ : E3, ‖𝓕 (f : E3 → ℂ) ξ‖ ^ 2 := by
  have hpi := Real.pi_pos
  have hKpos : 0 < K := h.κm_pos.trans_le h.κm_le_K
  set m := min K (min 1 a₀) with hm
  have hm0 : 0 < m := lt_min hKpos (lt_min one_pos ha₀)
  set c : ℝ := 9 * π ^ 4 * K / (κm * m) with hc
  have hW0 := h.weight_nonneg
  have hWc := h.continuous_weight
  have hWi := h.integrable_weight
  have hDc := continuous_anisoDir A
  have hmul : ∀ ξ, 𝓕 (anisoNormalOp lam κ χ A (f : E3 → ℂ)) ξ =
      (anisoSymbol lam κ χ A ξ : ℂ) * 𝓕 (f : E3 → ℂ) ξ := fun ξ => by
    unfold anisoNormalOp
    rw [fourier_genOp hW0 hWc hWi hDc f ξ, h.genSymbol_eq A ξ]
  have hpt : ∀ ξ : E3, (lam + π ^ 2 * ‖ξ‖ ^ 2) *
      ‖𝓕 (anisoNormalOp lam κ χ A (f : E3 → ℂ)) ξ‖ ^ 2 ≤ c * ‖𝓕 (f : E3 → ℂ) ξ‖ ^ 2 := by
    intro ξ
    rw [hmul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (symbol_nonneg h A ξ), mul_pow, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hup := symbol_upper h A ha₀ hA ξ
    have hn : 0 < lam + π ^ 2 * ‖ξ‖ ^ 2 := by have := h.lam_pos; positivity
    set σ := anisoSymbol lam κ χ A ξ
    have hσ0 : 0 ≤ σ := symbol_nonneg h A ξ
    have hq : 0 < κm * m / K * (lam + π ^ 2 * ‖ξ‖ ^ 2) := by
      have := h.κm_pos; positivity
    have hsq : σ ^ 2 ≤ (3 * π ^ 2) ^ 2 / (κm * m / K * (lam + π ^ 2 * ‖ξ‖ ^ 2)) := by
      have := pow_le_pow_left₀ hσ0 hup 2
      rwa [div_pow, Real.sq_sqrt hq.le] at this
    calc (lam + π ^ 2 * ‖ξ‖ ^ 2) * σ ^ 2
        ≤ (lam + π ^ 2 * ‖ξ‖ ^ 2) * ((3 * π ^ 2) ^ 2 / (κm * m / K * (lam + π ^ 2 * ‖ξ‖ ^ 2))) :=
          mul_le_mul_of_nonneg_left hsq hn.le
      _ = c := by
          rw [hc]; have := h.κm_pos; field_simp; ring
  have hFf : Integrable fun ξ : E3 => ‖𝓕 (f : E3 → ℂ) ξ‖ ^ 2 := by
    rw [← SchwartzMap.fourier_coe]
    exact ((𝓕 f).memLp 2).integrable_norm_pow (by norm_num)
  have hNi : Integrable (anisoNormalOp lam κ χ A (f : E3 → ℂ)) := by
    have := (integrable_genOp_prod hW0 hWc hWi hDc f).integral_prod_left
    exact this
  have hcont : Continuous (𝓕 (anisoNormalOp lam κ χ A (f : E3 → ℂ))) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hNi
  have hint : Integrable (fun ξ : E3 => (lam + π ^ 2 * ‖ξ‖ ^ 2) *
      ‖𝓕 (anisoNormalOp lam κ χ A (f : E3 → ℂ)) ξ‖ ^ 2) := by
    refine (hFf.const_mul c).mono' ((by fun_prop : Continuous fun ξ : E3 =>
      lam + π ^ 2 * ‖ξ‖ ^ 2).mul (hcont.norm.pow 2)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by have := h.lam_pos; positivity)]
    exact hpt ξ
  refine ⟨hint, ?_⟩
  rw [← MeasureTheory.integral_const_mul]
  exact integral_mono hint (hFf.const_mul c) hpt

end AnisoAdm

end MathlibExt.Analysis.Scattering.FixedLambdaHalfSobolevRemainderBound3D
