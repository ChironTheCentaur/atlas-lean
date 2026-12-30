/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib
public import MathlibExt.Analysis.Scattering.FrozenNormalOperatorL2Stability3D
public import MathlibExt.Analysis.Scattering.HalfSobolevDomainWiring3D
public import MathlibExt.Analysis.Scattering.CkToFourierHkBound3D

/-!
# Perturbed operator-norm stability, `H^{-1/2} → H^{1/2}` (BR-12e)

BR-12d (`FrozenNormalOperatorL2Stability3D`) proved `‖f‖_{H^{-1/2}} ≤ (2/c₀) ‖N f + r‖_{H^{1/2}}`
for the frozen launch operator `N = launchOp` under a hypothesis on the single function `r`.
This file replaces that hypothesis by an operator bound on a remainder `R` acting on `L²(ℝ³)`,
and adds the `C⁶` sup bound of `CkToFourierHkBound3D`.

* Part 1, `norm_PRP_le`: an abstract duality lemma on a complex inner product space. If `P` is
  symmetric with `‖P u‖ ≤ c ‖P² u‖` and `‖P u‖ ≤ B ‖u‖`, and `R`, `R'` are adjoint with
  `‖P² R u‖, ‖P² R' u‖ ≤ ε ‖u‖`, then `‖P R P g‖ ≤ ε ‖g‖`. The proof iterates Cauchy–Schwarz on
  `Z = (PRP)*(PRP)`: `‖Z g‖^{2^n} ≤ ‖Z^{2^n} g‖ ‖g‖^{2^n−1}` and `‖Z^{n+1} g‖ ≤ c B ε^{2n+2} ‖g‖`,
  then `n → ∞`. No interpolation theory is used.
* Part 2, `halfSobolev_bound_of_weighted`: with `P = 𝓕⁻¹ min(w,N)^{1/2} 𝓕`
  (`HalfSobolevDomainWiring3D`) and then `N → ∞` by monotone convergence: if
  `R, R' : L² → H¹_w` have norm `ε`, then
  `∫ w |𝓕(R f)|² ≤ ε² ∫ |𝓕 f|²/w`, i.e. `R : H^{-1/2}_w → H^{1/2}_w` with norm `ε`.
* Part 3, `fourier_toLp_ae_eq`: for `g ∈ L¹ ∩ L²(ℝ³)` the `L²` Fourier transform of `g` equals
  the Fourier integral `𝓕 g` almost everywhere. Mathlib defines the `L²` transform by extension
  from Schwartz functions and does not state this; we pair with test functions.
* Part 4, `launchOp_perturbed_stability` (headline): under `RemainderBound R R' ε` with
  `ε ≤ c₀/2`, and `r` an integrable representative of `R f`,
  `‖f‖²_{H^{-1/2}} ≤ (2/c₀)² ‖N f + r‖²_{H^{1/2}}`.
* Part 5, `launchOp_perturbed_sup_C6`: for `v ∈ C_c^∞(B_ρ)` with `‖D^k v‖ ≤ K` for `k ≤ 6`,
  `‖v‖_∞ ≤ π ((2/c₀)² ‖N v + r‖²_{H^{1/2}})^{4/13} (|B_ρ| ((1 + 3 lapC)³ K)²)^{5/26}`.
  The exponent on the data is `θ = 8/13 > 1/2`. The `C⁶` case is used because
  `CkToFourierHkBound3D` covers even orders `2m` only, so `k = 5` is not available.

## Scope

* CONDITIONAL. `RemainderBound R R' ε` (`R` and its adjoint map `L²` to `H¹` with norm `ε`) is
  a hypothesis. It is not proved for any remainder in the repository: the ball and kernel-class
  bounds, the form-level `H^{-1/2}` bounds and the bounds that lose powers of the frequency do not
  give an `L²` operator of this kind. The integrable representative `r` of `R f` is also assumed.
* FROZEN and FLAT, as in BR-12d: constant frame and bending on all of `ℝ³`, no cap, no curved
  metric. `LensCapCoercivity` is neither used nor proved.
* Norms are the Fourier norms `‖u‖²_{H^s} = ∫ (1 + ‖ξ‖²)^s |𝓕 u|²` (Mathlib's `2π` convention).

## References

No mathematical novelty is claimed. Part 1 is the standard power trick for `T*T`, an elementary
case of the Heinz–Kato inequality; Part 3 is the classical agreement of the Plancherel and
Fourier integral transforms on `L¹ ∩ L²`.

* T. Kato, *Notes on some inequalities for linear operators*, Math. Ann. 125 (1952), 208–212.

* M. Reed, B. Simon, *Methods of Modern Mathematical Physics II: Fourier Analysis,
  Self-Adjointness*, Academic Press (1975), Section IX.1.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.PerturbedOperatorNormH12Stability3D

open MeasureTheory Real Filter Topology
open scoped ComplexInnerProductSpace FourierTransform SchwartzMap ContDiff ENNReal
open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D
open MathlibExt.Analysis.Scattering.HalfSobolevDomainWiring3D

/-! ## Part 1: an abstract duality lemma, by iterated Cauchy–Schwarz -/

section Abstract

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The iterates of a symmetric map are symmetric. -/
theorem inner_iterate_symm (Z : H →ₗ[ℂ] H) (hZ : ∀ u v, ⟪Z u, v⟫ = ⟪u, Z v⟫) (j : ℕ) (u v : H) :
    ⟪Z^[j] u, v⟫ = ⟪u, Z^[j] v⟫ := by
  induction j generalizing u v with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', hZ, ih, ← Function.iterate_succ_apply]

/-- `‖Z^k g‖² ≤ ‖Z^{2k} g‖ ‖g‖` for symmetric `Z`. -/
theorem norm_iterate_sq_le (Z : H →ₗ[ℂ] H) (hZ : ∀ u v, ⟪Z u, v⟫ = ⟪u, Z v⟫) (k : ℕ) (g : H) :
    ‖Z^[k] g‖ ^ 2 ≤ ‖Z^[2 * k] g‖ * ‖g‖ := by
  rw [@norm_sq_eq_re_inner ℂ, inner_iterate_symm Z hZ, ← Function.iterate_add_apply, ← two_mul]
  refine (re_inner_le_norm _ _).trans ?_
  rw [mul_comm]

/-- `‖Z g‖^{2^n} ≤ ‖Z^{2^n} g‖ ‖g‖^{2^n − 1}` for symmetric `Z`. -/
theorem norm_pow_two_pow_le (Z : H →ₗ[ℂ] H) (hZ : ∀ u v, ⟪Z u, v⟫ = ⟪u, Z v⟫) (n : ℕ) (g : H) :
    ‖Z g‖ ^ (2 ^ n) ≤ ‖Z^[2 ^ n] g‖ * ‖g‖ ^ (2 ^ n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hK : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have h1 := norm_iterate_sq_le Z hZ (2 ^ n) g
    have e1 : 2 ^ (n + 1) = 2 ^ n * 2 := pow_succ 2 n
    have e2 : 2 * 2 ^ n = 2 ^ (n + 1) := by rw [e1, mul_comm]
    have e3 : 2 ^ (n + 1) - 1 = 2 * (2 ^ n - 1) + 1 := by rw [e1]; omega
    rw [e2] at h1
    calc ‖Z g‖ ^ (2 ^ (n + 1)) = (‖Z g‖ ^ (2 ^ n)) ^ 2 := by rw [e1, pow_mul]
      _ ≤ (‖Z^[2 ^ n] g‖ * ‖g‖ ^ (2 ^ n - 1)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) ih 2
      _ = ‖Z^[2 ^ n] g‖ ^ 2 * ‖g‖ ^ (2 * (2 ^ n - 1)) := by rw [mul_pow, ← pow_mul, mul_comm 2]
      _ ≤ ‖Z^[2 ^ (n + 1)] g‖ * ‖g‖ * ‖g‖ ^ (2 * (2 ^ n - 1)) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = ‖Z^[2 ^ (n + 1)] g‖ * ‖g‖ ^ (2 ^ (n + 1) - 1) := by rw [e3, pow_succ]; ring

/-- If `x^{2^n} ≤ C b^{2^n}` for every `n`, then `x ≤ b`. -/
theorem le_of_forall_pow_two_pow_le {x b C : ℝ} (hx : 0 ≤ x) (hb : 0 ≤ b)
    (h : ∀ n : ℕ, x ^ (2 ^ n) ≤ C * b ^ (2 ^ n)) : x ≤ b := by
  by_contra hlt'
  have hlt : b < x := not_le.1 hlt'
  have hx0 : 0 < x := hb.trans_lt hlt
  have hr0 : 0 ≤ b / x := div_nonneg hb hx
  have hr1 : b / x < 1 := (div_lt_one hx0).2 hlt
  have hT : Tendsto (fun n : ℕ => C * (b / x) ^ (2 ^ n)) atTop (𝓝 (C * 0)) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).comp
      (tendsto_atTop_mono (fun n => (Nat.lt_two_pow_self).le) tendsto_id)).const_mul C
  have h1 : ∀ n : ℕ, 1 ≤ C * (b / x) ^ (2 ^ n) := fun n => by
    have hp : 0 < x ^ (2 ^ n) := pow_pos hx0 _
    rw [div_pow, ← mul_div_assoc, le_div_iff₀ hp, one_mul]
    exact h n
  have := ge_of_tendsto' hT h1
  rw [mul_zero] at this
  linarith

/-- **Duality lemma (`L² → H¹` for `R` and its adjoint gives `H^{-1/2} → H^{1/2}`).**
Let `P` be symmetric with `‖P u‖ ≤ c ‖P² u‖` and `‖P u‖ ≤ B ‖u‖`, and let `R'` be an adjoint of
`R`. If `‖P² R u‖ ≤ ε ‖u‖` and `‖P² R' u‖ ≤ ε ‖u‖`, then `‖P R P g‖ ≤ ε ‖g‖`. The proof is
iterated Cauchy–Schwarz on `Z = (P R P)^* (P R P)`; the constants `c`, `B` drop out. -/
theorem norm_PRP_le (P R R' : H →ₗ[ℂ] H) (hP : ∀ u v, ⟪P u, v⟫ = ⟪u, P v⟫)
    (hRR : ∀ u v, ⟪R u, v⟫ = ⟪u, R' v⟫) {c B ε : ℝ} (hc : 0 ≤ c) (hε : 0 ≤ ε)
    (hP1 : ∀ u, ‖P u‖ ≤ c * ‖P (P u)‖) (hPB : ∀ u, ‖P u‖ ≤ B * ‖u‖)
    (hR : ∀ u, ‖P (P (R u))‖ ≤ ε * ‖u‖) (hR' : ∀ u, ‖P (P (R' u))‖ ≤ ε * ‖u‖) (g : H) :
    ‖P (R (P g))‖ ≤ ε * ‖g‖ := by
  set Y : H →ₗ[ℂ] H := P ∘ₗ R ∘ₗ P with hY
  set Y' : H →ₗ[ℂ] H := P ∘ₗ R' ∘ₗ P with hY'
  have hYY : ∀ u v, ⟪Y u, v⟫ = ⟪u, Y' v⟫ := fun u v => by
    simp only [hY, hY', LinearMap.comp_apply]
    rw [hP, hRR, hP]
  set Z : H →ₗ[ℂ] H := Y' ∘ₗ Y with hZd
  have hZ : ∀ u v, ⟪Z u, v⟫ = ⟪u, Z v⟫ := fun u v => by
    simp only [hZd, LinearMap.comp_apply]
    rw [← inner_conj_symm, ← hYY, inner_conj_symm, hYY]
  -- `U = P² R' P² R`, with `‖U x‖ ≤ ε² ‖x‖`
  let U : H → H := fun x => P (P (R' (P (P (R x)))))
  have hU : ∀ x, ‖U x‖ ≤ ε ^ 2 * ‖x‖ := fun x => by
    calc ‖U x‖ ≤ ε * ‖P (P (R x))‖ := hR' _
      _ ≤ ε * (ε * ‖x‖) := mul_le_mul_of_nonneg_left (hR x) hε
      _ = ε ^ 2 * ‖x‖ := by ring
  have hUn : ∀ n x, ‖U^[n] x‖ ≤ (ε ^ 2) ^ n * ‖x‖ := by
    intro n; induction n with
    | zero => intro x; simp
    | succ n ih =>
      intro x
      rw [Function.iterate_succ_apply']
      calc ‖U (U^[n] x)‖ ≤ ε ^ 2 * ‖U^[n] x‖ := hU _
        _ ≤ ε ^ 2 * ((ε ^ 2) ^ n * ‖x‖) := mul_le_mul_of_nonneg_left (ih x) (by positivity)
        _ = (ε ^ 2) ^ (n + 1) * ‖x‖ := by ring
  -- `Z^{n+1} g = P R' P² R U^n P g`
  have hform : ∀ n, Z^[n + 1] g = P (R' (P (P (R (U^[n] (P g)))))) := by
    intro n; induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply' U]
      rfl
  have hZn : ∀ n, ‖Z^[n + 1] g‖ ≤ c * B * (ε ^ 2) ^ (n + 1) * ‖g‖ := fun n => by
    rw [hform]
    have h1 := hP1 (R' (P (P (R (U^[n] (P g))))))
    have h2 := hR' (P (P (R (U^[n] (P g)))))
    have h3 := hR (U^[n] (P g))
    have h4 := hUn n (P g)
    have h5 := hPB g
    have e : 0 ≤ (ε ^ 2) ^ n := by positivity
    calc ‖P (R' (P (P (R (U^[n] (P g))))))‖
        ≤ c * (ε * (ε * ((ε ^ 2) ^ n * (B * ‖g‖)))) := by
          refine h1.trans (mul_le_mul_of_nonneg_left (h2.trans ?_) hc)
          refine mul_le_mul_of_nonneg_left (h3.trans ?_) hε
          refine mul_le_mul_of_nonneg_left (h4.trans ?_) hε
          exact mul_le_mul_of_nonneg_left h5 e
      _ = c * B * (ε ^ 2) ^ (n + 1) * ‖g‖ := by ring
  have hZg : ‖Z g‖ ≤ ε ^ 2 * ‖g‖ := by
    refine le_of_forall_pow_two_pow_le (C := c * B) (norm_nonneg _) (by positivity) fun m => ?_
    have hK : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have h1 := norm_pow_two_pow_le Z hZ m g
    have h2 := hZn (2 ^ m - 1)
    rw [Nat.sub_add_cancel hK] at h2
    calc ‖Z g‖ ^ (2 ^ m) ≤ ‖Z^[2 ^ m] g‖ * ‖g‖ ^ (2 ^ m - 1) := h1
      _ ≤ c * B * (ε ^ 2) ^ (2 ^ m) * ‖g‖ * ‖g‖ ^ (2 ^ m - 1) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = c * B * (ε ^ 2 * ‖g‖) ^ (2 ^ m) := by
          rw [mul_pow, mul_assoc (c * B * (ε ^ 2) ^ (2 ^ m)), ← pow_succ',
            Nat.sub_add_cancel hK]
          ring
  have hsq : ‖Y g‖ ^ 2 ≤ (ε * ‖g‖) ^ 2 := by
    rw [@norm_sq_eq_re_inner ℂ, hYY]
    refine (re_inner_le_norm _ _).trans ?_
    calc ‖g‖ * ‖Y' (Y g)‖ = ‖g‖ * ‖Z g‖ := rfl
      _ ≤ ‖g‖ * (ε ^ 2 * ‖g‖) := mul_le_mul_of_nonneg_left hZg (norm_nonneg _)
      _ = (ε * ‖g‖) ^ 2 := by ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq

end Abstract

/-! ## Part 2: the bound on `L²(ℝ³)`, with truncated multipliers -/

/-- `L²(ℝ³; ℂ)`. -/
local notation "L2" => Lp (α := E3) ℂ 2

/-- The Fourier transform on `L²(ℝ³)`. -/
local notation "𝓕₂" => Lp.fourierTransformₗᵢ E3 ℂ

/-- `|g(ξ)|²` for `g ∈ L²`. Stating the bounds through this name keeps their elaboration cheap. -/
def nsq (g : L2) (ξ : E3) : ℝ := ‖(g : E3 → ℂ) ξ‖ ^ 2

theorem nsq_nonneg (g : L2) (ξ : E3) : 0 ≤ nsq g ξ := by unfold nsq; positivity

theorem integrable_nsq (g : L2) : Integrable (nsq g) := integrable_norm_sq_L2 g

section Truncated

variable {w : E3 → ℝ} {a : ℝ}

/-- **At truncation `N`.** With `Λ_N = 𝓕⁻¹ min(w, N) 𝓕`: if `‖Λ_N R u‖ ≤ ε ‖u‖` and
`‖Λ_N R' u‖ ≤ ε ‖u‖` for an adjoint pair `R, R'`, then
`∫ min(w, N) |𝓕(R f)|² ≤ ε² ∫ |𝓕 f|² / min(w, N)`. -/
theorem trunc_halfSobolev_bound (hw : Measurable w) (ha : 0 < a) (hwa : ∀ ξ, a ≤ w ξ) {N : ℝ}
    (haN : a ≤ N) (R R' : L2 →ₗ[ℂ] L2) (hRR : ∀ u v, ⟪R u, v⟫ = ⟪u, R' v⟫) {ε : ℝ} (hε : 0 ≤ ε)
    (hRN : ∀ u, ‖fmul (measurable_trunc hw) (abs_trunc_le ha hwa haN) (R u)‖ ≤ ε * ‖u‖)
    (hRN' : ∀ u, ‖fmul (measurable_trunc hw) (abs_trunc_le ha hwa haN) (R' u)‖ ≤ ε * ‖u‖)
    (f : L2) :
    ∫ ξ, min (w ξ) N * nsq (𝓕₂ (R f)) ξ ≤
      ε ^ 2 * ∫ ξ, nsq (𝓕₂ f) ξ / min (w ξ) N := by
  have hs : Measurable fun ξ => √(min (w ξ) N) := (measurable_trunc hw).sqrt
  have hi : Measurable fun ξ => (√(min (w ξ) N))⁻¹ := hs.inv
  obtain ⟨P, hP⟩ : ∃ P : L2 →ₗ[ℂ] L2, P = fmul hs (abs_sqrt_trunc_le (w := w) (N := N)) :=
    ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : L2 →ₗ[ℂ] L2, Q = fmul hi (abs_inv_sqrt_trunc_le ha hwa haN) := ⟨_, rfl⟩
  have hmin : ∀ ξ, 0 ≤ min (w ξ) N := fun ξ => ha.le.trans (trunc_pos hwa haN ξ)
  have hpos : ∀ ξ, 0 < √(min (w ξ) N) := fun ξ =>
    Real.sqrt_pos.2 (ha.trans_le (trunc_pos hwa haN ξ))
  have hPQ : ∀ u, P (Q u) = u := fun u => by
    rw [hP, hQ]; exact fmul_fmul_eq_self _ _ _ _ (fun ξ => mul_inv_cancel₀ (hpos ξ).ne') u
  have hQP : ∀ u, Q (P u) = u := fun u => by
    rw [hP, hQ]; exact fmul_fmul_eq_self _ _ _ _ (fun ξ => inv_mul_cancel₀ (hpos ξ).ne') u
  have hPP : ∀ u, P (P u) = fmul (measurable_trunc hw) (abs_trunc_le ha hwa haN) u := fun u => by
    rw [hP]; exact fmul_fmul _ _ _ _ u _ _ (fun ξ => Real.mul_self_sqrt (hmin ξ))
  have hP1 : ∀ u, ‖P u‖ ≤ (√a)⁻¹ * ‖P (P u)‖ := fun u => by
    have := norm_fmul_le hi (abs_inv_sqrt_trunc_le ha hwa haN) (P (P u))
    rwa [← hQ, hQP] at this
  have hPs : ∀ u v, ⟪P u, v⟫ = ⟪u, P v⟫ := fun u v => by rw [hP]; exact inner_fmul _ _ u v
  have hPB : ∀ u, ‖P u‖ ≤ √N * ‖u‖ := fun u => by rw [hP]; exact norm_fmul_le _ _ u
  have key := norm_PRP_le P R R' hPs hRR (inv_nonneg.2 (Real.sqrt_nonneg a)) hε
    hP1 hPB (fun u => (hPP (R u)).symm ▸ hRN u)
    (fun u => (hPP (R' u)).symm ▸ hRN' u) (Q f)
  rw [hPQ] at key
  have hsq := pow_le_pow_left₀ (norm_nonneg _) key 2
  rw [mul_pow, hP, hQ, norm_fmul_sq, norm_fmul_sq] at hsq
  have e1 : ∫ ξ, min (w ξ) N * nsq (𝓕₂ (R f)) ξ =
      ∫ ξ, √(min (w ξ) N) ^ 2 * nsq (𝓕₂ (R f)) ξ :=
    integral_congr_ae (Eventually.of_forall fun ξ => by simp only [Real.sq_sqrt (hmin ξ)])
  have e2 : ∫ ξ, nsq (𝓕₂ f) ξ / min (w ξ) N =
      ∫ ξ, (√(min (w ξ) N))⁻¹ ^ 2 * nsq (𝓕₂ f) ξ :=
    integral_congr_ae (Eventually.of_forall fun ξ => by
      simp only [inv_pow, Real.sq_sqrt (hmin ξ), div_eq_inv_mul])
  rw [e1, e2]
  exact hsq

/-- **The `N → ∞` limit.** If the truncated bounds hold for every `N ≥ a`, then
`w |𝓕(R f)|²` is integrable and `∫ w |𝓕(R f)|² ≤ ε² ∫ |𝓕 f|²/w`: `R` maps `H^{-1/2}_w` to
`H^{1/2}_w` with norm at most `ε`. -/
theorem halfSobolev_bound (hw : Measurable w) (ha : 0 < a) (hwa : ∀ ξ, a ≤ w ξ)
    (R R' : L2 →ₗ[ℂ] L2) (hRR : ∀ u v, ⟪R u, v⟫ = ⟪u, R' v⟫) {ε : ℝ} (hε : 0 ≤ ε)
    (hRN : ∀ (N : ℝ) (haN : a ≤ N) u,
      ‖fmul (measurable_trunc hw) (abs_trunc_le ha hwa haN) (R u)‖ ≤ ε * ‖u‖)
    (hRN' : ∀ (N : ℝ) (haN : a ≤ N) u,
      ‖fmul (measurable_trunc hw) (abs_trunc_le ha hwa haN) (R' u)‖ ≤ ε * ‖u‖)
    (f : L2) :
    Integrable (fun ξ : E3 => w ξ * nsq (𝓕₂ (R f)) ξ) ∧
      ∫ ξ, w ξ * nsq (𝓕₂ (R f)) ξ ≤ ε ^ 2 * ∫ ξ, nsq (𝓕₂ f) ξ / w ξ := by
  have htr := fun n : ℕ => trunc_halfSobolev_bound hw ha hwa (N := a + n) (by simp) R R' hRR hε
    (hRN (a + n) (by simp)) (hRN' (a + n) (by simp)) f
  obtain ⟨g, hg⟩ : ∃ g : L2, g = 𝓕₂ (R f) := ⟨_, rfl⟩
  rw [← hg] at htr ⊢
  obtain ⟨F, hF⟩ : ∃ F : E3 → ℝ, F = nsq g := ⟨_, rfl⟩
  rw [← hF] at htr ⊢
  have hFi : Integrable F := by rw [hF]; exact integrable_nsq g
  have hF0 : ∀ ξ, 0 ≤ F ξ := fun ξ => by rw [hF]; exact nsq_nonneg g ξ
  have hw0 : ∀ ξ, 0 ≤ w ξ := fun ξ => ha.le.trans (hwa ξ)
  obtain ⟨fn, hfn⟩ : ∃ fn : ℕ → E3 → ℝ, fn = fun (n : ℕ) ξ => min (w ξ) (a + n) * F ξ := ⟨_, rfl⟩
  have hfn0 : ∀ n ξ, 0 ≤ fn n ξ := fun n ξ => by
    rw [hfn]; exact mul_nonneg (le_min (hw0 ξ) (by positivity)) (hF0 ξ)
  have hfni : ∀ n, Integrable (fn n) := fun n => by
    rw [hfn]
    refine (hFi.const_mul (a + n)).mono' ((measurable_trunc hw).aestronglyMeasurable.mul
      hFi.aestronglyMeasurable) (Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_of_nonneg (by simpa [hfn] using hfn0 n ξ)]
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) (hF0 ξ)
  have hbound : ∀ n : ℕ, ∫ ξ, fn n ξ ≤ ε ^ 2 * ∫ ξ, nsq (𝓕₂ f) ξ / min (w ξ) (a + n) :=
    fun n => by subst hfn; exact htr n
  have hlim := (tendsto_integral_trunc hw ha hwa (integrable_nsq (𝓕₂ f))
    (nsq_nonneg _)).const_mul (ε ^ 2)
  -- monotone convergence for the left side
  have hmono : ∀ ξ, Monotone fun n : ℕ => ENNReal.ofReal (fn n ξ) := fun ξ n m hnm => by
    rw [hfn]; exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (min_le_min_left _ (add_le_add_right (Nat.cast_le.2 hnm) a)) (hF0 ξ))
  have htend : ∀ ξ, Tendsto (fun n : ℕ => ENNReal.ofReal (fn n ξ)) atTop
      (𝓝 (ENNReal.ofReal (w ξ * F ξ))) := fun ξ => by
    refine ENNReal.tendsto_ofReal (tendsto_const_nhds.congr' ?_)
    obtain ⟨n₀, hn₀⟩ := exists_nat_ge (w ξ - a)
    filter_upwards [eventually_ge_atTop n₀] with n hn
    have : w ξ ≤ a + n := by
      have : (n₀ : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    rw [hfn]; simp only [min_eq_left this]
  have hL := lintegral_tendsto_of_tendsto_of_monotone
    (fun n => (hfni n).aemeasurable.ennreal_ofReal) (Eventually.of_forall hmono)
    (Eventually.of_forall htend)
  have hLeq : ∀ n, ∫⁻ ξ, ENNReal.ofReal (fn n ξ) = ENNReal.ofReal (∫ ξ, fn n ξ) := fun n =>
    (ofReal_integral_eq_lintegral_ofReal (hfni n) (Eventually.of_forall (hfn0 n))).symm
  simp_rw [hLeq] at hL
  have hle : ∫⁻ ξ, ENNReal.ofReal (w ξ * F ξ) ≤
      ENNReal.ofReal (ε ^ 2 * ∫ ξ, nsq (𝓕₂ f) ξ / w ξ) :=
    le_of_tendsto_of_tendsto' hL (ENNReal.tendsto_ofReal hlim)
      fun n => ENNReal.ofReal_le_ofReal (hbound n)
  have hmeas : AEStronglyMeasurable (fun ξ => w ξ * F ξ) :=
    hw.aestronglyMeasurable.mul hFi.aestronglyMeasurable
  have hint : Integrable (fun ξ => w ξ * F ξ) := by
    refine ⟨hmeas, (hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall fun ξ => mul_nonneg (hw0 ξ) (hF0 ξ))).2 ?_⟩
    exact hle.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  have hR0 : 0 ≤ ε ^ 2 * ∫ ξ, nsq (𝓕₂ f) ξ / w ξ :=
    mul_nonneg (sq_nonneg _) (integral_nonneg fun ξ => div_nonneg (nsq_nonneg _ ξ) (hw0 ξ))
  refine (ENNReal.ofReal_le_ofReal_iff hR0).1 ?_
  rw [ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun ξ => mul_nonneg (hw0 ξ) (hF0 ξ))]
  exact hle

/-- **Headline 1 (duality, natural hypotheses).** Let `R, R'` be an adjoint pair on `L²(ℝ³)`
with `R, R' : L² → H¹_w` of norm `ε`, i.e. `∫ w² |𝓕(R u)|² ≤ (ε‖u‖)²` and the same for `R'`.
Then `R : H^{-1/2}_w → H^{1/2}_w` with norm `ε`: `∫ w |𝓕(R f)|² ≤ ε² ∫ |𝓕 f|²/w`. -/
theorem halfSobolev_bound_of_weighted (hw : Measurable w) (ha : 0 < a) (hwa : ∀ ξ, a ≤ w ξ)
    (R R' : L2 →ₗ[ℂ] L2) (hRR : ∀ u v, ⟪R u, v⟫ = ⟪u, R' v⟫) {ε : ℝ} (hε : 0 ≤ ε)
    (hint : ∀ u, WInt w (fourierOf R u))
    (hH1 : ∀ u, wSq w (fourierOf R u) ≤ (ε * ‖u‖) ^ 2)
    (hint' : ∀ u, WInt w (fourierOf R' u))
    (hH1' : ∀ u, wSq w (fourierOf R' u) ≤ (ε * ‖u‖) ^ 2) (f : L2) :
    Integrable (fun ξ : E3 => w ξ * nsq (𝓕₂ (R f)) ξ) ∧
      ∫ ξ, w ξ * nsq (𝓕₂ (R f)) ξ ≤ ε ^ 2 * ∫ ξ, nsq (𝓕₂ f) ξ / w ξ :=
  halfSobolev_bound hw ha hwa R R' hRR hε (trunc_bound_of_weighted hw ha hwa R hε hint hH1)
    (trunc_bound_of_weighted hw ha hwa R' hε hint' hH1') f

end Truncated

/-! ## Part 3: the `L²` Fourier transform agrees with the integral one on `L¹ ∩ L²` -/

section Compat

/-- `∫ 𝓕φ · g = ∫ φ · 𝓕g` for a Schwartz `φ` and an integrable `g`. -/
theorem integral_fourier_mul_eq (φ : 𝓢(E3, ℂ)) {g : E3 → ℂ} (hg : Integrable g) :
    ∫ x, 𝓕 (φ : E3 → ℂ) x * g x = ∫ ξ, φ ξ * 𝓕 g ξ := by
  simpa using! VectorFourier.integral_bilin_fourierIntegral_eq_flip
    (ContinuousLinearMap.mul ℂ ℂ) (L := innerₗ E3) continuous_fourierChar continuous_inner
    φ.integrable hg

theorem continuous_fourier_of_integrable {g : E3 → ℂ} (hg : Integrable g) : Continuous (𝓕 g) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ hg

/-- **Compatibility.** For `g ∈ L¹ ∩ L²(ℝ³)` the `L²` Fourier transform of `g` is, almost
everywhere, the Fourier integral `𝓕 g`. (Mathlib has the `L²` transform only by extension from
Schwartz functions.) -/
theorem fourier_toLp_ae_eq {g : E3 → ℂ} (hg1 : Integrable g) (hg2 : MemLp g 2) :
    ((𝓕₂ (hg2.toLp g) : L2) : E3 → ℂ) =ᵐ[volume] 𝓕 g := by
  obtain ⟨G, hG⟩ : ∃ G : L2, G = hg2.toLp g := ⟨_, rfl⟩
  rw [← hG]
  have hGg : (G : E3 → ℂ) =ᵐ[volume] g := hG ▸ hg2.coeFn_toLp
  have hc := continuous_fourier_of_integrable hg1
  have hbd : ∀ ξ, ‖𝓕 g ξ‖ ≤ ∫ x, ‖g x‖ := Real.norm_fourier_le_integral_norm g
  have h2 : MemLp ((𝓕₂ G : L2) : E3 → ℂ) 2 := Lp.memLp _
  -- pairing against Schwartz functions
  have key : ∀ φ : 𝓢(E3, ℂ), ∫ ξ, φ ξ * (𝓕₂ G : L2) ξ = ∫ ξ, φ ξ * 𝓕 g ξ := fun φ => by
    have h := congrArg (fun T : 𝓢'(E3, ℂ) => T φ) (Lp.fourier_toTemperedDistribution_eq G)
    simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply,
      smul_eq_mul] at h
    rw [← integral_fourier_mul_eq φ hg1]
    refine h.symm.trans (integral_congr_ae ?_)
    filter_upwards [hGg] with x hx
    rw [hx]
    rfl
  have hloc : LocallyIntegrable (fun ξ => (𝓕₂ G : L2) ξ - 𝓕 g ξ) volume :=
    (h2.locallyIntegrable (by norm_num)).sub hc.locallyIntegrable
  have h0 := ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc fun ψ hψ hψc => by
    have hs1 : HasCompactSupport (Complex.ofRealCLM ∘ ψ) := hψc.comp_left rfl
    have hs2 : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ ψ) := by fun_prop
    set φ := hs1.toSchwartzMap hs2
    have hφ : ∀ x, φ x = (ψ x : ℂ) := fun x => rfl
    have i1 : Integrable fun ξ => φ ξ * (𝓕₂ G : L2) ξ :=
      (φ.memLp 2).integrable_mul h2
    have i2 : Integrable fun ξ => φ ξ * 𝓕 g ξ :=
      φ.integrable.mul_bdd hc.aestronglyMeasurable (Eventually.of_forall hbd)
    calc ∫ x, ψ x • ((𝓕₂ G : L2) x - 𝓕 g x)
        = ∫ x, φ x * (𝓕₂ G : L2) x - φ x * 𝓕 g x := by
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          simp only [hφ, Complex.real_smul, mul_sub]
      _ = 0 := by rw [integral_sub i1 i2, key φ, sub_self]
  filter_upwards [h0] with ξ h
  exact sub_eq_zero.1 h

end Compat

/-! ## Part 4: the perturbed frozen operator -/

section Perturbed

open MathlibExt.Analysis.Scattering.BasePointCutoffFrozenEllipticity3D
open MathlibExt.Analysis.Scattering.SobolevH2ToSupNormInterp3D
open MathlibExt.Analysis.Scattering.FrozenNormalOperatorL2Stability3D
open MathlibExt.Analysis.Scattering.CkToFourierHkBound3D

/-- The `H^{1/2}` weight `jw^{1/2} = (1 + ‖ξ‖²)^{1/2}`. -/
def halfW (ξ : E3) : ℝ := jw ξ ^ (1 / 2 : ℝ)

theorem measurable_halfW : Measurable halfW :=
  (continuous_jw.rpow_const fun ξ => Or.inl (jw_pos ξ).ne').measurable

theorem one_le_halfW (ξ : E3) : 1 ≤ halfW ξ :=
  Real.one_le_rpow (one_le_jw ξ) (by norm_num)

/-- **The remainder hypothesis** (assumed, not proved anywhere in the stack): `R` and its
adjoint `R'` map `L²(ℝ³)` to `H¹(ℝ³)` with norm at most `ε`. -/
structure RemainderBound (R R' : L2 →ₗ[ℂ] L2) (ε : ℝ) : Prop where
  adjoint : ∀ u v, ⟪R u, v⟫ = ⟪u, R' v⟫
  nonneg : 0 ≤ ε
  int : ∀ u, WInt halfW (fourierOf R u)
  bound : ∀ u, wSq halfW (fourierOf R u) ≤ (ε * ‖u‖) ^ 2
  int' : ∀ u, WInt halfW (fourierOf R' u)
  bound' : ∀ u, wSq halfW (fourierOf R' u) ≤ (ε * ‖u‖) ^ 2

/-- The smoothing multiplier `ε jw^{-1/2}` has `|·| ≤ ε`. -/
theorem abs_smoothMul_le {ε : ℝ} (hε : 0 ≤ ε) (ξ : E3) : |ε * (halfW ξ)⁻¹| ≤ ε := by
  have h1 := one_le_halfW ξ
  rw [abs_of_nonneg (mul_nonneg hε (inv_nonneg.2 (zero_le_one.trans h1)))]
  exact mul_le_of_le_one_right hε (inv_le_one_of_one_le₀ h1)

theorem measurable_smoothMul (ε : ℝ) : Measurable fun ξ => ε * (halfW ξ)⁻¹ :=
  measurable_const.mul measurable_halfW.inv

/-- **A nonzero instance of the hypothesis.** `R = ε 𝓕⁻¹ jw^{-1/2} 𝓕` (order `−1`, self-adjoint)
satisfies `RemainderBound R R ε`, with equality `‖R u‖_{H¹} = ε ‖u‖`. -/
theorem remainderBound_smoothMul {ε : ℝ} (hε : 0 ≤ ε) :
    RemainderBound (fmul (measurable_smoothMul ε) (abs_smoothMul_le hε))
      (fmul (measurable_smoothMul ε) (abs_smoothMul_le hε)) ε := by
  have hpt : ∀ u : L2, (fun ξ => halfW ξ ^ 2 *
      ‖((fourierOf (fmul (measurable_smoothMul ε) (abs_smoothMul_le hε)) u : L2) : E3 → ℂ) ξ‖ ^ 2)
      =ᵐ[volume] fun ξ => ε ^ 2 * ‖((𝓕₂ u : L2) : E3 → ℂ) ξ‖ ^ 2 := fun u => by
    have e : fourierOf (fmul (measurable_smoothMul ε) (abs_smoothMul_le hε)) u =
        mulOp (measurable_smoothMul ε) (abs_smoothMul_le hε) (𝓕₂ u) := by
      rw [fourierOf, fmul_apply]; exact LinearIsometryEquiv.apply_symm_apply _ _
    rw [e]
    filter_upwards [mulOp_ae (measurable_smoothMul ε) (abs_smoothMul_le hε) (𝓕₂ u)] with ξ hξ
    rw [hξ, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    have h0 : halfW ξ ≠ 0 := (zero_lt_one.trans_le (one_le_halfW ξ)).ne'
    field_simp
  have hint : ∀ u, WInt halfW (fourierOf (fmul (measurable_smoothMul ε) (abs_smoothMul_le hε)) u) :=
    fun u => ((integrable_norm_sq_L2 (𝓕₂ u)).const_mul (ε ^ 2)).congr (hpt u).symm
  have hb : ∀ u, wSq halfW (fourierOf (fmul (measurable_smoothMul ε) (abs_smoothMul_le hε)) u) ≤
      (ε * ‖u‖) ^ 2 := fun u => by
    rw [wSq, integral_congr_ae (hpt u), integral_const_mul, ← norm_sq_L2,
      LinearIsometryEquiv.norm_map, mul_pow]
  exact ⟨inner_fmul _ _, hε, hint, hb, hint, hb⟩

/-- **`H^{-1/2} → H^{1/2}`.** Under `RemainderBound R R' ε`,
`∫ jw^{1/2} |𝓕(R f)|² ≤ ε² ∫ |𝓕 f|²/jw^{1/2}` for every `f ∈ L²`. -/
theorem RemainderBound.halfSobolev {R R' : L2 →ₗ[ℂ] L2} {ε : ℝ} (hR : RemainderBound R R' ε)
    (f : L2) :
    Integrable (fun ξ : E3 => halfW ξ * nsq (𝓕₂ (R f)) ξ) ∧
      ∫ ξ, halfW ξ * nsq (𝓕₂ (R f)) ξ ≤
        ε ^ 2 * ∫ ξ, nsq (𝓕₂ f) ξ / halfW ξ :=
  halfSobolev_bound_of_weighted measurable_halfW one_pos one_le_halfW R R' hR.adjoint hR.nonneg
    hR.int hR.bound hR.int' hR.bound' f

/-- **Headline 2 (perturbed stability).** Let `R` satisfy the remainder hypothesis with
`ε ≤ c₀/2`, and let `r` be an integrable representative of `R f`. Then
`‖f‖²_{H^{-1/2}} ≤ (2/c₀)² ‖launchOp f + r‖²_{H^{1/2}}`. -/
theorem launchOp_perturbed_stability {α₀ α₁ S M : ℝ} {α ψ : ℝ → ℝ} (hα : BendBounds α₀ α₁ α)
    (h : SlopeCutoff S M ψ) (hS : 0 ≤ S)
    (hsmall : tailConst α₀ α₁ S M * decayConst (1 / (4 * α₁)) ≤ gaussConst α₀ / 2)
    (A : Matrix (Fin 2) (Fin 2) ℝ) {R R' : L2 →ₗ[ℂ] L2} {ε : ℝ} (hR : RemainderBound R R' ε)
    (hεc : ε ≤ stabConst α₀ A / 2) (f : 𝓢(E3, ℂ)) {r : E3 → ℂ} (hr : Integrable r)
    (hrR : (R (f.toLp 2) : E3 → ℂ) =ᵐ[volume] r) :
    ∫ ξ, ‖𝓕 (f : E3 → ℂ) ξ‖ ^ 2 / jw ξ ^ (1 / 2 : ℝ) ≤
      (2 / stabConst α₀ A) ^ 2 * ∫ ξ, jw ξ ^ (1 / 2 : ℝ) * ‖𝓕 (launchOp α ψ A f + r) ξ‖ ^ 2 := by
  obtain ⟨hI, hB⟩ := hR.halfSobolev (f.toLp 2)
  have hmem : MemLp r 2 := (Lp.memLp (R (f.toLp 2))).ae_eq hrR
  have hrep : R (f.toLp 2) = hmem.toLp r := Lp.ext (hrR.trans hmem.coeFn_toLp.symm)
  have hF : ((𝓕₂ (R (f.toLp 2)) : L2) : E3 → ℂ) =ᵐ[volume] 𝓕 r := by
    rw [hrep]; exact fourier_toLp_ae_eq hr hmem
  have hFf : ((𝓕₂ (f.toLp 2) : L2) : E3 → ℂ) =ᵐ[volume] 𝓕 (f : E3 → ℂ) := by
    have e : 𝓕₂ (f.toLp 2) = (𝓕 f).toLp 2 := SchwartzMap.toLp_fourier_eq f
    rw [e]; exact (𝓕 f).coeFn_toLp 2 volume
  have e1 : ∫ ξ, halfW ξ * nsq (𝓕₂ (R (f.toLp 2))) ξ =
      ∫ ξ, jw ξ ^ (1 / 2 : ℝ) * ‖𝓕 r ξ‖ ^ 2 :=
    integral_congr_ae (hF.mono fun ξ hξ => by simp only [halfW, nsq, hξ])
  have e2 : ∫ ξ, nsq (𝓕₂ (f.toLp 2)) ξ / halfW ξ =
      ∫ ξ, ‖𝓕 (f : E3 → ℂ) ξ‖ ^ 2 / jw ξ ^ (1 / 2 : ℝ) :=
    integral_congr_ae (hFf.mono fun ξ hξ => by simp only [halfW, nsq, hξ])
  have hrI : Integrable fun ξ => jw ξ ^ (1 / 2 : ℝ) * ‖𝓕 r ξ‖ ^ 2 :=
    hI.congr (hF.mono fun ξ hξ => by simp only [halfW, nsq, hξ])
  have hnn : 0 ≤ ∫ ξ, ‖𝓕 (f : E3 → ℂ) ξ‖ ^ 2 / jw ξ ^ (1 / 2 : ℝ) := integral_nonneg fun ξ =>
    div_nonneg (by positivity) (Real.rpow_nonneg (jw_pos ξ).le _)
  refine launchOp_add_stability hα h hS hsmall A f hr hrI ?_
  rw [← e1]
  refine hB.trans ?_
  rw [e2]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hR.nonneg hεc 2) hnn

/-! ## Part 5: the sup bound, `C⁶`, `θ = 8/13 > 1/2` -/

/-- **Headline 3 (`L^∞` stability, `C⁶`).** For `v ∈ C_c^∞` supported in `B_ρ` with
`‖D^k v‖ ≤ K` for `k ≤ 6`, under the remainder hypothesis with `ε ≤ c₀/2`,
`‖v‖_∞ ≤ π ((2/c₀)² ‖launchOp v + r‖²_{H^{1/2}})^{4/13} (|B_ρ| ((1+3 lapC)³ K)²)^{5/26}`:
exponent `θ = 8/13 > 1/2` on the measured data. -/
theorem launchOp_perturbed_sup_C6 {α₀ α₁ S M : ℝ} {α ψ : ℝ → ℝ} (hα : BendBounds α₀ α₁ α)
    (h : SlopeCutoff S M ψ) (hS : 0 ≤ S)
    (hsmall : tailConst α₀ α₁ S M * decayConst (1 / (4 * α₁)) ≤ gaussConst α₀ / 2)
    (A : Matrix (Fin 2) (Fin 2) ℝ) {R R' : L2 →ₗ[ℂ] L2} {ε : ℝ} (hR : RemainderBound R R' ε)
    (hεc : ε ≤ stabConst α₀ A / 2) {v : E3 → ℂ} (hv : ContDiff ℝ ∞ v) (hvc : HasCompactSupport v)
    {ρ K : ℝ} (hρ : tsupport v ⊆ Metric.closedBall 0 ρ)
    (hK : ∀ k ≤ 6, ∀ x, ‖iteratedFDeriv ℝ k v x‖ ≤ K) {r : E3 → ℂ} (hr : Integrable r)
    (hrR : (R ((hvc.toSchwartzMap hv).toLp 2) : E3 → ℂ) =ᵐ[volume] r) (x : E3) :
    ‖v x‖ ≤ π * ((2 / stabConst α₀ A) ^ 2 *
        ∫ ξ, jw ξ ^ (1 / 2 : ℝ) * ‖𝓕 (launchOp α ψ A v + r) ξ‖ ^ 2) ^ (4 / 13 : ℝ) *
      (volume.real (Metric.closedBall (0 : E3) ρ) * ((1 + 3 * lapC) ^ 3 * K) ^ 2) ^
        (5 / 26 : ℝ) := by
  refine (norm_le_Hminushalf_interp_C6 hv hvc hρ hK x).trans ?_
  have hst := launchOp_perturbed_stability hα h hS hsmall A hR hεc (hvc.toSchwartzMap hv) hr hrR
  have hnn : 0 ≤ ∫ ξ, ‖𝓕 v ξ‖ ^ 2 / jw ξ ^ (1 / 2 : ℝ) := integral_nonneg fun ξ =>
    div_nonneg (by positivity) (Real.rpow_nonneg (jw_pos ξ).le _)
  gcongr
  exact hst

end Perturbed

end MathlibExt.Analysis.Scattering.PerturbedOperatorNormH12Stability3D
