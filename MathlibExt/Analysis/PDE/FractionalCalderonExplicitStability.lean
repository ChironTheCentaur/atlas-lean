/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.PDE.FractionalCalderonGSU

/-!
# Explicit stability constants for the fractional Calderón problem (`AH49`)

Builds on the Ghosh–Salo–Uhlmann formalization `FractionalCalderonGSU` (`AH44`) for
`(-Δ)^s u + q u = 0` in `Ω ⊆ closedBall 0 R`, `u = g` outside `Ω`, every `d ≥ 1`, `0 < s < 1`.
All constants below are closed-form; none is produced by compactness or contradiction.

1. **Exact weak form of the DN difference.** `dn_sub_eq_inner`:
   `Λ_{q₁}(g₁, g₂) - Λ_{q₂}(g₁, g₂) = ⟪u₂*|_Ω, (q₁ - q₂) u₁|_Ω⟫_{L²(Ω)}` with `u₁` the
   `q₁`-solution with data `g₁` and `u₂*` the adjoint (`conj q₂`) solution with data `g₂`.
2. **Explicit forward Lipschitz stability of the DN map.** `dn_lipschitz`:
   `|Λ_{q₁}(g₁,g₂) - Λ_{q₂}(g₁,g₂)| ≤ ‖q₁ - q₂‖_∞ · P(M₁) · P(M₂) · ‖g₁‖ ‖g₂‖` with the explicit
   well-posedness constant `P(M) = 1 + (1 + M)(1 + C_P)/C_P` (`poissonConst`), where `C_P` is the
   explicit fractional Poincaré constant of `AH44`.
3. **Explicit exterior kernel bound.** `norm_fracLaplacianExt_le`: if `u` vanishes within
   distance `ρ` of `x`, then `|(-Δ)^s u(x)| ≤ c_{d,s} ρ^{-(d+2s)} ‖u‖_{L¹}` — the off-diagonal
   decay of the Riesz kernel that drives exterior DN smoothing.
4. **Explicit logarithmic stability from explicit quantitative Runge approximation.**
   `QuantRunge P W 𝒜 K μ` records a Rüland–Salo type Runge estimate with explicit exponential
   cost `exp (K ε^{-μ})`. `explicit_log_stability` then proves, with the explicit threshold
   `δ₀ = exp(-max 1 (4K))` and explicit constant `3 η (4K)^{1/μ} + 2`,
   `|⟪f₂, (q₁ - q₂) f₁⟫| ≤ (3 η (4K)^{1/μ} + 2) (log δ⁻¹)^{-min(1, 1/μ)}` for all targets
   `f₁, f₂` in the class, whenever the DN maps differ by at most `δ ≤ δ₀` on the exterior data.
   The underlying real-variable choice of the Runge accuracy is `log_stability_choice`.
5. **Mandache metric-entropy mechanism.** `mandache_pigeonhole` and
   `mandache_modulus_lower_bound`: an `ε`-separated family of potentials whose DN images are
   covered by fewer `δ/2`-balls forces every stability modulus to satisfy `ω(δ) ≥ ε`.
6. **Capstone:** `fractional_calderon_explicit_stability_capstone`.

## Honest scope

* The quantitative Runge estimate with explicit cost (`QuantRunge`) is a hypothesis of part 4:
  proving it requires quantitative unique continuation for `(-Δ)^s` with explicit constants,
  which is not formalized (AH44 proves the qualitative Runge density only).
* Part 5 is the abstract pigeonhole mechanism; the explicit entropy counts for fractional DN
  maps (exponential decay of the exterior-to-exterior singular values) are not formalized
  beyond the pointwise kernel bound of part 3.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped Real InnerProductSpace ComplexConjugate
open MeasureTheory Set Filter Metric

namespace MathlibExt.Analysis.PDE.FractionalCalderonExplicitStability

open MathlibExt.Analysis.PDE.FractionalCalderonGSU

/-! ## Setup: admissible potentials, solutions and DN forms -/

/-- An admissible potential on `Ω`: measurable, bounded by `M ≥ 0` and accretive. -/
structure AdmPot (d : ℕ) (Ω : Set (Rd d)) where
  /-- The potential. -/
  q : Rd d → ℂ
  /-- An `L^∞` bound. -/
  M : ℝ
  meas : AEStronglyMeasurable q (volume.restrict Ω)
  bd : ∀ᵐ x ∂(volume.restrict Ω), ‖q x‖ ≤ M
  M_nn : 0 ≤ M
  re_nn : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ (q x).re

namespace AdmPot

variable {d : ℕ} {Ω : Set (Rd d)}

/-- The adjoint potential `conj ∘ q`. -/
def adj (P : AdmPot d Ω) : AdmPot d Ω where
  q := fun x => conj (P.q x)
  M := P.M
  meas := Complex.conjCLE.continuous.comp_aestronglyMeasurable P.meas
  bd := by
    filter_upwards [P.bd] with x hx
    rwa [RCLike.norm_conj]
  M_nn := P.M_nn
  re_nn := by
    filter_upwards [P.re_nn] with x hx
    simpa only [Complex.conj_re] using hx

theorem adj_M (P : AdmPot d Ω) : P.adj.M = P.M := rfl

end AdmPot

variable {d : ℕ} {s R : ℝ} {Ω : Set (Rd d)}

/-- Exterior Dirichlet solution `u_g` for the potential `P`. -/
def sol (hd : 1 ≤ d) (hs0 : 0 < s) (hs1 : s < 1) (hR : 0 < R)
    (hΩ : Ω ⊆ closedBall (0 : Rd d) R) (P : AdmPot d Ω) (g : HsSpace d s) : HsSpace d s :=
  poissonSol d hd hs0 hs1 hR hΩ P.meas P.bd P.M_nn P.re_nn g

/-- Exterior DN form `Λ_P(g₁, g₂)`. -/
def dn (hd : 1 ≤ d) (hs0 : 0 < s) (hs1 : s < 1) (hR : 0 < R)
    (hΩ : Ω ⊆ closedBall (0 : Rd d) R) (P : AdmPot d Ω) (g₁ g₂ : HsSpace d s) : ℂ :=
  dnForm d hd hs0 hs1 hR hΩ P.meas P.bd P.M_nn P.re_nn g₁ g₂

/-- Restriction `u ↦ u|_Ω ∈ L²(Ω)`. -/
def rst (Ω : Set (Rd d)) (u : HsSpace d s) : Lp ℂ 2 (volume.restrict Ω) :=
  lpRestrict d Ω (hsToL2 d s u)

/-- Explicit well-posedness constant `P(M) = 1 + (1 + M)(1 + C_P)/C_P`. -/
def poissonConst (d : ℕ) (s R M : ℝ) : ℝ :=
  1 + (1 + M) * (1 + fractionalPoincareConst d s R) / fractionalPoincareConst d s R

theorem poissonConst_nonneg (d : ℕ) {s R M : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hR : 0 < R)
    (hM : 0 ≤ M) : 0 ≤ poissonConst d s R M := by
  unfold poissonConst
  have := fractionalPoincareConst_pos d hs0 hs1 hR
  positivity

theorem sol_norm_le (hd : 1 ≤ d) (hs0 : 0 < s) (hs1 : s < 1) (hR : 0 < R)
    (hΩ : Ω ⊆ closedBall (0 : Rd d) R) (P : AdmPot d Ω) (g : HsSpace d s) :
    ‖sol hd hs0 hs1 hR hΩ P g‖ ≤ poissonConst d s R P.M * ‖g‖ :=
  poissonSol_norm_le d hd hs0 hs1 hR hΩ P.meas P.bd P.M_nn P.re_nn g

theorem rst_norm_le (u : HsSpace d s) : ‖rst Ω u‖ ≤ ‖u‖ :=
  (lpRestrict_norm_le d Ω _).trans (hsToL2_norm_le d s u)

/-! ## Part 1: exact weak form of the DN difference -/

/-- **Weak form of the DN difference:**
`Λ_{P₁}(g₁, g₂) - Λ_{P₂}(g₁, g₂) = ⟪u₂*|_Ω, (q₁ - q₂) u₁|_Ω⟫`. -/
theorem dn_sub_eq_inner (hd : 1 ≤ d) (hs0 : 0 < s) (hs1 : s < 1) (hR : 0 < R)
    (hΩ : Ω ⊆ closedBall (0 : Rd d) R) (P₁ P₂ : AdmPot d Ω) (g₁ g₂ : HsSpace d s) :
    dn hd hs0 hs1 hR hΩ P₁ g₁ g₂ - dn hd hs0 hs1 hR hΩ P₂ g₁ g₂ =
      ⟪rst Ω (sol hd hs0 hs1 hR hΩ P₂.adj g₂),
        lpMulOp P₁.meas P₁.bd P₁.M_nn (rst Ω (sol hd hs0 hs1 hR hΩ P₁ g₁)) -
        lpMulOp P₂.meas P₂.bd P₂.M_nn (rst Ω (sol hd hs0 hs1 hR hΩ P₁ g₁))⟫_ℂ := by
  set u₁ := sol hd hs0 hs1 hR hΩ P₁ g₁ with hu₁
  set u₂_dir := sol hd hs0 hs1 hR hΩ P₂ g₁ with hu₂d
  set u₂_adj := sol hd hs0 hs1 hR hΩ P₂.adj g₂ with hu₂a
  have hu₂_sub : u₂_adj - g₂ ∈ Htilde d s Ω :=
    poissonSol_sub_mem d hd hs0 hs1 hR hΩ P₂.adj.meas P₂.adj.bd P₂.adj.M_nn P₂.adj.re_nn g₂
  have hdn1 : dn hd hs0 hs1 hR hΩ P₁ g₁ g₂ = fracSesqForm d s Ω P₁.q u₁ u₂_adj := by
    have h0 := poissonSol_weak d hd hs0 hs1 hR hΩ P₁.meas P₁.bd P₁.M_nn P₁.re_nn g₁ hu₂_sub
    rw [fracSesqForm_sub_right d s Ω P₁.meas P₁.bd P₁.M_nn] at h0
    exact (sub_eq_zero.mp h0).symm
  have hdn2 : dn hd hs0 hs1 hR hΩ P₂ g₁ g₂ = fracSesqForm d s Ω P₂.q u₁ u₂_adj := by
    have h0 : fracSesqForm d s Ω P₂.q u₂_dir (u₂_adj - g₂) = 0 :=
      poissonSol_weak d hd hs0 hs1 hR hΩ P₂.meas P₂.bd P₂.M_nn P₂.re_nn g₁ hu₂_sub
    rw [fracSesqForm_sub_right d s Ω P₂.meas P₂.bd P₂.M_nn] at h0
    have hstep1 : fracSesqForm d s Ω P₂.q u₂_dir g₂ = fracSesqForm d s Ω P₂.q u₂_dir u₂_adj :=
      (sub_eq_zero.mp h0).symm
    have hdiff_mem : u₁ - u₂_dir ∈ Htilde d s Ω := by
      have heq : u₁ - u₂_dir = (u₁ - g₁) - (u₂_dir - g₁) := by abel
      rw [heq]
      exact (Htilde d s Ω).sub_mem
        (poissonSol_sub_mem d hd hs0 hs1 hR hΩ P₁.meas P₁.bd P₁.M_nn P₁.re_nn g₁)
        (poissonSol_sub_mem d hd hs0 hs1 hR hΩ P₂.meas P₂.bd P₂.M_nn P₂.re_nn g₁)
    have hstep2 : fracSesqForm d s Ω P₂.q (u₁ - u₂_dir) u₂_adj = 0 := by
      apply (starRingEnd ℂ).injective
      rw [map_zero, fracSesqForm_conj d s Ω P₂.meas P₂.bd P₂.M_nn]
      exact poissonSol_weak d hd hs0 hs1 hR hΩ P₂.adj.meas P₂.adj.bd P₂.adj.M_nn P₂.adj.re_nn g₂
        hdiff_mem
    rw [fracSesqForm_sub_left d s Ω P₂.meas P₂.bd P₂.M_nn] at hstep2
    exact hstep1.trans (sub_eq_zero.mp hstep2).symm
  rw [hdn1, hdn2, fracSesqForm_eq_inner d s Ω P₁.meas P₁.bd P₁.M_nn,
    fracSesqForm_eq_inner d s Ω P₂.meas P₂.bd P₂.M_nn, inner_sub_right]
  unfold rst
  ring

/-- `M_{q₁} f - M_{q₂} f = M_{q₁ - q₂} f` on `L²(Ω)`. -/
theorem mulOp_sub_eq (P₁ P₂ : AdmPot d Ω) {η : ℝ} (hη : 0 ≤ η)
    (hdiff : ∀ᵐ x ∂(volume.restrict Ω), ‖(P₁.q - P₂.q) x‖ ≤ η)
    (f : Lp ℂ 2 (volume.restrict Ω)) :
    lpMulOp P₁.meas P₁.bd P₁.M_nn f - lpMulOp P₂.meas P₂.bd P₂.M_nn f =
      lpMulOp (P₁.meas.sub P₂.meas) hdiff hη f := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (lpMulOp P₁.meas P₁.bd P₁.M_nn f)
      (lpMulOp P₂.meas P₂.bd P₂.M_nn f), lpMulOp_coeFn P₁.meas P₁.bd P₁.M_nn f,
    lpMulOp_coeFn P₂.meas P₂.bd P₂.M_nn f, lpMulOp_coeFn (P₁.meas.sub P₂.meas) hdiff hη f]
    with x h1 h2 h3 h4
  rw [h1, Pi.sub_apply, h2, h3, h4, Pi.sub_apply]
  ring

/-! ## Part 2: explicit forward Lipschitz stability of the DN map -/

/-- **Explicit forward stability:**
`|Λ_{q₁}(g₁,g₂) - Λ_{q₂}(g₁,g₂)| ≤ η · P(M₁) · P(M₂) · ‖g₁‖ ‖g₂‖` when `|q₁ - q₂| ≤ η`. -/
theorem dn_lipschitz (hd : 1 ≤ d) (hs0 : 0 < s) (hs1 : s < 1) (hR : 0 < R)
    (hΩ : Ω ⊆ closedBall (0 : Rd d) R) (P₁ P₂ : AdmPot d Ω) {η : ℝ} (hη : 0 ≤ η)
    (hdiff : ∀ᵐ x ∂(volume.restrict Ω), ‖(P₁.q - P₂.q) x‖ ≤ η) (g₁ g₂ : HsSpace d s) :
    ‖dn hd hs0 hs1 hR hΩ P₁ g₁ g₂ - dn hd hs0 hs1 hR hΩ P₂ g₁ g₂‖ ≤
      η * poissonConst d s R P₁.M * poissonConst d s R P₂.M * ‖g₁‖ * ‖g₂‖ := by
  rw [dn_sub_eq_inner, mulOp_sub_eq P₁ P₂ hη hdiff]
  set a := rst Ω (sol hd hs0 hs1 hR hΩ P₂.adj g₂)
  set b := rst Ω (sol hd hs0 hs1 hR hΩ P₁ g₁)
  have ha : ‖a‖ ≤ poissonConst d s R P₂.M * ‖g₂‖ :=
    (rst_norm_le _).trans (sol_norm_le hd hs0 hs1 hR hΩ P₂.adj g₂)
  have hb : ‖b‖ ≤ poissonConst d s R P₁.M * ‖g₁‖ :=
    (rst_norm_le _).trans (sol_norm_le hd hs0 hs1 hR hΩ P₁ g₁)
  have hT := lpMulOp_norm_le (P₁.meas.sub P₂.meas) hdiff hη b
  have hC₁ := poissonConst_nonneg d (M := P₁.M) hs0 hs1 hR P₁.M_nn
  have hC₂ := poissonConst_nonneg d (M := P₂.M) hs0 hs1 hR P₂.M_nn
  calc ‖⟪a, lpMulOp (P₁.meas.sub P₂.meas) hdiff hη b⟫_ℂ‖
      ≤ ‖a‖ * ‖lpMulOp (P₁.meas.sub P₂.meas) hdiff hη b‖ := norm_inner_le_norm _ _
    _ ≤ (poissonConst d s R P₂.M * ‖g₂‖) * (η * (poissonConst d s R P₁.M * ‖g₁‖)) :=
        mul_le_mul ha (hT.trans (mul_le_mul_of_nonneg_left hb hη)) (norm_nonneg _)
          (by positivity)
    _ = η * poissonConst d s R P₁.M * poissonConst d s R P₂.M * ‖g₁‖ * ‖g₂‖ := by ring

/-! ## Part 3: explicit exterior kernel bound -/

/-- **Off-diagonal Riesz kernel bound:** if `u` vanishes within distance `ρ` of `x`, then
`|(-Δ)^s u(x)| ≤ c_{d,s} ρ^{-(d+2s)} ‖u‖_{L¹}`. -/
theorem norm_fracLaplacianExt_le (d : ℕ) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {u : Rd d → ℂ} (hu : Integrable u volume) {x : Rd d} {ρ : ℝ} (hρ : 0 < ρ)
    (hsupp : ∀ y, ‖x - y‖ < ρ → u y = 0) :
    ‖fracLaplacianExt d s u x‖ ≤
      fractionalLaplacianConst d s * (ρ ^ (-((d : ℝ) + 2 * s)) * ∫ y, ‖u y‖) := by
  unfold fracLaplacianExt
  have hc := fractionalLaplacianConst_pos d hs0 hs1
  rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hc.le]
  refine mul_le_mul_of_nonneg_left ?_ hc.le
  have hp : 0 ≤ (d : ℝ) + 2 * s := by positivity
  have key : ∀ y, ‖u y / ((‖x - y‖ ^ ((d : ℝ) + 2 * s) : ℝ) : ℂ)‖ ≤
      ρ ^ (-((d : ℝ) + 2 * s)) * ‖u y‖ := by
    intro y
    by_cases h : ‖x - y‖ < ρ
    · rw [hsupp y h]
      simp
    · rw [not_lt] at h
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
        Real.rpow_neg hρ.le, div_eq_mul_inv, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      exact inv_anti₀ (Real.rpow_pos_of_pos hρ _) (Real.rpow_le_rpow hρ.le h hp)
  calc ‖∫ y, u y / ((‖x - y‖ ^ ((d : ℝ) + 2 * s) : ℝ) : ℂ)‖
      ≤ ∫ y, ρ ^ (-((d : ℝ) + 2 * s)) * ‖u y‖ :=
        norm_integral_le_of_norm_le (hu.norm.const_mul _) (Eventually.of_forall key)
    _ = ρ ^ (-((d : ℝ) + 2 * s)) * ∫ y, ‖u y‖ := integral_const_mul _ _

/-! ## Part 4: explicit logarithmic stability from explicit quantitative Runge -/

/-- **Explicit choice of the Runge accuracy.** For `δ ≤ exp (-max 1 (4K))`, with
`L = log δ⁻¹` and `ε = (4K/L)^{1/μ}`:
`a ε + b δ exp(2K ε^{-μ}) ≤ (a (4K)^{1/μ} + 2b) L^{-min(1, 1/μ)}`. -/
theorem log_stability_choice {a b K μ δ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hK : 0 < K)
    (hμ : 0 < μ) (hδ : 0 < δ) (hδ0 : δ ≤ Real.exp (-max 1 (4 * K))) :
    0 < (4 * K / Real.log δ⁻¹) ^ (1 / μ) ∧ (4 * K / Real.log δ⁻¹) ^ (1 / μ) ≤ 1 ∧
      a * (4 * K / Real.log δ⁻¹) ^ (1 / μ) +
          b * δ * Real.exp (2 * K * ((4 * K / Real.log δ⁻¹) ^ (1 / μ)) ^ (-μ)) ≤
        (a * (4 * K) ^ (1 / μ) + 2 * b) * Real.log δ⁻¹ ^ (-(min 1 (1 / μ))) := by
  set L := Real.log δ⁻¹ with hLdef
  have hlogδ : Real.log δ ≤ -max 1 (4 * K) := by
    have := Real.log_le_log hδ hδ0
    rwa [Real.log_exp] at this
  have hL : max 1 (4 * K) ≤ L := by
    rw [hLdef, Real.log_inv]
    linarith
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have hL4 : 4 * K ≤ L := (le_max_right _ _).trans hL
  have hLpos : 0 < L := by linarith
  have hq_pos : 0 < 4 * K / L := by positivity
  have hq_le : 4 * K / L ≤ 1 := (div_le_one hLpos).mpr hL4
  have hμinv : 0 < 1 / μ := by positivity
  refine ⟨Real.rpow_pos_of_pos hq_pos _, Real.rpow_le_one hq_pos.le hq_le hμinv.le, ?_⟩
  -- the exponential term
  have hpow : ((4 * K / L) ^ (1 / μ)) ^ (-μ) = L / (4 * K) := by
    rw [← Real.rpow_mul hq_pos.le, show 1 / μ * -μ = (-1 : ℝ) by field_simp, Real.rpow_neg_one,
      inv_div]
  have hexp : δ * Real.exp (2 * K * ((4 * K / L) ^ (1 / μ)) ^ (-μ)) = Real.exp (-(L / 2)) := by
    rw [hpow, show 2 * K * (L / (4 * K)) = L / 2 by field_simp; ring]
    have hδe : δ = Real.exp (-L) := by
      rw [hLdef, Real.log_inv, neg_neg, Real.exp_log hδ]
    rw [hδe, ← Real.exp_add]
    congr 1
    ring
  have hexp_le : Real.exp (-(L / 2)) ≤ 2 * L⁻¹ := by
    have h1 : L / 2 ≤ Real.exp (L / 2) := by
      have := Real.add_one_le_exp (L / 2)
      linarith
    rw [Real.exp_neg]
    calc (Real.exp (L / 2))⁻¹ ≤ (L / 2)⁻¹ := inv_anti₀ (by positivity) h1
      _ = 2 * L⁻¹ := by field_simp
  set ν := min 1 (1 / μ)
  have hν1 : ν ≤ 1 := min_le_left _ _
  have hνμ : ν ≤ 1 / μ := min_le_right _ _
  have hLinv : L⁻¹ ≤ L ^ (-ν) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hεeq : (4 * K / L) ^ (1 / μ) = (4 * K) ^ (1 / μ) * L ^ (-(1 / μ)) := by
    rw [Real.div_rpow (by positivity) hLpos.le, Real.rpow_neg hLpos.le, div_eq_mul_inv]
  have hLμ : L ^ (-(1 / μ)) ≤ L ^ (-ν) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have h4K : 0 ≤ (4 * K) ^ (1 / μ) := Real.rpow_nonneg (by positivity) _
  rw [mul_assoc b, hexp, hεeq]
  calc a * ((4 * K) ^ (1 / μ) * L ^ (-(1 / μ))) + b * Real.exp (-(L / 2))
      ≤ a * ((4 * K) ^ (1 / μ) * L ^ (-ν)) + b * (2 * L ^ (-ν)) := by
        gcongr
        exact hexp_le.trans (by linarith)
    _ = (a * (4 * K) ^ (1 / μ) + 2 * b) * L ^ (-ν) := by ring

/-- **Quantitative Runge approximation with explicit cost** (Rüland–Salo type): every target
`f ∈ 𝒜` can be approximated on `Ω` to accuracy `ε ∈ (0, 1]` by solutions with exterior data
`g ∈ W` of size at most `exp (K ε^{-μ})`. -/
def QuantRunge (hd : 1 ≤ d) (hs0 : 0 < s) (hs1 : s < 1) (hR : 0 < R)
    (hΩ : Ω ⊆ closedBall (0 : Rd d) R) (P : AdmPot d Ω) (W : Set (HsSpace d s))
    (𝒜 : Set (Lp ℂ 2 (volume.restrict Ω))) (K μ : ℝ) : Prop :=
  ∀ f ∈ 𝒜, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    ∃ g ∈ W, ‖rst Ω (sol hd hs0 hs1 hR hΩ P g) - f‖ ≤ ε ∧ ‖g‖ ≤ Real.exp (K * ε ^ (-μ))

/-- **Explicit logarithmic stability.** Assume explicit quantitative Runge approximation for
`q₁` (data in `W₁`) and for `conj q₂` (data in `W₂`) on a class `𝒜` of unit-size targets, and
`|q₁ - q₂| ≤ η`. If the DN maps differ by at most `δ` on `W₁ × W₂` with
`δ ≤ exp (-max 1 (4K))`, then for all `f₁, f₂ ∈ 𝒜`
`|⟪f₂, (q₁ - q₂) f₁⟫| ≤ (3η (4K)^{1/μ} + 2) (log δ⁻¹)^{-min(1, 1/μ)}`. -/
theorem explicit_log_stability (hd : 1 ≤ d) (hs0 : 0 < s) (hs1 : s < 1) (hR : 0 < R)
    (hΩ : Ω ⊆ closedBall (0 : Rd d) R) (P₁ P₂ : AdmPot d Ω) {W₁ W₂ : Set (HsSpace d s)}
    {𝒜 : Set (Lp ℂ 2 (volume.restrict Ω))} {K μ η δ : ℝ} (hK : 0 < K) (hμ : 0 < μ)
    (hη : 0 ≤ η) (hdiff : ∀ᵐ x ∂(volume.restrict Ω), ‖(P₁.q - P₂.q) x‖ ≤ η)
    (h𝒜 : ∀ f ∈ 𝒜, ‖f‖ ≤ 1)
    (hR₁ : QuantRunge hd hs0 hs1 hR hΩ P₁ W₁ 𝒜 K μ)
    (hR₂ : QuantRunge hd hs0 hs1 hR hΩ P₂.adj W₂ 𝒜 K μ)
    (hδ : 0 < δ) (hδ0 : δ ≤ Real.exp (-max 1 (4 * K)))
    (hdn : ∀ g₁ ∈ W₁, ∀ g₂ ∈ W₂,
      ‖dn hd hs0 hs1 hR hΩ P₁ g₁ g₂ - dn hd hs0 hs1 hR hΩ P₂ g₁ g₂‖ ≤ δ * ‖g₁‖ * ‖g₂‖)
    {f₁ f₂ : Lp ℂ 2 (volume.restrict Ω)} (hf₁ : f₁ ∈ 𝒜) (hf₂ : f₂ ∈ 𝒜) :
    ‖⟪f₂, lpMulOp (P₁.meas.sub P₂.meas) hdiff hη f₁⟫_ℂ‖ ≤
      (3 * η * (4 * K) ^ (1 / μ) + 2) * Real.log δ⁻¹ ^ (-(min 1 (1 / μ))) := by
  obtain ⟨hε0, hε1, hchoice⟩ :=
    log_stability_choice (a := 3 * η) (b := 1) (by positivity) zero_le_one hK hμ hδ hδ0
  set ε := (4 * K / Real.log δ⁻¹) ^ (1 / μ)
  obtain ⟨g₁, hg₁W, hg₁a, hg₁n⟩ := hR₁ f₁ hf₁ ε hε0 hε1
  obtain ⟨g₂, hg₂W, hg₂a, hg₂n⟩ := hR₂ f₂ hf₂ ε hε0 hε1
  set T := lpMulOp (P₁.meas.sub P₂.meas) hdiff hη
  set u₁ := rst Ω (sol hd hs0 hs1 hR hΩ P₁ g₁)
  set v₂ := rst Ω (sol hd hs0 hs1 hR hΩ P₂.adj g₂)
  have hT : ∀ f, ‖T f‖ ≤ η * ‖f‖ := fun f => lpMulOp_norm_le _ hdiff hη f
  have hf₁n := h𝒜 f₁ hf₁
  have hf₂n := h𝒜 f₂ hf₂
  have hv₂n : ‖v₂‖ ≤ 2 := by
    have := norm_le_norm_add_norm_sub' v₂ f₂
    have h' : ‖v₂‖ ≤ ‖f₂‖ + ‖v₂ - f₂‖ := by
      calc ‖v₂‖ = ‖f₂ + (v₂ - f₂)‖ := by rw [add_sub_cancel]
        _ ≤ ‖f₂‖ + ‖v₂ - f₂‖ := norm_add_le _ _
    linarith
  have hsplit : ⟪f₂, T f₁⟫_ℂ =
      ⟪f₂ - v₂, T f₁⟫_ℂ + ⟪v₂, T (f₁ - u₁)⟫_ℂ + ⟪v₂, T u₁⟫_ℂ := by
    rw [map_sub, inner_sub_right, inner_sub_left]
    ring
  have hmain : ⟪v₂, T u₁⟫_ℂ = dn hd hs0 hs1 hR hΩ P₁ g₁ g₂ - dn hd hs0 hs1 hR hΩ P₂ g₁ g₂ := by
    rw [dn_sub_eq_inner, mulOp_sub_eq P₁ P₂ hη hdiff]
  have hE1 : ‖⟪f₂ - v₂, T f₁⟫_ℂ‖ ≤ ε * η := by
    calc ‖⟪f₂ - v₂, T f₁⟫_ℂ‖ ≤ ‖f₂ - v₂‖ * ‖T f₁‖ := norm_inner_le_norm _ _
      _ ≤ ε * (η * 1) := by
          refine mul_le_mul (by rwa [norm_sub_rev]) ((hT f₁).trans ?_) (norm_nonneg _) hε0.le
          exact mul_le_mul_of_nonneg_left hf₁n hη
      _ = ε * η := by ring
  have hE2 : ‖⟪v₂, T (f₁ - u₁)⟫_ℂ‖ ≤ 2 * (η * ε) := by
    calc ‖⟪v₂, T (f₁ - u₁)⟫_ℂ‖ ≤ ‖v₂‖ * ‖T (f₁ - u₁)‖ := norm_inner_le_norm _ _
      _ ≤ 2 * (η * ε) := by
          refine mul_le_mul hv₂n ((hT _).trans ?_) (norm_nonneg _) (by norm_num)
          exact mul_le_mul_of_nonneg_left (by rwa [norm_sub_rev]) hη
  have hE3 : ‖⟪v₂, T u₁⟫_ℂ‖ ≤ 1 * δ * Real.exp (2 * K * ε ^ (-μ)) := by
    rw [hmain]
    refine (hdn g₁ hg₁W g₂ hg₂W).trans ?_
    have he : Real.exp (2 * K * ε ^ (-μ)) =
        Real.exp (K * ε ^ (-μ)) * Real.exp (K * ε ^ (-μ)) := by
      rw [← Real.exp_add]; ring_nf
    rw [he, one_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hg₁n hg₂n (norm_nonneg _) (Real.exp_pos _).le)
      hδ.le
  rw [hsplit]
  calc ‖⟪f₂ - v₂, T f₁⟫_ℂ + ⟪v₂, T (f₁ - u₁)⟫_ℂ + ⟪v₂, T u₁⟫_ℂ‖
      ≤ ‖⟪f₂ - v₂, T f₁⟫_ℂ‖ + ‖⟪v₂, T (f₁ - u₁)⟫_ℂ‖ + ‖⟪v₂, T u₁⟫_ℂ‖ :=
        norm_add₃_le
    _ ≤ ε * η + 2 * (η * ε) + 1 * δ * Real.exp (2 * K * ε ^ (-μ)) := by gcongr
    _ = 3 * η * ε + 1 * δ * Real.exp (2 * K * ε ^ (-μ)) := by ring
    _ ≤ (3 * η * (4 * K) ^ (1 / μ) + 2 * 1) * Real.log δ⁻¹ ^ (-(min 1 (1 / μ))) := hchoice
    _ = (3 * η * (4 * K) ^ (1 / μ) + 2) * Real.log δ⁻¹ ^ (-(min 1 (1 / μ))) := by ring

/-! ## Part 5: the Mandache metric-entropy mechanism -/

/-- **Mandache pigeonhole:** an `ε`-separated finite family whose images are covered by fewer
than `#P` balls of radius `δ/2` contains two members `ε` apart with images `δ`-close. -/
theorem mandache_pigeonhole {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (F : X → Y) {P : Finset X} {C : Finset Y} {ε δ : ℝ}
    (hsep : ∀ x ∈ P, ∀ x' ∈ P, x ≠ x' → ε ≤ dist x x')
    (hcov : ∀ x ∈ P, ∃ c ∈ C, dist (F x) c < δ / 2) (hcard : C.card < P.card) :
    ∃ x ∈ P, ∃ x' ∈ P, x ≠ x' ∧ ε ≤ dist x x' ∧ dist (F x) (F x') < δ := by
  classical
  have hP : P.Nonempty := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hcard)
  obtain ⟨x₀, -⟩ := hP
  have : Nonempty Y := ⟨F x₀⟩
  choose! c hcC hcd using hcov
  obtain ⟨x, hx, x', hx', hne, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard (f := c) fun a ha => hcC a ha
  refine ⟨x, hx, x', hx', hne, hsep x hx x' hx' hne, ?_⟩
  calc dist (F x) (F x') ≤ dist (F x) (c x) + dist (c x) (F x') := dist_triangle _ _ _
    _ < δ / 2 + δ / 2 := by
        have h2 : dist (c x) (F x') < δ / 2 := by
          rw [heq, dist_comm]
          exact hcd x' hx'
        exact add_lt_add (hcd x hx) h2
    _ = δ := by ring

/-- **Mandache lower bound on stability moduli:** under the covering hypothesis, any monotone
modulus `ω` with `dist x x' ≤ ω (dist (F x) (F x'))` on `P` satisfies `ε ≤ ω δ`. -/
theorem mandache_modulus_lower_bound {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (F : X → Y) {P : Finset X} {C : Finset Y} {ε δ : ℝ} {ω : ℝ → ℝ} (hω : Monotone ω)
    (hstab : ∀ x ∈ P, ∀ x' ∈ P, dist x x' ≤ ω (dist (F x) (F x')))
    (hsep : ∀ x ∈ P, ∀ x' ∈ P, x ≠ x' → ε ≤ dist x x')
    (hcov : ∀ x ∈ P, ∃ c ∈ C, dist (F x) c < δ / 2) (hcard : C.card < P.card) :
    ε ≤ ω δ := by
  obtain ⟨x, hx, x', hx', _, hε, hδ⟩ := mandache_pigeonhole F hsep hcov hcard
  exact hε.trans ((hstab x hx x' hx').trans (hω hδ.le))

/-! ## Capstone -/

/-- **Fractional Calderón explicit stability capstone:** exact weak form and explicit forward
Lipschitz stability of the DN map, explicit off-diagonal kernel bound, explicit logarithmic
stability from explicit quantitative Runge approximation, and the Mandache mechanism. -/
theorem fractional_calderon_explicit_stability_capstone (hd : 1 ≤ d) (hs0 : 0 < s)
    (hs1 : s < 1) (hR : 0 < R) (hΩ : Ω ⊆ closedBall (0 : Rd d) R) (P₁ P₂ : AdmPot d Ω)
    {η : ℝ} (hη : 0 ≤ η) (hdiff : ∀ᵐ x ∂(volume.restrict Ω), ‖(P₁.q - P₂.q) x‖ ≤ η) :
    (∀ g₁ g₂ : HsSpace d s,
      ‖dn hd hs0 hs1 hR hΩ P₁ g₁ g₂ - dn hd hs0 hs1 hR hΩ P₂ g₁ g₂‖ ≤
        η * poissonConst d s R P₁.M * poissonConst d s R P₂.M * ‖g₁‖ * ‖g₂‖) ∧
    (∀ {u : Rd d → ℂ}, Integrable u volume → ∀ {x : Rd d} {ρ : ℝ}, 0 < ρ →
      (∀ y, ‖x - y‖ < ρ → u y = 0) →
      ‖fracLaplacianExt d s u x‖ ≤
        fractionalLaplacianConst d s * (ρ ^ (-((d : ℝ) + 2 * s)) * ∫ y, ‖u y‖)) ∧
    (∀ {W₁ W₂ : Set (HsSpace d s)} {𝒜 : Set (Lp ℂ 2 (volume.restrict Ω))} {K μ δ : ℝ},
      0 < K → 0 < μ → (∀ f ∈ 𝒜, ‖f‖ ≤ 1) →
      QuantRunge hd hs0 hs1 hR hΩ P₁ W₁ 𝒜 K μ →
      QuantRunge hd hs0 hs1 hR hΩ P₂.adj W₂ 𝒜 K μ →
      0 < δ → δ ≤ Real.exp (-max 1 (4 * K)) →
      (∀ g₁ ∈ W₁, ∀ g₂ ∈ W₂,
        ‖dn hd hs0 hs1 hR hΩ P₁ g₁ g₂ - dn hd hs0 hs1 hR hΩ P₂ g₁ g₂‖ ≤ δ * ‖g₁‖ * ‖g₂‖) →
      ∀ f₁ ∈ 𝒜, ∀ f₂ ∈ 𝒜,
        ‖⟪f₂, lpMulOp (P₁.meas.sub P₂.meas) hdiff hη f₁⟫_ℂ‖ ≤
          (3 * η * (4 * K) ^ (1 / μ) + 2) * Real.log δ⁻¹ ^ (-(min 1 (1 / μ)))) :=
  ⟨fun g₁ g₂ => dn_lipschitz hd hs0 hs1 hR hΩ P₁ P₂ hη hdiff g₁ g₂,
    fun hu _ _ hρ hsupp => norm_fracLaplacianExt_le d hs0 hs1 hu hρ hsupp,
    fun hK hμ h𝒜 hR₁ hR₂ hδ hδ0 hdn _ hf₁ _ hf₂ =>
      explicit_log_stability hd hs0 hs1 hR hΩ P₁ P₂ hK hμ hη hdiff h𝒜 hR₁ hR₂ hδ hδ0 hdn
        hf₁ hf₂⟩

end MathlibExt.Analysis.PDE.FractionalCalderonExplicitStability
