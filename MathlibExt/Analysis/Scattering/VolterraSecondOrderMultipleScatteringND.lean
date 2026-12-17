/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Second-Order Volterra (Born) Expansion of Multiple Scattering, Third-Order Remainder

Track S, rung **S4**. For an abstract Lippmann–Schwinger / Volterra scattering system
`u = u₀ + G(η) u`, `Φ(η) = M(η) u` (all operators bounded, `G`, `M` linear in the contrast `η`),
we prove that the **second-order Volterra expansion** `Φ(η) = B₁(η) + B₂(η, η) + R₃(η)` holds
with an exact third-order remainder `R₃(η) = M(η) (G η)² u(η)` and
`‖R₃(η)‖ ≤ ‖M‖ ‖G‖² ‖u₀‖ ‖η‖³ / (1 - ‖G‖ ‖η‖)`, improving the first-Born error `O(‖η‖²)` to
`O(‖η‖³)`; and that data at the two amplitudes `t η` and `2 t η` isolate `B₁(η)` (error `O(t²)`)
and `B₂(η, η)` (error `O(t)`) by exact Richardson algebra, with explicit noisy-data bounds.

## Main results

* `inverse_one_sub_eq_partial_add` / `norm_inverse_one_sub_sub_partial_le`: in a complete
  normed ring, `(1 - x)⁻¹ = ∑_{k < n} x^k + x^n (1 - x)⁻¹` and, if `‖1‖ = 1`,
  `‖(1 - x)⁻¹ - ∑_{k < n} x^k‖ ≤ ‖x‖^n / (1 - ‖x‖)` (exact Neumann remainder; `n = 3` is
  `norm_inverse_one_sub_sub_second_le`).
* `VolterraSystem.forwardMap_eq_second_order`: `Φ(η) = B₁ η + B₂(η, η) + R₃ η` (exact).
* `VolterraSystem.norm_thirdRemainder_le`: `‖R₃ η‖ ≤ ‖M‖ ‖G‖² ‖u₀‖ ‖η‖³ / (1 - ‖G‖ ‖η‖)`.
* `VolterraSystem.norm_forwardMap_sub_firstBorn_le`: the first-Born error, `O(‖η‖²)`.
* `VolterraSystem.secondBorn_polarization`: the symmetric mixed term
  `B₂(η₁, η₂) + B₂(η₂, η₁)` from three diagonal experiments.
* `VolterraSystem.richardsonFirst_sub_eq`, `VolterraSystem.richardsonSecond_sub_eq`: exact
  amplitude-ε / amplitude-2ε isolation identities; `norm_richardsonFirst_sub_le`,
  `norm_richardsonSecond_sub_le`: `O(|t|²)` and `O(|t|)` bounds; `norm_noisyRichardsonFirst_sub_le`,
  `norm_noisyRichardsonSecond_sub_le`: the same with data noise `δ`.
* `scalarWitness_*`: the scalar system `Φ(η) = η / (1 - g η)` shows both orders are sharp: the
  first-Born error is exactly `g η² / (1 - g η)` and the third-order remainder is exactly
  `g² η³ / (1 - g η)`, bounded below by `|g|² |η|³ / (1 + |g| |η|)`.
-/

@[expose] public section

namespace MathlibExt.Analysis.Scattering.VolterraSecondOrderMultipleScatteringND

open Finset

/-! ### Section 1: Neumann series in a complete normed ring, exact remainder -/

section NeumannRemainder

variable {R : Type*} [NormedRing R] [CompleteSpace R]

/-- The resolvent fixed-point identity `(1 - x)⁻¹ = 1 + x (1 - x)⁻¹` for `‖x‖ < 1`. -/
theorem inverse_one_sub_eq_one_add_mul {x : R} (hx : ‖x‖ < 1) :
    Ring.inverse (1 - x) = 1 + x * Ring.inverse (1 - x) := by
  have hr : (1 - x) * Ring.inverse (1 - x) = 1 :=
    Ring.mul_inverse_cancel _ (IsUnit.one_sub_of_norm_lt_one hx)
  rw [sub_mul, one_mul] at hr
  exact eq_add_of_sub_eq hr

/-- Exact Neumann identity: `(1 - x)⁻¹ = ∑_{k < n} x^k + x^n (1 - x)⁻¹` for `‖x‖ < 1`. -/
theorem inverse_one_sub_eq_partial_add {x : R} (hx : ‖x‖ < 1) (n : ℕ) :
    Ring.inverse (1 - x) = (∑ k ∈ range n, x ^ k) + x ^ n * Ring.inverse (1 - x) := by
  have h1 := inverse_one_sub_eq_one_add_mul hx
  induction n with
  | zero => simp
  | succ n ih =>
    conv_lhs => rw [ih]
    conv_lhs => rw [h1]
    rw [sum_range_succ, mul_add, mul_one, pow_succ, mul_assoc, add_assoc]

/-- Exact Neumann remainder bound: if `‖1‖ = 1` and `‖x‖ < 1`, then
`‖(1 - x)⁻¹ - ∑_{k < n} x^k‖ ≤ ‖x‖^n / (1 - ‖x‖)`. -/
theorem norm_inverse_one_sub_sub_partial_le [NormOneClass R] {x : R} (hx : ‖x‖ < 1) (n : ℕ) :
    ‖Ring.inverse (1 - x) - ∑ k ∈ range n, x ^ k‖ ≤ ‖x‖ ^ n / (1 - ‖x‖) := by
  have hI : ‖Ring.inverse (1 - x)‖ ≤ (1 - ‖x‖)⁻¹ := by
    rw [NormedRing.inverse_one_sub x hx, Units.oneSub, Units.inv_mk]
    simpa using tsum_geometric_le_of_norm_lt_one x hx
  rw [inverse_one_sub_eq_partial_add hx n, add_sub_cancel_left, div_eq_mul_inv]
  calc ‖x ^ n * Ring.inverse (1 - x)‖ ≤ ‖x ^ n‖ * ‖Ring.inverse (1 - x)‖ := norm_mul_le _ _
    _ ≤ ‖x‖ ^ n * (1 - ‖x‖)⁻¹ := by gcongr; exact norm_pow_le x n

/-- Third-order case (second-order Volterra truncation in the algebra):
`‖(1 - x)⁻¹ - (1 + x + x²)‖ ≤ ‖x‖³ / (1 - ‖x‖)`. -/
theorem norm_inverse_one_sub_sub_second_le [NormOneClass R] {x : R} (hx : ‖x‖ < 1) :
    ‖Ring.inverse (1 - x) - (1 + x + x ^ 2)‖ ≤ ‖x‖ ^ 3 / (1 - ‖x‖) := by
  have h := norm_inverse_one_sub_sub_partial_le hx 3
  simpa [sum_range_succ] using h

end NeumannRemainder

/-! ### Section 2: The Volterra scattering system and its second-order expansion -/

/-- Abstract Volterra / Lippmann–Schwinger scattering system: total field `u = u₀ + G(η) u`,
data `Φ(η) = M(η) u`, with `G`, `M` bounded and linear in the contrast `η`. -/
structure VolterraSystem (𝕜 : Type*) [RCLike 𝕜]
    (E U F : Type*) [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup U] [NormedSpace 𝕜 U]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] where
  /-- Green–potential coupling `η ↦ (u ↦ G₀(η u))`. -/
  G : E →L[𝕜] U →L[𝕜] U
  /-- Measurement operator `η ↦ (u ↦ M_η u)`. -/
  M : E →L[𝕜] U →L[𝕜] F
  /-- Incident field. -/
  u₀ : U

namespace VolterraSystem

variable {𝕜 E U F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup U] [NormedSpace 𝕜 U]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  (S : VolterraSystem 𝕜 E U F)

/-- Total field `u(η) = (I - G η)⁻¹ u₀` (Neumann/Volterra resolvent applied to `u₀`). -/
noncomputable def totalField (η : E) : U := Ring.inverse (1 - S.G η) S.u₀

/-- Forward map `Φ(η) = M(η) u(η)`. -/
noncomputable def forwardMap (η : E) : F := S.M η (S.totalField η)

/-- First Volterra (Born) kernel `B₁(η) = M(η) u₀`. -/
def firstBorn (η : E) : F := S.M η S.u₀

/-- Second Volterra kernel, bilinear: `B₂(η₁, η₂) = M(η₁) G(η₂) u₀`. -/
def secondBorn (η₁ η₂ : E) : F := S.M η₁ (S.G η₂ S.u₀)

/-- Exact third-order remainder `R₃(η) = M(η) (G η)² u(η)`. -/
noncomputable def thirdRemainder (η : E) : F := S.M η (S.G η (S.G η (S.totalField η)))

theorem norm_G_apply_lt {η : E} (hη : ‖S.G‖ * ‖η‖ < 1) : ‖S.G η‖ < 1 :=
  (S.G.le_opNorm η).trans_lt hη

/-- Lippmann–Schwinger equation `u = u₀ + G(η) u` for `‖G‖ ‖η‖ < 1`. -/
theorem totalField_eq [CompleteSpace U] {η : E} (hη : ‖S.G‖ * ‖η‖ < 1) :
    S.totalField η = S.u₀ + S.G η (S.totalField η) := by
  have h := inverse_one_sub_eq_one_add_mul (S.norm_G_apply_lt hη)
  unfold totalField
  conv_lhs => rw [h]
  rfl

/-- Uniqueness: any solution of `v = u₀ + G(η) v` is the total field. -/
theorem totalField_unique [CompleteSpace U] {η : E} (hη : ‖S.G‖ * ‖η‖ < 1) {v : U}
    (hv : v = S.u₀ + S.G η v) : S.totalField η = v := by
  have hu : IsUnit (1 - S.G η) := IsUnit.one_sub_of_norm_lt_one (S.norm_G_apply_lt hη)
  have h0 : (1 - S.G η) v = S.u₀ := by
    rw [sub_apply, one_apply_eq_self]
    nth_rewrite 1 [hv]
    abel
  rw [totalField, ← h0, ← mul_apply_eq_comp, Ring.inverse_mul_cancel _ hu,
    one_apply_eq_self]

/-- A-priori bound `‖u(η)‖ ≤ ‖u₀‖ / (1 - ‖G‖ ‖η‖)`. -/
theorem norm_totalField_le [CompleteSpace U] {η : E} (hη : ‖S.G‖ * ‖η‖ < 1) :
    ‖S.totalField η‖ ≤ ‖S.u₀‖ / (1 - ‖S.G‖ * ‖η‖) := by
  rw [le_div_iff₀ (by linarith)]
  have h := S.totalField_eq hη
  have h1 : ‖S.totalField η‖ ≤ ‖S.u₀‖ + ‖S.G‖ * ‖η‖ * ‖S.totalField η‖ := by
    calc ‖S.totalField η‖ = ‖S.u₀ + S.G η (S.totalField η)‖ := by rw [← h]
      _ ≤ ‖S.u₀‖ + ‖S.G η (S.totalField η)‖ := norm_add_le _ _
      _ ≤ ‖S.u₀‖ + ‖S.G‖ * ‖η‖ * ‖S.totalField η‖ := by
          gcongr; exact S.G.le_opNorm₂ η _
  nlinarith

/-- **Exact second-order Volterra expansion** `Φ(η) = B₁(η) + B₂(η, η) + R₃(η)`. -/
theorem forwardMap_eq_second_order [CompleteSpace U] {η : E} (hη : ‖S.G‖ * ‖η‖ < 1) :
    S.forwardMap η = S.firstBorn η + S.secondBorn η η + S.thirdRemainder η := by
  have h := S.totalField_eq hη
  have h2 : S.totalField η = S.u₀ + S.G η S.u₀ + S.G η (S.G η (S.totalField η)) := by
    conv_lhs => rw [h, h]
    rw [map_add, add_assoc]
  rw [forwardMap, h2, map_add, map_add]
  rfl

/-- **Third-order remainder bound** `‖R₃(η)‖ ≤ ‖M‖ ‖G‖² ‖u₀‖ ‖η‖³ / (1 - ‖G‖ ‖η‖)`. -/
theorem norm_thirdRemainder_le [CompleteSpace U] {η : E} (hη : ‖S.G‖ * ‖η‖ < 1) :
    ‖S.thirdRemainder η‖ ≤
      ‖S.M‖ * ‖S.G‖ ^ 2 * ‖S.u₀‖ * ‖η‖ ^ 3 / (1 - ‖S.G‖ * ‖η‖) := by
  have hu := S.norm_totalField_le hη
  have hq : 0 < 1 - ‖S.G‖ * ‖η‖ := by linarith
  calc ‖S.thirdRemainder η‖
      ≤ ‖S.M‖ * ‖η‖ * (‖S.G‖ * ‖η‖ * (‖S.G‖ * ‖η‖ * ‖S.totalField η‖)) := by
        refine (S.M.le_opNorm₂ _ _).trans ?_
        gcongr
        refine (S.G.le_opNorm₂ _ _).trans ?_
        gcongr
        exact S.G.le_opNorm₂ _ _
    _ ≤ ‖S.M‖ * ‖η‖ * (‖S.G‖ * ‖η‖ * (‖S.G‖ * ‖η‖ * (‖S.u₀‖ / (1 - ‖S.G‖ * ‖η‖)))) := by
        gcongr
    _ = ‖S.M‖ * ‖S.G‖ ^ 2 * ‖S.u₀‖ * ‖η‖ ^ 3 / (1 - ‖S.G‖ * ‖η‖) := by
        field_simp

/-- First-Born error, for comparison: `‖Φ(η) - B₁(η)‖ ≤ ‖M‖ ‖G‖ ‖u₀‖ ‖η‖² / (1 - ‖G‖ ‖η‖)`,
only second order. -/
theorem norm_forwardMap_sub_firstBorn_le [CompleteSpace U] {η : E}
    (hη : ‖S.G‖ * ‖η‖ < 1) :
    ‖S.forwardMap η - S.firstBorn η‖ ≤
      ‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ * ‖η‖ ^ 2 / (1 - ‖S.G‖ * ‖η‖) := by
  have hu := S.norm_totalField_le hη
  have hq : 0 < 1 - ‖S.G‖ * ‖η‖ := by linarith
  have he : S.forwardMap η - S.firstBorn η = S.M η (S.G η (S.totalField η)) := by
    rw [forwardMap, firstBorn, ← map_sub]
    conv_lhs => rw [S.totalField_eq hη]
    rw [add_sub_cancel_left]
  rw [he]
  calc ‖S.M η (S.G η (S.totalField η))‖
      ≤ ‖S.M‖ * ‖η‖ * (‖S.G‖ * ‖η‖ * ‖S.totalField η‖) := by
        refine (S.M.le_opNorm₂ _ _).trans ?_
        gcongr
        exact S.G.le_opNorm₂ _ _
    _ ≤ ‖S.M‖ * ‖η‖ * (‖S.G‖ * ‖η‖ * (‖S.u₀‖ / (1 - ‖S.G‖ * ‖η‖))) := by gcongr
    _ = ‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ * ‖η‖ ^ 2 / (1 - ‖S.G‖ * ‖η‖) := by field_simp

/-- Norm bound on the bilinear second Volterra kernel. -/
theorem norm_secondBorn_le (η₁ η₂ : E) :
    ‖S.secondBorn η₁ η₂‖ ≤ ‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ * ‖η₁‖ * ‖η₂‖ := by
  calc ‖S.secondBorn η₁ η₂‖ ≤ ‖S.M‖ * ‖η₁‖ * (‖S.G‖ * ‖η₂‖ * ‖S.u₀‖) := by
        refine (S.M.le_opNorm₂ _ _).trans ?_
        gcongr
        exact S.G.le_opNorm₂ _ _
    _ = ‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ * ‖η₁‖ * ‖η₂‖ := by ring

theorem secondBorn_add_left (a b c : E) :
    S.secondBorn (a + b) c = S.secondBorn a c + S.secondBorn b c := by
  simp [secondBorn]

theorem secondBorn_add_right (a b c : E) :
    S.secondBorn a (b + c) = S.secondBorn a b + S.secondBorn a c := by
  simp [secondBorn]

theorem secondBorn_smul_left (r : 𝕜) (a b : E) :
    S.secondBorn (r • a) b = r • S.secondBorn a b := by
  simp [secondBorn]

theorem secondBorn_smul_right (r : 𝕜) (a b : E) :
    S.secondBorn a (r • b) = r • S.secondBorn a b := by
  simp [secondBorn]

/-- **Polarization:** the symmetrised mixed second-order term is determined by three diagonal
(single-contrast) second-order data. -/
theorem secondBorn_polarization (a b : E) :
    S.secondBorn a b + S.secondBorn b a =
      S.secondBorn (a + b) (a + b) - S.secondBorn a a - S.secondBorn b b := by
  rw [secondBorn_add_left, secondBorn_add_right, secondBorn_add_right]
  abel

theorem firstBorn_smul (r : 𝕜) (η : E) : S.firstBorn (r • η) = r • S.firstBorn η := by
  simp [firstBorn]

theorem secondBorn_smul_diag (r : 𝕜) (η : E) :
    S.secondBorn (r • η) (r • η) = r ^ 2 • S.secondBorn η η := by
  rw [secondBorn_smul_left, secondBorn_smul_right, smul_smul, sq]

/-! ### Section 3: Amplitude scaling and Richardson isolation of `B₁`, `B₂` -/

/-- Expansion at amplitude `r`: `Φ(r η) = r B₁ η + r² B₂(η, η) + R₃(r η)`. -/
theorem forwardMap_smul_eq [CompleteSpace U] (r : 𝕜) {η : E}
    (hη : ‖S.G‖ * ‖r • η‖ < 1) :
    S.forwardMap (r • η) =
      r • S.firstBorn η + r ^ 2 • S.secondBorn η η + S.thirdRemainder (r • η) := by
  rw [S.forwardMap_eq_second_order hη, firstBorn_smul, secondBorn_smul_diag]

/-- Remainder at amplitude `r`, with any denominator margin `c ≥ ‖r‖ ‖G‖ ‖η‖`, `c < 1`. -/
theorem norm_thirdRemainder_smul_le [CompleteSpace U] (r : 𝕜) (η : E) {c : ℝ}
    (hc : ‖r‖ * (‖S.G‖ * ‖η‖) ≤ c) (hc1 : c < 1) :
    ‖S.thirdRemainder (r • η)‖ ≤
      ‖S.M‖ * ‖S.G‖ ^ 2 * ‖S.u₀‖ * ‖η‖ ^ 3 * ‖r‖ ^ 3 / (1 - c) := by
  have hn : ‖r • η‖ = ‖r‖ * ‖η‖ := norm_smul r η
  have hlt : ‖S.G‖ * ‖r • η‖ < 1 := by rw [hn]; nlinarith
  have h := S.norm_thirdRemainder_le hlt
  rw [hn] at h
  refine h.trans ?_
  have h1 : 0 < 1 - c := by linarith
  have h2 : 1 - c ≤ 1 - ‖S.G‖ * (‖r‖ * ‖η‖) := by nlinarith
  calc ‖S.M‖ * ‖S.G‖ ^ 2 * ‖S.u₀‖ * (‖r‖ * ‖η‖) ^ 3 / (1 - ‖S.G‖ * (‖r‖ * ‖η‖))
      ≤ ‖S.M‖ * ‖S.G‖ ^ 2 * ‖S.u₀‖ * (‖r‖ * ‖η‖) ^ 3 / (1 - c) := by
        gcongr
    _ = ‖S.M‖ * ‖S.G‖ ^ 2 * ‖S.u₀‖ * ‖η‖ ^ 3 * ‖r‖ ^ 3 / (1 - c) := by ring

end VolterraSystem

/-- Richardson combination isolating the first-order kernel from data `d₁ ≈ Φ(t η)`,
`d₂ ≈ Φ(2 t η)`: `(4 d₁ - d₂) / (2 t)`. -/
noncomputable def richardsonFirst {𝕜 F : Type*} [RCLike 𝕜] [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] (t : 𝕜) (d₁ d₂ : F) : F :=
  (2 * t)⁻¹ • ((4 : 𝕜) • d₁ - d₂)

/-- Richardson combination isolating the second-order kernel: `(d₂ - 2 d₁) / (2 t²)`. -/
noncomputable def richardsonSecond {𝕜 F : Type*} [RCLike 𝕜] [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] (t : 𝕜) (d₁ d₂ : F) : F :=
  (2 * t ^ 2)⁻¹ • (d₂ - (2 : 𝕜) • d₁)

namespace VolterraSystem

variable {𝕜 E U F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup U] [NormedSpace 𝕜 U]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  (S : VolterraSystem 𝕜 E U F)

theorem smul_bounds {t : 𝕜} {η : E} (h : 2 * ‖t‖ * (‖S.G‖ * ‖η‖) < 1) :
    ‖S.G‖ * ‖t • η‖ < 1 ∧ ‖S.G‖ * ‖(2 * t) • η‖ < 1 := by
  have h0 : 0 ≤ ‖t‖ * (‖S.G‖ * ‖η‖) := by positivity
  rw [norm_smul, norm_smul, norm_mul, RCLike.norm_ofNat]
  constructor <;> nlinarith

/-- **Exact first-order isolation:**
`(4 Φ(t η) - Φ(2 t η)) / (2 t) - B₁ η = (4 R₃(t η) - R₃(2 t η)) / (2 t)`. -/
theorem richardsonFirst_sub_eq [CompleteSpace U] {t : 𝕜} (ht : t ≠ 0) {η : E}
    (h : 2 * ‖t‖ * (‖S.G‖ * ‖η‖) < 1) :
    richardsonFirst t (S.forwardMap (t • η)) (S.forwardMap ((2 * t) • η)) - S.firstBorn η =
      (2 * t)⁻¹ • ((4 : 𝕜) • S.thirdRemainder (t • η) - S.thirdRemainder ((2 * t) • η)) := by
  obtain ⟨h1, h2⟩ := S.smul_bounds h
  rw [richardsonFirst, S.forwardMap_smul_eq t h1, S.forwardMap_smul_eq (2 * t) h2]
  have h2t : (2 * t : 𝕜) ≠ 0 := mul_ne_zero two_ne_zero ht
  have key : (4 : 𝕜) • (t • S.firstBorn η + t ^ 2 • S.secondBorn η η +
      S.thirdRemainder (t • η)) - ((2 * t) • S.firstBorn η +
      (2 * t) ^ 2 • S.secondBorn η η + S.thirdRemainder ((2 * t) • η)) =
      (2 * t) • S.firstBorn η + ((4 : 𝕜) • S.thirdRemainder (t • η) -
        S.thirdRemainder ((2 * t) • η)) := by
    module
  rw [key, smul_add, smul_smul, inv_mul_cancel₀ h2t, one_smul, add_sub_cancel_left]

/-- **Exact second-order isolation:**
`(Φ(2 t η) - 2 Φ(t η)) / (2 t²) - B₂(η, η) = (R₃(2 t η) - 2 R₃(t η)) / (2 t²)`. -/
theorem richardsonSecond_sub_eq [CompleteSpace U] {t : 𝕜} (ht : t ≠ 0) {η : E}
    (h : 2 * ‖t‖ * (‖S.G‖ * ‖η‖) < 1) :
    richardsonSecond t (S.forwardMap (t • η)) (S.forwardMap ((2 * t) • η)) -
        S.secondBorn η η =
      (2 * t ^ 2)⁻¹ • (S.thirdRemainder ((2 * t) • η) - (2 : 𝕜) • S.thirdRemainder (t • η)) := by
  obtain ⟨h1, h2⟩ := S.smul_bounds h
  rw [richardsonSecond, S.forwardMap_smul_eq t h1, S.forwardMap_smul_eq (2 * t) h2]
  have h2t : (2 * t ^ 2 : 𝕜) ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 ht)
  have key : ((2 * t) • S.firstBorn η + (2 * t) ^ 2 • S.secondBorn η η +
      S.thirdRemainder ((2 * t) • η)) - (2 : 𝕜) • (t • S.firstBorn η +
      t ^ 2 • S.secondBorn η η + S.thirdRemainder (t • η)) =
      (2 * t ^ 2) • S.secondBorn η η + (S.thirdRemainder ((2 * t) • η) -
        (2 : 𝕜) • S.thirdRemainder (t • η)) := by
    module
  rw [key, smul_add, smul_smul, inv_mul_cancel₀ h2t, one_smul, add_sub_cancel_left]

/-- Two remainder bounds at amplitudes `t` and `2 t`, with the common margin
`D = 1 - 2 ‖t‖ ‖G‖ ‖η‖`. -/
theorem norm_thirdRemainder_pair_le [CompleteSpace U] {t : 𝕜} {η : E}
    (h : 2 * ‖t‖ * (‖S.G‖ * ‖η‖) < 1) :
    ‖S.thirdRemainder (t • η)‖ ≤ ‖S.M‖ * ‖S.G‖ ^ 2 * ‖S.u₀‖ * ‖η‖ ^ 3 * ‖t‖ ^ 3 /
        (1 - 2 * ‖t‖ * (‖S.G‖ * ‖η‖)) ∧
      ‖S.thirdRemainder ((2 * t) • η)‖ ≤ 8 * (‖S.M‖ * ‖S.G‖ ^ 2 * ‖S.u₀‖ * ‖η‖ ^ 3 *
        ‖t‖ ^ 3 / (1 - 2 * ‖t‖ * (‖S.G‖ * ‖η‖))) := by
  have h0 : 0 ≤ ‖t‖ * (‖S.G‖ * ‖η‖) := by positivity
  constructor
  · exact S.norm_thirdRemainder_smul_le t η (by nlinarith) h
  · have h2 := S.norm_thirdRemainder_smul_le (2 * t) η
      (c := 2 * ‖t‖ * (‖S.G‖ * ‖η‖)) (by rw [norm_mul, RCLike.norm_ofNat]) h
    rw [norm_mul, RCLike.norm_ofNat] at h2
    refine h2.trans (le_of_eq ?_)
    ring

/-- **First-order isolation is `O(|t|²)`:**
`‖(4 Φ(t η) - Φ(2 t η)) / (2 t) - B₁ η‖ ≤ 6 C ‖t‖² / D`, `C = ‖M‖ ‖G‖² ‖u₀‖ ‖η‖³`. -/
theorem norm_richardsonFirst_sub_le [CompleteSpace U] {t : 𝕜} (ht : t ≠ 0) {η : E}
    (h : 2 * ‖t‖ * (‖S.G‖ * ‖η‖) < 1) :
    ‖richardsonFirst t (S.forwardMap (t • η)) (S.forwardMap ((2 * t) • η)) -
        S.firstBorn η‖ ≤
      6 * (‖S.M‖ * ‖S.G‖ ^ 2 * ‖S.u₀‖ * ‖η‖ ^ 3) * ‖t‖ ^ 2 /
        (1 - 2 * ‖t‖ * (‖S.G‖ * ‖η‖)) := by
  obtain ⟨hr1, hr2⟩ := S.norm_thirdRemainder_pair_le h
  have htp : 0 < ‖t‖ := norm_pos_iff.mpr ht
  rw [S.richardsonFirst_sub_eq ht h, norm_smul, norm_inv, norm_mul, RCLike.norm_ofNat]
  set C := ‖S.M‖ * ‖S.G‖ ^ 2 * ‖S.u₀‖ * ‖η‖ ^ 3
  set D := 1 - 2 * ‖t‖ * (‖S.G‖ * ‖η‖)
  have hD : 0 < D := by simp only [D]; linarith
  have hsum : ‖(4 : 𝕜) • S.thirdRemainder (t • η) - S.thirdRemainder ((2 * t) • η)‖ ≤
      12 * (C * ‖t‖ ^ 3 / D) := by
    calc _ ≤ ‖(4 : 𝕜) • S.thirdRemainder (t • η)‖ + ‖S.thirdRemainder ((2 * t) • η)‖ :=
          norm_sub_le _ _
      _ = 4 * ‖S.thirdRemainder (t • η)‖ + ‖S.thirdRemainder ((2 * t) • η)‖ := by
          rw [norm_smul, RCLike.norm_ofNat]
      _ ≤ 4 * (C * ‖t‖ ^ 3 / D) + 8 * (C * ‖t‖ ^ 3 / D) := by gcongr
      _ = 12 * (C * ‖t‖ ^ 3 / D) := by ring
  calc (2 * ‖t‖)⁻¹ * ‖(4 : 𝕜) • S.thirdRemainder (t • η) - S.thirdRemainder ((2 * t) • η)‖
      ≤ (2 * ‖t‖)⁻¹ * (12 * (C * ‖t‖ ^ 3 / D)) := by gcongr
    _ = 6 * C * ‖t‖ ^ 2 / D := by field_simp; ring

/-- **Second-order isolation is `O(|t|)`:**
`‖(Φ(2 t η) - 2 Φ(t η)) / (2 t²) - B₂(η, η)‖ ≤ 5 C ‖t‖ / D`. -/
theorem norm_richardsonSecond_sub_le [CompleteSpace U] {t : 𝕜} (ht : t ≠ 0) {η : E}
    (h : 2 * ‖t‖ * (‖S.G‖ * ‖η‖) < 1) :
    ‖richardsonSecond t (S.forwardMap (t • η)) (S.forwardMap ((2 * t) • η)) -
        S.secondBorn η η‖ ≤
      5 * (‖S.M‖ * ‖S.G‖ ^ 2 * ‖S.u₀‖ * ‖η‖ ^ 3) * ‖t‖ /
        (1 - 2 * ‖t‖ * (‖S.G‖ * ‖η‖)) := by
  obtain ⟨hr1, hr2⟩ := S.norm_thirdRemainder_pair_le h
  have htp : 0 < ‖t‖ := norm_pos_iff.mpr ht
  rw [S.richardsonSecond_sub_eq ht h, norm_smul, norm_inv, norm_mul, RCLike.norm_ofNat,
    norm_pow]
  set C := ‖S.M‖ * ‖S.G‖ ^ 2 * ‖S.u₀‖ * ‖η‖ ^ 3
  set D := 1 - 2 * ‖t‖ * (‖S.G‖ * ‖η‖)
  have hD : 0 < D := by simp only [D]; linarith
  have hsum : ‖S.thirdRemainder ((2 * t) • η) - (2 : 𝕜) • S.thirdRemainder (t • η)‖ ≤
      10 * (C * ‖t‖ ^ 3 / D) := by
    calc _ ≤ ‖S.thirdRemainder ((2 * t) • η)‖ + ‖(2 : 𝕜) • S.thirdRemainder (t • η)‖ :=
          norm_sub_le _ _
      _ = ‖S.thirdRemainder ((2 * t) • η)‖ + 2 * ‖S.thirdRemainder (t • η)‖ := by
          rw [norm_smul, RCLike.norm_ofNat]
      _ ≤ 8 * (C * ‖t‖ ^ 3 / D) + 2 * (C * ‖t‖ ^ 3 / D) := by gcongr
      _ = 10 * (C * ‖t‖ ^ 3 / D) := by ring
  calc (2 * ‖t‖ ^ 2)⁻¹ *
        ‖S.thirdRemainder ((2 * t) • η) - (2 : 𝕜) • S.thirdRemainder (t • η)‖
      ≤ (2 * ‖t‖ ^ 2)⁻¹ * (10 * (C * ‖t‖ ^ 3 / D)) := by gcongr
    _ = 5 * C * ‖t‖ / D := by field_simp; ring

/-- **Noisy first-order isolation:** with `‖d₁ - Φ(t η)‖ ≤ δ`, `‖d₂ - Φ(2 t η)‖ ≤ δ`, the
error is at most `6 C ‖t‖² / D + 5 δ / (2 ‖t‖)`. -/
theorem norm_noisyRichardsonFirst_sub_le [CompleteSpace U] {t : 𝕜} (ht : t ≠ 0) {η : E}
    (h : 2 * ‖t‖ * (‖S.G‖ * ‖η‖) < 1) {d₁ d₂ : F} {δ : ℝ}
    (hd₁ : ‖d₁ - S.forwardMap (t • η)‖ ≤ δ) (hd₂ : ‖d₂ - S.forwardMap ((2 * t) • η)‖ ≤ δ) :
    ‖richardsonFirst t d₁ d₂ - S.firstBorn η‖ ≤
      6 * (‖S.M‖ * ‖S.G‖ ^ 2 * ‖S.u₀‖ * ‖η‖ ^ 3) * ‖t‖ ^ 2 /
        (1 - 2 * ‖t‖ * (‖S.G‖ * ‖η‖)) + 5 * δ / (2 * ‖t‖) := by
  have htp : 0 < ‖t‖ := norm_pos_iff.mpr ht
  have hlin : richardsonFirst t d₁ d₂ - S.firstBorn η =
      (richardsonFirst t (S.forwardMap (t • η)) (S.forwardMap ((2 * t) • η)) -
        S.firstBorn η) + (2 * t)⁻¹ • ((4 : 𝕜) • (d₁ - S.forwardMap (t • η)) -
          (d₂ - S.forwardMap ((2 * t) • η))) := by
    simp only [richardsonFirst]
    module
  rw [hlin]
  refine (norm_add_le _ _).trans (add_le_add (S.norm_richardsonFirst_sub_le ht h) ?_)
  rw [norm_smul, norm_inv, norm_mul, RCLike.norm_ofNat]
  have hn : ‖(4 : 𝕜) • (d₁ - S.forwardMap (t • η)) - (d₂ - S.forwardMap ((2 * t) • η))‖ ≤
      5 * δ := by
    calc _ ≤ ‖(4 : 𝕜) • (d₁ - S.forwardMap (t • η))‖ + ‖d₂ - S.forwardMap ((2 * t) • η)‖ :=
          norm_sub_le _ _
      _ = 4 * ‖d₁ - S.forwardMap (t • η)‖ + ‖d₂ - S.forwardMap ((2 * t) • η)‖ := by
          rw [norm_smul, RCLike.norm_ofNat]
      _ ≤ 4 * δ + δ := by gcongr
      _ = 5 * δ := by ring
  calc (2 * ‖t‖)⁻¹ * _ ≤ (2 * ‖t‖)⁻¹ * (5 * δ) := by gcongr
    _ = 5 * δ / (2 * ‖t‖) := by ring

/-- **Noisy second-order isolation:** error at most `5 C ‖t‖ / D + 3 δ / (2 ‖t‖²)`. -/
theorem norm_noisyRichardsonSecond_sub_le [CompleteSpace U] {t : 𝕜} (ht : t ≠ 0) {η : E}
    (h : 2 * ‖t‖ * (‖S.G‖ * ‖η‖) < 1) {d₁ d₂ : F} {δ : ℝ}
    (hd₁ : ‖d₁ - S.forwardMap (t • η)‖ ≤ δ) (hd₂ : ‖d₂ - S.forwardMap ((2 * t) • η)‖ ≤ δ) :
    ‖richardsonSecond t d₁ d₂ - S.secondBorn η η‖ ≤
      5 * (‖S.M‖ * ‖S.G‖ ^ 2 * ‖S.u₀‖ * ‖η‖ ^ 3) * ‖t‖ /
        (1 - 2 * ‖t‖ * (‖S.G‖ * ‖η‖)) + 3 * δ / (2 * ‖t‖ ^ 2) := by
  have hlin : richardsonSecond t d₁ d₂ - S.secondBorn η η =
      (richardsonSecond t (S.forwardMap (t • η)) (S.forwardMap ((2 * t) • η)) -
        S.secondBorn η η) + (2 * t ^ 2)⁻¹ • ((d₂ - S.forwardMap ((2 * t) • η)) -
          (2 : 𝕜) • (d₁ - S.forwardMap (t • η))) := by
    simp only [richardsonSecond]
    module
  rw [hlin]
  refine (norm_add_le _ _).trans (add_le_add (S.norm_richardsonSecond_sub_le ht h) ?_)
  rw [norm_smul, norm_inv, norm_mul, RCLike.norm_ofNat, norm_pow]
  have hn : ‖(d₂ - S.forwardMap ((2 * t) • η)) - (2 : 𝕜) • (d₁ - S.forwardMap (t • η))‖ ≤
      3 * δ := by
    calc _ ≤ ‖d₂ - S.forwardMap ((2 * t) • η)‖ + ‖(2 : 𝕜) • (d₁ - S.forwardMap (t • η))‖ :=
          norm_sub_le _ _
      _ = ‖d₂ - S.forwardMap ((2 * t) • η)‖ + 2 * ‖d₁ - S.forwardMap (t • η)‖ := by
          rw [norm_smul, RCLike.norm_ofNat]
      _ ≤ δ + 2 * δ := by gcongr
      _ = 3 * δ := by ring
  calc (2 * ‖t‖ ^ 2)⁻¹ * _ ≤ (2 * ‖t‖ ^ 2)⁻¹ * (3 * δ) := by gcongr
    _ = 3 * δ / (2 * ‖t‖ ^ 2) := by ring

end VolterraSystem

/-! ### Section 4: Scalar witness — both orders are sharp -/

/-- Scalar system `G(η) u = g η u`, `M(η) u = η u`, `u₀ = 1`, so `Φ(η) = η / (1 - g η)`. -/
noncomputable def scalarWitness (g : ℂ) : VolterraSystem ℂ ℂ ℂ ℂ where
  G := g • ContinuousLinearMap.mul ℂ ℂ
  M := ContinuousLinearMap.mul ℂ ℂ
  u₀ := 1

theorem scalarWitness_norm_G_le (g : ℂ) : ‖(scalarWitness g).G‖ ≤ ‖g‖ := by
  calc ‖g • ContinuousLinearMap.mul ℂ ℂ‖ ≤ ‖g‖ * ‖ContinuousLinearMap.mul ℂ ℂ‖ :=
        ContinuousLinearMap.opNorm_smul_le g _
    _ ≤ ‖g‖ * 1 := by gcongr; exact ContinuousLinearMap.opNorm_mul_le ℂ ℂ
    _ = ‖g‖ := mul_one _

theorem scalarWitness_hyp {g η : ℂ} (h : ‖g‖ * ‖η‖ < 1) :
    ‖(scalarWitness g).G‖ * ‖η‖ < 1 :=
  lt_of_le_of_lt (by gcongr; exact scalarWitness_norm_G_le g) h

theorem one_sub_mul_ne_zero {g η : ℂ} (h : ‖g‖ * ‖η‖ < 1) : 1 - g * η ≠ 0 := by
  intro h0
  have : g * η = 1 := by linear_combination -h0
  have h1 : ‖g * η‖ = 1 := by rw [this, norm_one]
  rw [norm_mul] at h1
  linarith

/-- The scalar total field is `1 / (1 - g η)`. -/
theorem scalarWitness_totalField {g η : ℂ} (h : ‖g‖ * ‖η‖ < 1) :
    (scalarWitness g).totalField η = (1 - g * η)⁻¹ := by
  have hne := one_sub_mul_ne_zero h
  refine (scalarWitness g).totalField_unique (scalarWitness_hyp h) ?_
  simp only [scalarWitness, smul_apply, ContinuousLinearMap.mul_apply',
    smul_eq_mul]
  field_simp
  ring

/-- Scalar forward map `Φ(η) = η / (1 - g η)`. -/
theorem scalarWitness_forwardMap {g η : ℂ} (h : ‖g‖ * ‖η‖ < 1) :
    (scalarWitness g).forwardMap η = η / (1 - g * η) := by
  rw [VolterraSystem.forwardMap, scalarWitness_totalField h]
  simp [scalarWitness, div_eq_mul_inv]

theorem scalarWitness_firstBorn (g η : ℂ) : (scalarWitness g).firstBorn η = η := by
  simp [VolterraSystem.firstBorn, scalarWitness]

theorem scalarWitness_secondBorn (g η : ℂ) :
    (scalarWitness g).secondBorn η η = g * η ^ 2 := by
  simp [VolterraSystem.secondBorn, scalarWitness]
  ring

/-- Exact scalar third-order remainder `R₃(η) = g² η³ / (1 - g η)`. -/
theorem scalarWitness_thirdRemainder {g η : ℂ} (h : ‖g‖ * ‖η‖ < 1) :
    (scalarWitness g).thirdRemainder η = g ^ 2 * η ^ 3 / (1 - g * η) := by
  rw [VolterraSystem.thirdRemainder, scalarWitness_totalField h]
  simp [scalarWitness, div_eq_mul_inv]
  ring

/-- Exact scalar first-Born error `Φ(η) - B₁(η) = g η² / (1 - g η)`. -/
theorem scalarWitness_firstBorn_error {g η : ℂ} (h : ‖g‖ * ‖η‖ < 1) :
    (scalarWitness g).forwardMap η - (scalarWitness g).firstBorn η =
      g * η ^ 2 / (1 - g * η) := by
  have hne := one_sub_mul_ne_zero h
  rw [scalarWitness_forwardMap h, scalarWitness_firstBorn]
  calc η / (1 - g * η) - η = (η - η * (1 - g * η)) / (1 - g * η) := by
        rw [sub_div, mul_div_cancel_right₀ _ hne]
    _ = g * η ^ 2 / (1 - g * η) := by congr 1; ring

theorem norm_one_sub_mul_le (g η : ℂ) : ‖1 - g * η‖ ≤ 1 + ‖g‖ * ‖η‖ := by
  calc ‖1 - g * η‖ ≤ ‖(1 : ℂ)‖ + ‖g * η‖ := norm_sub_le _ _
    _ = 1 + ‖g‖ * ‖η‖ := by rw [norm_one, norm_mul]

/-- **Cubic order is sharp:** `‖R₃(η)‖ ≥ ‖g‖² ‖η‖³ / (1 + ‖g‖ ‖η‖)`, so no bound
`O(‖η‖⁴)` holds whenever `g ≠ 0`. -/
theorem scalarWitness_thirdRemainder_lower {g η : ℂ} (h : ‖g‖ * ‖η‖ < 1) :
    ‖g‖ ^ 2 * ‖η‖ ^ 3 / (1 + ‖g‖ * ‖η‖) ≤ ‖(scalarWitness g).thirdRemainder η‖ := by
  have hne := one_sub_mul_ne_zero h
  rw [scalarWitness_thirdRemainder h, norm_div, norm_mul, norm_pow, norm_pow]
  exact div_le_div_of_nonneg_left (by positivity) (norm_pos_iff.mpr hne)
    (norm_one_sub_mul_le g η)

/-- **First Born is only second order:** `‖Φ(η) - B₁(η)‖ ≥ ‖g‖ ‖η‖² / (1 + ‖g‖ ‖η‖)`. -/
theorem scalarWitness_firstBorn_error_lower {g η : ℂ} (h : ‖g‖ * ‖η‖ < 1) :
    ‖g‖ * ‖η‖ ^ 2 / (1 + ‖g‖ * ‖η‖) ≤
      ‖(scalarWitness g).forwardMap η - (scalarWitness g).firstBorn η‖ := by
  have hne := one_sub_mul_ne_zero h
  rw [scalarWitness_firstBorn_error h, norm_div, norm_mul, norm_pow]
  exact div_le_div_of_nonneg_left (by positivity) (norm_pos_iff.mpr hne)
    (norm_one_sub_mul_le g η)

/-! ### Section 5: `N`-point Foldy–Lax system in `ℝᵈ` (concrete `G`) -/

section FoldyLax

variable {N : ℕ}

/-- Interaction kernel `v ↦ K v` as a continuous linear map on `Fin N → ℂ`. -/
noncomputable def kernelCLM (K : Matrix (Fin N) (Fin N) ℂ) : (Fin N → ℂ) →L[ℂ] (Fin N → ℂ) :=
  LinearMap.toContinuousLinearMap (Matrix.mulVecLin K)

/-- Receiver functional `v ↦ ∑ j, a j v j` (e.g. `a j = exp(-i k θ·x_j)` for a far field). -/
noncomputable def receiverCLM (a : Fin N → ℂ) : (Fin N → ℂ) →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap (∑ j, a j • LinearMap.proj (R := ℂ) (φ := fun _ => ℂ) j)

/-- Foldy–Lax system of `N` point scatterers with contrasts `η j`: the exciting field solves
`u = u₀ + K (η u)` (pointwise product), the datum is `∑ j a j η j u j`. -/
noncomputable def foldyLax (K : Matrix (Fin N) (Fin N) ℂ) (a u₀ : Fin N → ℂ) :
    VolterraSystem ℂ (Fin N → ℂ) (Fin N → ℂ) ℂ where
  G := (ContinuousLinearMap.compL ℂ (Fin N → ℂ) (Fin N → ℂ) (Fin N → ℂ) (kernelCLM K)).comp
    (ContinuousLinearMap.mul ℂ (Fin N → ℂ))
  M := (ContinuousLinearMap.compL ℂ (Fin N → ℂ) (Fin N → ℂ) ℂ (receiverCLM a)).comp
    (ContinuousLinearMap.mul ℂ (Fin N → ℂ))
  u₀ := u₀

theorem foldyLax_G_apply (K : Matrix (Fin N) (Fin N) ℂ) (a u₀ η u : Fin N → ℂ) :
    (foldyLax K a u₀).G η u = K.mulVec (η * u) := rfl

theorem foldyLax_M_apply (K : Matrix (Fin N) (Fin N) ℂ) (a u₀ η u : Fin N → ℂ) :
    (foldyLax K a u₀).M η u = ∑ j, a j * (η j * u j) := by
  simp [foldyLax, receiverCLM]

/-- Single-scattering term `B₁(η) = ∑ j a j η j u₀ j`. -/
theorem foldyLax_firstBorn (K : Matrix (Fin N) (Fin N) ℂ) (a u₀ η : Fin N → ℂ) :
    (foldyLax K a u₀).firstBorn η = ∑ j, a j * (η j * u₀ j) :=
  foldyLax_M_apply K a u₀ η u₀

/-- **Double-scattering term** `B₂(η, η) = ∑ j a j η j ∑ k K j k η k u₀ k`. -/
theorem foldyLax_secondBorn (K : Matrix (Fin N) (Fin N) ℂ) (a u₀ η : Fin N → ℂ) :
    (foldyLax K a u₀).secondBorn η η =
      ∑ j, a j * (η j * ∑ k, K j k * (η k * u₀ k)) := by
  simp only [VolterraSystem.secondBorn, foldyLax_M_apply, foldyLax_G_apply, Matrix.mulVec,
    dotProduct, Pi.mul_apply]
  rfl

/-- Foldy–Lax instance of the third-order bound. -/
theorem foldyLax_norm_thirdRemainder_le (K : Matrix (Fin N) (Fin N) ℂ) (a u₀ η : Fin N → ℂ)
    (hη : ‖(foldyLax K a u₀).G‖ * ‖η‖ < 1) :
    (foldyLax K a u₀).forwardMap η = (foldyLax K a u₀).firstBorn η +
        (foldyLax K a u₀).secondBorn η η + (foldyLax K a u₀).thirdRemainder η ∧
      ‖(foldyLax K a u₀).thirdRemainder η‖ ≤ ‖(foldyLax K a u₀).M‖ *
        ‖(foldyLax K a u₀).G‖ ^ 2 * ‖u₀‖ * ‖η‖ ^ 3 / (1 - ‖(foldyLax K a u₀).G‖ * ‖η‖) :=
  ⟨(foldyLax K a u₀).forwardMap_eq_second_order hη,
    (foldyLax K a u₀).norm_thirdRemainder_le hη⟩

variable {d : ℕ}

/-- Green interaction matrix of `N` distinct points `x j ∈ ℝᵈ` for a radial kernel `φ`
(no self-interaction). -/
noncomputable def greenMatrix (x : Fin N → EuclideanSpace ℝ (Fin d)) (φ : ℝ → ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  fun j k => if j = k then 0 else φ (dist (x j) (x k))

/-- Reciprocity: a radial Green matrix is symmetric. -/
theorem greenMatrix_transpose (x : Fin N → EuclideanSpace ℝ (Fin d)) (φ : ℝ → ℂ) :
    (greenMatrix x φ).transpose = greenMatrix x φ := by
  ext j k
  simp only [Matrix.transpose_apply, greenMatrix, dist_comm (x k) (x j), eq_comm]

/-- Double scattering between distinct scatterers in `ℝᵈ`:
`B₂(η, η) = ∑ j a j η j ∑_{k ≠ j} φ(|x j - x k|) η k u₀ k`. -/
theorem foldyLax_green_secondBorn (x : Fin N → EuclideanSpace ℝ (Fin d)) (φ : ℝ → ℂ)
    (a u₀ η : Fin N → ℂ) :
    (foldyLax (greenMatrix x φ) a u₀).secondBorn η η =
      ∑ j, a j * (η j * ∑ k ∈ univ.erase j, φ (dist (x j) (x k)) * (η k * u₀ k)) := by
  rw [foldyLax_secondBorn]
  refine sum_congr rfl fun j _ => ?_
  congr 2
  rw [← sum_erase_add _ _ (mem_univ j)]
  simp only [greenMatrix, ↓reduceIte, zero_mul, add_zero]
  refine sum_congr rfl fun k hk => ?_
  simp [Ne.symm (ne_of_mem_erase hk)]

/-- Outgoing Helmholtz Green function in `ℝ³`: `exp(i k r) / (4 π r)`. -/
noncomputable def helmholtzGreen3 (k r : ℝ) : ℂ :=
  Complex.exp (((k * r : ℝ) : ℂ) * Complex.I) / ((4 * Real.pi * r : ℝ) : ℂ)

/-- `|exp(i k r) / (4 π r)| = 1 / (4 π r)` for `r > 0`. -/
theorem norm_helmholtzGreen3 (k : ℝ) {r : ℝ} (hr : 0 < r) :
    ‖helmholtzGreen3 k r‖ = 1 / (4 * Real.pi * r) := by
  rw [helmholtzGreen3, norm_div, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]

end FoldyLax

end MathlibExt.Analysis.Scattering.VolterraSecondOrderMultipleScatteringND
