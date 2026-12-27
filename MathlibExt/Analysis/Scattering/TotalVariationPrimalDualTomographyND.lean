/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Total-Variation Primal–Dual (Chambolle–Pock) Tomography in `d` Dimensions (Track V, rung V1)

Finite-dimensional primal–dual reconstruction for TV-regularised transmission tomography:
minimise `λ TV(u) + ½‖A u - f‖²` over nonnegative images `u` on the grid `{0, …, n-1}^d`, with
`A` an arbitrary projection (ray-sum) matrix, by the Chambolle–Pock first-order primal–dual
algorithm (θ = 1) on the saddle function `𝓛(u, y) = ⟪K u, y⟫ + G u - F* y`, `K = [∇; A]`.

## Main results

1. **Generic Chambolle–Pock theory** (any real inner product spaces `X`, `Y`; `K` linear with an
   adjoint `Kt` and `‖K u‖ ≤ L ‖u‖`; `G`, `F*` finite-valued convex on closed-under-mixing convex
   sets `CX`, `CY` — this covers indicator constraints):
   - `IsProxOn.variational`: a prox point satisfies `G p ≤ G z + ⟪z - p, p - v⟫ / τ`.
   - `cp_step`: one CP step decreases the Lyapunov energy `cpEnergy` by the partial gap.
   - `cp_sum_gap_le`: `∑_{n<N} [𝓛(xⁿ⁺¹, y) - 𝓛(x, yⁿ⁺¹)] ≤ ‖x - x⁰‖²/(2τ) + ‖y - y⁰‖²/(2σ)`.
   - `cp_ergodic_gap_le`: **ergodic `O(1/N)` partial primal–dual gap** (CP 2011, Thm 1(b)) for
     `σ τ L² ≤ 1`: `𝓛(X̄_N, y) - 𝓛(x, Ȳ_N) ≤ (‖x - x⁰‖²/(2τ) + ‖y - y⁰‖²/(2σ)) / N`.
   - `cp_ergodic_gap_le_of_dist`: the same bound uniformly on bounded sets (restricted gap).
   - `cp_iterates_bounded`: **bounded iterates** at a saddle point (CP 2011, Thm 1(a)):
     `‖x̂ - x^N‖²/(2τ) + (1 - στL²)‖ŷ - y^N‖²/(2σ) ≤ ‖x̂ - x⁰‖²/(2τ) + ‖ŷ - y⁰‖²/(2σ)`.
2. **TV–tomography instance** (every `d`, `n`, `m`):
   - `gradMat`: forward-difference gradient (Neumann), `sum_grad_sq_le`: `‖∇u‖² ≤ 4d‖u‖²`;
     `norm_tvK_le`: `‖K u‖ ≤ √(4d + ‖A‖_F²) ‖u‖`; `tvK_adj`: `Kt = Kᵀ` is the adjoint.
   - closed-form proxes: `tvDualProx_isProx` (clip to `[-λ, λ]` + data-block shrink
     `(v - σ f)/(1 + σ)`), `tvPrimalProx_isProx` (projection onto `u ≥ 0`);
     `tvCP_isCPIter`: the explicit iteration `tvCPState` is a CP sequence.
   - `tv_lag_le_primal`, `tv_lag_dualCert`: weak duality and an explicit dual certificate
     attaining `P(u) = λ TV(u) + ½‖Au - f‖²`.
   - `tv_cp_ergodic_gap_le`, `tv_cp_primal_le`: ergodic gap and **primal suboptimality**
     `P(Ū_N) - P(u) ≤ (‖u - u₀‖²/(2τ) + ‖dualCert Ū_N - y₀‖²/(2σ)) / N` for every `u ≥ 0`,
     under `σ τ (4d + ‖A‖_F²) ≤ 1` (`tv_step_admissible`: such steps exist).
   - `tvValue_stepImage`: piecewise-constant witness — the TV of a two-phase phantom is the jump
     `|b - a|` times the interface pixel count; `tvValue_const`: constants have TV `0`.

## Scope

TV is the anisotropic (`ℓ¹` over edges) discrete TV. `G`, `F*` are finite-valued convex
functions on convex sets (not extended-real lsc functions); existence of a prox point for a general
lsc `G` is not proved (the TV instance has explicit proxes). Strong duality enters only as the
`IsSaddle` hypothesis of `cp_iterates_bounded`. Not attacked: isotropic TV, accelerated
(`O(1/N²)`) variants, convergence of the iterates themselves, a priori bounds on the dual
certificate in `tv_cp_primal_le`.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Analysis.Scattering.TotalVariationPrimalDualTomographyND

open scoped InnerProductSpace RealInnerProductSpace

section Generic

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- `p` minimizes `G z + ‖z - v‖² / (2τ)` over `C`. -/
def IsProxOn (C : Set X) (τ : ℝ) (G : X → ℝ) (v p : X) : Prop :=
  p ∈ C ∧ ∀ z ∈ C, G p + ‖p - v‖ ^ 2 / (2 * τ) ≤ G z + ‖z - v‖ ^ 2 / (2 * τ)

theorem le_of_forall_le_add_mul {a b c : ℝ} (hc : 0 ≤ c)
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 → a ≤ b + t * c) : a ≤ b := by
  by_contra hab'
  have hab : b < a := not_le.mp hab'
  set t := min 1 ((a - b) / (c + 1)) with ht
  have h1 : 0 < (a - b) / (c + 1) := div_pos (by linarith) (by linarith)
  have ht0 : 0 < t := lt_min one_pos h1
  have ht1 : t ≤ 1 := min_le_left _ _
  have ht2 : t ≤ (a - b) / (c + 1) := min_le_right _ _
  have h3 : t * (c + 1) ≤ a - b := by rwa [le_div_iff₀ (by linarith)] at ht2
  have := h t ht0 ht1
  nlinarith

/-- Variational inequality of a prox point. -/
theorem IsProxOn.variational {C : Set X} {τ : ℝ} {G : X → ℝ} {v p : X}
    (hC : Convex ℝ C) (hG : ConvexOn ℝ C G) (hτ : 0 < τ) (h : IsProxOn C τ G v p)
    {z : X} (hz : z ∈ C) : G p ≤ G z + ⟪z - p, p - v⟫ / τ := by
  apply le_of_forall_le_add_mul (c := ‖z - p‖ ^ 2 / (2 * τ)) (by positivity)
  intro t ht0 ht1
  have hzt : p + t • (z - p) ∈ C := hC.add_smul_sub_mem h.1 hz ⟨ht0.le, ht1⟩
  have hmin := h.2 _ hzt
  have hconv : G (p + t • (z - p)) ≤ (1 - t) * G p + t * G z := by
    have := hG.2 h.1 hz (by linarith : (0:ℝ) ≤ 1 - t) ht0.le (by ring)
    have e : (1 - t) • p + t • z = p + t • (z - p) := by
      rw [smul_sub, sub_smul, one_smul]; abel
    rw [e] at this
    simpa [smul_eq_mul] using this
  have hn : ‖p + t • (z - p) - v‖ ^ 2
      = ‖p - v‖ ^ 2 + 2 * t * ⟪z - p, p - v⟫ + t ^ 2 * ‖z - p‖ ^ 2 := by
    have e : p + t • (z - p) - v = (p - v) + t • (z - p) := by abel
    rw [e, norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      real_inner_comm]
    ring
  rw [hn] at hmin
  have key : t * G p ≤ t * (G z + ⟪z - p, p - v⟫ / τ + t * (‖z - p‖ ^ 2 / (2 * τ))) := by
    have e1 : (2 * t * ⟪z - p, p - v⟫ + t ^ 2 * ‖z - p‖ ^ 2) / (2 * τ)
        = t * (⟪z - p, p - v⟫ / τ + t * (‖z - p‖ ^ 2 / (2 * τ))) := by
      field_simp
    have e2 : (‖p - v‖ ^ 2 + 2 * t * ⟪z - p, p - v⟫ + t ^ 2 * ‖z - p‖ ^ 2) / (2 * τ)
        = ‖p - v‖ ^ 2 / (2 * τ) + (2 * t * ⟪z - p, p - v⟫ + t ^ 2 * ‖z - p‖ ^ 2) / (2 * τ) := by
      ring
    rw [e2, e1] at hmin
    nlinarith
  have := le_of_mul_le_mul_left key ht0
  linarith

/-- Polarization: `2⟪a - b, b - c⟫ = ‖a - c‖² - ‖a - b‖² - ‖b - c‖²`. -/
theorem two_inner_sub_sub (a b c : X) :
    2 * ⟪a - b, b - c⟫ = ‖a - c‖ ^ 2 - ‖a - b‖ ^ 2 - ‖b - c‖ ^ 2 := by
  have e : a - c = (a - b) + (b - c) := by abel
  rw [e, norm_add_sq_real]; ring

/-- Young-type bound `L a b ≤ a² / (2τ) + τ L² b² / 2`. -/
theorem mul_mul_le_young' {L a b τ : ℝ} (hτ : 0 < τ) :
    L * a * b ≤ a ^ 2 / (2 * τ) + τ * L ^ 2 * b ^ 2 / 2 := by
  have : 0 ≤ (a - τ * L * b) ^ 2 / (2 * τ) := by positivity
  have e : (a - τ * L * b) ^ 2 / (2 * τ)
      = a ^ 2 / (2 * τ) + τ * L ^ 2 * b ^ 2 / 2 - L * a * b := by
    field_simp; ring
  linarith

/-- Young-type bound `L a b ≤ a² / (2τ) + b² / (2σ)` under `σ τ L² ≤ 1`. -/
theorem mul_mul_le_young {L a b σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ)
    (hstep : σ * τ * L ^ 2 ≤ 1) :
    L * a * b ≤ a ^ 2 / (2 * τ) + b ^ 2 / (2 * σ) := by
  have h1 := mul_mul_le_young' (L := L) (a := a) (b := b) hτ
  have h2 : τ * L ^ 2 * b ^ 2 / 2 ≤ b ^ 2 / (2 * σ) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have : 0 ≤ b ^ 2 := sq_nonneg b
    nlinarith
  linarith

section ChambollePock

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Over-relaxed primal point `x̄ⁿ = 2xⁿ - xⁿ⁻¹` (with `x̄⁰ = x⁰`, since `0 - 1 = 0` in `ℕ`). -/
def cpBar (x : ℕ → X) (n : ℕ) : X := x n + (x n - x (n - 1))

/-- The saddle function `𝓛(x, y) = ⟪K x, y⟫ + G x - F* y`. -/
def lag (K : X →ₗ[ℝ] Y) (G : X → ℝ) (Fs : Y → ℝ) (x : X) (y : Y) : ℝ :=
  ⟪K x, y⟫ + G x - Fs y

/-- Chambolle–Pock iterates (θ = 1): `yⁿ⁺¹ = prox_{σF*}(yⁿ + σ K x̄ⁿ)`,
`xⁿ⁺¹ = prox_{τG}(xⁿ - τ Kᵀ yⁿ⁺¹)`, the proxes taken on the convex sets `CY`, `CX`. -/
structure IsCPIter (CX : Set X) (CY : Set Y) (G : X → ℝ) (Fs : Y → ℝ) (K : X →ₗ[ℝ] Y)
    (Kt : Y →ₗ[ℝ] X) (τ σ : ℝ) (x : ℕ → X) (y : ℕ → Y) : Prop where
  dual : ∀ n, IsProxOn CY σ Fs (y n + σ • K (cpBar x n)) (y (n + 1))
  primal : ∀ n, IsProxOn CX τ G (x n - τ • Kt (y (n + 1))) (x (n + 1))

/-- The Lyapunov energy of the Chambolle–Pock proof at the reference point `(xx, yy)`. -/
noncomputable def cpEnergy (K : X →ₗ[ℝ] Y) (τ σ : ℝ) (x : ℕ → X) (y : ℕ → Y) (xx : X) (yy : Y)
    (n : ℕ) : ℝ :=
  ‖xx - x n‖ ^ 2 / (2 * τ) + ‖yy - y n‖ ^ 2 / (2 * σ) + ‖x n - x (n - 1)‖ ^ 2 / (2 * τ)
    + ⟪K (x n - x (n - 1)), y n - yy⟫

/-- Ergodic average `(1 / N) ∑_{n=1}^{N} xⁿ`. -/
noncomputable def ergAvg {E : Type*} [AddCommGroup E] [Module ℝ E] (x : ℕ → E) (N : ℕ) : E :=
  (N : ℝ)⁻¹ • ∑ n ∈ Finset.range N, x (n + 1)

variable {CX : Set X} {CY : Set Y} {G : X → ℝ} {Fs : Y → ℝ} {K : X →ₗ[ℝ] Y}
  {Kt : Y →ₗ[ℝ] X} {τ σ L : ℝ} {x : ℕ → X} {y : ℕ → Y}

theorem inner_map_le (hL : ∀ u, ‖K u‖ ≤ L * ‖u‖) (u : X) (w : Y) :
    ⟪K u, w⟫ ≤ L * ‖u‖ * ‖w‖ := by
  calc ⟪K u, w⟫ ≤ ‖K u‖ * ‖w‖ := real_inner_le_norm _ _
    _ ≤ L * ‖u‖ * ‖w‖ := mul_le_mul_of_nonneg_right (hL u) (norm_nonneg _)

/-- One Chambolle–Pock step decreases the energy by at least the step's partial gap. -/
theorem cp_step (hCX : Convex ℝ CX) (hCY : Convex ℝ CY) (hG : ConvexOn ℝ CX G)
    (hF : ConvexOn ℝ CY Fs) (hadj : ∀ u w, ⟪K u, w⟫ = ⟪u, Kt w⟫)
    (hL : ∀ u, ‖K u‖ ≤ L * ‖u‖) (hτ : 0 < τ) (hσ : 0 < σ) (hstep : σ * τ * L ^ 2 ≤ 1)
    (h : IsCPIter CX CY G Fs K Kt τ σ x y) {xx : X} {yy : Y} (hxx : xx ∈ CX) (hyy : yy ∈ CY)
    (n : ℕ) :
    lag K G Fs (x (n + 1)) yy - lag K G Fs xx (y (n + 1))
      ≤ cpEnergy K τ σ x y xx yy n - cpEnergy K τ σ x y xx yy (n + 1) := by
  have hd := (h.dual n).variational hCY hF hσ hyy
  have hp := (h.primal n).variational hCX hG hτ hxx
  have ed : ⟪yy - y (n + 1), y (n + 1) - (y n + σ • K (cpBar x n))⟫ / σ
      = (2 * ⟪yy - y (n + 1), y (n + 1) - y n⟫) / (2 * σ) - ⟪K (cpBar x n), yy - y (n + 1)⟫ := by
    rw [show y (n + 1) - (y n + σ • K (cpBar x n)) = (y (n + 1) - y n) - σ • K (cpBar x n) by
      abel, inner_sub_right, real_inner_smul_right, real_inner_comm (K (cpBar x n))]
    field_simp
  have ep : ⟪xx - x (n + 1), x (n + 1) - (x n - τ • Kt (y (n + 1)))⟫ / τ
      = (2 * ⟪xx - x (n + 1), x (n + 1) - x n⟫) / (2 * τ) + ⟪K (xx - x (n + 1)), y (n + 1)⟫ := by
    rw [show x (n + 1) - (x n - τ • Kt (y (n + 1))) = (x (n + 1) - x n) + τ • Kt (y (n + 1)) by
      abel, inner_add_right, real_inner_smul_right, hadj]
    field_simp
  rw [ed, two_inner_sub_sub] at hd
  rw [ep, two_inner_sub_sub] at hp
  have hc : ⟪K (x n - x (n - 1)), y (n + 1) - y n⟫
      ≤ ‖x n - x (n - 1)‖ ^ 2 / (2 * τ) + ‖y (n + 1) - y n‖ ^ 2 / (2 * σ) :=
    (inner_map_le hL _ _).trans (mul_mul_le_young hσ hτ hstep)
  unfold lag cpEnergy
  simp only [Nat.add_sub_cancel] at *
  unfold cpBar at hd
  simp only [map_add, map_sub, inner_add_left, inner_sub_left, inner_sub_right] at hd hp hc ⊢
  simp only [sub_div] at hd hp
  linarith

/-- Lower bound for the energy: `‖xx - xⁿ‖²/(2τ) + (1 - στL²)‖yy - yⁿ‖²/(2σ) ≤ Eₙ`. -/
theorem cpEnergy_ge (hL : ∀ u, ‖K u‖ ≤ L * ‖u‖) (hτ : 0 < τ) (hσ : 0 < σ) (xx : X) (yy : Y)
    (n : ℕ) :
    ‖xx - x n‖ ^ 2 / (2 * τ) + (1 - σ * τ * L ^ 2) * (‖yy - y n‖ ^ 2 / (2 * σ))
      ≤ cpEnergy K τ σ x y xx yy n := by
  unfold cpEnergy
  have h1 : -⟪K (x n - x (n - 1)), y n - yy⟫ ≤ L * ‖x n - x (n - 1)‖ * ‖yy - y n‖ := by
    rw [← inner_neg_right, neg_sub]; exact inner_map_le hL _ _
  have h2 := mul_mul_le_young' (L := L) (a := ‖x n - x (n - 1)‖) (b := ‖yy - y n‖) hτ
  have e : (1 - σ * τ * L ^ 2) * (‖yy - y n‖ ^ 2 / (2 * σ))
      = ‖yy - y n‖ ^ 2 / (2 * σ) - τ * L ^ 2 * ‖yy - y n‖ ^ 2 / 2 := by
    field_simp
  linarith

theorem cpEnergy_zero (xx : X) (yy : Y) :
    cpEnergy K τ σ x y xx yy 0 = ‖xx - x 0‖ ^ 2 / (2 * τ) + ‖yy - y 0‖ ^ 2 / (2 * σ) := by
  simp [cpEnergy]

/-- Telescoped Chambolle–Pock inequality: `∑_{n<N} gapₙ + E_N ≤ E_0`. -/
theorem cp_sum_gap_add_energy_le (hCX : Convex ℝ CX) (hCY : Convex ℝ CY)
    (hG : ConvexOn ℝ CX G) (hF : ConvexOn ℝ CY Fs) (hadj : ∀ u w, ⟪K u, w⟫ = ⟪u, Kt w⟫)
    (hL : ∀ u, ‖K u‖ ≤ L * ‖u‖) (hτ : 0 < τ) (hσ : 0 < σ) (hstep : σ * τ * L ^ 2 ≤ 1)
    (h : IsCPIter CX CY G Fs K Kt τ σ x y) {xx : X} {yy : Y} (hxx : xx ∈ CX) (hyy : yy ∈ CY)
    (N : ℕ) :
    ∑ n ∈ Finset.range N, (lag K G Fs (x (n + 1)) yy - lag K G Fs xx (y (n + 1)))
      + cpEnergy K τ σ x y xx yy N
      ≤ ‖xx - x 0‖ ^ 2 / (2 * τ) + ‖yy - y 0‖ ^ 2 / (2 * σ) := by
  induction N with
  | zero => simp [cpEnergy_zero]
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have := cp_step hCX hCY hG hF hadj hL hτ hσ hstep h hxx hyy N
    linarith

/-- Summed partial gaps are bounded by the initial distance (CP 2011, Thm 1 proof). -/
theorem cp_sum_gap_le (hCX : Convex ℝ CX) (hCY : Convex ℝ CY)
    (hG : ConvexOn ℝ CX G) (hF : ConvexOn ℝ CY Fs) (hadj : ∀ u w, ⟪K u, w⟫ = ⟪u, Kt w⟫)
    (hL : ∀ u, ‖K u‖ ≤ L * ‖u‖) (hτ : 0 < τ) (hσ : 0 < σ) (hstep : σ * τ * L ^ 2 ≤ 1)
    (h : IsCPIter CX CY G Fs K Kt τ σ x y) {xx : X} {yy : Y} (hxx : xx ∈ CX) (hyy : yy ∈ CY)
    (N : ℕ) :
    ∑ n ∈ Finset.range N, (lag K G Fs (x (n + 1)) yy - lag K G Fs xx (y (n + 1)))
      ≤ ‖xx - x 0‖ ^ 2 / (2 * τ) + ‖yy - y 0‖ ^ 2 / (2 * σ) := by
  have h1 := cp_sum_gap_add_energy_le hCX hCY hG hF hadj hL hτ hσ hstep h hxx hyy N
  have h2 := cpEnergy_ge (x := x) (y := y) hL hτ hσ xx yy N
  have h3 : 0 ≤ ‖xx - x N‖ ^ 2 / (2 * τ) + (1 - σ * τ * L ^ 2) * (‖yy - y N‖ ^ 2 / (2 * σ)) := by
    have : 0 ≤ 1 - σ * τ * L ^ 2 := by linarith
    positivity
  linarith

theorem ergAvg_mem {E : Type*} [AddCommGroup E] [Module ℝ E] {C : Set E} (hC : Convex ℝ C)
    {x : ℕ → E} (hx : ∀ n, x (n + 1) ∈ C) {N : ℕ} (hN : 1 ≤ N) : ergAvg x N ∈ C := by
  unfold ergAvg
  rw [Finset.smul_sum]
  refine hC.sum_mem (fun _ _ => by positivity) ?_ (fun n _ => hx n)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  field_simp

/-- Jensen for the ergodic average. -/
theorem ConvexOn.le_ergAvg {E : Type*} [AddCommGroup E] [Module ℝ E] {C : Set E}
    {f : E → ℝ} (hf : ConvexOn ℝ C f) {x : ℕ → E} (hx : ∀ n, x (n + 1) ∈ C) {N : ℕ}
    (hN : 1 ≤ N) : f (ergAvg x N) ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, f (x (n + 1)) := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hw : ∑ _n ∈ Finset.range N, (N : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp
  have := hf.map_sum_le (t := Finset.range N) (w := fun _ => (N : ℝ)⁻¹) (p := fun n => x (n + 1))
    (fun _ _ => by positivity) hw (fun n _ => hx n)
  unfold ergAvg
  rw [Finset.smul_sum, Finset.mul_sum]
  simpa [smul_eq_mul] using this

/-- **Chambolle–Pock ergodic `O(1/N)` partial primal-dual gap** (CP 2011, Thm 1(b)), for
finite-valued convex `G`, `F*` on convex sets, `σ τ L² ≤ 1` with `‖K u‖ ≤ L ‖u‖`. -/
theorem cp_ergodic_gap_le (hCX : Convex ℝ CX) (hCY : Convex ℝ CY)
    (hG : ConvexOn ℝ CX G) (hF : ConvexOn ℝ CY Fs) (hadj : ∀ u w, ⟪K u, w⟫ = ⟪u, Kt w⟫)
    (hL : ∀ u, ‖K u‖ ≤ L * ‖u‖) (hτ : 0 < τ) (hσ : 0 < σ) (hstep : σ * τ * L ^ 2 ≤ 1)
    (h : IsCPIter CX CY G Fs K Kt τ σ x y) {xx : X} {yy : Y} (hxx : xx ∈ CX) (hyy : yy ∈ CY)
    {N : ℕ} (hN : 1 ≤ N) :
    lag K G Fs (ergAvg x N) yy - lag K G Fs xx (ergAvg y N)
      ≤ (‖xx - x 0‖ ^ 2 / (2 * τ) + ‖yy - y 0‖ ^ 2 / (2 * σ)) / N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hsum := cp_sum_gap_le hCX hCY hG hF hadj hL hτ hσ hstep h hxx hyy N
  have hGx := ConvexOn.le_ergAvg hG (fun n => (h.primal n).1) hN
  have hFy := ConvexOn.le_ergAvg hF (fun n => (h.dual n).1) hN
  have hKx : ⟪K (ergAvg x N), yy⟫ = (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, ⟪K (x (n + 1)), yy⟫ := by
    simp [ergAvg, map_sum, sum_inner, real_inner_smul_left]
  have hKy : ⟪K xx, ergAvg y N⟫ = (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, ⟪K xx, y (n + 1)⟫ := by
    simp [ergAvg, inner_sum, real_inner_smul_right]
  have key : lag K G Fs (ergAvg x N) yy - lag K G Fs xx (ergAvg y N)
      ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N,
          (lag K G Fs (x (n + 1)) yy - lag K G Fs xx (y (n + 1))) := by
    unfold lag
    rw [hKx, hKy]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_sub, mul_add]
    have e1 : (N : ℝ)⁻¹ * (N * Fs yy) = Fs yy := by field_simp
    have e2 : (N : ℝ)⁻¹ * (N * G xx) = G xx := by field_simp
    linarith
  calc _ ≤ _ := key
    _ ≤ (N : ℝ)⁻¹ * (‖xx - x 0‖ ^ 2 / (2 * τ) + ‖yy - y 0‖ ^ 2 / (2 * σ)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by rw [inv_mul_eq_div]

/-- A saddle point of `𝓛` on `CX × CY`. -/
def IsSaddle (CX : Set X) (CY : Set Y) (K : X →ₗ[ℝ] Y) (G : X → ℝ) (Fs : Y → ℝ) (xs : X)
    (ys : Y) : Prop :=
  xs ∈ CX ∧ ys ∈ CY ∧ ∀ u ∈ CX, ∀ w ∈ CY, lag K G Fs xs w ≤ lag K G Fs u ys

/-- **Bounded iterates** (CP 2011, Thm 1(a)): with a saddle point and `σ τ L² < 1`,
`‖x̂ - x^N‖²/(2τ) + (1 - στL²)‖ŷ - y^N‖²/(2σ) ≤ ‖x̂ - x⁰‖²/(2τ) + ‖ŷ - y⁰‖²/(2σ)`. -/
theorem cp_iterates_bounded (hCX : Convex ℝ CX) (hCY : Convex ℝ CY)
    (hG : ConvexOn ℝ CX G) (hF : ConvexOn ℝ CY Fs) (hadj : ∀ u w, ⟪K u, w⟫ = ⟪u, Kt w⟫)
    (hL : ∀ u, ‖K u‖ ≤ L * ‖u‖) (hτ : 0 < τ) (hσ : 0 < σ) (hstep : σ * τ * L ^ 2 ≤ 1)
    (h : IsCPIter CX CY G Fs K Kt τ σ x y) {xs : X} {ys : Y}
    (hs : IsSaddle CX CY K G Fs xs ys) (N : ℕ) :
    ‖xs - x N‖ ^ 2 / (2 * τ) + (1 - σ * τ * L ^ 2) * (‖ys - y N‖ ^ 2 / (2 * σ))
      ≤ ‖xs - x 0‖ ^ 2 / (2 * τ) + ‖ys - y 0‖ ^ 2 / (2 * σ) := by
  have h1 := cp_sum_gap_add_energy_le hCX hCY hG hF hadj hL hτ hσ hstep h hs.1 hs.2.1 N
  have h2 := cpEnergy_ge (x := x) (y := y) hL hτ hσ xs ys N
  have h3 : 0 ≤ ∑ n ∈ Finset.range N,
      (lag K G Fs (x (n + 1)) ys - lag K G Fs xs (y (n + 1))) :=
    Finset.sum_nonneg fun n _ =>
      sub_nonneg.mpr (hs.2.2 _ (h.primal n).1 _ (h.dual n).1)
  linarith

/-- Partial gap on bounded sets: `sup_{‖x-x⁰‖≤R₁, ‖y-y⁰‖≤R₂} ≤ (R₁²/(2τ) + R₂²/(2σ))/N`. -/
theorem cp_ergodic_gap_le_of_dist (hCX : Convex ℝ CX) (hCY : Convex ℝ CY)
    (hG : ConvexOn ℝ CX G) (hF : ConvexOn ℝ CY Fs) (hadj : ∀ u w, ⟪K u, w⟫ = ⟪u, Kt w⟫)
    (hL : ∀ u, ‖K u‖ ≤ L * ‖u‖) (hτ : 0 < τ) (hσ : 0 < σ) (hstep : σ * τ * L ^ 2 ≤ 1)
    (h : IsCPIter CX CY G Fs K Kt τ σ x y) {R₁ R₂ : ℝ} {N : ℕ} (hN : 1 ≤ N)
    {xx : X} {yy : Y} (hxx : xx ∈ CX) (hyy : yy ∈ CY) (hx : ‖xx - x 0‖ ≤ R₁)
    (hy : ‖yy - y 0‖ ≤ R₂) :
    lag K G Fs (ergAvg x N) yy - lag K G Fs xx (ergAvg y N)
      ≤ (R₁ ^ 2 / (2 * τ) + R₂ ^ 2 / (2 * σ)) / N := by
  refine (cp_ergodic_gap_le hCX hCY hG hF hadj hL hτ hσ hstep h hxx hyy hN).trans ?_
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  gcongr

end ChambollePock

end Generic

section TV

open scoped Matrix

variable {d n m : ℕ}

/-- Pixel grid `{0, …, n-1}^d`. -/
abbrev Grid (d n : ℕ) := Fin d → Fin n

/-- Grid edges `(k, i)`: the forward difference at pixel `i` in direction `k`. -/
abbrev Edge (d n : ℕ) := Fin d × Grid d n

/-- Forward neighbour of `i` in direction `k` (stays at `i` on the far face). -/
def gridShift (i : Grid d n) (k : Fin d) : Grid d n :=
  Function.update i k (if h : (i k).val + 1 < n then ⟨(i k).val + 1, h⟩ else i k)

/-- Discrete forward-difference gradient on the `d`-dimensional grid (Neumann boundary). -/
def gradMat (d n : ℕ) : Matrix (Edge d n) (Grid d n) ℝ := fun e j =>
  if (e.2 e.1).val + 1 < n then
    (if j = gridShift e.2 e.1 then 1 else 0) - (if j = e.2 then 1 else 0)
  else 0

theorem gradMat_mulVec (u : Grid d n → ℝ) (e : Edge d n) :
    (gradMat d n *ᵥ u) e
      = if (e.2 e.1).val + 1 < n then u (gridShift e.2 e.1) - u e.2 else 0 := by
  by_cases h : (e.2 e.1).val + 1 < n
  · simp [gradMat, h, Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib]
  · simp [gradMat, h, Matrix.mulVec, dotProduct]

theorem sum_shift_sq_le (u : Grid d n → ℝ) (k : Fin d) :
    ∑ i, (if (i k).val + 1 < n then u (gridShift i k) ^ 2 else 0) ≤ ∑ j, u j ^ 2 := by
  rw [← Finset.sum_filter]
  have hinj : Set.InjOn (fun i : Grid d n => gridShift i k)
      ↑(Finset.univ.filter fun i : Grid d n => (i k).val + 1 < n) := by
    intro i hi i' hi' h
    have hi0 : (i k).val + 1 < n := by simpa using hi
    have hi1 : (i' k).val + 1 < n := by simpa using hi'
    funext j
    have hj := congrFun h j
    by_cases hjk : j = k
    · subst hjk
      simp only [gridShift, Function.update_self, hi0, hi1, dite_true] at hj
      exact Fin.ext (by have := congrArg Fin.val hj; simpa using this)
    · simpa [gridShift, Function.update_of_ne hjk] using hj
  rw [← Finset.sum_image (f := fun j => u j ^ 2) hinj]
  exact Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _

/-- `‖∇u‖² ≤ 4d ‖u‖²` for the forward-difference gradient. -/
theorem sum_grad_sq_le (u : Grid d n → ℝ) :
    ∑ e, (gradMat d n *ᵥ u) e ^ 2 ≤ 4 * d * ∑ j, u j ^ 2 := by
  rw [Fintype.sum_prod_type]
  have hk : ∀ k : Fin d, ∑ i : Grid d n, (gradMat d n *ᵥ u) (k, i) ^ 2 ≤ 4 * ∑ j, u j ^ 2 := by
    intro k
    have hpt : ∀ i : Grid d n, (gradMat d n *ᵥ u) (k, i) ^ 2
        ≤ 2 * (if (i k).val + 1 < n then u (gridShift i k) ^ 2 else 0) + 2 * u i ^ 2 := by
      intro i
      rw [gradMat_mulVec]
      split_ifs
      · nlinarith [sq_nonneg (u (gridShift i k) + u i)]
      · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add]
        positivity
    calc ∑ i, (gradMat d n *ᵥ u) (k, i) ^ 2
        ≤ ∑ i : Grid d n, (2 * (if (i k).val + 1 < n then u (gridShift i k) ^ 2 else 0)
            + 2 * u i ^ 2) := Finset.sum_le_sum fun i _ => hpt i
      _ = 2 * ∑ i : Grid d n, (if (i k).val + 1 < n then u (gridShift i k) ^ 2 else 0)
            + 2 * ∑ i, u i ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ 4 * ∑ j, u j ^ 2 := by linarith [sum_shift_sq_le u k]
  calc ∑ k : Fin d, ∑ i : Grid d n, (gradMat d n *ᵥ u) (k, i) ^ 2
      ≤ ∑ _k : Fin d, 4 * ∑ j, u j ^ 2 := Finset.sum_le_sum fun k _ => hk k
    _ = 4 * d * ∑ j, u j ^ 2 := by simp [Finset.sum_const]; ring

/-- Squared Frobenius norm of the projection (tomography) matrix. -/
def frobSq (A : Matrix (Fin m) (Grid d n) ℝ) : ℝ := ∑ j, ∑ i, A j i ^ 2

theorem sum_mulVec_sq_le (A : Matrix (Fin m) (Grid d n) ℝ) (u : Grid d n → ℝ) :
    ∑ j, (A *ᵥ u) j ^ 2 ≤ frobSq A * ∑ i, u i ^ 2 := by
  unfold frobSq
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ => Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-- Stacked TV–tomography operator `K = [∇; A]`. -/
def tvMat (A : Matrix (Fin m) (Grid d n) ℝ) : Matrix (Edge d n ⊕ Fin m) (Grid d n) ℝ :=
  Matrix.fromRows (gradMat d n) A

/-- `K` as a linear map of Euclidean spaces. -/
noncomputable def tvK (A : Matrix (Fin m) (Grid d n) ℝ) :
    EuclideanSpace ℝ (Grid d n) →ₗ[ℝ] EuclideanSpace ℝ (Edge d n ⊕ Fin m) :=
  Matrix.toEuclideanLin (tvMat A)

/-- `Kᵀ = [-div, Aᵀ]` as a linear map. -/
noncomputable def tvKt (A : Matrix (Fin m) (Grid d n) ℝ) :
    EuclideanSpace ℝ (Edge d n ⊕ Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Grid d n) :=
  Matrix.toEuclideanLin (tvMat A)ᵀ

theorem tvK_adj (A : Matrix (Fin m) (Grid d n) ℝ) (u : EuclideanSpace ℝ (Grid d n))
    (w : EuclideanSpace ℝ (Edge d n ⊕ Fin m)) : ⟪tvK A u, w⟫ = ⟪u, tvKt A w⟫ := by
  have h := Matrix.toEuclideanLin_conjTranspose_eq_adjoint (𝕜 := ℝ) (tvMat A)
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  rw [tvKt, tvK, h, LinearMap.adjoint_inner_right]

theorem tvK_inl (A : Matrix (Fin m) (Grid d n) ℝ) (u : EuclideanSpace ℝ (Grid d n))
    (e : Edge d n) : tvK A u (Sum.inl e) = (gradMat d n *ᵥ u.ofLp) e := by
  simp [tvK, tvMat, Matrix.fromRows_mulVec]

theorem tvK_inr (A : Matrix (Fin m) (Grid d n) ℝ) (u : EuclideanSpace ℝ (Grid d n))
    (j : Fin m) : tvK A u (Sum.inr j) = (A *ᵥ u.ofLp) j := by
  simp [tvK, tvMat, Matrix.fromRows_mulVec]

/-- `‖K u‖² ≤ (4d + ‖A‖_F²) ‖u‖²`. -/
theorem norm_tvK_sq_le (A : Matrix (Fin m) (Grid d n) ℝ) (u : EuclideanSpace ℝ (Grid d n)) :
    ‖tvK A u‖ ^ 2 ≤ (4 * d + frobSq A) * ‖u‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]
  simp only [tvK_inl, tvK_inr]
  have h1 := sum_grad_sq_le (d := d) (n := n) u.ofLp
  have h2 := sum_mulVec_sq_le A u.ofLp
  rw [add_mul]
  exact add_le_add h1 h2

/-- The operator-norm bound `L = √(4d + ‖A‖_F²)`. -/
noncomputable def tvL (A : Matrix (Fin m) (Grid d n) ℝ) : ℝ := √(4 * d + frobSq A)

theorem frobSq_nonneg (A : Matrix (Fin m) (Grid d n) ℝ) : 0 ≤ frobSq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem tvL_sq (A : Matrix (Fin m) (Grid d n) ℝ) : tvL A ^ 2 = 4 * d + frobSq A :=
  Real.sq_sqrt (by have := frobSq_nonneg A; positivity)

theorem norm_tvK_le (A : Matrix (Fin m) (Grid d n) ℝ) (u : EuclideanSpace ℝ (Grid d n)) :
    ‖tvK A u‖ ≤ tvL A * ‖u‖ := by
  have h : ‖tvK A u‖ ^ 2 ≤ (tvL A * ‖u‖) ^ 2 := by
    rw [mul_pow, tvL_sq]; exact norm_tvK_sq_le A u
  have h0 : 0 ≤ tvL A * ‖u‖ := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) h0 two_ne_zero).mp h

/-- Nonnegativity constraint for the attenuation image. -/
def tvCX : Set (EuclideanSpace ℝ (Grid d n)) := {u | ∀ i, 0 ≤ u i}

/-- Dual feasible set: `|p_e| ≤ λ` on the gradient block, free on the data block. -/
def tvCY (lam : ℝ) : Set (EuclideanSpace ℝ (Edge d n ⊕ Fin m)) :=
  {y | ∀ e, |y (Sum.inl e)| ≤ lam}

/-- Conjugate of the data term `½‖· - f‖²` on the data block: `F*(q) = ⟪f, q⟫ + ½‖q‖²`. -/
noncomputable def tvFs (f : Fin m → ℝ) (y : EuclideanSpace ℝ (Edge d n ⊕ Fin m)) : ℝ :=
  ∑ j, (f j * y (Sum.inr j) + y (Sum.inr j) ^ 2 / 2)

/-- Anisotropic discrete total variation `∑_{k,i} |(∇_k u)_i|`. -/
noncomputable def tvValue (u : Grid d n → ℝ) : ℝ := ∑ e, |(gradMat d n *ᵥ u) e|

/-- TV-regularized least-squares tomography objective `λ TV(u) + ½‖A u - f‖²`. -/
noncomputable def tvPrimal (A : Matrix (Fin m) (Grid d n) ℝ) (f : Fin m → ℝ) (lam : ℝ)
    (u : EuclideanSpace ℝ (Grid d n)) : ℝ :=
  lam * tvValue u.ofLp + (∑ j, ((A *ᵥ u.ofLp) j - f j) ^ 2) / 2

/-- Explicit dual certificate `(λ sgn ∇u, A u - f)` at which `𝓛(u, ·)` attains `P(u)`. -/
noncomputable def dualCert (A : Matrix (Fin m) (Grid d n) ℝ) (f : Fin m → ℝ) (lam : ℝ)
    (u : EuclideanSpace ℝ (Grid d n)) : EuclideanSpace ℝ (Edge d n ⊕ Fin m) :=
  WithLp.toLp 2 (Sum.elim (fun e => if 0 ≤ (gradMat d n *ᵥ u.ofLp) e then lam else -lam)
    (fun j => (A *ᵥ u.ofLp) j - f j))

theorem tv_lag_expand (A : Matrix (Fin m) (Grid d n) ℝ) (f : Fin m → ℝ)
    (u : EuclideanSpace ℝ (Grid d n)) (y : EuclideanSpace ℝ (Edge d n ⊕ Fin m)) :
    lag (tvK A) (fun _ => 0) (tvFs f) u y
      = ∑ e, (gradMat d n *ᵥ u.ofLp) e * y (Sum.inl e)
        + ∑ j, ((A *ᵥ u.ofLp) j * y (Sum.inr j)
          - (f j * y (Sum.inr j) + y (Sum.inr j) ^ 2 / 2)) := by
  simp only [lag, tvFs, PiLp.inner_apply, Fintype.sum_sum_type, tvK_inl, tvK_inr,
    RCLike.inner_apply, conj_trivial, Finset.sum_sub_distrib]
  simp only [mul_comm (y.ofLp _)]
  ring

/-- Weak duality: `𝓛(u, y) ≤ P(u)` for every dual-feasible `y`. -/
theorem tv_lag_le_primal (A : Matrix (Fin m) (Grid d n) ℝ) (f : Fin m → ℝ) {lam : ℝ}
    (u : EuclideanSpace ℝ (Grid d n)) {y : EuclideanSpace ℝ (Edge d n ⊕ Fin m)}
    (hy : y ∈ tvCY lam) : lag (tvK A) (fun _ => 0) (tvFs f) u y ≤ tvPrimal A f lam u := by
  rw [tv_lag_expand, tvPrimal, tvValue, Finset.mul_sum, Finset.sum_div]
  apply add_le_add
  · refine Finset.sum_le_sum fun e _ => ?_
    have h1 := hy e
    have h2 : (gradMat d n *ᵥ u.ofLp) e * y (Sum.inl e)
        ≤ |(gradMat d n *ᵥ u.ofLp) e| * |y (Sum.inl e)| := by
      rw [← abs_mul]; exact le_abs_self _
    nlinarith [abs_nonneg ((gradMat d n *ᵥ u.ofLp) e)]
  · refine Finset.sum_le_sum fun j _ => ?_
    nlinarith [sq_nonneg ((A *ᵥ u.ofLp) j - f j - y (Sum.inr j))]

theorem dualCert_mem (A : Matrix (Fin m) (Grid d n) ℝ) (f : Fin m → ℝ) {lam : ℝ}
    (hlam : 0 ≤ lam) (u : EuclideanSpace ℝ (Grid d n)) : dualCert A f lam u ∈ tvCY lam := by
  intro e
  simp only [dualCert, PiLp.toLp_apply, Sum.elim_inl]
  split_ifs <;> simp [abs_of_nonneg hlam]

/-- The certificate attains the primal value: `𝓛(u, dualCert u) = P(u)`. -/
theorem tv_lag_dualCert (A : Matrix (Fin m) (Grid d n) ℝ) (f : Fin m → ℝ) (lam : ℝ)
    (u : EuclideanSpace ℝ (Grid d n)) :
    lag (tvK A) (fun _ => 0) (tvFs f) u (dualCert A f lam u) = tvPrimal A f lam u := by
  rw [tv_lag_expand, tvPrimal, tvValue, Finset.mul_sum, Finset.sum_div]
  congr 1
  · refine Finset.sum_congr rfl fun e _ => ?_
    simp only [dualCert, PiLp.toLp_apply, Sum.elim_inl]
    split_ifs with h
    · rw [abs_of_nonneg h]; ring
    · rw [abs_of_neg (not_le.mp h)]; ring
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp only [dualCert, PiLp.toLp_apply, Sum.elim_inr]
    ring

theorem clip_sub_sq_le {lam v z : ℝ} (hz : |z| ≤ lam) :
    (max (-lam) (min lam v) - v) ^ 2 ≤ (z - v) ^ 2 := by
  obtain ⟨hz1, hz2⟩ := abs_le.mp hz
  by_cases h1 : lam ≤ v
  · rw [min_eq_left h1, max_eq_right (by linarith)]
    nlinarith
  · rw [min_eq_right (by linarith)]
    by_cases h2 : v ≤ -lam
    · rw [max_eq_left h2]; nlinarith
    · rw [max_eq_right (by linarith)]; simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow]; positivity

theorem quad_prox_le {σ c v z : ℝ} (hσ : 0 < σ) :
    c * ((v - σ * c) / (1 + σ)) + ((v - σ * c) / (1 + σ)) ^ 2 / 2
        + ((v - σ * c) / (1 + σ) - v) ^ 2 / (2 * σ)
      ≤ c * z + z ^ 2 / 2 + (z - v) ^ 2 / (2 * σ) := by
  have key : c * z + z ^ 2 / 2 + (z - v) ^ 2 / (2 * σ)
      - (c * ((v - σ * c) / (1 + σ)) + ((v - σ * c) / (1 + σ)) ^ 2 / 2
        + ((v - σ * c) / (1 + σ) - v) ^ 2 / (2 * σ))
      = (1 + σ) * (z - (v - σ * c) / (1 + σ)) ^ 2 / (2 * σ) := by
    field_simp; ring
  have : 0 ≤ (1 + σ) * (z - (v - σ * c) / (1 + σ)) ^ 2 / (2 * σ) := by positivity
  linarith

theorem posPart_sub_sq_le {v z : ℝ} (hz : 0 ≤ z) : (max 0 v - v) ^ 2 ≤ (z - v) ^ 2 := by
  by_cases h : 0 ≤ v
  · rw [max_eq_right h]; simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow]; positivity
  · rw [max_eq_left (by linarith)]; nlinarith

/-- Closed-form dual prox: clip the gradient block to `[-λ, λ]`, shrink the data block. -/
noncomputable def tvDualProx (f : Fin m → ℝ) (lam σ : ℝ)
    (v : EuclideanSpace ℝ (Edge d n ⊕ Fin m)) : EuclideanSpace ℝ (Edge d n ⊕ Fin m) :=
  WithLp.toLp 2 (Sum.elim (fun e => max (-lam) (min lam (v (Sum.inl e))))
    (fun j => (v (Sum.inr j) - σ * f j) / (1 + σ)))

/-- Closed-form primal prox: projection onto the nonnegative orthant. -/
noncomputable def tvPrimalProx (v : EuclideanSpace ℝ (Grid d n)) : EuclideanSpace ℝ (Grid d n) :=
  WithLp.toLp 2 (fun i => max 0 (v i))

theorem tvDualProx_isProx (f : Fin m → ℝ) {lam σ : ℝ} (hlam : 0 ≤ lam) (hσ : 0 < σ)
    (v : EuclideanSpace ℝ (Edge d n ⊕ Fin m)) :
    IsProxOn (tvCY lam) σ (tvFs f) v (tvDualProx f lam σ v) := by
  refine ⟨fun e => ?_, fun z hz => ?_⟩
  · simp only [tvDualProx, PiLp.toLp_apply, Sum.elim_inl]
    rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  · rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type,
      Fintype.sum_sum_type]
    simp only [tvFs, tvDualProx, PiLp.sub_apply, PiLp.toLp_apply, Sum.elim_inl, Sum.elim_inr]
    have h1 : ∑ e, (max (-lam) (min lam (v (Sum.inl e))) - v (Sum.inl e)) ^ 2
        ≤ ∑ e, (z (Sum.inl e) - v (Sum.inl e)) ^ 2 :=
      Finset.sum_le_sum fun e _ => clip_sub_sq_le (hz e)
    have h2 := Finset.sum_le_sum (s := Finset.univ) fun j (_ : j ∈ Finset.univ) =>
      quad_prox_le (c := f j) (v := v (Sum.inr j)) (z := z (Sum.inr j)) hσ
    simp only [Finset.sum_add_distrib, ← Finset.sum_div] at h2
    have h3 := div_le_div_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 2 * σ)
    simp only [Finset.sum_add_distrib, ← Finset.sum_div]
    simp only [add_div] at h2 h3 ⊢
    linarith

theorem tvPrimalProx_isProx {τ : ℝ} (hτ : 0 < τ) (v : EuclideanSpace ℝ (Grid d n)) :
    IsProxOn tvCX τ (fun _ => 0) v (tvPrimalProx v) := by
  refine ⟨fun i => ?_, fun z hz => ?_⟩
  · simp [tvPrimalProx]
  · rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, zero_add, zero_add]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => ?_) (by positivity)
    simpa [tvPrimalProx] using posPart_sub_sq_le (v := v i) (hz i)

theorem tvCX_convex : Convex ℝ (tvCX (d := d) (n := n)) := by
  intro u hu w hw a b ha hb _ i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  nlinarith [hu i, hw i]

theorem tvCY_convex (lam : ℝ) : Convex ℝ (tvCY (d := d) (n := n) (m := m) lam) := by
  intro y hy z hz a b ha hb hab e
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  calc |a * y (Sum.inl e) + b * z (Sum.inl e)|
      ≤ |a * y (Sum.inl e)| + |b * z (Sum.inl e)| := abs_add_le _ _
    _ = a * |y (Sum.inl e)| + b * |z (Sum.inl e)| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * lam + b * lam := by gcongr; exacts [hy e, hz e]
    _ = lam := by rw [← add_mul, hab, one_mul]

theorem tvFs_convexOn (f : Fin m → ℝ) (lam : ℝ) :
    ConvexOn ℝ (tvCY (d := d) (n := n) lam) (tvFs f) := by
  refine ⟨tvCY_convex lam, fun y _ z _ a b ha hb hab => ?_⟩
  simp only [tvFs, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have hb' : b = 1 - a := by linarith
  subst hb'
  nlinarith [mul_nonneg ha hb, sq_nonneg (y (Sum.inr j) - z (Sum.inr j)),
    mul_nonneg (mul_nonneg ha hb) (sq_nonneg (y (Sum.inr j) - z (Sum.inr j)))]

/-- State `(uⁿ, uⁿ⁻¹, yⁿ)` of the Chambolle–Pock TV-tomography algorithm. -/
noncomputable def tvCPState (A : Matrix (Fin m) (Grid d n) ℝ) (f : Fin m → ℝ) (lam σ τ : ℝ)
    (u₀ : EuclideanSpace ℝ (Grid d n)) (y₀ : EuclideanSpace ℝ (Edge d n ⊕ Fin m)) :
    ℕ → EuclideanSpace ℝ (Grid d n) × EuclideanSpace ℝ (Grid d n)
      × EuclideanSpace ℝ (Edge d n ⊕ Fin m)
  | 0 => (u₀, u₀, y₀)
  | k + 1 =>
    let s := tvCPState A f lam σ τ u₀ y₀ k
    let y' := tvDualProx f lam σ (s.2.2 + σ • tvK A (s.1 + (s.1 - s.2.1)))
    (tvPrimalProx (s.1 - τ • tvKt A y'), s.1, y')

/-- Primal iterates `uⁿ`. -/
noncomputable def tvCPu (A : Matrix (Fin m) (Grid d n) ℝ) (f : Fin m → ℝ) (lam σ τ : ℝ)
    (u₀ : EuclideanSpace ℝ (Grid d n)) (y₀ : EuclideanSpace ℝ (Edge d n ⊕ Fin m)) (k : ℕ) :
    EuclideanSpace ℝ (Grid d n) := (tvCPState A f lam σ τ u₀ y₀ k).1

/-- Dual iterates `yⁿ`. -/
noncomputable def tvCPy (A : Matrix (Fin m) (Grid d n) ℝ) (f : Fin m → ℝ) (lam σ τ : ℝ)
    (u₀ : EuclideanSpace ℝ (Grid d n)) (y₀ : EuclideanSpace ℝ (Edge d n ⊕ Fin m)) (k : ℕ) :
    EuclideanSpace ℝ (Edge d n ⊕ Fin m) := (tvCPState A f lam σ τ u₀ y₀ k).2.2

theorem tvCPState_prev (A : Matrix (Fin m) (Grid d n) ℝ) (f : Fin m → ℝ) (lam σ τ : ℝ)
    (u₀ : EuclideanSpace ℝ (Grid d n)) (y₀ : EuclideanSpace ℝ (Edge d n ⊕ Fin m)) (k : ℕ) :
    (tvCPState A f lam σ τ u₀ y₀ k).2.1 = tvCPu A f lam σ τ u₀ y₀ (k - 1) := by
  cases k <;> rfl

/-- The closed-form TV-tomography iteration is a Chambolle–Pock sequence. -/
theorem tvCP_isCPIter (A : Matrix (Fin m) (Grid d n) ℝ) (f : Fin m → ℝ) {lam σ τ : ℝ}
    (hlam : 0 ≤ lam) (hσ : 0 < σ) (hτ : 0 < τ) (u₀ : EuclideanSpace ℝ (Grid d n))
    (y₀ : EuclideanSpace ℝ (Edge d n ⊕ Fin m)) :
    IsCPIter tvCX (tvCY lam) (fun _ => 0) (tvFs f) (tvK A) (tvKt A) τ σ
      (tvCPu A f lam σ τ u₀ y₀) (tvCPy A f lam σ τ u₀ y₀) :=
  ⟨fun k => by
    rw [cpBar, ← tvCPState_prev]
    exact tvDualProx_isProx f hlam hσ _, fun k => tvPrimalProx_isProx hτ _⟩

/-- Admissible steps exist: `σ = τ = 1 / (4d + ‖A‖_F² + 1)` gives `στ(4d + ‖A‖_F²) ≤ 1`. -/
theorem tv_step_admissible (A : Matrix (Fin m) (Grid d n) ℝ) :
    let s := 1 / (4 * d + frobSq A + 1)
    0 < s ∧ s * s * (4 * d + frobSq A) ≤ 1 := by
  intro s
  have hF := frobSq_nonneg A
  have hD : 0 < 4 * (d : ℝ) + frobSq A + 1 := by positivity
  refine ⟨by positivity, ?_⟩
  simp only [s]
  rw [div_mul_div_comm, one_mul, div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
  nlinarith

/-- **Ergodic `O(1/N)` gap for Chambolle–Pock TV tomography.** -/
theorem tv_cp_ergodic_gap_le (A : Matrix (Fin m) (Grid d n) ℝ) (f : Fin m → ℝ) {lam σ τ : ℝ}
    (hlam : 0 ≤ lam) (hσ : 0 < σ) (hτ : 0 < τ) (hstep : σ * τ * (4 * d + frobSq A) ≤ 1)
    (u₀ : EuclideanSpace ℝ (Grid d n)) (y₀ : EuclideanSpace ℝ (Edge d n ⊕ Fin m)) {N : ℕ}
    (hN : 1 ≤ N) {u : EuclideanSpace ℝ (Grid d n)} {y : EuclideanSpace ℝ (Edge d n ⊕ Fin m)}
    (hu : u ∈ tvCX) (hy : y ∈ tvCY lam) :
    lag (tvK A) (fun _ => 0) (tvFs f) (ergAvg (tvCPu A f lam σ τ u₀ y₀) N) y
        - lag (tvK A) (fun _ => 0) (tvFs f) u (ergAvg (tvCPy A f lam σ τ u₀ y₀) N)
      ≤ (‖u - u₀‖ ^ 2 / (2 * τ) + ‖y - y₀‖ ^ 2 / (2 * σ)) / N := by
  have hs : σ * τ * tvL A ^ 2 ≤ 1 := by rw [tvL_sq]; exact hstep
  exact cp_ergodic_gap_le tvCX_convex (tvCY_convex lam) (convexOn_const 0 tvCX_convex)
    (tvFs_convexOn f lam) (tvK_adj A) (norm_tvK_le A) hτ hσ hs
    (tvCP_isCPIter A f hlam hσ hτ u₀ y₀) hu hy hN

/-- **Primal suboptimality of the ergodic TV reconstruction**: for every nonnegative `u`,
`P(Ū_N) - P(u) ≤ (‖u - u₀‖²/(2τ) + ‖dualCert Ū_N - y₀‖²/(2σ)) / N`. -/
theorem tv_cp_primal_le (A : Matrix (Fin m) (Grid d n) ℝ) (f : Fin m → ℝ) {lam σ τ : ℝ}
    (hlam : 0 ≤ lam) (hσ : 0 < σ) (hτ : 0 < τ) (hstep : σ * τ * (4 * d + frobSq A) ≤ 1)
    (u₀ : EuclideanSpace ℝ (Grid d n)) (y₀ : EuclideanSpace ℝ (Edge d n ⊕ Fin m)) {N : ℕ}
    (hN : 1 ≤ N) {u : EuclideanSpace ℝ (Grid d n)} (hu : u ∈ tvCX) :
    tvPrimal A f lam (ergAvg (tvCPu A f lam σ τ u₀ y₀) N) - tvPrimal A f lam u
      ≤ (‖u - u₀‖ ^ 2 / (2 * τ)
          + ‖dualCert A f lam (ergAvg (tvCPu A f lam σ τ u₀ y₀) N) - y₀‖ ^ 2 / (2 * σ)) / N := by
  have g := tv_cp_ergodic_gap_le A f hlam hσ hτ hstep u₀ y₀ hN hu
    (dualCert_mem A f hlam (ergAvg (tvCPu A f lam σ τ u₀ y₀) N))
  rw [tv_lag_dualCert] at g
  have hY : ergAvg (tvCPy A f lam σ τ u₀ y₀) N ∈ tvCY lam :=
    ergAvg_mem (tvCY_convex lam) (fun k => ((tvCP_isCPIter A f hlam hσ hτ u₀ y₀).dual k).1) hN
  have := tv_lag_le_primal A f u hY
  linarith

/-- The ergodic reconstruction is nonnegative. -/
theorem tv_cp_ergAvg_mem (A : Matrix (Fin m) (Grid d n) ℝ) (f : Fin m → ℝ) {lam σ τ : ℝ}
    (hlam : 0 ≤ lam) (hσ : 0 < σ) (hτ : 0 < τ) (u₀ : EuclideanSpace ℝ (Grid d n))
    (y₀ : EuclideanSpace ℝ (Edge d n ⊕ Fin m)) {N : ℕ} (hN : 1 ≤ N) :
    ergAvg (tvCPu A f lam σ τ u₀ y₀) N ∈ tvCX :=
  ergAvg_mem tvCX_convex (fun k => ((tvCP_isCPIter A f hlam hσ hτ u₀ y₀).primal k).1) hN

/-- Two-phase piecewise-constant phantom: value `a` below the slab `x_{k₀} < c`, `b` above. -/
noncomputable def stepImage (k₀ : Fin d) (c : ℕ) (a b : ℝ) (i : Grid d n) : ℝ :=
  if (i k₀).val < c then a else b

theorem grad_stepImage (k₀ : Fin d) (c : ℕ) (a b : ℝ) (e : Edge d n) :
    (gradMat d n *ᵥ stepImage k₀ c a b) e
      = if e.1 = k₀ ∧ (e.2 k₀).val + 1 = c ∧ c < n then b - a else 0 := by
  obtain ⟨k, i⟩ := e
  rw [gradMat_mulVec]
  dsimp only
  by_cases hv : (i k).val + 1 < n
  · simp only [hv, ite_true]
    by_cases hk : k = k₀
    · subst hk
      simp only [stepImage, gridShift, Function.update_self, hv, dite_true, true_and]
      by_cases hc : (i k).val + 1 = c
      · have h1 : ¬ ((i k).val + 1 < c) := by omega
        have h2 : (i k).val < c := by omega
        have h3 : c < n := by omega
        simp [hc, h2, h3]
      · simp only [hc, false_and, ite_false]
        split_ifs <;> first | (exfalso; omega) | ring
    · have : gridShift i k k₀ = i k₀ := by
        simp [gridShift, Function.update_of_ne (Ne.symm hk)]
      simp [stepImage, this, hk]
  · simp only [hv, ite_false]
    by_cases hk : k = k₀
    · subst hk
      have : ¬ ((i k).val + 1 = c ∧ c < n) := by omega
      simp [this]
    · simp [hk]

/-- **Piecewise-constant witness**: the anisotropic TV of a two-phase phantom equals the jump
`|b - a|` times the number of interface pixels `{i | i_{k₀} + 1 = c}` (for `c < n`). -/
theorem tvValue_stepImage (k₀ : Fin d) {c : ℕ} (hc : c < n) (a b : ℝ) :
    tvValue (stepImage (n := n) k₀ c a b)
      = |b - a| * ((Finset.univ.filter fun i : Grid d n => (i k₀).val + 1 = c).card : ℝ) := by
  unfold tvValue
  simp only [grad_stepImage, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single k₀ (fun k _ hk => by simp [hk]) (by simp)]
  simp only [true_and, hc, and_true]
  rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

/-- A constant image has zero total variation. -/
theorem tvValue_const (c : ℝ) : tvValue (fun _ : Grid d n => c) = 0 := by
  unfold tvValue
  refine Finset.sum_eq_zero fun e _ => ?_
  rw [gradMat_mulVec]
  split_ifs <;> simp

end TV

end MathlibExt.Analysis.Scattering.TotalVariationPrimalDualTomographyND
