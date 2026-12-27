/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib

/-!
# Log stability for `−Δu + ⟨A(x)∇u,∇u⟩ + q(x)u² = 0` on a cube: frozen statement (rung R3)

Line "quadratic-gradient stability" (paper step `quadgrad-stab-3d/PAPER_STEP.md`, Theorem Q, which
passed an independent review on 2026-12-25). This file **fixes the statement**
`QuadGradStabThmQ : Prop`; it is **not proved here**. Later rungs (R1 forward problem, R2 Green
identity, R4–R7) must prove exactly this statement. Wording: the result is **possibly new, medium
confidence**; nothing here proves it.

## Scope, stated openly

* Domain: the cube `Q = (0,π)³`. Coefficients `A` (symmetric `3 × 3`, real) and `q` (real) are
  **`C²` with support in the interior cube `K = [a, π−a]³`** and `‖Δf‖_{L²} ≤ M` for every entry.
  The paper allows `H²`; the `C²` class here is slightly smaller (independent review, §6).
  No ellipticity is assumed: `A` is not a principal part.
* **Small harmonic data.** The Dirichlet data are restrictions of entire harmonic `v` with
  `‖v‖_{C³(Q̄)} ≤ ρ₀`. The paper measures data by its own size `M(v)` (Wiener norms of `χv`, `χ∂v`
  and `‖v‖_{C²}`); `M(v) ≤ C_χ ‖v‖_{C³(Q̄)}`, so the class here is contained in a paper class of
  small data. The data size is **not** a standard norm of the boundary trace `v|∂Q`.
* Solutions: `u ∈ C²(Q̄)` solving the equation in `Q`, `u = v` on `∂Q`, and with `u − v` small in
  the paper's space `X` (`Σ_k |k| |ŵ_k| ≤ r₀`, `ŵ_k` the coefficients of the odd extension).
  The data hypothesis `QGDataClose` asks `‖∂_ν(u₁ − u₂)‖_{L²(∂Q)} ≤ δ` for **all** such pairs.
  For small `r₀` the small solution is unique (paper, Prop. F), so this is the usual
  "DN maps `δ`-close on small data"; the statement holds for every `ρ₀, r₀ > 0`.
* Conclusion: `‖A₁ − A₂‖_{L²(Q)} + ‖q₁ − q₂‖_{L²(Q)} ≤ C (log 1/δ)⁻²`.

Non-vacuity: `qgClass_zero` and `exists_qgClass_q_ne_zero` (a nonzero `C^∞` bump in the class).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Real

namespace MathlibExt.Analysis.Scattering.QuadGradStability3D

/-- Points of `ℝ³`, as functions `Fin 3 → ℝ`. -/
abbrev R3 := Fin 3 → ℝ

/-- The open cube `Q = (0,π)³`. -/
def cubeQ : Set R3 := Set.pi univ fun _ => Ioo 0 π

/-- The closed cube `Q̄ = [0,π]³`. -/
def cubeQc : Set R3 := Set.pi univ fun _ => Icc 0 π

/-- The interior cube `K = [a, π − a]³` carrying the coefficients. -/
def cubeK (a : ℝ) : Set R3 := Set.pi univ fun _ => Icc a (π - a)

/-- Partial derivative `∂ᵢ f`. -/
def pd (i : Fin 3) (f : R3 → ℝ) (x : R3) : ℝ := fderiv ℝ f x (Pi.single i 1)

/-- Partial derivative `∂ᵢ f` within the closed cube (one-sided on the faces). -/
def pdW (i : Fin 3) (f : R3 → ℝ) (x : R3) : ℝ := fderivWithin ℝ f cubeQc x (Pi.single i 1)

/-- Laplacian `Δ f = Σ ∂ᵢ∂ᵢ f`. -/
def lap (f : R3 → ℝ) (x : R3) : ℝ := ∑ i, pd i (pd i f) x

/-- Laplacian within the closed cube. -/
def lapW (f : R3 → ℝ) (x : R3) : ℝ := ∑ i, pdW i (pdW i f) x

/-- A coefficient pair `P = (A, q)`. -/
structure QGCoeff where
  /-- The matrix coefficient `A(x)` of the quadratic gradient term. -/
  A : Fin 3 → Fin 3 → R3 → ℝ
  /-- The coefficient `q(x)` of `u²`. -/
  q : R3 → ℝ

/-- One admissible entry: `C²`, supported in `K`, `‖Δf‖_{L²} ≤ M`. -/
def EntryOK (a M : ℝ) (f : R3 → ℝ) : Prop :=
  ContDiff ℝ 2 f ∧ tsupport f ⊆ cubeK a ∧ ∫ x, (lap f x) ^ 2 ≤ M ^ 2

/-- The class `𝒞(a, M)` (with `C²` entries instead of the paper's `H²`). -/
def QGClass (a M : ℝ) (P : QGCoeff) : Prop :=
  (∀ i j, P.A i j = P.A j i) ∧ (∀ i j, EntryOK a M (P.A i j)) ∧ EntryOK a M P.q

/-- The nonlinearity `B_P(u,u) = Σᵢⱼ Aᵢⱼ ∂ᵢu ∂ⱼu + q u²`. -/
def bForm (P : QGCoeff) (u : R3 → ℝ) (x : R3) : ℝ :=
  (∑ i, ∑ j, P.A i j x * pdW i u x * pdW j u x) + P.q x * u x ^ 2

/-- Entire harmonic functions (the Dirichlet data are their restrictions to `∂Q`). -/
def IsEntireHarmonic (v : R3 → ℝ) : Prop := ContDiff ℝ 3 v ∧ ∀ x, lap v x = 0

/-- `‖v‖_{C³(Q̄)} ≤ ρ`. -/
def C3Le (v : R3 → ℝ) (ρ : ℝ) : Prop :=
  ∀ x ∈ cubeQc, ∀ n ≤ 3, ‖iteratedFDeriv ℝ n v x‖ ≤ ρ

/-- Sine coefficient of `w` on `Q`; its absolute value is that of the `k`-th Fourier coefficient
of the odd extension of `w` to the `2π`-torus. -/
def sineCoeff (w : R3 → ℝ) (k : Fin 3 → ℤ) : ℝ :=
  (1 / π ^ 3) * ∫ x in cubeQ, w x * ∏ i, Real.sin (k i * x i)

/-- Euclidean length `|k|` of a frequency. -/
def kNorm (k : Fin 3 → ℤ) : ℝ := √(∑ i, ((k i : ℝ)) ^ 2)

/-- `‖w‖_X ≤ r` for the paper's space `X`: `Σ_k |k| |ŵ_k| ≤ r` (summable). -/
def XNormLe (w : R3 → ℝ) (r : ℝ) : Prop :=
  Summable (fun k => kNorm k * |sineCoeff w k|) ∧ ∑' k, kNorm k * |sineCoeff w k| ≤ r

/-- `u` is a small solution for `P` with Dirichlet data `v`: `u ∈ C²(Q̄)`, `−Δu + B_P(u,u) = 0`
in `Q`, `u = v` on `∂Q`, `‖u − v‖_X ≤ r₀`. -/
def IsSmallSol (P : QGCoeff) (r₀ : ℝ) (v u : R3 → ℝ) : Prop :=
  ContDiffOn ℝ 2 u cubeQc ∧ (∀ x ∈ cubeQ, -lapW u x + bForm P u x = 0) ∧
    (∀ x ∈ cubeQc \ cubeQ, u x = v x) ∧ XNormLe (fun x => u x - v x) r₀

/-- `‖∂_ν f‖²_{L²(∂Q)}`, face by face (`∂_ν = ±∂ᵢ` on the faces `xᵢ = 0, π`). -/
def faceSq (f : R3 → ℝ) : ℝ :=
  ∑ i : Fin 3,
    ((∫ y in Icc (0 : Fin 2 → ℝ) (fun _ => π), (pdW i f (Fin.insertNth i 0 y)) ^ 2) +
      ∫ y in Icc (0 : Fin 2 → ℝ) (fun _ => π), (pdW i f (Fin.insertNth i π y)) ^ 2)

/-- Data hypothesis `D(δ)`: for every small entire harmonic datum `v` and all small solutions
`u₁` (for `P₁`) and `u₂` (for `P₂`), `‖∂_ν u₁ − ∂_ν u₂‖_{L²(∂Q)} ≤ δ`. -/
def QGDataClose (ρ₀ r₀ δ : ℝ) (P₁ P₂ : QGCoeff) : Prop :=
  ∀ v, IsEntireHarmonic v → C3Le v ρ₀ → ∀ u₁ u₂, IsSmallSol P₁ r₀ v u₁ → IsSmallSol P₂ r₀ v u₂ →
    faceSq (fun x => u₁ x - u₂ x) ≤ δ ^ 2

/-- `‖A₁ − A₂‖_{L²(Q)} + ‖q₁ − q₂‖_{L²(Q)}` (Frobenius norm on `A`). -/
def coeffL2Diff (P₁ P₂ : QGCoeff) : ℝ :=
  √(∑ i, ∑ j, ∫ x in cubeQ, (P₁.A i j x - P₂.A i j x) ^ 2) +
    √(∫ x in cubeQ, (P₁.q x - P₂.q x) ^ 2)

/-- **Theorem Q** (frozen, not proved here): log stability for the quadratic-gradient equation.
For `0 < a < π/2`, `M > 0` and any small-data sizes `ρ₀, r₀ > 0` there are `C, δ₀` such that
`D(δ)` implies `‖A₁ − A₂‖ + ‖q₁ − q₂‖ ≤ C (log 1/δ)⁻²` for all `P₁, P₂ ∈ 𝒞(a, M)`, `δ ≤ δ₀`. -/
def QuadGradStabThmQ : Prop :=
  ∀ a : ℝ, 0 < a → a < π / 2 → ∀ M : ℝ, 0 < M → ∀ ρ₀ r₀ : ℝ, 0 < ρ₀ → 0 < r₀ →
    ∃ C δ₀ : ℝ, 0 < C ∧ 0 < δ₀ ∧ δ₀ < 1 ∧
      ∀ P₁ P₂ : QGCoeff, QGClass a M P₁ → QGClass a M P₂ →
      ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → QGDataClose ρ₀ r₀ δ P₁ P₂ →
        coeffL2Diff P₁ P₂ ≤ C * Real.log (1 / δ) ^ (-2 : ℝ)

/-! ## Non-vacuity of the class -/

/-- The zero pair. -/
def zeroCoeff : QGCoeff := ⟨fun _ _ _ => 0, fun _ => 0⟩

lemma pd_const (c : ℝ) (i : Fin 3) : pd i (fun _ => c) = fun _ => 0 := by
  funext x
  simp [pd]

lemma lap_zero : lap (fun _ => (0 : ℝ)) = fun _ => 0 := by
  funext x
  simp [lap, pd_const]

lemma lap_eq_sum (f : R3 → ℝ) : lap f = ∑ i, pd i (pd i f) := by
  funext x
  simp [lap, Finset.sum_apply]

lemma entryOK_zero (a M : ℝ) : EntryOK a M (fun _ => 0) := by
  refine ⟨contDiff_const, ?_, ?_⟩
  · simp [tsupport]
  · rw [lap_zero]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, integral_zero]
    positivity

/-- The class is not empty: `P = 0`. -/
theorem qgClass_zero (a M : ℝ) : QGClass a M zeroCoeff :=
  ⟨fun _ _ => rfl, fun _ _ => entryOK_zero a M, entryOK_zero a M⟩

lemma pd_const_mul (t : ℝ) {f : R3 → ℝ} (hf : Differentiable ℝ f) (i : Fin 3) :
    pd i (fun x => t * f x) = fun x => t * pd i f x := by
  funext x
  simp [pd, fderiv_const_mul (hf x)]

lemma lap_const_mul (t : ℝ) {f : R3 → ℝ} (hf : ContDiff ℝ 2 f) :
    lap (fun x => t * f x) = fun x => t * lap f x := by
  have h1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have h2 : ∀ i, Differentiable ℝ (pd i f) := by
    intro i
    have : ContDiff ℝ 1 (fun x => fderiv ℝ f x) := hf.fderiv_right (by norm_num)
    exact (this.clm_apply contDiff_const).differentiable (by norm_num)
  funext x
  simp only [lap, pd_const_mul t h1, pd_const_mul t (h2 _), Finset.mul_sum]

lemma continuous_lap {f : R3 → ℝ} (hf : ContDiff ℝ 2 f) : Continuous (lap f) := by
  have h2 : ∀ i, ContDiff ℝ 1 (pd i f) := by
    intro i
    have : ContDiff ℝ 1 (fun x => fderiv ℝ f x) := hf.fderiv_right (by norm_num)
    exact this.clm_apply contDiff_const
  change Continuous fun x => ∑ i, pd i (pd i f) x
  refine continuous_finsetSum (f := fun i x => pd i (pd i f) x) _ fun i _ => ?_
  have : Continuous (fun x => fderiv ℝ (pd i f) x) := (h2 i).continuous_fderiv (by norm_num)
  exact this.clm_apply continuous_const

lemma hasCompactSupport_lap {f : R3 → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (lap f) := by
  have hpd : ∀ g : R3 → ℝ, HasCompactSupport g → ∀ i, HasCompactSupport (pd i g) := by
    intro g hg i
    refine (hg.fderiv (𝕜 := ℝ)).mono fun x hx => ?_
    intro h
    apply hx
    simp [pd, h]
  rw [lap_eq_sum]
  exact HasCompactSupport.finset_sum fun i _ => hpd _ (hpd f hf i) i

/-- The class contains a nonzero member (a `C^∞` bump `q` in `K`, `A = 0`). -/
theorem exists_qgClass_q_ne_zero (a M : ℝ) (_ha : 0 < a) (ha' : a < π / 2) (hM : 0 < M) :
    ∃ P : QGCoeff, QGClass a M P ∧ P.q ≠ 0 := by
  set c : R3 := fun _ => π / 2
  have hs : cubeK a ∈ nhds c := by
    rw [cubeK]
    refine set_pi_mem_nhds finite_univ fun i _ => Icc_mem_nhds ?_ ?_ <;> simp [c] <;> linarith
  obtain ⟨f, hfK, hfc, hf, -, hf1⟩ := exists_contDiff_tsupport_subset (n := 2) hs
  set I := ∫ x, (lap f x) ^ 2
  have hI : 0 ≤ I := integral_nonneg fun x => sq_nonneg _
  set t := M / (√I + 1)
  have ht : 0 < t := div_pos hM (by positivity)
  have hf2 : ContDiff ℝ 2 f := hf
  refine ⟨⟨fun _ _ _ => 0, fun x => t * f x⟩, ⟨fun _ _ => rfl, fun _ _ => entryOK_zero a M, ?_⟩, ?_⟩
  · refine ⟨contDiff_const.mul hf2, ?_, ?_⟩
    · exact (tsupport_mul_subset_right).trans hfK
    · rw [lap_const_mul t hf2]
      simp_rw [mul_pow]
      rw [integral_const_mul]
      have hsq : √I ^ 2 = I := Real.sq_sqrt hI
      have : t ^ 2 * I ≤ M ^ 2 := by
        have h1 : t * √I ≤ M := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          nlinarith [Real.sqrt_nonneg I]
        nlinarith [Real.sqrt_nonneg I, mul_nonneg ht.le (Real.sqrt_nonneg I)]
      exact this
  · intro h
    have h0 : t * f c = 0 := congrFun h c
    rw [hf1, mul_one] at h0
    exact ht.ne' h0

end MathlibExt.Analysis.Scattering.QuadGradStability3D
