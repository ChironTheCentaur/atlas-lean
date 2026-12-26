/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.QuadGradForward3DLink

/-!
# Log stability for `−∇·((I + Σₖ uᵏ Aₖ(x))∇u) = 0` on a cube: frozen statement (rung R0)

Line "quasilinear tensor stability" (paper step `quasilin-tensor-stab-3d/PAPER_STEP.md`, Theorem T,
which passed an independent review on 2026-12-26). This file **fixes the statement**
`QuasiTensorStabThmT : Prop`; it is **not proved here**. Later rungs (R1 forward problem, R2 Green
identity and uniqueness, R3–R5) must prove exactly this statement. Wording: **first stability
estimate for an `x`-dependent symmetric `A₁(x)` with known linear part `I`; uniqueness is already
known; medium confidence**. Nothing here proves it.

The cube, derivatives, sine coefficients and `faceSq` are those of the quadratic-gradient line
(`QuadGradStability3D`, #1419), reused verbatim.

## Scope, stated openly

* Domain: the cube `Q = (0,π)³`. Coefficients `A₁, …, A_N` (`N ≥ 1`), each a real **symmetric**
  `3 × 3` matrix whose entries are **`C³` with support in `K = [a, π−a]³`**, with
  `‖Δf‖_{L²} ≤ M` and `‖Δ∂ⱼf‖_{L²} ≤ M` (`j = 1,2,3`). `A k` below (`k : Fin (N+1)`) is the
  coefficient of `u^(k+1)`, so `A 0` is the paper's `A₁`. No ellipticity is assumed.
* **Small harmonic data.** Dirichlet data are restrictions of entire harmonic `C⁴` functions `v`
  with `‖v‖_{C⁴(Q̄)} ≤ ρ₀`; the paper's size `M₁(v)` is bounded by `C(a,χ)‖v‖_{C⁴(Q̄)}`. The data
  size is **not** a standard norm of the trace `v|∂Q`.
* Solutions: `u ∈ C²(Q̄)` solving the equation in divergence form in `Q`, `u = v` on `∂Q`, and
  `u − v` small in the paper's space `X₂`: `Σₖ (1+|k|₁)|k|₁ |ŵₖ| ≤ r₀` (odd extension).
* **Data hypothesis, Neumann-map form** (as the final corollary of #1419): for every admissible
  datum there is a small solution for each coefficient set, and their normal derivatives are
  `δ`-close in `L²(∂Q)`. Since the conclusion is stated only for `ρ₀, r₀ ≤ r₁`, a later rung must
  prove that small solutions are unique there (so this is "the Neumann maps are `δ`-close").
* Conclusion: `‖A₁ − A₁′‖_{L²(Q)} ≤ C (log 1/δ)⁻³` (Frobenius). `C`, `δ₀` and `r₁` do **not**
  depend on `N` or on `A₂, …, A_N`, which are not recovered. The paper constant
  `C = √(108M²+1)(18√3π)³` is explicit; the frozen statement only asks for some `C`.

Non-vacuity: `tClass_zero`, `exists_tClass_ne_zero` (a nonzero `C^∞` bump in `A₁`) and
`tNeumannClose_zero` (the hypothesis holds for `P = P′ = 0`, with `u = v`). No pair with
`A₁ ≠ A₁′` meeting the hypothesis is built here (paper: non-vacuity only for `P = P′`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Real

namespace MathlibExt.Analysis.Scattering.QuasiTensorStability3D

open MathlibExt.Analysis.Scattering.QuadGradStability3D

/-- Coefficients `A₁, …, A_N`: `P k i j` is entry `(i, j)` of the coefficient of `u^(k+1)`. -/
abbrev TCoeff (N : ℕ) := Fin N → Fin 3 → Fin 3 → R3 → ℝ

/-- One admissible entry: `C³`, supported in `K`, `‖Δf‖_{L²} ≤ M` and `‖Δ∂ⱼf‖_{L²} ≤ M`. -/
def TEntryOK (a M : ℝ) (f : R3 → ℝ) : Prop :=
  ContDiff ℝ 3 f ∧ tsupport f ⊆ cubeK a ∧ ∫ x, (lap f x) ^ 2 ≤ M ^ 2 ∧
    ∀ j, ∫ x, (lap (pd j f) x) ^ 2 ≤ M ^ 2

/-- The class `𝒯(a, M, N)`: symmetric matrices with admissible entries. -/
def TClass (a M : ℝ) (N : ℕ) (P : TCoeff N) : Prop :=
  (∀ k i j, P k i j = P k j i) ∧ ∀ k i j, TEntryOK a M (P k i j)

/-- The flux `F_P(u)ᵢ = Σₖ Σⱼ u^(k+1) (Aₖ)ᵢⱼ ∂ⱼu`, so the equation is `Δu + ∇·F_P(u) = 0`. -/
def tFlux {N : ℕ} (P : TCoeff N) (u : R3 → ℝ) (i : Fin 3) (x : R3) : ℝ :=
  ∑ k : Fin N, ∑ j : Fin 3, u x ^ (k.val + 1) * P k i j x * pdW j u x

/-- Entire harmonic `C⁴` functions (the Dirichlet data are their restrictions to `∂Q`). -/
def IsHarmData (v : R3 → ℝ) : Prop := ContDiff ℝ 4 v ∧ ∀ x, lap v x = 0

/-- `‖v‖_{C⁴(Q̄)} ≤ ρ`. -/
def C4Le (v : R3 → ℝ) (ρ : ℝ) : Prop :=
  ∀ x ∈ cubeQc, ∀ n ≤ 4, ‖iteratedFDeriv ℝ n v x‖ ≤ ρ

/-- `|k|₁ = Σᵢ |kᵢ|`. -/
def k1Norm (k : Fin 3 → ℤ) : ℝ := ∑ i, |((k i : ℤ) : ℝ)|

/-- `‖w‖_{X₂} ≤ r`: `Σₖ (1 + |k|₁) |k|₁ |ŵₖ| ≤ r` (summable), `ŵₖ` the sine coefficients. -/
def X2NormLe (w : R3 → ℝ) (r : ℝ) : Prop :=
  Summable (fun k => (1 + k1Norm k) * k1Norm k * |sineCoeff w k|) ∧
    ∑' k, (1 + k1Norm k) * k1Norm k * |sineCoeff w k| ≤ r

/-- `u` is a small solution for `P` with Dirichlet data `v`: `u ∈ C²(Q̄)`,
`−∇·((I + Σ uᵏAₖ)∇u) = 0` in `Q`, `u = v` on `∂Q`, `‖u − v‖_{X₂} ≤ r₀`. -/
def IsSmallSolT {N : ℕ} (P : TCoeff N) (r₀ : ℝ) (v u : R3 → ℝ) : Prop :=
  ContDiffOn ℝ 2 u cubeQc ∧ (∀ x ∈ cubeQ, lapW u x + ∑ i, pdW i (tFlux P u i) x = 0) ∧
    (∀ x ∈ cubeQc \ cubeQ, u x = v x) ∧ X2NormLe (fun x => u x - v x) r₀

/-- Data hypothesis, Neumann-map form: for every small datum `v` there are small solutions `u`
(for `P`) and `u′` (for `P′`) with `‖∂_ν u − ∂_ν u′‖_{L²(∂Q)} ≤ δ`. -/
def TNeumannClose {N : ℕ} (ρ₀ r₀ δ : ℝ) (P P' : TCoeff N) : Prop :=
  ∀ v, IsHarmData v → C4Le v ρ₀ → ∃ u u', IsSmallSolT P r₀ v u ∧ IsSmallSolT P' r₀ v u' ∧
    faceSq (fun x => u x - u' x) ≤ δ ^ 2

/-- `‖A₁ − A₁′‖_{L²(Q)}` (Frobenius), `A₁ = P 0`. -/
def a1L2Diff {N : ℕ} (P P' : TCoeff (N + 1)) : ℝ :=
  √(∑ i, ∑ j, ∫ x in cubeQ, (P 0 i j x - P' 0 i j x) ^ 2)

/-- **Theorem T** (frozen, not proved here): log stability of `A₁` for the quasilinear equation
`−∇·((I + Σₖ uᵏAₖ(x))∇u) = 0`. For `0 < a < π/2` and `M > 0` there is a radius `r₁ > 0` such that
for data and solution sizes `ρ₀, r₀ ∈ (0, r₁]` there are `C, δ₀`, independent of `N`, with
`‖A₁ − A₁′‖ ≤ C (log 1/δ)⁻³` whenever the Neumann maps are `δ`-close, `δ ≤ δ₀`. -/
def QuasiTensorStabThmT : Prop :=
  ∀ a : ℝ, 0 < a → a < π / 2 → ∀ M : ℝ, 0 < M →
    ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ ρ₀ r₀ : ℝ, 0 < ρ₀ → 0 < r₀ → ρ₀ ≤ r₁ → r₀ ≤ r₁ →
      ∃ C δ₀ : ℝ, 0 < C ∧ 0 < δ₀ ∧ δ₀ < 1 ∧
        ∀ N : ℕ, ∀ P P' : TCoeff (N + 1), TClass a M (N + 1) P → TClass a M (N + 1) P' →
        ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → TNeumannClose ρ₀ r₀ δ P P' →
          a1L2Diff P P' ≤ C * Real.log (1 / δ) ^ (-3 : ℝ)

/-! ## Non-vacuity -/

/-- The zero coefficient set. -/
def tZero (N : ℕ) : TCoeff N := fun _ _ _ _ => 0

lemma tEntryOK_zero (a M : ℝ) : TEntryOK a M (fun _ => 0) := by
  refine ⟨contDiff_const, ?_, ?_, fun j => ?_⟩
  · simp [tsupport]
  · rw [lap_zero]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, integral_zero]
    positivity
  · rw [pd_const, lap_zero]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, integral_zero]
    positivity

/-- The class is not empty: `P = 0`. -/
theorem tClass_zero (a M : ℝ) (N : ℕ) : TClass a M N (tZero N) :=
  ⟨fun _ _ _ => rfl, fun _ _ _ => tEntryOK_zero a M⟩

lemma contDiff_pd {n : ℕ} {f : R3 → ℝ} (hf : ContDiff ℝ (n + 1) f) (j : Fin 3) :
    ContDiff ℝ n (pd j f) := by
  have : ContDiff ℝ n (fun x => fderiv ℝ f x) := hf.fderiv_right (by norm_cast)
  exact this.clm_apply contDiff_const

/-- The class contains a nonzero member: a `C^∞` bump in entry `(0,0)` of `A₁`. -/
theorem exists_tClass_ne_zero (a M : ℝ) (_ha : 0 < a) (ha' : a < π / 2) (hM : 0 < M) (N : ℕ) :
    ∃ P : TCoeff (N + 1), TClass a M (N + 1) P ∧ P 0 0 0 ≠ 0 := by
  set c : R3 := fun _ => π / 2
  have hs : cubeK a ∈ nhds c := by
    rw [cubeK]
    refine set_pi_mem_nhds finite_univ fun i _ => Icc_mem_nhds ?_ ?_ <;> simp [c] <;> linarith
  obtain ⟨f, hfK, hfc, hf, -, hf1⟩ := exists_contDiff_tsupport_subset (n := 3) hs
  have hf3 : ContDiff ℝ 3 f := hf
  have hf2 : ContDiff ℝ 2 f := hf3.of_le (by norm_num)
  have hd : Differentiable ℝ f := hf3.differentiable (by norm_num)
  set I := ∫ x, (lap f x) ^ 2
  set J : Fin 3 → ℝ := fun j => ∫ x, (lap (pd j f) x) ^ 2
  have hI : 0 ≤ I := integral_nonneg fun x => sq_nonneg _
  have hJ : ∀ j, 0 ≤ J j := fun j => integral_nonneg fun x => sq_nonneg _
  set S := √I + ∑ j, √(J j) + 1
  have hS : 0 < S := by positivity
  set t := M / S
  have ht : 0 < t := div_pos hM hS
  -- `t² X ≤ M²` whenever `√X ≤ S - 1`.
  have key : ∀ X, 0 ≤ X → √X ≤ S - 1 → t ^ 2 * X ≤ M ^ 2 := by
    intro X hX hle
    have h1 : t * √X ≤ M := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hS]
      nlinarith [Real.sqrt_nonneg X]
    have hsq : √X ^ 2 = X := Real.sq_sqrt hX
    nlinarith [Real.sqrt_nonneg X, mul_nonneg ht.le (Real.sqrt_nonneg X)]
  have hsumJ : ∀ j, √(J j) ≤ ∑ j, √(J j) := fun j =>
    Finset.single_le_sum (f := fun j => √(J j)) (fun _ _ => Real.sqrt_nonneg _)
      (Finset.mem_univ j)
  have hsum0 : 0 ≤ ∑ j, √(J j) := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  set g : R3 → ℝ := fun x => t * f x
  have hg : TEntryOK a M g := by
    refine ⟨contDiff_const.mul hf3, (tsupport_mul_subset_right).trans hfK, ?_, fun j => ?_⟩
    · rw [lap_const_mul t hf2]
      simp_rw [mul_pow]
      rw [integral_const_mul]
      exact key I hI (by simp only [S]; linarith [Real.sqrt_nonneg I])
    · rw [pd_const_mul t hd, lap_const_mul t (contDiff_pd (n := 2) hf3 j)]
      simp_rw [mul_pow]
      rw [integral_const_mul]
      exact key (J j) (hJ j) (by simp only [S]; linarith [hsumJ j, Real.sqrt_nonneg I])
  set P : TCoeff (N + 1) := fun k i j => if k = 0 ∧ i = 0 ∧ j = 0 then g else fun _ => 0
  refine ⟨P, ⟨fun k i j => ?_, fun k i j => ?_⟩, ?_⟩
  · by_cases h : k = 0 ∧ i = 0 ∧ j = 0
    · obtain ⟨rfl, rfl, rfl⟩ := h; rfl
    · have h' : ¬ (k = 0 ∧ j = 0 ∧ i = 0) := fun ⟨a, b, c⟩ => h ⟨a, c, b⟩
      simp only [P, h, h', ↓reduceIte]
  · by_cases h : k = 0 ∧ i = 0 ∧ j = 0
    · simp only [P, h, and_self, ↓reduceIte]; exact hg
    · simp only [P, h, ↓reduceIte]; exact tEntryOK_zero a M
  · intro h
    have h0 : t * f c = 0 := by simpa [P, g] using congrFun h c
    rw [hf1, mul_one] at h0
    exact ht.ne' h0

lemma tFlux_zero {N : ℕ} (u : R3 → ℝ) (i : Fin 3) : tFlux (tZero N) u i = fun _ => 0 := by
  funext x
  simp [tFlux, tZero]

/-- With `P = 0` the datum itself is a small solution. -/
lemma isSmallSolT_zero {N : ℕ} {r₀ : ℝ} (hr₀ : 0 ≤ r₀) {v : R3 → ℝ} (hv : IsHarmData v) :
    IsSmallSolT (tZero N) r₀ v v := by
  refine ⟨hv.1.contDiffOn.of_le (by norm_num), fun x hx => ?_, fun _ _ => rfl, ?_⟩
  · rw [QuadGradForward3D.lapW_eq_lap _ hx, hv.2 x]
    simp [tFlux_zero, pdW]
  · have h0 : ∀ k, sineCoeff (fun x => v x - v x) k = 0 := fun k => by
      simp [sineCoeff]
    simp only [X2NormLe, h0, abs_zero, mul_zero, tsum_zero]
    exact ⟨summable_zero, hr₀⟩

/-- The data hypothesis is satisfiable: it holds for `P = P′ = 0`, every `δ`. -/
theorem tNeumannClose_zero {N : ℕ} (ρ₀ : ℝ) {r₀ : ℝ} (hr₀ : 0 ≤ r₀) (δ : ℝ) :
    TNeumannClose ρ₀ r₀ δ (tZero N) (tZero N) := by
  intro v hv _
  refine ⟨v, v, isSmallSolT_zero hr₀ hv, isSmallSolT_zero hr₀ hv, ?_⟩
  have : faceSq (fun x => v x - v x) = 0 := by simp [faceSq, pdW]
  rw [this]
  positivity

end MathlibExt.Analysis.Scattering.QuasiTensorStability3D
