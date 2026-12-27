/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Inverse Scattering on Quantum Star Graphs: Vertex S-Matrices, Pendant Lengths, `δ` Strengths

Quantum metric graph `Γ` built from `n` half-line leads `[0, ∞)` glued at one vertex `0`, with the
free Schrödinger (Helmholtz) operator `-d²/dx²` on every edge, energy `k²`, `k ≠ 0` real, and
time convention `e^{-iωt}` (so `e^{ikx}` is outgoing on a lead). For an incoming plane wave on
lead `m` the field on lead `j` is `ψ_j(x) = δ_{jm} e^{-ikx} + S_{jm} e^{ikx}` (`leadWave`).

## Vertex conditions (pinned)

* **Kirchhoff–Neumann** (`IsKirchhoffScattering`): continuity `ψ_j(0) = ψ_{j'}(0)` and
  `∑_j ψ_j'(0) = 0`.
* **`δ`-coupling of strength `α ∈ ℝ`** (`IsDeltaScattering`): continuity and
  `∑_j ψ_j'(0) = α ψ(0)` (`α = 0` is Kirchhoff).
* **Pendant edge** (`IsPendantScattering`): an extra compact edge `[0, ℓ]` at the vertex carrying
  a general solution `φ(x) = A cos kx + B sin kx` of `-φ'' = k²φ`, Dirichlet end `φ(ℓ) = 0`,
  continuity of all `n + 1` edge values at `0` and Kirchhoff `∑_j ψ_j'(0) + φ'(0) = 0`.

## Main results

* `isKirchhoffScattering_iff`: the Kirchhoff star S-matrix is unique and equals
  `S = (2/n) J − I` for every `k ≠ 0` (**`k`-independent**: `isKirchhoffScattering_iff_of_ne`),
  so an infinite-lead star carries no length information.
* `isDeltaScattering_iff`: `S(k) = c J − I`, `c = 2ik / (nik − α)`; `delta_strength_eq` recovers
  `α` from one entry of `S` at one `k` (`delta_strength_unique`).
* `isPendantScattering_iff`: `S(k) = c J − I`, `c = 2i sin kℓ / (ni sin kℓ − cos kℓ)`;
  `pendantCoef_eq_iff`: `c(ℓ) = c(ℓ')` iff `k(ℓ − ℓ') ∈ πℤ`. Hence
  `pendant_length_unique` (one `k` with `kL < π` and `ℓ, ℓ' ∈ [0, L]` determines `ℓ`),
  `pendant_length_unique_allK` (all `k > 0` determine `ℓ ≥ 0`), and the sharp single-frequency
  ambiguity `isPendantScattering_add_pi_div` (`ℓ` and `ℓ + π/k` give the same `S(k)`).
* `vertexS_conjTranspose_mul_self`, `vertexS_mul_conjTranspose`, `vertexS_transpose`: every
  `S = c J − I` with `n |c|² = 2 Re c` is unitary and symmetric; all three families satisfy this
  (`deltaCoef_unitaryCond`, `pendantCoef_unitaryCond`).
* `leadWave_deriv_deriv`, `edgeWave_deriv_deriv`: the edge fields solve `ψ'' = -k² ψ`.

## Scope (honest)

Potentials on the leads (half-line Gel'fand–Levitan–Marchenko reduction), general compact graphs
with cycles, and the Weyl-type asymptotics of resonances are NOT ATTACKED. The "potential" that is
recovered here is the vertex `δ`-strength.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.QuantumMetricGraphInverseScattering1D

open Complex Matrix

/-! ## Matrices `c J − I` -/

/-- The all-ones `n × n` matrix `J`. -/
def onesMat (n : ℕ) : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun _ _ => 1

/-- The vertex S-matrix shape `c J − I`. -/
def vertexS (n : ℕ) (c : ℂ) : Matrix (Fin n) (Fin n) ℂ := c • onesMat n - 1

theorem vertexS_apply (n : ℕ) (c : ℂ) (i j : Fin n) :
    vertexS n c i j = c - if i = j then 1 else 0 := by
  simp [vertexS, onesMat, Matrix.one_apply]

theorem vertexS_transpose (n : ℕ) (c : ℂ) : (vertexS n c)ᵀ = vertexS n c := by
  ext i j
  simp only [transpose_apply, vertexS_apply]
  by_cases h : i = j
  · simp [h]
  · simp [h, Ne.symm h]

theorem vertexS_injective {n : ℕ} (hn : 0 < n) {c c' : ℂ} (h : vertexS n c = vertexS n c') :
    c = c' := by
  have := congrFun (congrFun h ⟨0, hn⟩) ⟨0, hn⟩
  simpa [vertexS_apply] using this

/-- Unitarity criterion for `c J − I`. -/
def UnitaryCond (n : ℕ) (c : ℂ) : Prop := (n : ℝ) * normSq c = 2 * c.re

theorem unitaryCond_scalar {n : ℕ} {c : ℂ} (h : UnitaryCond n c) :
    (n : ℂ) * (starRingEnd ℂ c * c) - starRingEnd ℂ c - c = 0 := by
  unfold UnitaryCond at h
  have h' : (n : ℂ) * (normSq c : ℂ) = 2 * (c.re : ℂ) := by exact_mod_cast h
  have h2 : c + starRingEnd ℂ c = 2 * (c.re : ℂ) := by rw [add_conj]; push_cast; ring
  rw [← normSq_eq_conj_mul_self]
  linear_combination h' - h2

theorem vertexS_conjTranspose_mul_self {n : ℕ} {c : ℂ} (h : UnitaryCond n c) :
    (vertexS n c)ᴴ * vertexS n c = 1 := by
  have hs := unitaryCond_scalar h
  ext i j
  simp only [Matrix.mul_apply, conjTranspose_apply, vertexS_apply]
  have e : ∀ l : Fin n, star (c - if l = i then (1 : ℂ) else 0) * (c - if l = j then 1 else 0) =
      starRingEnd ℂ c * c - (if l = i then c else 0) - (if l = j then starRingEnd ℂ c else 0)
        + (if l = i then (if i = j then 1 else 0) else 0) := by
    intro l
    by_cases hi : l = i <;> by_cases hj : l = j <;> subst_vars <;> simp_all [star_sub] <;> ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Matrix.one_apply]
  linear_combination hs

theorem vertexS_mul_conjTranspose {n : ℕ} {c : ℂ} (h : UnitaryCond n c) :
    vertexS n c * (vertexS n c)ᴴ = 1 := by
  have := vertexS_conjTranspose_mul_self h
  exact mul_eq_one_comm.mp this

/-- `J` acts on constants as `n`, so `S 𝟙 = (nc − 1) 𝟙`. -/
theorem vertexS_mulVec_const (n : ℕ) (c a : ℂ) :
    vertexS n c *ᵥ (fun _ => a) = fun _ => ((n : ℂ) * c - 1) * a := by
  funext i
  simp only [mulVec, dotProduct, vertexS_apply, sub_mul, Finset.sum_sub_distrib]
  simp [Finset.sum_ite_eq]
  ring

/-- On vectors with zero sum `S v = −v`. -/
theorem vertexS_mulVec_of_sum_eq_zero (n : ℕ) (c : ℂ) (v : Fin n → ℂ) (hv : ∑ i, v i = 0) :
    vertexS n c *ᵥ v = -v := by
  funext i
  simp only [mulVec, dotProduct, vertexS_apply, sub_mul, Finset.sum_sub_distrib,
    ← Finset.mul_sum, hv]
  simp [ite_mul, Finset.sum_ite_eq]

/-- Quotient form of the unitarity criterion. -/
theorem UnitaryCond.div {n : ℕ} {N D : ℂ} (hD : D ≠ 0)
    (h : (n : ℝ) * normSq N = 2 * (N.re * D.re + N.im * D.im)) : UnitaryCond n (N / D) := by
  unfold UnitaryCond
  have hD' : normSq D ≠ 0 := by simpa using hD
  rw [normSq_div, div_re, ← add_div, mul_div_assoc', mul_div_assoc', h]

/-! ## Edge fields -/

/-- Field on lead `j` for an incoming wave on lead `m`. -/
def leadWave (n : ℕ) (k : ℝ) (S : Matrix (Fin n) (Fin n) ℂ) (m j : Fin n) (x : ℝ) : ℂ :=
  (if j = m then 1 else 0) * cexp (-((k : ℂ) * I) * x) + S j m * cexp ((k : ℂ) * I * x)

/-- Its derivative. -/
def leadWaveDeriv (n : ℕ) (k : ℝ) (S : Matrix (Fin n) (Fin n) ℂ) (m j : Fin n) (x : ℝ) : ℂ :=
  (if j = m then 1 else 0) * (-((k : ℂ) * I) * cexp (-((k : ℂ) * I) * x)) +
    S j m * ((k : ℂ) * I * cexp ((k : ℂ) * I * x))

theorem hasDerivAt_cexp_mul (a : ℂ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => cexp (a * y)) (a * cexp (a * x)) x := by
  have h1 : HasDerivAt (fun z : ℂ => cexp (a * z)) (cexp (a * x) * a) (x : ℂ) :=
    ((hasDerivAt_id (x : ℂ)).const_mul a |>.cexp).congr_deriv (by simp)
  simpa [mul_comm] using h1.comp_ofReal

theorem hasDerivAt_leadWave (n : ℕ) (k : ℝ) (S : Matrix (Fin n) (Fin n) ℂ) (m j : Fin n)
    (x : ℝ) : HasDerivAt (leadWave n k S m j) (leadWaveDeriv n k S m j x) x :=
  ((hasDerivAt_cexp_mul _ x).const_mul _).add ((hasDerivAt_cexp_mul _ x).const_mul _)

theorem hasDerivAt_leadWaveDeriv (n : ℕ) (k : ℝ) (S : Matrix (Fin n) (Fin n) ℂ) (m j : Fin n)
    (x : ℝ) :
    HasDerivAt (leadWaveDeriv n k S m j) (-(k : ℂ) ^ 2 * leadWave n k S m j x) x := by
  have := (((hasDerivAt_cexp_mul (-((k : ℂ) * I)) x).const_mul (-((k : ℂ) * I))).const_mul
    (if j = m then (1 : ℂ) else 0)).add
    (((hasDerivAt_cexp_mul ((k : ℂ) * I) x).const_mul ((k : ℂ) * I)).const_mul (S j m))
  refine this.congr_deriv ?_
  simp only [leadWave]
  ring_nf
  simp only [I_sq]
  ring

/-- The lead fields solve the free equation `ψ'' = −k² ψ`. -/
theorem leadWave_deriv_deriv (n : ℕ) (k : ℝ) (S : Matrix (Fin n) (Fin n) ℂ) (m j : Fin n)
    (x : ℝ) : deriv (deriv (leadWave n k S m j)) x = -(k : ℂ) ^ 2 * leadWave n k S m j x := by
  have : deriv (leadWave n k S m j) = leadWaveDeriv n k S m j :=
    funext fun y => (hasDerivAt_leadWave n k S m j y).deriv
  rw [this, (hasDerivAt_leadWaveDeriv n k S m j x).deriv]

theorem leadWave_zero (n : ℕ) (k : ℝ) (S : Matrix (Fin n) (Fin n) ℂ) (m j : Fin n) :
    leadWave n k S m j 0 = (if j = m then 1 else 0) + S j m := by
  simp [leadWave]

theorem deriv_leadWave_zero (n : ℕ) (k : ℝ) (S : Matrix (Fin n) (Fin n) ℂ) (m j : Fin n) :
    deriv (leadWave n k S m j) 0 = (k : ℂ) * I * (S j m - if j = m then 1 else 0) := by
  rw [(hasDerivAt_leadWave n k S m j 0).deriv]
  simp only [leadWaveDeriv, ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
  ring

/-- General solution `A cos kx + B sin kx` on the pendant edge `[0, ℓ]`. -/
def edgeWave (k : ℝ) (A B : ℂ) (x : ℝ) : ℂ :=
  A * Complex.cos ((k : ℂ) * x) + B * Complex.sin ((k : ℂ) * x)

/-- Its derivative. -/
def edgeWaveDeriv (k : ℝ) (A B : ℂ) (x : ℝ) : ℂ :=
  (k : ℂ) * (-A * Complex.sin ((k : ℂ) * x) + B * Complex.cos ((k : ℂ) * x))

theorem hasDerivAt_edgeWave (k : ℝ) (A B : ℂ) (x : ℝ) :
    HasDerivAt (edgeWave k A B) (edgeWaveDeriv k A B x) x := by
  have hl : HasDerivAt (fun z : ℂ => (k : ℂ) * z) (k : ℂ) (x : ℂ) := by
    simpa using (hasDerivAt_id (x : ℂ)).const_mul (k : ℂ)
  have h : HasDerivAt (fun z : ℂ => A * Complex.cos ((k : ℂ) * z) + B * Complex.sin ((k : ℂ) * z))
      (edgeWaveDeriv k A B x) (x : ℂ) := by
    refine ((hl.ccos.const_mul A).add (hl.csin.const_mul B)).congr_deriv ?_
    simp only [edgeWaveDeriv]
    ring
  exact h.comp_ofReal

theorem hasDerivAt_edgeWaveDeriv (k : ℝ) (A B : ℂ) (x : ℝ) :
    HasDerivAt (edgeWaveDeriv k A B) (-(k : ℂ) ^ 2 * edgeWave k A B x) x := by
  have hl : HasDerivAt (fun z : ℂ => (k : ℂ) * z) (k : ℂ) (x : ℂ) := by
    simpa using (hasDerivAt_id (x : ℂ)).const_mul (k : ℂ)
  have h : HasDerivAt
      (fun z : ℂ => (k : ℂ) * (-A * Complex.sin ((k : ℂ) * z) + B * Complex.cos ((k : ℂ) * z)))
      (-(k : ℂ) ^ 2 * edgeWave k A B x) (x : ℂ) := by
    refine (((hl.csin.const_mul (-A)).add (hl.ccos.const_mul B)).const_mul (k : ℂ)).congr_deriv ?_
    simp only [edgeWave]
    ring
  exact h.comp_ofReal

/-- The pendant field solves the free equation `φ'' = −k² φ`. -/
theorem edgeWave_deriv_deriv (k : ℝ) (A B : ℂ) (x : ℝ) :
    deriv (deriv (edgeWave k A B)) x = -(k : ℂ) ^ 2 * edgeWave k A B x := by
  have : deriv (edgeWave k A B) = edgeWaveDeriv k A B :=
    funext fun y => (hasDerivAt_edgeWave k A B y).deriv
  rw [this, (hasDerivAt_edgeWaveDeriv k A B x).deriv]

theorem edgeWave_zero (k : ℝ) (A B : ℂ) : edgeWave k A B 0 = A := by
  simp [edgeWave]

theorem deriv_edgeWave_zero (k : ℝ) (A B : ℂ) : deriv (edgeWave k A B) 0 = (k : ℂ) * B := by
  rw [(hasDerivAt_edgeWave k A B 0).deriv]
  simp [edgeWaveDeriv]

theorem edgeWave_apply_real (k ℓ : ℝ) (A B : ℂ) :
    edgeWave k A B ℓ = A * (Real.cos (k * ℓ) : ℂ) + B * (Real.sin (k * ℓ) : ℂ) := by
  simp [edgeWave]

/-! ## Vertex conditions (pinned statements) -/

/-- Kirchhoff–Neumann star: continuity at the vertex and zero total outgoing derivative. -/
def IsKirchhoffScattering (n : ℕ) (k : ℝ) (S : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ m : Fin n, (∀ j j' : Fin n, leadWave n k S m j 0 = leadWave n k S m j' 0) ∧
    ∑ j, deriv (leadWave n k S m j) 0 = 0

/-- `δ`-coupling of strength `α`: continuity and `∑ ψ_j'(0) = α ψ(0)`. -/
def IsDeltaScattering (n : ℕ) (α k : ℝ) (S : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ m : Fin n, (∀ j j' : Fin n, leadWave n k S m j 0 = leadWave n k S m j' 0) ∧
    ∑ j, deriv (leadWave n k S m j) 0 = (α : ℂ) * leadWave n k S m m 0

/-- Star with one pendant edge `[0, ℓ]`, Dirichlet at `ℓ`, Kirchhoff at the centre. -/
def IsPendantScattering (n : ℕ) (k ℓ : ℝ) (S : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ m : Fin n, ∃ A B : ℂ, edgeWave k A B ℓ = 0 ∧
    (∀ j : Fin n, leadWave n k S m j 0 = edgeWave k A B 0) ∧
    ∑ j, deriv (leadWave n k S m j) 0 + deriv (edgeWave k A B) 0 = 0

/-- `δ`-coupling coefficient `c = 2ik / (nik − α)`. -/
def deltaCoef (n : ℕ) (α k : ℝ) : ℂ := 2 * (k : ℂ) * I / ((n : ℂ) * k * I - α)

/-- Pendant-edge coefficient `c = 2i sin kℓ / (ni sin kℓ − cos kℓ)`. -/
def pendantCoef (n : ℕ) (k ℓ : ℝ) : ℂ :=
  2 * I * (Real.sin (k * ℓ) : ℂ) / ((n : ℂ) * I * (Real.sin (k * ℓ) : ℂ) - Real.cos (k * ℓ))

theorem deltaDen_ne_zero {n : ℕ} (hn : 0 < n) {k : ℝ} (hk : k ≠ 0) (α : ℝ) :
    (n : ℂ) * k * I - α ≠ 0 := by
  intro h
  have : (n : ℝ) * k = 0 := by simpa using congrArg Complex.im h
  rcases mul_eq_zero.mp this with h1 | h1
  · exact absurd (by exact_mod_cast h1 : n = 0) hn.ne'
  · exact hk h1

theorem pendantDen_ne_zero {n : ℕ} (hn : 0 < n) (θ : ℝ) :
    (n : ℂ) * I * (Real.sin θ : ℂ) - Real.cos θ ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im,
    Complex.sub_im, Complex.zero_re, Complex.zero_im] at hre him
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hco : Real.cos θ = 0 := by linarith
  have hs : Real.sin θ = 0 := by
    have : (n : ℝ) * Real.sin θ = 0 := by linarith
    rcases mul_eq_zero.mp this with h1 | h1
    · linarith
    · exact h1
  have := Real.sin_sq_add_cos_sq θ
  rw [hs, hco] at this
  norm_num at this

/-- Sum of `S j m` against the Kronecker column. -/
theorem sum_column_aux {n : ℕ} (m : Fin n) (v : ℂ) (S : Matrix (Fin n) (Fin n) ℂ)
    (hS : ∀ j, S j m = v - if j = m then 1 else 0) (z : ℂ) :
    ∑ j, z * (S j m - if j = m then 1 else 0) = z * ((n : ℂ) * v - 2) := by
  simp_rw [hS]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

theorem sum_deriv_leadWave_zero {n : ℕ} (k : ℝ) (m : Fin n) (v : ℂ)
    (S : Matrix (Fin n) (Fin n) ℂ) (hS : ∀ j, S j m = v - if j = m then 1 else 0) :
    ∑ j, deriv (leadWave n k S m j) 0 = (k : ℂ) * I * ((n : ℂ) * v - 2) := by
  simp only [deriv_leadWave_zero]
  exact sum_column_aux m v S hS _

/-! ## Forward problems: unique S-matrices -/

theorem isDeltaScattering_iff {n : ℕ} (hn : 0 < n) {k : ℝ} (hk : k ≠ 0) (α : ℝ)
    (S : Matrix (Fin n) (Fin n) ℂ) :
    IsDeltaScattering n α k S ↔ S = vertexS n (deltaCoef n α k) := by
  have hD := deltaDen_ne_zero hn hk α
  constructor
  · intro h
    ext j m
    obtain ⟨hc, hd⟩ := h m
    set v := 1 + S m m with hv
    have hS : ∀ j, S j m = v - if j = m then 1 else 0 := by
      intro j
      have := hc j m
      rw [leadWave_zero, leadWave_zero] at this
      by_cases h' : j = m
      · subst h'; simp [hv]
      · simp only [h', ite_false, ite_true] at this ⊢
        rw [hv]; linear_combination this
    rw [sum_deriv_leadWave_zero k m v S hS, leadWave_zero] at hd
    simp only [ite_true] at hd
    have hval : v = deltaCoef n α k := by
      unfold deltaCoef
      rw [eq_div_iff hD]
      rw [← hv] at hd
      linear_combination hd
    rw [hS j, vertexS_apply, hval]
  · rintro rfl m
    refine ⟨fun j j' => ?_, ?_⟩
    · simp only [leadWave_zero, vertexS_apply]; ring
    · have hS : ∀ j, vertexS n (deltaCoef n α k) j m =
          deltaCoef n α k - if j = m then 1 else 0 := fun j => vertexS_apply _ _ _ _
      rw [sum_deriv_leadWave_zero k m _ _ hS, leadWave_zero, vertexS_apply]
      simp only [ite_true]
      have hc : deltaCoef n α k * ((n : ℂ) * k * I - α) = 2 * (k : ℂ) * I := by
        unfold deltaCoef; rw [div_mul_cancel₀ _ hD]
      linear_combination hc

theorem isKirchhoffScattering_iff_delta (n : ℕ) (k : ℝ) (S : Matrix (Fin n) (Fin n) ℂ) :
    IsKirchhoffScattering n k S ↔ IsDeltaScattering n 0 k S := by
  simp [IsKirchhoffScattering, IsDeltaScattering]

theorem deltaCoef_zero {n : ℕ} (hn : 0 < n) {k : ℝ} (hk : k ≠ 0) :
    deltaCoef n 0 k = 2 / n := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  unfold deltaCoef
  field_simp
  simp [hk, hn.ne']

/-- The Kirchhoff star S-matrix is `(2/n) J − I`. -/
theorem isKirchhoffScattering_iff {n : ℕ} (hn : 0 < n) {k : ℝ} (hk : k ≠ 0)
    (S : Matrix (Fin n) (Fin n) ℂ) :
    IsKirchhoffScattering n k S ↔ S = vertexS n (2 / n) := by
  rw [isKirchhoffScattering_iff_delta, isDeltaScattering_iff hn hk, deltaCoef_zero hn hk]

/-- `k`-independence: leads of a Kirchhoff star carry no length/energy information. -/
theorem isKirchhoffScattering_iff_of_ne {n : ℕ} (hn : 0 < n) {k k' : ℝ} (hk : k ≠ 0)
    (hk' : k' ≠ 0) (S : Matrix (Fin n) (Fin n) ℂ) :
    IsKirchhoffScattering n k S ↔ IsKirchhoffScattering n k' S := by
  rw [isKirchhoffScattering_iff hn hk, isKirchhoffScattering_iff hn hk']

/-- The Kirchhoff S-matrix is an involution: `S² = I`. -/
theorem vertexS_kirchhoff_sq {n : ℕ} (hn : 0 < n) :
    vertexS n (2 / n) * vertexS n (2 / n) = 1 := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hS : (vertexS n (2 / n))ᴴ = vertexS n (2 / n) := by
    ext i j
    simp only [conjTranspose_apply, vertexS_apply]
    by_cases h : i = j
    · subst h; simp [star_sub]
    · simp [h, Ne.symm h]
  have hu : UnitaryCond n (2 / n) := by
    unfold UnitaryCond
    have hn'' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [show (2 / (n : ℂ)) = ((2 / (n : ℝ) : ℝ) : ℂ) by push_cast; rfl, normSq_ofReal,
      ofReal_re]
    field_simp
  have := vertexS_conjTranspose_mul_self hu
  rwa [hS] at this

theorem isPendantScattering_iff {n : ℕ} (hn : 0 < n) {k : ℝ} (hk : k ≠ 0) (ℓ : ℝ)
    (S : Matrix (Fin n) (Fin n) ℂ) :
    IsPendantScattering n k ℓ S ↔ S = vertexS n (pendantCoef n k ℓ) := by
  have hD := pendantDen_ne_zero hn (k * ℓ)
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  constructor
  · intro h
    ext j m
    obtain ⟨A, B, hℓ, hc, hd⟩ := h m
    have hS : ∀ j, S j m = A - if j = m then 1 else 0 := by
      intro j
      have := hc j
      rw [leadWave_zero, edgeWave_zero] at this
      linear_combination this
    rw [deriv_edgeWave_zero, sum_deriv_leadWave_zero k m A S hS] at hd
    rw [edgeWave_apply_real] at hℓ
    have hB : B = -I * ((n : ℂ) * A - 2) := by
      apply mul_left_cancel₀ hk'
      linear_combination hd
    have hval : A = pendantCoef n k ℓ := by
      unfold pendantCoef
      rw [eq_div_iff hD]
      rw [hB] at hℓ
      linear_combination (-1 : ℂ) * hℓ + 0 * I_sq
    rw [hS j, vertexS_apply, hval]
  · rintro rfl m
    set c := pendantCoef n k ℓ with hcdef
    refine ⟨c, -I * ((n : ℂ) * c - 2), ?_, fun j => ?_, ?_⟩
    · rw [edgeWave_apply_real]
      have hc : c * ((n : ℂ) * I * (Real.sin (k * ℓ) : ℂ) - Real.cos (k * ℓ)) =
          2 * I * (Real.sin (k * ℓ) : ℂ) := by
        rw [hcdef]; unfold pendantCoef; rw [div_mul_cancel₀ _ hD]
      linear_combination (-1 : ℂ) * hc
    · rw [leadWave_zero, edgeWave_zero, vertexS_apply]; ring
    · have hS : ∀ j, vertexS n c j m = c - if j = m then 1 else 0 := fun j => vertexS_apply _ _ _ _
      rw [deriv_edgeWave_zero, sum_deriv_leadWave_zero k m c _ hS]
      ring


/-! ## Unitarity and symmetry -/

theorem deltaCoef_unitaryCond {n : ℕ} (hn : 0 < n) {k : ℝ} (hk : k ≠ 0) (α : ℝ) :
    UnitaryCond n (deltaCoef n α k) := by
  unfold deltaCoef
  refine UnitaryCond.div (deltaDen_ne_zero hn hk α) ?_
  simp [normSq_apply]
  ring

theorem pendantCoef_unitaryCond {n : ℕ} (hn : 0 < n) (k ℓ : ℝ) :
    UnitaryCond n (pendantCoef n k ℓ) := by
  unfold pendantCoef
  refine UnitaryCond.div (pendantDen_ne_zero hn (k * ℓ)) ?_
  simp [normSq_apply, -ofReal_sin, -ofReal_cos]
  ring

/-- Unitary and symmetric: `S^H S = S S^H = I`, `Sᵀ = S`. -/
def IsUnitarySymmetric {n : ℕ} (S : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  Sᴴ * S = 1 ∧ S * Sᴴ = 1 ∧ Sᵀ = S

theorem vertexS_isUnitarySymmetric {n : ℕ} {c : ℂ} (h : UnitaryCond n c) :
    IsUnitarySymmetric (vertexS n c) :=
  ⟨vertexS_conjTranspose_mul_self h, vertexS_mul_conjTranspose h, vertexS_transpose n c⟩

theorem isDeltaScattering_isUnitarySymmetric {n : ℕ} (hn : 0 < n) {k : ℝ} (hk : k ≠ 0) {α : ℝ}
    {S : Matrix (Fin n) (Fin n) ℂ} (h : IsDeltaScattering n α k S) : IsUnitarySymmetric S := by
  rw [(isDeltaScattering_iff hn hk α S).mp h]
  exact vertexS_isUnitarySymmetric (deltaCoef_unitaryCond hn hk α)

theorem isKirchhoffScattering_isUnitarySymmetric {n : ℕ} (hn : 0 < n) {k : ℝ} (hk : k ≠ 0)
    {S : Matrix (Fin n) (Fin n) ℂ} (h : IsKirchhoffScattering n k S) : IsUnitarySymmetric S :=
  isDeltaScattering_isUnitarySymmetric hn hk ((isKirchhoffScattering_iff_delta n k S).mp h)

theorem isPendantScattering_isUnitarySymmetric {n : ℕ} (hn : 0 < n) {k : ℝ} (hk : k ≠ 0)
    {ℓ : ℝ} {S : Matrix (Fin n) (Fin n) ℂ} (h : IsPendantScattering n k ℓ S) :
    IsUnitarySymmetric S := by
  rw [(isPendantScattering_iff hn hk ℓ S).mp h]
  exact vertexS_isUnitarySymmetric (pendantCoef_unitaryCond hn k ℓ)

/-! ## Inverse problems -/

/-- Explicit recovery of the vertex strength from one diagonal entry of `S(k)`. -/
theorem delta_strength_eq {n : ℕ} (hn : 0 < n) {k : ℝ} (hk : k ≠ 0) {α : ℝ}
    {S : Matrix (Fin n) (Fin n) ℂ} (h : IsDeltaScattering n α k S) :
    (α : ℂ) = (n : ℂ) * k * I - 2 * (k : ℂ) * I / (S ⟨0, hn⟩ ⟨0, hn⟩ + 1) := by
  have hD := deltaDen_ne_zero hn hk α
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  rw [(isDeltaScattering_iff hn hk α S).mp h, vertexS_apply]
  simp only [ite_true, sub_add_cancel]
  have hc : deltaCoef n α k * ((n : ℂ) * k * I - α) = 2 * (k : ℂ) * I := by
    unfold deltaCoef; rw [div_mul_cancel₀ _ hD]
  have hc0 : deltaCoef n α k ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hc
    exact (mul_ne_zero (mul_ne_zero two_ne_zero hk') I_ne_zero) hc.symm
  rw [← hc, mul_div_cancel_left₀ _ hc0]
  ring

theorem delta_strength_unique {n : ℕ} (hn : 0 < n) {k : ℝ} (hk : k ≠ 0) {α α' : ℝ}
    {S : Matrix (Fin n) (Fin n) ℂ} (h : IsDeltaScattering n α k S)
    (h' : IsDeltaScattering n α' k S) : α = α' := by
  have := (delta_strength_eq hn hk h).trans (delta_strength_eq hn hk h').symm
  exact_mod_cast this

/-- `c(ℓ) = c(ℓ')` iff `k ℓ − k ℓ' ∈ π ℤ`. -/
theorem pendantCoef_eq_iff {n : ℕ} (hn : 0 < n) (k ℓ ℓ' : ℝ) :
    pendantCoef n k ℓ = pendantCoef n k ℓ' ↔ ∃ z : ℤ, (z : ℝ) * Real.pi = k * ℓ - k * ℓ' := by
  rw [← Real.sin_eq_zero_iff]
  unfold pendantCoef
  rw [div_eq_div_iff (pendantDen_ne_zero hn _) (pendantDen_ne_zero hn _), Real.sin_sub]
  constructor
  · intro h
    have h2 : (2 * I) * ((Real.sin (k * ℓ) * Real.cos (k * ℓ') -
        Real.cos (k * ℓ) * Real.sin (k * ℓ') : ℝ) : ℂ) = 0 := by
      rw [ofReal_sub, ofReal_mul, ofReal_mul]
      linear_combination -h
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact absurd h3 (mul_ne_zero two_ne_zero I_ne_zero)
    · exact_mod_cast h3
  · intro h
    have h3 : ((Real.sin (k * ℓ) * Real.cos (k * ℓ') -
        Real.cos (k * ℓ) * Real.sin (k * ℓ') : ℝ) : ℂ) = 0 := by exact_mod_cast h
    rw [ofReal_sub, ofReal_mul, ofReal_mul] at h3
    linear_combination (-2 * I) * h3

/-- `c = 0` (total reflection `S = −I`) exactly at the Dirichlet resonances `kℓ ∈ πℤ`. -/
theorem pendantCoef_eq_zero_iff {n : ℕ} (hn : 0 < n) (k ℓ : ℝ) :
    pendantCoef n k ℓ = 0 ↔ Real.sin (k * ℓ) = 0 := by
  unfold pendantCoef
  rw [div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · rcases mul_eq_zero.mp h with h1 | h1
      · exact absurd h1 (mul_ne_zero two_ne_zero I_ne_zero)
      · exact_mod_cast h1
    · exact absurd h (pendantDen_ne_zero hn _)
  · intro h
    left
    simp [h]

theorem pendantCoef_eq_of_isPendantScattering {n : ℕ} (hn : 0 < n) {k : ℝ} (hk : k ≠ 0)
    {ℓ ℓ' : ℝ} {S : Matrix (Fin n) (Fin n) ℂ} (h : IsPendantScattering n k ℓ S)
    (h' : IsPendantScattering n k ℓ' S) : pendantCoef n k ℓ = pendantCoef n k ℓ' :=
  vertexS_injective hn (((isPendantScattering_iff hn hk ℓ S).mp h).symm.trans
    ((isPendantScattering_iff hn hk ℓ' S).mp h'))

/-- Single-frequency length recovery under an a-priori bound: `ℓ, ℓ' ∈ [0, L]`, `k L < π`. -/
theorem pendant_length_unique {n : ℕ} (hn : 0 < n) {k L ℓ ℓ' : ℝ} (hk : 0 < k)
    (hkL : k * L < Real.pi) (hℓ : ℓ ∈ Set.Icc 0 L) (hℓ' : ℓ' ∈ Set.Icc 0 L)
    {S : Matrix (Fin n) (Fin n) ℂ} (h : IsPendantScattering n k ℓ S)
    (h' : IsPendantScattering n k ℓ' S) : ℓ = ℓ' := by
  obtain ⟨z, hz⟩ := (pendantCoef_eq_iff hn k ℓ ℓ').mp
    (pendantCoef_eq_of_isPendantScattering hn hk.ne' h h')
  have hπ := Real.pi_pos
  have hup : (z : ℝ) * Real.pi < 1 * Real.pi := by
    rw [hz]; nlinarith [hℓ.1, hℓ.2, hℓ'.1, hℓ'.2]
  have hlo : (-1 : ℝ) * Real.pi < (z : ℝ) * Real.pi := by
    rw [hz]; nlinarith [hℓ.1, hℓ.2, hℓ'.1, hℓ'.2]
  have h1 : (z : ℝ) < 1 := lt_of_mul_lt_mul_right hup hπ.le
  have h2 : (-1 : ℝ) < z := lt_of_mul_lt_mul_right hlo hπ.le
  have hz0 : z = 0 := by
    have : z < 1 := by exact_mod_cast h1
    have : -1 < z := by exact_mod_cast h2
    omega
  rw [hz0] at hz
  simp only [Int.cast_zero, zero_mul] at hz
  have : k * (ℓ - ℓ') = 0 := by linarith
  rcases mul_eq_zero.mp this with h3 | h3
  · exact absurd h3 hk.ne'
  · linarith

/-- Sharp single-frequency ambiguity: `ℓ` and `ℓ + π / k` give the same `S(k)`. -/
theorem isPendantScattering_add_pi_div {n : ℕ} (hn : 0 < n) {k : ℝ} (hk : k ≠ 0) (ℓ : ℝ)
    (S : Matrix (Fin n) (Fin n) ℂ) :
    IsPendantScattering n k ℓ S ↔ IsPendantScattering n k (ℓ + Real.pi / k) S := by
  rw [isPendantScattering_iff hn hk, isPendantScattering_iff hn hk]
  have : pendantCoef n k ℓ = pendantCoef n k (ℓ + Real.pi / k) := by
    refine (pendantCoef_eq_iff hn k _ _).mpr ⟨-1, ?_⟩
    field_simp
    push_cast
    ring
  rw [this]

/-- Multi-frequency length recovery: the S-matrices at all `k > 0` determine `ℓ ≥ 0`. -/
theorem pendant_length_unique_allK {n : ℕ} (hn : 0 < n) {ℓ ℓ' : ℝ} (hℓ : 0 ≤ ℓ) (hℓ' : 0 ≤ ℓ')
    (S : ℝ → Matrix (Fin n) (Fin n) ℂ)
    (h : ∀ k : ℝ, 0 < k → IsPendantScattering n k ℓ (S k))
    (h' : ∀ k : ℝ, 0 < k → IsPendantScattering n k ℓ' (S k)) : ℓ = ℓ' := by
  set L := max ℓ ℓ' with hL
  have hL0 : 0 ≤ L := le_trans hℓ (le_max_left _ _)
  have hπ := Real.pi_pos
  set k := Real.pi / (2 * (L + 1)) with hkdef
  have hk : 0 < k := by positivity
  have hkL : k * L < Real.pi := by
    rw [hkdef, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  exact pendant_length_unique hn hk hkL ⟨hℓ, le_max_left _ _⟩ ⟨hℓ', le_max_right _ _⟩
    (h k hk) (h' k hk)

/-! ## Headline -/

/-- **Quantum star-graph inverse scattering (honest scope).** (1) the Kirchhoff star S-matrix is
`(2/n) J − I` for every `k ≠ 0`; (2) one `S(k)` determines a vertex `δ`-strength; (3) one `S(k)`
with `k L < π` determines a pendant length `ℓ ∈ [0, L]`; (4) the single-frequency ambiguity
`ℓ ↦ ℓ + π/k` is sharp; (5) all these S-matrices are unitary and symmetric. -/
theorem quantumMetricGraphInverseScattering1D :
    (∀ (n : ℕ), 0 < n → ∀ k : ℝ, k ≠ 0 → ∀ S : Matrix (Fin n) (Fin n) ℂ,
      IsKirchhoffScattering n k S ↔ S = vertexS n (2 / n)) ∧
    (∀ (n : ℕ), 0 < n → ∀ k : ℝ, k ≠ 0 → ∀ α α' : ℝ, ∀ S : Matrix (Fin n) (Fin n) ℂ,
      IsDeltaScattering n α k S → IsDeltaScattering n α' k S → α = α') ∧
    (∀ (n : ℕ), 0 < n → ∀ k L ℓ ℓ' : ℝ, 0 < k → k * L < Real.pi → ℓ ∈ Set.Icc 0 L →
      ℓ' ∈ Set.Icc 0 L → ∀ S : Matrix (Fin n) (Fin n) ℂ,
      IsPendantScattering n k ℓ S → IsPendantScattering n k ℓ' S → ℓ = ℓ') ∧
    (∀ (n : ℕ), 0 < n → ∀ k : ℝ, k ≠ 0 → ∀ ℓ : ℝ, ∀ S : Matrix (Fin n) (Fin n) ℂ,
      IsPendantScattering n k ℓ S ↔ IsPendantScattering n k (ℓ + Real.pi / k) S) ∧
    (∀ (n : ℕ), 0 < n → ∀ k : ℝ, k ≠ 0 → ∀ α ℓ : ℝ, ∀ S : Matrix (Fin n) (Fin n) ℂ,
      (IsDeltaScattering n α k S → IsUnitarySymmetric S) ∧
      (IsPendantScattering n k ℓ S → IsUnitarySymmetric S)) :=
  ⟨fun _ hn _ hk S => isKirchhoffScattering_iff hn hk S,
   fun _ hn _ hk _ _ _ h h' => delta_strength_unique hn hk h h',
   fun _ hn _ _ _ _ hk hkL hℓ hℓ' _ h h' => pendant_length_unique hn hk hkL hℓ hℓ' h h',
   fun _ hn _ hk ℓ S => isPendantScattering_add_pi_div hn hk ℓ S,
   fun _ hn _ hk _ _ _ => ⟨isDeltaScattering_isUnitarySymmetric hn hk,
     isPendantScattering_isUnitarySymmetric hn hk⟩⟩

end MathlibExt.Analysis.Scattering.QuantumMetricGraphInverseScattering1D
