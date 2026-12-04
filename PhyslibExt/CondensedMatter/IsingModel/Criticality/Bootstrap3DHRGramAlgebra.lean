/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DRadialPositivityReduction

/-!
# The `d = 3` descendant Gram matrix (Hogervorst–Rychkov, first rung)

`Bootstrap3DRadialPositivityReduction` writes the remaining input of the 3D bootstrap PDE route
as `HRRadialGram ℓ`: radial-quantization data `RadialGramData` with Legendre coefficients
`B_{n,j} = vᵀ G⁻¹ v` for **some** positive definite matrices `G`. This module builds the actual
Gram matrices of the conformal Verma module in `d = 3` from the algebra and ties `G` to them.

* `mDual`, `kDual`, `vermaGram`: the inner product of the descendants `P_{w₁} ⋯ P_{wₙ} |a⟩`,
  from `[K_μ, P_ν] = 2 (δ_{μν} D - M_{μν})`, `[D, P_ρ] = P_ρ`,
  `[M_{μν}, P_ρ] = δ_{νρ} P_μ - δ_{μρ} P_ν`, `K_μ |a⟩ = 0`, `D |a⟩ = Δ |a⟩` and
  `M_{μν} |b⟩ = ∑_a S_{μν, ab} |a⟩`. The bra of `μ :: w` is `⟨w| K_μ`, so
  `vermaGram (μ :: w) a = kDual μ (vermaGram w a)` and every entry is a polynomial in `Δ`.
* Checks that this is the right object. `gram_level_one`: `2 (Δ δ_{μν} δ_{ab} - S_{μν,ab})`.
  `gram_level_two_scalar`: `4Δ ((Δ + 1)(δ_{μρ} δ_{νσ} + δ_{μσ} δ_{νρ}) - δ_{μν} δ_{ρσ})`.
  `gram_PsqNorm`: `‖P² |Δ⟩‖² = 24 Δ (Δ - 1/2)`, so the Gram form reproduces the scalar unitarity
  bound `Δ ≥ (d - 2)/2 = 1/2` (`half_le_of_PsqNorm_nonneg`). `gram_vector_trace`: for a spin-1
  primary the level-1 state `P_μ |μ⟩` has norm `6 (Δ - 2)`, the spin-1 bound `Δ ≥ ℓ + 1 = 2`
  (`two_le_of_vector_trace_nonneg`).
* `fullGram`, `gramMatrix E = Eᵀ (fullGram) E`: the Gram matrix of any finite family of level-`n`
  states (columns of `E`). `gramMatrix_mul`: a change of basis `E ↦ E A` gives `Aᵀ G A`.
* `hrB E ω = vᵀ G⁻¹ v` with `v = Eᵀ ω` (the overlaps of the family with the external state `ω`).
  `hrB_mul`: **`B_{n,j}` does not depend on the descendant basis** (any invertible `A`), so it is
  a function of the level-`n` spin-`j` subspace, as the radial-quantization projector requires.
* `tensorS ℓ`: the spin-`ℓ` primary as symmetric traceless tensors (`IsSymTraceless`) inside
  `(ℂ³)^{⊗ℓ}` (real form), `M` acting factorwise.
* `VermaGramData Δ ℓ`: the Hogervorst–Rychkov data with `G` **pinned** to `gramMatrix` of an
  explicit, linearly independent family of Verma states (sorted words, spin-`ℓ` primary part)
  and `v = Eᵀ ω`. `VermaGramData.toRadialGramData`: with the Gram matrices positive definite it
  is `RadialGramData` of #99, with `vermaGram` the Verma Gram matrix and `overlap = Eᵀ ω`.
* Named Props: `VermaGramPositive Δ ℓ` (**P39-C2**: no null or negative-norm states in the
  spin-`ℓ` Verma module, i.e. every linearly independent family of reduced states has positive
  definite Gram matrix) and `HRVermaCompleteness ℓ` (existence of the data: the block's Legendre
  coefficients are `vᵀ G⁻¹ v` for Verma bases). `hrRadialGram_of_verma` /
  `radialGegenbauerPositivity_of_verma` / `bootstrap3d_ising_lambda7_verma_gap_and_nu_bound`.
* `not_vermaGramPositive_scalar`: `VermaGramPositive Δ 0` is **false** for `0 < Δ < 1/2` (the
  `P²` state has negative norm), so the C2 Prop is not vacuous and its unitarity hypothesis is
  needed.

## What is and is not proved

Proved, no hypothesis: the Gram algebra, the closed forms above, basis independence of `B`, the
bridge to `RadialGramData`. Not proved: positivity (`VermaGramPositive`, P39-C2), and that the
block's coefficients are `vᵀ G⁻¹ v` with `ω` the three-point overlap of the external pair
(`HRVermaCompleteness`; `ω` is a field of the data here, not computed from the three-point
function). Hermiticity of `vermaGram` in general is part of C2 (`PosDef` includes it).
-/

@[expose] public section

open Set Filter Topology BigOperators Matrix

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open StatMech.Ising.Criticality.Bootstrap

noncomputable section

/-! ## A. The Gram form from the commutation relations -/

section Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `f (M_{μν} P_w |b⟩)` for a functional `f` on basis states `P_u |d⟩`, from
`[M_{μν}, P_ρ] = δ_{νρ} P_μ - δ_{μρ} P_ν` and `M_{μν} |b⟩ = ∑_a S_{μν,ab} |a⟩`. -/
def mDual (S : Fin 3 → Fin 3 → ι → ι → ℝ) (μ ν : Fin 3) :
    (List (Fin 3) → ι → ℝ) → List (Fin 3) → ι → ℝ
  | f, [], b => ∑ a, S μ ν a b * f [] a
  | f, ρ :: w, b =>
      (if ν = ρ then f (μ :: w) b else 0) - (if μ = ρ then f (ν :: w) b else 0) +
        mDual S μ ν (fun u d => f (ρ :: u) d) w b

/-- `f (K_μ P_w |b⟩)`, from `K_μ P_ρ X = [K_μ, P_ρ] X + P_ρ K_μ X`,
`[K_μ, P_ρ] = 2 (δ_{μρ} D - M_{μρ})`, `D X = (Δ + |X|) X` and `K_μ |b⟩ = 0`. -/
def kDual (Δ : ℝ) (S : Fin 3 → Fin 3 → ι → ι → ℝ) (μ : Fin 3) :
    (List (Fin 3) → ι → ℝ) → List (Fin 3) → ι → ℝ
  | _, [], _ => 0
  | f, ρ :: w, b =>
      (if μ = ρ then 2 * (Δ + w.length) * f w b else 0) - 2 * mDual S μ ρ f w b +
        kDual Δ S μ (fun u d => f (ρ :: u) d) w b

/-- The Verma-module inner product `⟨P_x a | P_w b⟩`: the bra of `μ :: x` is `⟨x| K_μ`, and the
primaries `|a⟩` are orthonormal. -/
def vermaGram (Δ : ℝ) (S : Fin 3 → Fin 3 → ι → ι → ℝ) : List (Fin 3) → ι → List (Fin 3) → ι → ℝ
  | [], a => fun w b => if w = [] ∧ a = b then 1 else 0
  | μ :: x, a => kDual Δ S μ (vermaGram Δ S x a)

/-- **Level one:** `⟨a| K_μ P_ν |b⟩ = 2 (Δ δ_{μν} δ_{ab} - S_{μν,ab})`. -/
theorem gram_level_one (Δ : ℝ) (S : Fin 3 → Fin 3 → ι → ι → ℝ) (μ ν : Fin 3) (a b : ι) :
    vermaGram Δ S [μ] a [ν] b =
      2 * (Δ * (if μ = ν then 1 else 0) * (if a = b then 1 else 0) - S μ ν a b) := by
  simp only [vermaGram, kDual, mDual, List.length_nil, Nat.cast_zero, add_zero, true_and]
  rw [Finset.sum_eq_single a (fun c _ hc => by simp [Ne.symm hc]) (by simp)]
  split_ifs <;> simp_all [mul_sub]

/-- The primary has zero spin (`S = 0`). -/
def IsScalarRep (S : Fin 3 → Fin 3 → ι → ι → ℝ) : Prop := ∀ μ ν a b, S μ ν a b = 0

/-- **Level two, scalar primary:**
`⟨a| K_ν K_μ P_ρ P_σ |b⟩ = 4Δ ((Δ + 1)(δ_{μρ} δ_{νσ} + δ_{μσ} δ_{νρ}) - δ_{μν} δ_{ρσ}) δ_{ab}`. -/
theorem gram_level_two_scalar (Δ : ℝ) {S : Fin 3 → Fin 3 → ι → ι → ℝ} (hS : IsScalarRep S)
    (μ ν ρ σ : Fin 3) (a b : ι) :
    vermaGram Δ S [μ, ν] a [ρ, σ] b =
      4 * Δ * ((Δ + 1) * ((if μ = ρ then 1 else 0) * (if ν = σ then 1 else 0) +
        (if μ = σ then 1 else 0) * (if ν = ρ then 1 else 0)) -
        (if μ = ν then 1 else 0) * (if ρ = σ then 1 else 0)) * (if a = b then 1 else 0) := by
  have h0 : ∀ (μ ν : Fin 3) (f : List (Fin 3) → ι → ℝ) (b : ι), mDual S μ ν f [] b = 0 := by
    intro μ ν f b
    simp [mDual, hS _ _ _ _]
  have h1 : ∀ x y : Fin 3, vermaGram Δ S [x] a [y] b =
      2 * Δ * (if x = y then 1 else 0) * (if a = b then 1 else 0) := by
    intro x y
    rw [gram_level_one, hS]
    ring
  have e : vermaGram Δ S [μ, ν] a [ρ, σ] b =
      (if μ = ρ then 2 * (Δ + 1) * vermaGram Δ S [ν] a [σ] b else 0) -
        2 * ((if ρ = σ then vermaGram Δ S [ν] a [μ] b else 0) -
          (if μ = σ then vermaGram Δ S [ν] a [ρ] b else 0)) +
        (if μ = σ then 2 * Δ * vermaGram Δ S [ν] a [ρ] b else 0) := by
    have hS' : ∀ μ ν a b, S μ ν a b = 0 := hS
    simp only [vermaGram, kDual, mDual, hS', zero_mul, Finset.sum_const_zero, List.length_cons,
      List.length_nil, mul_zero, sub_zero, add_zero]
    push_cast
    ring_nf
  simp only [e, h1]
  fin_cases μ <;> fin_cases ν <;> fin_cases ρ <;> fin_cases σ <;> norm_num <;> split_ifs <;> ring

/-- The Gram form at level two respects `[P_ρ, P_σ] = 0` (scalar primary). -/
theorem gram_level_two_scalar_comm (Δ : ℝ) {S : Fin 3 → Fin 3 → ι → ι → ℝ} (hS : IsScalarRep S)
    (μ ν ρ σ : Fin 3) (a b : ι) :
    vermaGram Δ S [μ, ν] a [ρ, σ] b = vermaGram Δ S [μ, ν] a [σ, ρ] b := by
  rw [gram_level_two_scalar Δ hS, gram_level_two_scalar Δ hS]
  simp_rw [@eq_comm _ σ ρ]
  ring

/-- **`‖P² |Δ⟩‖² = 24 Δ (Δ - 1/2)`** for a scalar primary in `d = 3`
(`8 d Δ (Δ - (d - 2)/2)`), with `P² = ∑_μ P_μ P_μ`. -/
theorem gram_PsqNorm (Δ : ℝ) {S : Fin 3 → Fin 3 → ι → ι → ℝ} (hS : IsScalarRep S) (a : ι) :
    ∑ μ : Fin 3, ∑ ρ : Fin 3, vermaGram Δ S [μ, μ] a [ρ, ρ] a = 24 * Δ * (Δ - 1 / 2) := by
  simp only [gram_level_two_scalar Δ hS, Fin.sum_univ_three]
  norm_num
  ring

/-- The scalar unitarity bound from the Gram form: a nonnegative `‖P² |Δ⟩‖²` with `Δ > 0`
forces `Δ ≥ 1/2`. -/
theorem half_le_of_PsqNorm_nonneg {Δ : ℝ} {S : Fin 3 → Fin 3 → ι → ι → ℝ} (hS : IsScalarRep S)
    (a : ι) (hΔ : 0 < Δ) (h : 0 ≤ ∑ μ : Fin 3, ∑ ρ : Fin 3, vermaGram Δ S [μ, μ] a [ρ, ρ] a) :
    1 / 2 ≤ Δ := by
  rw [gram_PsqNorm Δ hS] at h
  nlinarith

/-- The vector representation: `S_{μν,ab} = δ_{μa} δ_{νb} - δ_{μb} δ_{νa}` (how `P_ρ` itself
transforms). -/
def vectorS (μ ν a b : Fin 3) : ℝ :=
  (if μ = a ∧ ν = b then 1 else 0) - (if μ = b ∧ ν = a then 1 else 0)

/-- **Spin one, level one:** `‖∑_μ P_μ |μ⟩‖² = 6 (Δ - 2)` (the divergence of a spin-1 primary). -/
theorem gram_vector_trace (Δ : ℝ) :
    ∑ μ : Fin 3, ∑ ν : Fin 3, vermaGram Δ vectorS [μ] μ [ν] ν = 6 * (Δ - 2) := by
  simp only [gram_level_one, vectorS, Fin.sum_univ_three]
  norm_num
  ring

/-- The spin-1 unitarity bound `Δ ≥ ℓ + 1 = 2` from the Gram form. -/
theorem two_le_of_vector_trace_nonneg {Δ : ℝ}
    (h : 0 ≤ ∑ μ : Fin 3, ∑ ν : Fin 3, vermaGram Δ vectorS [μ] μ [ν] ν) : 2 ≤ Δ := by
  rw [gram_vector_trace] at h
  linarith

end Algebra

/-! ## B. Gram matrices of families of states and basis independence of `B_{n,j}` -/

section GramMatrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Basis labels of level `n`: a word `P_{w 0} ⋯ P_{w (n-1)}` and a primary component. -/
abbrev VState (ι : Type*) (n : ℕ) := (Fin n → Fin 3) × ι

/-- The Gram form on all level-`n` word states. -/
def fullGram (Δ : ℝ) (S : Fin 3 → Fin 3 → ι → ι → ℝ) (n : ℕ) :
    Matrix (VState ι n) (VState ι n) ℝ :=
  Matrix.of fun p q => vermaGram Δ S (List.ofFn p.1) p.2 (List.ofFn q.1) q.2

/-- The Gram matrix of the family of level-`n` states given by the columns of `E`. -/
def gramMatrix (Δ : ℝ) (S : Fin 3 → Fin 3 → ι → ι → ℝ) {n k : ℕ}
    (E : Matrix (VState ι n) (Fin k) ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Eᵀ * fullGram Δ S n * E

/-- Entries of the Gram matrix of a family. -/
theorem gramMatrix_apply (Δ : ℝ) (S : Fin 3 → Fin 3 → ι → ι → ℝ) {n k : ℕ}
    (E : Matrix (VState ι n) (Fin k) ℝ) (i j : Fin k) :
    gramMatrix Δ S E i j = ∑ p, ∑ q, E p i * fullGram Δ S n p q * E q j := by
  simp only [gramMatrix, Matrix.mul_apply, transpose_apply, Finset.sum_mul]
  exact Finset.sum_comm

/-- Change of basis: the family `E A` has Gram matrix `Aᵀ G A`. -/
theorem gramMatrix_mul (Δ : ℝ) (S : Fin 3 → Fin 3 → ι → ι → ℝ) {n k : ℕ}
    (E : Matrix (VState ι n) (Fin k) ℝ) (A : Matrix (Fin k) (Fin k) ℝ) :
    gramMatrix Δ S (E * A) = Aᵀ * gramMatrix Δ S E * A := by
  simp only [gramMatrix, transpose_mul, Matrix.mul_assoc]

/-- The Hogervorst–Rychkov coefficient of the family `E` against the external state `ω`:
`vᵀ G⁻¹ v` with `v = Eᵀ ω` the overlaps and `G` the Gram matrix. -/
def hrB (Δ : ℝ) (S : Fin 3 → Fin 3 → ι → ι → ℝ) {n k : ℕ} (E : Matrix (VState ι n) (Fin k) ℝ)
    (ω : VState ι n → ℝ) : ℝ :=
  (Eᵀ *ᵥ ω) ⬝ᵥ ((gramMatrix Δ S E)⁻¹ *ᵥ (Eᵀ *ᵥ ω))

/-- `vᵀ G⁻¹ v` is invariant under `G ↦ Aᵀ G A`, `v ↦ Aᵀ v` for invertible `A`. -/
theorem quadInv_congr {k : ℕ} (G A : Matrix (Fin k) (Fin k) ℝ) (hA : IsUnit A.det)
    (v : Fin k → ℝ) :
    (Aᵀ *ᵥ v) ⬝ᵥ ((Aᵀ * G * A)⁻¹ *ᵥ (Aᵀ *ᵥ v)) = v ⬝ᵥ (G⁻¹ *ᵥ v) := by
  have hAt : IsUnit Aᵀ.det := by rwa [det_transpose]
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, mulVec_mulVec, Matrix.mul_assoc,
    Matrix.mul_assoc, nonsing_inv_mul _ hAt, Matrix.mul_one, dotProduct_mulVec,
    mulVec_transpose, vecMul_vecMul, ← Matrix.mul_assoc, mul_nonsing_inv _ hA, Matrix.one_mul,
    ← dotProduct_mulVec]

/-- **`B_{n,j}` is basis independent:** replacing the family `E` by `E A` with `A` invertible
leaves `vᵀ G⁻¹ v` unchanged (the overlaps transform as `Aᵀ v`, the Gram matrix as `Aᵀ G A`). -/
theorem hrB_mul (Δ : ℝ) (S : Fin 3 → Fin 3 → ι → ι → ℝ) {n k : ℕ}
    (E : Matrix (VState ι n) (Fin k) ℝ) (A : Matrix (Fin k) (Fin k) ℝ) (hA : IsUnit A.det)
    (ω : VState ι n → ℝ) : hrB Δ S (E * A) ω = hrB Δ S E ω := by
  unfold hrB
  rw [gramMatrix_mul, transpose_mul, ← mulVec_mulVec]
  exact quadInv_congr _ A hA _

/-- `B ≥ 0` when the Gram matrix of the family is positive definite. -/
theorem hrB_nonneg (Δ : ℝ) (S : Fin 3 → Fin 3 → ι → ι → ℝ) {n k : ℕ}
    (E : Matrix (VState ι n) (Fin k) ℝ) (hE : (gramMatrix Δ S E).PosDef)
    (ω : VState ι n → ℝ) : 0 ≤ hrB Δ S E ω :=
  dotProduct_inv_mulVec_nonneg _ hE _

end GramMatrix

/-! ## C. The spin-`ℓ` primary -/

section Spin

/-- `M_{μν}` on `ℓ`-index tensors, acting on each factor by `vectorS`. -/
def tensorS (ℓ : ℕ) (μ ν : Fin 3) (a b : Fin ℓ → Fin 3) : ℝ :=
  ∑ k : Fin ℓ, if ∀ i, i ≠ k → a i = b i then vectorS μ ν (a k) (b k) else 0

/-- The spin-`0` tensor representation is scalar. -/
theorem isScalarRep_tensorS_zero : IsScalarRep (tensorS 0) := by
  intro μ ν a b
  simp [tensorS]

/-- A primary component function lies in the spin-`ℓ` irreducible: symmetric, traceless. -/
def IsSymTraceless {ℓ : ℕ} (f : (Fin ℓ → Fin 3) → ℝ) : Prop :=
  (∀ σ : Equiv.Perm (Fin ℓ), ∀ a, f (a ∘ σ) = f a) ∧
    ∀ i j : Fin ℓ, i ≠ j → ∀ a, ∑ c : Fin 3, f (Function.update (Function.update a i c) j c) = 0

/-- A reduced spin-`ℓ` Verma family at level `n`: supported on sorted words (a basis of the
commuting `P`'s), with spin-`ℓ` primary part. -/
def IsReducedFamily {ℓ n k : ℕ} (E : Matrix (VState (Fin ℓ → Fin 3) n) (Fin k) ℝ) : Prop :=
  (∀ w a i, ¬ Monotone w → E (w, a) i = 0) ∧ ∀ w i, IsSymTraceless fun a => E (w, a) i

end Spin

/-! ## D. Pinning `RadialGramData` to the Verma Gram matrices -/

section Bridge

/-- **Named Prop (P39-C2): unitarity of the spin-`ℓ` Verma module in `d = 3`.** Every linearly
independent reduced family of level-`n` states has positive definite Gram matrix. Not proved
here; `not_vermaGramPositive_scalar` shows it fails below the unitarity bound. -/
def VermaGramPositive (Δ : ℝ) (ℓ : ℕ) : Prop :=
  ∀ (n k : ℕ) (E : Matrix (VState (Fin ℓ → Fin 3) n) (Fin k) ℝ), IsReducedFamily E →
    LinearIndependent ℝ Eᵀ → (gramMatrix Δ (tensorS ℓ) E).PosDef

/-- **Hogervorst–Rychkov data on the Verma module:** a formal block whose level-`n`
Legendre coefficients are `B_{n,j} = vᵀ G⁻¹ v` with `G` the Verma Gram matrix of an explicit
reduced, linearly independent family `basis n j` and `v = (basis n j)ᵀ ω_n`. -/
structure VermaGramData (Δ : ℝ) (ℓ : ℕ) where
  /-- The formal block. -/
  block : CasimirFormalBlock Δ ℓ
  /-- Normalisation `levelSum 0 > 0`. -/
  levelSum_pos : 0 < block.levelSum 0
  /-- Number of level-`n`, degree-`j` states. -/
  dim : ℕ → ℕ → ℕ
  /-- The level-`n`, degree-`j` family (columns). -/
  basis : ∀ n j, Matrix (VState (Fin ℓ → Fin 3) n) (Fin (dim n j)) ℝ
  /-- Sorted words and spin-`ℓ` primary part. -/
  basis_reduced : ∀ n j, IsReducedFamily (basis n j)
  /-- Linear independence. -/
  basis_indep : ∀ n j, LinearIndependent ℝ (basis n j)ᵀ
  /-- The external state at level `n` (its components on word states). -/
  ext : ∀ n : ℕ, VState (Fin ℓ → Fin 3) n → ℝ
  /-- Completeness: the Legendre coefficients are `vᵀ G⁻¹ v`. -/
  row : ∀ (n : ℕ) (m : ℤ), block.a n m =
    ∑ j ∈ Finset.range (ℓ + n + 1), hrB Δ (tensorS ℓ) (basis n j) (ext n) * legCoeff j m

/-- With positive definite Verma Gram matrices, `VermaGramData` is `RadialGramData` of #99 with
`vermaGram` the Verma Gram matrix and `overlap = Eᵀ ω`. -/
def VermaGramData.toRadialGramData {Δ : ℝ} {ℓ : ℕ} (D : VermaGramData Δ ℓ)
    (hpos : ∀ n j, (gramMatrix Δ (tensorS ℓ) (D.basis n j)).PosDef) : RadialGramData Δ ℓ where
  block := D.block
  levelSum_pos := D.levelSum_pos
  dim := D.dim
  gram := fun n j => gramMatrix Δ (tensorS ℓ) (D.basis n j)
  gram_posDef := hpos
  overlap := fun n j => (D.basis n j)ᵀ *ᵥ D.ext n
  row := D.row

/-- The `vermaGram` field of the bridge is the Verma Gram matrix. -/
theorem VermaGramData.toRadialGramData_gram {Δ : ℝ} {ℓ : ℕ} (D : VermaGramData Δ ℓ)
    (hpos : ∀ n j, (gramMatrix Δ (tensorS ℓ) (D.basis n j)).PosDef) (n j : ℕ) :
    (D.toRadialGramData hpos).gram n j = gramMatrix Δ (tensorS ℓ) (D.basis n j) := rfl

/-- Unitarity of the Verma module turns `VermaGramData` into `RadialGramData`. -/
theorem VermaGramData.nonempty_radialGramData {Δ : ℝ} {ℓ : ℕ} (D : VermaGramData Δ ℓ)
    (hU : VermaGramPositive Δ ℓ) : Nonempty (RadialGramData Δ ℓ) :=
  ⟨D.toRadialGramData fun n j => hU n _ _ (D.basis_reduced n j) (D.basis_indep n j)⟩

/-- **Named Prop (completeness).** Verma Gram data exist at every non-resonant unitary point.
Not proved here. -/
def HRVermaCompleteness (ℓ : ℕ) : Prop :=
  ∀ Δ : ℝ, ((ℓ = 0 ∧ 1 / 2 < Δ) ∨ (2 ≤ ℓ ∧ Even ℓ ∧ (ℓ : ℝ) + 1 ≤ Δ)) →
    ¬ casimirResonant Δ ℓ → Nonempty (VermaGramData Δ ℓ)

/-- **The bridge:** completeness and Verma unitarity give `HRRadialGram ℓ`. -/
theorem hrRadialGram_of_verma {ℓ : ℕ} (hC : HRVermaCompleteness ℓ)
    (hU : ∀ Δ : ℝ, ((ℓ = 0 ∧ 1 / 2 < Δ) ∨ (2 ≤ ℓ ∧ Even ℓ ∧ (ℓ : ℝ) + 1 ≤ Δ)) →
      ¬ casimirResonant Δ ℓ → VermaGramPositive Δ ℓ) : HRRadialGram ℓ := by
  intro Δ hunit hres
  obtain ⟨D⟩ := hC Δ hunit hres
  exact D.nonempty_radialGramData (hU Δ hunit hres)

/-- Completeness and Verma unitarity give `RadialGegenbauerPositivity ℓ`. -/
theorem radialGegenbauerPositivity_of_verma {ℓ : ℕ} (hC : HRVermaCompleteness ℓ)
    (hU : ∀ Δ : ℝ, ((ℓ = 0 ∧ 1 / 2 < Δ) ∨ (2 ≤ ℓ ∧ Even ℓ ∧ (ℓ : ℝ) + 1 ≤ Δ)) →
      ¬ casimirResonant Δ ℓ → VermaGramPositive Δ ℓ) : RadialGegenbauerPositivity ℓ :=
  radialGegenbauerPositivity_of_hrRadialGram (hrRadialGram_of_verma hC hU)

/-- **Headline (`Δ_ε < 1.46`, `ν < 0.6494`) from the Verma form:** as
`bootstrap3d_ising_lambda7_hr_gap_and_nu_bound`, with `HRRadialGram` split into completeness and
unitarity of the Verma Gram matrices (P39-C2). -/
theorem bootstrap3d_ising_lambda7_verma_gap_and_nu_bound
    (hP : ∀ ℓ : ℕ, 6 ≤ ℓ → Even ℓ → CasimirFormalB2Exact ℓ) (hC : ∀ ℓ : ℕ, HRVermaCompleteness ℓ)
    (hU : ∀ (ℓ : ℕ) (Δ : ℝ), ((ℓ = 0 ∧ 1 / 2 < Δ) ∨ (2 ≤ ℓ ∧ Even ℓ ∧ (ℓ : ℝ) + 1 ≤ Δ)) →
      ¬ casimirResonant Δ ℓ → VermaGramPositive Δ ℓ)
    (S : Unitary3DCrossingSolution7RP ising3dDeltaSigma) :
    ∃ i : S.ι, S.spin i = 0 ∧ S.dim i < (73 : ℝ) / 50 ∧
      1 / (3 - S.dim i) < (50 : ℝ) / 77 :=
  bootstrap3d_ising_lambda7_hr_gap_and_nu_bound hP
    (fun ℓ => hrRadialGram_of_verma (hC ℓ) (hU ℓ)) S

end Bridge

/-! ## E. The C2 Prop is not vacuous: it fails below the scalar unitarity bound -/

section Control

/-- The `P²` state `∑_μ P_μ P_μ |Δ⟩` as a one-column family (word `(μ, μ)`, coefficient 1). -/
def psqFamily : Matrix (VState (Fin 0 → Fin 3) 2) (Fin 1) ℝ :=
  Matrix.of fun p _ => if p.1 0 = p.1 1 then 1 else 0

theorem psqFamily_reduced : IsReducedFamily psqFamily := by
  refine ⟨fun w a i hw => ?_, fun w i => ⟨fun σ a => ?_, fun i j hij => ?_⟩⟩
  · have : w 0 ≠ w 1 := by
      intro h
      apply hw
      intro x y hxy
      fin_cases x <;> fin_cases y <;> simp_all
    simp [psqFamily, this]
  · rfl
  · exact absurd i.2 (by omega)

theorem psqFamily_indep : LinearIndependent ℝ psqFamilyᵀ := by
  refine linearIndependent_unique_iff.mpr ?_
  intro h
  have := congrFun h ((fun _ => 0 : Fin 2 → Fin 3), (fun i => i.elim0 : Fin 0 → Fin 3))
  simp [psqFamily, transpose_apply] at this

/-- The one-entry Gram matrix of the `P²` family is `24 Δ (Δ - 1/2)`. -/
theorem gramMatrix_psqFamily (Δ : ℝ) :
    gramMatrix Δ (tensorS 0) psqFamily 0 0 = 24 * Δ * (Δ - 1 / 2) := by
  have h2 : ∀ g : (Fin 2 → Fin 3) → ℝ, ∑ w, g w = ∑ x : Fin 3, ∑ y : Fin 3, g ![x, y] := by
    intro g
    rw [← (piFinTwoEquiv fun _ => Fin 3).symm.sum_comp, Fintype.sum_prod_type]
    rfl
  rw [← gram_PsqNorm Δ isScalarRep_tensorS_zero default, gramMatrix_apply]
  simp only [Fintype.sum_prod_type, Fintype.sum_unique, h2, Fin.sum_univ_three, psqFamily,
    fullGram, of_apply]
  simp [List.ofFn_succ]
  rfl

/-- **`VermaGramPositive Δ 0` is false for `0 < Δ < 1/2`:** the `P²` state has negative norm. -/
theorem not_vermaGramPositive_scalar {Δ : ℝ} (h0 : 0 < Δ) (h1 : Δ < 1 / 2) :
    ¬ VermaGramPositive Δ 0 := by
  intro hU
  have hpd := hU 2 1 psqFamily psqFamily_reduced psqFamily_indep
  have h := hpd.diag_pos (i := 0)
  rw [gramMatrix_psqFamily] at h
  nlinarith

end Control

end

end Bootstrap3D
end Criticality
end Ising
end StatMech
