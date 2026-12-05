/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DVermaGramPositive
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Unitarity of the spinning `d = 3` Verma modules (P39-C2b)

`Bootstrap3DHRGramAlgebra` (#101) names `VermaGramPositive Δ ℓ`: every linearly independent
reduced family of level-`n` descendants of a spin-`ℓ` primary (symmetric traceless tensor
index `a : Fin ℓ → Fin 3`, `M_{μν}` acting by `tensorS ℓ`) has a positive definite Gram
matrix. `Bootstrap3DVermaGramPositive` (#102) proved it for the scalar. This module proves it
for **every spin `ℓ`** at **every level** when `Δ > ℓ + 1`, which discharges #102's spinning
hypothesis (`Δ = ℓ + 1` is a Casimir resonance, `casimirResonant_succ`, so `ℓ + 1 ≤ Δ` off
resonance is `ℓ + 1 < Δ`).

## Route

* **Model.** States are tensor-valued polynomials `u : (Fin ℓ → Fin 3) → ℝ[x₀, x₁, x₂]`
  (`W ℓ`). With `t = 1/(2Δ)`, the rescaled special conformal generator is
  `kW t μ = ∂_μ + t (2 (x·∂) ∂_μ - x_μ ∇²) - 2t ∑_ν S_{μν} ∂_ν`, where `S_{μν}` is `sAct`
  (`= tensorS`, `sAct_eq_tensorS`). The `K`s commute (`kW_comm`, via the `so(3)` relation
  `sAct_comm`); `kW_xW`, `kW_eW`, `kW_mW`, `mW_xW` are the conformal algebra.
* **Pairing.** `bt t p q = ∑_a (p_a(K) q)_a(0)` (`leftG`), with `bt t (x_ρ p) q = bt t p (K_ρ q)`.
  `D` is self-adjoint, `M` antisymmetric, `P_ρ`/`K_ρ` adjoint in either slot, and `bt` is
  symmetric (`bt_symm`), continuous in `t` (`bt_continuous`), and the Fischer pairing at
  `t = 0` (`bt_zero`, positive by #102's `ff_self_pos`).
* **Level-one bound.** For `A = ∑_ν S_{μν} ⊗ e_ν` on vectors of symmetric traceless tensors,
  every eigenvalue is `≤ ℓ + 1` (`eigen_le`: the trace part has eigenvalue `ℓ + 1`
  (`trK_aOp`), the traceless part `≤ ℓ` by Cauchy–Schwarz over an involution).
* **Null vectors.** For `0 < t < 1/(2(ℓ+1))` a level-`n` symmetric traceless state killed by
  every `K_μ` is zero (`eq_zero_of_kW_eq_zero`): `∑_μ ∂_μ K_μ` forces it harmonic, and then
  each coefficient of `∂ v` is an eigenvector of `A` with eigenvalue `1/(2t) + n - 1 > ℓ + 1`.
  By induction on `n` (radicals map to radicals under `K`), `bt t` is nondegenerate on every
  level (`bt_nondeg`).
* **Deformation.** In coordinates (sorted words, `Dsub`, onto all symmetric traceless levels by
  `exists_vecL`), a continuous family of symmetric forms that is positive at `t = 0` and
  nondegenerate on `(0, T)` stays positive on `[0, T)` (`pos_of_nondeg`: the minimum over the
  unit sphere, the intermediate value theorem, and a null vector at the first zero). Hence
  `bt_vecL_pos`.
* **Bridge.** `vermaGram_spin`: #101's `vermaGram Δ (tensorS ℓ) x a w b =
  (2Δ)^{|x|} bt (1/(2Δ)) (P_x |a⟩) (P_w |b⟩)`, from the `kDual` / `mDual` recursions
  (`kDual_spin`, `mDual_spin`).

## Main results

* `vermaGramPositive_spin : ℓ + 1 < Δ → VermaGramPositive Δ ℓ` (P39-C2, every spin).
* `vermaGramPositive_of_nonresonant`: the form of #102's `hU` (`1 ≤ ℓ`, `ℓ + 1 ≤ Δ`, off
  resonance).
* `bootstrap3d_ising_lambda7_verma_gap_and_nu_bound_unitary`: #101's `Λ = 7` headline
  (`Δ_ε < 73/50`, `ν < 50/77`) with no unitarity hypothesis; only `CasimirFormalB2Exact` and
  `HRVermaCompleteness` remain.

## Not proved here

Sharpness at `Δ = ℓ + 1` (the conserved-current null state) is not formalized, and for `ℓ = 0`
this module's bound `Δ > 1` is weaker than #102's sharp `Δ > 1/2`. `HRVermaCompleteness`
(with the external state a free field, as in #101) is unchanged.
-/

@[expose] public section

open Set Filter Topology BigOperators Matrix

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

noncomputable section

namespace VermaSpin

open Function

variable {ℓ : ℕ}

/-! ## A. The spin action on tensor-valued functions -/

section Tensor

variable {R : Type*} [CommRing R]

/-- `S_{μν}` on functions of a tensor index: `S_{μν}` rotates one slot at a time,
`(S_{μν} u)(a) = ∑_k ([a_k = μ] u(a[k ↦ ν]) - [a_k = ν] u(a[k ↦ μ]))`. -/
def sAct (μ ν : Fin 3) (u : (Fin ℓ → Fin 3) → R) (a : Fin ℓ → Fin 3) : R :=
  ∑ k : Fin ℓ, ((if a k = μ then u (update a k ν) else 0) -
    (if a k = ν then u (update a k μ) else 0))

/-- Symmetric traceless (`R`-valued version of `IsSymTraceless`). -/
def SymTr (u : (Fin ℓ → Fin 3) → R) : Prop :=
  (∀ σ : Equiv.Perm (Fin ℓ), ∀ a, u (a ∘ σ) = u a) ∧
    ∀ i j : Fin ℓ, i ≠ j → ∀ a, ∑ c : Fin 3, u (update (update a i c) j c) = 0

theorem symTr_iff (f : (Fin ℓ → Fin 3) → ℝ) : SymTr f ↔ IsSymTraceless f := Iff.rfl

/-- Summing over the tensors that agree with `a` off slot `k`. -/
theorem sum_ite_agreeOff {M : Type*} [AddCommMonoid M] (g : (Fin ℓ → Fin 3) → M)
    (a : Fin ℓ → Fin 3) (k : Fin ℓ) :
    ∑ b, (if ∀ i, i ≠ k → a i = b i then g b else 0) = ∑ β : Fin 3, g (update a k β) := by
  rw [← Finset.sum_filter]
  have hf : Finset.univ.filter (fun b : Fin ℓ → Fin 3 => ∀ i, i ≠ k → a i = b i) =
      Finset.univ.image (update a k) := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      refine ⟨b k, funext fun i => ?_⟩
      by_cases hi : i = k
      · subst hi; simp
      · rw [update_of_ne hi]; exact h i hi
    · rintro ⟨β, rfl⟩ i hi
      rw [update_of_ne hi]
  rw [hf, Finset.sum_image fun x _ y _ h => update_injective a k h]

/-- `#101`'s `tensorS` acts by `sAct`. -/
theorem sum_tensorS_smul {M : Type*} [AddCommGroup M] [Module ℝ M] (μ ν : Fin 3)
    (u : (Fin ℓ → Fin 3) → M) (a : Fin ℓ → Fin 3) :
    ∑ b, tensorS ℓ μ ν a b • u b =
      ∑ k : Fin ℓ, ((if a k = μ then u (update a k ν) else 0) -
        (if a k = ν then u (update a k μ) else 0)) := by
  simp only [tensorS, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e : ∀ b : Fin ℓ → Fin 3, (if ∀ i, i ≠ k → a i = b i then vectorS μ ν (a k) (b k)
      else 0) • u b = if ∀ i, i ≠ k → a i = b i then vectorS μ ν (a k) (b k) • u b else 0 :=
    fun b => by split_ifs <;> simp
  simp only [e]
  rw [sum_ite_agreeOff (fun b => vectorS μ ν (a k) (b k) • u b)]
  simp only [update_self, vectorS, sub_smul, ite_smul, one_smul, zero_smul,
    Finset.sum_sub_distrib]
  congr 1
  · by_cases h : a k = μ
    · simp [h]
    · simp [h, Ne.symm h]
  · by_cases h : a k = ν
    · simp [h]
    · simp [h, Ne.symm h]

theorem sAct_eq_tensorS (μ ν : Fin 3) (u : (Fin ℓ → Fin 3) → ℝ) (a : Fin ℓ → Fin 3) :
    sAct μ ν u a = ∑ b, tensorS ℓ μ ν a b * u b := by
  rw [sAct, ← sum_tensorS_smul]; rfl

theorem sAct_map {R' : Type*} [CommRing R'] (f : R →+ R') (μ ν : Fin 3)
    (u : (Fin ℓ → Fin 3) → R) (a : Fin ℓ → Fin 3) :
    sAct μ ν (fun b => f (u b)) a = f (sAct μ ν u a) := by
  simp only [sAct, map_sum, map_sub, apply_ite f, map_zero]

theorem sAct_add (μ ν : Fin 3) (u v : (Fin ℓ → Fin 3) → R) (a : Fin ℓ → Fin 3) :
    sAct μ ν (u + v) a = sAct μ ν u a + sAct μ ν v a := by
  simp only [sAct, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> ring

theorem sAct_antisymm (μ ν : Fin 3) (u : (Fin ℓ → Fin 3) → R) (a : Fin ℓ → Fin 3) :
    sAct ν μ u a = - sAct μ ν u a := by
  simp only [sAct, ← Finset.sum_neg_distrib, neg_sub]

theorem sAct_self (μ : Fin 3) (u : (Fin ℓ → Fin 3) → R) (a : Fin ℓ → Fin 3) :
    sAct μ μ u a = 0 := by
  simp [sAct]

/-- The diagonal (one-slot) part of the `so(3)` relation. -/
private theorem so3_slot (x μ ν ρ σ : Fin 3) (g : Fin 3 → R) :
    ((if x = μ then (if ρ = ν then g σ else 0) - (if ρ = σ then g ν else 0) else 0) -
        (if x = ρ then (if μ = ν then g σ else 0) - (if μ = σ then g ν else 0) else 0)) -
      ((if x = ν then (if σ = μ then g ρ else 0) - (if σ = ρ then g μ else 0) else 0) -
        (if x = σ then (if ν = μ then g ρ else 0) - (if ν = ρ then g μ else 0) else 0)) =
      (if ρ = ν then (if x = μ then g σ else 0) - (if x = σ then g μ else 0) else 0) -
        (if μ = ν then (if x = ρ then g σ else 0) - (if x = σ then g ρ else 0) else 0) -
        (if ρ = σ then (if x = μ then g ν else 0) - (if x = ν then g μ else 0) else 0) +
        (if μ = σ then (if x = ρ then g ν else 0) - (if x = ν then g ρ else 0) else 0) := by
  fin_cases x <;> fin_cases μ <;> fin_cases ν <;> fin_cases ρ <;> fin_cases σ <;>
    simp

/-- **The `so(3)` relation** `[S_{μρ}, S_{νσ}] = δ_{ρν} S_{μσ} - δ_{μν} S_{ρσ} - δ_{ρσ} S_{μν}
+ δ_{μσ} S_{ρν}`. -/
theorem sAct_comm (μ ρ ν σ : Fin 3) (u : (Fin ℓ → Fin 3) → R) (a : Fin ℓ → Fin 3) :
    sAct μ ρ (sAct ν σ u) a - sAct ν σ (sAct μ ρ u) a =
      (if ρ = ν then sAct μ σ u a else 0) - (if μ = ν then sAct ρ σ u a else 0) -
        (if ρ = σ then sAct μ ν u a else 0) + (if μ = σ then sAct ρ ν u a else 0) := by
  -- the two-slot terms
  set T : Fin 3 → Fin 3 → (Fin ℓ → Fin 3) → Fin ℓ → R := fun ν σ b k' =>
    (if b k' = ν then u (update b k' σ) else 0) - (if b k' = σ then u (update b k' ν) else 0)
  have hS : ∀ ν σ b, sAct ν σ u b = ∑ k', T ν σ b k' := fun _ _ _ => rfl
  set F : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin ℓ → Fin ℓ → R := fun μ ρ ν σ k k' =>
    (if a k = μ then T ν σ (update a k ρ) k' else 0) -
      (if a k = ρ then T ν σ (update a k μ) k' else 0)
  have hF : ∀ μ ρ ν σ, sAct μ ρ (sAct ν σ u) a = ∑ k, ∑ k', F μ ρ ν σ k k' := by
    intro μ ρ ν σ
    simp only [sAct, F, Finset.sum_sub_distrib]
    congr 1 <;> refine Finset.sum_congr rfl fun k _ => ?_ <;> split_ifs
    all_goals simp [T, Finset.sum_sub_distrib]
  have hoff : ∀ k k', k ≠ k' → F μ ρ ν σ k k' = F ν σ μ ρ k' k := by
    intro k k' hk
    simp only [F, T, update_of_ne hk, update_of_ne (Ne.symm hk), update_comm hk]
    split_ifs <;> ring
  rw [hF, hF, Finset.sum_comm (f := fun k k' => F ν σ μ ρ k k'), ← Finset.sum_sub_distrib]
  simp only [← Finset.sum_sub_distrib]
  have hdiag : ∀ k, ∑ k', (F μ ρ ν σ k k' - F ν σ μ ρ k' k) =
      F μ ρ ν σ k k - F ν σ μ ρ k k := by
    intro k
    rw [Finset.sum_eq_single k (fun k' _ hk' => by rw [hoff k k' (Ne.symm hk'), sub_self])
      (by simp)]
  -- push the right-hand side inside the sum over slots
  have hR : ∀ (p : Prop) [Decidable p] (μ' ν' : Fin 3),
      (if p then sAct μ' ν' u a else 0) =
        ∑ k, (if p then (if a k = μ' then u (update a k ν') else 0) -
          (if a k = ν' then u (update a k μ') else 0) else 0) := by
    intro p _ μ' ν'
    split_ifs <;> simp [sAct]
  rw [hR, hR, hR, hR, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hdiag]
  simp only [F, T, update_self, update_idem]
  exact so3_slot (a k) μ ν ρ σ (fun β => u (update a k β))

/-- `S_{μν}` preserves symmetry. -/
theorem sAct_symm {u : (Fin ℓ → Fin 3) → R}
    (hu : ∀ σ : Equiv.Perm (Fin ℓ), ∀ a, u (a ∘ σ) = u a) (μ ν : Fin 3)
    (σ : Equiv.Perm (Fin ℓ)) (a : Fin ℓ → Fin 3) :
    sAct μ ν u (a ∘ σ) = sAct μ ν u a := by
  simp only [sAct]
  have e : ∀ k (β : Fin 3), update (a ∘ σ) k β = update a (σ k) β ∘ σ := fun k β =>
    (update_comp_eq_of_injective a σ.injective k β).symm
  simp only [e, hu, Function.comp_apply]
  exact Equiv.sum_comp σ (fun k => (if a k = μ then u (update a k ν) else 0) -
    (if a k = ν then u (update a k μ) else 0))

/-- `S_{μν}` preserves tracelessness. -/
theorem sAct_traceless {u : (Fin ℓ → Fin 3) → R}
    (hu : ∀ i j : Fin ℓ, i ≠ j → ∀ a, ∑ c : Fin 3, u (update (update a i c) j c) = 0)
    (μ ν : Fin 3) (i j : Fin ℓ) (hij : i ≠ j) (a : Fin ℓ → Fin 3) :
    ∑ c : Fin 3, sAct μ ν u (update (update a i c) j c) = 0 := by
  simp only [sAct]
  rw [Finset.sum_comm]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]
  have hrest : ∀ k ∈ (Finset.univ.erase i).erase j,
      ∑ c : Fin 3, ((if update (update a i c) j c k = μ then
          u (update (update (update a i c) j c) k ν) else 0) -
        (if update (update a i c) j c k = ν then
          u (update (update (update a i c) j c) k μ) else 0)) = 0 := by
    intro k hk
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    simp only [update_of_ne hkj, update_of_ne hki]
    have e1 : ∀ (c β : Fin 3), update (update (update a i c) j c) k β =
        update (update (update a k β) i c) j c := fun c β => by
      rw [update_comm (Ne.symm hkj), update_comm (Ne.symm hki)]
    simp only [e1, Finset.sum_sub_distrib]
    split_ifs <;> simp [hu i j hij]
  rw [Finset.sum_eq_zero hrest, add_zero]
  have hi' : ∀ c : Fin 3, update (update a i c) j c i = c := fun c => by
    rw [update_of_ne hij, update_self]
  have e2 : ∀ (c β : Fin 3), update (update (update a i c) j c) i β =
      update (update a j c) i β := fun c β => by
    rw [update_comm hij, update_idem]
  simp only [hi', e2, update_self, update_idem, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  rw [update_comm (Ne.symm hij) μ ν a, update_comm (Ne.symm hij) ν μ a]
  abel

end Tensor

/-! ## B. The level-one spin operator: its eigenvalues are at most `ℓ + 1` -/

section LevelOne

/-- The trace of a vector-of-tensors `W_ν(a)` over the vector index and slot `k`. -/
def trK (W : Fin 3 → (Fin ℓ → Fin 3) → ℝ) (k : Fin ℓ) (a : Fin ℓ → Fin 3) : ℝ :=
  ∑ ν : Fin 3, W ν (update a k ν)

/-- The level-one spin operator `(A W)_μ = ∑_ν S_{μν} W_ν` on `ℝ³ ⊗ (tensors)`; the level-one
Gram matrix of #101 is `2 (Δ - A)` (`gram_level_one`). -/
def aOp (W : Fin 3 → (Fin ℓ → Fin 3) → ℝ) (μ : Fin 3) (a : Fin ℓ → Fin 3) : ℝ :=
  ∑ ν : Fin 3, sAct μ ν (W ν) a

theorem aOp_apply (W : Fin 3 → (Fin ℓ → Fin 3) → ℝ) (μ : Fin 3) (a : Fin ℓ → Fin 3) :
    aOp W μ a = ∑ k, ((if a k = μ then trK W k a else 0) - W (a k) (update a k μ)) := by
  simp only [aOp, sAct]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_sub_distrib]
  congr 1
  · split_ifs <;> simp [trK]
  · simp [Finset.sum_ite_eq]

theorem trK_update_self (W : Fin 3 → (Fin ℓ → Fin 3) → ℝ) (k : Fin ℓ) (a : Fin ℓ → Fin 3)
    (β : Fin 3) : trK W k (update a k β) = trK W k a := by
  simp [trK, update_idem]

/-- Moving the traced slot: by symmetry, the trace over slot `k` of `a[k₀ ↦ a_k]` is the trace
over slot `k₀` of `a`. -/
theorem trK_swap {W : Fin 3 → (Fin ℓ → Fin 3) → ℝ} (hW : ∀ ν, SymTr (W ν)) {k k₀ : Fin ℓ}
    (hk : k ≠ k₀) (a : Fin ℓ → Fin 3) : trK W k (update a k₀ (a k)) = trK W k₀ a := by
  refine Finset.sum_congr rfl fun β _ => ?_
  have e : update (update a k₀ (a k)) k β = update a k₀ β ∘ Equiv.swap k k₀ := by
    funext i
    simp only [Function.comp_apply]
    by_cases hi : i = k
    · subst hi; simp [Equiv.swap_apply_left]
    · by_cases hi0 : i = k₀
      · subst hi0; simp [Equiv.swap_apply_right, update_of_ne hk, hi]
      · rw [Equiv.swap_apply_of_ne_of_ne hi hi0, update_of_ne hi, update_of_ne hi0,
          update_of_ne hi0]
  rw [e, (hW β).1]

/-- **Trace identity:** `tr_{ν,k₀} (A W) = (ℓ + 1) tr_{ν,k₀} W` for symmetric traceless `W_ν`. -/
theorem trK_aOp {W : Fin 3 → (Fin ℓ → Fin 3) → ℝ} (hW : ∀ ν, SymTr (W ν)) (k₀ : Fin ℓ)
    (a : Fin ℓ → Fin 3) : trK (aOp W) k₀ a = ((ℓ : ℝ) + 1) * trK W k₀ a := by
  change ∑ ν, aOp W ν (update a k₀ ν) = _
  simp only [aOp_apply]
  rw [Finset.sum_comm, ← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)]
  have hrest : ∀ k ∈ Finset.univ.erase k₀,
      ∑ ν : Fin 3, ((if update a k₀ ν k = ν then trK W k (update a k₀ ν) else 0) -
        W (update a k₀ ν k) (update (update a k₀ ν) k ν)) = trK W k₀ a := by
    intro k hk
    have hk0 : k ≠ k₀ := (Finset.mem_erase.mp hk).1
    simp only [update_of_ne hk0, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
    rw [(hW (a k)).2 k₀ k (Ne.symm hk0) a, sub_zero, trK_swap hW hk0]
  rw [Finset.sum_congr rfl hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp only [update_self, ite_true, trK_update_self, update_idem, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hl : 1 ≤ ℓ := Nat.one_le_iff_ne_zero.mpr fun h => by subst h; exact k₀.elim0
  have : ((ℓ - 1 : ℕ) : ℝ) = (ℓ : ℝ) - 1 := by rw [Nat.cast_sub hl, Nat.cast_one]
  rw [this]
  simp only [trK]
  ring

/-- Cauchy–Schwarz for an involution of the index set. -/
theorem neg_sum_mul_involution_le {ι : Type*} [Fintype ι] (e : ι → ι) (he : Involutive e)
    (f : ι → ℝ) : -∑ p, f p * f (e p) ≤ ∑ p, f p ^ 2 := by
  have h0 : 0 ≤ ∑ p, (f p + f (e p)) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1 : ∑ p, f (e p) ^ 2 = ∑ p, f p ^ 2 :=
    Equiv.sum_comp (he.toPerm e) (fun p => f p ^ 2)
  have h2 : ∑ p, (f p + f (e p)) ^ 2 =
      ∑ p, f p ^ 2 + 2 * ∑ p, f p * f (e p) + ∑ p, f (e p) ^ 2 := by
    simp only [add_sq, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  rw [h2, h1] at h0
  linarith

/-- **Level-one eigenvalue bound.** If `W ≠ 0` has symmetric traceless components and
`∑_ν S_{μν} W_ν = λ W_μ`, then `λ ≤ ℓ + 1`. (The eigenvalues are `-ℓ`, `1`, `ℓ + 1`.) -/
theorem eigen_le {W : Fin 3 → (Fin ℓ → Fin 3) → ℝ} (hW : ∀ ν, SymTr (W ν)) (hne : W ≠ 0)
    (lam : ℝ) (heig : ∀ μ a, aOp W μ a = lam * W μ a) : lam ≤ (ℓ : ℝ) + 1 := by
  by_cases htr : ∃ k a, trK W k a ≠ 0
  · obtain ⟨k, a, h⟩ := htr
    have e := trK_aOp hW k a
    have e2 : trK (aOp W) k a = lam * trK W k a := by
      simp only [trK, heig, Finset.mul_sum]
    rw [e2] at e
    exact le_of_eq (mul_right_cancel₀ h e)
  · push Not at htr
    set N : ℝ := ∑ p : Fin 3 × (Fin ℓ → Fin 3), W p.1 p.2 ^ 2 with hN
    have hNpos : 0 < N := by
      obtain ⟨μ, a, h⟩ : ∃ μ a, W μ a ≠ 0 := by
        by_contra hc; push Not at hc; exact hne (funext fun μ => funext fun a => hc μ a)
      exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
        ⟨(μ, a), Finset.mem_univ _, by positivity⟩
    have hA : ∀ μ a, aOp W μ a = -∑ k, W (a k) (update a k μ) := by
      intro μ a
      rw [aOp_apply]
      simp [htr, Finset.sum_neg_distrib]
    have hlam : lam * N = -∑ k : Fin ℓ, ∑ p : Fin 3 × (Fin ℓ → Fin 3),
        W p.1 p.2 * W (p.2 k) (update p.2 k p.1) := by
      rw [hN, Finset.mul_sum]
      simp only [← Finset.sum_neg_distrib]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      have := heig p.1 p.2
      rw [hA] at this
      rw [show (∑ x, -(W p.1 p.2 * W (p.2 x) (update p.2 x p.1))) =
        W p.1 p.2 * -∑ k, W (p.2 k) (update p.2 k p.1) by simp [Finset.mul_sum], this]
      ring
    have hk : ∀ k : Fin ℓ, -∑ p : Fin 3 × (Fin ℓ → Fin 3),
        W p.1 p.2 * W (p.2 k) (update p.2 k p.1) ≤ N := by
      intro k
      have hinv : Involutive (fun p : Fin 3 × (Fin ℓ → Fin 3) => (p.2 k, update p.2 k p.1)) := by
        intro p; simp
      exact neg_sum_mul_involution_le _ hinv (fun p => W p.1 p.2)
    have hle : lam * N ≤ (ℓ : ℝ) * N := by
      rw [hlam, ← Finset.sum_neg_distrib]
      calc ∑ k : Fin ℓ, -∑ p : Fin 3 × (Fin ℓ → Fin 3), W p.1 p.2 * W (p.2 k) (update p.2 k p.1)
          ≤ ∑ _k : Fin ℓ, N := Finset.sum_le_sum fun k _ => hk k
        _ = (ℓ : ℝ) * N := by simp
    have : lam ≤ ℓ := le_of_mul_le_mul_right hle hNpos
    linarith

end LevelOne

/-! ## C. The scalar part of `K`, rescaled: `k0 t μ = ∂_μ + t (2 (x·∂) ∂_μ - x_μ ∇²)` -/

section Scalar

open MvPolynomial VermaPoly

/-- `K_μ / (2Δ)` on scalar polynomials, with `t = 1/(2Δ)`; `t = 0` is the Fischer limit `∂_μ`. -/
def k0 (t : ℝ) (μ : Fin 3) : V →ₗ[ℝ] V :=
  (pderiv μ).toLinearMap + t • ((2 : ℝ) • (eul ∘ₗ (pderiv μ).toLinearMap) -
    LinearMap.mulLeft ℝ (X μ) ∘ₗ lap)

theorem k0_apply (t : ℝ) (μ : Fin 3) (f : V) :
    k0 t μ f = pderiv μ f + C t * (C 2 * eul (pderiv μ f) - X μ * lap f) := by
  simp only [k0, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.comp_apply, LinearMap.mulLeft_apply, smul_eq_C_mul]
  rw [map_ofNat]
  rfl

theorem C_mul_eq (c : ℝ) (f : V) : c • f = C c * f := smul_eq_C_mul f c

theorem k0_C (t : ℝ) (μ : Fin 3) (c : ℝ) : k0 t μ (C c) = 0 := by
  simp [k0_apply, lap_apply, eul_apply]

theorem k0_eq_kOp {t : ℝ} (ht : t ≠ 0) (μ : Fin 3) (f : V) :
    k0 t μ f = C t * kOp (1 / (2 * t)) μ f := by
  have h : C t * C (2 * (1 / (2 * t))) = (1 : V) := by
    rw [← C_mul, show t * (2 * (1 / (2 * t))) = 1 by field_simp, C_1]
  rw [k0_apply, kOp_apply]
  linear_combination (pderiv μ f) * h.symm

/-- The rescaled special conformal generators commute. -/
theorem k0_comm (t : ℝ) (μ ν : Fin 3) (f : V) : k0 t μ (k0 t ν f) = k0 t ν (k0 t μ f) := by
  by_cases ht : t = 0
  · subst ht; simp [k0_apply, pderiv_comm μ ν]
  · have hC : ∀ (c : ℝ) (g : V) (Δ : ℝ) (ρ : Fin 3), kOp Δ ρ (C c * g) = C c * kOp Δ ρ g :=
      fun c g Δ ρ => by rw [← C_mul_eq, map_smul, C_mul_eq]
    rw [k0_eq_kOp ht, k0_eq_kOp ht, k0_eq_kOp ht ν, k0_eq_kOp ht μ, hC, hC, kOp_comm]

theorem k0_X_mul (t : ℝ) (μ ρ : Fin 3) (f : V) :
    k0 t μ (X ρ * f) = X ρ * k0 t μ f + (if μ = ρ then f + C (2 * t) * eul f else 0) -
      C (2 * t) * (X μ * pderiv ρ f - X ρ * pderiv μ f) := by
  rw [k0_apply, k0_apply, pderiv_X_mul, lap_X_mul, LinearMap.map_add, eul_X_mul]
  by_cases h : μ = ρ
  · subst h; simp only [ite_true, map_ofNat, C_mul]; ring
  · simp only [h, ite_false, map_zero, map_ofNat, C_mul]; ring

theorem k0_pderiv (t : ℝ) (μ σ : Fin 3) (f : V) :
    k0 t μ (pderiv σ f) = pderiv σ (k0 t μ f) +
      C t * ((if μ = σ then lap f else 0) - C 2 * pderiv σ (pderiv μ f)) := by
  rw [k0_apply, k0_apply, map_add, pderiv_C_mul, map_sub, pderiv_C_mul, pderiv_eul,
    pderiv_X_mul, pderiv_lap, pderiv_comm σ μ]
  by_cases h : μ = σ
  · subst h; simp only [ite_true]; ring
  · simp only [h, Ne.symm h, ite_false]; ring

theorem k0_eul (t : ℝ) (μ : Fin 3) (f : V) : k0 t μ (eul f) = eul (k0 t μ f) + k0 t μ f := by
  rw [k0_apply, k0_apply, pderiv_eul, lap_eul]
  simp only [map_add, map_sub, eul_C_mul, eul_X_mul]
  ring

/-- `L_{αβ} = x_α ∂_β - x_β ∂_α`, the orbital rotation. -/
def lRot (α β : Fin 3) (f : V) : V := X α * pderiv β f - X β * pderiv α f

theorem lap_lRot (α β : Fin 3) (f : V) : lap (lRot α β f) = lRot α β (lap f) := by
  simp only [lRot, map_sub, lap_X_mul, pderiv_lap, pderiv_comm α β]
  ring

theorem pderiv_lRot (ρ α β : Fin 3) (f : V) :
    pderiv ρ (lRot α β f) = lRot α β (pderiv ρ f) +
      (if ρ = α then pderiv β f else 0) - (if ρ = β then pderiv α f else 0) := by
  simp only [lRot, map_sub, pderiv_X_mul, pderiv_comm ρ]
  by_cases h1 : ρ = α <;> by_cases h2 : ρ = β <;> simp [h1, h2] <;> ring

theorem eul_lRot (α β : Fin 3) (f : V) : eul (lRot α β f) = lRot α β (eul f) := by
  simp only [lRot, map_sub, eul_X_mul]
  simp only [pderiv_eul]
  ring

/-- Rotation covariance of `k0`: `[K_ρ, L_{αβ}] = δ_{αρ} K_β - δ_{βρ} K_α`. -/
theorem k0_lRot (t : ℝ) (ρ α β : Fin 3) (f : V) :
    k0 t ρ (lRot α β f) = lRot α β (k0 t ρ f) + (if α = ρ then k0 t β f else 0) -
      (if β = ρ then k0 t α f else 0) := by
  fin_cases ρ <;> fin_cases α <;> fin_cases β <;>
    simp [k0_apply, lRot, lap_X_mul, eul_X_mul, pderiv_eul, pderiv_lap, pderiv_comm] <;> ring

end Scalar

/-! ## D. Linearity of the spin action -/

section SActLin

variable {R : Type*} [CommRing R]

theorem sAct_fun_add (μ ν : Fin 3) (f g : (Fin ℓ → Fin 3) → R) (a : Fin ℓ → Fin 3) :
    sAct μ ν (fun b => f b + g b) a = sAct μ ν f a + sAct μ ν g a := sAct_add μ ν f g a

theorem sAct_fun_mul_left (μ ν : Fin 3) (c : R) (f : (Fin ℓ → Fin 3) → R)
    (a : Fin ℓ → Fin 3) : sAct μ ν (fun b => c * f b) a = c * sAct μ ν f a :=
  sAct_map (AddMonoidHom.mulLeft c) μ ν f a

theorem sAct_fun_neg (μ ν : Fin 3) (f : (Fin ℓ → Fin 3) → R) (a : Fin ℓ → Fin 3) :
    sAct μ ν (fun b => -f b) a = -sAct μ ν f a :=
  sAct_map (negAddMonoidHom : R →+ R) μ ν f a

theorem sAct_fun_sub (μ ν : Fin 3) (f g : (Fin ℓ → Fin 3) → R) (a : Fin ℓ → Fin 3) :
    sAct μ ν (fun b => f b - g b) a = sAct μ ν f a - sAct μ ν g a := by
  simp only [sub_eq_add_neg]
  rw [sAct_fun_add, sAct_fun_neg]

theorem sAct_fun_zero (μ ν : Fin 3) (a : Fin ℓ → Fin 3) :
    sAct μ ν (fun _ => (0 : R)) a = 0 := by
  simp [sAct]

theorem sAct_fun_sum {ι : Type*} (s : Finset ι) (μ ν : Fin 3)
    (f : ι → (Fin ℓ → Fin 3) → R) (a : Fin ℓ → Fin 3) :
    sAct μ ν (fun b => ∑ i ∈ s, f i b) a = ∑ i ∈ s, sAct μ ν (f i) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sAct_fun_zero]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [sAct_fun_add, ih]

/-- An antisymmetric double sum vanishes. -/
theorem sum_antisymm_eq_zero {M : Type*} [AddCommGroup M] [Module ℝ M]
    (f : Fin 3 → Fin 3 → M) (hf : ∀ i j, f j i = -f i j) : ∑ i, ∑ j, f i j = 0 := by
  have h : ∑ i, ∑ j, f i j = -∑ i, ∑ j, f i j := by
    calc ∑ i, ∑ j, f i j = ∑ j, ∑ i, f i j := Finset.sum_comm
      _ = ∑ j, ∑ i, -f j i := Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
          hf j i
      _ = -∑ i, ∑ j, f i j := by simp only [Finset.sum_neg_distrib]
  have h2 : (2 : ℝ) • ∑ i, ∑ j, f i j = 0 := by rw [two_smul]; nth_rewrite 2 [h]; simp
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

end SActLin

/-! ## D'. Closure properties of `SymTr` -/

section SymTrLemmas

variable {R R' : Type*} [CommRing R] [CommRing R']

theorem symTr_map (f : R →+ R') {u : (Fin ℓ → Fin 3) → R} (h : SymTr u) :
    SymTr (fun b => f (u b)) :=
  ⟨fun σ a => by simp only [h.1 σ a], fun i j hij a => by
    rw [← map_sum, h.2 i j hij a, map_zero]⟩

theorem symTr_add {u v : (Fin ℓ → Fin 3) → R} (hu : SymTr u) (hv : SymTr v) :
    SymTr (fun b => u b + v b) :=
  ⟨fun σ a => by simp only [hu.1 σ a, hv.1 σ a], fun i j hij a => by
    rw [Finset.sum_add_distrib, hu.2 i j hij a, hv.2 i j hij a, add_zero]⟩

theorem symTr_sub {u v : (Fin ℓ → Fin 3) → R} (hu : SymTr u) (hv : SymTr v) :
    SymTr (fun b => u b - v b) :=
  ⟨fun σ a => by simp only [hu.1 σ a, hv.1 σ a], fun i j hij a => by
    rw [Finset.sum_sub_distrib, hu.2 i j hij a, hv.2 i j hij a, sub_zero]⟩

theorem symTr_mul_left (c : R) {u : (Fin ℓ → Fin 3) → R} (hu : SymTr u) :
    SymTr (fun b => c * u b) :=
  symTr_map (AddMonoidHom.mulLeft c) hu

theorem symTr_mul_right (c : R) {u : (Fin ℓ → Fin 3) → R} (hu : SymTr u) :
    SymTr (fun b => u b * c) :=
  symTr_map (AddMonoidHom.mulRight c) hu

theorem symTr_zero : SymTr (fun _ : Fin ℓ → Fin 3 => (0 : R)) :=
  ⟨fun _ _ => rfl, fun _ _ _ _ => by simp⟩

theorem symTr_sum {ι : Type*} (s : Finset ι) {u : ι → (Fin ℓ → Fin 3) → R}
    (h : ∀ i ∈ s, SymTr (u i)) : SymTr (fun b => ∑ i ∈ s, u i b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (symTr_zero : SymTr (fun _ : Fin ℓ → Fin 3 => (0 : R)))
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact symTr_add (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem symTr_sAct (μ ν : Fin 3) {u : (Fin ℓ → Fin 3) → R} (hu : SymTr u) :
    SymTr (fun b => sAct μ ν u b) :=
  ⟨fun σ a => sAct_symm hu.1 μ ν σ a, fun i j hij a => sAct_traceless hu.2 μ ν i j hij a⟩

end SymTrLemmas

/-! ## E. The spinning polynomial model -/

section Model

open MvPolynomial VermaPoly

/-- Descendant states of a spin-`ℓ` primary: polynomial-valued functions of the tensor index. -/
abbrev W (ℓ : ℕ) := (Fin ℓ → Fin 3) → V

/-- Componentwise lift of an endomorphism of `V`. -/
def cw (f : V →ₗ[ℝ] V) : Module.End ℝ (W ℓ) := LinearMap.pi fun a => f ∘ₗ LinearMap.proj a

@[simp] theorem cw_apply (f : V →ₗ[ℝ] V) (u : W ℓ) (a : Fin ℓ → Fin 3) :
    cw f u a = f (u a) := rfl

/-- `S_{μν}` on states. -/
def sW (μ ν : Fin 3) : Module.End ℝ (W ℓ) where
  toFun u := sAct μ ν u
  map_add' u v := funext fun a => sAct_add μ ν u v a
  map_smul' c u := funext fun a => by
    simp [sAct, Finset.smul_sum, smul_sub, smul_ite]

@[simp] theorem sW_apply (μ ν : Fin 3) (u : W ℓ) (a : Fin ℓ → Fin 3) :
    sW μ ν u a = sAct μ ν u a := rfl

/-- `K_μ / (2Δ)` on states (`t = 1/(2Δ)`): `k0 t μ - 2t ∑_ν S_{μν} ∂_ν`. -/
def kW (t : ℝ) (μ : Fin 3) : Module.End ℝ (W ℓ) :=
  cw (k0 t μ) - (2 * t) • ∑ ν : Fin 3, sW μ ν ∘ₗ cw (pderiv ν).toLinearMap

theorem kW_apply (t : ℝ) (μ : Fin 3) (u : W ℓ) (a : Fin ℓ → Fin 3) :
    kW t μ u a = k0 t μ (u a) - C (2 * t) * ∑ ν : Fin 3, sAct μ ν (fun b => pderiv ν (u b)) a := by
  simp only [kW, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    LinearMap.comp_apply, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, cw_apply, sW_apply,
    smul_eq_C_mul]
  rfl

/-- `k0` passes through the spin action. -/
theorem k0_sAct (t : ℝ) (μ α β : Fin 3) (g : W ℓ) (a : Fin ℓ → Fin 3) :
    k0 t μ (sAct α β g a) = sAct α β (fun b => k0 t μ (g b)) a :=
  (sAct_map (k0 t μ).toAddMonoidHom α β g a).symm

theorem pderiv_sAct (σ α β : Fin 3) (g : W ℓ) (a : Fin ℓ → Fin 3) :
    pderiv σ (sAct α β g a) = sAct α β (fun b => pderiv σ (g b)) a :=
  (sAct_map (pderiv σ).toLinearMap.toAddMonoidHom α β g a).symm

/-- `[k0_μ, ∂_σ]` under the spin action, summed. -/
private theorem comm_k0_pderiv_sum (t : ℝ) (μ ν : Fin 3) (u : W ℓ) (a : Fin ℓ → Fin 3) :
    ∑ σ, sAct ν σ (fun b => k0 t μ (pderiv σ (u b))) a -
        ∑ σ, sAct ν σ (fun b => pderiv σ (k0 t μ (u b))) a =
      C t * (sAct ν μ (fun b => lap (u b)) a -
        C 2 * ∑ σ, sAct ν σ (fun b => pderiv σ (pderiv μ (u b))) a) := by
  simp only [k0_pderiv, sAct_fun_add, sAct_fun_mul_left, sAct_fun_sub, Finset.sum_add_distrib,
    add_sub_cancel_left, ← Finset.mul_sum, Finset.sum_sub_distrib]
  congr 1
  congr 1
  rw [Finset.sum_eq_single μ (fun σ _ hσ => by simp [Ne.symm hσ, sAct_fun_zero]) (by simp)]
  simp

/-- The double commutator of the spin parts. -/
private theorem comm_spin_spin (μ ν : Fin 3) (u : W ℓ) (a : Fin ℓ → Fin 3) :
    ∑ ρ, ∑ σ, sAct μ ρ (sAct ν σ (fun b => pderiv ρ (pderiv σ (u b)))) a -
        ∑ ρ, ∑ σ, sAct ν ρ (sAct μ σ (fun b => pderiv ρ (pderiv σ (u b)))) a =
      ∑ σ, sAct μ σ (fun b => pderiv σ (pderiv ν (u b))) a -
        sAct μ ν (fun b => lap (u b)) a -
        ∑ ρ, sAct ν ρ (fun b => pderiv ρ (pderiv μ (u b))) a := by
  set g : Fin 3 → Fin 3 → W ℓ := fun ρ σ b => pderiv ρ (pderiv σ (u b)) with hg
  have gs : ∀ ρ σ, g ρ σ = g σ ρ := fun ρ σ => funext fun b => pderiv_comm ρ σ _
  have e2 : ∑ ρ, ∑ σ, sAct ν ρ (sAct μ σ (g ρ σ)) a =
      ∑ ρ, ∑ σ, sAct ν σ (sAct μ ρ (g ρ σ)) a := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ => by rw [gs]
  change ∑ ρ, ∑ σ, sAct μ ρ (sAct ν σ (g ρ σ)) a - ∑ ρ, ∑ σ, sAct ν ρ (sAct μ σ (g ρ σ)) a = _
  rw [e2, ← Finset.sum_sub_distrib]
  simp only [← Finset.sum_sub_distrib, sAct_comm]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have t1 : ∑ ρ, ∑ σ, (if ρ = ν then sAct μ σ (g ρ σ) a else 0) = ∑ σ, sAct μ σ (g ν σ) a := by
    rw [Finset.sum_comm]; simp [Finset.sum_ite_eq']
  have t2 : ∑ ρ, ∑ σ, (if μ = ν then sAct ρ σ (g ρ σ) a else 0) = 0 := by
    by_cases h : μ = ν
    · simp only [h, ite_true]
      exact sum_antisymm_eq_zero _ fun i j => by rw [sAct_antisymm, gs]
    · simp [h]
  have t3 : ∑ ρ, ∑ σ, (if ρ = σ then sAct μ ν (g ρ σ) a else 0) =
      sAct μ ν (fun b => lap (u b)) a := by
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [← sAct_fun_sum]
    simp [hg, lap_apply]
  have t4 : ∑ ρ, ∑ σ, (if μ = σ then sAct ρ ν (g ρ σ) a else 0) =
      -∑ ρ, sAct ν ρ (g ρ μ) a := by
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun ρ _ => sAct_antisymm ν ρ _ a
  rw [t1, t2, t3, t4]
  have t5 : ∑ σ, sAct μ σ (g ν σ) a = ∑ σ, sAct μ σ (fun b => pderiv σ (pderiv ν (u b))) a :=
    Finset.sum_congr rfl fun σ _ => by rw [gs]
  rw [t5]
  ring

/-- **The rescaled special conformal generators commute on spinning states.** -/
theorem kW_comm (t : ℝ) (μ ν : Fin 3) (u : W ℓ) : kW t μ (kW t ν u) = kW t ν (kW t μ u) := by
  funext a
  have hk : ∀ (c : ℝ) (f : V) (ρ : Fin 3), k0 t ρ (C c * f) = C c * k0 t ρ f := fun c f ρ => by
    rw [← C_mul_eq, map_smul, C_mul_eq]
  have hp : ∀ (c : ℝ) (f : V) (ρ : Fin 3), pderiv ρ (C c * f) = C c * pderiv ρ f :=
    fun c f ρ => pderiv_C_mul
  simp only [kW_apply, map_sub, map_sum, hk, hp, k0_sAct, pderiv_sAct, sAct_fun_sub,
    sAct_fun_sum, sAct_fun_mul_left, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have e1 := comm_k0_pderiv_sum t μ ν u a
  have e2 := comm_k0_pderiv_sum t ν μ u a
  have e3 := comm_spin_spin μ ν u a
  have a1 : sAct ν μ (fun b => lap (u b)) a = -sAct μ ν (fun b => lap (u b)) a :=
    sAct_antisymm _ _ _ _
  rw [k0_comm t μ ν]
  simp only [C_mul, map_ofNat] at e1 e2 ⊢
  linear_combination (-(2 * C t)) * e1 + (2 * C t) * e2 + (2 * C t) ^ 2 * e3 +
    (-(2 * C t * C t)) * a1

/-- Multiplication by `x_ρ` (the action of `P_ρ`). -/
def xW (ρ : Fin 3) : Module.End ℝ (W ℓ) := cw (LinearMap.mulLeft ℝ (X ρ))

@[simp] theorem xW_apply (ρ : Fin 3) (u : W ℓ) (a : Fin ℓ → Fin 3) : xW ρ u a = X ρ * u a := rfl

/-- The Euler operator on states. -/
def eW : Module.End ℝ (W ℓ) := cw eul

@[simp] theorem eW_apply (u : W ℓ) (a : Fin ℓ → Fin 3) : eW u a = eul (u a) := rfl

/-- `L_{αβ}` as a linear map. -/
def lRotL (α β : Fin 3) : V →ₗ[ℝ] V :=
  LinearMap.mulLeft ℝ (X α) ∘ₗ (pderiv β).toLinearMap -
    LinearMap.mulLeft ℝ (X β) ∘ₗ (pderiv α).toLinearMap

theorem lRotL_apply (α β : Fin 3) (f : V) : lRotL α β f = lRot α β f := rfl

/-- `M_{αβ} = L_{αβ} + S_{αβ}` on states. -/
def mW (α β : Fin 3) : Module.End ℝ (W ℓ) := cw (lRotL α β) + sW α β

theorem mW_apply (α β : Fin 3) (u : W ℓ) (a : Fin ℓ → Fin 3) :
    mW α β u a = lRot α β (u a) + sAct α β u a := rfl

theorem sAct_fun_ite (μ ν : Fin 3) (p : Prop) [Decidable p] (f : W ℓ) (a : Fin ℓ → Fin 3) :
    sAct μ ν (fun b => if p then f b else 0) a = if p then sAct μ ν f a else 0 := by
  split_ifs <;> simp [sAct_fun_zero]

theorem C_smul_apply (c : ℝ) (u : W ℓ) (a : Fin ℓ → Fin 3) : (c • u) a = C c * u a := by
  rw [Pi.smul_apply, smul_eq_C_mul]

/-- `K_μ P_ρ = P_ρ K_μ + δ_{μρ} (1 + 2t D) - 2t M_{μρ}` (rescaled). -/
theorem kW_xW (t : ℝ) (μ ρ : Fin 3) (u : W ℓ) :
    kW t μ (xW ρ u) = xW ρ (kW t μ u) + (if μ = ρ then u + (2 * t) • eW u else 0) -
      (2 * t) • mW μ ρ u := by
  funext a
  have hp : ∀ ν b, pderiv ν (X ρ * u b) = (if ν = ρ then u b else 0) + X ρ * pderiv ν (u b) :=
    fun ν b => pderiv_X_mul ν ρ (u b)
  simp only [kW_apply, xW_apply, k0_X_mul, hp, sAct_fun_add, sAct_fun_ite, sAct_fun_mul_left,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Pi.add_apply,
    Pi.sub_apply, C_smul_apply, mW_apply, lRot, ← Finset.mul_sum]
  split_ifs with h
  · simp only [Pi.add_apply, C_smul_apply, eW_apply]; ring
  · simp only [Pi.zero_apply]; ring

/-- `[K_ρ, D] = K_ρ` (rescaled). -/
theorem kW_eW (t : ℝ) (ρ : Fin 3) (u : W ℓ) : kW t ρ (eW u) = eW (kW t ρ u) + kW t ρ u := by
  funext a
  have he : ∀ (c : ℝ) (f : V), eul (C c * f) = C c * eul f := eul_C_mul
  simp only [kW_apply, eW_apply, Pi.add_apply, k0_eul, pderiv_eul, sAct_fun_add, map_sub,
    he, map_sum, Finset.sum_add_distrib]
  simp only [show ∀ ν, eul (sAct ρ ν (fun b => pderiv ν (u b)) a) =
    sAct ρ ν (fun b => eul (pderiv ν (u b))) a from fun ν =>
      (sAct_map eul.toAddMonoidHom ρ ν _ a).symm]
  ring

theorem eW_xW (ρ : Fin 3) (u : W ℓ) : eW (xW ρ u) = xW ρ (eW u) + xW ρ u := by
  funext a
  simp only [eW_apply, xW_apply, Pi.add_apply, eul_X_mul]
  ring

theorem lRot_X_mul (α β ρ : Fin 3) (g : V) : lRot α β (X ρ * g) = X ρ * lRot α β g +
    (if β = ρ then X α * g else 0) - (if α = ρ then X β * g else 0) := by
  simp only [lRot, pderiv_X_mul]
  by_cases h1 : β = ρ <;> by_cases h2 : α = ρ <;> simp [h1, h2] <;> ring

/-- `[M_{αβ}, P_ρ] = δ_{βρ} P_α - δ_{αρ} P_β`. -/
theorem mW_xW (α β ρ : Fin 3) (u : W ℓ) :
    mW α β (xW ρ u) = xW ρ (mW α β u) + (if β = ρ then xW α u else 0) -
      (if α = ρ then xW β u else 0) := by
  funext a
  have hs : sAct α β (xW ρ u) a = X ρ * sAct α β u a := sAct_fun_mul_left _ _ _ _ _
  rw [mW_apply, hs]
  simp only [mW_apply, xW_apply, lRot_X_mul, Pi.add_apply, Pi.sub_apply]
  split_ifs <;> simp <;> ring

theorem lRot_antisymm (α β : Fin 3) (f : V) : lRot β α f = -lRot α β f := by
  simp only [lRot]; ring

theorem mW_antisymm (α β : Fin 3) (u : W ℓ) : mW β α u = -mW α β u := by
  funext a
  simp only [mW_apply, Pi.neg_apply, lRot_antisymm α β, sAct_antisymm α β]
  ring

/-- Spin part of `[K_ρ, M_{αβ}]`. -/
private theorem comm_spin_rot (ρ α β : Fin 3) (g : Fin 3 → W ℓ) (a : Fin ℓ → Fin 3) :
    ∑ ν, (sAct ρ ν (sAct α β (g ν)) a - sAct α β (sAct ρ ν (g ν)) a) =
      sAct ρ β (g α) a - sAct ρ α (g β) a + (if α = ρ then ∑ ν, sAct β ν (g ν) a else 0) -
        (if β = ρ then ∑ ν, sAct α ν (g ν) a else 0) := by
  simp only [sAct_comm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  have h1 : ∑ ν, (if ρ = α then sAct ν β (g ν) a else 0) =
      -(if α = ρ then ∑ ν, sAct β ν (g ν) a else 0) := by
    by_cases h : ρ = α
    · subst h; simp only [ite_true, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun ν _ => sAct_antisymm _ _ _ _
    · simp [h, Ne.symm h]
  have h2 : ∑ ν, (if ρ = β then sAct ν α (g ν) a else 0) =
      -(if β = ρ then ∑ ν, sAct α ν (g ν) a else 0) := by
    by_cases h : ρ = β
    · subst h; simp only [ite_true, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun ν _ => sAct_antisymm _ _ _ _
    · simp [h, Ne.symm h]
  rw [h1, h2]
  ring

/-- **`K` is a vector:** `[K_ρ, M_{αβ}] = δ_{αρ} K_β - δ_{βρ} K_α` on spinning states. -/
theorem kW_mW (t : ℝ) (ρ α β : Fin 3) (u : W ℓ) :
    kW t ρ (mW α β u) = mW α β (kW t ρ u) + (if α = ρ then kW t β u else 0) -
      (if β = ρ then kW t α u else 0) := by
  funext a
  have hk : ∀ (c : ℝ) (f : V), lRot α β (C c * f) = C c * lRot α β f := fun c f => by
    simp only [lRot, pderiv_C_mul]; ring
  have hls : ∀ f g : V, lRot α β (f - g) = lRot α β f - lRot α β g := fun f g => by
    simp only [lRot, map_sub]; ring
  have hlsum : ∀ (f : Fin 3 → V), lRot α β (∑ ν, f ν) = ∑ ν, lRot α β (f ν) := fun f => by
    simp only [lRot, map_sum, Finset.mul_sum, Finset.sum_sub_distrib]
  have hlS : ∀ (μ ν : Fin 3) (g : W ℓ), lRot α β (sAct μ ν g a) =
      sAct μ ν (fun b => lRot α β (g b)) a := fun μ ν g =>
    (sAct_map (lRotL α β).toAddMonoidHom μ ν g a).symm
  have e := comm_spin_rot ρ α β (fun ν b => pderiv ν (u b)) a
  have hkb : sAct α β (kW t ρ u) a = sAct α β (fun b => k0 t ρ (u b)) a -
      C (2 * t) * ∑ ν, sAct α β (sAct ρ ν (fun b => pderiv ν (u b))) a := by
    have : (kW t ρ u) = fun b => k0 t ρ (u b) -
        C (2 * t) * ∑ ν, sAct ρ ν (fun b => pderiv ν (u b)) b := funext fun b => kW_apply t ρ u b
    rw [this, sAct_fun_sub, sAct_fun_mul_left, sAct_fun_sum]
  rw [Pi.sub_apply, Pi.add_apply, mW_apply α β (kW t ρ u), hkb]
  simp only [kW_apply, mW_apply, map_add, k0_lRot, k0_sAct, pderiv_lRot, pderiv_sAct,
    sAct_fun_add, sAct_fun_sub, sAct_fun_ite, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, hls, hk, hlsum, hlS] at e ⊢
  split_ifs at e ⊢ with h1 h2 h2 <;> simp only [Pi.zero_apply, kW_apply] at e ⊢ <;>
    linear_combination (-(C (2 * t))) * e

/-- `K` kills constants. -/
theorem kW_const (t : ℝ) (μ : Fin 3) (c : (Fin ℓ → Fin 3) → ℝ) :
    kW t μ (fun b => C (c b)) = 0 := by
  funext a
  simp [kW_apply, k0_C, sAct_fun_zero]

/-! ### The Verma pairing on spinning states -/

section Pairing

variable {M : Type*} [AddCommGroup M] [Module ℝ M]

/-- `A₀^{s₀} A₁^{s₁} A₂^{s₂}` on a module. -/
def opMonoG (A : Fin 3 → Module.End ℝ M) (s : Fin 3 →₀ ℕ) : Module.End ℝ M :=
  A 0 ^ s 0 * A 1 ^ s 1 * A 2 ^ s 2

/-- The left functional `p ↦ ev ∘ p(A)` for commuting `A`. -/
def leftG (A : Fin 3 → Module.End ℝ M) (ev : M →ₗ[ℝ] ℝ) : V →ₗ[ℝ] (M →ₗ[ℝ] ℝ) :=
  Finsupp.lsum ℝ (fun s : Fin 3 →₀ ℕ => LinearMap.smulRight LinearMap.id (ev ∘ₗ opMonoG A s))
    ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv ℝ).toLinearMap

theorem leftG_monomial (A : Fin 3 → Module.End ℝ M) (ev : M →ₗ[ℝ] ℝ) (s : Fin 3 →₀ ℕ)
    (r : ℝ) : leftG A ev (monomial s r) = r • (ev ∘ₗ opMonoG A s) :=
  sum_monomial_eq <| by simp

theorem leftG_C (A : Fin 3 → Module.End ℝ M) (ev : M →ₗ[ℝ] ℝ) (r : ℝ) (q : M) :
    leftG A ev (C r) q = r * ev q := by
  rw [C_apply, leftG_monomial]
  simp [opMonoG]

theorem opMonoG_add_single (A : Fin 3 → Module.End ℝ M) (hA : ∀ i j, Commute (A i) (A j))
    (s : Fin 3 →₀ ℕ) (μ : Fin 3) :
    opMonoG A (s + Finsupp.single μ 1) = opMonoG A s * A μ := by
  have c : ∀ i (t : Fin 3 →₀ ℕ), Commute (A i) (opMonoG A t) := fun i t =>
    (((hA i 0).pow_right _).mul_right ((hA i 1).pow_right _)).mul_right ((hA i 2).pow_right _)
  rw [← (c μ s).eq]
  unfold opMonoG
  fin_cases μ <;> simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply] <;>
    norm_num <;> simp only [pow_succ', mul_assoc]
  · calc A 0 ^ s 0 * (A 1 * A 1 ^ s 1 * A 2 ^ s 2)
          = (A 0 ^ s 0 * A 1) * (A 1 ^ s 1 * A 2 ^ s 2) := by simp only [mul_assoc]
        _ = (A 1 * A 0 ^ s 0) * (A 1 ^ s 1 * A 2 ^ s 2) := by
          rw [((hA 1 0).pow_right (s 0)).eq]
        _ = _ := by simp only [mul_assoc]
  · calc A 0 ^ s 0 * (A 1 ^ s 1 * A 2) * A 2 ^ s 2
          = (A 0 ^ s 0 * A 1 ^ s 1) * A 2 * A 2 ^ s 2 := by simp only [mul_assoc]
        _ = A 2 * (A 0 ^ s 0 * A 1 ^ s 1) * A 2 ^ s 2 := by
          rw [((hA 2 0).pow_right (s 0) |>.mul_right ((hA 2 1).pow_right (s 1))).eq]
        _ = _ := by simp only [mul_assoc]

theorem leftG_X_mul (A : Fin 3 → Module.End ℝ M) (hA : ∀ i j, Commute (A i) (A j))
    (ev : M →ₗ[ℝ] ℝ) (μ : Fin 3) (p : V) (q : M) :
    leftG A ev (X μ * p) q = leftG A ev p (A μ q) := by
  induction p using MvPolynomial.induction_on' with
  | monomial s r =>
    rw [X, monomial_mul_monomial, one_mul, add_comm, leftG_monomial, leftG_monomial,
      opMonoG_add_single A hA]
    rfl
  | add p p' hp hp' => simp only [mul_add, map_add, LinearMap.add_apply, hp, hp']

end Pairing

theorem kW_commute (t : ℝ) (i j : Fin 3) : Commute (kW (ℓ := ℓ) t i) (kW t j) :=
  LinearMap.ext fun u => kW_comm t i j u

/-- Constant coefficient of component `a`. -/
def evA (a : Fin ℓ → Fin 3) : W ℓ →ₗ[ℝ] ℝ := cst ∘ₗ LinearMap.proj a

theorem evA_apply (a : Fin ℓ → Fin 3) (u : W ℓ) : evA a u = constantCoeff (u a) := rfl

/-- **The rescaled Verma pairing** `B_t(p, q) = ∑_a (p_a(K) q)_a(0)` with `K = K/(2Δ)`,
`t = 1/(2Δ)`. -/
def bt (t : ℝ) : W ℓ →ₗ[ℝ] W ℓ →ₗ[ℝ] ℝ :=
  ∑ a, leftG (kW t) (evA a) ∘ₗ LinearMap.proj a

theorem bt_apply (t : ℝ) (p q : W ℓ) : bt t p q = ∑ a, leftG (kW t) (evA a) (p a) q := by
  simp [bt, LinearMap.sum_apply]

/-- `B(P_ρ p, q) = B(p, K_ρ q)`. -/
theorem bt_xW (t : ℝ) (ρ : Fin 3) (p q : W ℓ) : bt t (xW ρ p) q = bt t p (kW t ρ q) := by
  simp only [bt_apply, xW_apply, leftG_X_mul (kW t) (kW_commute t)]

theorem bt_const (t : ℝ) (c : (Fin ℓ → Fin 3) → ℝ) (q : W ℓ) :
    bt t (fun b => C (c b)) q = ∑ a, c a * constantCoeff (q a) := by
  simp only [bt_apply, leftG_C, evA_apply]

/-- Induction over states: constants, sums, multiplication by `x_ρ`. -/
theorem W_induction {P : W ℓ → Prop} (hadd : ∀ p q, P p → P q → P (p + q))
    (hC : ∀ c : (Fin ℓ → Fin 3) → ℝ, P (fun b => C (c b))) (hX : ∀ ρ p, P p → P (xW ρ p))
    (p : W ℓ) : P p := by
  classical
  have hs : ∀ (a : Fin ℓ → Fin 3) (f : V), P (Pi.single a f) := by
    intro a f
    induction f using MvPolynomial.induction_on with
    | C r =>
      convert hC (Pi.single a r) using 1
      funext b
      by_cases h : b = a
      · subst h; simp
      · simp [h]
    | add f g hf hg => rw [Pi.single_add]; exact hadd _ _ hf hg
    | mul_X f ρ ih =>
      convert hX ρ _ ih using 1
      funext b
      by_cases h : b = a
      · subst h; simp [mul_comm]
      · simp [h]
  have h0 : P 0 := by convert hC 0 using 1; funext b; simp
  rw [← Finset.univ_sum_single p]
  induction (Finset.univ : Finset (Fin ℓ → Fin 3)) using Finset.induction_on with
  | empty => simpa using h0
  | insert a s ha ih => rw [Finset.sum_insert ha]; exact hadd _ _ (hs a _) ih

/-! ### Symmetry of the pairing -/

theorem tensorS_antisymm (μ ν : Fin 3) (a b : Fin ℓ → Fin 3) :
    tensorS ℓ μ ν a b = -tensorS ℓ μ ν b a := by
  simp only [tensorS, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e : (∀ i, i ≠ k → a i = b i) ↔ (∀ i, i ≠ k → b i = a i) :=
    forall_congr' fun i => imp_congr_right fun _ => eq_comm
  have hv : vectorS μ ν (a k) (b k) = -vectorS μ ν (b k) (a k) := by simp only [vectorS]; ring
  split_ifs with h1 h2 h2
  · exact hv
  · exact absurd (e.mp h1) h2
  · exact absurd (e.mpr h2) h1
  · simp

theorem sum_sAct_mul (μ ν : Fin 3) (c d : (Fin ℓ → Fin 3) → ℝ) :
    ∑ a, sAct μ ν c a * d a = -∑ a, c a * sAct μ ν d a := by
  simp only [sAct_eq_tensorS, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  rw [tensorS_antisymm μ ν a b]; ring

theorem constantCoeff_eul (f : V) : constantCoeff (eul f) = 0 := by
  simp [eul_apply]

theorem constantCoeff_lRot (α β : Fin 3) (f : V) : constantCoeff (lRot α β f) = 0 := by
  simp [lRot]

theorem constantCoeff_sAct (μ ν : Fin 3) (u : W ℓ) (a : Fin ℓ → Fin 3) :
    constantCoeff (sAct μ ν u a) = sAct μ ν (fun b => constantCoeff (u b)) a :=
  (sAct_map (constantCoeff : V →+* ℝ).toAddMonoidHom μ ν u a).symm

theorem eW_const (c : (Fin ℓ → Fin 3) → ℝ) : eW (fun b => C (c b)) = 0 := by
  funext a; simp [eul_apply]

theorem mW_const (α β : Fin 3) (c : (Fin ℓ → Fin 3) → ℝ) :
    mW α β (fun b => C (c b)) = fun b => C (sAct α β c b) := by
  funext a
  have h := sAct_map (C : ℝ →+* V).toAddMonoidHom α β c a
  simp only [RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass] at h
  rw [mW_apply, h]
  simp [lRot]

theorem bt_add_left (t : ℝ) (p p' q : W ℓ) : bt t (p + p') q = bt t p q + bt t p' q := by
  rw [map_add, LinearMap.add_apply]

theorem bt_smul_left (t c : ℝ) (p q : W ℓ) : bt t (c • p) q = c * bt t p q := by
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul]

theorem bt_smul_right (t c : ℝ) (p q : W ℓ) : bt t p (c • q) = c * bt t p q := by
  rw [map_smul, smul_eq_mul]

theorem bt_ite_left (t : ℝ) (P : Prop) [Decidable P] (p q : W ℓ) :
    bt t (if P then p else 0) q = if P then bt t p q else 0 := by
  split_ifs <;> simp

theorem bt_ite_right (t : ℝ) (P : Prop) [Decidable P] (p q : W ℓ) :
    bt t p (if P then q else 0) = if P then bt t p q else 0 := by
  split_ifs <;> simp

/-- `D` is self-adjoint. -/
theorem bt_eW (t : ℝ) (q r : W ℓ) : bt t (eW q) r = bt t q (eW r) := by
  induction q using W_induction generalizing r with
  | hadd p p' hp hp' => rw [map_add, bt_add_left, bt_add_left, hp, hp']
  | hC c =>
    rw [eW_const, map_zero, LinearMap.zero_apply, bt_const]
    simp [eW_apply, constantCoeff_eul]
  | hX σ p ih => rw [eW_xW, bt_add_left, bt_xW, bt_xW, bt_xW, ih, kW_eW, map_add]

/-- `M` is antisymmetric. -/
theorem bt_mW (t : ℝ) (α β : Fin 3) (q r : W ℓ) : bt t (mW α β q) r = -bt t q (mW α β r) := by
  induction q using W_induction generalizing r with
  | hadd p p' hp hp' => rw [map_add, bt_add_left, bt_add_left, hp, hp', neg_add]
  | hC c =>
    rw [mW_const, bt_const, bt_const]
    simp only [mW_apply, map_add, constantCoeff_lRot, zero_add, constantCoeff_sAct]
    exact sum_sAct_mul α β c _
  | hX σ p ih =>
    rw [mW_xW, bt_xW, kW_mW]
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, bt_ite_left,
      bt_ite_right, bt_xW, ih]
    split_ifs <;> ring

/-- `P_ρ` and `K_ρ` are adjoint in either slot. -/
theorem bt_xW_right (t : ℝ) (ρ : Fin 3) (q r : W ℓ) : bt t q (xW ρ r) = bt t (kW t ρ q) r := by
  induction q using W_induction generalizing r with
  | hadd p p' hp hp' => rw [bt_add_left, (kW t ρ).map_add, bt_add_left, hp, hp']
  | hC c =>
    rw [kW_const, map_zero, LinearMap.zero_apply, bt_const]
    simp
  | hX σ p ih =>
    rw [bt_xW, kW_xW, kW_xW]
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, bt_ite_left,
      bt_ite_right, bt_smul_left, bt_smul_right, bt_xW, ih, bt_eW, bt_mW, mW_antisymm ρ σ,
      map_neg, eq_comm (a := ρ)]

theorem bt_const_right (t : ℝ) (q : W ℓ) (c : (Fin ℓ → Fin 3) → ℝ) :
    bt t q (fun b => C (c b)) = ∑ a, constantCoeff (q a) * c a := by
  induction q using W_induction with
  | hadd p p' hp hp' =>
    rw [bt_add_left, hp, hp', ← Finset.sum_add_distrib]
    simp [add_mul]
  | hC d => rw [bt_const]; simp
  | hX σ p _ => rw [bt_xW, kW_const, map_zero]; simp

/-- **The Verma pairing is symmetric.** -/
theorem bt_symm (t : ℝ) (p q : W ℓ) : bt t p q = bt t q p := by
  induction p using W_induction generalizing q with
  | hadd p p' hp hp' => rw [bt_add_left, map_add, hp, hp']
  | hC c => rw [bt_const, bt_const_right]; simp [mul_comm]
  | hX σ p ih => rw [bt_xW, ih, bt_xW_right]

/-! ### Dependence on `t` -/

theorem kW_affine (t : ℝ) (μ : Fin 3) (u : W ℓ) :
    kW t μ u = kW 0 μ u + t • (kW 1 μ u - kW 0 μ u) := by
  funext a
  simp only [Pi.add_apply, Pi.sub_apply, C_smul_apply, kW_apply, k0_apply, C_mul, map_ofNat,
    map_zero, map_one]
  ring

theorem bt_continuous (p q : W ℓ) : Continuous fun t => bt t p q := by
  induction p using W_induction generalizing q with
  | hadd p p' hp hp' => simp only [bt_add_left]; exact (hp q).add (hp' q)
  | hC c => simp only [bt_const]; exact continuous_const
  | hX σ p ih =>
    simp only [bt_xW]
    have e : ∀ t, bt t p (kW t σ q) = bt t p (kW 0 σ q) + t * bt t p (kW 1 σ q - kW 0 σ q) :=
      fun t => by rw [kW_affine t σ q, map_add, bt_smul_right]
    simp only [e]
    exact (ih _).add (continuous_id.mul (ih _))

/-- At `t = 0` the pairing is the Fischer pairing, componentwise. -/
theorem bt_zero (p q : W ℓ) : bt 0 p q = ∑ a, ff (p a) (q a) := by
  induction p using W_induction generalizing q with
  | hadd p p' hp hp' =>
    rw [bt_add_left, hp, hp', ← Finset.sum_add_distrib]
    simp [map_add]
  | hC c => rw [bt_const]; simp [ff_C]
  | hX σ p ih =>
    rw [bt_xW, ih]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [xW_apply, ff_X_mul]
    congr 1
    simp [kW_apply, k0_apply]

/-! ### Level-`n` states and the null-vector argument -/

/-- Every component is homogeneous of degree `n`. -/
def IsHom (n : ℕ) (u : W ℓ) : Prop := ∀ a, (u a).IsHomogeneous n

theorem isHomogeneous_sAct {n : ℕ} {u : W ℓ} (h : IsHom n u) (μ ν : Fin 3)
    (a : Fin ℓ → Fin 3) : (sAct μ ν u a).IsHomogeneous n := by
  rw [← mem_homogeneousSubmodule]
  have hm : ∀ b, u b ∈ homogeneousSubmodule (Fin 3) ℝ n := fun b =>
    (mem_homogeneousSubmodule _ _).mpr (h b)
  refine Submodule.sum_mem _ fun k _ => Submodule.sub_mem _ ?_ ?_ <;>
    split_ifs <;> first | exact hm _ | exact Submodule.zero_mem _

theorem isHom_kW (t : ℝ) (μ : Fin 3) {n : ℕ} {u : W ℓ} (h : IsHom (n + 1) u) :
    IsHom n (kW t μ u) := by
  intro a
  have hd : ∀ ν b, (pderiv ν (u b)).IsHomogeneous n := fun ν b => by
    simpa using (h b).pderiv (i := ν)
  have hl : (X μ * lap (u a)).IsHomogeneous n := by
    rcases n with _ | m
    · rw [lap_eq_zero_of_lt_two (h a) (by norm_num), mul_zero]
      exact isHomogeneous_zero _ _ _
    · have := (isHomogeneous_X ℝ μ).mul (isHomogeneous_lap (h a))
      convert this using 1
      omega
  rw [kW_apply, k0_apply, eul_of_isHomogeneous (hd μ a)]
  simp only [← smul_eq_C_mul]
  rw [← mem_homogeneousSubmodule] at hl ⊢
  have hd' : ∀ ν b, pderiv ν (u b) ∈ homogeneousSubmodule (Fin 3) ℝ n := fun ν b =>
    (mem_homogeneousSubmodule _ _).mpr (hd ν b)
  have hs : ∀ ν, sAct μ ν (fun b => pderiv ν (u b)) a ∈ homogeneousSubmodule (Fin 3) ℝ n :=
    fun ν => (mem_homogeneousSubmodule _ _).mpr (isHomogeneous_sAct (fun b => hd ν b) μ ν a)
  exact Submodule.sub_mem _ (Submodule.add_mem _ (hd' μ a) (Submodule.smul_mem _ _
    (Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (hd' μ a))) hl)))
    (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun ν _ => hs ν))

theorem isHom_xW (ρ : Fin 3) {n : ℕ} {u : W ℓ} (h : IsHom n u) : IsHom (n + 1) (xW ρ u) :=
  fun a => by
    change (X ρ * u a).IsHomogeneous (n + 1)
    rw [add_comm]
    exact (isHomogeneous_X ℝ ρ).mul (h a)

theorem symTr_kW (t : ℝ) (μ : Fin 3) {u : W ℓ} (h : SymTr u) : SymTr (kW t μ u) := by
  have e : kW t μ u = fun a => k0 t μ (u a) -
      C (2 * t) * ∑ ν : Fin 3, sAct μ ν (fun b => pderiv ν (u b)) a := funext (kW_apply t μ u)
  rw [e]
  exact symTr_sub (symTr_map (k0 t μ).toAddMonoidHom h) (symTr_mul_left _ (symTr_sum _
    fun ν _ => symTr_sAct μ ν (symTr_map ((pderiv ν).toLinearMap.toAddMonoidHom) h)))

theorem symTr_xW (ρ : Fin 3) {u : W ℓ} (h : SymTr u) : SymTr (xW ρ u) :=
  symTr_mul_left (X ρ) h

theorem sum_pderiv_k0 (t : ℝ) (f : V) :
    ∑ μ, pderiv μ (k0 t μ f) = lap f + C t * (eul (lap f) - lap f) := by
  have h1 : ∀ μ, pderiv μ (k0 t μ f) = pderiv μ (pderiv μ f) + C t * (C 2 *
      (pderiv μ (pderiv μ f) + eul (pderiv μ (pderiv μ f))) -
        (lap f + X μ * pderiv μ (lap f))) := by
    intro μ
    rw [k0_apply, map_add, pderiv_C_mul, map_sub, pderiv_C_mul, pderiv_eul, pderiv_X_mul]
    simp only [ite_true]
  have hL : ∑ μ, pderiv μ (pderiv μ f) = lap f := (lap_apply f).symm
  have hE : ∑ μ, eul (pderiv μ (pderiv μ f)) = eul (lap f) := by rw [← map_sum, hL]
  have hX : ∑ μ, X μ * pderiv μ (lap f) = eul (lap f) := (eul_apply _).symm
  simp only [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, hL, hE, hX, map_ofNat]
  ring

theorem coeff_sAct (m : Fin 3 →₀ ℕ) (μ ν : Fin 3) (u : W ℓ) (a : Fin ℓ → Fin 3) :
    (sAct μ ν u a).coeff m = sAct μ ν (fun b => (u b).coeff m) a :=
  (sAct_map (coeffAddMonoidHom m) μ ν u a).symm

/-- **The null-vector argument.** A nonzero level-`n` state killed by every `K_μ` would make
the spin matrix `A = ∑ S_{μν} ⊗ e_ν` have eigenvalue `1/(2t) + n - 1 > ℓ + 1`. -/
theorem eq_zero_of_kW_eq_zero {t : ℝ} (ht0 : 0 < t) (ht : t * (2 * ((ℓ : ℝ) + 1)) < 1)
    {n : ℕ} (hn : 1 ≤ n) {v : W ℓ} (hv : IsHom n v) (hs : SymTr v)
    (hK : ∀ μ, kW t μ v = 0) : v = 0 := by
  have hℓ : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
  have ht1 : t < 1 / 2 := by nlinarith
  -- `v` is harmonic
  have hlap : ∀ a, lap (v a) = 0 := by
    intro a
    rcases lt_or_ge n 2 with h2 | h2
    · exact lap_eq_zero_of_lt_two (hv a) h2
    have e : ∑ μ, pderiv μ (kW t μ v a) = 0 := by simp [hK]
    have hsp : ∑ μ, ∑ ν, sAct μ ν (fun b => pderiv μ (pderiv ν (v b))) a = 0 :=
      sum_antisymm_eq_zero _ fun μ ν => by
        have hc : ∀ b, pderiv ν (pderiv μ (v b)) = pderiv μ (pderiv ν (v b)) :=
          fun b => pderiv_comm ν μ (v b)
        rw [sAct_antisymm]
        simp only [hc]
    simp only [kW_apply, map_sub, pderiv_C_mul, map_sum, pderiv_sAct, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hsp, mul_zero, sub_zero, sum_pderiv_k0,
      eul_of_isHomogeneous (isHomogeneous_lap (hv a))] at e
    have e2 : C (1 + t * (((n - 2 : ℕ) : ℝ) - 1)) * lap (v a) = 0 := by
      rw [← e]; simp only [map_add, map_mul, map_sub, map_one, map_natCast]; ring
    have hc : (1 + t * (((n - 2 : ℕ) : ℝ) - 1)) ≠ 0 := by
      have : (0 : ℝ) ≤ ((n - 2 : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith
    exact (mul_eq_zero.mp e2).resolve_left (by simpa only [C_eq_zero] using hc)
  have hd : ∀ μ b, (pderiv μ (v b)).IsHomogeneous (n - 1) := fun μ b => (hv b).pderiv
  by_contra hv0
  obtain ⟨a0, ha0⟩ : ∃ a, v a ≠ 0 := by
    by_contra h; push Not at h; exact hv0 (funext h)
  obtain ⟨ν0, hν0⟩ : ∃ ν, pderiv ν (v a0) ≠ 0 := by
    by_contra h; push Not at h
    have e := eul_of_isHomogeneous (hv a0)
    simp only [eul_apply, h, mul_zero, Finset.sum_const_zero] at e
    have hn0 : (C (n : ℝ) : V) ≠ 0 := by
      simp only [ne_eq, C_eq_zero, Nat.cast_eq_zero]; omega
    exact ha0 ((mul_eq_zero.mp e.symm).resolve_left hn0)
  obtain ⟨m, hm⟩ : ∃ m, (pderiv ν0 (v a0)).coeff m ≠ 0 := by
    by_contra h; push Not at h; exact hν0 (MvPolynomial.ext _ _ fun m => by simp [h m])
  set Wc : Fin 3 → (Fin ℓ → Fin 3) → ℝ := fun ν b => (pderiv ν (v b)).coeff m with hWc
  have hWne : Wc ≠ 0 := fun h => hm (by simpa [hWc] using congrFun (congrFun h ν0) a0)
  have hWs : ∀ ν, SymTr (Wc ν) := fun ν =>
    symTr_map (coeffAddMonoidHom m) (symTr_map (pderiv ν).toLinearMap.toAddMonoidHom hs)
  obtain ⟨k, hkdef⟩ : ∃ k : ℝ, k = ((n - 1 : ℕ) : ℝ) := ⟨_, rfl⟩
  have hk : 0 ≤ k := hkdef ▸ Nat.cast_nonneg _
  have heig : ∀ μ b, aOp Wc μ b = ((1 + 2 * t * k) / (2 * t)) * Wc μ b := by
    intro μ b
    have e := congrFun (hK μ) b
    rw [kW_apply, k0_apply, hlap b, eul_of_isHomogeneous (hd μ b)] at e
    have e2 := congrArg (coeffAddMonoidHom m) e
    simp only [map_add, map_sub, map_zero, coeffAddMonoidHom_apply, coeff_C_mul,
      mul_zero, coeff_sAct, Pi.zero_apply, sub_zero, MvPolynomial.coeff_sum] at e2
    rw [← hkdef] at e2
    have h2t : (2 * t) ≠ 0 := by positivity
    rw [aOp, hWc, div_mul_eq_mul_div, eq_div_iff h2t]
    linear_combination (-1 : ℝ) * e2
  have hle := eigen_le hWs hWne _ heig
  rw [div_le_iff₀ (by positivity)] at hle
  nlinarith

/-- **Nondegeneracy:** for `0 < t < 1/(2(ℓ+1))` the pairing has trivial radical on every level
of symmetric traceless states. -/
theorem bt_nondeg {t : ℝ} (ht0 : 0 < t) (ht : t * (2 * ((ℓ : ℝ) + 1)) < 1) :
    ∀ (n : ℕ) (v : W ℓ), IsHom n v → SymTr v →
      (∀ w : W ℓ, IsHom n w → SymTr w → bt t v w = 0) → v = 0 := by
  intro n
  induction n with
  | zero =>
    intro v hv hs hrad
    have hvC : ∀ b, v b = C (constantCoeff (v b)) := fun b =>
      (eq_C_of_isHomogeneous_zero (hv b)).trans (by rw [constantCoeff_eq])
    have hv' : v = fun b => C (constantCoeff (v b)) := funext hvC
    have h2 : bt t (fun b => C (constantCoeff (v b))) v = 0 := by
      rw [← hv']; exact hrad v hv hs
    rw [bt_const] at h2
    have hz : ∀ a, constantCoeff (v a) = 0 := fun a =>
      mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
        (fun a _ => mul_self_nonneg _)).mp h2 a (Finset.mem_univ _))
    funext a
    rw [hvC a, hz a, map_zero]
    rfl
  | succ n ih =>
    intro v hv hs hrad
    refine eq_zero_of_kW_eq_zero ht0 ht (Nat.succ_pos n) hv hs fun μ =>
      ih _ (isHom_kW t μ hv) (symTr_kW t μ hs) fun w hw hws => ?_
    rw [bt_symm, ← bt_xW, bt_symm]
    exact hrad _ (isHom_xW μ hw) (symTr_xW μ hws)

/-- **Positivity at `t = 0`** (the Fischer pairing, `Δ → ∞`). -/
theorem bt_zero_pos {n : ℕ} {v : W ℓ} (hv : IsHom n v) (h0 : v ≠ 0) : 0 < bt 0 v v := by
  rw [bt_zero]
  obtain ⟨a0, ha0⟩ : ∃ a, v a ≠ 0 := by
    by_contra h; push Not at h; exact h0 (funext h)
  exact Finset.sum_pos' (fun a _ => ff_self_nonneg (hv a))
    ⟨a0, Finset.mem_univ _, ff_self_pos (hv a0) ha0⟩

/-! ### Coordinates: sorted words with symmetric traceless slices -/

/-- The basis state `P_w |b⟩`. -/
def st (w : List (Fin 3)) (b : Fin ℓ → Fin 3) : W ℓ := Pi.single b (wp w)

theorem st_cons (ρ : Fin 3) (w : List (Fin 3)) (b : Fin ℓ → Fin 3) :
    st (ρ :: w) b = xW ρ (st w b) := by
  funext a
  by_cases h : a = b
  · subst h; simp [st, wp_cons]
  · simp [st, h]

theorem st_nil (b : Fin ℓ → Fin 3) :
    st [] b = fun a => C ((Pi.single b (1 : ℝ) : (Fin ℓ → Fin 3) → ℝ) a) := by
  funext a
  by_cases h : a = b
  · subst h; simp [st, wp_nil]
  · simp [st, h]

/-- The state of a coefficient vector on level-`n` word states. -/
def vecL (n : ℕ) : (VState (Fin ℓ → Fin 3) n → ℝ) →ₗ[ℝ] W ℓ where
  toFun z := ∑ p, z p • st (List.ofFn p.1) p.2
  map_add' z z' := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c z := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

theorem vecL_def {n : ℕ} (z : VState (Fin ℓ → Fin 3) n → ℝ) :
    vecL n z = ∑ p, z p • st (List.ofFn p.1) p.2 := rfl

theorem vecL_apply {n : ℕ} (z : VState (Fin ℓ → Fin 3) n → ℝ) (a : Fin ℓ → Fin 3) :
    vecL n z a = ∑ u : Fin n → Fin 3, C (z (u, a)) * wp (List.ofFn u) := by
  rw [vecL_def, Finset.sum_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_eq_single a]
  · simp [st, smul_eq_C_mul]
  · intro b _ hb; simp [st, Ne.symm hb]
  · simp

/-- Reduced coefficient vectors: supported on sorted words, symmetric traceless slices. -/
def Dsub (n : ℕ) : Submodule ℝ (VState (Fin ℓ → Fin 3) n → ℝ) where
  carrier := {z | (∀ w a, ¬ Monotone w → z (w, a) = 0) ∧ ∀ w, SymTr fun a => z (w, a)}
  add_mem' {z z'} hz hz' :=
    ⟨fun w a hw => by simp [hz.1 w a hw, hz'.1 w a hw], fun w => symTr_add (hz.2 w) (hz'.2 w)⟩
  zero_mem' := ⟨fun _ _ _ => rfl, fun _ => symTr_zero⟩
  smul_mem' c z hz := ⟨fun w a hw => by simp [hz.1 w a hw], fun w => symTr_mul_left c (hz.2 w)⟩

theorem mem_Dsub {n : ℕ} {z : VState (Fin ℓ → Fin 3) n → ℝ} :
    z ∈ Dsub n ↔ (∀ w a, ¬ Monotone w → z (w, a) = 0) ∧ ∀ w, SymTr fun a => z (w, a) :=
  Iff.rfl

theorem isHom_vecL {n : ℕ} (z : VState (Fin ℓ → Fin 3) n → ℝ) : IsHom n (vecL n z) := fun a => by
  rw [vecL_apply]
  exact IsHomogeneous.sum _ _ _ fun u _ => by
    simpa using (isHomogeneous_wp (List.ofFn u)).C_mul (z (u, a))

theorem symTr_vecL {n : ℕ} {z : VState (Fin ℓ → Fin 3) n → ℝ} (hz : z ∈ Dsub n) :
    SymTr (vecL n z) := by
  have e : vecL n z = fun a => ∑ u : Fin n → Fin 3, C (z (u, a)) * wp (List.ofFn u) :=
    funext (vecL_apply z)
  rw [e]
  exact symTr_sum _ fun u _ => symTr_mul_right _ (symTr_map (C : ℝ →+* V).toAddMonoidHom (hz.2 u))

theorem vecL_eq_zero {n : ℕ} {z : VState (Fin ℓ → Fin 3) n → ℝ} (hz : z ∈ Dsub n)
    (h : vecL n z = 0) : z = 0 := by
  by_contra hne
  obtain ⟨⟨u0, a0⟩, hp⟩ : ∃ p, z p ≠ 0 := by
    by_contra h'; push Not at h'; exact hne (funext h')
  have hc0 : (fun p : VState (Fin 0 → Fin 3) n => z (p.1, a0)) ≠ 0 := fun h0 =>
    hp (by simpa using congrFun h0 (u0, default))
  refine vecPoly_ne_zero _ (fun p hp => hz.1 p.1 a0 hp) hc0 ?_
  have e := congrFun h a0
  rw [vecL_apply] at e
  rw [vecPoly, Fintype.sum_prod_type]
  simpa using e

theorem exists_monotone_word {n : ℕ} (s : Fin 3 →₀ ℕ) (hs : s.degree = n) :
    ∃ u : Fin n → Fin 3, Monotone u ∧
      Multiset.toFinsupp (List.ofFn u : Multiset (Fin 3)) = s := by
  obtain ⟨L, hL⟩ : ∃ L, L = Multiset.sort (Finsupp.toMultiset s) (· ≤ ·) := ⟨_, rfl⟩
  have hlen : L.length = n := by
    rw [hL, Multiset.length_sort, Finsupp.card_toMultiset, ← hs]; rfl
  subst hlen
  refine ⟨L.get, ?_, ?_⟩
  · refine List.sortedLE_ofFn_iff.mp ?_
    rw [List.ofFn_get]
    exact List.Pairwise.sortedLE (hL ▸ Multiset.pairwise_sort _ _)
  · rw [List.ofFn_get, hL, Multiset.sort_eq, Finsupp.toMultiset_toFinsupp]

theorem sum_monotone_coeff {n : ℕ} {f : V} (hf : f.IsHomogeneous n) :
    ∑ u : Fin n → Fin 3, C (if Monotone u then
      f.coeff (Multiset.toFinsupp (List.ofFn u : Multiset (Fin 3))) else 0) *
        wp (List.ofFn u) = f := by
  refine MvPolynomial.ext _ _ fun s => ?_
  simp only [MvPolynomial.coeff_sum, coeff_C_mul, wp_eq_monomial, coeff_monomial, mul_ite,
    mul_one, mul_zero]
  by_cases hc : f.coeff s = 0
  · rw [hc]
    refine Finset.sum_eq_zero fun u _ => ?_
    split_ifs with h1 h2 <;> simp_all
  · have hdeg : s.degree = n := by
      have := hf hc
      rw [Finsupp.degree_eq_weight_one]; exact this
    obtain ⟨u0, hu0, hm0⟩ := exists_monotone_word s hdeg
    rw [Finset.sum_eq_single u0]
    · simp [hu0, hm0]
    · intro u _ hu
      split_ifs with h1 h2
      · exact absurd (eq_of_wp_eq h2 hu0 (h1.trans hm0.symm)) hu
      · rfl
      · rfl
    · simp

/-- Every level-`n` symmetric traceless state comes from a reduced coefficient vector. -/
theorem exists_vecL {n : ℕ} {w : W ℓ} (hw : IsHom n w) (hs : SymTr w) :
    ∃ z ∈ Dsub n, vecL n z = w := by
  obtain ⟨z, hz⟩ : ∃ z : VState (Fin ℓ → Fin 3) n → ℝ, ∀ u a, z (u, a) = if Monotone u then
      (w a).coeff (Multiset.toFinsupp (List.ofFn u : Multiset (Fin 3))) else 0 :=
    ⟨fun p => if Monotone p.1 then
      (w p.2).coeff (Multiset.toFinsupp (List.ofFn p.1 : Multiset (Fin 3))) else 0,
      fun _ _ => rfl⟩
  refine ⟨z, ⟨fun u a hu => by rw [hz, ite_eq_right hu], fun u => ?_⟩, ?_⟩
  · by_cases hu : Monotone u
    · have e : (fun a => z (u, a)) = fun a =>
          (w a).coeff (Multiset.toFinsupp (List.ofFn u : Multiset (Fin 3))) :=
        funext fun a => by rw [hz, ite_eq_left hu]
      rw [e]
      exact symTr_map (coeffAddMonoidHom _) hs
    · have e : (fun a => z (u, a)) = fun _ => (0 : ℝ) := funext fun a => by rw [hz, ite_eq_right hu]
      rw [e]
      exact symTr_zero
  · funext a
    rw [vecL_apply]
    simp only [hz]
    exact sum_monotone_coeff (hw a)

/-! ### Deformation from `t = 0` -/

/-- A continuous family of symmetric bilinear forms on a subspace of a finite-dimensional
space, positive definite at `t = 0` and nondegenerate for `0 < t < T`, stays positive definite
on `[0, T)`: at a first failure the minimum over the unit sphere would be a null vector. -/
theorem pos_of_nondeg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (D : Submodule ℝ E) (B : ℝ → E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hB : ∀ t x y, B t x y = B t y x) (hc : Continuous fun p : ℝ × E => B p.1 p.2 p.2) {T : ℝ}
    (h0 : ∀ x ∈ D, x ≠ 0 → 0 < B 0 x x)
    (hnd : ∀ t, 0 < t → t < T → ∀ x ∈ D, (∀ y ∈ D, B t x y = 0) → x = 0) :
    ∀ t, 0 ≤ t → t < T → ∀ x ∈ D, x ≠ 0 → 0 < B t x x := by
  intro t1 ht10 ht1T x1 hx1 hx10
  by_contra hneg
  push Not at hneg
  have : ProperSpace E := FiniteDimensional.proper_real E
  have hSc : IsCompact ((D : Set E) ∩ Metric.sphere 0 1) :=
    (isCompact_sphere 0 1).inter_left D.isClosed_of_finiteDimensional
  have hq : ∀ t (c : ℝ) x, B t (c • x) (c • x) = c ^ 2 * B t x x := fun t c x => by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring
  have hnorm : ∀ x ∈ D, x ≠ 0 → ‖x‖⁻¹ • x ∈ (D : Set E) ∩ Metric.sphere 0 1 := fun x hx hx0 =>
    ⟨D.smul_mem _ hx, by simp [norm_smul, hx0]⟩
  have hcontt : ∀ t, Continuous fun x => B t x x := fun t =>
    hc.comp (continuous_const.prodMk continuous_id)
  have hSne : ((D : Set E) ∩ Metric.sphere 0 1).Nonempty := ⟨_, hnorm x1 hx1 hx10⟩
  have hfc : Continuous fun t => sInf ((fun x => B t x x) '' ((D : Set E) ∩ Metric.sphere 0 1)) :=
    hSc.continuous_sInf (f := fun t x => B t x x) hc
  have hle : ∀ t, ∀ y ∈ (D : Set E) ∩ Metric.sphere 0 1,
      sInf ((fun x => B t x x) '' ((D : Set E) ∩ Metric.sphere 0 1)) ≤ B t y y := fun t y hy =>
    csInf_le (hSc.image (hcontt t)).bddBelow (Set.mem_image_of_mem _ hy)
  have hatt : ∀ t, ∃ y ∈ (D : Set E) ∩ Metric.sphere 0 1,
      B t y y = sInf ((fun x => B t x x) '' ((D : Set E) ∩ Metric.sphere 0 1)) := fun t => by
    obtain ⟨y, hy, e⟩ := (hSc.image (hcontt t)).sInf_mem (hSne.image _)
    exact ⟨y, hy, e⟩
  have hyne : ∀ y ∈ (D : Set E) ∩ Metric.sphere 0 1, y ≠ 0 := fun y hy h => by
    have := hy.2; rw [h, mem_sphere_iff_norm, sub_zero, norm_zero] at this; norm_num at this
  have hf0 : 0 < sInf ((fun x => B 0 x x) '' ((D : Set E) ∩ Metric.sphere 0 1)) := by
    obtain ⟨y, hy, e⟩ := hatt 0
    rw [← e]; exact h0 y hy.1 (hyne y hy)
  have hf1 : sInf ((fun x => B t1 x x) '' ((D : Set E) ∩ Metric.sphere 0 1)) ≤ 0 := by
    have := hle t1 _ (hnorm x1 hx1 hx10)
    rw [hq] at this
    exact this.trans (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hneg)
  obtain ⟨τ, ⟨hτ0, hτ1⟩, hfτ⟩ := intermediate_value_Icc' ht10 hfc.continuousOn ⟨hf1, hf0.le⟩
  simp only at hfτ
  have hτpos : 0 < τ := lt_of_le_of_ne hτ0 (by rintro rfl; exact absurd hfτ hf0.ne')
  obtain ⟨y0, hy0, e0⟩ := hatt τ
  rw [hfτ] at e0
  have hpsd : ∀ z ∈ D, 0 ≤ B τ z z := fun z hz => by
    by_cases hz0 : z = 0
    · simp [hz0]
    · have := hle τ _ (hnorm z hz hz0)
      rw [hfτ, hq] at this
      have hpos : 0 < (‖z‖⁻¹) ^ 2 := by positivity
      by_contra hneg'
      push Not at hneg'
      nlinarith
  have hrad : ∀ z ∈ D, B τ y0 z = 0 := fun z hz => by
    have hc0 : 0 ≤ B τ z z := hpsd z hz
    have key : ∀ s : ℝ, 0 ≤ 2 * s * B τ y0 z + s ^ 2 * B τ z z := fun s => by
      have := hpsd (y0 + s • z) (D.add_mem hy0.1 (D.smul_mem s hz))
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        hB τ z y0, e0] at this
      nlinarith
    have h1 := key (-B τ y0 z / (B τ z z + 1))
    have hc1 : 0 < B τ z z + 1 := by linarith
    have e : 2 * (-B τ y0 z / (B τ z z + 1)) * B τ y0 z +
        (-B τ y0 z / (B τ z z + 1)) ^ 2 * B τ z z =
          -(B τ y0 z ^ 2 * (B τ z z + 2)) / (B τ z z + 1) ^ 2 := by
      field_simp; ring
    rw [e, le_div_iff₀ (by positivity), zero_mul] at h1
    have hb2 : B τ y0 z ^ 2 = 0 := by nlinarith [sq_nonneg (B τ y0 z)]
    exact pow_eq_zero_iff (two_ne_zero) |>.mp hb2
  exact hyne y0 hy0 (hnd τ hτpos (lt_of_le_of_lt hτ1 ht1T) y0 hy0.1 hrad)

theorem bt_vecL_expand {n : ℕ} (t : ℝ) (x : VState (Fin ℓ → Fin 3) n → ℝ) :
    bt t (vecL n x) (vecL n x) = ∑ i, ∑ j, x i * (x j *
      bt t (st (List.ofFn j.1) j.2) (st (List.ofFn i.1) i.2)) := by
  simp only [vecL_def, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul, Finset.mul_sum]

/-- **Unitarity in the rescaled model:** for `0 ≤ t < 1/(2(ℓ+1))` the pairing is positive
definite on reduced level-`n` states. -/
theorem bt_vecL_pos {t : ℝ} (ht0 : 0 ≤ t) (ht : t * (2 * ((ℓ : ℝ) + 1)) < 1) {n : ℕ}
    {z : VState (Fin ℓ → Fin 3) n → ℝ} (hz : z ∈ Dsub n) (h0 : z ≠ 0) :
    0 < bt t (vecL n z) (vecL n z) := by
  have hℓ : (0 : ℝ) < 2 * ((ℓ : ℝ) + 1) := by positivity
  have hT : t < 1 / (2 * ((ℓ : ℝ) + 1)) := by rwa [lt_div_iff₀ hℓ]
  have hc : Continuous fun p : ℝ × (VState (Fin ℓ → Fin 3) n → ℝ) =>
      ((bt p.1).compl₁₂ (vecL n) (vecL n)) p.2 p.2 := by
    simp only [LinearMap.compl₁₂_apply, bt_vecL_expand]
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
    exact ((continuous_apply i).comp continuous_snd).mul
      (((continuous_apply j).comp continuous_snd).mul ((bt_continuous _ _).comp continuous_fst))
  refine pos_of_nondeg (Dsub n) (fun t => (bt t).compl₁₂ (vecL n) (vecL n))
    (fun t x y => bt_symm _ _ _) hc (T := 1 / (2 * ((ℓ : ℝ) + 1))) ?_ ?_ t ht0 hT z hz h0
  · intro x hx hx0
    exact bt_zero_pos (isHom_vecL x) fun h => hx0 (vecL_eq_zero hx h)
  · intro s hs0 hsT x hx hrad
    have hs : s * (2 * ((ℓ : ℝ) + 1)) < 1 := by rwa [lt_div_iff₀ hℓ] at hsT
    refine vecL_eq_zero hx (bt_nondeg hs0 hs n _ (isHom_vecL x) (symTr_vecL hx) fun w hw hws => ?_)
    obtain ⟨y, hy, rfl⟩ := exists_vecL hw hws
    exact hrad y hy

/-! ### Bridge to the Verma Gram form of #101 -/

theorem mW_st_nil (μ ν : Fin 3) (b : Fin ℓ → Fin 3) :
    mW μ ν (st [] b) = ∑ a, tensorS ℓ μ ν a b • st [] a := by
  funext a'
  rw [mW_apply, Finset.sum_apply]
  have h1 : lRot μ ν (st [] b a') = 0 := by rw [st_nil]; simp [lRot]
  rw [h1, zero_add,
    show sAct μ ν (st [] b) a' = ∑ b', tensorS ℓ μ ν a' b' • st [] b b' from
      (sum_tensorS_smul μ ν _ a').symm]
  simp [st, Pi.single_apply, wp_nil]

/-- `mDual` with the spin-`ℓ` primary is `M_{μν} = L_{μν} + S_{μν}` on states. -/
theorem mDual_spin (μ ν : Fin 3) (w : List (Fin 3)) :
    ∀ (Φ : W ℓ →ₗ[ℝ] ℝ) (b : Fin ℓ → Fin 3),
      mDual (tensorS ℓ) μ ν (fun u d => Φ (st u d)) w b = Φ (mW μ ν (st w b)) := by
  induction w with
  | nil =>
    intro Φ b
    rw [mW_st_nil, map_sum]
    simp only [mDual, map_smul, smul_eq_mul]
  | cons ρ w ih =>
    intro Φ b
    have e : (fun (u : List (Fin 3)) (d : Fin ℓ → Fin 3) => Φ (st (ρ :: u) d)) =
        fun u d => (Φ ∘ₗ xW ρ) (st u d) := by
      funext u d; simp [st_cons]
    simp only [mDual]
    rw [e, ih]
    simp only [st_cons]
    rw [mW_xW]
    by_cases h1 : ν = ρ <;> by_cases h2 : μ = ρ <;>
      simp [h1, h2, map_add, map_sub] <;> ring

theorem eW_st (w : List (Fin 3)) (b : Fin ℓ → Fin 3) :
    eW (st w b) = (w.length : ℝ) • st w b := by
  funext a
  rw [eW_apply, C_smul_apply]
  by_cases h : a = b
  · subst h; simp [st, eul_wp]
  · simp [st, h]

/-- `kDual` with the spin-`ℓ` primary is `2Δ · K` (rescaled `K` at `t = 1/(2Δ)`) on states. -/
theorem kDual_spin {Δ : ℝ} (hΔ : Δ ≠ 0) (μ : Fin 3) (w : List (Fin 3)) :
    ∀ (Φ : W ℓ →ₗ[ℝ] ℝ) (b : Fin ℓ → Fin 3),
      kDual Δ (tensorS ℓ) μ (fun u d => Φ (st u d)) w b =
        2 * Δ * Φ (kW (1 / (2 * Δ)) μ (st w b)) := by
  induction w with
  | nil =>
    intro Φ b
    rw [st_nil, kW_const]
    simp [kDual]
  | cons ρ w ih =>
    intro Φ b
    have e : (fun (u : List (Fin 3)) (d : Fin ℓ → Fin 3) => Φ (st (ρ :: u) d)) =
        fun u d => (Φ ∘ₗ xW ρ) (st u d) := by
      funext u d; simp [st_cons]
    simp only [kDual]
    rw [e, ih, mDual_spin, st_cons, kW_xW]
    simp only [LinearMap.comp_apply, map_add, map_sub, map_smul, smul_eq_mul, eW_st]
    by_cases h : μ = ρ
    · simp only [h, ite_true, map_add, map_smul, smul_eq_mul]
      field_simp
      ring
    · simp only [h, ite_false, map_zero, add_zero]
      field_simp
      ring

/-- **The spinning Verma Gram form is the rescaled polynomial pairing:**
`⟨P_x a | P_w b⟩ = (2Δ)^{|x|} B_{1/(2Δ)}(P_x |a⟩, P_w |b⟩)`. -/
theorem vermaGram_spin {Δ : ℝ} (hΔ : Δ ≠ 0) (x : List (Fin 3)) :
    ∀ (a : Fin ℓ → Fin 3) (w : List (Fin 3)) (b : Fin ℓ → Fin 3),
      vermaGram Δ (tensorS ℓ) x a w b =
        (2 * Δ) ^ x.length * bt (1 / (2 * Δ)) (st x a) (st w b) := by
  induction x with
  | nil =>
    intro a w b
    rw [st_nil, bt_const, Finset.sum_eq_single a (fun c _ hc => by simp [hc]) (by simp)]
    by_cases h : a = b
    · subst h
      simp [vermaGram, st, constantCoeff_wp]
    · simp [vermaGram, st, h]
  | cons μ x ih =>
    intro a w b
    have e : vermaGram Δ (tensorS ℓ) x a =
        fun u d => ((2 * Δ) ^ x.length • bt (1 / (2 * Δ)) (st x a)) (st u d) := by
      funext u d; rw [ih]; rfl
    simp only [vermaGram]
    rw [e, kDual_spin hΔ, LinearMap.smul_apply, smul_eq_mul, ← bt_xW, ← st_cons,
      List.length_cons, pow_succ]
    ring

theorem dotProduct_fullGram_spin {Δ : ℝ} (hΔ : Δ ≠ 0) {n : ℕ}
    (c c' : VState (Fin ℓ → Fin 3) n → ℝ) :
    c ⬝ᵥ (fullGram Δ (tensorS ℓ) n *ᵥ c') =
      (2 * Δ) ^ n * bt (1 / (2 * Δ)) (vecL n c) (vecL n c') := by
  simp only [vecL_def, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    dotProduct, mulVec, fullGram, of_apply, vermaGram_spin hΔ, List.length_ofFn, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring

end Model

/-! ## F. Unitarity of the spinning Verma modules -/

open MvPolynomial VermaPoly in
/-- **P39-C2, spinning sector: the spin-`ℓ` Verma module is unitary above `Δ = ℓ + 1`.**
Every linearly independent reduced family of level-`n` descendants of a spin-`ℓ` primary has
positive definite Gram matrix, at every level `n`. -/
theorem vermaGramPositive_spin {Δ : ℝ} (hΔ : (ℓ : ℝ) + 1 < Δ) : VermaGramPositive Δ ℓ := by
  intro n k E hE hind
  have hΔ0 : 0 < Δ := by
    have : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
    linarith
  have hG : ∀ x y : Fin k → ℝ, x ⬝ᵥ (gramMatrix Δ (tensorS ℓ) E *ᵥ y) =
      (2 * Δ) ^ n * bt (1 / (2 * Δ)) (vecL n (E *ᵥ x)) (vecL n (E *ᵥ y)) := by
    intro x y
    rw [gramMatrix, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose,
      dotProduct_fullGram_spin hΔ0.ne']
  have hmem : ∀ x : Fin k → ℝ, E *ᵥ x ∈ Dsub n := by
    intro x
    refine ⟨fun w a hw => ?_, fun w => ?_⟩
    · simp only [mulVec, dotProduct]
      exact Finset.sum_eq_zero fun i _ => by rw [hE.1 w a i hw, zero_mul]
    · have e : (fun a => (E *ᵥ x) (w, a)) = fun a => ∑ i, E (w, a) i * x i := rfl
      rw [e]
      exact symTr_sum _ fun i _ => symTr_mul_right _ (hE.2 w i)
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · refine IsHermitian.ext fun i j => ?_
    have key : ∀ a b : Fin k, gramMatrix Δ (tensorS ℓ) E a b =
        Pi.single a 1 ⬝ᵥ (gramMatrix Δ (tensorS ℓ) E *ᵥ Pi.single b 1) := by
      intro a b; simp [mulVec, dotProduct, Pi.single_apply]
    rw [star_trivial, key, key, hG, hG, bt_symm]
  · rw [star_trivial, hG]
    have ht0 : (0 : ℝ) ≤ 1 / (2 * Δ) := by positivity
    have ht : 1 / (2 * Δ) * (2 * ((ℓ : ℝ) + 1)) < 1 := by
      rw [div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]
      linarith
    refine mul_pos (pow_pos (by positivity) _) (bt_vecL_pos ht0 ht (hmem x) ?_)
    intro h0
    apply hx
    have := Fintype.linearIndependent_iff.mp hind x
    funext i
    refine this ?_ i
    funext p
    have hp := congrFun h0 p
    simp only [mulVec, dotProduct, Pi.zero_apply] at hp
    simp only [Finset.sum_apply, Pi.smul_apply, transpose_apply, smul_eq_mul, Pi.zero_apply]
    rw [← hp]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- `Δ = ℓ + 1` is a Casimir resonance (`n = 1`, `j = ℓ - 1`: the conserved-current
null state), so `ℓ + 1 ≤ Δ` off resonance means `ℓ + 1 < Δ`. -/
theorem casimirResonant_succ {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : casimirResonant ((ℓ : ℝ) + 1) ℓ := by
  refine ⟨1, ℓ - 1, le_rfl, by omega, ?_⟩
  simp only [casimir3d, Nat.cast_sub hℓ, Nat.cast_one]
  ring

/-- The unitarity input of #102's headline, for every spin `ℓ ≥ 1`. -/
theorem vermaGramPositive_of_nonresonant {ℓ : ℕ} {Δ : ℝ} (hℓ : 1 ≤ ℓ) (hΔ : (ℓ : ℝ) + 1 ≤ Δ)
    (hres : ¬ casimirResonant Δ ℓ) : VermaGramPositive Δ ℓ :=
  vermaGramPositive_spin (lt_of_le_of_ne hΔ fun h => hres (h ▸ casimirResonant_succ hℓ))

/-- **Headline (`Δ_ε < 1.46`, `ν < 0.6494`) with the whole unitarity input discharged:**
#101's `bootstrap3d_ising_lambda7_verma_gap_and_nu_bound` now rests only on the Casimir
recursion `CasimirFormalB2Exact` and Hogervorst–Rychkov completeness `HRVermaCompleteness`. -/
theorem bootstrap3d_ising_lambda7_verma_gap_and_nu_bound_unitary
    (hP : ∀ ℓ : ℕ, 6 ≤ ℓ → Even ℓ → CasimirFormalB2Exact ℓ) (hC : ∀ ℓ : ℕ, HRVermaCompleteness ℓ)
    (S : Unitary3DCrossingSolution7RP ising3dDeltaSigma) :
    ∃ i : S.ι, S.spin i = 0 ∧ S.dim i < (73 : ℝ) / 50 ∧
      1 / (3 - S.dim i) < (50 : ℝ) / 77 :=
  bootstrap3d_ising_lambda7_verma_gap_and_nu_bound_spinning hP hC
    (fun _ _ h2 _ hΔ hres => vermaGramPositive_of_nonresonant (by omega) hΔ hres) S

end VermaSpin

end

end Bootstrap3D
end Criticality
end Ising
end StatMech
