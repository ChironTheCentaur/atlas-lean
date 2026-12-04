/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DVermaGramSpinning
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DHRWardCompleteness

/-!
# The spinning three-point Ward ket (P39-C4a)

The spin-`ℓ` analogue of #106's scalar Ward ket, in #107's polynomial model of the spin-`ℓ`
Verma module (`W ℓ = (Fin ℓ → Fin 3) → ℝ[y₁, y₂, y₃]`, `P_μ ↦ y_μ`, `K_μ ↦ kW t μ / t`,
`t = 1/(2Δ)`), for `Δ > ℓ + 1`.

## Main results

* `exists_kW_eq`: a Poincaré lemma for the special conformal generators: a family `g_μ` of
  level-`n+1` symmetric traceless states with the curl condition is `K_μ χ` for a level-`n+2`
  state `χ` (Koszul–Euler identity plus Riesz representation on a level, where the rescaled
  pairing is nondegenerate by #107).
* `ward0`: `ψ₀(x)`, the traceless part of `x^{⊗ℓ}` (iterated derivatives of the zonal harmonic
  `zh ℓ x`), invariant under the rotations fixing `x` (`jW_ward0`).
* `spinWardKet`, `isSpinWardKet_spinWardKet`, `spinWardKet_unique`: **the unique solution of the
  three-point Ward identity** `K_μ ψ_{n+2} = (2 x_μ (x·P) - |x|² P_μ) ψ_n`, `K_μ ψ_1 = 0`,
  `ψ_0 = ψ₀(x)`; it is zonal (`jW_spinWardKet`) and vanishes at odd levels (`spinWardKet_odd`).
* `wardFunSpin_cons`: the pinned external state `ω_n(P_w |b⟩) = ⟨P_w b|ψ_n⟩` obeys the Ward
  recursion in #101's algebra (`kDual` with `tensorS ℓ`).
* `IsSpinSector`, `sector_unique`, `hrB_spinSecBasis`: total-spin sectors (eigenspaces of
  `casW = ∑ M_{αβ}²`, eigenvalue `-2 j (j+1)`), their uniqueness, and
  `B_{n,j} = vᵀ G⁻¹ v = ⟨P_j|P_j⟩` for the one-column family of a sector.
* `HRWardBlockSpin`, `HRWardCompletenessSpin ℓ` (**named Prop, P39-C4b**): the pinned
  Hogervorst–Rychkov series of the spinning Ward ket is a formal Casimir solution.
* `exists_vermaGramData_of_spinWardBlock`, `hrVermaCompleteness_of_wardSpin`,
  `radialGegenbauerPositivity_of_wardSpin`: the bridge to #101 (`ext = wardExtSpin`).
* `hrWardBlockSpin_rows_zero_one`: levels `0` and `1` of the named Prop, proved (`ψ₀` is pure
  spin `ℓ` by `sum_sAct_sAct`, `ψ₁ = 0`).
* `bootstrap3d_ising_lambda7_ward_gap_and_nu_bound_spin_ward`: the Λ = 7 headline resting only
  on `CasimirFormalB2Exact` (`ℓ ≥ 6`) and `HRWardCompletenessSpin ℓ` (`ℓ ≥ 2`).

Level `2` of the named Prop at `ℓ = 2` was checked in exact rational arithmetic outside Lean
(`numerics/spin_level2.py` in the P39-C4a folder); it is not a Lean certificate.
-/

@[expose] public section

open Set Filter Topology BigOperators Matrix

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

noncomputable section

namespace VermaSpin

open MvPolynomial VermaPoly Function

variable {ℓ : ℕ}

/-! ## A. A Poincaré lemma for the special conformal generators -/

section Poincare

/-- `∂_ν` on states (componentwise). -/
def dW (ν : Fin 3) : Module.End ℝ (W ℓ) := cw (pderiv ν).toLinearMap

@[simp] theorem dW_apply (ν : Fin 3) (u : W ℓ) (a : Fin ℓ → Fin 3) :
    dW ν u a = pderiv ν (u a) := rfl

/-- **Koszul–Euler.** If `∑_ν x_ν k_ν = 0` with every `k_ν` of degree `m`, then
`(m + 1) k_ν = ∑_μ x_μ (∂_μ k_ν - ∂_ν k_μ)` (Cartan's formula for the Euler field). -/
theorem koszul_euler {m : ℕ} (k : Fin 3 → W ℓ) (hk : ∀ ν, IsHom m (k ν))
    (hs : ∑ ν, xW ν (k ν) = 0) (ν : Fin 3) :
    ((m : ℝ) + 1) • k ν = ∑ μ, xW μ (dW μ (k ν) - dW ν (k μ)) := by
  funext a
  have h0 : ∑ μ, X μ * k μ a = 0 := by
    have := congrFun hs a
    simpa [Finset.sum_apply] using this
  have h1 := congrArg (pderiv ν) h0
  simp only [map_sum, pderiv_X_mul, map_zero] at h1
  have he := eul_of_isHomogeneous (hk ν a)
  rw [eul_apply] at he
  simp only [Pi.smul_apply, Finset.sum_apply, xW_apply, Pi.sub_apply, dW_apply, mul_sub,
    Finset.sum_sub_distrib, he, smul_eq_C_mul]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h1
  rw [map_add, map_natCast, map_one]
  linear_combination h1

/-- A curl-free family is orthogonal to the Koszul syzygies of `(x₀, x₁, x₂)`. -/
theorem sum_bt_eq_zero_of_curl (t : ℝ) {m : ℕ} (k g : Fin 3 → W ℓ) (hk : ∀ ν, IsHom m (k ν))
    (hs : ∑ ν, xW ν (k ν) = 0) (hcurl : ∀ μ ν, kW t μ (g ν) = kW t ν (g μ)) :
    ∑ ν, bt t (k ν) (g ν) = 0 := by
  have hm : ((m : ℝ) + 1) ≠ 0 := by positivity
  have e : ((m : ℝ) + 1) * ∑ ν, bt t (k ν) (g ν) =
      ∑ ν, ∑ μ, bt t (dW μ (k ν)) (kW t μ (g ν)) -
        ∑ ν, ∑ μ, bt t (dW ν (k μ)) (kW t μ (g ν)) := by
    rw [Finset.mul_sum]
    simp only [← bt_smul_left, koszul_euler k hk hs, map_sum, LinearMap.sum_apply, map_sub,
      LinearMap.sub_apply, bt_xW, Finset.sum_sub_distrib]
  have e2 : ∑ ν, ∑ μ, bt t (dW ν (k μ)) (kW t μ (g ν)) =
      ∑ ν, ∑ μ, bt t (dW μ (k ν)) (kW t μ (g ν)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
    rw [hcurl]
  rw [e2, sub_self] at e
  exact (mul_eq_zero.mp e).resolve_left hm

/-- Symmetric traceless states of degree `n`. -/
def lvl (ℓ n : ℕ) : Submodule ℝ (W ℓ) where
  carrier := {v | IsHom n v ∧ SymTr v}
  add_mem' := fun {u v} hu hv => ⟨fun a => (hu.1 a).add (hv.1 a), symTr_add hu.2 hv.2⟩
  zero_mem' := ⟨fun a => isHomogeneous_zero _ _ _, symTr_zero (ℓ := ℓ) (R := V)⟩
  smul_mem' := fun c {u} hu => by
    refine ⟨fun a => ?_, ?_⟩
    · simpa [smul_eq_C_mul] using (hu.1 a).C_mul c
    · have := symTr_mul_left (C c) hu.2
      convert this using 1
      funext b; simp [smul_eq_C_mul]

theorem mem_lvl {n : ℕ} {v : W ℓ} : v ∈ lvl ℓ n ↔ IsHom n v ∧ SymTr v := Iff.rfl

instance (n : ℕ) : FiniteDimensional ℝ (lvl ℓ n) := by
  have h : lvl ℓ n ≤ LinearMap.range (vecL (ℓ := ℓ) n) := by
    intro v hv
    obtain ⟨z, -, hz⟩ := exists_vecL hv.1 hv.2
    exact ⟨z, hz⟩
  exact Submodule.finiteDimensional_of_le h

/-- The pairing restricted to a level is nondegenerate. -/
theorem nondegenerate_lvl {t : ℝ} (ht0 : 0 < t) (ht : t * (2 * ((ℓ : ℝ) + 1)) < 1) (n : ℕ) :
    (LinearMap.BilinForm.restrict (bt (ℓ := ℓ) t) (lvl ℓ n)).Nondegenerate := by
  have key : ∀ v : lvl ℓ n, (∀ w : lvl ℓ n, bt t (v : W ℓ) w = 0) → v = 0 := by
    intro v hv
    have := bt_nondeg ht0 ht n v v.2.1 v.2.2 fun w hw hws => hv ⟨w, hw, hws⟩
    exact Subtype.ext this
  refine ⟨fun v hv => key v hv, fun v hv => key v fun w => ?_⟩
  rw [bt_symm]; exact hv w

/-- **Poincaré lemma for `K`.** For `0 < t < 1/(2(ℓ+1))` (i.e. `Δ > ℓ + 1`), a curl-free family
`K_μ g_ν = K_ν g_μ` of symmetric traceless states of degree `n + 1` is `g_μ = K_μ χ` for a
symmetric traceless `χ` of degree `n + 2`. -/
theorem exists_kW_eq {t : ℝ} (ht0 : 0 < t) (ht : t * (2 * ((ℓ : ℝ) + 1)) < 1) {n : ℕ}
    (g : Fin 3 → W ℓ) (hg : ∀ ν, g ν ∈ lvl ℓ (n + 1))
    (hcurl : ∀ μ ν, kW t μ (g ν) = kW t ν (g μ)) :
    ∃ χ ∈ lvl ℓ (n + 2), ∀ μ, kW t μ χ = g μ := by
  have hN : ((n : ℝ) + 2) ≠ 0 := by positivity
  set B := LinearMap.BilinForm.restrict (bt (ℓ := ℓ) t) (lvl ℓ (n + 2))
  have hB := nondegenerate_lvl ht0 ht (n + 2)
  -- the functional `a ↦ ∑_ν B(∂_ν a / (n + 2), g_ν)`
  let f : Module.Dual ℝ (lvl ℓ (n + 2)) :=
    { toFun := fun a => ∑ ν, bt t (((n : ℝ) + 2)⁻¹ • dW ν (a : W ℓ)) (g ν)
      map_add' := fun a b => by
        simp only [Submodule.coe_add, map_add, smul_add, LinearMap.add_apply,
          Finset.sum_add_distrib]
      map_smul' := fun c a => by
        simp only [Submodule.coe_smul, map_smul, LinearMap.smul_apply, smul_eq_mul,
          RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ν _ => ?_
        ring }
  set χ : lvl ℓ (n + 2) := (B.toDual hB).symm f
  have hχ : ∀ a : lvl ℓ (n + 2), bt t (a : W ℓ) χ = f a := by
    intro a
    rw [bt_symm]
    exact LinearMap.BilinForm.apply_toDual_symm_apply (B := B) (hB := hB) f a
  refine ⟨χ, χ.2, fun μ => ?_⟩
  have hK : kW t μ (χ : W ℓ) - g μ ∈ lvl ℓ (n + 1) :=
    (lvl ℓ (n + 1)).sub_mem ⟨isHom_kW t μ χ.2.1, symTr_kW t μ χ.2.2⟩ (hg μ)
  refine sub_eq_zero.mp (bt_nondeg ht0 ht (n + 1) _ hK.1 hK.2 fun w hw hws => ?_)
  rw [bt_symm, map_sub, sub_eq_zero, ← bt_xW]
  have hxw : xW μ w ∈ lvl ℓ (n + 2) := ⟨isHom_xW μ hw, symTr_xW μ hws⟩
  rw [hχ ⟨_, hxw⟩]
  -- the syzygy `k_ν = ∂_ν (x_μ w) / (n + 2) - δ_{νμ} w`
  set k : Fin 3 → W ℓ := fun ν =>
    ((n : ℝ) + 2)⁻¹ • dW ν (xW μ w) - if ν = μ then w else 0 with hkdef
  have hkh : ∀ ν, IsHom (n + 1) (k ν) := by
    intro ν a
    have h1 : (pderiv ν (X μ * w a)).IsHomogeneous (n + 1) := by
      have := ((isHom_xW μ hw) a).pderiv (i := ν)
      simpa using this
    simp only [hkdef, Pi.sub_apply, Pi.smul_apply, dW_apply, xW_apply, smul_eq_C_mul]
    split_ifs
    · exact (h1.C_mul _).sub (hw a)
    · simpa using h1.C_mul _
  have hks : ∑ ν, xW ν (k ν) = 0 := by
    funext a
    have hh : (X μ * w a).IsHomogeneous (n + 2) := by
      have := (isHomogeneous_X ℝ μ).mul (hw a)
      rwa [show 1 + (n + 1) = n + 2 by omega] at this
    have he := eul_of_isHomogeneous hh
    rw [eul_apply] at he
    simp only [hkdef, map_sub, map_smul, Finset.sum_apply, Pi.sub_apply, Pi.smul_apply,
      xW_apply, dW_apply, smul_eq_C_mul, Pi.zero_apply, Finset.sum_sub_distrib]
    have e1 : ∑ x : Fin 3, C ((n : ℝ) + 2)⁻¹ * (X x * pderiv x (X μ * w a)) =
        C ((n : ℝ) + 2)⁻¹ * ∑ x : Fin 3, X x * pderiv x (X μ * w a) := by
      rw [Finset.mul_sum]
    have e2 : ∑ x : Fin 3, X x * (if x = μ then w else 0) a = X μ * w a := by
      rw [Finset.sum_eq_single μ (fun b _ hb => by simp [hb]) (by simp)]
      simp
    rw [e1, e2]
    rw [he]
    have : C ((n : ℝ) + 2)⁻¹ * (C ((n + 2 : ℕ) : ℝ)) = (1 : V) := by
      rw [← C_mul]; push_cast; rw [inv_mul_cancel₀ hN, C_1]
    linear_combination (X μ * w a) * this
  have h0 := sum_bt_eq_zero_of_curl t k g hkh hks hcurl
  have hsplit : ∀ ν, bt t (k ν) (g ν) =
      bt t (((n : ℝ) + 2)⁻¹ • dW ν (xW μ w)) (g ν) - if ν = μ then bt t w (g μ) else 0 := by
    intro ν
    simp only [hkdef, map_sub, LinearMap.sub_apply]
    split_ifs with h
    · subst h; rfl
    · simp
  simp only [hsplit, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true] at h0
  change ∑ ν, bt t (((n : ℝ) + 2)⁻¹ • dW ν (xW μ w)) (g ν) = bt t w (g μ)
  linear_combination h0

/-- Uniqueness: two degree-`n ≥ 1` symmetric traceless states with the same `K`-images agree. -/
theorem eq_of_kW_eq {t : ℝ} (ht0 : 0 < t) (ht : t * (2 * ((ℓ : ℝ) + 1)) < 1) {n : ℕ}
    (hn : 1 ≤ n) {u v : W ℓ} (hu : u ∈ lvl ℓ n) (hv : v ∈ lvl ℓ n)
    (h : ∀ μ, kW t μ u = kW t μ v) : u = v := by
  have hd := (lvl ℓ n).sub_mem hu hv
  exact sub_eq_zero.mp (eq_zero_of_kW_eq_zero ht0 ht hn hd.1 hd.2 fun μ => by
    rw [map_sub, h, sub_self])

end Poincare

/-! ## B. The level-zero state: the traceless part of `x^{⊗ℓ}` -/

section Primary

/-- `∂_{l₀} ⋯ ∂_{l_{k-1}}`. -/
def dL (l : List (Fin 3)) : V →ₗ[ℝ] V :=
  l.foldr (fun i A => (pderiv i).toLinearMap ∘ₗ A) LinearMap.id

theorem dL_nil (f : V) : dL [] f = f := rfl

theorem dL_cons (i : Fin 3) (l : List (Fin 3)) (f : V) : dL (i :: l) f = pderiv i (dL l f) :=
  rfl

theorem dL_perm {l l' : List (Fin 3)} (h : l.Perm l') : dL l = dL l' := by
  unfold dL
  refine h.foldr_eq' (fun i _ j _ A => LinearMap.ext fun f => ?_) _
  simp only [LinearMap.comp_apply]
  exact pderiv_comm j i _

theorem dL_pderiv (l : List (Fin 3)) (ν : Fin 3) (f : V) :
    dL l (pderiv ν f) = pderiv ν (dL l f) := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [dL_cons, dL_cons, ih, pderiv_comm]

theorem dL_lap (l : List (Fin 3)) (f : V) : dL l (lap f) = lap (dL l f) := by
  rw [lap_apply, lap_apply, map_sum]
  simp only [dL_pderiv]

/-- The iterated derivative along a tensor index, `∂_{a 0} ⋯ ∂_{a (ℓ-1)}`. -/
def dIt (a : Fin ℓ → Fin 3) : V →ₗ[ℝ] V := dL (List.ofFn a)

theorem dIt_perm (σ : Equiv.Perm (Fin ℓ)) (a : Fin ℓ → Fin 3) : dIt (a ∘ σ) = dIt a :=
  dL_perm (Equiv.Perm.ofFn_comp_perm σ a)

theorem dIt_zero (a : Fin 0 → Fin 3) (f : V) : dIt a f = f := by
  simp [dIt, dL_nil]

theorem dIt_cons {n : ℕ} (c : Fin 3) (a : Fin n → Fin 3) (f : V) :
    dIt (Fin.cons c a : Fin (n + 1) → Fin 3) f = pderiv c (dIt a f) := by
  simp only [dIt, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, dL_cons]

/-- Any slot can be differentiated last. -/
theorem dIt_extract {n : ℕ} (a : Fin (n + 1) → Fin 3) (p : Fin (n + 1)) (f : V) :
    dIt a f = pderiv (a p) (dIt (p.removeNth a) f) := by
  rw [← dIt_cons, Fin.cons_removeNth_eq_comp_cycleRange_symm, dIt_perm]

theorem dIt_pderiv (a : Fin ℓ → Fin 3) (ν : Fin 3) (f : V) :
    dIt a (pderiv ν f) = pderiv ν (dIt a f) := dL_pderiv _ ν f

theorem dIt_lap (a : Fin ℓ → Fin 3) (f : V) : dIt a (lap f) = lap (dIt a f) := dL_lap _ f

theorem removeNth_succ_cons {n : ℕ} (c : Fin 3) (a : Fin (n + 1) → Fin 3) (k : Fin (n + 1)) :
    (k.succ.removeNth (Fin.cons c a : Fin (n + 2) → Fin 3)) =
      Fin.cons c (k.removeNth a) := by
  funext i
  cases i using Fin.cases with
  | zero => simp [Fin.removeNth_apply]
  | succ i => simp [Fin.removeNth_apply, Fin.succ_succAbove_succ]

/-- **Leibniz rule** for the iterated derivative. -/
theorem dIt_X_mul {n : ℕ} (a : Fin (n + 1) → Fin 3) (μ : Fin 3) (g : V) :
    dIt a (X μ * g) = X μ * dIt a g +
      ∑ k, if a k = μ then dIt (k.removeNth a) g else 0 := by
  induction n with
  | zero =>
    rw [dIt_extract a 0, dIt_extract a 0, dIt_zero, dIt_zero, pderiv_X_mul, Fin.sum_univ_one,
      dIt_zero]
    by_cases h : a 0 = μ <;> simp [h, add_comm]
  | succ n ih =>
    obtain ⟨c, r, rfl⟩ : ∃ c r, a = Fin.cons c r := ⟨a 0, Fin.tail a, (Fin.cons_self_tail a).symm⟩
    rw [dIt_cons, dIt_cons, ih, map_add, pderiv_X_mul, map_sum]
    conv_rhs => rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.removeNth_zero, Fin.tail_cons,
      removeNth_succ_cons, dIt_cons, apply_ite (pderiv c), map_zero]
    by_cases h : c = μ
    · simp only [h, ite_true]; ring
    · simp only [h, ite_false]; ring

/-- The constant tensor `a ↦ (∂_{a 0} ⋯ ∂_{a (ℓ-1)} h)(0)` of a polynomial. -/
def tens (h : V) : (Fin ℓ → Fin 3) → ℝ := fun a => constantCoeff (dIt a h)

theorem tens_add (h h' : V) : tens (ℓ := ℓ) (h + h') = tens h + tens h' := by
  funext a; simp [tens]

theorem tens_C_mul (c : ℝ) (h : V) : tens (ℓ := ℓ) (C c * h) = c • tens h := by
  funext a; simp [tens, ← smul_eq_C_mul]

theorem tens_sum {ι : Type*} (s : Finset ι) (h : ι → V) :
    tens (ℓ := ℓ) (∑ i ∈ s, h i) = ∑ i ∈ s, tens (h i) := by
  funext a; simp [tens, Finset.sum_apply]

theorem tens_sub (h h' : V) : tens (ℓ := ℓ) (h - h') = tens h - tens h' := by
  funext a; simp [tens]

/-- A harmonic polynomial gives a symmetric traceless tensor. -/
theorem symTr_tens {h : V} (hh : lap h = 0) : SymTr (tens (ℓ := ℓ) h) := by
  refine ⟨fun σ a => by simp only [tens]; rw [show a ∘ σ = a ∘ σ from rfl, dIt_perm], ?_⟩
  intro i j hij a
  rcases ℓ with _ | m
  · exact i.elim0
  obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hij
  rcases m with _ | m
  · exact i'.elim0
  have e : ∀ c : Fin 3, dIt (update (update a (j.succAbove i') c) j c) h =
      pderiv c (pderiv c (dIt (i'.removeNth (j.removeNth a)) h)) := by
    intro c
    rw [dIt_extract _ j, update_self, Fin.removeNth_update, Fin.removeNth_update_succAbove,
      dIt_extract _ i', update_self, Fin.removeNth_update]
  simp only [tens, e, ← map_sum, ← lap_apply, ← dIt_lap, hh, map_zero]

/-- `S_{μν}` on `tens h` is `tens` of the rotation `L_{μν} h`. -/
theorem sAct_tens (μ ν : Fin 3) (h : V) (a : Fin ℓ → Fin 3) :
    sAct μ ν (tens h) a = tens (lRot μ ν h) a := by
  rcases ℓ with _ | n
  · simp [sAct, tens, dIt_zero, constantCoeff_lRot]
  have hu : ∀ (k : Fin (n + 1)) (c : Fin 3), tens h (update a k c) =
      constantCoeff (dIt (k.removeNth a) (pderiv c h)) := by
    intro k c
    simp only [tens]
    rw [dIt_extract _ k, update_self, Fin.removeNth_update, dIt_pderiv]
  simp only [sAct]
  simp only [hu]
  simp only [tens, lRot, map_sub, dIt_X_mul, map_add, map_mul, constantCoeff_X,
    zero_mul, zero_add, map_sum, apply_ite constantCoeff, map_zero, Finset.sum_sub_distrib]

/-! ### The zonal harmonic `|x|^ℓ |z|^ℓ P_ℓ(x̂·ẑ)` -/

/-- Coefficients of the degree-`ℓ` zonal harmonic in `(x·z, |x|²|z|²)`. -/
def zc (ℓ : ℕ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => -zc ℓ k * (((ℓ : ℝ) - 2 * k) * ((ℓ : ℝ) - 2 * k - 1)) /
      (2 * ((k : ℝ) + 1) * (2 * (ℓ : ℝ) - 2 * k - 1))

/-- The harmonic part of `(x·z)^ℓ`: `∑_k c_k |x|^{2k} (x·z)^{ℓ-2k} (z²)^k`. -/
def zh (ℓ : ℕ) (x : Fin 3 → ℝ) : V :=
  ∑ k ∈ Finset.range (ℓ / 2 + 1), C (zc ℓ k * xx x ^ k) * tm x (ℓ - 2 * k) k

theorem lap_zh (ℓ : ℕ) (x : Fin 3 → ℝ) : lap (zh ℓ x) = 0 := by
  set N := ℓ / 2
  set Bk : ℕ → V := fun k => C (zc ℓ k * xx x ^ (k + 1) *
    (((ℓ - 2 * k : ℕ) : ℝ) * (((ℓ - 2 * k : ℕ) : ℝ) - 1))) * tm x (ℓ - 2 * k - 2) k with hBk
  have hterm : ∀ k ∈ Finset.range (N + 1),
      lap (C (zc ℓ k * xx x ^ k) * tm x (ℓ - 2 * k) k) =
        Bk k - if k = 0 then 0 else Bk (k - 1) := by
    intro k hk
    have hk' : 2 * k ≤ ℓ := by
      have := Finset.mem_range.mp hk; omega
    rw [lap_C_mul, lap_tm]
    rcases k with _ | k
    · simp only [hBk, ite_true, sub_zero, Nat.cast_zero, mul_zero, zero_mul, map_zero,
        add_zero, pow_zero, mul_one]
      rw [← mul_assoc, ← C_mul]; congr 2; ring
    · simp only [hBk, Nat.add_sub_cancel, Nat.add_one_ne_zero, ↓reduceIte]
      have hi : ℓ - 2 * (k + 1) = ℓ - 2 * k - 2 := by omega
      have hc1 : (((ℓ - 2 * (k + 1) : ℕ) : ℝ)) = (ℓ : ℝ) - 2 * k - 2 := by
        rw [Nat.cast_sub hk']; push_cast; ring
      have hc2 : (((ℓ - 2 * k : ℕ) : ℝ)) = (ℓ : ℝ) - 2 * k := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      have hden : (2 * (ℓ : ℝ) - 2 * k - 1) ≠ 0 := by
        intro h0
        have h1 : ((2 * ℓ : ℕ) : ℝ) = ((2 * k + 1 : ℕ) : ℝ) := by push_cast; linarith
        have h2 := Nat.cast_injective h1
        omega
      have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
      have hc3 : (((ℓ - 2 * k - 2 : ℕ) : ℝ)) = (ℓ : ℝ) - 2 * k - 2 := by
        rw [← hi]; exact hc1
      rw [hi, hc3, hc2]
      push_cast
      have e1 : (zc ℓ (k + 1) * xx x ^ (k + 1)) *
          (2 * ((k : ℝ) + 1) * (2 * ((ℓ : ℝ) - 2 * k - 2) + 2 * ((k : ℝ) + 1) + 1)) =
          -(zc ℓ k * xx x ^ (k + 1) * (((ℓ : ℝ) - 2 * k) * ((ℓ : ℝ) - 2 * k - 1))) := by
        simp only [zc]
        rw [div_eq_mul_inv]
        have : (2 * ((k : ℝ) + 1) * (2 * (ℓ : ℝ) - 2 * k - 1))⁻¹ *
            (2 * ((k : ℝ) + 1) * (2 * (ℓ : ℝ) - 2 * k - 1)) = 1 :=
          inv_mul_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero hk1) hden)
        linear_combination (-(zc ℓ k * (((ℓ : ℝ) - 2 * k) * ((ℓ : ℝ) - 2 * k - 1))) *
          xx x ^ (k + 1)) * this
      have e2 : (zc ℓ (k + 1) * xx x ^ (k + 1)) *
          (((ℓ : ℝ) - 2 * k - 2) * ((ℓ : ℝ) - 2 * k - 2 - 1) * xx x) =
          zc ℓ (k + 1) * xx x ^ (k + 1 + 1) *
            (((ℓ : ℝ) - 2 * k - 2) * ((ℓ : ℝ) - 2 * k - 2 - 1)) := by ring
      rw [mul_add, ← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul, e1, e2, map_neg]
      ring
  have htel : ∀ M, ∑ k ∈ Finset.range (M + 1), (Bk k - if k = 0 then 0 else Bk (k - 1)) = Bk M := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, ih, ite_eq_right_iff.mpr (fun h => absurd h (Nat.succ_ne_zero M)),
        Nat.add_sub_cancel]
      ring
  rw [zh, map_sum, Finset.sum_congr rfl hterm, htel]
  have h01 : ℓ - 2 * N = 0 ∨ ℓ - 2 * N = 1 := by omega
  simp only [hBk]
  rcases h01 with h | h <;> rw [h] <;> simp

/-- `L_{αβ}` on `(x·z)^i (z²)^j`. -/
theorem lRot_tm (x : Fin 3 → ℝ) (α β : Fin 3) (i j : ℕ) :
    lRot α β (tm x i j) = C (i : ℝ) * (X α * C (x β) - X β * C (x α)) * tm x (i - 1) j := by
  simp only [lRot, pderiv_tm, map_mul]
  ring

/-- The generators of the rotations fixing `x`, on polynomials:
`|x|² L_{μν} + x_μ ∑_ρ x_ρ L_{νρ} - x_ν ∑_ρ x_ρ L_{μρ}`. -/
def jL (x : Fin 3 → ℝ) (μ ν : Fin 3) : V →ₗ[ℝ] V :=
  xx x • lRotL μ ν + x μ • ∑ ρ, x ρ • lRotL ν ρ - x ν • ∑ ρ, x ρ • lRotL μ ρ

theorem jL_tm (x : Fin 3 → ℝ) (μ ν : Fin 3) (i j : ℕ) : jL x μ ν (tm x i j) = 0 := by
  simp only [jL, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
    lRotL_apply, lRot_tm, smul_eq_C_mul, xx,
    map_pow, map_add, Fin.sum_univ_three]
  ring

theorem jL_zh (ℓ : ℕ) (x : Fin 3 → ℝ) (μ ν : Fin 3) : jL x μ ν (zh ℓ x) = 0 := by
  simp only [zh, map_sum, ← smul_eq_C_mul, map_smul, jL_tm, smul_zero, Finset.sum_const_zero]

theorem tens_smul (c : ℝ) (h : V) : tens (ℓ := ℓ) (c • h) = c • tens h := by
  rw [smul_eq_C_mul, tens_C_mul]

/-- **The level-zero state** `ψ₀ = (x^{⊗ℓ})_{traceless}` (up to normalisation): the constant
tensor of the zonal harmonic `zh ℓ x`. -/
def ward0 (x : Fin 3 → ℝ) : W ℓ := fun b => C (tens (zh ℓ x) b)

/-- The rotations fixing `x`, on states: `|x|² M_{μν} + x_μ ∑_ρ x_ρ M_{νρ} - x_ν ∑_ρ x_ρ M_{μρ}`
(`x² Π M Π` with `Π` the projector orthogonal to `x`). -/
def jW (x : Fin 3 → ℝ) (μ ν : Fin 3) : Module.End ℝ (W ℓ) :=
  xx x • mW μ ν + x μ • ∑ ρ, x ρ • mW ν ρ - x ν • ∑ ρ, x ρ • mW μ ρ

theorem ward0_mem (x : Fin 3 → ℝ) : ward0 (ℓ := ℓ) x ∈ lvl ℓ 0 :=
  ⟨fun _ => isHomogeneous_C _ _, symTr_map (C : ℝ →+* V).toAddMonoidHom (symTr_tens (lap_zh ℓ x))⟩

/-- `ψ₀` is invariant under the rotations fixing `x`. -/
theorem jW_ward0 (x : Fin 3 → ℝ) (μ ν : Fin 3) : jW x μ ν (ward0 (ℓ := ℓ) x) = 0 := by
  have hm : ∀ α β, mW α β (ward0 (ℓ := ℓ) x) = fun b => C (tens (lRot α β (zh ℓ x)) b) := by
    intro α β
    change mW α β (fun b => C (tens (zh ℓ x) b)) = _
    rw [mW_const]
    funext b
    rw [sAct_tens]
  have h0 := congrArg (tens (ℓ := ℓ)) (jL_zh ℓ x μ ν)
  simp only [jL, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.sum_apply, lRotL_apply, tens_sub, tens_add, tens_smul, tens_sum] at h0
  funext b
  have hb := congrFun h0 b
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul] at hb
  simp only [jW, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.sum_apply, hm, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Finset.sum_apply,
    smul_eq_C_mul, Pi.zero_apply]
  have hz : tens (ℓ := ℓ) (0 : V) b = 0 := by simp [tens]
  rw [hz] at hb
  have := congrArg (C : ℝ →+* V) hb
  simpa only [map_sub, map_add, map_mul, map_sum, map_zero] using this

end Primary

/-! ## C. The Ward identity and the recursion -/

section Ward

/-- `R_μ = 2 x_μ (x·P) - |x|² P_μ`, the right side of `K_μ φ(x) φ(-x) |0⟩ = R_μ φ(x) φ(-x) |0⟩`. -/
def wRW (x : Fin 3 → ℝ) (μ : Fin 3) : Module.End ℝ (W ℓ) :=
  (2 * x μ) • ∑ ρ, x ρ • xW ρ - xx x • xW μ

theorem xW_comm (ρ σ : Fin 3) (u : W ℓ) : xW ρ (xW σ u) = xW σ (xW ρ u) := by
  funext a; simp only [xW_apply]; ring

theorem wRW_apply' (x : Fin 3 → ℝ) (μ : Fin 3) (u : W ℓ) (a : Fin ℓ → Fin 3) :
    wRW x μ u a = (C (2 * x μ) * ∑ ρ, C (x ρ) * X ρ - C (xx x) * X μ) * u a := by
  simp only [wRW, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.sum_apply, Pi.sub_apply,
    Pi.smul_apply, Finset.sum_apply, xW_apply, smul_eq_C_mul, sub_mul, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]

theorem wRW_comm (x : Fin 3 → ℝ) (μ ν : Fin 3) (u : W ℓ) :
    wRW x μ (wRW x ν u) = wRW x ν (wRW x μ u) := by
  funext a
  simp only [wRW_apply']
  ring

theorem isHomogeneous_lRot {f : V} {n : ℕ} (hf : f.IsHomogeneous n) (α β : Fin 3) :
    (lRot α β f).IsHomogeneous n := by
  rcases n with _ | m
  · rw [eq_C_of_isHomogeneous_zero hf]
    simp [lRot, isHomogeneous_zero]
  · have h : ∀ γ δ : Fin 3, (X γ * pderiv δ f).IsHomogeneous (m + 1) := fun γ δ => by
      have := (isHomogeneous_X ℝ γ).mul (hf.pderiv (i := δ))
      simpa [add_comm] using this
    rw [← mem_homogeneousSubmodule]
    exact Submodule.sub_mem _ ((mem_homogeneousSubmodule _ _).mpr (h α β))
      ((mem_homogeneousSubmodule _ _).mpr (h β α))

theorem mW_mem {n : ℕ} {u : W ℓ} (hu : u ∈ lvl ℓ n) (α β : Fin 3) : mW α β u ∈ lvl ℓ n := by
  refine ⟨fun a => ?_, ?_⟩
  · rw [mW_apply, ← mem_homogeneousSubmodule]
    exact Submodule.add_mem _ ((mem_homogeneousSubmodule _ _).mpr
      (isHomogeneous_lRot (hu.1 a) α β))
      ((mem_homogeneousSubmodule _ _).mpr (isHomogeneous_sAct hu.1 α β a))
  · have e : mW α β u = fun a => lRot α β (u a) + sAct α β u a := funext (mW_apply α β u)
    rw [e]
    exact symTr_add (symTr_map (lRotL α β).toAddMonoidHom hu.2) (symTr_sAct α β hu.2)

theorem xW_mem {n : ℕ} {u : W ℓ} (hu : u ∈ lvl ℓ n) (ρ : Fin 3) : xW ρ u ∈ lvl ℓ (n + 1) :=
  ⟨isHom_xW ρ hu.1, symTr_xW ρ hu.2⟩

theorem kW_mem (t : ℝ) {n : ℕ} {u : W ℓ} (hu : u ∈ lvl ℓ (n + 1)) (μ : Fin 3) :
    kW t μ u ∈ lvl ℓ n :=
  ⟨isHom_kW t μ hu.1, symTr_kW t μ hu.2⟩

theorem jW_mem (x : Fin 3 → ℝ) {n : ℕ} {u : W ℓ} (hu : u ∈ lvl ℓ n) (μ ν : Fin 3) :
    jW x μ ν u ∈ lvl ℓ n := by
  simp only [jW, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.sum_apply]
  refine (lvl ℓ n).sub_mem ((lvl ℓ n).add_mem ((lvl ℓ n).smul_mem _ (mW_mem hu μ ν))
    ((lvl ℓ n).smul_mem _ ((lvl ℓ n).sum_mem fun ρ _ => (lvl ℓ n).smul_mem _ (mW_mem hu ν ρ))))
    ((lvl ℓ n).smul_mem _ ((lvl ℓ n).sum_mem fun ρ _ => (lvl ℓ n).smul_mem _ (mW_mem hu μ ρ)))

theorem wRW_mem (x : Fin 3 → ℝ) {n : ℕ} {u : W ℓ} (hu : u ∈ lvl ℓ n) (μ : Fin 3) :
    wRW x μ u ∈ lvl ℓ (n + 1) := by
  simp only [wRW, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.sum_apply]
  exact (lvl ℓ (n + 1)).sub_mem ((lvl ℓ (n + 1)).smul_mem _ ((lvl ℓ (n + 1)).sum_mem
    fun ρ _ => (lvl ℓ (n + 1)).smul_mem _ (xW_mem hu ρ))) ((lvl ℓ (n + 1)).smul_mem _ (xW_mem hu μ))

theorem mW_self (α : Fin 3) (u : W ℓ) : mW α α u = 0 := by
  have h := mW_antisymm α α u
  have h2 : (2 : ℝ) • mW α α u = 0 := by rw [two_smul]; nth_rewrite 1 [h]; exact neg_add_cancel _
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

theorem mW_10 (u : W ℓ) : mW 1 0 u = -mW 0 1 u := mW_antisymm 0 1 u
theorem mW_20 (u : W ℓ) : mW 2 0 u = -mW 0 2 u := mW_antisymm 0 2 u
theorem mW_21 (u : W ℓ) : mW 2 1 u = -mW 1 2 u := mW_antisymm 1 2 u

/-- **The curl of `K R`:** `K_μ R_ν - K_ν R_μ = R_ν K_μ - R_μ K_ν + 4t J_{μν}`. -/
theorem kW_wRW_curl (t : ℝ) (x : Fin 3 → ℝ) (μ ν : Fin 3) (u : W ℓ) :
    kW t μ (wRW x ν u) - kW t ν (wRW x μ u) =
      wRW x ν (kW t μ u) - wRW x μ (kW t ν u) + (4 * t) • jW x μ ν u := by
  simp only [wRW, jW, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.sum_apply, map_sub, map_smul, map_sum, kW_xW]
  fin_cases μ <;> fin_cases ν <;>
    simp [Fin.sum_univ_three, mW_self, mW_10, mW_20, mW_21, xx] <;> module

/-- `K` is a vector: `[K_ρ, J_{μν}]` rotates the index `ρ`. -/
theorem kW_jW (t : ℝ) (x : Fin 3 → ℝ) (ρ μ ν : Fin 3) (u : W ℓ) :
    kW t ρ (jW x μ ν u) = jW x μ ν (kW t ρ u) +
      xx x • ((if μ = ρ then kW t ν u else 0) - (if ν = ρ then kW t μ u else 0)) +
      x μ • ∑ σ, x σ • ((if ν = ρ then kW t σ u else 0) - (if σ = ρ then kW t ν u else 0)) -
      x ν • ∑ σ, x σ • ((if μ = ρ then kW t σ u else 0) - (if σ = ρ then kW t μ u else 0)) := by
  simp only [jW, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.sum_apply, map_sub, map_add, map_smul, map_sum, kW_mW, smul_add, smul_sub,
    Finset.smul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  abel

/-- `P` is a vector: `[J_{μν}, P_γ]`. -/
theorem jW_xW (x : Fin 3 → ℝ) (μ ν γ : Fin 3) (u : W ℓ) :
    jW x μ ν (xW γ u) = xW γ (jW x μ ν u) +
      xx x • ((if ν = γ then xW μ u else 0) - (if μ = γ then xW ν u else 0)) +
      x μ • ∑ ρ, x ρ • ((if ρ = γ then xW ν u else 0) - (if ν = γ then xW ρ u else 0)) -
      x ν • ∑ ρ, x ρ • ((if ρ = γ then xW μ u else 0) - (if μ = γ then xW ρ u else 0)) := by
  simp only [jW, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.sum_apply, map_sub, map_add, map_smul, map_sum, mW_xW, smul_add, smul_sub,
    Finset.smul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  abel

/-- **Invariance propagates:** if `K_σ χ = t R_σ ψ` and `ψ` is invariant under the rotations
fixing `x`, then `J_{μν} χ` is killed by every `K_ρ`. -/
theorem kW_jW_eq_zero (t : ℝ) (x : Fin 3 → ℝ) {χ ψ : W ℓ}
    (hK : ∀ σ, kW t σ χ = t • wRW x σ ψ) (hJ : ∀ μ ν, jW x μ ν ψ = 0) (ρ μ ν : Fin 3) :
    kW t ρ (jW x μ ν χ) = 0 := by
  rw [kW_jW]
  simp only [hK, map_smul, wRW, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    map_sub, map_sum, jW_xW, hJ, map_zero, zero_add]
  fin_cases ρ <;> fin_cases μ <;> fin_cases ν <;>
    simp [Fin.sum_univ_three, xx] <;> module

end Ward

/-! ## D. The spinning Ward ket: existence and uniqueness -/

section Ket

/-- The invariants carried by the recursion: a symmetric traceless level-`n` state, invariant
under the rotations fixing `x`, with `R_μ K_ν ψ` symmetric in `μ ν`. -/
def WGood (t : ℝ) (x : Fin 3 → ℝ) (n : ℕ) (ψ : W ℓ) : Prop :=
  ψ ∈ lvl ℓ n ∧ (∀ μ ν, jW x μ ν ψ = 0) ∧ ∀ μ ν, wRW x μ (kW t ν ψ) = wRW x ν (kW t μ ψ)

theorem wGood_zero (t : ℝ) (x : Fin 3 → ℝ) : WGood (ℓ := ℓ) t x 0 (ward0 x) := by
  refine ⟨ward0_mem x, jW_ward0 x, fun μ ν => ?_⟩
  have h : ∀ σ, kW t σ (ward0 (ℓ := ℓ) x) = 0 := fun σ => kW_const t σ _
  rw [h, h, map_zero, map_zero]

theorem wGood_one (t : ℝ) (x : Fin 3 → ℝ) : WGood (ℓ := ℓ) t x 1 0 :=
  ⟨(lvl ℓ 1).zero_mem, fun _ _ => map_zero _, fun _ _ => by simp⟩

/-- **One step of the Ward recursion.** For `0 < t < 1/(2(ℓ+1))`, a good level-`n` state `ψ`
has a good level-`(n+2)` state `χ` with `K_μ χ = t R_μ ψ` (the Ward identity at `t = 1/(2Δ)`). -/
theorem exists_wardStep {t : ℝ} (ht0 : 0 < t) (ht : t * (2 * ((ℓ : ℝ) + 1)) < 1)
    (x : Fin 3 → ℝ) {n : ℕ} {ψ : W ℓ} (hψ : WGood t x n ψ) :
    ∃ χ, WGood t x (n + 2) χ ∧ ∀ μ, kW t μ χ = t • wRW x μ ψ := by
  obtain ⟨hmem, hJ, hRK⟩ := hψ
  have hg : ∀ ν, t • wRW x ν ψ ∈ lvl ℓ (n + 1) := fun ν =>
    (lvl ℓ (n + 1)).smul_mem t (wRW_mem x hmem ν)
  have hcurl : ∀ μ ν, kW t μ (t • wRW x ν ψ) = kW t ν (t • wRW x μ ψ) := by
    intro μ ν
    have h := kW_wRW_curl t x μ ν ψ
    rw [hRK ν μ, sub_self, hJ, smul_zero, add_zero, sub_eq_zero] at h
    rw [map_smul, map_smul, h]
  obtain ⟨χ, hχ, hK⟩ := exists_kW_eq ht0 ht (fun ν => t • wRW x ν ψ) hg hcurl
  refine ⟨χ, ⟨hχ, fun μ ν => ?_, fun μ ν => ?_⟩, hK⟩
  · exact eq_zero_of_kW_eq_zero ht0 ht (by omega) (jW_mem x hχ μ ν).1 (jW_mem x hχ μ ν).2
      fun ρ => kW_jW_eq_zero t x hK hJ ρ μ ν
  · rw [hK, hK, map_smul, map_smul, wRW_comm]

/-- The recursion, carrying its invariants. -/
def wardSeq {t : ℝ} (ht0 : 0 < t) (ht : t * (2 * ((ℓ : ℝ) + 1)) < 1) (x : Fin 3 → ℝ) :
    (n : ℕ) → {ψ : W ℓ // WGood t x n ψ}
  | 0 => ⟨ward0 x, wGood_zero t x⟩
  | 1 => ⟨0, wGood_one t x⟩
  | n + 2 => ⟨Classical.choose (exists_wardStep ht0 ht x (wardSeq ht0 ht x n).2),
      (Classical.choose_spec (exists_wardStep ht0 ht x (wardSeq ht0 ht x n).2)).1⟩

theorem wardSeq_succ_succ {t : ℝ} (ht0 : 0 < t) (ht : t * (2 * ((ℓ : ℝ) + 1)) < 1)
    (x : Fin 3 → ℝ) (n : ℕ) (μ : Fin 3) :
    kW t μ (wardSeq ht0 ht x (n + 2)).1 = t • wRW x μ (wardSeq ht0 ht x n).1 :=
  (Classical.choose_spec (exists_wardStep ht0 ht x (wardSeq ht0 ht x n).2)).2 μ

theorem t_bounds {Δ : ℝ} (hΔ : (ℓ : ℝ) + 1 < Δ) :
    0 < 1 / (2 * Δ) ∧ 1 / (2 * Δ) * (2 * ((ℓ : ℝ) + 1)) < 1 := by
  have hℓ : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
  have hΔ0 : 0 < Δ := by linarith
  refine ⟨by positivity, ?_⟩
  rw [div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]
  linarith

/-- **The spinning three-point Ward ket** `ψ_{n,ℓ}(x)` (`P39-C4a`): the level-`n` component of
the projection of `φ(x) φ(-x) |0⟩` on the spin-`ℓ` conformal family, in #107's polynomial model
(`P_μ ↦ x_μ`, `K_μ ↦ kW t μ / t`, `t = 1/(2Δ)`). Defined for `Δ > ℓ + 1`, `0` otherwise. -/
def spinWardKet (Δ : ℝ) (x : Fin 3 → ℝ) (n : ℕ) : W ℓ :=
  if h : (ℓ : ℝ) + 1 < Δ then (wardSeq (t_bounds h).1 (t_bounds h).2 x n).1 else 0

/-- **The three-point Ward identity** for a family of spin-`ℓ` states: level `0` is the
traceless part of `x^{⊗ℓ}`, and `K_μ ψ_{n+2} = (2 x_μ (x·P) - |x|² P_μ) ψ_n`,
`K_μ ψ_1 = 0`, with `K_μ = kW t μ / t` and `t = 1/(2Δ)`. -/
def IsSpinWardKet (Δ : ℝ) (x : Fin 3 → ℝ) (ψ : ℕ → W ℓ) : Prop :=
  (∀ n, ψ n ∈ lvl ℓ n) ∧ ψ 0 = ward0 x ∧ (∀ μ, kW (1 / (2 * Δ)) μ (ψ 1) = 0) ∧
    ∀ n μ, kW (1 / (2 * Δ)) μ (ψ (n + 2)) = (1 / (2 * Δ)) • wRW x μ (ψ n)

/-- **Existence:** `spinWardKet` solves the Ward identity for `Δ > ℓ + 1`. -/
theorem isSpinWardKet_spinWardKet {Δ : ℝ} (hΔ : (ℓ : ℝ) + 1 < Δ) (x : Fin 3 → ℝ) :
    IsSpinWardKet Δ x (spinWardKet (ℓ := ℓ) Δ x) := by
  have e : ∀ n, spinWardKet (ℓ := ℓ) Δ x n =
      (wardSeq (t_bounds hΔ).1 (t_bounds hΔ).2 x n).1 := fun n => by
    simp [spinWardKet, hΔ]
  refine ⟨fun n => ?_, ?_, fun μ => ?_, fun n μ => ?_⟩
  · rw [e]; exact (wardSeq _ _ x n).2.1
  · rw [e]; rfl
  · rw [e]; exact map_zero _
  · rw [e, e]; exact wardSeq_succ_succ _ _ x n μ

/-- **Uniqueness:** for `Δ > ℓ + 1` the Ward identity determines the ket (no null states). -/
theorem spinWardKet_unique {Δ : ℝ} (hΔ : (ℓ : ℝ) + 1 < Δ) (x : Fin 3 → ℝ) {ψ : ℕ → W ℓ}
    (hψ : IsSpinWardKet Δ x ψ) : ψ = spinWardKet Δ x := by
  obtain ⟨ht0, ht⟩ := t_bounds hΔ
  obtain ⟨hm, h0, h1, h2⟩ := hψ
  obtain ⟨hm', h0', h1', h2'⟩ := isSpinWardKet_spinWardKet (ℓ := ℓ) hΔ x
  funext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | n
    · rw [h0, h0']
    · exact eq_of_kW_eq ht0 ht le_rfl (hm 1) (hm' 1) fun μ => by rw [h1, h1']
    · exact eq_of_kW_eq ht0 ht (by omega) (hm _) (hm' _) fun μ => by
        rw [h2, h2', ih n (by omega)]

/-- The ket is invariant under the rotations fixing `x` (`ψ_n(x)` is a zonal state). -/
theorem jW_spinWardKet {Δ : ℝ} (hΔ : (ℓ : ℝ) + 1 < Δ) (x : Fin 3 → ℝ) (n : ℕ) (μ ν : Fin 3) :
    jW x μ ν (spinWardKet (ℓ := ℓ) Δ x n) = 0 := by
  simp only [spinWardKet, hΔ, dite_true]
  exact (wardSeq _ _ x n).2.2.1 μ ν

/-- Odd levels vanish. -/
theorem spinWardKet_odd {Δ : ℝ} (hΔ : (ℓ : ℝ) + 1 < Δ) (x : Fin 3 → ℝ) (n : ℕ) :
    spinWardKet (ℓ := ℓ) Δ x (2 * n + 1) = 0 := by
  obtain ⟨ht0, ht⟩ := t_bounds hΔ
  obtain ⟨hm, -, h1, h2⟩ := isSpinWardKet_spinWardKet (ℓ := ℓ) hΔ x
  induction n with
  | zero => exact eq_zero_of_kW_eq_zero ht0 ht le_rfl (hm 1).1 (hm 1).2 h1
  | succ n ih =>
    have e : 2 * (n + 1) + 1 = (2 * n + 1) + 2 := by ring
    rw [e]
    exact eq_zero_of_kW_eq_zero ht0 ht (by omega) (hm _).1 (hm _).2 fun μ => by
      rw [h2, ih, map_zero, smul_zero]

end Ket

/-! ## E. Pinning `ω`, spin sectors and the named Prop -/

section Pin

/-- The physical level-`n` pairing `⟨p|q⟩ = (2Δ)^n B_{1/(2Δ)}(p, q)` (`vermaGram_spin`). -/
def qfS (Δ : ℝ) (n : ℕ) (p q : W ℓ) : ℝ := (2 * Δ) ^ n * bt (1 / (2 * Δ)) p q

/-- The external state at level `n` on word states: `ω_n(P_w |b⟩) = ⟨P_w b | ψ_n(x)⟩`. -/
def wardFunSpin (Δ : ℝ) (x : Fin 3 → ℝ) (n : ℕ) (u : List (Fin 3)) (d : Fin ℓ → Fin 3) : ℝ :=
  qfS Δ n (st u d) (spinWardKet Δ x n)

/-- The same as a vector on #101's level-`n` word states (`VermaGramData.ext`). -/
def wardExtSpin (Δ : ℝ) (x : Fin 3 → ℝ) (n : ℕ) : VState (Fin ℓ → Fin 3) n → ℝ :=
  fun p => wardFunSpin Δ x n (List.ofFn p.1) p.2

/-- **The spinning three-point Ward identity in #101's algebra.** With `kDual` the action of
`K_ν` on functionals (built from `[K_μ, P_ν] = 2 (δ_{μν} D - M_{μν})` and
`M_{μν} |b⟩ = ∑_a S_{μν,ab} |a⟩` alone), the pinned overlaps obey
`ω_{n+2}(P_μ P_w |b⟩) = 2 x_μ ∑_ν x_ν ω_n(K_ν P_w |b⟩) - |x|² ω_n(K_μ P_w |b⟩)`. -/
theorem wardFunSpin_cons {Δ : ℝ} (hΔ : (ℓ : ℝ) + 1 < Δ) (x : Fin 3 → ℝ) (n : ℕ) (μ : Fin 3)
    (w : List (Fin 3)) (b : Fin ℓ → Fin 3) :
    wardFunSpin Δ x (n + 2) (μ :: w) b =
      2 * x μ * ∑ ν : Fin 3, x ν * kDual Δ (tensorS ℓ) ν (wardFunSpin Δ x n) w b -
        xx x * kDual Δ (tensorS ℓ) μ (wardFunSpin Δ x n) w b := by
  have hΔ0 : Δ ≠ 0 := by
    have : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
    exact ne_of_gt (by linarith)
  obtain ⟨-, -, -, h2⟩ := isSpinWardKet_spinWardKet (ℓ := ℓ) hΔ x
  have e : wardFunSpin (ℓ := ℓ) Δ x n = fun u d =>
      ((2 * Δ) ^ n • (bt (1 / (2 * Δ))).flip (spinWardKet Δ x n)) (st u d) := by
    funext u d; simp [wardFunSpin, qfS]
  have hk : ∀ ν, kDual Δ (tensorS ℓ) ν (wardFunSpin Δ x n) w b =
      (2 * Δ) ^ (n + 1) * bt (1 / (2 * Δ)) (st w b) (xW ν (spinWardKet Δ x n)) := by
    intro ν
    rw [e, kDual_spin hΔ0, LinearMap.smul_apply, LinearMap.flip_apply, smul_eq_mul,
      ← bt_xW_right, pow_succ]
    ring
  simp only [hk]
  simp only [wardFunSpin, qfS, st_cons, bt_xW, h2, wRW, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.sum_apply, map_sub, map_smul, map_sum, smul_eq_mul,
    Finset.mul_sum]
  have hc : (2 * Δ) ^ (n + 2) * (1 / (2 * Δ)) = (2 * Δ) ^ (n + 1) := by
    field_simp; ring
  rw [← mul_assoc, hc, mul_sub, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by ring
  · ring

/-! ### Spin sectors: eigenspaces of the total Casimir -/

/-- The total rotation Casimir `∑_{α,β} M_{αβ}²` (`= -2 j (j + 1)` on spin `j`). -/
def casW : Module.End ℝ (W ℓ) := ∑ α : Fin 3, ∑ β : Fin 3, mW α β ∘ₗ mW α β

/-- A level-`n`, total-spin-`j` state. -/
def IsSpinSector (n j : ℕ) (P : W ℓ) : Prop :=
  P ∈ lvl ℓ n ∧ casW P = (-(2 * ((j : ℝ) * ((j : ℝ) + 1)))) • P

theorem bt_casW (t : ℝ) (p q : W ℓ) : bt t (casW p) q = bt t p (casW q) := by
  have e : ∀ u : W ℓ, casW u = ∑ α, ∑ β, mW α β (mW α β u) := fun u => by
    simp only [casW, LinearMap.sum_apply, LinearMap.comp_apply]
  rw [e, e, map_sum, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [map_sum, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [bt_mW, bt_mW, neg_neg]

theorem bt_sector_ortho (t : ℝ) {n n' j j' : ℕ} {P Q : W ℓ} (hP : IsSpinSector n j P)
    (hQ : IsSpinSector n' j' Q) (hne : j ≠ j') : bt t P Q = 0 := by
  have h := bt_casW t P Q
  rw [hP.2, hQ.2, bt_smul_left, map_smul, smul_eq_mul] at h
  have hj : ((j : ℝ) * ((j : ℝ) + 1)) ≠ (j' : ℝ) * ((j' : ℝ) + 1) := by
    intro h'
    rcases lt_or_gt_of_ne hne with hl | hl
    · have : (j : ℝ) < j' := by exact_mod_cast hl
      nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    · have : (j' : ℝ) < j := by exact_mod_cast hl
      nlinarith [(Nat.cast_nonneg j' : (0 : ℝ) ≤ j')]
  have : (-(2 * ((j : ℝ) * ((j : ℝ) + 1))) - -(2 * ((j' : ℝ) * ((j' : ℝ) + 1)))) *
      bt t P Q = 0 := by rw [sub_mul]; linarith
  rcases mul_eq_zero.mp this with h0 | h0
  · exact absurd (by linarith) hj
  · exact h0

/-- Positivity on a level: `B(P, P) > 0` for `0 ≠ P ∈ lvl ℓ n`, `Δ > ℓ + 1`. -/
theorem bt_lvl_pos {Δ : ℝ} (hΔ : (ℓ : ℝ) + 1 < Δ) {n : ℕ} {P : W ℓ} (hP : P ∈ lvl ℓ n)
    (h0 : P ≠ 0) : 0 < bt (1 / (2 * Δ)) P P := by
  obtain ⟨ht0, ht⟩ := t_bounds hΔ
  obtain ⟨z, hz, rfl⟩ := exists_vecL hP.1 hP.2
  exact bt_vecL_pos ht0.le ht hz fun hz0 => h0 (by rw [hz0, map_zero])

/-- The sector components of a sum of sectors are its `B`-orthogonal projections. -/
theorem bt_sector_sum (t : ℝ) {n j N : ℕ} {P : ℕ → W ℓ} (hP : ∀ j, IsSpinSector n j (P j))
    (hj : j ∈ Finset.range N) :
    bt t (P j) (∑ j' ∈ Finset.range N, P j') = bt t (P j) (P j) := by
  rw [map_sum, Finset.sum_eq_single j (fun j' _ hne => bt_sector_ortho t (hP j) (hP j')
    (Ne.symm hne)) (fun h => absurd hj h)]

/-- **Sector components are unique:** two sector decompositions of the same state agree. -/
theorem sector_unique {Δ : ℝ} (hΔ : (ℓ : ℝ) + 1 < Δ) {n N : ℕ} {P Q : ℕ → W ℓ}
    (hP : ∀ j, IsSpinSector n j (P j)) (hQ : ∀ j, IsSpinSector n j (Q j))
    (h : ∑ j ∈ Finset.range N, P j = ∑ j ∈ Finset.range N, Q j) :
    ∀ j ∈ Finset.range N, P j = Q j := by
  intro j hj
  have hS : ∀ j, IsSpinSector n j (P j - Q j) := fun j =>
    ⟨sub_mem (hP j).1 (hQ j).1, by rw [map_sub, (hP j).2, (hQ j).2, smul_sub]⟩
  have hsum : ∑ j ∈ Finset.range N, (P j - Q j) = 0 := by
    rw [Finset.sum_sub_distrib, h, sub_self]
  by_contra hne
  have hpos := bt_lvl_pos hΔ (hS j).1 (sub_ne_zero.mpr hne)
  rw [← bt_sector_sum _ hS hj, hsum, map_zero] at hpos
  exact lt_irrefl _ hpos

/-! ### The one-column family of a sector and `B_{n,j}` -/

/-- `0` columns for the zero sector, else one. -/
def spinSecDim (P : W ℓ) : ℕ := by classical exact if P = 0 then 0 else 1

/-- The one-column family of a sector component (reduced coefficients `z`). -/
def spinSecBasis {n : ℕ} (P : W ℓ) (z : VState (Fin ℓ → Fin 3) n → ℝ) :
    Matrix (VState (Fin ℓ → Fin 3) n) (Fin (spinSecDim P)) ℝ :=
  Matrix.of fun q _ => z q

theorem spinSecBasis_reduced {n : ℕ} {P : W ℓ} {z : VState (Fin ℓ → Fin 3) n → ℝ}
    (hz : z ∈ Dsub n) : IsReducedFamily (spinSecBasis P z) :=
  ⟨fun w a _ hw => hz.1 w a hw, fun w _ => hz.2 w⟩

theorem spinSecBasis_indep {n : ℕ} {P : W ℓ} {z : VState (Fin ℓ → Fin 3) n → ℝ}
    (hz : vecL n z = P) : LinearIndependent ℝ (spinSecBasis P z)ᵀ := by
  classical
  by_cases h : P = 0
  · have : IsEmpty (Fin (spinSecDim P)) := by
      rw [show spinSecDim P = 0 by simp [spinSecDim, h]]; infer_instance
    exact linearIndependent_empty_type
  · have : Unique (Fin (spinSecDim P)) := by
      rw [show spinSecDim P = 1 by simp [spinSecDim, h]]; infer_instance
    refine linearIndependent_unique_iff.mpr fun h0 => h ?_
    have : z = 0 := by
      funext q; have := congrFun h0 q; simpa [spinSecBasis, Matrix.transpose_apply] using this
    rw [← hz, this, map_zero]

theorem dotProduct_wardExt (Δ : ℝ) {n : ℕ} (z : VState (Fin ℓ → Fin 3) n → ℝ) (ψ : W ℓ) :
    z ⬝ᵥ (fun q => qfS Δ n (st (List.ofFn q.1) q.2) ψ) = qfS Δ n (vecL n z) ψ := by
  simp only [dotProduct, qfS, vecL_def, map_sum, map_smul, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun q _ => by ring

/-- **`B_{n,j} = vᵀ G⁻¹ v` of a sector is the squared norm of the sector component**, when the
component `P` of `ψ` is `B`-orthogonal to the rest of `ψ`. -/
theorem hrB_spinSecBasis {Δ : ℝ} (hΔ : (ℓ : ℝ) + 1 < Δ) {n : ℕ} {P ψ : W ℓ}
    {z : VState (Fin ℓ → Fin 3) n → ℝ} (hz : z ∈ Dsub n) (hzP : vecL n z = P)
    (horth : bt (1 / (2 * Δ)) P ψ = bt (1 / (2 * Δ)) P P) :
    hrB Δ (tensorS ℓ) (spinSecBasis P z) (fun q => qfS Δ n (st (List.ofFn q.1) q.2) ψ) =
      qfS Δ n P P := by
  classical
  have hΔ0 : 0 < Δ := by
    have : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
    linarith
  by_cases h : P = 0
  · have : IsEmpty (Fin (spinSecDim P)) := by
      rw [show spinSecDim P = 0 by simp [spinSecDim, h]]; infer_instance
    simp [hrB, dotProduct, h, qfS]
  · have : Unique (Fin (spinSecDim P)) := by
      rw [show spinSecDim P = 1 by simp [spinSecDim, h]]; infer_instance
    have hv : (spinSecBasis P z)ᵀ *ᵥ (fun q => qfS Δ n (st (List.ofFn q.1) q.2) ψ) =
        fun _ => qfS Δ n P ψ := by
      funext i
      conv_rhs => rw [← hzP, ← dotProduct_wardExt]
      rfl
    have hG : gramMatrix Δ (tensorS ℓ) (spinSecBasis P z) default default = qfS Δ n P P := by
      have hcol : spinSecBasis P z *ᵥ Pi.single default 1 = z := by
        funext q; simp [spinSecBasis, mulVec, dotProduct]
      have key : gramMatrix Δ (tensorS ℓ) (spinSecBasis P z) default default =
          Pi.single default 1 ⬝ᵥ (gramMatrix Δ (tensorS ℓ) (spinSecBasis P z) *ᵥ
            Pi.single default 1) := by
        simp [mulVec, dotProduct]
      rw [key, gramMatrix, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
        vecMul_transpose, dotProduct_fullGram_spin hΔ0.ne', hcol, hzP, qfS]
    have hpos : 0 < qfS Δ n P P :=
      mul_pos (pow_pos (by positivity) _)
        (bt_lvl_pos hΔ (by rw [← hzP]; exact ⟨isHom_vecL z, symTr_vecL hz⟩) h)
    rw [hrB, hv, quad_unique _ _ (by rw [hG]; exact hpos.ne'), hG]
    simp only [qfS] at hpos ⊢
    rw [horth]
    field_simp

/-! ### The named Prop and the bridge to #101 -/

/-- **The Hogervorst–Rychkov block with the external state pinned (spin `ℓ` exchange).** A
formal Casimir solution `F` with `levelSum 0 > 0` whose level-`n` Legendre coefficients are the
squared norms of the total-spin-`j` components of the Ward ket `ψ_{n,ℓ}(e₃)`:
`ψ_n = ∑_j P_j`, `casW P_j = -2 j (j+1) P_j`, and `a n m = ∑_j ⟨P_j|P_j⟩ legCoeff j m`.
Nothing in it is free: `ψ` is the unique solution of the Ward identity (`spinWardKet_unique`)
and the sector components are unique (`sector_unique`). -/
def HRWardBlockSpin (Δ : ℝ) (ℓ : ℕ) : Prop :=
  ∃ F : CasimirFormalBlock Δ ℓ, 0 < F.levelSum 0 ∧ ∀ n : ℕ, ∃ P : ℕ → W ℓ,
    (∀ j, IsSpinSector n j (P j)) ∧
      spinWardKet Δ e3 n = ∑ j ∈ Finset.range (ℓ + n + 1), P j ∧
      ∀ m : ℤ, F.a n m = ∑ j ∈ Finset.range (ℓ + n + 1), qfS Δ n (P j) (P j) * legCoeff j m

/-- **Named Prop (P39-C4b, the conformal Casimir Ward identity, spin `ℓ` exchange).** At every
non-resonant point above the unitarity bound the pinned Hogervorst–Rychkov series of the
spin-`ℓ` Ward ket is a formal Casimir solution. Not proved here: its levels `0, 1` are proved
below (`hrWardBlockSpin_rows_zero_one`); level `2` at `ℓ = 2` is an exact sympy check
(`numerics/spin_level2.py`), not a Lean certificate. -/
def HRWardCompletenessSpin (ℓ : ℕ) : Prop :=
  ∀ Δ : ℝ, (ℓ : ℝ) + 1 < Δ → ¬ casimirResonant Δ ℓ → HRWardBlockSpin Δ ℓ

/-- **Bridge:** the pinned block gives #101's `VermaGramData` with the external state equal to
the three-point Ward overlaps (`ext = wardExtSpin`), not a free field. -/
theorem exists_vermaGramData_of_spinWardBlock {Δ : ℝ} (hΔ : (ℓ : ℝ) + 1 < Δ)
    (h : HRWardBlockSpin Δ ℓ) :
    ∃ D : VermaGramData Δ ℓ, ∀ n, D.ext n = wardExtSpin Δ e3 n := by
  obtain ⟨F, hF0, hP⟩ := h
  choose P hPs hPsum hrow using hP
  have hz : ∀ n j, ∃ z ∈ Dsub (ℓ := ℓ) n, vecL n z = P n j :=
    fun n j => exists_vecL (hPs n j).1.1 (hPs n j).1.2
  choose z hzD hzP using hz
  refine ⟨⟨F, hF0, fun n j => spinSecDim (P n j), fun n j => spinSecBasis (P n j) (z n j),
    fun n j => spinSecBasis_reduced (hzD n j), fun n j => spinSecBasis_indep (hzP n j),
    wardExtSpin Δ e3, ?_⟩, fun n => rfl⟩
  intro n m
  rw [hrow n m]
  refine Finset.sum_congr rfl fun j hj => ?_
  change _ = hrB Δ (tensorS ℓ) (spinSecBasis (P n j) (z n j))
    (fun q => qfS Δ n (st (List.ofFn q.1) q.2) (spinWardKet Δ e3 n)) * _
  rw [hrB_spinSecBasis hΔ (hzD n j) (hzP n j)
    (by rw [hPsum n]; exact bt_sector_sum _ (hPs n) hj)]

/-- The pinned Prop gives #101's completeness Prop for every spin `ℓ ≥ 1`. -/
theorem hrVermaCompleteness_of_wardSpin {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hW : HRWardCompletenessSpin ℓ) :
    HRVermaCompleteness ℓ := by
  rintro Δ (⟨h0, -⟩ | ⟨-, -, hΔ⟩) hres
  · omega
  · have hΔ' : (ℓ : ℝ) + 1 < Δ :=
      lt_of_le_of_ne hΔ fun h => hres (h ▸ casimirResonant_succ hℓ)
    obtain ⟨D, -⟩ := exists_vermaGramData_of_spinWardBlock hΔ' (hW Δ hΔ' hres)
    exact ⟨D⟩

/-- With #107's spinning Verma unitarity, the pinned Prop gives
`RadialGegenbauerPositivity ℓ` for every spin `ℓ ≥ 1`. -/
theorem radialGegenbauerPositivity_of_wardSpin {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hW : HRWardCompletenessSpin ℓ) : RadialGegenbauerPositivity ℓ :=
  radialGegenbauerPositivity_of_verma (hrVermaCompleteness_of_wardSpin hℓ hW) fun Δ hu hres => by
    rcases hu with ⟨h0, -⟩ | ⟨-, -, hΔ⟩
    · omega
    · exact vermaGramPositive_of_nonresonant hℓ hΔ hres

end Pin

/-! ## F. Levels `0` and `1` of the named Prop -/

section LowLevels

/-- Swapping two slots of `a` (`k ≠ k'`). -/
theorem update_swap {k k' : Fin ℓ} (h : k ≠ k') (a : Fin ℓ → Fin 3) :
    update (update a k (a k')) k' (a k) = a ∘ Equiv.swap k k' := by
  funext i
  by_cases h1 : i = k'
  · subst h1; simp
  · by_cases h2 : i = k
    · subst h2; simp [update_of_ne h]
    · simp [update_of_ne h1, update_of_ne h2, Equiv.swap_apply_of_ne_of_ne h2 h1]

/-- **The total Casimir on a symmetric traceless tensor of rank `ℓ`:**
`∑_{α,β} S_{αβ}² = -2 ℓ (ℓ + 1)` (spin `ℓ`). -/
theorem sum_sAct_sAct {R : Type*} [CommRing R] {u : (Fin ℓ → Fin 3) → R} (hu : SymTr u)
    (a : Fin ℓ → Fin 3) :
    ∑ α : Fin 3, ∑ β : Fin 3, sAct α β (sAct α β u) a =
      -(2 * ((ℓ : R) * ((ℓ : R) + 1))) * u a := by
  have step : ∀ α β : Fin 3, sAct α β (sAct α β u) a = ∑ k : Fin ℓ,
      ((if a k = α then sAct α β u (update a k β) else 0) -
        (if a k = β then sAct α β u (update a k α) else 0)) := fun α β => rfl
  simp only [step]
  rw [Finset.sum_congr rfl fun α _ => Finset.sum_comm, Finset.sum_comm]
  have hk : ∀ k : Fin ℓ, ∑ α : Fin 3, ∑ β : Fin 3,
      ((if a k = α then sAct α β u (update a k β) else 0) -
        (if a k = β then sAct α β u (update a k α) else 0)) =
      ∑ k' : Fin ℓ, (-(2 * u a) - if k = k' then 2 * u a else 0) := by
    intro k
    conv_lhs => simp only [Finset.sum_sub_distrib]
    conv_lhs => arg 1; rw [Finset.sum_comm]
    conv_lhs => simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    conv_lhs => simp only [sAct]
    conv_lhs => arg 1; rw [Finset.sum_comm]
    conv_lhs => arg 2; rw [Finset.sum_comm]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k' _ => ?_
    by_cases hkk : k = k'
    · subst hkk
      simp [update_idem, Finset.sum_sub_distrib, Finset.sum_ite_eq']
      ring
    · have hne : k' ≠ k := Ne.symm hkk
      have htr := hu.2 k k' hkk a
      have hsw : u (update (update a k (a k')) k' (a k)) = u a := by
        rw [update_swap hkk, hu.1]
      simp only [update_of_ne hne, Finset.sum_sub_distrib, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true, hkk, ite_false, hsw]
      by_cases hak : a k' = a k
      · simp only [hak, ite_true, htr]
        ring
      · simp only [hak, ite_false, Finset.sum_const_zero]
        ring
  rw [Finset.sum_congr rfl fun k _ => hk k]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, nsmul_eq_mul]
  ring

/-- `ψ₀` (indeed every constant symmetric traceless tensor) is pure spin `ℓ`. -/
theorem casW_const {c : (Fin ℓ → Fin 3) → ℝ} (hc : SymTr c) :
    casW (fun b => C (c b) : W ℓ) = (-(2 * ((ℓ : ℝ) * ((ℓ : ℝ) + 1)))) • fun b => C (c b) := by
  funext a
  simp only [casW, LinearMap.sum_apply, LinearMap.comp_apply, mW_const, Finset.sum_apply,
    Pi.smul_apply, smul_eq_C_mul]
  rw [← map_mul, ← sum_sAct_sAct hc]
  simp only [map_sum]

theorem isSpinSector_ward0 (x : Fin 3 → ℝ) : IsSpinSector 0 ℓ (ward0 (ℓ := ℓ) x) :=
  ⟨ward0_mem x, casW_const (symTr_tens (lap_zh ℓ x))⟩

/-- `P` with only the spin-`ℓ` entry `ψ₀`. -/
def ward0Sec (x : Fin 3 → ℝ) (j : ℕ) : W ℓ := if j = ℓ then ward0 x else 0

/-- **Levels `0` and `1` of `HRWardBlockSpin`, proved:** at level `0` the Ward ket is pure
spin `ℓ` and at level `1` it vanishes, so these rows of the named Prop exist, and every sector
decomposition the Prop provides agrees with them: `a 0 m = ⟨ψ₀|ψ₀⟩ legCoeff ℓ m`,
`a 1 m = 0`. -/
theorem hrWardBlockSpin_rows_zero_one {Δ : ℝ} (hΔ : (ℓ : ℝ) + 1 < Δ) :
    ((∀ j, IsSpinSector 0 j (ward0Sec (ℓ := ℓ) e3 j)) ∧
      spinWardKet Δ e3 0 = ∑ j ∈ Finset.range (ℓ + 0 + 1), ward0Sec (ℓ := ℓ) e3 j) ∧
    (∀ P : ℕ → W ℓ, (∀ j, IsSpinSector 0 j (P j)) →
      spinWardKet Δ e3 0 = ∑ j ∈ Finset.range (ℓ + 0 + 1), P j →
      ∀ m : ℤ, ∑ j ∈ Finset.range (ℓ + 0 + 1), qfS Δ 0 (P j) (P j) * legCoeff j m =
        qfS Δ 0 (ward0 (ℓ := ℓ) e3) (ward0 e3) * legCoeff ℓ m) ∧
    (∀ P : ℕ → W ℓ, (∀ j, IsSpinSector 1 j (P j)) →
      spinWardKet Δ e3 1 = ∑ j ∈ Finset.range (ℓ + 1 + 1), P j →
      ∀ m : ℤ, ∑ j ∈ Finset.range (ℓ + 1 + 1), qfS Δ 1 (P j) (P j) * legCoeff j m = 0) := by
  obtain ⟨-, h0, -, -⟩ := isSpinWardKet_spinWardKet (ℓ := ℓ) hΔ e3
  have hS : ∀ j, IsSpinSector 0 j (ward0Sec (ℓ := ℓ) e3 j) := by
    intro j
    by_cases hj : j = ℓ
    · subst hj; simpa [ward0Sec] using isSpinSector_ward0 e3
    · simp only [ward0Sec, hj, ite_false]
      exact ⟨zero_mem _, by simp⟩
  have hsum : spinWardKet Δ e3 0 = ∑ j ∈ Finset.range (ℓ + 0 + 1), ward0Sec (ℓ := ℓ) e3 j := by
    rw [h0, Finset.sum_eq_single ℓ (fun j _ hj => by simp [ward0Sec, hj])
      (fun h => absurd (Finset.mem_range.mpr (by omega)) h)]
    simp [ward0Sec]
  refine ⟨⟨hS, hsum⟩, fun P hP hPs m => ?_, fun P hP hPs m => ?_⟩
  · have hu := sector_unique hΔ hP hS (hPs.symm.trans hsum)
    rw [Finset.sum_eq_single ℓ]
    · rw [hu ℓ (Finset.mem_range.mpr (by omega))]; simp [ward0Sec]
    · intro j hj hne
      rw [hu j hj]; simp [ward0Sec, hne, qfS]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  · have h1 : spinWardKet (ℓ := ℓ) Δ e3 1 = 0 := by
      simpa using spinWardKet_odd (ℓ := ℓ) hΔ e3 0
    have hZ : ∀ j, IsSpinSector 1 j (0 : W ℓ) := fun j => ⟨zero_mem _, by simp⟩
    have hu := sector_unique hΔ hP hZ (hPs.symm.trans (by rw [h1]; simp))
    exact Finset.sum_eq_zero fun j hj => by rw [hu j hj]; simp [qfS]

end LowLevels


/-- **Headline (`Δ_ε < 73/50`, `ν < 50/77`)** with every Hogervorst–Rychkov input pinned to the
three-point Ward identity: the scalar input is #113's theorem `hrWardCompleteness0`, unitarity
is #107's, and what remains is the Casimir recursion `CasimirFormalB2Exact` (`ℓ ≥ 6`) and the
pinned spinning Ward Prop `HRWardCompletenessSpin ℓ` (`ℓ ≥ 2`, P39-C4b). -/
theorem bootstrap3d_ising_lambda7_ward_gap_and_nu_bound_spin_ward
    (hP : ∀ ℓ : ℕ, 6 ≤ ℓ → Even ℓ → CasimirFormalB2Exact ℓ)
    (hW : ∀ ℓ : ℕ, 2 ≤ ℓ → HRWardCompletenessSpin ℓ)
    (S : Unitary3DCrossingSolution7RP ising3dDeltaSigma) :
    ∃ i : S.ι, S.spin i = 0 ∧ S.dim i < (73 : ℝ) / 50 ∧
      1 / (3 - S.dim i) < (50 : ℝ) / 77 :=
  VermaPoly.bootstrap3d_ising_lambda7_ward_gap_and_nu_bound_spinning_inputs hP
    (fun ℓ hℓ => hrVermaCompleteness_of_wardSpin (by omega) (hW ℓ hℓ))
    (fun _ _ h2 _ hΔ hres => vermaGramPositive_of_nonresonant (by omega) hΔ hres) S


end VermaSpin

end

end Bootstrap3D
end Criticality
end Ising
end StatMech
