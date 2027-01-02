/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.CaptureDataOrbit
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.MidRange
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.Perron

@[expose] public section

set_option autoImplicit false

/-!
# Class B certificates averaged over symmetries, with a 96-coordinate remainder

This file gives a second format for the certificates of the three class B rows of Proposition 5.3
(Section D.6). It proves that the format meets the contract `CapBOrbitSound` of
`CaptureDataOrbit`: each certificate in the new format gives data that passes Jaswal's own check
`CheckB`. Jaswal's format `CapBDataCheck` is not changed.

An orbit certificate (`OrbitBData`) has three parts.

* **Symmetries.** An `XBSym` is an integer matrix `M` with `M/2` orthogonal, and a permutation `π`
  of the roots with `(M/2) u_i = u_{π i}`. Both conditions are decidable. With `g = M/2`, the
  symmetry acts on the 96 class B coordinates by `e'_{π i} = g e_i` (`XBSym.act`). The action
  keeps the variety `V`, the stationarity equations, `t`, `M` and adjacency, and it moves the
  forms `c_ij` by `π` (`onV_act`, `statB_act`, `tB_act`, `MB_act`, `adj_perm_iff`, `capB_act`).
* **Orbit average.** Generator terms `S`, `grams`, `wts`, `prods` (as in `BData`) and a list of
  symmetries with weights `c_g ≥ 0`. The certificate sum is `𝓠(x) = Σ_g c_g 𝓠₀(g·x)` (`PhiOrb`).
  `OrbitBData.toBData` writes it as one `BData`, each form pulled back along `g`
  (`phiB_toBData`). The weights `1/|G|` of the Reynolds average are `reynolds G`.
* **Remainder in 96 coordinates.** A symmetric rational matrix `R` on the monomials `1`, `x_c`,
  `x_c x_d` of the 96 coordinates `x = (n, τ)` (`Mon96`), with `ν − 𝓠 = mᵗRm` at each stationary
  point of `V`, and a positive vector `d̂` with the row-sum test `Σ_b |R_ab| d̂_b ≤ β_{deg a} d̂_a`.
  The squares of the monomials of degree `j` add up to exactly `M^j` (`sum_beta96`), so
  `perron_bound` gives `mᵗRm ≥ −(β₀ + β₁M + β₂M²)` (`perron96`).

`CheckBOrbit` collects the conditions. `checkB_of_orbit` derives each field of `CheckB` from
them, `capB_orbit_sound` proves `CapBOrbitSound CapBOrbitDataCheck`, and `prop_capture_of_orbit`
gives Proposition 5.3 from the class A data and the orbit certificates.

## Scope

This file contains no certificate data: `CapBOrbitDataCheck` is a hypothesis of
`prop_capture_of_orbit`. Track BB5b2-R7 is to instantiate it on the three intervals B1–B3,
`[49/100, 1521/2500]`, `[1521/2500, 289/400]` and `[289/400, 3/4]`, from its exact remainders and
Perron certificates.
-/

open scoped RealInnerProductSpace
open Finset

namespace D4Packing.Capture.Files

/-! ### The class B frames are orthonormal -/

/-- The class B frame vectors are orthogonal, of squared length `4` in integer coordinates. -/
theorem frIB_orth : ∀ r : Fin 24, ∀ a b : Fin 3,
    ∑ k, frIB r a k * frIB r b k = if a = b then 4 else 0 := by decide

/-- The class B frame vectors are orthogonal to their root, in integer coordinates. -/
theorem frIB_ckI : ∀ r : Fin 24, ∀ a : Fin 3, ∑ k, frIB r a k * ckI r k = 0 := by decide

lemma FB_inner (r : Fin 24) (a b : Fin 3) : ⟪FB r a, FB r b⟫ = if a = b then 1 else 0 := by
  have h : ⟪FB r a, FB r b⟫ = ((∑ k, frIB r a k * frIB r b k : ℤ) : ℝ) / 4 := by
    rw [inner_eq]; simp only [FB, PiLp.toLp_apply]; push_cast; rw [Finset.sum_div]
    apply Finset.sum_congr rfl; intro k _; ring
  rw [h, frIB_orth]
  split_ifs <;> norm_num

lemma FB_inner_U (r : Fin 24) (a : Fin 3) : ⟪FB r a, U r⟫ = 0 := by
  have h : ⟪FB r a, U r⟫ = ((∑ k, frIB r a k * ckI r k : ℤ) : ℝ) / 4 := by
    rw [inner_eq]; simp only [FB, U, PiLp.toLp_apply]; push_cast; rw [Finset.sum_div]
    apply Finset.sum_congr rfl; intro k _; ring
  rw [h, frIB_ckI]
  norm_num

lemma inner_eB_U (x : XB) (i : Fin 24) : ⟪eB x i, U i⟫ = x.n i := by
  simp only [eB, inner_add_left, real_inner_smul_left, sum_inner, U_inner_self, FB_inner_U,
    mul_zero, Finset.sum_const_zero, add_zero, mul_one]

lemma inner_eB_FB (x : XB) (i : Fin 24) (a : Fin 3) : ⟪eB x i, FB i a⟫ = x.τ i a := by
  have hU : ⟪U i, FB i a⟫ = 0 := by rw [real_inner_comm]; exact FB_inner_U i a
  simp only [eB, inner_add_left, real_inner_smul_left, sum_inner, hU, FB_inner, mul_zero,
    zero_add, mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The coordinates of the displacements `eB x` are `x`. -/
lemma xOf_eB (x : XB) : xOf (eB x) = x := by
  cases x with
  | mk n τ =>
    simp only [xOf, XB.mk.injEq]
    exact ⟨funext fun i => inner_eB_U _ i, funext fun i => funext fun a => inner_eB_FB _ i a⟩

lemma norm_sq_eB (x : XB) (i : Fin 24) : ‖eB x i‖ ^ 2 = x.n i ^ 2 + ∑ a, x.τ i a ^ 2 := by
  have h := norm_sq_xOf (e := eB x) i
  rwa [xOf_eB] at h

/-! ### Adjacency and the mean form -/

lemma adj_iff_inner (i j : Fin 24) : Adj i j ↔ ⟪U i, U j⟫ = 1 / 2 := by
  rw [U_inner]
  constructor
  · intro h
    rw [show (∑ k, ckI i k * ckI j k) = 2 from h]
    norm_num
  · intro h
    have h2 : ((∑ k, ckI i k * ckI j k : ℤ) : ℝ) = 2 := by linarith
    change ∑ k, ckI i k * ckI j k = 2
    exact_mod_cast h2

lemma adj_symm {i j : Fin 24} (h : Adj i j) : Adj j i :=
  (Finset.sum_congr rfl fun k _ => mul_comm (ckI j k) (ckI i k)).trans h

lemma not_adj_self (i : Fin 24) : ¬ Adj i i := by
  unfold Adj
  rw [norm_int]
  decide

lemma capB_symm (x : XB) (i j : Fin 24) : capB x i j = capB x j i := by
  unfold capB
  rw [real_inner_comm]

/-- The sum over adjacent pairs `i < j` is half the sum over adjacent ordered pairs. -/
lemma sum_adj_lt (f : Fin 24 → Fin 24 → ℝ) (hf : ∀ i j, f i j = f j i) :
    ∑ i, ∑ j, (if Adj i j then f i j else 0) =
      2 * ∑ i, ∑ j, (if i < j ∧ Adj i j then f i j else 0) := by
  have hpt : ∀ i j, (if Adj i j then f i j else 0) =
      (if i < j ∧ Adj i j then f i j else 0) + (if j < i ∧ Adj j i then f j i else 0) := by
    intro i j
    by_cases h : Adj i j
    · have hne : i ≠ j := by
        rintro rfl
        exact not_adj_self i h
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · rw [ite_eq_left h, ite_eq_left ⟨hlt, h⟩, ite_eq_right (fun h' => lt_asymm hlt h'.1),
          add_zero]
      · rw [ite_eq_left h, ite_eq_right (fun h' => lt_asymm hlt h'.1),
          ite_eq_left ⟨hlt, adj_symm h⟩, zero_add]
        exact hf i j
    · rw [ite_eq_right h, ite_eq_right (fun h' => h h'.2),
        ite_eq_right (fun h' => h (adj_symm h'.2)), add_zero]
  have hs : ∑ i, ∑ j, (if j < i ∧ Adj j i then f j i else 0) =
      ∑ i, ∑ j, (if i < j ∧ Adj i j then f i j else 0) := Finset.sum_comm
  simp only [hpt, Finset.sum_add_distrib, hs]
  ring

/-! ### Stationarity in coordinates -/

/-- `⟨v, Ω_kl w⟩ = v_k w_l − v_l w_k` for `k ≠ l`. -/
lemma inner_Om (k l : Fin 4) (hkl : k ≠ l) (v w : E4) :
    ⟪v, Om k l w⟫ = v k * w l - v l * w k := by
  rw [inner_eq]
  simp only [Om, PiLp.toLp_apply, Fin.sum_univ_four]
  fin_cases k <;> fin_cases l <;> simp at hkl ⊢ <;> ring

lemma stat_inner (x : XB) (k l : Fin 4) (hkl : k ≠ l) :
    ∑ i, ∑ a, x.τ i a * ⟪FB i a, Om k l (U i)⟫ = ∑ i, ⟪eB x i, Om k l (U i)⟫ := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eB, inner_add_left, real_inner_smul_left, inner_Om_self k l hkl, mul_zero, zero_add,
    sum_inner]
  exact Finset.sum_congr rfl fun a _ => (real_inner_smul_left _ _ _).symm

/-- At a stationary point, `Σ_i (e_i)_p (u_i)_q − (e_i)_q (u_i)_p = 0` for all `p`, `q`. -/
lemma stat_coord {x : XB} (h : StatB x) (p q : Fin 4) :
    ∑ i, ((eB x i) p * (U i) q - (eB x i) q * (U i) p) = 0 := by
  rcases lt_trichotomy p q with hpq | rfl | hpq
  · have h1 := h p q hpq
    rw [stat_inner x p q hpq.ne] at h1
    rw [← h1]
    exact Finset.sum_congr rfl fun i _ => (inner_Om p q hpq.ne _ _).symm
  · simp
  · have h1 := h q p hpq
    rw [stat_inner x q p hpq.ne] at h1
    have e : ∑ i, ((eB x i) p * (U i) q - (eB x i) q * (U i) p) =
        -∑ i, ⟪eB x i, Om q p (U i)⟫ := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [inner_Om q p hpq.ne]; ring
    rw [e, h1, neg_zero]

/-! ### Symmetries of the class B coordinates -/

/-- A symmetry of the class B coordinates: an integer matrix `M` with `M/2` orthogonal, and a
permutation `π` of the roots with `(M/2) u_i = u_{π i}`. -/
structure XBSym where
  /-- Twice the matrix of the orthogonal map `g = M/2`. -/
  M : Fin 4 → Fin 4 → ℤ
  /-- The permutation `π` of the roots. -/
  perm : Equiv.Perm (Fin 24)
  /-- `(M/2)ᵗ(M/2) = 1`, in integer coordinates. -/
  orth : ∀ p q : Fin 4, ∑ k, M k p * M k q = if p = q then 4 else 0
  /-- `(M/2) u_i = u_{π i}`, in integer coordinates. -/
  root : ∀ i : Fin 24, ∀ k : Fin 4, ∑ m, M k m * ckI i m = 2 * ckI (perm i) k

namespace XBSym

variable (s : XBSym)

/-- The orthogonal map `g = M/2` of `ℝ⁴`. -/
noncomputable def g (v : E4) : E4 := WithLp.toLp 2 (fun k => ∑ m, ((s.M k m : ℝ) / 2) * v m)

lemma g_apply (v : E4) (k : Fin 4) : s.g v k = ∑ m, ((s.M k m : ℝ) / 2) * v m := rfl

lemma g_add (v w : E4) : s.g (v + w) = s.g v + s.g w := by
  ext k
  simp only [g_apply, PiLp.add_apply, mul_add, Finset.sum_add_distrib]

lemma orth_real (p q : Fin 4) :
    ∑ k, ((s.M k p : ℝ) / 2) * ((s.M k q : ℝ) / 2) = if p = q then 1 else 0 := by
  have h : ((∑ k, s.M k p * s.M k q : ℤ) : ℝ) = ((if p = q then 4 else 0 : ℤ) : ℝ) := by
    rw [s.orth]
  have e : ∑ k, ((s.M k p : ℝ) / 2) * ((s.M k q : ℝ) / 2) =
      ((∑ k, s.M k p * s.M k q : ℤ) : ℝ) / 4 := by
    push_cast
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [e, h]
  split_ifs <;> norm_num

/-- `g` keeps inner products. -/
lemma inner_g (v w : E4) : ⟪s.g v, s.g w⟫ = ⟪v, w⟫ := by
  have h1 : ⟪s.g v, s.g w⟫ =
      ∑ k, ∑ m, ∑ n, ((s.M k m : ℝ) / 2) * ((s.M k n : ℝ) / 2) * (v m * w n) := by
    rw [inner_eq]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [g_apply, g_apply, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => by ring
  have h2 : ∑ k, ∑ m, ∑ n, ((s.M k m : ℝ) / 2) * ((s.M k n : ℝ) / 2) * (v m * w n) =
      ∑ m, ∑ n, (∑ k, ((s.M k m : ℝ) / 2) * ((s.M k n : ℝ) / 2)) * (v m * w n) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun n _ => (Finset.sum_mul _ _ _).symm
  rw [h1, h2, inner_eq]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [s.orth_real, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

lemma norm_g (v : E4) : ‖s.g v‖ ^ 2 = ‖v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, s.inner_g]

lemma g_U (i : Fin 24) : s.g (U i) = U (s.perm i) := by
  ext k
  have h : ((∑ m, s.M k m * ckI i m : ℤ) : ℝ) = ((2 * ckI (s.perm i) k : ℤ) : ℝ) := by
    rw [s.root]
  push_cast at h
  rw [g_apply]
  simp only [U, PiLp.toLp_apply]
  have e : ∑ m, (s.M k m : ℝ) / 2 * ((ckI i m : ℝ) / 2) = (∑ m, (s.M k m : ℝ) * ckI i m) / 4 := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun m _ => by ring
  rw [e, h]
  ring

lemma g_U_symm (i : Fin 24) : s.g (U (s.perm.symm i)) = U i := by
  rw [g_U, Equiv.apply_symm_apply]

/-- Adjacency is kept by `π`. -/
lemma adj_perm_iff (i j : Fin 24) : Adj (s.perm i) (s.perm j) ↔ Adj i j := by
  rw [adj_iff_inner, adj_iff_inner, ← s.g_U, ← s.g_U, s.inner_g]

lemma adj_symm_iff (i j : Fin 24) : Adj (s.perm.symm i) (s.perm.symm j) ↔ Adj i j := by
  rw [← s.adj_perm_iff, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- The action on the class B coordinates: the point with displacements `e'_{π i} = g e_i`. -/
noncomputable def act (x : XB) : XB := xOf (fun i => s.g (eB x (s.perm.symm i)))

lemma eB_act (x : XB) (i : Fin 24) : eB (s.act x) i = s.g (eB x (s.perm.symm i)) :=
  eB_xOf (e := fun i => s.g (eB x (s.perm.symm i))) i

lemma n_act (x : XB) (i : Fin 24) : (s.act x).n i = x.n (s.perm.symm i) := by
  change ⟪s.g (eB x (s.perm.symm i)), U i⟫ = _
  rw [← s.g_U_symm i, s.inner_g, inner_eB_U]

lemma tauSq_act (x : XB) (i : Fin 24) :
    ∑ a, (s.act x).τ i a ^ 2 = ∑ a, x.τ (s.perm.symm i) a ^ 2 := by
  have h1 := norm_sq_xOf (e := fun i => s.g (eB x (s.perm.symm i))) i
  have h2 := norm_sq_eB x (s.perm.symm i)
  have h3 := s.norm_g (eB x (s.perm.symm i))
  change ‖s.g (eB x (s.perm.symm i))‖ ^ 2 = (s.act x).n i ^ 2 + ∑ a, (s.act x).τ i a ^ 2 at h1
  rw [s.n_act] at h1
  linarith

lemma tB_act (x : XB) : tB (s.act x) = tB x := by
  unfold tB
  simp only [s.n_act]
  rw [Equiv.sum_comp s.perm.symm x.n]

lemma MB_act (x : XB) : MB (s.act x) = MB x := by
  unfold MB
  simp only [s.n_act, s.tauSq_act]
  exact Equiv.sum_comp s.perm.symm (fun j => x.n j ^ 2 + ∑ a, x.τ j a ^ 2)

lemma onV_act {x : XB} (h : OnV x) : OnV (s.act x) := by
  intro i
  rw [s.n_act, s.tauSq_act]
  exact h (s.perm.symm i)

lemma inner_g_Om (k l : Fin 4) (hkl : k ≠ l) (v w : E4) :
    ⟪s.g v, Om k l (s.g w)⟫ =
      ∑ p, ∑ q, (s.M k p : ℝ) / 2 * ((s.M l q : ℝ) / 2) * (v p * w q - v q * w p) := by
  rw [inner_Om k l hkl]
  simp only [g_apply, Fin.sum_univ_four]
  ring

/-- The stationarity equations are kept by the action. -/
lemma statB_act {x : XB} (h : StatB x) : StatB (s.act x) := by
  intro k l hkl
  rw [stat_inner _ k l hkl.ne]
  have e1 : ∑ i, ⟪eB (s.act x) i, Om k l (U i)⟫ =
      ∑ j, ⟪s.g (eB x j), Om k l (s.g (U j))⟫ := by
    rw [← Equiv.sum_comp s.perm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [s.eB_act, Equiv.symm_apply_apply, s.g_U]
  rw [e1]
  simp only [s.inner_g_Om k l hkl.ne]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun q _ => ?_
  rw [← Finset.mul_sum, stat_coord h p q, mul_zero]

/-- The forms `c_ij` move by `π`. -/
lemma capB_act (x : XB) (i j : Fin 24) :
    capB (s.act x) i j = capB x (s.perm.symm i) (s.perm.symm j) := by
  unfold capB
  rw [s.eB_act, s.eB_act, ← s.g_U_symm i, ← s.g_U_symm j, ← s.g_add, ← s.g_add, s.inner_g]

lemma cbar_act (x : XB) :
    ∑ i, ∑ j, (if i < j ∧ Adj i j then capB (s.act x) i j else 0) =
      ∑ i, ∑ j, (if i < j ∧ Adj i j then capB x i j else 0) := by
  have h1 := sum_adj_lt (capB (s.act x)) (capB_symm _)
  have h2 := sum_adj_lt (capB x) (capB_symm _)
  have h3 : ∑ i, ∑ j, (if Adj i j then capB (s.act x) i j else 0) =
      ∑ i, ∑ j, (if Adj i j then capB x i j else 0) := by
    rw [← Equiv.sum_comp s.perm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Equiv.sum_comp s.perm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [s.adj_perm_iff, s.capB_act, Equiv.symm_apply_apply]
  linarith

/-- A form pulled back along the symmetry: `c_ij ↦ c_{π⁻¹ i, π⁻¹ j}`. -/
def pullF : BForm → BForm
  | .a => .a
  | .b => .b
  | .cbar => .cbar
  | .cap i j => .cap (s.perm.symm i) (s.perm.symm j)

/-- The values of the forms at `g·x` are the values of the pulled-back forms at `x`. -/
lemma bval_act (T0 T1 : ℝ) (x : XB) (f : BForm) :
    bval T0 T1 (s.act x) f = bval T0 T1 x (s.pullF f) := by
  cases f with
  | a => simp only [bval, pullF, s.tB_act]
  | b => simp only [bval, pullF, s.tB_act]
  | cbar => simp only [bval, pullF, s.cbar_act]
  | cap i j => simp only [bval, pullF, s.capB_act]

lemma bok_pullF {f : BForm} (h : BOK f) : BOK (s.pullF f) := by
  cases f with
  | cap i j => exact (s.adj_symm_iff i j).2 h
  | _ => trivial

/-- A weight term `w · c_ij · c_kl` pulled back along the symmetry, times the orbit weight `c`. -/
def pullW (c : ℝ) (w : Fin 24 × Fin 24 × Fin 24 × Fin 24 × ℝ) :
    Fin 24 × Fin 24 × Fin 24 × Fin 24 × ℝ :=
  (s.perm.symm w.1, s.perm.symm w.2.1, s.perm.symm w.2.2.1, s.perm.symm w.2.2.2.1, c * w.2.2.2.2)

/-- The identity symmetry. -/
def one : XBSym where
  M k m := if k = m then 2 else 0
  perm := Equiv.refl _
  orth := by decide
  root := by decide

lemma g_one (v : E4) : one.g v = v := by
  ext k
  have h : ∀ m, (one.M k m : ℝ) / 2 = if k = m then 1 else 0 := by
    intro m
    change (((if k = m then 2 else 0 : ℤ)) : ℝ) / 2 = _
    split_ifs <;> norm_num
  rw [g_apply]
  simp only [h, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

lemma act_one (x : XB) : one.act x = x := by
  have h : (fun i => one.g (eB x (one.perm.symm i))) = eB x := funext fun i => g_one _
  rw [act, h, xOf_eB]

end XBSym

/-- The Reynolds weights `1/|G|` on a list `G` of symmetries. -/
noncomputable def reynolds (G : List XBSym) : List (XBSym × ℝ) :=
  G.map fun s => (s, 1 / G.length)

lemma reynolds_nn (G : List XBSym) : ∀ p ∈ reynolds G, 0 ≤ p.2 := by
  intro p hp
  obtain ⟨s, -, rfl⟩ := List.mem_map.1 hp
  exact div_nonneg zero_le_one (Nat.cast_nonneg _)

/-! ### The remainder in the 96 coordinates -/

/-- The 96 class B coordinates: the normal `n_i` and the tangential `τ_{i,a}`. -/
abbrev Co96 := Fin 24 ⊕ (Fin 24 × Fin 3)

/-- The value of a coordinate. -/
def x96 (x : XB) : Co96 → ℝ
  | .inl i => x.n i
  | .inr p => x.τ p.1 p.2

/-- The monomials of degree at most `2` in the 96 coordinates: `1`, `x_c`, and `x_c x_d` over
ordered pairs `(c, d)`. -/
abbrev Mon96 := Unit ⊕ Co96 ⊕ (Co96 × Co96)

/-- The value of a monomial. -/
def mon96 (x : XB) : Mon96 → ℝ
  | .inl _ => 1
  | .inr (.inl c) => x96 x c
  | .inr (.inr p) => x96 x p.1 * x96 x p.2

/-- The bound `β_{deg a}` for the monomial `a`. -/
def beta96 (β0 β1 β2 : ℚ) : Mon96 → ℚ
  | .inl _ => β0
  | .inr (.inl _) => β1
  | .inr (.inr _) => β2

/-- The remainder `mᵗRm` in the 96 coordinates. -/
noncomputable def r96 (R : Mon96 → Mon96 → ℚ) (x : XB) : ℝ :=
  ∑ a, ∑ b, (R a b : ℝ) * mon96 x a * mon96 x b

lemma sum_x96_sq (x : XB) : ∑ c, x96 x c ^ 2 = MB x := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [x96, MB, Finset.sum_add_distrib]

/-- The squares of the monomials of degree `j` add up to `M^j`, so the weighted sum is exactly
`β₀ + β₁M + β₂M²`. -/
lemma sum_beta96 (β0 β1 β2 : ℚ) (x : XB) :
    ∑ a, (beta96 β0 β1 β2 a : ℝ) * mon96 x a ^ 2 = (β0 : ℝ) + β1 * MB x + β2 * MB x ^ 2 := by
  have h1 := sum_x96_sq x
  have h2 : ∑ c, ∑ d, (x96 x c * x96 x d) ^ 2 = MB x ^ 2 := by
    rw [← h1, sq (∑ c, x96 x c ^ 2), Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [beta96, mon96, Fintype.sum_unique, one_pow, mul_one, ← Finset.mul_sum, h1, h2]
  ring

/-- The weighted row-sum bound in the 96 coordinates: `mᵗRm ≥ −(β₀ + β₁M + β₂M²)`. -/
theorem perron96 (R : Mon96 → Mon96 → ℚ) (hR : ∀ a b, R a b = R b a) (d : Mon96 → ℚ)
    (hd : ∀ a, 0 < d a) (β0 β1 β2 : ℚ)
    (hrow : ∀ a, ∑ b, |R a b| * d b ≤ beta96 β0 β1 β2 a * d a) (x : XB) :
    -((β0 : ℝ) + β1 * MB x + β2 * MB x ^ 2) ≤ r96 R x := by
  have h := perron_bound R hR d hd (beta96 β0 β1 β2) hrow (mon96 x)
  rw [sum_beta96] at h
  exact h

/-! ### Orbit certificates -/

/-- The data of an orbit certificate. -/
structure OrbitBData where
  /-- The symmetries `g` with their weights `c_g` (`reynolds G` for the Reynolds average). -/
  orb : List (XBSym × ℝ)
  /-- The sum of squares of the generator certificate. -/
  S : XB → ℝ
  /-- The Gram terms of the generator certificate. -/
  grams : List (BForm × (XB → ℝ))
  /-- The weight terms `w · c_ij · c_kl` of the generator certificate. -/
  wts : List (Fin 24 × Fin 24 × Fin 24 × Fin 24 × ℝ)
  /-- The products `z · f · g` of the generator certificate. -/
  prods : List (BForm × BForm × ℝ)
  /-- The constant `ν`. -/
  nu : ℝ
  /-- The symmetric matrix `R` of the remainder `mᵗRm`. -/
  R : Mon96 → Mon96 → ℚ
  /-- The positive vector `d̂` of the row-sum test. -/
  dhat : Mon96 → ℚ
  /-- The bound `β₀` of the row sums in degree `0`. -/
  β0 : ℚ
  /-- The bound `β₁` of the row sums in degree `1`. -/
  β1 : ℚ
  /-- The bound `β₂` of the row sums in degree `2`. -/
  β2 : ℚ

namespace OrbitBData

/-- The generator certificate `𝓠₀` as `BData`. -/
noncomputable def gen (OD : OrbitBData) : BData where
  S := OD.S
  grams := OD.grams
  wts := OD.wts
  prods := OD.prods
  nu := OD.nu
  β0 := OD.β0
  β1 := OD.β1
  β2 := OD.β2

/-- The orbit-averaged certificate as `BData`: each generator term at `g·x`, times `c_g`, written
as a term at `x` with its forms pulled back along `g`. -/
noncomputable def toBData (OD : OrbitBData) : BData where
  S x := (OD.orb.map fun p => p.2 * OD.S (p.1.act x)).sum
  grams := OD.orb.flatMap fun p =>
    OD.grams.map fun g => (p.1.pullF g.1, fun x => p.2 * g.2 (p.1.act x))
  wts := OD.orb.flatMap fun p => OD.wts.map (p.1.pullW p.2)
  prods := OD.orb.flatMap fun p =>
    OD.prods.map fun q => (p.1.pullF q.1, p.1.pullF q.2.1, p.2 * q.2.2)
  nu := OD.nu
  β0 := OD.β0
  β1 := OD.β1
  β2 := OD.β2

end OrbitBData

/-- The orbit sum `𝓠(x) = Σ_g c_g 𝓠₀(g·x)`. -/
noncomputable def PhiOrb (T0 T1 : ℝ) (OD : OrbitBData) (x : XB) : ℝ :=
  (OD.orb.map fun p => p.2 * PhiB T0 T1 OD.gen (p.1.act x)).sum

lemma orb_sum_flatMap {α β : Type*} (L : List α) (F : α → List β) (G : β → ℝ) :
    ((L.flatMap F).map G).sum = (L.map fun a => ((F a).map G).sum).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons]

lemma toBData_grams (T0 T1 : ℝ) (OD : OrbitBData) (x : XB) :
    (OD.toBData.grams.map fun g => bval T0 T1 x g.1 * g.2 x).sum =
      (OD.orb.map fun p => p.2 *
        (OD.grams.map fun g => bval T0 T1 (p.1.act x) g.1 * g.2 (p.1.act x)).sum).sum := by
  simp only [OrbitBData.toBData, orb_sum_flatMap, List.map_map]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  rw [← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun g _ => ?_
  simp only [Function.comp_apply, XBSym.bval_act]
  ring

lemma toBData_wts (OD : OrbitBData) (x : XB) :
    (OD.toBData.wts.map fun w =>
        w.2.2.2.2 * (capB x w.1 w.2.1 * capB x w.2.2.1 w.2.2.2.1)).sum =
      (OD.orb.map fun p => p.2 * (OD.wts.map fun w => w.2.2.2.2 *
        (capB (p.1.act x) w.1 w.2.1 * capB (p.1.act x) w.2.2.1 w.2.2.2.1)).sum).sum := by
  simp only [OrbitBData.toBData, orb_sum_flatMap, List.map_map]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  rw [← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun w _ => ?_
  simp only [Function.comp_apply, XBSym.pullW, XBSym.capB_act]
  ring

lemma toBData_prods (T0 T1 : ℝ) (OD : OrbitBData) (x : XB) :
    (OD.toBData.prods.map fun q => q.2.2 * (bval T0 T1 x q.1 * bval T0 T1 x q.2.1)).sum =
      (OD.orb.map fun p => p.2 * (OD.prods.map fun q =>
        q.2.2 * (bval T0 T1 (p.1.act x) q.1 * bval T0 T1 (p.1.act x) q.2.1)).sum).sum := by
  simp only [OrbitBData.toBData, orb_sum_flatMap, List.map_map]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  rw [← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun q _ => ?_
  simp only [Function.comp_apply, XBSym.bval_act]
  ring

/-- The Reynolds identity: the sum `𝓠` of `toBData` is the orbit sum `Σ_g c_g 𝓠₀(g·x)`. -/
theorem phiB_toBData (T0 T1 : ℝ) (OD : OrbitBData) (x : XB) :
    PhiB T0 T1 OD.toBData x = PhiOrb T0 T1 OD x := by
  have hS : OD.toBData.S x = (OD.orb.map fun p => p.2 * OD.S (p.1.act x)).sum := rfl
  rw [PhiB, hS, toBData_grams, toBData_wts, toBData_prods, PhiOrb]
  simp only [PhiB, OrbitBData.gen, mul_add, List.sum_map_add]

/-- With the single weight-`1` identity symmetry, the orbit sum is the generator sum. -/
lemma phiOrb_one (T0 T1 : ℝ) (OD : OrbitBData) (h : OD.orb = [(XBSym.one, 1)]) (x : XB) :
    PhiOrb T0 T1 OD x = PhiB T0 T1 OD.gen x := by
  simp only [PhiOrb, h, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    XBSym.act_one, one_mul, add_zero]

/-- The check of an orbit certificate on `[T₀, T₁]`. -/
structure CheckBOrbit (T0 T1 : ℝ) (OD : OrbitBData) : Prop where
  /-- The orbit weights are nonnegative. -/
  orb_nn : ∀ p ∈ OD.orb, 0 ≤ p.2
  /-- The sum of squares is nonnegative. -/
  S_nn : ∀ x, 0 ≤ OD.S x
  /-- The sums of squares in the Gram terms are nonnegative. -/
  grams_nn : ∀ g ∈ OD.grams, ∀ x, 0 ≤ g.2 x
  /-- The forms in the Gram terms satisfy their side conditions. -/
  grams_ok : ∀ g ∈ OD.grams, BOK g.1
  /-- The weights are nonnegative. -/
  wts_nn : ∀ w ∈ OD.wts, 0 ≤ w.2.2.2.2
  /-- The weight terms are on adjacent roots. -/
  wts_ok : ∀ w ∈ OD.wts, Adj w.1 w.2.1 ∧ Adj w.2.2.1 w.2.2.2.1
  /-- The multipliers of the products are nonnegative. -/
  prods_nn : ∀ p ∈ OD.prods, 0 ≤ p.2.2
  /-- The forms in the products satisfy their side conditions. -/
  prods_ok : ∀ p ∈ OD.prods, BOK p.1 ∧ BOK p.2.1
  /-- `R` is symmetric. -/
  R_symm : ∀ a b, OD.R a b = OD.R b a
  /-- `d̂` is positive. -/
  dhat_pos : ∀ a, 0 < OD.dhat a
  /-- `β₁ ≥ 0`. -/
  β1_nn : 0 ≤ OD.β1
  /-- `β₂ ≥ 0`. -/
  β2_nn : 0 ≤ OD.β2
  /-- The row-sum test `Σ_b |R_ab| d̂_b ≤ β_{deg a} d̂_a`. -/
  rows : ∀ a, ∑ b, |OD.R a b| * OD.dhat b ≤ beta96 OD.β0 OD.β1 OD.β2 a * OD.dhat a
  /-- The identity `ν − 𝓠 = mᵗRm` at each stationary point of `V`. -/
  rem : ∀ x, OnV x → StatB x → OD.nu - PhiOrb T0 T1 OD x = r96 OD.R x
  /-- The final inequality `ν + β₀ + β₁T₁ + β₂T₁² < 0`. -/
  empty : OD.nu + (OD.β0 : ℝ) + (OD.β1 : ℝ) * T1 + (OD.β2 : ℝ) * T1 ^ 2 < 0

/-- An orbit certificate that passes `CheckBOrbit` gives data that passes Jaswal's `CheckB`. -/
theorem checkB_of_orbit {T0 T1 : ℝ} {OD : OrbitBData} (h : CheckBOrbit T0 T1 OD) :
    ∃ D, CheckB T0 T1 D := by
  refine ⟨OD.toBData, ?_⟩
  exact {
    S_nn := fun x => List.sum_nonneg fun t ht => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ht
      exact mul_nonneg (h.orb_nn p hp) (h.S_nn _)
    grams_nn := by
      intro g hg x
      obtain ⟨p, hp, hg'⟩ := List.mem_flatMap.1 hg
      obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg'
      exact mul_nonneg (h.orb_nn p hp) (h.grams_nn g0 hg0 _)
    grams_ok := by
      intro g hg
      obtain ⟨p, hp, hg'⟩ := List.mem_flatMap.1 hg
      obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg'
      exact p.1.bok_pullF (h.grams_ok g0 hg0)
    wts_nn := by
      intro w hw
      obtain ⟨p, hp, hw'⟩ := List.mem_flatMap.1 hw
      obtain ⟨w0, hw0, rfl⟩ := List.mem_map.1 hw'
      exact mul_nonneg (h.orb_nn p hp) (h.wts_nn w0 hw0)
    wts_ok := by
      intro w hw
      obtain ⟨p, hp, hw'⟩ := List.mem_flatMap.1 hw
      obtain ⟨w0, hw0, rfl⟩ := List.mem_map.1 hw'
      exact ⟨(p.1.adj_symm_iff _ _).2 (h.wts_ok w0 hw0).1,
        (p.1.adj_symm_iff _ _).2 (h.wts_ok w0 hw0).2⟩
    prods_nn := by
      intro q hq
      obtain ⟨p, hp, hq'⟩ := List.mem_flatMap.1 hq
      obtain ⟨q0, hq0, rfl⟩ := List.mem_map.1 hq'
      exact mul_nonneg (h.orb_nn p hp) (h.prods_nn q0 hq0)
    prods_ok := by
      intro q hq
      obtain ⟨p, hp, hq'⟩ := List.mem_flatMap.1 hq
      obtain ⟨q0, hq0, rfl⟩ := List.mem_map.1 hq'
      exact ⟨p.1.bok_pullF (h.prods_ok q0 hq0).1, p.1.bok_pullF (h.prods_ok q0 hq0).2⟩
    β1_nn := Rat.cast_nonneg.mpr h.β1_nn
    β2_nn := Rat.cast_nonneg.mpr h.β2_nn
    main := by
      intro x hV hS
      have hr := h.rem x hV hS
      have hp := perron96 OD.R h.R_symm OD.dhat h.dhat_pos OD.β0 OD.β1 OD.β2 h.rows x
      change -((OD.β0 : ℝ) + OD.β1 * MB x + OD.β2 * MB x ^ 2) ≤ OD.nu - PhiB T0 T1 OD.toBData x
      rw [phiB_toBData]
      linarith
    empty := h.empty }

/-- The orbit certificates of the three class B rows, on `[49/100, 1521/2500]`,
`[1521/2500, 289/400]` and `[289/400, 3/4]` (the intervals of `CapBDataCheck`). -/
def CapBOrbitDataCheck : Prop :=
  (∃ OD, CheckBOrbit (49 / 100) (1521 / 2500) OD) ∧
  (∃ OD, CheckBOrbit (1521 / 2500) (289 / 400) OD) ∧
  (∃ OD, CheckBOrbit (289 / 400) (3 / 4) OD)

/-- The orbit certificates meet the contract of `CaptureDataOrbit`. -/
theorem capB_orbit_sound : CapBOrbitSound CapBOrbitDataCheck := by
  rintro ⟨⟨_, h1⟩, ⟨_, h2⟩, ⟨_, h3⟩⟩
  exact ⟨checkB_of_orbit h1, checkB_of_orbit h2, checkB_of_orbit h3⟩

/-- **Proposition 5.3**, from the class A data and the orbit certificates of the class B rows. -/
theorem prop_capture_of_orbit (hA : CapADataCheck) (hB : CapBOrbitDataCheck) : PropCapture :=
  prop_capture_of_data_or capB_orbit_sound hA (Or.inr hB)

end D4Packing.Capture.Files
