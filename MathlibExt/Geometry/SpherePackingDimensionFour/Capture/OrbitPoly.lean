/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.OrbitCoords

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 100000

/-!
# Monomials in the equivariant coordinates

The orbit-sum check of the class B certificates works with monomials in the 96 equivariant
coordinates `Yq`. A monomial is a list of coordinates (`evalM m y = Π_{c ∈ m} y_c`); its value
does not depend on the order of the list (`evalM_perm`), and a signed permutation sends it to
the monomial of the permuted list, times the product of the signs (`evalM_act`). So whether a
witness `σ` routes a monomial `m` to the orbit representative `r` with sign `s` is the decidable
condition `m.map σ.p ~ r`, `s = signM σ m` (`evalM_route`), which is the hypothesis `hm` of
`OrbitSum.sum_orbit_fam`.

Jaswal's coordinates are linear forms in `Yq`: `n_i = Yq (4i)` (`n_eq_Yq`) and
`τ_{i,b} = Σ_a (oF_{4i+a+1,b} / 4) · Yq (4i+a+1)` (`tau_eq_Yq`), because the change of frame is
orthogonal. So every polynomial in `(n, τ)` is a polynomial in `Yq`. The data of the class B
check is written directly in `Yq`, with integer coefficients over `4`: the displacements
(`eB_eq_WE`), the forms `c_ij` (`capB_eq_Yq`), `t` and `M` (`tB_eq_Yq`, `MB_eq_Yq`), the variety
`V` (`onV_iff_Yq`) and the stationarity equations (`statB_iff_Yq`).
-/

open scoped RealInnerProductSpace
open Finset

namespace D4Packing.Capture.OrbitSum

variable {n : ℕ}

/-- The value `Π_{c ∈ m} y_c` of the monomial of a list of coordinates. -/
def evalM (m : List (Fin n)) (y : Fin n → ℝ) : ℝ := (m.map y).prod

lemma evalM_nil (y : Fin n → ℝ) : evalM [] y = 1 := rfl

lemma evalM_cons (c : Fin n) (m : List (Fin n)) (y : Fin n → ℝ) :
    evalM (c :: m) y = y c * evalM m y := by
  simp [evalM]

lemma evalM_append (m m' : List (Fin n)) (y : Fin n → ℝ) :
    evalM (m ++ m') y = evalM m y * evalM m' y := by
  simp [evalM, List.prod_append]

/-- The value of a monomial does not depend on the order of its list. -/
lemma evalM_perm {m m' : List (Fin n)} (h : m.Perm m') (y : Fin n → ℝ) :
    evalM m y = evalM m' y :=
  (h.map y).prod_eq

namespace SPerm

/-- The sign `±1` that `σ` puts on the monomial `m`: the product of the signs of its entries. -/
def signM (σ : SPerm n) (m : List (Fin n)) : ℝ :=
  (m.map fun c => if σ.neg c then (-1 : ℝ) else 1).prod

/-- A signed permutation sends the monomial `m` to the monomial of `m.map σ.p`, times its sign. -/
lemma evalM_act (σ : SPerm n) (m : List (Fin n)) (y : Fin n → ℝ) :
    evalM m (σ.act y) = σ.signM m * evalM (m.map σ.p) y := by
  induction m with
  | nil => simp [evalM, signM]
  | cons c m ih =>
    rw [evalM_cons, ih, List.map_cons, evalM_cons]
    simp only [signM, List.map_cons, List.prod_cons, act]
    split_ifs <;> ring

/-- **Routing.** If `m.map σ.p` is a reordering of `r`, then `m(σ·y) = signM σ m · r(y)`. -/
theorem evalM_route (σ : SPerm n) (m r : List (Fin n)) (h : (m.map σ.p).Perm r)
    (y : Fin n → ℝ) : evalM m (σ.act y) = σ.signM m * evalM r y := by
  rw [evalM_act, evalM_perm h]

end SPerm

end D4Packing.Capture.OrbitSum

namespace D4Packing.Capture.Files

open OrbitSum

/-- The coordinate `4i + a + 1` of `τ_eq_{i,a}`. -/
def cT (i : Fin 24) (a : Fin 3) : Fin 96 := ⟨4 * i + a + 1, by omega⟩

/-- The coordinate `4i` of `n_i`. -/
def cN (i : Fin 24) : Fin 96 := ⟨4 * i, by omega⟩

lemma ri_cT (i : Fin 24) (a : Fin 3) : ri (cT i a) = i := by
  ext; simp only [ri, cT]; omega

lemma ri_cN (i : Fin 24) : ri (cN i) = i := by
  ext; simp only [ri, cN]; omega

lemma ci_cN (i : Fin 24) : ci (cN i) = 0 := by
  ext; simp only [ci, cN]; omega

theorem ci_cT_ne : ∀ i : Fin 24, ∀ a : Fin 3, ci (cT i a) ≠ 0 := by decide

/-- The change of frame is orthogonal: `Σ_a oF_{4i+a+1,b} oF_{4i+a+1,b'} = 16 δ_{bb'}`. -/
theorem oF_orth : ∀ i : Fin 24, ∀ b b' : Fin 3,
    ∑ a, oF (cT i a) b * oF (cT i a) b' = if b = b' then 16 else 0 := by decide

/-- `n_i` is the coordinate `4i`. -/
theorem n_eq_Yq (x : XB) (i : Fin 24) : x.n i = Yq x (cN i) := by
  rw [Yq_root x _ (ci_cN i), ri_cN]

/-- `τ_{i,b}` as a linear form in the equivariant coordinates. -/
theorem tau_eq_Yq (x : XB) (i : Fin 24) (b : Fin 3) :
    x.τ i b = ∑ a, ((oF (cT i a) b : ℝ) / 4) * Yq x (cT i a) := by
  have hY : ∀ a, Yq x (cT i a) = ∑ b', x.τ i b' * ((oF (cT i a) b' : ℝ) / 4) := by
    intro a
    rw [Yq_eq, oU_eq, ite_eq_right_iff.2 (fun h => absurd h (ci_cT_ne i a)), ri_cT]
    simp
  simp only [hY, Finset.mul_sum]
  rw [Finset.sum_comm]
  have h : ∀ b', ∑ a, ((oF (cT i a) b : ℝ) / 4) * (x.τ i b' * ((oF (cT i a) b' : ℝ) / 4)) =
      x.τ i b' * (((∑ a, oF (cT i a) b * oF (cT i a) b' : ℤ) : ℝ) / 16) := by
    intro b'
    push_cast
    rw [Finset.sum_div, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  simp only [h, oF_orth]
  rw [Finset.sum_eq_single b]
  · simp
  · intro b' _ hb'
    simp [Ne.symm hb']
  · simp

/-! ### The displacements in the equivariant frames -/

/-- The coordinate `4i + a`. -/
def cI (i : Fin 24) (a : Fin 4) : Fin 96 := ⟨4 * i + a, by omega⟩

lemma ri_cI (i : Fin 24) (a : Fin 4) : ri (cI i a) = i := by
  ext; simp only [ri, cI]; omega

lemma ci_cI (i : Fin 24) (a : Fin 4) : ci (cI i a) = a := by
  ext; simp only [ci, cI]; omega

lemma Yq_cI (x : XB) (i : Fin 24) (a : Fin 4) : Yq x (cI i a) = ⟪eB x i, WE i a⟫ := by
  rw [Yq, ri_cI, ci_cI]

theorem wI_complete : ∀ i : Fin 24, ∀ k m : Fin 4,
    ∑ a, wI i a k * wI i a m = if k = m then 4 else 0 := by decide

lemma inner_WE_WE (i j : Fin 24) (a b : Fin 4) :
    ⟪WE i a, WE j b⟫ = ((∑ k, wI i a k * wI j b k : ℤ) : ℝ) / 4 := by
  rw [inner_WE]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [WE, PiLp.toLp_apply]
  ring

/-- Each equivariant frame is an orthonormal basis of `ℝ⁴`. -/
theorem completeWE (i : Fin 24) (v : E4) : v = ∑ a, ⟪v, WE i a⟫ • WE i a := by
  ext m
  simp only [WithLp.ofLp_sum, PiLp.smul_apply, smul_eq_mul, Finset.sum_apply, inner_WE]
  have h : ∀ k, v k * (∑ a, ((wI i a k : ℝ) / 2) * ((wI i a m : ℝ) / 2)) =
      if k = m then v m else 0 := by
    intro k
    have hc := wI_complete i k m
    have : (∑ a, ((wI i a k : ℝ) / 2) * ((wI i a m : ℝ) / 2)) =
        ((∑ a, wI i a k * wI i a m : ℤ) : ℝ) / 4 := by
      push_cast; rw [Finset.sum_div]; exact Finset.sum_congr rfl fun a _ => by ring
    rw [this, hc]
    split_ifs with hkm <;> simp [hkm]
  have h2 : v m = ∑ k, v k * (∑ a, ((wI i a k : ℝ) / 2) * ((wI i a m : ℝ) / 2)) := by
    rw [Finset.sum_congr rfl fun k _ => h k, Finset.sum_ite_eq']; simp
  rw [h2]
  simp only [WE, PiLp.toLp_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => by ring

/-- The displacement in the equivariant frame: `e_i = Σ_a Yq_{4i+a} w_{i,a}`. -/
theorem eB_eq_WE (x : XB) (i : Fin 24) : eB x i = ∑ a, Yq x (cI i a) • WE i a := by
  simp only [Yq_cI]
  exact completeWE i (eB x i)

/-- The inner product of two frame expansions. -/
lemma inner_expand (i j : Fin 24) (y z : Fin 4 → ℝ) :
    ⟪∑ a, y a • WE i a, ∑ b, z b • WE j b⟫ =
      ∑ a, ∑ b, ((∑ k, wI i a k * wI j b k : ℤ) : ℝ) / 4 * (y a * z b) := by
  simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
    inner_WE_WE]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- `u_i + e_i` in the equivariant frame: the coordinate `4i` is shifted by `1`. -/
lemma U_add_eB (x : XB) (i : Fin 24) :
    U i + eB x i = ∑ a, (Yq x (cI i a) + if a = 0 then 1 else 0) • WE i a := by
  rw [eB_eq_WE x i, ← WE_zero i]
  simp only [add_smul, Finset.sum_add_distrib, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  abel

/-- The forms `c_ij` as quadratics in the equivariant coordinates:
`c_ij = CAP − Σ_{a,b} ⟪w_{i,a}, w_{j,b}⟫ (Yq_{4i+a} + δ_{a0}) (Yq_{4j+b} + δ_{b0})`. -/
theorem capB_eq_Yq (x : XB) (i j : Fin 24) :
    capB x i j = CAP - ∑ a, ∑ b, ((∑ k, wI i a k * wI j b k : ℤ) : ℝ) / 4 *
      ((Yq x (cI i a) + if a = 0 then 1 else 0) * (Yq x (cI j b) + if b = 0 then 1 else 0)) := by
  unfold capB
  rw [U_add_eB, U_add_eB, inner_expand]

/-- `‖e_i‖² = Σ_a Yq_{4i+a}²`. -/
theorem norm_sq_eB_Yq (x : XB) (i : Fin 24) : ‖eB x i‖ ^ 2 = ∑ a, Yq x (cI i a) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  conv_lhs => rw [eB_eq_WE x i]
  simp only [inner_sum, sum_inner, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
    inner_WE_WE, wI_orth]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single a]
  · simp; ring
  · intro b _ hb; simp [hb]
  · simp

/-- `M = Σ_i Σ_a Yq_{4i+a}²`. -/
theorem MB_eq_Yq (x : XB) : MB x = ∑ i, ∑ a, Yq x (cI i a) ^ 2 := by
  unfold MB
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← norm_sq_eB, norm_sq_eB_Yq]

/-- `t = −2 Σ_i Yq_{4i}`. -/
theorem tB_eq_Yq (x : XB) : tB x = -2 * ∑ i, Yq x (cN i) := by
  unfold tB
  simp only [n_eq_Yq]

/-- The variety `V` in the equivariant coordinates. -/
theorem onV_iff_Yq (x : XB) :
    OnV x ↔ ∀ i, Yq x (cN i) ^ 2 + 2 * Yq x (cN i) + ∑ a, Yq x (cT i a) ^ 2 = 0 := by
  have h : ∀ i, ∑ a, x.τ i a ^ 2 = ∑ a, Yq x (cT i a) ^ 2 := by
    intro i
    have h1 := norm_sq_eB x i
    have h2 := norm_sq_eB_Yq x i
    rw [Fin.sum_univ_succ] at h2
    have e0 : cI i 0 = cN i := by ext; simp [cI, cN]
    have e1 : ∀ a : Fin 3, cI i a.succ = cT i a := by
      intro a; ext; simp only [cI, cT, Fin.val_succ]; omega
    simp only [e0, e1, ← n_eq_Yq] at h2
    linarith
  unfold OnV
  simp only [h, n_eq_Yq]

lemma inner_eB_Om (x : XB) (i : Fin 24) (k l : Fin 4) (hkl : k ≠ l) :
    ⟪eB x i, Om k l (U i)⟫ =
      ∑ a, ((wI i a k * ckI i l - wI i a l * ckI i k : ℤ) : ℝ) / 4 * Yq x (cI i a) := by
  rw [eB_eq_WE x i, sum_inner]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [real_inner_smul_left, inner_Om k l hkl]
  simp only [WE, U, PiLp.toLp_apply]
  push_cast
  ring

/-- The stationarity equations in the equivariant coordinates (six linear forms). -/
theorem statB_iff_Yq (x : XB) :
    StatB x ↔ ∀ k l : Fin 4, k < l →
      ∑ i, ∑ a, ((wI i a k * ckI i l - wI i a l * ckI i k : ℤ) : ℝ) / 4 * Yq x (cI i a) = 0 := by
  unfold StatB
  refine forall_congr' fun k => forall_congr' fun l => forall_congr' fun hkl => ?_
  rw [stat_inner x k l hkl.ne]
  simp only [inner_eB_Om x _ k l hkl.ne]

end D4Packing.Capture.Files
