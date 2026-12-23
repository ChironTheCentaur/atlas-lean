/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.MidRangeOrbit
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.OrbitSum

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 100000

/-!
# Equivariant coordinates for the class B symmetries

The class B frames `f_{i,a}` of Jaswal's certificates are not moved into each other by the
symmetries of the roots. This file uses other frames, the *equivariant* ones: for each root `u_i`
take the first symmetry `g_i` of `W(F₄)` with `g_i e₁ = u_i` and put `w_{i,0} = u_i` and
`w_{i,a+1} = g_i e_{a+2}`. The 96 coordinates `Yq x c = ⟪e_i, w_{i,a}⟫` (with `c = 4i + a`) are
`n_i` for `a = 0` (`Yq_root`) and fixed rational combinations of the `τ_{i,b}` otherwise
(`Yq_eq`).

A symmetry `s` moves these coordinates by a signed permutation `σ` of `Fin 96`:
`Yq (s.act x) = σ.act (Yq x)` (`Yq_act`). The hypotheses of `Yq_act` are integer identities that
`decide` checks; they are checked here for two symmetries `gen1`, `gen2` that generate `W(F₄)`
(`Yq_gen1`, `Yq_gen2`). With `SPerm.act_comp`, every product of generators then acts on `Yq` by the
product of their signed permutations, and closure of a list of signed permutations under the two
generators gives the left permutations that `OrbitSum.sum_orbit` needs
(`SPerm.leftPerm_of_table`).
-/

open scoped RealInnerProductSpace
open Finset

namespace D4Packing.Capture.Files

open OrbitSum

/-- Twice the coordinates of the equivariant frames: `wI i 0` is the root `u_i` and `wI i (a+1)`
is the frame vector `f_{i,a} = g_i e_{a+2}`, for the first symmetry `g_i` with `g_i e_1 = u_i`. -/
def wI : Fin 24 → Fin 4 → Fin 4 → ℤ := ![
    ![![2, 0, 0, 0], ![0, 2, 0, 0], ![0, 0, 2, 0], ![0, 0, 0, 2]],
    ![![-2, 0, 0, 0], ![0, 2, 0, 0], ![0, 0, 2, 0], ![0, 0, 0, 2]],
    ![![0, 2, 0, 0], ![2, 0, 0, 0], ![0, 0, 2, 0], ![0, 0, 0, 2]],
    ![![0, -2, 0, 0], ![2, 0, 0, 0], ![0, 0, 2, 0], ![0, 0, 0, 2]],
    ![![0, 0, 2, 0], ![2, 0, 0, 0], ![0, 2, 0, 0], ![0, 0, 0, 2]],
    ![![0, 0, -2, 0], ![2, 0, 0, 0], ![0, 2, 0, 0], ![0, 0, 0, 2]],
    ![![0, 0, 0, 2], ![2, 0, 0, 0], ![0, 2, 0, 0], ![0, 0, 2, 0]],
    ![![0, 0, 0, -2], ![2, 0, 0, 0], ![0, 2, 0, 0], ![0, 0, 2, 0]],
    ![![1, 1, 1, 1], ![1, 1, -1, -1], ![1, -1, 1, -1], ![1, -1, -1, 1]],
    ![![1, 1, 1, -1], ![1, 1, -1, 1], ![1, -1, 1, 1], ![1, -1, -1, -1]],
    ![![1, 1, -1, 1], ![1, 1, 1, -1], ![1, -1, 1, 1], ![1, -1, -1, -1]],
    ![![1, 1, -1, -1], ![1, 1, 1, 1], ![1, -1, 1, -1], ![1, -1, -1, 1]],
    ![![1, -1, 1, 1], ![1, 1, 1, -1], ![1, 1, -1, 1], ![1, -1, -1, -1]],
    ![![1, -1, 1, -1], ![1, 1, 1, 1], ![1, 1, -1, -1], ![1, -1, -1, 1]],
    ![![1, -1, -1, 1], ![1, 1, 1, 1], ![1, 1, -1, -1], ![1, -1, 1, -1]],
    ![![1, -1, -1, -1], ![1, 1, 1, -1], ![1, 1, -1, 1], ![1, -1, 1, 1]],
    ![![-1, 1, 1, 1], ![1, 1, 1, -1], ![1, 1, -1, 1], ![1, -1, 1, 1]],
    ![![-1, 1, 1, -1], ![1, 1, 1, 1], ![1, 1, -1, -1], ![1, -1, 1, -1]],
    ![![-1, 1, -1, 1], ![1, 1, 1, 1], ![1, 1, -1, -1], ![1, -1, -1, 1]],
    ![![-1, 1, -1, -1], ![1, 1, 1, -1], ![1, 1, -1, 1], ![1, -1, -1, -1]],
    ![![-1, -1, 1, 1], ![1, 1, 1, 1], ![1, -1, 1, -1], ![1, -1, -1, 1]],
    ![![-1, -1, 1, -1], ![1, 1, 1, -1], ![1, -1, 1, 1], ![1, -1, -1, -1]],
    ![![-1, -1, -1, 1], ![1, 1, -1, 1], ![1, -1, 1, 1], ![1, -1, -1, -1]],
    ![![-1, -1, -1, -1], ![1, 1, -1, -1], ![1, -1, 1, -1], ![1, -1, -1, 1]]]

/-- The permutation of the roots of the generator `gen1` (element 1125 in `group.py`). -/
def perm1 : Equiv.Perm (Fin 24) where
  toFun := ![23, 8, 14, 17, 18, 13, 20, 11, 22, 5, 3, 15, 1, 19, 21, 7, 6, 10, 12, 0, 16, 2, 4, 9]
  invFun := ![19, 12, 21, 10, 22, 9, 16, 15, 1, 23, 17, 7, 18, 5, 2, 11, 20, 3, 4, 13, 6, 14, 8, 0]
  left_inv := by decide
  right_inv := by decide

/-- The generator `gen1` of `W(F₄)`. -/
def gen1 : XBSym where
  M := ![![-1, 1, -1, -1], ![-1, -1, 1, -1], ![-1, -1, -1, 1], ![-1, 1, 1, 1]]
  perm := perm1
  orth := by decide
  root := by decide

/-- The signed permutation of the 96 equivariant coordinates by `gen1`. -/
def sig1 : OrbitSum.SPerm 96 :=
  OrbitSum.SPerm.ofCode 96 7
    (0xe9c8d1e2c4bb7afdc0a183847af9fbc830a1c04e95324b766d5856a5528af56b5466c59309f3674c +
      0x2891a074edcb8346cc986cddab4244c8901c3c68ca54e8d05cbd6ac142c4882c5ca94952e4c83c7c <<< 320 +
      0x2081804 <<< 640)
    0x666666eeee666666eeeeeeee

/-- The permutation of the roots of the generator `gen2` (element 154 in `group.py`). -/
def perm2 : Equiv.Perm (Fin 24) where
  toFun := ![3, 2, 1, 0, 5, 4, 6, 7, 22, 23, 20, 21, 14, 15, 12, 13, 18, 19, 16, 17, 10, 11, 8, 9]
  invFun := ![3, 2, 1, 0, 5, 4, 6, 7, 22, 23, 20, 21, 14, 15, 12, 13, 18, 19, 16, 17, 10, 11, 8, 9]
  left_inv := by decide
  right_inv := by decide

/-- The generator `gen2` of `W(F₄)`. -/
def gen2 : XBSym where
  M := ![![0, -2, 0, 0], ![-2, 0, 0, 0], ![0, 0, -2, 0], ![0, 0, 0, 2]]
  perm := perm2
  orth := by decide
  root := by decide

/-- The signed permutation of the 96 equivariant coordinates by `gen2`. -/
def sig2 : OrbitSum.SPerm 96 :=
  OrbitSum.SPerm.ofCode 96 7
    (0xad4a54e8d0bd7eedcb56ecd83e74f1c3664d1826449102e54b1406080800e1828416284881e3868c +
      0x48d0a05cbd6ac54ad4a88f1a2c4870a0c09f3a6cc972a4c86ed9ab466c98b07ef9ebc76e9cb8ad5e <<< 320 +
      0x4c9d2a44 <<< 640)
    0x2222666666662222ee666666

theorem wI_zero : ∀ i : Fin 24, ∀ k : Fin 4, wI i 0 k = ckI i k := by decide

theorem wI_orth : ∀ i : Fin 24, ∀ a b : Fin 4,
    ∑ k, wI i a k * wI i b k = if a = b then 4 else 0 := by decide

/-- The equivariant frame vector `w_{i,a}`. -/
noncomputable def WE (i : Fin 24) (a : Fin 4) : E4 := WithLp.toLp 2 (fun k => (wI i a k : ℝ) / 2)

lemma WE_zero (i : Fin 24) : WE i 0 = U i := by
  ext k
  simp only [WE, U, PiLp.toLp_apply, wI_zero]

/-- The root of a coordinate `c = 4i + a`. -/
def ri (c : Fin 96) : Fin 24 := ⟨c / 4, by omega⟩

/-- The frame index of a coordinate `c = 4i + a`. -/
def ci (c : Fin 96) : Fin 4 := ⟨c % 4, by omega⟩

/-- The 96 equivariant coordinates `Yq x (4i + a) = ⟪e_i, w_{i,a}⟫`. -/
noncomputable def Yq (x : XB) (c : Fin 96) : ℝ := ⟪eB x (ri c), WE (ri c) (ci c)⟫

/-- The change of frame: `⟪e_i, w⟫ = n_i ⟪u_i, w⟫ + Σ_b τ_{i,b} ⟪f_{i,b}, w⟫`. -/
lemma inner_eB_left (x : XB) (i : Fin 24) (w : E4) :
    ⟪eB x i, w⟫ = x.n i * ⟪U i, w⟫ + ∑ b, x.τ i b * ⟪FB i b, w⟫ := by
  rw [eB, inner_add_left, inner_smul_left, sum_inner]
  simp only [inner_smul_left, RCLike.conj_to_real]

lemma inner_WE (v : E4) (i : Fin 24) (a : Fin 4) :
    ⟪v, WE i a⟫ = ∑ k, v k * ((wI i a k : ℝ) / 2) := by
  rw [inner_eq]
  rfl

/-- The coefficient `⟪u_i, w_{i,a}⟫` of `n_i` in `Yq`, in integer form. -/
def oU (c : Fin 96) : ℤ := ∑ k, ckI (ri c) k * wI (ri c) (ci c) k

/-- The coefficient `⟪f_{i,b}, w_{i,a}⟫` of `τ_{i,b}` in `Yq`, in integer form. -/
def oF (c : Fin 96) (b : Fin 3) : ℤ := ∑ k, frIB (ri c) b k * wI (ri c) (ci c) k

/-- The equivariant coordinates in terms of Jaswal's: `Yq = (oU · n + Σ_b oF_b τ_b) / 4`. -/
theorem Yq_eq (x : XB) (c : Fin 96) :
    Yq x c = x.n (ri c) * ((oU c : ℝ) / 4) + ∑ b, x.τ (ri c) b * ((oF c b : ℝ) / 4) := by
  rw [Yq, inner_eB_left, inner_WE]
  unfold oU oF
  congr 1
  · congr 1
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [U, PiLp.toLp_apply]
    ring
  · refine Finset.sum_congr rfl fun b _ => ?_
    rw [inner_WE]
    congr 1
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [FB, PiLp.toLp_apply]
    ring

theorem oU_eq : ∀ c : Fin 96, oU c = if ci c = 0 then 4 else 0 := by decide

theorem oF_zero : ∀ c : Fin 96, ∀ b : Fin 3, ci c = 0 → oF c b = 0 := by decide

/-- The coordinates `4i` are the normal coordinates `n_i`. -/
theorem Yq_root (x : XB) (c : Fin 96) (hc : ci c = 0) : Yq x c = x.n (ri c) := by
  rw [Yq_eq, oU_eq]
  simp [hc, oF_zero c _ hc]

namespace XBSym

variable (s : XBSym)

lemma g_WE (i : Fin 24) (a : Fin 4) (k : Fin 4) :
    s.g (WE i a) k = ((∑ m, s.M k m * wI i a m : ℤ) : ℝ) / 4 := by
  rw [g_apply]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [WE, PiLp.toLp_apply]
  ring

/-- The frame check: if `g w_{p c} = ±w_c` for a signed permutation `σ = (p, ε)` of the
coordinates, and `π` sends the root of `p c` to the root of `c`, then `s` moves the equivariant
coordinates by `σ`. Both hypotheses are integer identities. -/
theorem Yq_act (σ : SPerm 96) (hr : ∀ c, s.perm (ri (σ.p c)) = ri c)
    (hf : ∀ c k, ∑ m, s.M k m * wI (ri (σ.p c)) (ci (σ.p c)) m =
      (if σ.neg c then -2 else 2) * wI (ri c) (ci c) k)
    (x : XB) : Yq (s.act x) = σ.act (Yq x) := by
  funext c
  have hi : s.perm.symm (ri c) = ri (σ.p c) := by rw [← hr c, Equiv.symm_apply_apply]
  have hw : WE (ri c) (ci c) =
      (if σ.neg c then (-1 : ℝ) else 1) • s.g (WE (ri (σ.p c)) (ci (σ.p c))) := by
    ext k
    rw [PiLp.smul_apply, g_WE, hf c k, smul_eq_mul]
    simp only [WE, PiLp.toLp_apply]
    split_ifs <;> push_cast <;> ring
  rw [Yq, eB_act, hi, hw, inner_smul_right, inner_g, SPerm.act]
  change _ = if σ.neg c then -Yq x (σ.p c) else Yq x (σ.p c)
  split_ifs <;> simp [Yq]

/-! ### Products of symmetries -/

/-- The root `e_m` (twice it is `ckI (col m)`). -/
def col (m : Fin 4) : Fin 24 := ⟨2 * m, by omega⟩

theorem ckI_col : ∀ k m : Fin 4, ckI (col m) k = if k = m then 2 else 0 := by decide

/-- The columns of `M` are the images of the roots `e_m`. -/
lemma M_col (p m : Fin 4) : s.M p m = ckI (s.perm (col m)) p := by
  have h := s.root (col m) p
  simp only [ckI_col, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  omega

/-- `2 M_{st} = M_s M_t`, for the matrix `M_{st}` of the images of the roots `e_m`. -/
lemma two_mul_col (t : XBSym) (k m : Fin 4) :
    2 * ckI (s.perm (t.perm (col m))) k = ∑ a, s.M k a * t.M a m := by
  rw [← s.root]
  simp only [← t.M_col]

lemma mul_orth (t : XBSym) (p q : Fin 4) :
    ∑ k, ckI (s.perm (t.perm (col p))) k * ckI (s.perm (t.perm (col q))) k =
      if p = q then 4 else 0 := by
  have h4 : 4 * ∑ k, ckI (s.perm (t.perm (col p))) k * ckI (s.perm (t.perm (col q))) k =
      ∑ a, ∑ b, t.M a p * t.M b q * ∑ k, s.M k a * s.M k b := by
    have : ∀ k, 4 * (ckI (s.perm (t.perm (col p))) k * ckI (s.perm (t.perm (col q))) k) =
        ∑ a, ∑ b, t.M a p * t.M b q * (s.M k a * s.M k b) := by
      intro k
      have : 4 * (ckI (s.perm (t.perm (col p))) k * ckI (s.perm (t.perm (col q))) k) =
          (∑ a, s.M k a * t.M a p) * (∑ b, s.M k b * t.M b q) := by
        rw [← s.two_mul_col t k p, ← s.two_mul_col t k q]; ring
      rw [this, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [Finset.mul_sum, Finset.sum_congr rfl fun k _ => this k, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => (Finset.mul_sum _ _ _).symm
  simp only [s.orth, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h4
  rw [← Finset.sum_mul, t.orth] at h4
  split_ifs at h4 ⊢ <;> omega

lemma mul_root (t : XBSym) (i : Fin 24) (k : Fin 4) :
    ∑ m, ckI (s.perm (t.perm (col m))) k * ckI i m = 2 * ckI (s.perm (t.perm i)) k := by
  have h : 2 * ∑ m, ckI (s.perm (t.perm (col m))) k * ckI i m =
      2 * (2 * ckI (s.perm (t.perm i)) k) := by
    calc 2 * ∑ m, ckI (s.perm (t.perm (col m))) k * ckI i m
        = ∑ m, (2 * ckI (s.perm (t.perm (col m))) k) * ckI i m := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => by ring
      _ = ∑ m, (∑ a, s.M k a * t.M a m) * ckI i m := by simp only [s.two_mul_col t]
      _ = ∑ a, s.M k a * ∑ m, t.M a m * ckI i m := by
          simp only [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun m _ => by ring
      _ = ∑ a, s.M k a * (2 * ckI (t.perm i) a) := by simp only [t.root]
      _ = 2 * ∑ a, s.M k a * ckI (t.perm i) a := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
      _ = 2 * (2 * ckI (s.perm (t.perm i)) k) := by rw [s.root]
  omega

end XBSym

/-- The product `s t` of two symmetries: `g_{st} = g_s ∘ g_t` and `π_{st} = π_s ∘ π_t`. -/
def XBSym.mul (s t : XBSym) : XBSym where
  M k m := ckI (s.perm (t.perm (col m))) k
  perm := t.perm.trans s.perm
  orth := s.mul_orth t
  root := s.mul_root t

namespace XBSym

variable (s : XBSym)

lemma g_mul (t : XBSym) (v : E4) : (s.mul t).g v = s.g (t.g v) := by
  ext k
  have e : ∀ m, ((ckI (s.perm (t.perm (col m))) k : ℤ) : ℝ) * 2 =
      ∑ a, (s.M k a : ℝ) * t.M a m := by
    intro m
    have h' := congrArg (fun z : ℤ => (z : ℝ)) (s.two_mul_col t k m)
    push_cast at h'
    linarith
  rw [g_apply, g_apply]
  simp only [g_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  change ((ckI (s.perm (t.perm (col m))) k : ℤ) : ℝ) / 2 * v m = _
  have h : ∑ a, (s.M k a : ℝ) / 2 * ((t.M a m : ℝ) / 2 * v m) =
      (∑ a, (s.M k a : ℝ) * t.M a m) * (v m / 4) := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ => by ring
  rw [h, ← e m]
  ring

lemma mul_perm_symm (t : XBSym) (i : Fin 24) :
    (s.mul t).perm.symm i = t.perm.symm (s.perm.symm i) :=
  Equiv.symm_trans_apply _ _ _

/-- The product acts as the composite: `(s t)·x = s·(t·x)`. -/
lemma act_mul (t : XBSym) (x : XB) : (s.mul t).act x = s.act (t.act x) := by
  unfold act
  congr 1
  funext i
  rw [g_mul, mul_perm_symm, eB_xOf]

/-- A product moves the equivariant coordinates by the product of the signed permutations. -/
theorem Yq_mul (t : XBSym) (σ τ : SPerm 96) (hs : ∀ x, Yq (s.act x) = σ.act (Yq x))
    (ht : ∀ x, Yq (t.act x) = τ.act (Yq x)) (x : XB) :
    Yq ((s.mul t).act x) = (σ.comp τ).act (Yq x) := by
  rw [act_mul, hs, ht, SPerm.act_comp]

end XBSym

theorem Yq_gen1 (x : XB) : Yq (gen1.act x) = sig1.act (Yq x) :=
  gen1.Yq_act sig1 (by decide) (by decide) x

theorem Yq_gen2 (x : XB) : Yq (gen2.act x) = sig2.act (Yq x) :=
  gen2.Yq_act sig2 (by decide) (by decide) x

end D4Packing.Capture.Files

namespace D4Packing.Capture.OrbitSum.SPerm

variable {n : ℕ}

/-- Closure of a list under left composition by `t`, from a table of indices. -/
theorem leftPerm_of_table (L : List (SPerm n)) (t : SPerm n) (hp : Function.Surjective t.p)
    (idx : Fin L.length → Fin L.length) (h : ∀ k, L.get (idx k) = t.comp (L.get k)) :
    LeftPerm (toFinset L) t.act := by
  refine leftPerm_of_closed L t hp fun σ hσ => ?_
  obtain ⟨k, rfl⟩ := List.get_of_mem hσ
  rw [← h k]
  exact List.get_mem _ _

end D4Packing.Capture.OrbitSum.SPerm
