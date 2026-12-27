/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.Chi3R4Export

/-!
# χ⁽³⁾ Lemma T₂ glue: tensor coordinates in the f-basis, C₄ rotation

`Fb = [e₁ + i e₂, e₁ − i e₂, e₃]` with dual basis `Gb`; `Yc X` are the coordinates of a 4-tensor
(`X_ijkl = Σ Yc_abcd Fb_ai Fb_bj Fb_ck Fb_dl`, `X_eq`). `symT_eq_cols` writes the tensor symbol of a
configuration as `2 Σ_cols wcol · Y` over the 54 columns of a `(j,l)`-symmetric tensor; `frob_le` bounds
the Frobenius norm by `625 Σ |Y|²`; `fco_rot` and `avg_block` give the C₄ averaging that isolates a block.
-/

@[expose] public section

noncomputable section

open Complex

namespace MathlibExt.Analysis.Scattering.Chi3R4Coord

open MathlibExt.Analysis.Scattering.Chi3R4

/-- The f-basis `e₁ + i e₂, e₁ − i e₂, e₃` (rows). -/
def Fb : Fin 3 → Fin 3 → ℂ := ![![1, I, 0], ![1, -I, 0], ![0, 0, 1]]
/-- Its dual basis for the bilinear pairing. -/
def Gb : Fin 3 → Fin 3 → ℂ := ![![1/2, -I/2, 0], ![1/2, I/2, 0], ![0, 0, 1]]
/-- f-coordinates of a vector: `p · Fb_a` (bilinear). -/
def fco (p : Fin 3 → ℂ) (a : Fin 3) : ℂ := ∑ i, p i * Fb a i

theorem inv_fco (p : Fin 3 → ℂ) (i : Fin 3) : p i = ∑ a, fco p a * Gb a i := by
  fin_cases i <;> simp [fco, Fin.sum_univ_three, Fb, Gb] <;> ring_nf <;> simp [I_sq]

/-- Coordinates of a 4-tensor in the f-basis. -/
def Yc (X : CTens4) (a b c d : Fin 3) : ℂ :=
  ∑ i, ∑ j, ∑ k, ∑ l, X i j k l * Gb a i * Gb b j * Gb c k * Gb d l

set_option maxHeartbeats 4000000 in
/-- A quadrilinear form in f-coordinates. -/
theorem Q_eq (X : CTens4) (α β γ δ : Fin 3 → ℂ) :
    ∑ i, ∑ j, ∑ k, ∑ l, X i j k l * α i * β j * γ k * δ l =
    ∑ a, ∑ b, ∑ c, ∑ d, Yc X a b c d * fco α a * fco β b * fco γ c * fco δ d := by
  have hα := inv_fco α; have hβ := inv_fco β; have hγ := inv_fco γ; have hδ := inv_fco δ
  generalize fco α = fa at hα; generalize fco β = fb at hβ; generalize fco γ = fc at hγ
  generalize fco δ = fd at hδ
  simp only [hα, hβ, hγ, hδ, Yc, Finset.sum_mul, Finset.mul_sum]
  simp only [Fin.sum_univ_three]
  ring

lemma fco_single (i a : Fin 3) : fco (Pi.single i 1) a = Fb a i := by
  simp [fco, Pi.single_apply]
lemma X_eq (X : CTens4) (i j k l : Fin 3) :
    X i j k l = ∑ a, ∑ b, ∑ c, ∑ d, Yc X a b c d * Fb a i * Fb b j * Fb c k * Fb d l := by
  have h := Q_eq X (Pi.single i 1) (Pi.single j 1) (Pi.single k 1) (Pi.single l 1)
  simp only [fco_single] at h
  rw [← h]; simp [Pi.single_apply]
/-- `‖Fb_ai‖²`. -/
def nF (a i : Fin 3) : ℝ := ‖Fb a i‖ ^ 2
lemma sum_nF : ∑ a, ∑ i, nF a i = 5 := by
  simp [nF, Fin.sum_univ_three, Fb]; norm_num
lemma frob_le (X : CTens4) :
    ∑ i, ∑ j, ∑ k, ∑ l, ‖X i j k l‖ ^ 2 ≤ 625 * ∑ a, ∑ b, ∑ c, ∑ d, ‖Yc X a b c d‖ ^ 2 := by
  set S := ∑ a, ∑ b, ∑ c, ∑ d, ‖Yc X a b c d‖ ^ 2
  have hpt : ∀ i j k l, ‖X i j k l‖ ^ 2 ≤ S * ∑ a, ∑ b, ∑ c, ∑ d, nF a i * nF b j * nF c k * nF d l := by
    intro i j k l
    rw [X_eq X i j k l]
    -- flatten to one index
    let e := fun (t : Fin 3 × Fin 3 × Fin 3 × Fin 3) => Yc X t.1 t.2.1 t.2.2.1 t.2.2.2
    let g := fun (t : Fin 3 × Fin 3 × Fin 3 × Fin 3) => Fb t.1 i * Fb t.2.1 j * Fb t.2.2.1 k * Fb t.2.2.2 l
    have h1 : (∑ a, ∑ b, ∑ c, ∑ d, Yc X a b c d * Fb a i * Fb b j * Fb c k * Fb d l) = ∑ t, e t * g t := by
      simp only [Fintype.sum_prod_type, e, g]; simp only [mul_assoc]
    have h2 : S = ∑ t, ‖e t‖ ^ 2 := by simp only [S, Fintype.sum_prod_type, e]
    have h3 : (∑ a, ∑ b, ∑ c, ∑ d, nF a i * nF b j * nF c k * nF d l) = ∑ t, ‖g t‖ ^ 2 := by
      simp only [Fintype.sum_prod_type, g, nF, norm_mul, mul_pow]
    rw [h1, h2, h3]
    calc ‖∑ t, e t * g t‖ ^ 2 ≤ (∑ t, ‖e t‖ * ‖g t‖) ^ 2 := by
          gcongr; exact (norm_sum_le _ _).trans (by simp [norm_mul])
      _ ≤ (∑ t, ‖e t‖ ^ 2) * ∑ t, ‖g t‖ ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  calc ∑ i, ∑ j, ∑ k, ∑ l, ‖X i j k l‖ ^ 2
      ≤ ∑ i, ∑ j, ∑ k, ∑ l, S * ∑ a, ∑ b, ∑ c, ∑ d, nF a i * nF b j * nF c k * nF d l := by
        gcongr with i _ j _ k _ l _; exact hpt i j k l
    _ = S * 625 := by
        simp only [← Finset.mul_sum]; congr 1
        simp only [← Finset.sum_mul, ← Finset.mul_sum]
        have h5 : ∑ i, ∑ a, nF a i = 5 := by rw [Finset.sum_comm]; exact sum_nF
        rw [h5]; norm_num
    _ = 625 * S := by ring

/-- The 54 columns `(a, b, c, d)`, `b ≤ d`, in certificate order. -/
def cols54 : List (Fin 3 × Fin 3 × Fin 3 × Fin 3) := [
  (0, 0, 0, 0), (0, 0, 1, 0), (0, 0, 2, 0), (0, 0, 0, 1), (0, 0, 1, 1), (0, 0, 2, 1),
  (0, 0, 0, 2), (0, 0, 1, 2), (0, 0, 2, 2), (0, 1, 0, 1), (0, 1, 1, 1), (0, 1, 2, 1),
  (0, 1, 0, 2), (0, 1, 1, 2), (0, 1, 2, 2), (0, 2, 0, 2), (0, 2, 1, 2), (0, 2, 2, 2),
  (1, 0, 0, 0), (1, 0, 1, 0), (1, 0, 2, 0), (1, 0, 0, 1), (1, 0, 1, 1), (1, 0, 2, 1),
  (1, 0, 0, 2), (1, 0, 1, 2), (1, 0, 2, 2), (1, 1, 0, 1), (1, 1, 1, 1), (1, 1, 2, 1),
  (1, 1, 0, 2), (1, 1, 1, 2), (1, 1, 2, 2), (1, 2, 0, 2), (1, 2, 1, 2), (1, 2, 2, 2),
  (2, 0, 0, 0), (2, 0, 1, 0), (2, 0, 2, 0), (2, 0, 0, 1), (2, 0, 1, 1), (2, 0, 2, 1),
  (2, 0, 0, 2), (2, 0, 1, 2), (2, 0, 2, 2), (2, 1, 0, 1), (2, 1, 1, 1), (2, 1, 2, 1),
  (2, 1, 0, 2), (2, 1, 1, 2), (2, 1, 2, 2), (2, 2, 0, 2), (2, 2, 1, 2), (2, 2, 2, 2)]

/-- Certificate row entry of column `t = (a, b, c, d)` (slots b, d symmetric). -/
def wcol (fA fB fC fD : Fin 3 → ℂ) (t : Fin 3 × Fin 3 × Fin 3 × Fin 3) : ℂ :=
  fA t.1 * fC t.2.2.1 * (fB t.2.1 * fD t.2.2.2 + if t.2.1 = t.2.2.2 then 0 else fB t.2.2.2 * fD t.2.1)
set_option maxHeartbeats 2000000 in
theorem sum_sym54 (Y : CTens4) (hY : ∀ a b c d, Y a b c d = Y a d c b)
    (fA fB fC fD : Fin 3 → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, Y a b c d * fA a * (fB b * fD d + fD b * fB d) * fC c =
      2 * (cols54.map fun t => wcol fA fB fC fD t * Y t.1 t.2.1 t.2.2.1 t.2.2.2).sum := by
  have h10 : ∀ a c, Y a 1 c 0 = Y a 0 c 1 := fun a c => hY a 1 c 0
  have h20 : ∀ a c, Y a 2 c 0 = Y a 0 c 2 := fun a c => hY a 2 c 0
  have h21 : ∀ a c, Y a 2 c 1 = Y a 1 c 2 := fun a c => hY a 2 c 1
  simp only [Fin.sum_univ_three, cols54, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, wcol,
    h10, h20, h21, Fin.isValue]
  simp
  ring
/-- 90° rotation about e₃ (real). -/
def rot (p : Fin 3 → ℂ) : Fin 3 → ℂ := ![-p 1, p 0, p 2]
/-- Charges of the f-basis vectors under `rot` (mod 4). -/
def chN : Fin 3 → ℕ := ![1, 3, 0]
theorem fco_rot (p : Fin 3 → ℂ) (a : Fin 3) : fco (rot p) a = I ^ chN a * fco p a := by
  fin_cases a <;> simp [fco, rot, Fb, chN, Fin.sum_univ_three] <;> ring_nf <;> simp [I_sq] <;> ring_nf

/-- The tensor symbol in f-coordinates. -/
theorem symT_eq (X : CTens4) (pa pb pc p0 : Fin 3 → ℂ) :
    symT X pa pb pc p0 = ∑ a, ∑ b, ∑ c, ∑ d, Yc X a b c d * fco p0 a *
      (fco pa b * fco pc d + fco pc b * fco pa d) * fco (star pb) c := by
  have h1 := Q_eq X p0 pa (star pb) pc
  have h2 := Q_eq X p0 pc (star pb) pa
  have e : symT X pa pb pc p0 = ∑ i, ∑ j, ∑ k, ∑ l, X i j k l * p0 i * pa j * star pb k * pc l +
      ∑ i, ∑ j, ∑ k, ∑ l, X i j k l * p0 i * pc j * star pb k * pa l := by
    simp only [symT, ← Finset.sum_add_distrib, Pi.star_apply]; congr 1; ext i; congr 1; ext j
    congr 1; ext k; congr 1; ext l; ring
  rw [e, h1, h2, ← Finset.sum_add_distrib]; congr 1; ext a; rw [← Finset.sum_add_distrib]
  congr 1; ext b; rw [← Finset.sum_add_distrib]; congr 1; ext c; rw [← Finset.sum_add_distrib]
  congr 1; ext d; ring

theorem Yc_symm {X : CTens4} (hX : IsSymJL X) (a b c d : Fin 3) : Yc X a b c d = Yc X a d c b := by
  have h10 : ∀ i k, X i 1 k 0 = X i 0 k 1 := fun i k => hX i 1 k 0
  have h20 : ∀ i k, X i 2 k 0 = X i 0 k 2 := fun i k => hX i 2 k 0
  have h21 : ∀ i k, X i 2 k 1 = X i 1 k 2 := fun i k => hX i 2 k 1
  simp only [Yc, Fin.sum_univ_three, h10, h20, h21]
  ring

/-- The symbol of a configuration as twice its certificate row against the 54 coordinates. -/
theorem symT_eq_cols {X : CTens4} (hX : IsSymJL X) (pa pb pc p0 : Fin 3 → ℂ) :
    symT X pa pb pc p0 = 2 * (cols54.map fun t => wcol (fco p0) (fco pa) (fco (star pb)) (fco pc) t *
      Yc X t.1 t.2.1 t.2.2.1 t.2.2.2).sum := by
  rw [symT_eq, ← sum_sym54 (Yc X) (Yc_symm hX)]

/-- Charge of a column. -/
def chc (t : Fin 3 × Fin 3 × Fin 3 × Fin 3) : ℕ := chN t.1 + chN t.2.1 + chN t.2.2.1 + chN t.2.2.2

theorem fco_rot_iter (p : Fin 3 → ℂ) (a : Fin 3) (m : ℕ) :
    fco (rot^[m] p) a = I ^ (m * chN a) * fco p a := by
  induction m generalizing p with
  | zero => simp
  | succ m ih => rw [Function.iterate_succ_apply, ih, fco_rot]; ring

theorem wcol_rot_iter (pA pB pC pD : Fin 3 → ℂ) (m : ℕ) (t : Fin 3 × Fin 3 × Fin 3 × Fin 3) :
    wcol (fco (rot^[m] pA)) (fco (rot^[m] pB)) (fco (rot^[m] pC)) (fco (rot^[m] pD)) t =
      I ^ (m * chc t) * wcol (fco pA) (fco pB) (fco pC) (fco pD) t := by
  simp only [wcol, fco_rot_iter, chc]
  split_ifs <;> ring

theorem sum_I_pow (n : ℕ) : ∑ m ∈ Finset.range 4, (I ^ n) ^ m = if n % 4 = 0 then 4 else 0 := by
  have h : I ^ n = I ^ (n % 4) := by
    conv_lhs => rw [← Nat.div_add_mod n 4, pow_add, pow_mul, I_pow_four, one_pow, one_mul]
  rw [h]
  have : n % 4 < 4 := Nat.mod_lt _ (by norm_num)
  interval_cases (n % 4) <;> simp [Finset.sum_range_succ, pow_succ]

/-- The certificate row of a configuration against `Y`. -/
def rowL (fA fB fC fD : Fin 3 → ℂ) (Y : CTens4) : ℂ :=
  (cols54.map fun t => wcol fA fB fC fD t * Y t.1 t.2.1 t.2.2.1 t.2.2.2).sum

/-- The block part of the row: columns of charge `cl`. -/
def rowBlk (cl : ℕ) (fA fB fC fD : Fin 3 → ℂ) (Y : CTens4) : ℂ :=
  ((cols54.filter fun t => chc t % 4 = cl).map fun t => wcol fA fB fC fD t * Y t.1 t.2.1 t.2.2.1 t.2.2.2).sum

theorem list_sum_swap {α : Type*} (L : List α) (c : ℕ → ℂ) (f : ℕ → α → ℂ) :
    ∑ m ∈ Finset.range 4, c m * (L.map (f m)).sum = (L.map fun t => ∑ m ∈ Finset.range 4, c m * f m t).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib, ih]

theorem list_sum_filter {α : Type*} (L : List α) (p : α → Bool) (g : α → ℂ) :
    (L.map fun t => if p t then g t else 0).sum = ((L.filter p).map g).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons, List.filter_cons]
    by_cases h : p a
    · simp only [h, ite_true, List.map_cons, List.sum_cons, ih]
    · simp only [h, Bool.false_eq_true, ite_false, zero_add, ih]

/-- **C₄ averaging**: the weighted average of the rows of the four rotated configurations is the
block part of the row. -/
theorem avg_block (cl : ℕ) (hcl : cl < 4) (pA pB pC pD : Fin 3 → ℂ) (Y : CTens4) :
    (1 / 4 : ℂ) * ∑ m ∈ Finset.range 4, I ^ ((4 - cl) * m) *
      rowL (fco (rot^[m] pA)) (fco (rot^[m] pB)) (fco (rot^[m] pC)) (fco (rot^[m] pD)) Y =
    rowBlk cl (fco pA) (fco pB) (fco pC) (fco pD) Y := by
  simp only [rowL, wcol_rot_iter, rowBlk]
  rw [list_sum_swap, ← List.sum_map_mul_left, ← list_sum_filter]
  congr 1; apply List.map_congr_left; intro t _
  have e : ∀ m, I ^ ((4 - cl) * m) * (I ^ (m * chc t) * wcol (fco pA) (fco pB) (fco pC) (fco pD) t *
      Y t.1 t.2.1 t.2.2.1 t.2.2.2) = (I ^ (4 - cl + chc t)) ^ m *
      (wcol (fco pA) (fco pB) (fco pC) (fco pD) t * Y t.1 t.2.1 t.2.2.1 t.2.2.2) := by
    intro m; rw [← pow_mul, add_mul, pow_add, mul_comm m (chc t)]; ring
  simp only [e, ← Finset.sum_mul, sum_I_pow]
  have : (4 - cl + chc t) % 4 = 0 ↔ chc t % 4 = cl := by omega
  by_cases h : chc t % 4 = cl
  · simp [this.mpr h, h]
  · simp [show ¬ (4 - cl + chc t) % 4 = 0 from fun h' => h (this.mp h'), h]
end MathlibExt.Analysis.Scattering.Chi3R4Coord
