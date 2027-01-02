/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.W19.FastFEx

/-!
# Native-degree piece binding and Kronecker elevation for `FastFEx`

Allows a large polynomial expression `∑_q e_q` (such as a `26³`, `28³`, or `30³` chart) to be
certified by checking each piece `e_q` in its own declaration at its own native degree grid `cq`,
then elevating and summing the resulting small packed Bernstein nets into the target grid `c` via
one fast Kronecker evaluation (`elevSumOK`).

- `bindFExScaled`: binds a single `FEx` piece on its native `Cfg` at common real scale
  `2^shL / 2^shR`, avoiding degree padding and cross-piece bit-width inflation.
- `elevSumOK`: packs each piece net weighted by `C(dq, k)`, elevates to `c.deg` via `mul1p2`,
  sums across pieces at base `2^We`, extracts digits with `digsFast`, and verifies `c.decode x k`
  lies below the elevated sum scaled down by `2^extra`.
- `sound_FEx_elev_pieces`: concludes `0 ≤ ∑_q (e_q.toEx P i2).ev P z` on the unit cube wherever
  `0 ≤ Terms.ev G z`.
-/

@[expose] public section

set_option autoImplicit false

namespace D4Packing.CasePairs.T2a.W19.FastFExPieces

open Finset MvPolynomial PackedBernstein PackedBernstein.Hom
open D4Packing.CasePairs.T2a.FastHom D4Packing.CasePairs.T2a.W19.FastFEx

/-! ## Scaled native-shape piece binding -/

/-- Direct three-list scaled check with zero `Prod` pairs. -/
def checkDigsScaled (shL fm1 Dq cODq : ℕ) : List ℕ → List ℕ → List ℕ → Bool
  | d :: ds, xv :: xs, f :: fs =>
    Nat.ble (xv * Dq + (f <<< (shL + fm1))) (((f * d) <<< shL) + cODq) &&
      checkDigsScaled shL fm1 Dq cODq ds xs fs
  | _, _, _ => true

/-- Salted-leaf variant of `checkDigsScaled` decoding `(ds1 >>> 32)` at each leaf. -/
def checkDigsScaledS (shL fm1 Dq cODq : ℕ) : List ℕ → List ℕ → List ℕ → Bool
  | ds1 :: ds, xv :: xs, f :: fs =>
    Nat.ble (xv * Dq + (f <<< (shL + fm1))) (((f * (ds1 >>> 32)) <<< shL) + cODq) &&
      checkDigsScaledS shL fm1 Dq cODq ds xs fs
  | _, _, _ => true

private theorem checkDigsScaled_eq (shL fm1 Dq cODq : ℕ) : ∀ (ds xs fs : List ℕ),
    checkDigsScaled shL fm1 Dq cODq ds xs fs =
      (((ds.zip xs).zip fs).all fun p =>
        Nat.ble (p.1.2 * Dq + p.2 * 2 ^ (shL + fm1)) (p.2 * p.1.1 * 2 ^ shL + cODq))
  | d :: ds, xv :: xs, f :: fs => by
    simp only [checkDigsScaled, List.zip_cons_cons, List.all_cons, Nat.shiftLeft_eq,
      checkDigsScaled_eq shL fm1 Dq cODq ds xs fs]
  | [], _, _ => by simp [checkDigsScaled]
  | _ :: _, [], _ => by simp [checkDigsScaled]
  | _ :: _, _ :: _, [] => by simp [checkDigsScaled]

private theorem checkDigsScaledS_eq (shL fm1 Dq cODq : ℕ) : ∀ (ds xs fs : List ℕ),
    checkDigsScaledS shL fm1 Dq cODq ds xs fs =
      checkDigsScaled shL fm1 Dq cODq (ds.map (· >>> 32)) xs fs
  | ds1 :: ds, xv :: xs, f :: fs => by
    simp only [checkDigsScaledS, List.map_cons, checkDigsScaled,
      checkDigsScaledS_eq shL fm1 Dq cODq ds xs fs]
  | [], _, _ => by simp [checkDigsScaledS, checkDigsScaled]
  | _ :: _, [], _ => by simp [checkDigsScaledS, checkDigsScaled]
  | _ :: _, _ :: _, [] => by simp [checkDigsScaledS, checkDigsScaled]

/-- **Scaled native-shape binding for `FEx`.** Checks that every decoded field of `x` on `c`
is at most `(2^shL / 2^shR)` times the corresponding Bernstein coefficient of `e.toEx P i2`. -/
def bindFExScaled (c : Cfg) (P : List ℕ) (i2 : ℕ) (e : FEx) (ks : List ℕ)
    (F shL shR x : ℕ) : Bool :=
  bindNat (c.n0 - 1) fun d0 =>
  bindNat (c.n1 - 1) fun d1 =>
  bindNat (c.n2 - 1) fun d2 =>
  bindNat (F - 1) fun fm1 =>
  bindNat c.N fun N =>
  bindHV (evalFEx1 P i2 e) fun A =>
    decide (0 < F) && zle A.ks ks && Nat.ble A.d0 d0 && Nat.ble A.d1 d1 &&
      Nat.ble A.d2 d2 &&
      decide (lift1 P A ks d0 d1 d2 < ((p2 fm1 : ℕ) : ℤ)) &&
      (bindNat F fun s2 =>
       bindNat (F * c.n2) fun s1 =>
       bindNat (F * (c.n1 * c.n2)) fun s0 =>
       bindHV (evalFExS P i2 s0 s1 s2 e) fun R =>
       bindInt (liftS P s0 s1 s2 R ks d0 d1 d2) fun V =>
       bindNat (V + intShl (repFast N F : ℤ) fm1).toNat fun Q =>
       bindNat x fun x' =>
       bindNat (((kf P ks).toNat * (d0.factorial * d1.factorial * d2.factorial)) <<< shR) fun Dq =>
       bindNat (c.O * Dq) fun cODq =>
         checkDigsScaledS shL fm1 Dq cODq (digsFastSalted F 16 N Q) (digsFast c.W 16 N x')
           (fac3Fast d0 d1 d2))

private theorem bernsteinPolynomial_eval_nonneg {n k : ℕ} {s : ℝ} (hs : s ∈ Set.Icc 0 1) :
    0 ≤ (bernsteinPolynomial ℝ n k).eval s := by
  simp only [bernsteinPolynomial, Polynomial.eval_mul, Polynomial.eval_natCast,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_one]
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hs.1 _))
    (pow_nonneg (sub_nonneg.mpr hs.2) _)

/-- Soundness of `bindFExScaled`: the Bernstein polynomial decoded from `x` on `c` is bounded
above on `[0, 1]^3` by `(2^shL / 2^shR) * (e.toEx P i2).ev P z`. -/
theorem bindFExScaled_eval {c : Cfg} (hn : 0 < c.n0 ∧ 0 < c.n1 ∧ 0 < c.n2)
    {P : List ℕ} (hP : ∀ p ∈ P, 0 < p) {i2 : ℕ} {e : FEx} {ks : List ℕ}
    {F shL shR x : ℕ} (hb : bindFExScaled c P i2 e ks F shL shR x = true)
    (z : Fin 3 → ℝ) (hz : ∀ i, z i ∈ Set.Icc 0 1) :
    eval z (bernsteinExpansion c.deg fun k => (c.decode x k : ℝ)) ≤
      ((2 ^ shL : ℕ) : ℝ) / ((2 ^ shR : ℕ) : ℝ) * (e.toEx P i2).ev P z := by
  have hshl : ∀ (a b : ℕ), intShl (a : ℤ) b = ((2 ^ b : ℕ) : ℤ) * (a : ℤ) := fun a b => by
    rw [intShl_eq, mul_comm]
  simp only [bindFExScaled, bindNat_eq, bindHV_eq, bindInt_eq, evalFEx1_eq, evalFExS_eq,
    lift1_eq, liftS_eq, p2_eq, hshl, repFast_eq, checkDigsScaledS_eq, digsFastSalted_eq,
    digsFast_eq, checkDigsScaled_eq, fac3Fast_eq, Nat.shiftLeft_eq, Bool.and_eq_true,
    decide_eq_true_eq, Nat.ble_eq] at hb
  obtain ⟨⟨⟨⟨⟨⟨hF, hks⟩, hd0⟩, hd1⟩, hd2⟩, hA⟩, hall⟩ := hb
  obtain ⟨a1, a2, a3, a4⟩ := hp_abs_shape P (e.toEx P i2)
  rw [hv_hp] at hks hd0 hd1 hd2
  simp only [a1, a2, a3, a4] at hks hd0 hd1 hd2
  have hs : ShapeOK c P (e.toEx P i2) ks := ⟨zle_spec hks, hd0, hd1, hd2⟩
  obtain ⟨n0, n1, n2⟩ := hn
  rw [digs_eq, digs_eq] at hall
  set d0 := c.n0 - 1
  set d1 := c.n1 - 1
  set d2 := c.n2 - 1
  set fTot : ℕ := d0.factorial * d1.factorial * d2.factorial
  have hfTot_pos : 0 < fTot :=
    Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) (Nat.factorial_pos _)
  have hkf_pos : 0 < kf P ks := kf_pos hP ks
  have hkf_toNat : ((kf P ks).toNat : ℤ) = kf P ks := Int.toNat_of_nonneg hkf_pos.le
  have hkfR_eq : ((kf P ks).toNat : ℝ) = (kf P ks : ℝ) := by exact_mod_cast hkf_toNat
  have hfTotR : (fTot : ℝ) = ∏ i, ((c.deg i).factorial : ℝ) := by
    rw [Fin.prod_univ_three]; simp [fTot, d0, d1, d2, Cfg.deg]
  have hlen : (fac3 d0 d1 d2).length = c.N := by
    rw [length_fac3, Nat.sub_add_cancel n0, Nat.sub_add_cancel n1, Nat.sub_add_cancel n2]; rfl
  have hpt : ∀ k, c.Valid k →
      (c.decode x k : ℝ) ≤
        ((2 ^ shL : ℕ) : ℝ) / ((2 ^ shR : ℕ) : ℝ) /
          ((kf P ks : ℝ) * ∏ i, ((c.deg i).factorial : ℝ)) *
          rH c P (e.toEx P i2) ks 0 k := by
    intro k hk
    have hidx : c.idx k < c.N := by
      obtain ⟨b0, b1, b2⟩ := deg_lt ⟨n0, n1, n2⟩ hk
      exact idx_lt b0 b1 b2
    have hR := all_zip3 hlen hall hidx
    simp only [Nat.ble_eq] at hR
    have hk0 := hk 0; have hk1 := hk 1; have hk2 := hk 2
    simp only [Cfg.deg, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hk0 hk1 hk2
    have ei : c.idx k = (k 0 * (d1 + 1) + k 1) * (d2 + 1) + k 2 := by
      rw [Nat.sub_add_cancel n1, Nat.sub_add_cancel n2]; rfl
    rw [ei, fac3_getD hk0 hk1 hk2, ← ei] at hR
    have hd := dig_kron ⟨n0, n1, n2⟩ hs hF hA hk
    set a := (form c P (e.toEx P i2) ks).coeff (mono c.deg k)
    set fac := (k 0).factorial * (d0 - k 0).factorial *
      ((k 1).factorial * (d1 - k 1).factorial) * ((k 2).factorial * (d2 - k 2).factorial)
    set D := dig F ((lift P ((2 ^ (F * (c.n1 * c.n2)) : ℕ) : ℤ) ((2 ^ (F * c.n2) : ℕ) : ℤ)
          ((2 ^ F : ℕ) : ℤ) (hv P ((2 ^ (F * (c.n1 * c.n2)) : ℕ) : ℤ)
            ((2 ^ (F * c.n2) : ℕ) : ℤ) ((2 ^ F : ℕ) : ℤ) (e.toEx P i2)) ks d0 d1 d2 +
          ((2 ^ (F - 1) : ℕ) : ℤ) * (rep c.N F : ℤ)).toNat) (c.idx k)
    set Dq := (kf P ks).toNat * fTot * 2 ^ shR
    have hZ : ((dig c.W x (c.idx k) : ℕ) : ℤ) * (Dq : ℤ) +
          (fac : ℤ) * ((2 ^ (shL + (F - 1)) : ℕ) : ℤ) ≤
        (fac : ℤ) * (D : ℤ) * ((2 ^ shL : ℕ) : ℤ) + (c.O : ℤ) * (Dq : ℤ) := by
      exact_mod_cast hR
    rw [hd] at hZ
    have hpow : ((2 ^ (shL + (F - 1)) : ℕ) : ℤ) =
        ((2 ^ shL : ℕ) : ℤ) * ((2 ^ (F - 1) : ℕ) : ℤ) := by
      push_cast; rw [pow_add]
    rw [hpow] at hZ
    have hint : c.decode x k * (Dq : ℤ) ≤ ((2 ^ shL : ℕ) : ℤ) * ((fac : ℤ) * a) := by
      simp only [Cfg.decode, Cfg.field]
      change (((dig c.W x (c.idx k) : ℕ) : ℤ) - (c.O : ℤ)) * (Dq : ℤ) ≤ _
      nlinarith
    have hDqR : (Dq : ℝ) =
        ((kf P ks : ℝ) * ∏ i, ((c.deg i).factorial : ℝ)) * ((2 ^ shR : ℕ) : ℝ) := by
      simp only [Dq, Nat.cast_mul, hkfR_eq, hfTotR]
    have hfacR : (((k 0).factorial * (c.deg 0 - k 0).factorial *
        ((k 1).factorial * (c.deg 1 - k 1).factorial) *
        ((k 2).factorial * (c.deg 2 - k 2).factorial) : ℕ) : ℝ) = (fac : ℝ) := by
      simp [fac, d0, d1, d2, Cfg.deg]
    have hDpos : 0 < (kf P ks : ℝ) * ∏ i, ((c.deg i).factorial : ℝ) :=
      mul_pos (by exact_mod_cast hkf_pos) (by rw [← hfTotR]; exact_mod_cast hfTot_pos)
    have hshRpos : 0 < ((2 ^ shR : ℕ) : ℝ) := by positivity
    have hreal : (c.decode x k : ℝ) * (Dq : ℝ) ≤
        ((2 ^ shL : ℕ) : ℝ) * ((fac : ℝ) * (a : ℝ)) := by
      exact_mod_cast hint
    rw [hDqR] at hreal
    simp only [rH, hfacR, pow_zero, div_one]
    have hmul_eq : ((2 ^ shL : ℕ) : ℝ) / ((2 ^ shR : ℕ) : ℝ) /
          ((kf P ks : ℝ) * ∏ i, ((c.deg i).factorial : ℝ)) * ((fac : ℝ) * (a : ℝ)) =
        (((2 ^ shL : ℕ) : ℝ) * ((fac : ℝ) * (a : ℝ))) /
          (((kf P ks : ℝ) * ∏ i, ((c.deg i).factorial : ℝ)) * ((2 ^ shR : ℕ) : ℝ)) := by
      rw [div_div, mul_comm ((2 ^ shR : ℕ) : ℝ), div_mul_eq_mul_div]
    rw [hmul_eq, le_div_iff₀ (mul_pos hDpos hshRpos)]
    exact hreal
  set K : ℝ := ((2 ^ shL : ℕ) : ℝ) / ((2 ^ shR : ℕ) : ℝ) /
    ((kf P ks : ℝ) * ∏ i, ((c.deg i).factorial : ℝ))
  have hKev : K * eval z (bernsteinExpansion c.deg (rH c P (e.toEx P i2) ks 0)) =
      ((2 ^ shL : ℕ) : ℝ) / ((2 ^ shR : ℕ) : ℝ) * (e.toEx P i2).ev P z := by
    rw [eval_bernsteinExpansion_rH hP hs 0 z]
    have hkfne : (kf P ks : ℝ) ≠ 0 := by exact_mod_cast hkf_pos.ne'
    have hfne : (∏ i, ((c.deg i).factorial : ℝ)) ≠ 0 := by
      rw [← hfTotR]; exact_mod_cast hfTot_pos.ne'
    simp only [K, pow_zero, div_one]
    rw [← mul_assoc (∏ i, ((c.deg i).factorial : ℝ)),
      mul_comm (∏ i, ((c.deg i).factorial : ℝ)), ← mul_assoc,
      div_mul_cancel₀ _ (mul_ne_zero hkfne hfne)]
  rw [← hKev, eval_bernsteinExpansion_eq, eval_bernsteinExpansion_eq, mul_sum]
  refine sum_le_sum fun k _ => ?_
  have hvalid : c.Valid fun i => (k i : ℕ) := fun i => Nat.lt_succ_iff.mp (k i).isLt
  have hbp : 0 ≤ ∏ i, (bernsteinPolynomial ℝ (c.deg i) (k i)).eval (z i) := by
    rw [Fin.prod_univ_three]
    exact mul_nonneg
      (mul_nonneg (bernsteinPolynomial_eval_nonneg (hz 0)) (bernsteinPolynomial_eval_nonneg (hz 1)))
      (bernsteinPolynomial_eval_nonneg (hz 2))
  calc (c.decode x fun i => (k i : ℕ) : ℝ) *
        ∏ i, (bernsteinPolynomial ℝ (c.deg i) (k i)).eval (z i)
      ≤ (K * rH c P (e.toEx P i2) ks 0 fun i => (k i : ℕ)) *
          ∏ i, (bernsteinPolynomial ℝ (c.deg i) (k i)).eval (z i) :=
        mul_le_mul_of_nonneg_right (hpt _ hvalid) hbp
    _ = K * (rH c P (e.toEx P i2) ks 0 (fun i => (k i : ℕ)) *
          ∏ i, (bernsteinPolynomial ℝ (c.deg i) (k i)).eval (z i)) := by ring

/-! ## Kronecker degree elevation and summation -/

/-- Linear-time recurrence emitting `[C(n, k), ..., C(n, k + rem - 1)]`. -/
def binomsGo (n : ℕ) : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | rem + 1, k, cur =>
    bindNat cur fun c =>
    bindNat ((c * (n - k)) / (k + 1)) fun nxt =>
      c :: binomsGo n rem (k + 1) nxt

/-- Binomial coefficients `[C(n, 0), …, C(n, n)]` computed linearly via recurrence. -/
def binoms (n : ℕ) : List ℕ := binomsGo n (n + 1) 0 1

private theorem binomsGo_eq (n : ℕ) : ∀ (rem k : ℕ),
    binomsGo n rem k (n.choose k) = (List.range rem).map fun j => n.choose (k + j)
  | 0, _ => rfl
  | rem + 1, k => by
    have hstep : (n.choose k * (n - k)) / (k + 1) = n.choose (k + 1) := by
      rw [← Nat.choose_succ_right_eq n k, Nat.mul_div_cancel _ (Nat.succ_pos k)]
    simp only [binomsGo, bindNat_eq, hstep, binomsGo_eq n rem (k + 1),
      List.range_succ_eq_map, List.map_cons, List.map_map, Function.comp_def, Nat.add_zero]
    congr 1
    exact List.map_congr_left fun j _ => by congr 1; omega

private theorem binoms_eq (n : ℕ) : binoms n = (List.range (n + 1)).map (Nat.choose n) := by
  have h := binomsGo_eq n (n + 1) 0
  simp only [Nat.choose_zero_right, Nat.zero_add] at h
  exact h

private theorem binoms_length (n : ℕ) : (binoms n).length = n + 1 := by
  rw [binoms_eq]; simp

private theorem binoms_getD {n k : ℕ} (hk : k ≤ n) :
    (binoms n).getD k 0 = n.choose k := by
  rw [binoms_eq]
  simp [List.getD_eq_getElem?_getD, List.getElem?_range (Nat.lt_succ_of_le hk)]

private theorem dig_mod_mul_lt {W n q j : ℕ} (hj : j < n) :
    dig W (q % 2 ^ (W * n)) j = dig W q j := by
  have hle : W * j + W ≤ W * n := by
    have : W * (j + 1) ≤ W * n := Nat.mul_le_mul_left W hj
    rw [Nat.mul_succ] at this; exact this
  unfold dig
  have hpow : 2 ^ (W * n) = 2 ^ (W * n - (W * j + W)) * 2 ^ W * 2 ^ (W * j) := by
    rw [← pow_add, ← pow_add]
    congr 1; omega
  rw [hpow, Nat.mod_mul_left_div_self, Nat.mod_mul_left_mod]

private theorem dig_div_mul (W m q j : ℕ) :
    dig W (q / 2 ^ (W * m)) j = dig W q (m + j) := by
  unfold dig
  rw [Nat.div_div_eq_div_mul, ← pow_add, ← Nat.mul_add]

private theorem div_lt_pow_sub {W n m q : ℕ} (hm : m ≤ n) (hq : q < 2 ^ (W * n)) :
    q / 2 ^ (W * m) < 2 ^ (W * (n - m)) := by
  have hpow : 2 ^ (W * n) = 2 ^ (W * m) * 2 ^ (W * (n - m)) := by
    rw [← pow_add, ← Nat.mul_add]
    congr 2; omega
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), mul_comm, ← hpow]
  exact hq

private theorem sub_shl_mod (q s : ℕ) : q - (q >>> s) <<< s = q % 2 ^ s := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  have hdm := Nat.div_add_mod q (2 ^ s)
  have hmul : 2 ^ s * (q / 2 ^ s) = q / 2 ^ s * 2 ^ s := Nat.mul_comm _ _
  omega

private theorem sub_div_mul_mod (q s : ℕ) : q - q / 2 ^ s * 2 ^ s = q % 2 ^ s := by
  have hdm := Nat.div_add_mod q (2 ^ s)
  have hmul : 2 ^ s * (q / 2 ^ s) = q / 2 ^ s * 2 ^ s := Nat.mul_comm _ _
  omega

private theorem getD_take_lt {α : Type*} (l : List α) (d : α) {m j : ℕ} (hj : j < m) :
    (l.take m).getD j d = l.getD j d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hj, ↓reduceIte]

private theorem getD_drop_eq {α : Type*} (l : List α) (d : α) (m j : ℕ) :
    (l.drop m).getD j d = l.getD (m + j) d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]

/-- Pure-`Nat` binary-tree packer along axis `2` (zero `Int`, zero `digsFast` list). -/
def packAxis2 (W s2 mul : ℕ) : ℕ → ℕ → ℕ → List ℕ → ℕ
  | _, 0, _, _ => 0
  | _, 1, x, b :: _ => x * (mul * b)
  | _, 1, _, [] => 0
  | 0, _, _, _ => 0
  | d + 1, n, x, bs =>
    bindNat (n / 2) fun m =>
    bindNat (W * m) fun sx =>
    bindNat (x >>> sx) fun hi =>
    bindNat (x - (hi <<< sx)) fun lo =>
    bindNat (packAxis2 W s2 mul d m lo (bs.take m)) fun vLo =>
    bindNat (packAxis2 W s2 mul d (n - m) hi (bs.drop m)) fun vHi =>
      vLo + (vHi <<< (s2 * m))

/-- Pure-`Nat` binary-tree packer along axis `1`. -/
def packAxis1 (W n2 s1 s2 mul : ℕ) (b2 : List ℕ) : ℕ → ℕ → ℕ → List ℕ → ℕ
  | _, 0, _, _ => 0
  | _, 1, x, b :: _ => bindNat (mul * b) fun mb => packAxis2 W s2 mb 6 n2 x b2
  | _, 1, _, [] => 0
  | 0, _, _, _ => 0
  | d + 1, n, x, bs =>
    bindNat (n / 2) fun m =>
    bindNat (W * n2 * m) fun sx =>
    bindNat (x >>> sx) fun hi =>
    bindNat (x - (hi <<< sx)) fun lo =>
    bindNat (packAxis1 W n2 s1 s2 mul b2 d m lo (bs.take m)) fun vLo =>
    bindNat (packAxis1 W n2 s1 s2 mul b2 d (n - m) hi (bs.drop m)) fun vHi =>
      vLo + (vHi <<< (s1 * m))

/-- Pure-`Nat` binary-tree packer along axis `0`. -/
def packAxis0 (W n1 n2 s0 s1 s2 : ℕ) (b1 b2 : List ℕ) : ℕ → ℕ → ℕ → List ℕ → ℕ
  | _, 0, _, _ => 0
  | _, 1, x, b :: _ => packAxis1 W n2 s1 s2 b b2 6 n1 x b1
  | _, 1, _, [] => 0
  | 0, _, _, _ => 0
  | d + 1, n, x, bs =>
    bindNat (n / 2) fun m =>
    bindNat (W * (n1 * n2) * m) fun sx =>
    bindNat (x >>> sx) fun hi =>
    bindNat (x - (hi <<< sx)) fun lo =>
    bindNat (packAxis0 W n1 n2 s0 s1 s2 b1 b2 d m lo (bs.take m)) fun vLo =>
    bindNat (packAxis0 W n1 n2 s0 s1 s2 b1 b2 d (n - m) hi (bs.drop m)) fun vHi =>
      vLo + (vHi <<< (s0 * m))

private theorem packAxis2_eq (W s2 mul : ℕ) : ∀ (d n x : ℕ) (bs : List ℕ),
    n ≤ 2 ^ d → x < 2 ^ (W * n) →
    packAxis2 W s2 mul d n x bs =
      ∑ j ∈ range n, dig W x j * (mul * bs.getD j 0) * (2 ^ s2) ^ j
  | _, 0, _, _, _, _ => by simp [packAxis2]
  | _, 1, x, bs, _, hx => by
    have hx' : x < 2 ^ W := by simpa using hx
    cases bs with
    | nil => simp [packAxis2]
    | cons b _ => simp [packAxis2, dig, Nat.mod_eq_of_lt hx']
  | 0, n + 2, _, _, hn, _ => by simp at hn
  | d + 1, n + 2, x, bs, hn, hx => by
    set m := (n + 2) / 2
    have hpow2 : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
    have hm_le : m ≤ 2 ^ d := by omega
    have hr_le : n + 2 - m ≤ 2 ^ d := by omega
    have hxlo : x % 2 ^ (W * m) < 2 ^ (W * m) := Nat.mod_lt x (Nat.two_pow_pos _)
    have hxhi : x / 2 ^ (W * m) < 2 ^ (W * (n + 2 - m)) :=
      div_lt_pow_sub (by omega) hx
    simp only [packAxis2, bindNat_eq, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, sub_div_mul_mod]
    change packAxis2 W s2 mul d m (x % 2 ^ (W * m)) (bs.take m) +
        packAxis2 W s2 mul d (n + 2 - m) (x / 2 ^ (W * m)) (bs.drop m) * 2 ^ (s2 * m) = _
    rw [packAxis2_eq W s2 mul d m _ (bs.take m) hm_le hxlo,
      packAxis2_eq W s2 mul d (n + 2 - m) _ (bs.drop m) hr_le hxhi]
    conv_rhs => rw [show n + 2 = m + (n + 2 - m) by omega, sum_range_add]
    rw [sum_mul]
    refine congrArg₂ (· + ·)
      (sum_congr rfl fun j hj => by
        have hjm : j < m := mem_range.mp hj
        rw [dig_mod_mul_lt hjm, getD_take_lt bs 0 hjm])
      (sum_congr rfl fun j _ => by
        rw [dig_div_mul, getD_drop_eq, pow_add, pow_mul]
        ring)

private theorem packAxis1_eq (W n2 s1 s2 mul : ℕ) (b2 : List ℕ) (hn2 : n2 ≤ 64) :
    ∀ (d n x : ℕ) (bs : List ℕ), n ≤ 2 ^ d → x < 2 ^ (W * n2 * n) →
      packAxis1 W n2 s1 s2 mul b2 d n x bs =
        ∑ i ∈ range n, ∑ j ∈ range n2,
          dig W x (i * n2 + j) * (mul * bs.getD i 0 * b2.getD j 0) *
            (2 ^ s1) ^ i * (2 ^ s2) ^ j
  | _, 0, _, _, _, _ => by simp [packAxis1]
  | _, 1, x, bs, _, hx => by
    have hn2' : n2 ≤ 2 ^ 6 := by norm_num; exact hn2
    have hx' : x < 2 ^ (W * n2) := by simpa using hx
    cases bs with
    | nil => simp [packAxis1]
    | cons b _ =>
      simp only [packAxis1, bindNat_eq, range_one, sum_singleton, zero_mul, zero_add,
        List.getD_cons_zero, pow_zero, mul_one]
      exact packAxis2_eq W s2 (mul * b) 6 n2 x b2 hn2' hx'
  | 0, n + 2, _, _, hn, _ => by simp at hn
  | d + 1, n + 2, x, bs, hn, hx => by
    set m := (n + 2) / 2
    have hpow2 : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
    have hm_le : m ≤ 2 ^ d := by omega
    have hr_le : n + 2 - m ≤ 2 ^ d := by omega
    have hW : W * n2 * m = W * (n2 * m) := by ring
    have hxlo : x % 2 ^ (W * n2 * m) < 2 ^ (W * n2 * m) := Nat.mod_lt x (Nat.two_pow_pos _)
    have hxhi : x / 2 ^ (W * n2 * m) < 2 ^ (W * n2 * (n + 2 - m)) := by
      have hx' : x < 2 ^ (W * n2 * (n + 2)) := hx
      exact div_lt_pow_sub (W := W * n2) (by omega) hx'
    simp only [packAxis1, bindNat_eq, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, sub_div_mul_mod]
    change packAxis1 W n2 s1 s2 mul b2 d m (x % 2 ^ (W * n2 * m)) (bs.take m) +
        packAxis1 W n2 s1 s2 mul b2 d (n + 2 - m) (x / 2 ^ (W * n2 * m)) (bs.drop m) *
          2 ^ (s1 * m) = _
    rw [packAxis1_eq W n2 s1 s2 mul b2 hn2 d m _ (bs.take m) hm_le hxlo,
      packAxis1_eq W n2 s1 s2 mul b2 hn2 d (n + 2 - m) _ (bs.drop m) hr_le hxhi]
    conv_rhs => rw [show n + 2 = m + (n + 2 - m) by omega, sum_range_add]
    rw [sum_mul]
    refine congrArg₂ (· + ·)
      (sum_congr rfl fun i hi => sum_congr rfl fun j hj => by
        have him : i < m := mem_range.mp hi
        have hjn : j < n2 := mem_range.mp hj
        have hlt : i * n2 + j < n2 * m := by
          calc i * n2 + j < i * n2 + n2 := by omega
            _ = (i + 1) * n2 := by ring
            _ ≤ m * n2 := Nat.mul_le_mul_right _ him
            _ = n2 * m := by ring
        rw [hW, dig_mod_mul_lt hlt, getD_take_lt bs 0 him])
      (sum_congr rfl fun i _ => by
        rw [sum_mul]
        refine sum_congr rfl fun j _ => ?_
        rw [hW, dig_div_mul, getD_drop_eq,
          show n2 * m + (i * n2 + j) = (m + i) * n2 + j by ring,
          pow_add, pow_mul]
        ring)

private theorem packAxis0_eq (W n1 n2 s0 s1 s2 : ℕ) (b1 b2 : List ℕ)
    (hn1 : n1 ≤ 64) (hn2 : n2 ≤ 64) :
    ∀ (d n x : ℕ) (bs : List ℕ), n ≤ 2 ^ d → x < 2 ^ (W * (n1 * n2) * n) →
      packAxis0 W n1 n2 s0 s1 s2 b1 b2 d n x bs =
        ∑ a ∈ range n, ∑ b ∈ range n1, ∑ l ∈ range n2,
          dig W x ((a * n1 + b) * n2 + l) *
            (bs.getD a 0 * b1.getD b 0 * b2.getD l 0) *
            (2 ^ s0) ^ a * (2 ^ s1) ^ b * (2 ^ s2) ^ l
  | _, 0, _, _, _, _ => by simp [packAxis0]
  | _, 1, x, bs, _, hx => by
    have hn1' : n1 ≤ 2 ^ 6 := by norm_num; exact hn1
    have hx' : x < 2 ^ (W * n2 * n1) := by
      rwa [show W * n2 * n1 = W * (n1 * n2) * 1 by ring]
    cases bs with
    | nil => simp [packAxis0]
    | cons b _ =>
      simp only [packAxis0, range_one, sum_singleton, zero_mul, zero_add,
        List.getD_cons_zero, pow_zero, mul_one]
      exact packAxis1_eq W n2 s1 s2 b b2 hn2 6 n1 x b1 hn1' hx'
  | 0, n + 2, _, _, hn, _ => by simp at hn
  | d + 1, n + 2, x, bs, hn, hx => by
    set m := (n + 2) / 2
    have hpow2 : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
    have hm_le : m ≤ 2 ^ d := by omega
    have hr_le : n + 2 - m ≤ 2 ^ d := by omega
    have hW : W * (n1 * n2) * m = W * (n1 * n2 * m) := by ring
    have hxlo : x % 2 ^ (W * (n1 * n2) * m) < 2 ^ (W * (n1 * n2) * m) :=
      Nat.mod_lt x (Nat.two_pow_pos _)
    have hxhi : x / 2 ^ (W * (n1 * n2) * m) < 2 ^ (W * (n1 * n2) * (n + 2 - m)) :=
      div_lt_pow_sub (W := W * (n1 * n2)) (by omega) hx
    simp only [packAxis0, bindNat_eq, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, sub_div_mul_mod]
    change packAxis0 W n1 n2 s0 s1 s2 b1 b2 d m (x % 2 ^ (W * (n1 * n2) * m)) (bs.take m) +
        packAxis0 W n1 n2 s0 s1 s2 b1 b2 d (n + 2 - m) (x / 2 ^ (W * (n1 * n2) * m)) (bs.drop m) *
          2 ^ (s0 * m) = _
    rw [packAxis0_eq W n1 n2 s0 s1 s2 b1 b2 hn1 hn2 d m _ (bs.take m) hm_le hxlo,
      packAxis0_eq W n1 n2 s0 s1 s2 b1 b2 hn1 hn2 d (n + 2 - m) _ (bs.drop m) hr_le hxhi]
    conv_rhs => rw [show n + 2 = m + (n + 2 - m) by omega, sum_range_add]
    rw [sum_mul]
    refine congrArg₂ (· + ·)
      (sum_congr rfl fun a ha => sum_congr rfl fun b hb => sum_congr rfl fun l hl => by
        have ham : a < m := mem_range.mp ha
        have hbn : b < n1 := mem_range.mp hb
        have hln : l < n2 := mem_range.mp hl
        have hlt : (a * n1 + b) * n2 + l < n1 * n2 * m := by
          have h1 : a * n1 + b < m * n1 := by
            calc a * n1 + b < a * n1 + n1 := by omega
              _ = (a + 1) * n1 := by ring
              _ ≤ m * n1 := Nat.mul_le_mul_right _ ham
          calc (a * n1 + b) * n2 + l < (a * n1 + b) * n2 + n2 := by omega
            _ = (a * n1 + b + 1) * n2 := by ring
            _ ≤ (m * n1) * n2 := Nat.mul_le_mul_right _ h1
            _ = n1 * n2 * m := by ring
        rw [hW, dig_mod_mul_lt hlt, getD_take_lt bs 0 ham])
      (sum_congr rfl fun a _ => by
        rw [sum_mul]
        refine sum_congr rfl fun b _ => ?_
        rw [sum_mul]
        refine sum_congr rfl fun l _ => ?_
        rw [hW, dig_div_mul, getD_drop_eq,
          show n1 * n2 * m + ((a * n1 + b) * n2 + l) = ((m + a) * n1 + b) * n2 + l by ring,
          pow_add, pow_mul]
        ring)

/-- Pure-`Nat` pack and elevate of a single nonnegative piece net `(cq, xq)` to `c.deg`. -/
def elevPieceNat (c cq : Cfg) (We xq : ℕ) : ℕ :=
  bindNat We fun s2 =>
  bindNat (We * c.n2) fun s1 =>
  bindNat (We * (c.n1 * c.n2)) fun s0 =>
  bindNat xq fun x' =>
  bindNat (cq.W * cq.N) fun wn =>
  bindNat (x' - ((x' >>> wn) <<< wn)) fun xtrim =>
  bindListNat (binoms (cq.n0 - 1)) fun b0 =>
  bindListNat (binoms (cq.n1 - 1)) fun b1 =>
  bindListNat (binoms (cq.n2 - 1)) fun b2 =>
  bindNat (packAxis0 cq.W cq.n1 cq.n2 s0 s1 s2 b1 b2 6 cq.n0 xtrim b0) fun v0 =>
  bindNat (mul1p2Nat s0 (c.n0 - cq.n0) v0) fun v1 =>
  bindNat (mul1p2Nat s1 (c.n1 - cq.n1) v1) fun v2 =>
    mul1p2Nat s2 (c.n2 - cq.n2) v2

/-- Strict pure-`Nat` fold summing `elevPieceNat` over `(cq, xq)` pairs. -/
def elevSumPiecesNat (c : Cfg) (We : ℕ) : ℕ → List (Cfg × ℕ) → ℕ
  | acc, [] => acc
  | acc, q :: rest =>
    bindNat (elevPieceNat c q.1 We q.2) fun ep =>
    bindNat (acc + ep) fun acc' =>
      elevSumPiecesNat c We acc' rest

private theorem elevSumPiecesNat_eq (c : Cfg) (We : ℕ) : ∀ (acc : ℕ) (qs : List (Cfg × ℕ)),
    elevSumPiecesNat c We acc qs = acc + (qs.map fun q => elevPieceNat c q.1 We q.2).sum
  | acc, [] => by simp [elevSumPiecesNat]
  | acc, q :: rest => by
    simp only [elevSumPiecesNat, bindNat_eq, elevSumPiecesNat_eq c We, List.map_cons,
      List.sum_cons]
    ring

/-- 3D binary-tree elevation check along axis `2` (zero `Int`, zero `digsFast`/`binom3` lists). -/
def checkElev2 (We Wx extra Osum cO mul : ℕ) : ℕ → ℕ → ℕ → ℕ → List ℕ → Bool
  | _, 0, _, _, _ => true
  | _, 1, e, x, b :: _ =>
    bindNat (mul * b) fun bm =>
      Nat.ble (((x * bm) <<< extra) + Osum * bm) (e + ((cO * bm) <<< extra))
  | _, 1, _, _, [] => true
  | 0, _, _, _, _ => false
  | d + 1, n, e, x, bs =>
    bindNat (n / 2) fun m =>
    bindNat (We * m) fun se =>
    bindNat (e >>> se) fun hiE =>
    bindNat (e - (hiE <<< se)) fun loE =>
    bindNat (Wx * m) fun sx =>
    bindNat (x >>> sx) fun hiX =>
    bindNat (x - (hiX <<< sx)) fun loX =>
      checkElev2 We Wx extra Osum cO mul d m loE loX (bs.take m) &&
      checkElev2 We Wx extra Osum cO mul d (n - m) hiE hiX (bs.drop m)

/-- 3D binary-tree elevation check along axis `1`. -/
def checkElev1 (We Wx n2 extra Osum cO mul : ℕ) (b2 : List ℕ) :
    ℕ → ℕ → ℕ → ℕ → List ℕ → Bool
  | _, 0, _, _, _ => true
  | _, 1, e, x, b :: _ =>
    bindNat (mul * b) fun mb => checkElev2 We Wx extra Osum cO mb 6 n2 e x b2
  | _, 1, _, _, [] => true
  | 0, _, _, _, _ => false
  | d + 1, n, e, x, bs =>
    bindNat (n / 2) fun m =>
    bindNat (We * n2 * m) fun se =>
    bindNat (e >>> se) fun hiE =>
    bindNat (e - (hiE <<< se)) fun loE =>
    bindNat (Wx * n2 * m) fun sx =>
    bindNat (x >>> sx) fun hiX =>
    bindNat (x - (hiX <<< sx)) fun loX =>
      checkElev1 We Wx n2 extra Osum cO mul b2 d m loE loX (bs.take m) &&
      checkElev1 We Wx n2 extra Osum cO mul b2 d (n - m) hiE hiX (bs.drop m)

/-- 3D binary-tree elevation check along axis `0`. -/
def checkElev0 (We Wx n1 n2 extra Osum cO : ℕ) (b1 b2 : List ℕ) :
    ℕ → ℕ → ℕ → ℕ → List ℕ → Bool
  | _, 0, _, _, _ => true
  | _, 1, e, x, b :: _ => checkElev1 We Wx n2 extra Osum cO b b2 6 n1 e x b1
  | _, 1, _, _, [] => true
  | 0, _, _, _, _ => false
  | d + 1, n, e, x, bs =>
    bindNat (n / 2) fun m =>
    bindNat (We * (n1 * n2) * m) fun se =>
    bindNat (e >>> se) fun hiE =>
    bindNat (e - (hiE <<< se)) fun loE =>
    bindNat (Wx * (n1 * n2) * m) fun sx =>
    bindNat (x >>> sx) fun hiX =>
    bindNat (x - (hiX <<< sx)) fun loX =>
      checkElev0 We Wx n1 n2 extra Osum cO b1 b2 d m loE loX (bs.take m) &&
      checkElev0 We Wx n1 n2 extra Osum cO b1 b2 d (n - m) hiE hiX (bs.drop m)

private theorem checkElev2_spec (We Wx extra Osum cO mul : ℕ) :
    ∀ (d n e x : ℕ) (bs : List ℕ), n ≤ 2 ^ d → e < 2 ^ (We * n) → x < 2 ^ (Wx * n) →
      checkElev2 We Wx extra Osum cO mul d n e x bs = true →
      ∀ j < n, dig Wx x j * (mul * bs.getD j 0) * 2 ^ extra + Osum * (mul * bs.getD j 0) ≤
        dig We e j + cO * (mul * bs.getD j 0) * 2 ^ extra
  | _, 0, _, _, _, _, _, _, _, j, hj => by omega
  | _, 1, e, x, bs, _, he, hx, hchk, j, hj => by
    have hj0 : j = 0 := by omega
    subst hj0
    have he' : e < 2 ^ We := by simpa using he
    have hx' : x < 2 ^ Wx := by simpa using hx
    cases bs with
    | nil => simp [dig, Nat.mod_eq_of_lt he', Nat.mod_eq_of_lt hx']
    | cons b _ =>
      simp only [checkElev2, bindNat_eq, Nat.ble_eq, Nat.shiftLeft_eq] at hchk
      simpa [dig, Nat.mod_eq_of_lt he', Nat.mod_eq_of_lt hx'] using hchk
  | 0, n + 2, _, _, _, hn, _, _, _, _, _ => by simp at hn
  | d + 1, n + 2, e, x, bs, hn, he, hx, hchk, j, hj => by
    set m := (n + 2) / 2
    have hpow2 : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
    have hm_le : m ≤ 2 ^ d := by omega
    have hr_le : n + 2 - m ≤ 2 ^ d := by omega
    simp only [checkElev2, bindNat_eq, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq,
      sub_div_mul_mod, Bool.and_eq_true] at hchk
    by_cases hjm : j < m
    · have h := checkElev2_spec We Wx extra Osum cO mul d m _ _ (bs.take m) hm_le
        (Nat.mod_lt e (Nat.two_pow_pos _)) (Nat.mod_lt x (Nat.two_pow_pos _)) hchk.1 j hjm
      rwa [dig_mod_mul_lt hjm, dig_mod_mul_lt hjm, getD_take_lt bs 0 hjm] at h
    · have h := checkElev2_spec We Wx extra Osum cO mul d (n + 2 - m) _ _ (bs.drop m) hr_le
        (div_lt_pow_sub (by omega) he) (div_lt_pow_sub (by omega) hx) hchk.2 (j - m) (by omega)
      rw [dig_div_mul, dig_div_mul, getD_drop_eq, show m + (j - m) = j by omega] at h
      exact h

private theorem checkElev1_spec (We Wx n2 extra Osum cO mul : ℕ) (b2 : List ℕ) (hn2 : n2 ≤ 64) :
    ∀ (d n e x : ℕ) (bs : List ℕ),
      n ≤ 2 ^ d → e < 2 ^ (We * n2 * n) → x < 2 ^ (Wx * n2 * n) →
      checkElev1 We Wx n2 extra Osum cO mul b2 d n e x bs = true →
      ∀ i < n, ∀ j < n2,
        let bm := mul * bs.getD i 0 * b2.getD j 0
        dig Wx x (i * n2 + j) * bm * 2 ^ extra + Osum * bm ≤
          dig We e (i * n2 + j) + cO * bm * 2 ^ extra
  | _, 0, _, _, _, _, _, _, _, i, hi, _, _ => by omega
  | _, 1, e, x, bs, _, he, hx, hchk, i, hi, j, hj => by
    have hi0 : i = 0 := by omega
    subst hi0
    have hn2' : n2 ≤ 2 ^ 6 := by norm_num; exact hn2
    have he' : e < 2 ^ (We * n2) := by simpa using he
    have hx' : x < 2 ^ (Wx * n2) := by simpa using hx
    cases bs with
    | nil => simp
    | cons b _ =>
      simp only [checkElev1, bindNat_eq] at hchk
      have h := checkElev2_spec We Wx extra Osum cO (mul * b) 6 n2 e x b2 hn2' he' hx' hchk j hj
      simpa [mul_assoc] using h
  | 0, n + 2, _, _, _, hn, _, _, _, _, _, _, _ => by simp at hn
  | d + 1, n + 2, e, x, bs, hn, he, hx, hchk, i, hi, j, hj => by
    set m := (n + 2) / 2
    have hpow2 : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
    have hm_le : m ≤ 2 ^ d := by omega
    have hr_le : n + 2 - m ≤ 2 ^ d := by omega
    have hE : We * n2 * m = We * (n2 * m) := by ring
    have hX : Wx * n2 * m = Wx * (n2 * m) := by ring
    simp only [checkElev1, bindNat_eq, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq,
      sub_div_mul_mod, Bool.and_eq_true] at hchk
    by_cases him : i < m
    · have hlt : i * n2 + j < n2 * m := by
        calc i * n2 + j < i * n2 + n2 := by omega
          _ = (i + 1) * n2 := by ring
          _ ≤ m * n2 := Nat.mul_le_mul_right _ him
          _ = n2 * m := by ring
      have h := checkElev1_spec We Wx n2 extra Osum cO mul b2 hn2 d m _ _ (bs.take m) hm_le
        (Nat.mod_lt e (Nat.two_pow_pos _)) (Nat.mod_lt x (Nat.two_pow_pos _)) hchk.1 i him j hj
      dsimp only at h ⊢
      rwa [hE, hX, dig_mod_mul_lt hlt, dig_mod_mul_lt hlt, getD_take_lt bs 0 him] at h
    · have h := checkElev1_spec We Wx n2 extra Osum cO mul b2 hn2 d (n + 2 - m) _ _ (bs.drop m)
        hr_le (div_lt_pow_sub (W := We * n2) (by omega) he)
        (div_lt_pow_sub (W := Wx * n2) (by omega) hx) hchk.2 (i - m) (by omega) j hj
      dsimp only at h ⊢
      rw [hE, hX, dig_div_mul, dig_div_mul, getD_drop_eq,
        show n2 * m + ((i - m) * n2 + j) = i * n2 + j by
          have : m + (i - m) = i := by omega
          calc n2 * m + ((i - m) * n2 + j) = (m + (i - m)) * n2 + j := by ring
            _ = i * n2 + j := by rw [this],
        show m + (i - m) = i by omega] at h
      exact h

private theorem checkElev0_spec (We Wx n1 n2 extra Osum cO : ℕ) (b1 b2 : List ℕ)
    (hn1 : n1 ≤ 64) (hn2 : n2 ≤ 64) :
    ∀ (d n e x : ℕ) (bs : List ℕ),
      n ≤ 2 ^ d → e < 2 ^ (We * (n1 * n2) * n) → x < 2 ^ (Wx * (n1 * n2) * n) →
      checkElev0 We Wx n1 n2 extra Osum cO b1 b2 d n e x bs = true →
      ∀ a < n, ∀ b < n1, ∀ l < n2,
        let bm := bs.getD a 0 * b1.getD b 0 * b2.getD l 0
        dig Wx x ((a * n1 + b) * n2 + l) * bm * 2 ^ extra + Osum * bm ≤
          dig We e ((a * n1 + b) * n2 + l) + cO * bm * 2 ^ extra
  | _, 0, _, _, _, _, _, _, _, a, ha, _, _, _, _ => by omega
  | _, 1, e, x, bs, _, he, hx, hchk, a, ha, b, hb, l, hl => by
    have ha0 : a = 0 := by omega
    subst ha0
    have hn1' : n1 ≤ 2 ^ 6 := by norm_num; exact hn1
    have he' : e < 2 ^ (We * n2 * n1) := by
      rwa [show We * n2 * n1 = We * (n1 * n2) * 1 by ring]
    have hx' : x < 2 ^ (Wx * n2 * n1) := by
      rwa [show Wx * n2 * n1 = Wx * (n1 * n2) * 1 by ring]
    cases bs with
    | nil => simp
    | cons b0 _ =>
      simp only [checkElev0] at hchk
      have h := checkElev1_spec We Wx n2 extra Osum cO b0 b2 hn2 6 n1 e x b1 hn1' he' hx'
        hchk b hb l hl
      simpa using h
  | 0, n + 2, _, _, _, hn, _, _, _, _, _, _, _, _, _ => by simp at hn
  | d + 1, n + 2, e, x, bs, hn, he, hx, hchk, a, ha, b, hb, l, hl => by
    set m := (n + 2) / 2
    have hpow2 : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
    have hm_le : m ≤ 2 ^ d := by omega
    have hr_le : n + 2 - m ≤ 2 ^ d := by omega
    have hE : We * (n1 * n2) * m = We * (n1 * n2 * m) := by ring
    have hX : Wx * (n1 * n2) * m = Wx * (n1 * n2 * m) := by ring
    simp only [checkElev0, bindNat_eq, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq,
      sub_div_mul_mod, Bool.and_eq_true] at hchk
    by_cases ham : a < m
    · have hlt : (a * n1 + b) * n2 + l < n1 * n2 * m := by
        have h1 : a * n1 + b < m * n1 := by
          calc a * n1 + b < a * n1 + n1 := by omega
            _ = (a + 1) * n1 := by ring
            _ ≤ m * n1 := Nat.mul_le_mul_right _ ham
        calc (a * n1 + b) * n2 + l < (a * n1 + b) * n2 + n2 := by omega
          _ = (a * n1 + b + 1) * n2 := by ring
          _ ≤ (m * n1) * n2 := Nat.mul_le_mul_right _ h1
          _ = n1 * n2 * m := by ring
      have h := checkElev0_spec We Wx n1 n2 extra Osum cO b1 b2 hn1 hn2 d m _ _ (bs.take m)
        hm_le (Nat.mod_lt e (Nat.two_pow_pos _)) (Nat.mod_lt x (Nat.two_pow_pos _)) hchk.1
        a ham b hb l hl
      dsimp only at h ⊢
      rwa [hE, hX, dig_mod_mul_lt hlt, dig_mod_mul_lt hlt, getD_take_lt bs 0 ham] at h
    · have h := checkElev0_spec We Wx n1 n2 extra Osum cO b1 b2 hn1 hn2 d (n + 2 - m) _ _
        (bs.drop m) hr_le (div_lt_pow_sub (W := We * (n1 * n2)) (by omega) he)
        (div_lt_pow_sub (W := Wx * (n1 * n2)) (by omega) hx) hchk.2 (a - m) (by omega) b hb l hl
      dsimp only at h ⊢
      rw [hE, hX, dig_div_mul, dig_div_mul, getD_drop_eq,
        show n1 * n2 * m + (((a - m) * n1 + b) * n2 + l) = (a * n1 + b) * n2 + l by
          have : m + (a - m) = a := by omega
          calc n1 * n2 * m + (((a - m) * n1 + b) * n2 + l)
              = ((m + (a - m)) * n1 + b) * n2 + l := by ring
            _ = (a * n1 + b) * n2 + l := by rw [this],
        show m + (a - m) = a by omega] at h
      exact h

/-- **Pure-`Nat` Kronecker degree-elevation and summation check.** Verifies that on `c`'s degree
grid (`n_i ≤ 64`), every decoded field of `x` (scaled by `2^extra`) is at most the sum of the
elevated piece nets, using zero `Int`, zero `repFast`, and zero length-`N` digit/binomial lists. -/
def elevSumOK (c : Cfg) (extra We x : ℕ) (qs : List (Cfg × ℕ)) : Bool :=
  bindNat (c.n0 - 1) fun d0 =>
  bindNat (c.n1 - 1) fun d1 =>
  bindNat (c.n2 - 1) fun d2 =>
  bindNat c.N fun N =>
    decide (0 < We) &&
    Nat.ble c.n0 64 && Nat.ble c.n1 64 && Nat.ble c.n2 64 &&
    (qs.all fun q =>
      decide (0 < q.1.n0) && Nat.ble q.1.n0 c.n0 &&
      decide (0 < q.1.n1) && Nat.ble q.1.n1 c.n1 &&
      decide (0 < q.1.n2) && Nat.ble q.1.n2 c.n2) &&
    decide ((qs.map fun q => (p2 (q.1.B + 1)) <<< (d0 + d1 + d2)).sum < p2 We) &&
    (bindNat (elevSumPiecesNat c We 0 qs) fun Epos =>
     bindNat ((qs.map fun q => q.1.O).sum) fun Osum =>
     bindNat x fun x' =>
     bindNat (c.W * N) fun wn =>
     bindNat (x' - ((x' >>> wn) <<< wn)) fun xtrim =>
     bindNat (We * N) fun wen =>
     bindNat (Epos - ((Epos >>> wen) <<< wen)) fun etrim =>
     bindListNat (binoms d0) fun b0 =>
     bindListNat (binoms d1) fun b1 =>
     bindListNat (binoms d2) fun b2 =>
       checkElev0 We c.W c.n1 c.n2 extra Osum c.O b1 b2 6 c.n0 etrim xtrim b0)

/-! ## Homogenised forms behind `elevPieceNat` and `elevSumOK` -/

private noncomputable def pieceForm (cq : Cfg) (xq : ℕ) : MvPolynomial V3 ℤ :=
  ∑ k : (i : Fin 3) → Fin (cq.deg i + 1),
    C (cq.decode xq (fun i => k i) * ∏ i, ((cq.deg i).choose (k i) : ℤ)) *
      monomial (mono cq.deg fun i => k i) 1

private noncomputable def piecePosForm (cq : Cfg) (xq : ℕ) : MvPolynomial V3 ℤ :=
  ∑ k : (i : Fin 3) → Fin (cq.deg i + 1),
    C ((cq.field xq (cq.idx fun i => k i) : ℤ) * ∏ i, ((cq.deg i).choose (k i) : ℤ)) *
      monomial (mono cq.deg fun i => k i) 1

private noncomputable def elevForm (c cq : Cfg) (xq : ℕ) : MvPolynomial V3 ℤ :=
  pieceForm cq xq *
    (X (.inr 0) + X (.inl 0)) ^ (c.n0 - cq.n0) *
    (X (.inr 1) + X (.inl 1)) ^ (c.n1 - cq.n1) *
    (X (.inr 2) + X (.inl 2)) ^ (c.n2 - cq.n2)

private noncomputable def elevPosForm (c cq : Cfg) (xq : ℕ) : MvPolynomial V3 ℤ :=
  piecePosForm cq xq *
    (X (.inr 0) + X (.inl 0)) ^ (c.n0 - cq.n0) *
    (X (.inr 1) + X (.inl 1)) ^ (c.n1 - cq.n1) *
    (X (.inr 2) + X (.inl 2)) ^ (c.n2 - cq.n2)

private theorem sum_binom_mono (d : Fin 3 → ℕ) :
    ∑ k : (i : Fin 3) → Fin (d i + 1),
      C (∏ i, ((d i).choose (k i) : ℤ)) * monomial (mono d fun i => k i) 1 =
    ∏ i : Fin 3, (X (.inr i) + X (.inl i) : MvPolynomial V3 ℤ) ^ d i := by
  have h1d : ∀ i : Fin 3,
      (X (.inr i) + X (.inl i) : MvPolynomial V3 ℤ) ^ d i =
        ∑ j : Fin (d i + 1),
          C ((d i).choose j : ℤ) * X (.inl i) ^ (j : ℕ) * X (.inr i) ^ (d i - j) := by
    intro i
    rw [add_comm, add_pow, ← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun j _ => ?_
    simp [map_natCast]
    ring
  simp_rw [h1d]
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [Fin.prod_univ_three, monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fintype.prod_sum_type, Fin.prod_univ_three, Fin.prod_univ_three]
  simp only [mono_inl, mono_inr, map_mul, map_one, Fin.prod_univ_three]
  ring

private theorem elevForm_eq_sub (c cq : Cfg) (xq : ℕ)
    (h0p : 0 < cq.n0) (h0 : cq.n0 ≤ c.n0)
    (h1p : 0 < cq.n1) (h1 : cq.n1 ≤ c.n1)
    (h2p : 0 < cq.n2) (h2 : cq.n2 ≤ c.n2) :
    elevForm c cq xq = elevPosForm c cq xq -
      C (cq.O : ℤ) * ∏ i : Fin 3, (X (.inr i) + X (.inl i) : MvPolynomial V3 ℤ) ^ c.deg i := by
  have hpiece : pieceForm cq xq = piecePosForm cq xq -
      C (cq.O : ℤ) * ∏ i : Fin 3, (X (.inr i) + X (.inl i) : MvPolynomial V3 ℤ) ^ cq.deg i := by
    rw [← sum_binom_mono cq.deg, pieceForm, piecePosForm, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    simp only [Cfg.decode, ← mul_assoc, ← map_mul, ← sub_mul, ← map_sub]
  have hprod : (∏ i : Fin 3, (X (.inr i) + X (.inl i) : MvPolynomial V3 ℤ) ^ cq.deg i) *
      (X (.inr 0) + X (.inl 0)) ^ (c.n0 - cq.n0) *
      (X (.inr 1) + X (.inl 1)) ^ (c.n1 - cq.n1) *
      (X (.inr 2) + X (.inl 2)) ^ (c.n2 - cq.n2) =
      ∏ i : Fin 3, (X (.inr i) + X (.inl i) : MvPolynomial V3 ℤ) ^ c.deg i := by
    rw [Fin.prod_univ_three, Fin.prod_univ_three]
    have e0 : cq.deg 0 + (c.n0 - cq.n0) = c.deg 0 := by simp [Cfg.deg]; omega
    have e1 : cq.deg 1 + (c.n1 - cq.n1) = c.deg 1 := by simp [Cfg.deg]; omega
    have e2 : cq.deg 2 + (c.n2 - cq.n2) = c.deg 2 := by simp [Cfg.deg]; omega
    rw [← e0, ← e1, ← e2, pow_add, pow_add, pow_add]
    ring
  rw [elevForm, elevPosForm, hpiece]
  calc (piecePosForm cq xq -
          C (cq.O : ℤ) * ∏ i : Fin 3, (X (.inr i) + X (.inl i) : MvPolynomial V3 ℤ) ^ cq.deg i) *
          (X (.inr 0) + X (.inl 0)) ^ (c.n0 - cq.n0) *
          (X (.inr 1) + X (.inl 1)) ^ (c.n1 - cq.n1) *
          (X (.inr 2) + X (.inl 2)) ^ (c.n2 - cq.n2)
      = elevPosForm c cq xq -
          C (cq.O : ℤ) * ((∏ i : Fin 3, (X (.inr i) + X (.inl i) : MvPolynomial V3 ℤ) ^ cq.deg i) *
            (X (.inr 0) + X (.inl 0)) ^ (c.n0 - cq.n0) *
            (X (.inr 1) + X (.inl 1)) ^ (c.n1 - cq.n1) *
            (X (.inr 2) + X (.inl 2)) ^ (c.n2 - cq.n2)) := by
          unfold elevPosForm; ring
    _ = elevPosForm c cq xq -
          C (cq.O : ℤ) * ∏ i : Fin 3, (X (.inr i) + X (.inl i) : MvPolynomial V3 ℤ) ^ c.deg i := by
          rw [hprod]

private theorem isForm_piecePosForm (cq : Cfg) (xq : ℕ) : IsForm (piecePosForm cq xq) cq.deg := by
  intro m hm i
  rw [mem_support_iff, piecePosForm, coeff_sum] at hm
  by_contra hne
  apply hm
  refine sum_eq_zero fun k _ => ?_
  rw [coeff_C_mul, coeff_monomial]
  split_ifs with h
  · subst h
    simp only [mono_inl, mono_inr] at hne
    exact absurd (Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (k i).isLt)) hne
  · ring

private theorem isForm_elevPosForm (c cq : Cfg) (xq : ℕ)
    (h0p : 0 < cq.n0) (h0 : cq.n0 ≤ c.n0)
    (h1p : 0 < cq.n1) (h1 : cq.n1 ≤ c.n1)
    (h2p : 0 < cq.n2) (h2 : cq.n2 ≤ c.n2) :
    IsForm (elevPosForm c cq xq) c.deg := by
  refine ((((isForm_piecePosForm cq xq).mul ((hom_side 0).pow (c.n0 - cq.n0))).mul
    ((hom_side 1).pow (c.n1 - cq.n1))).mul ((hom_side 2).pow (c.n2 - cq.n2))).congr ?_
  funext i
  have hpi : ∀ (j : Fin 3) (n : ℕ), ((n • Pi.single j (1 : ℕ)) : Fin 3 → ℕ) i =
      if i = j then n else 0 := fun j n => by
    simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  simp only [Pi.add_apply, hpi]
  fin_cases i <;> simp [Cfg.deg] <;> omega

private theorem coeff_mul_nonneg {p q : MvPolynomial V3 ℤ}
    (hp : ∀ m, 0 ≤ p.coeff m) (hq : ∀ m, 0 ≤ q.coeff m) (m : V3 →₀ ℕ) :
    0 ≤ (p * q).coeff m := by
  rw [coeff_mul]
  exact sum_nonneg fun _ _ => mul_nonneg (hp _) (hq _)

private theorem coeff_pow_nonneg {p : MvPolynomial V3 ℤ} (hp : ∀ m, 0 ≤ p.coeff m) :
    ∀ n m, 0 ≤ (p ^ n).coeff m
  | 0, m => by
    rw [pow_zero, coeff_one]
    split_ifs <;> norm_num
  | n + 1, m => by
    rw [pow_succ]
    exact coeff_mul_nonneg (coeff_pow_nonneg hp n) hp m

private theorem coeff_side_nonneg (i : Fin 3) (m : V3 →₀ ℕ) :
    0 ≤ (X (.inr i) + X (.inl i) : MvPolynomial V3 ℤ).coeff m := by
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_X]
  have h1 : (0 : ℤ) ≤ if Finsupp.single (.inr i) 1 = m then 1 else 0 := by
    split_ifs <;> norm_num
  have h2 : (0 : ℤ) ≤ if Finsupp.single (.inl i) 1 = m then 1 else 0 := by
    split_ifs <;> norm_num
  omega

private theorem coeff_elevPosForm_nonneg (c cq : Cfg) (xq : ℕ) (m : V3 →₀ ℕ) :
    0 ≤ (elevPosForm c cq xq).coeff m := by
  have hpp : ∀ m', 0 ≤ (piecePosForm cq xq).coeff m' := fun m' => by
    rw [piecePosForm, coeff_sum]
    refine sum_nonneg fun k _ => ?_
    rw [coeff_C_mul, coeff_monomial]
    split_ifs
    · rw [mul_one]
      refine mul_nonneg (Nat.cast_nonneg _) ?_
      rw [Fin.prod_univ_three]; positivity
    · norm_num
  exact coeff_mul_nonneg
    (coeff_mul_nonneg
      (coeff_mul_nonneg hpp (coeff_pow_nonneg (coeff_side_nonneg 0) _))
      (coeff_pow_nonneg (coeff_side_nonneg 1) _))
    (coeff_pow_nonneg (coeff_side_nonneg 2) _) m

private theorem eval_one_elevPosForm_le (c cq : Cfg) (xq : ℕ) (hok : cq.Ok xq)
    (h0p : 0 < cq.n0) (h0 : cq.n0 ≤ c.n0)
    (h1p : 0 < cq.n1) (h1 : cq.n1 ≤ c.n1)
    (h2p : 0 < cq.n2) (h2 : cq.n2 ≤ c.n2) :
    eval (fun _ => (1 : ℤ)) (elevPosForm c cq xq) ≤
      ((2 ^ (cq.B + 1) * 2 ^ (c.deg 0 + c.deg 1 + c.deg 2) : ℕ) : ℤ) := by
  rw [elevPosForm, eval_mul, eval_mul, eval_mul, eval_pow, eval_pow, eval_pow,
    eval_add, eval_add, eval_add, eval_X, eval_X, eval_X, eval_X, eval_X, eval_X,
    piecePosForm, eval_sum]
  have hps : ∑ k : (i : Fin 3) → Fin (cq.deg i + 1),
      eval (fun _ => (1 : ℤ)) (C ((cq.field xq (cq.idx fun i => k i) : ℤ) *
        ∏ i, ((cq.deg i).choose (k i) : ℤ)) * monomial (mono cq.deg fun i => k i) 1) ≤
      ((2 ^ (cq.B + 1) : ℕ) : ℤ) * ((2 ^ (cq.deg 0 + cq.deg 1 + cq.deg 2) : ℕ) : ℤ) := by
    have h1d : ∀ d : ℕ, ∑ j : Fin (d + 1), ((d.choose j : ℕ) : ℤ) = ((2 ^ d : ℕ) : ℤ) := fun d => by
      rw [Fin.sum_univ_eq_sum_range (fun j => ((d.choose j : ℕ) : ℤ))]
      exact_mod_cast Nat.sum_range_choose d
    have hsum_ch : ∑ k : (i : Fin 3) → Fin (cq.deg i + 1),
        ∏ i : Fin 3, ((cq.deg i).choose (k i) : ℤ) =
        ((2 ^ (cq.deg 0 + cq.deg 1 + cq.deg 2) : ℕ) : ℤ) := by
      let e : ((i : Fin 3) → Fin (cq.deg i + 1)) ≃
          Fin (cq.deg 0 + 1) × Fin (cq.deg 1 + 1) × Fin (cq.deg 2 + 1) :=
        { toFun := fun k => (k 0, k 1, k 2)
          invFun := fun p i => match i with | 0 => p.1 | 1 => p.2.1 | 2 => p.2.2
          left_inv := fun k => by funext i; fin_cases i <;> rfl
          right_inv := fun ⟨_, _, _⟩ => rfl }
      rw [Fintype.sum_equiv e _ (fun p => ((cq.deg 0).choose p.1 : ℤ) *
          ((cq.deg 1).choose p.2.1 : ℤ) * ((cq.deg 2).choose p.2.2 : ℤ))
        (fun k => by rw [Fin.prod_univ_three]; rfl)]
      simp only [Fintype.sum_prod_type, ← mul_sum, ← sum_mul, h1d]
      push_cast; rw [pow_add, pow_add]
    rw [← hsum_ch, mul_sum]
    refine sum_le_sum fun k _ => ?_
    simp only [eval_mul, eval_C, eval_monomial, one_pow, Finsupp.prod,
      Finset.prod_const_one, mul_one]
    have hcpos : 0 ≤ ∏ i : Fin 3, ((cq.deg i).choose (k i) : ℤ) := by
      rw [Fin.prod_univ_three]; positivity
    refine mul_le_mul_of_nonneg_right ?_ hcpos
    exact_mod_cast hok.2 (cq.idx fun i => k i)
  have h2nn : (0 : ℤ) ≤ (1 + 1) ^ (c.n0 - cq.n0) * (1 + 1) ^ (c.n1 - cq.n1) *
      (1 + 1) ^ (c.n2 - cq.n2) := by positivity
  calc (∑ k : (i : Fin 3) → Fin (cq.deg i + 1),
          eval (fun _ => (1 : ℤ)) (C ((cq.field xq (cq.idx fun i => k i) : ℤ) *
            ∏ i, ((cq.deg i).choose (k i) : ℤ)) * monomial (mono cq.deg fun i => k i) 1)) *
          (1 + 1) ^ (c.n0 - cq.n0) * (1 + 1) ^ (c.n1 - cq.n1) * (1 + 1) ^ (c.n2 - cq.n2)
      = (∑ k : (i : Fin 3) → Fin (cq.deg i + 1),
          eval (fun _ => (1 : ℤ)) (C ((cq.field xq (cq.idx fun i => k i) : ℤ) *
            ∏ i, ((cq.deg i).choose (k i) : ℤ)) * monomial (mono cq.deg fun i => k i) 1)) *
          ((1 + 1) ^ (c.n0 - cq.n0) * (1 + 1) ^ (c.n1 - cq.n1) *
            (1 + 1) ^ (c.n2 - cq.n2)) := by ring
    _ ≤ (((2 ^ (cq.B + 1) : ℕ) : ℤ) * ((2 ^ (cq.deg 0 + cq.deg 1 + cq.deg 2) : ℕ) : ℤ)) *
          ((1 + 1) ^ (c.n0 - cq.n0) * (1 + 1) ^ (c.n1 - cq.n1) *
            (1 + 1) ^ (c.n2 - cq.n2)) := mul_le_mul_of_nonneg_right hps h2nn
    _ = ((2 ^ (cq.B + 1) * 2 ^ (c.deg 0 + c.deg 1 + c.deg 2) : ℕ) : ℤ) := by
          have hd : c.deg 0 + c.deg 1 + c.deg 2 =
              (cq.deg 0 + cq.deg 1 + cq.deg 2) +
                ((c.n0 - cq.n0) + (c.n1 - cq.n1) + (c.n2 - cq.n2)) := by
            simp [Cfg.deg]; omega
          rw [hd]; push_cast; simp only [pow_add]; ring

private theorem sum_pow_lt (B : ℕ) (L : List ℕ) (hL : ∀ a ∈ L, a < B) :
    ∑ j ∈ range L.length, L.getD j 0 * B ^ j < B ^ L.length := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have ha : a < B := hL a (by simp)
    have hS : ∑ j ∈ range L.length, L.getD j 0 * B ^ j < B ^ L.length :=
      ih fun x hx => hL x (by simp [hx])
    rw [List.length_cons, sum_range_succ']
    simp only [pow_zero, mul_one, List.getD_cons_zero, List.getD_cons_succ, pow_succ]
    have hfac : ∑ j ∈ range L.length, L.getD j 0 * (B ^ j * B) =
        (∑ j ∈ range L.length, L.getD j 0 * B ^ j) * B := by
      rw [sum_mul]; exact sum_congr rfl fun j _ => by ring
    rw [hfac]
    nlinarith

private theorem dig_pack_nat (W : ℕ) (L : List ℕ) (hL : ∀ a ∈ L, a < 2 ^ W) :
    ∀ {p : ℕ}, p < L.length →
      dig W (∑ j ∈ range L.length, L.getD j 0 * (2 ^ W) ^ j) p = L.getD p 0 := by
  induction L with
  | nil => intro p hp; simp at hp
  | cons a L ih =>
    intro p hp
    have ha : a < 2 ^ W := hL a (by simp)
    have htail : ∀ x ∈ L, x < 2 ^ W := fun x hx => hL x (by simp [hx])
    set S := ∑ j ∈ range L.length, L.getD j 0 * (2 ^ W) ^ j
    have heq : ∑ j ∈ range (a :: L).length, (a :: L).getD j 0 * (2 ^ W) ^ j = a + 2 ^ W * S := by
      rw [List.length_cons, sum_range_succ']
      simp only [pow_zero, mul_one, List.getD_cons_zero, List.getD_cons_succ, S, mul_sum]
      rw [add_comm]
      exact congrArg₂ (· + ·) rfl (sum_congr rfl fun j _ => by rw [pow_succ]; ring)
    rw [heq]
    cases p with
    | zero =>
      simp only [dig, mul_zero, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt ha, List.getD_cons_zero]
    | succ p =>
      rw [show p + 1 = 1 + p by omega, ← dig_div_mul W 1 _ p, Nat.mul_one,
        Nat.add_mul_div_left _ _ (Nat.two_pow_pos W),
        Nat.div_eq_of_lt ha, Nat.zero_add, ih htail (by simpa using hp),
        show 1 + p = p + 1 by omega, List.getD_cons_succ]

private theorem eval_elevPosForm (c cq : Cfg) (We xq : ℕ)
    (h0p : 0 < cq.n0) (h0 : cq.n0 ≤ 64)
    (h1p : 0 < cq.n1) (h1 : cq.n1 ≤ 64)
    (h2p : 0 < cq.n2) (h2 : cq.n2 ≤ 64) :
    eval (pt ((2 ^ (We * (c.n1 * c.n2)) : ℕ) : ℤ) ((2 ^ (We * c.n2) : ℕ) : ℤ)
      ((2 ^ We : ℕ) : ℤ)) (elevPosForm c cq xq) = (elevPieceNat c cq We xq : ℤ) := by
  set s2 := We
  set s1 := We * c.n2
  set s0 := We * (c.n1 * c.n2)
  set xtrim := xq % 2 ^ (cq.W * cq.N)
  have hxtrim_lt : xtrim < 2 ^ (cq.W * (cq.n1 * cq.n2) * cq.n0) := by
    have : cq.W * (cq.n1 * cq.n2) * cq.n0 = cq.W * cq.N := by simp [Cfg.N]; ring
    rw [this]; exact Nat.mod_lt xq (Nat.two_pow_pos _)
  have hpiece : eval (pt ((2 ^ s0 : ℕ) : ℤ) ((2 ^ s1 : ℕ) : ℤ) ((2 ^ s2 : ℕ) : ℤ))
        (piecePosForm cq xq) =
      (packAxis0 cq.W cq.n1 cq.n2 s0 s1 s2 (binoms (cq.n1 - 1)) (binoms (cq.n2 - 1))
        6 cq.n0 xtrim (binoms (cq.n0 - 1)) : ℤ) := by
    have hn0' : cq.n0 ≤ 2 ^ 6 := by norm_num; exact h0
    rw [packAxis0_eq cq.W cq.n1 cq.n2 s0 s1 s2 _ _ h1 h2 6 cq.n0 xtrim _ hn0' hxtrim_lt]
    rw [piecePosForm, eval_sum]
    push_cast
    have heq_f : ∀ k : (i : Fin 3) → Fin (cq.deg i + 1),
        eval (pt ((2 : ℤ) ^ s0) ((2 : ℤ) ^ s1) ((2 : ℤ) ^ s2))
          (C ((cq.field xq (cq.idx fun i => k i) : ℤ) *
            ∏ i, ((cq.deg i).choose (k i) : ℤ)) * monomial (mono cq.deg fun i => k i) 1) =
        (dig cq.W xtrim (((k 0 : ℕ) * cq.n1 + (k 1 : ℕ)) * cq.n2 + (k 2 : ℕ)) : ℤ) *
          (((binoms (cq.n0 - 1)).getD (k 0) 0 : ℤ) *
           ((binoms (cq.n1 - 1)).getD (k 1) 0 : ℤ) *
           ((binoms (cq.n2 - 1)).getD (k 2) 0 : ℤ)) *
          ((2 : ℤ) ^ s0) ^ (k 0 : ℕ) * ((2 : ℤ) ^ s1) ^ (k 1 : ℕ) *
          ((2 : ℤ) ^ s2) ^ (k 2 : ℕ) := by
      intro k
      have hk0 : (k 0 : ℕ) ≤ cq.n0 - 1 := Nat.lt_succ_iff.mp (k 0).isLt
      have hk1 : (k 1 : ℕ) ≤ cq.n1 - 1 := Nat.lt_succ_iff.mp (k 1).isLt
      have hk2 : (k 2 : ℕ) ≤ cq.n2 - 1 := Nat.lt_succ_iff.mp (k 2).isLt
      have hidx_lt : ((k 0 : ℕ) * cq.n1 + (k 1 : ℕ)) * cq.n2 + (k 2 : ℕ) < cq.N := by
        have hv : cq.Valid fun i => (k i : ℕ) := fun i => Nat.lt_succ_iff.mp (k i).isLt
        obtain ⟨a0, a1, a2⟩ := deg_lt ⟨h0p, h1p, h2p⟩ hv
        exact idx_lt a0 a1 a2
      have hdg : dig cq.W xtrim (((k 0 : ℕ) * cq.n1 + (k 1 : ℕ)) * cq.n2 + (k 2 : ℕ)) =
          cq.field xq (cq.idx fun i => k i) := by
        simpa [xtrim, Cfg.idx, Cfg.field, fld, dig] using
          dig_mod_mul_lt (W := cq.W) (q := xq) hidx_lt
      rw [eval_mul, eval_C, eval_monomial, hdg, binoms_getD hk0, binoms_getD hk1, binoms_getD hk2,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      simp only [one_mul, Fintype.prod_sum_type, pt, Sum.elim_inl, Sum.elim_inr,
        mono_inl, mono_inr, one_pow, Finset.prod_const_one, mul_one, Fin.prod_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, Cfg.deg]
      ring
    rw [sum_congr rfl fun k _ => heq_f k]
    have heq0 : cq.deg 0 + 1 = cq.n0 := by simp [Cfg.deg]; omega
    have heq1 : cq.deg 1 + 1 = cq.n1 := by simp [Cfg.deg]; omega
    have heq2 : cq.deg 2 + 1 = cq.n2 := by simp [Cfg.deg]; omega
    let e : ((i : Fin 3) → Fin (cq.deg i + 1)) ≃ Fin cq.n0 × Fin cq.n1 × Fin cq.n2 :=
      { toFun := fun k => (⟨k 0, by omega⟩, ⟨k 1, by omega⟩, ⟨k 2, by omega⟩)
        invFun := fun p i => match i with
          | 0 => ⟨p.1.1, by omega⟩
          | 1 => ⟨p.2.1.1, by omega⟩
          | 2 => ⟨p.2.2.1, by omega⟩
        left_inv := fun k => by funext i; fin_cases i <;> rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    refine (Fintype.sum_equiv e _ (fun p : Fin cq.n0 × Fin cq.n1 × Fin cq.n2 =>
      (dig cq.W xtrim ((p.1.1 * cq.n1 + p.2.1.1) * cq.n2 + p.2.2.1) : ℤ) *
        (((binoms (cq.n0 - 1)).getD p.1.1 0 : ℤ) *
         ((binoms (cq.n1 - 1)).getD p.2.1.1 0 : ℤ) *
         ((binoms (cq.n2 - 1)).getD p.2.2.1 0 : ℤ)) *
        ((2 : ℤ) ^ s0) ^ p.1.1 * ((2 : ℤ) ^ s1) ^ p.2.1.1 *
        ((2 : ℤ) ^ s2) ^ p.2.2.1) fun _ => rfl).trans ?_
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    let f : ℕ → ℕ → ℕ → ℤ := fun a b l =>
      (dig cq.W xtrim ((a * cq.n1 + b) * cq.n2 + l) : ℤ) *
        (((binoms (cq.n0 - 1)).getD a 0 : ℤ) *
         ((binoms (cq.n1 - 1)).getD b 0 : ℤ) *
         ((binoms (cq.n2 - 1)).getD l 0 : ℤ)) *
        ((2 : ℤ) ^ s0) ^ a * ((2 : ℤ) ^ s1) ^ b * ((2 : ℤ) ^ s2) ^ l
    change (∑ a : Fin cq.n0, ∑ b : Fin cq.n1, ∑ l : Fin cq.n2, f a b l) =
      ∑ a ∈ range cq.n0, ∑ b ∈ range cq.n1, ∑ l ∈ range cq.n2, f a b l
    calc (∑ a : Fin cq.n0, ∑ b : Fin cq.n1, ∑ l : Fin cq.n2, f a b l)
        = ∑ a : Fin cq.n0, ∑ b : Fin cq.n1, ∑ l ∈ range cq.n2, f a b l :=
          sum_congr rfl fun a _ => sum_congr rfl fun b _ =>
            Fin.sum_univ_eq_sum_range (fun l => f a b l) cq.n2
      _ = ∑ a : Fin cq.n0, ∑ b ∈ range cq.n1, ∑ l ∈ range cq.n2, f a b l :=
          sum_congr rfl fun a _ =>
            Fin.sum_univ_eq_sum_range (fun b => ∑ l ∈ range cq.n2, f a b l) cq.n1
      _ = ∑ a ∈ range cq.n0, ∑ b ∈ range cq.n1, ∑ l ∈ range cq.n2, f a b l :=
          Fin.sum_univ_eq_sum_range
            (fun a => ∑ b ∈ range cq.n1, ∑ l ∈ range cq.n2, f a b l) cq.n0
  rw [elevPosForm, eval_mul, eval_mul, eval_mul, eval_pow, eval_pow, eval_pow,
    eval_add, eval_add, eval_add, eval_X, eval_X, eval_X, eval_X, eval_X, eval_X,
    hpiece, elevPieceNat]
  simp only [pt, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    bindNat_eq, bindListNat_eq, sub_shl_mod, mul1p2Nat_eq, s0, s1, s2, xtrim]
  push_cast; ring

private theorem evR_elevForm (c cq : Cfg) (xq : ℕ) (z : Fin 3 → ℝ) :
    evR z (elevForm c cq xq) =
      eval z (bernsteinExpansion cq.deg fun k => (cq.decode xq k : ℝ)) := by
  have hev_side : ∀ i : Fin 3,
      evR z (X (.inr i) + X (.inl i) : MvPolynomial V3 ℤ) = 1 := fun i => by
    simp [evR, ptR]
  rw [elevForm, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow,
    hev_side 0, hev_side 1, hev_side 2, one_pow, one_pow, one_pow, mul_one, mul_one, mul_one]
  rw [pieceForm, map_sum, eval_bernsteinExpansion_eq]
  refine sum_congr rfl fun k _ => ?_
  rw [evR, coe_eval₂Hom, eval₂_mul, eval₂_C, eval₂_monomial,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [eq_intCast, map_one, one_mul, map_mul, map_natCast,
    Fintype.prod_sum_type, ptR, Sum.elim_inl, Sum.elim_inr, mono_inl, mono_inr,
    Fin.prod_univ_three, bernsteinPolynomial, Polynomial.eval_mul, Polynomial.eval_natCast,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_one]
  ring

private theorem elevSumOK_eval {c : Cfg} (hn : 0 < c.n0 ∧ 0 < c.n1 ∧ 0 < c.n2)
    {extra We x : ℕ} {qs : List (Cfg × ℕ)}
    (hqok : ∀ q ∈ qs, q.1.Ok q.2)
    (helev : elevSumOK c extra We x qs = true)
    (z : Fin 3 → ℝ) (hzI : ∀ i, z i ∈ Set.Icc 0 1) :
    ((2 ^ extra : ℕ) : ℝ) * eval z (bernsteinExpansion c.deg fun k => (c.decode x k : ℝ)) ≤
      (qs.map fun q =>
        eval z (bernsteinExpansion q.1.deg fun k => (q.1.decode q.2 k : ℝ))).sum := by
  simp only [elevSumOK, bindNat_eq, bindListNat_eq, elevSumPiecesNat_eq, zero_add, p2_eq,
    Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, sub_div_mul_mod, Bool.and_eq_true,
    decide_eq_true_eq, Nat.ble_eq] at helev
  obtain ⟨⟨⟨⟨⟨⟨hWe, hc0le⟩, hc1le⟩, hc2le⟩, hshapes⟩, hL1⟩, hchk⟩ := helev
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, Nat.ble_eq] at hshapes
  obtain ⟨n0, n1, n2⟩ := hn
  set d0 := c.n0 - 1
  set d1 := c.n1 - 1
  set d2 := c.n2 - 1
  set L : MvPolynomial V3 ℤ := (qs.map fun q => elevForm c q.1 q.2).sum
  set Lpos : MvPolynomial V3 ℤ := (qs.map fun q => elevPosForm c q.1 q.2).sum
  set Osum : ℕ := (qs.map fun q => q.1.O).sum
  set Epos : ℕ := (qs.map fun q => elevPieceNat c q.1 We q.2).sum
  have hsh : ∀ q ∈ qs, 0 < q.1.n0 ∧ q.1.n0 ≤ c.n0 ∧ 0 < q.1.n1 ∧ q.1.n1 ≤ c.n1 ∧
      0 < q.1.n2 ∧ q.1.n2 ≤ c.n2 := fun q hq => by
    have hs := hshapes q hq
    exact ⟨hs.1.1.1.1.1, hs.1.1.1.1.2, hs.1.1.1.2, hs.1.1.2, hs.1.2, hs.2⟩
  have hLpos_form : IsForm Lpos c.deg := by
    have : ∀ l : List (Cfg × ℕ),
        (∀ q ∈ l, 0 < q.1.n0 ∧ q.1.n0 ≤ c.n0 ∧ 0 < q.1.n1 ∧ q.1.n1 ≤ c.n1 ∧
          0 < q.1.n2 ∧ q.1.n2 ≤ c.n2) →
        IsForm (l.map fun q => elevPosForm c q.1 q.2).sum c.deg := by
      intro l hl
      induction l with
      | nil => intro m hm; simp at hm
      | cons q l ih =>
        obtain ⟨h0p, h0, h1p, h1, h2p, h2⟩ := hl q (by simp)
        exact (isForm_elevPosForm c q.1 q.2 h0p h0 h1p h1 h2p h2).add
          (ih fun r hr => hl r (by simp [hr]))
    exact this qs hsh
  have hLpos_nn : ∀ m, 0 ≤ Lpos.coeff m := by
    have : ∀ l : List (Cfg × ℕ), ∀ m, 0 ≤ ((l.map fun q => elevPosForm c q.1 q.2).sum).coeff m := by
      intro l m
      induction l with
      | nil => simp
      | cons q l ih =>
        simp only [List.map_cons, List.sum_cons, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
        exact add_nonneg (coeff_elevPosForm_nonneg c q.1 q.2 m) ih
    exact this qs
  have hL_sub : L = Lpos -
      C (Osum : ℤ) * ∏ i : Fin 3, (X (.inr i) + X (.inl i) : MvPolynomial V3 ℤ) ^ c.deg i := by
    have : ∀ l : List (Cfg × ℕ),
        (∀ q ∈ l, 0 < q.1.n0 ∧ q.1.n0 ≤ c.n0 ∧ 0 < q.1.n1 ∧ q.1.n1 ≤ c.n1 ∧
          0 < q.1.n2 ∧ q.1.n2 ≤ c.n2) →
        (l.map fun q => elevForm c q.1 q.2).sum =
          (l.map fun q => elevPosForm c q.1 q.2).sum -
            C (((l.map fun q => q.1.O).sum : ℕ) : ℤ) *
              ∏ i : Fin 3, (X (.inr i) + X (.inl i) : MvPolynomial V3 ℤ) ^ c.deg i := by
      intro l hl
      induction l with
      | nil => simp
      | cons q l ih =>
        obtain ⟨h0p, h0, h1p, h1, h2p, h2⟩ := hl q (by simp)
        simp only [List.map_cons, List.sum_cons, elevForm_eq_sub c q.1 q.2 h0p h0 h1p h1 h2p h2,
          ih fun r hr => hl r (by simp [hr]), Nat.cast_add, map_add]
        ring
    exact this qs hsh
  have hEpos_eq : (Epos : ℤ) =
      ∑ m ∈ Lpos.support, Lpos.coeff m * ((2 ^ We : ℕ) : ℤ) ^ c.idx (fun i => m (.inl i)) := by
    have hev : (Epos : ℤ) =
        eval (pt ((2 ^ (We * (c.n1 * c.n2)) : ℕ) : ℤ) ((2 ^ (We * c.n2) : ℕ) : ℤ)
          ((2 ^ We : ℕ) : ℤ)) Lpos := by
      rw [show Lpos = (qs.map fun q => elevPosForm c q.1 q.2).sum from rfl,
        map_list_sum, List.map_map, show Epos = (qs.map fun q => elevPieceNat c q.1 We q.2).sum
          from rfl, Nat.cast_list_sum, List.map_map]
      congr 1
      refine List.map_congr_left fun q hq => ?_
      obtain ⟨h0p, h0, h1p, h1, h2p, h2⟩ := hsh q hq
      exact (eval_elevPosForm c q.1 We q.2 h0p (h0.trans hc0le) h1p (h1.trans hc1le)
        h2p (h2.trans hc2le)).symm
    rw [hev, eval_eq']
    refine sum_congr rfl fun m _ => ?_
    congr 1
    rw [Fintype.prod_sum_type, Fin.prod_univ_three]
    simp only [pt, Sum.elim_inl, Sum.elim_inr, one_pow, Finset.prod_const_one, mul_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Fin.isValue, Cfg.idx]
    push_cast
    simp only [← pow_mul, ← pow_add]
    congr 1; ring
  have hLpos_sum_lt : ∑ m ∈ Lpos.support, Lpos.coeff m < ((2 ^ We : ℕ) : ℤ) := by
    have hsum_le : ∀ l : List (Cfg × ℕ),
        (∀ q ∈ l, q.1.Ok q.2) →
        (∀ q ∈ l, 0 < q.1.n0 ∧ q.1.n0 ≤ c.n0 ∧ 0 < q.1.n1 ∧ q.1.n1 ≤ c.n1 ∧
          0 < q.1.n2 ∧ q.1.n2 ≤ c.n2) →
        eval (fun _ => (1 : ℤ)) (l.map fun q => elevPosForm c q.1 q.2).sum ≤
          (((l.map fun q => 2 ^ (q.1.B + 1) * 2 ^ (d0 + d1 + d2)).sum : ℕ) : ℤ) := by
      intro l hok hl
      induction l with
      | nil => simp
      | cons q l ih =>
        obtain ⟨h0p, h0, h1p, h1, h2p, h2⟩ := hl q (by simp)
        simp only [List.map_cons, List.sum_cons, map_add, Nat.cast_add]
        exact add_le_add
          (eval_one_elevPosForm_le c q.1 q.2 (hok q (by simp)) h0p h0 h1p h1 h2p h2)
          (ih (fun r hr => hok r (by simp [hr])) (fun r hr => hl r (by simp [hr])))
    have hev1 : ∑ m ∈ Lpos.support, Lpos.coeff m = eval (fun _ => (1 : ℤ)) Lpos := by
      rw [eval_eq']
      exact sum_congr rfl fun m _ => by simp
    rw [hev1]
    exact lt_of_le_of_lt (hsum_le qs hqok hsh) (by exact_mod_cast hL1)
  let g : (V3 →₀ ℕ) → ℕ := fun m => c.idx fun i => m (.inl i)
  have hle_deg : ∀ m ∈ Lpos.support, ∀ i, m (.inl i) ≤ c.deg i := fun m hm i => by
    have := hLpos_form m hm i; omega
  have hg : ∀ m ∈ Lpos.support, g m ∈ range c.N := fun m hm => by
    obtain ⟨a0, a1, a2⟩ := deg_lt ⟨n0, n1, n2⟩ (hle_deg m hm)
    exact mem_range.2 (idx_lt a0 a1 a2)
  let Lc : List ℕ :=
    (List.range c.N).map fun p => (∑ m ∈ Lpos.support with g m = p, Lpos.coeff m).toNat
  have hLc_cast : ∀ p < c.N, (Lc.getD p 0 : ℤ) = ∑ m ∈ Lpos.support with g m = p, Lpos.coeff m :=
    fun p hp => by
      have hnn : 0 ≤ ∑ m ∈ Lpos.support with g m = p, Lpos.coeff m :=
        sum_nonneg fun m _ => hLpos_nn m
      simp [Lc, List.getD_eq_getElem?_getD, List.getElem?_range hp, Int.toNat_of_nonneg hnn]
  have hLc_lt : ∀ a ∈ Lc, a < 2 ^ We := fun a ha => by
    simp only [Lc, List.mem_map, List.mem_range] at ha
    obtain ⟨p, -, rfl⟩ := ha
    have hnn : 0 ≤ ∑ m ∈ Lpos.support with g m = p, Lpos.coeff m :=
      sum_nonneg fun m _ => hLpos_nn m
    have hle : ∑ m ∈ Lpos.support with g m = p, Lpos.coeff m < ((2 ^ We : ℕ) : ℤ) :=
      lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun m _ _ => hLpos_nn m)
        hLpos_sum_lt
    exact_mod_cast (Int.toNat_of_nonneg hnn ▸ hle)
  have hlen : Lc.length = c.N := by simp [Lc]
  have hEpos_pack : Epos = ∑ j ∈ range Lc.length, Lc.getD j 0 * (2 ^ We) ^ j := by
    have hZ : (Epos : ℤ) = ((∑ j ∈ range Lc.length, Lc.getD j 0 * (2 ^ We) ^ j : ℕ) : ℤ) := by
      rw [hEpos_eq, ← sum_fiberwise_of_maps_to hg, hlen]
      push_cast
      refine sum_congr rfl fun p hp => ?_
      rw [hLc_cast p (mem_range.1 hp), sum_mul]
      exact sum_congr rfl fun m hm => by
        change Lpos.coeff m * (2 ^ We) ^ g m = _
        rw [(mem_filter.1 hm).2]
    exact_mod_cast hZ
  have hEpos_lt : Epos < 2 ^ (We * (c.n1 * c.n2) * c.n0) := by
    have hlt := sum_pow_lt (2 ^ We) Lc hLc_lt
    rw [← hEpos_pack, hlen] at hlt
    have : (2 ^ We) ^ c.N = 2 ^ (We * (c.n1 * c.n2) * c.n0) := by
      rw [← pow_mul]; congr 1; simp [Cfg.N]; ring
    rwa [this] at hlt
  have hxtrim_lt : x % 2 ^ (c.W * c.N) < 2 ^ (c.W * (c.n1 * c.n2) * c.n0) := by
    have : c.W * (c.n1 * c.n2) * c.n0 = c.W * c.N := by simp [Cfg.N]; ring
    rw [this]; exact Nat.mod_lt x (Nat.two_pow_pos _)
  have hEtrim_eq : Epos % 2 ^ (We * c.N) = Epos := by
    have h : We * c.N = We * (c.n1 * c.n2) * c.n0 := by simp [Cfg.N]; ring
    exact Nat.mod_eq_of_lt (h ▸ hEpos_lt)
  rw [hEtrim_eq] at hchk
  have hpt : ∀ k : (i : Fin 3) → Fin (c.deg i + 1),
      (c.decode x (fun i => k i) : ℝ) * ((2 ^ extra : ℕ) : ℝ) *
          (∏ i, ((c.deg i).choose (k i) : ℝ)) ≤
        (L.coeff (mono c.deg fun i => k i) : ℝ) := by
    intro k
    have hk : c.Valid fun i => k i := fun i => Nat.lt_succ_iff.mp (k i).isLt
    have hidx : c.idx (fun i => k i) < c.N := by
      obtain ⟨a0, a1, a2⟩ := deg_lt ⟨n0, n1, n2⟩ hk
      exact idx_lt a0 a1 a2
    have hk0 : (k 0 : ℕ) < c.n0 := by have := hk 0; simp [Cfg.deg] at this; omega
    have hk1 : (k 1 : ℕ) < c.n1 := by have := hk 1; simp [Cfg.deg] at this; omega
    have hk2 : (k 2 : ℕ) < c.n2 := by have := hk 2; simp [Cfg.deg] at this; omega
    have hn0' : c.n0 ≤ 2 ^ 6 := by norm_num; exact hc0le
    have hR := checkElev0_spec We c.W c.n1 c.n2 extra Osum c.O (binoms d1) (binoms d2)
      hc1le hc2le 6 c.n0 Epos (x % 2 ^ (c.W * c.N)) (binoms d0) hn0' hEpos_lt hxtrim_lt hchk
      (k 0) hk0 (k 1) hk1 (k 2) hk2
    dsimp only at hR
    have ei : c.idx (fun i => k i) = ((k 0 : ℕ) * c.n1 + (k 1 : ℕ)) * c.n2 + (k 2 : ℕ) := rfl
    rw [← ei, dig_mod_mul_lt hidx, binoms_getD (by omega : (k 0 : ℕ) ≤ d0),
      binoms_getD (by omega : (k 1 : ℕ) ≤ d1), binoms_getD (by omega : (k 2 : ℕ) ≤ d2)] at hR
    have hdig : (dig We Epos (c.idx fun i => k i) : ℤ) =
        Lpos.coeff (mono c.deg fun i => k i) := by
      rw [hEpos_pack, dig_pack_nat We Lc hLc_lt (by rw [hlen]; exact hidx), hLc_cast _ hidx]
      rw [sum_eq_single (mono c.deg fun i => k i)]
      · intro m hm hne
        obtain ⟨hm, hgm⟩ := mem_filter.1 hm
        exfalso; apply hne
        rw [eq_mono (hLpos_form m hm)]
        obtain ⟨a0, a1, a2⟩ := deg_lt ⟨n0, n1, n2⟩ (hle_deg m hm)
        obtain ⟨b0, b1, b2⟩ := deg_lt ⟨n0, n1, n2⟩ hk
        simp only [g, Cfg.idx] at hgm
        obtain ⟨e1, e2⟩ := radix_inj hgm a2 b2
        obtain ⟨e3, e4⟩ := radix_inj e1 a1 b1
        congr 1; funext i; fin_cases i <;> simp [e2, e3, e4]
      · intro hm
        rcases (mem_filter.not.1 hm |> not_and.1) with h
        by_cases hs' : mono c.deg (fun i => k i) ∈ Lpos.support
        · exact absurd rfl (h hs')
        · exact notMem_support_iff.1 hs'
    set bm : ℕ := d0.choose (k 0) * d1.choose (k 1) * d2.choose (k 2)
    have hL_coeff : L.coeff (mono c.deg fun i => k i) =
        Lpos.coeff (mono c.deg fun i => k i) - (Osum : ℤ) * (bm : ℤ) := by
      rw [hL_sub, ← sum_binom_mono c.deg, ← lcoeff_apply, map_sub, lcoeff_apply, lcoeff_apply,
        coeff_C_mul, coeff_sum]
      congr 2
      rw [sum_eq_single k]
      · rw [coeff_C_mul, coeff_monomial]
        simp [bm, d0, d1, d2, Cfg.deg, Fin.prod_univ_three]
      · intro k' _ hne
        rw [coeff_C_mul, coeff_monomial]
        split_ifs with heq
        · exfalso; apply hne; funext i
          have := DFunLike.congr_fun heq (.inl i)
          simp only [mono_inl] at this
          exact Fin.ext this
        · ring
      · intro h; exact absurd (mem_univ k) h
    have hZ : ((dig c.W x (c.idx fun i => k i) : ℕ) : ℤ) * (bm : ℤ) * ((2 ^ extra : ℕ) : ℤ) +
          (Osum : ℤ) * (bm : ℤ) ≤
        (dig We Epos (c.idx fun i => k i) : ℤ) +
          (c.O : ℤ) * (bm : ℤ) * ((2 ^ extra : ℕ) : ℤ) := by
      exact_mod_cast hR
    rw [hdig] at hZ
    have hint : c.decode x (fun i => k i) * ((2 ^ extra : ℕ) : ℤ) * (bm : ℤ) ≤
        L.coeff (mono c.deg fun i => k i) := by
      rw [hL_coeff]
      simp only [Cfg.decode, Cfg.field]
      change (((dig c.W x (c.idx fun i => k i) : ℕ) : ℤ) - (c.O : ℤ)) *
          ((2 ^ extra : ℕ) : ℤ) * (bm : ℤ) ≤ _
      linarith
    have hbmR : (bm : ℝ) = ∏ i, ((c.deg i).choose (k i) : ℝ) := by
      rw [Fin.prod_univ_three]; simp [bm, d0, d1, d2, Cfg.deg]
    rw [← hbmR]
    exact_mod_cast hint
  have hLform : IsForm L c.deg := by
    intro m hm i
    rw [hL_sub, mem_support_iff, ← lcoeff_apply, map_sub, lcoeff_apply, lcoeff_apply] at hm
    by_cases hp : Lpos.coeff m = 0
    · have hq : (C (Osum : ℤ) * ∏ j : Fin 3,
          (X (Sum.inr j) + X (Sum.inl j) : MvPolynomial V3 ℤ) ^ c.deg j).coeff m ≠ 0 := by
        intro h0; exact hm (by rw [hp, h0, sub_zero])
      rw [← sum_binom_mono c.deg, coeff_C_mul, coeff_sum] at hq
      by_contra hne
      apply hq
      refine mul_eq_zero_of_right _ (sum_eq_zero fun k _ => ?_)
      rw [coeff_C_mul, coeff_monomial]
      split_ifs with h
      · subst h
        simp only [mono_inl, mono_inr] at hne
        exact absurd (Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (k i).isLt)) hne
      · ring
    · exact hLpos_form m (mem_support_iff.2 hp) i
  have hRHS : (qs.map fun q =>
        eval z (bernsteinExpansion q.1.deg fun k => (q.1.decode q.2 k : ℝ))).sum =
      evR z L := by
    rw [show L = (qs.map fun q => elevForm c q.1 q.2).sum from rfl, map_list_sum, List.map_map]
    congr 1
    exact List.map_congr_left fun q _ => (evR_elevForm c q.1 q.2 z).symm
  rw [hRHS, evR_eq_sum, ← sum_mono hLform (fun m => (L.coeff m : ℝ) * ∏ s, ptR z s ^ m s)
    (fun m hm => by simp [hm]), eval_bernsteinExpansion_eq, mul_sum]
  refine sum_le_sum fun k _ => ?_
  have hprod_nn : 0 ≤ ∏ i : Fin 3, (z i) ^ (k i : ℕ) * (1 - z i) ^ (c.deg i - (k i : ℕ)) := by
    rw [Fin.prod_univ_three]
    exact mul_nonneg
      (mul_nonneg
        (mul_nonneg (pow_nonneg (hzI 0).1 _) (pow_nonneg (sub_nonneg.mpr (hzI 0).2) _))
        (mul_nonneg (pow_nonneg (hzI 1).1 _) (pow_nonneg (sub_nonneg.mpr (hzI 1).2) _)))
      (mul_nonneg (pow_nonneg (hzI 2).1 _) (pow_nonneg (sub_nonneg.mpr (hzI 2).2) _))
  have hbp : ∏ i : Fin 3, (bernsteinPolynomial ℝ (c.deg i) (k i)).eval (z i) =
      (∏ i : Fin 3, ((c.deg i).choose (k i) : ℝ)) *
        ∏ i : Fin 3, (z i) ^ (k i : ℕ) * (1 - z i) ^ (c.deg i - (k i : ℕ)) := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    simp only [bernsteinPolynomial, Polynomial.eval_mul, Polynomial.eval_natCast,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_one]
    ring
  have hptR : ∏ s, ptR z s ^ mono c.deg (fun i => k i) s =
      ∏ i : Fin 3, (z i) ^ (k i : ℕ) * (1 - z i) ^ (c.deg i - (k i : ℕ)) := by
    rw [Fintype.prod_sum_type, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => by simp [ptR]
  rw [hbp, hptR]
  calc ((2 ^ extra : ℕ) : ℝ) * ((c.decode x (fun i => k i) : ℝ) *
          ((∏ i, ((c.deg i).choose (k i) : ℝ)) *
            ∏ i, (z i) ^ (k i : ℕ) * (1 - z i) ^ (c.deg i - (k i : ℕ))))
      = ((c.decode x (fun i => k i) : ℝ) * ((2 ^ extra : ℕ) : ℝ) *
          (∏ i, ((c.deg i).choose (k i) : ℝ))) *
          ∏ i, (z i) ^ (k i : ℕ) * (1 - z i) ^ (c.deg i - (k i : ℕ)) := by ring
    _ ≤ (L.coeff (mono c.deg fun i => k i) : ℝ) *
          ∏ i, (z i) ^ (k i : ℕ) * (1 - z i) ^ (c.deg i - (k i : ℕ)) :=
        mul_le_mul_of_nonneg_right (hpt k) hprod_nn

/-! ## Master piece-split soundness theorem -/

/-- **Piece-split `FEx` soundness with native-degree elevation.** Each piece `q` is certified
on its own native `Cfg` via `bindFExScaled` and `okBFast`, the elevated nets sum above `x` via
`elevSumOK`, `G` is bounded above by `y`, and `check` accepts `t`. -/
theorem sound_FEx_elev_pieces {c : Cfg} (hc : c.Good)
    {P : List ℕ} (hP : ∀ p ∈ P, 0 < p) {i2 : ℕ}
    {shL shR extra We x y kg FG : ℕ}
    (ps : List (FEx × Cfg × List ℕ × ℕ × ℕ))
    (hp : ∀ q ∈ ps,
      bindFExScaled q.2.1 P i2 q.1 q.2.2.1 q.2.2.2.1 (shL + extra) shR q.2.2.2.2 = true)
    (hqB : ∀ q ∈ ps, okBFast q.2.1 q.2.2.2.2 = true)
    (helev : elevSumOK c extra We x (ps.map fun q => (q.2.1, q.2.2.2.2)) = true)
    (hx : okBFast c x = true) (hy : okBFast c y = true) {G : List Term}
    (hG : Terms.fits c G = true) (hbG : bindUpFast c y kg FG (Terms.conv c G) = true)
    (t : Tree) (hchk : check c t x y = true)
    (z : Fin 3 → ℝ) (hz : ∀ i, z i ∈ Set.Icc 0 1) (hz0 : 0 ≤ Terms.ev G z) :
    0 ≤ (ps.map fun q => (q.1.toEx P i2).ev P z).sum := by
  obtain ⟨n0, n1, n2, hrest⟩ := hc
  have hF : 0 < ∏ i, ((c.deg i).factorial : ℝ) := by
    rw [Fin.prod_univ_three]; positivity
  have hdivG : eval z (bernsteinExpansion c.deg
        fun k => (Terms.rt (Terms.conv c G) k : ℝ) / 2 ^ kg) =
      (∏ i, ((c.deg i).factorial : ℝ)) * Terms.ev G z / 2 ^ kg := by
    rw [← Terms.eval_bernsteinExpansion_rt ⟨n0, n1, n2, hrest⟩ hG z, eval_bernsteinExpansion_eq,
      eval_bernsteinExpansion_eq]
    simp only [div_eq_mul_inv, Finset.sum_mul]
    exact sum_congr rfl fun k _ => by ring
  have htree : 0 ≤ eval z (bernsteinExpansion c.deg fun k => (c.decode x k : ℝ)) :=
    check_sound_of_good ⟨n0, n1, n2, hrest⟩ t (Cfg.okB_spec (okB_of_Fast hx))
      (Cfg.okB_spec (okB_of_Fast hy))
      (fun k => (c.decode x k : ℝ))
      (fun k => (Terms.rt (Terms.conv c G) k : ℝ) / 2 ^ kg)
      (fun _ _ => le_rfl)
      (bindUp_spec ⟨n0, n1, n2, hrest⟩ (bindUp_of_Fast hbG)) hchk z hz
      (by rw [hdivG]; exact div_nonneg (mul_nonneg hF.le hz0) (by positivity))
  have hqok : ∀ q ∈ ps.map fun r => (r.2.1, r.2.2.2.2), q.1.Ok q.2 := by
    intro q hq
    simp only [List.mem_map] at hq
    obtain ⟨r, hr, rfl⟩ := hq
    exact Cfg.okB_spec (okB_of_Fast (hqB r hr))
  have hshapes : ∀ r ∈ ps, 0 < r.2.1.n0 ∧ 0 < r.2.1.n1 ∧ 0 < r.2.1.n2 := by
    intro r hr
    have h := helev
    simp only [elevSumOK, bindNat_eq, Bool.and_eq_true, List.all_eq_true,
      decide_eq_true_eq, Nat.ble_eq, List.mem_map] at h
    have hs := h.1.1.2 (r.2.1, r.2.2.2.2) ⟨r, hr, rfl⟩
    exact ⟨hs.1.1.1.1.1, hs.1.1.1.2, hs.1.2⟩
  have hup := elevSumOK_eval ⟨n0, n1, n2⟩ hqok helev z hz
  have hbound : (ps.map fun q =>
        eval z (bernsteinExpansion q.2.1.deg fun k => (q.2.1.decode q.2.2.2.2 k : ℝ))).sum ≤
      ((2 ^ (shL + extra) : ℕ) : ℝ) / ((2 ^ shR : ℕ) : ℝ) *
        (ps.map fun q => (q.1.toEx P i2).ev P z).sum := by
    rw [← List.sum_map_mul_left]
    clear hup helev htree hqok hdivG hchk hbG hG hy hx
    induction ps with
    | nil => simp
    | cons r rs ih =>
      simp only [List.map_cons, List.sum_cons]
      exact add_le_add
        (bindFExScaled_eval (hshapes r (by simp)) hP (hp r (by simp)) z hz)
        (ih (fun q hq => hp q (by simp [hq])) (fun q hq => hqB q (by simp [hq]))
          (fun q hq => hshapes q (by simp [hq])))
  rw [List.map_map] at hup
  have h0_le : 0 ≤ ((2 ^ (shL + extra) : ℕ) : ℝ) / ((2 ^ shR : ℕ) : ℝ) *
      (ps.map fun q => (q.1.toEx P i2).ev P z).sum :=
    (mul_nonneg (by positivity) htree).trans (hup.trans hbound)
  exact nonneg_of_mul_nonneg_right h0_le (by positivity)

/-! ## Two-level elevation: pieces into group nets, group nets into the root -/

/-- `elevSumOK` in two levels. The piece list `qs` is cut into groups `gs` (each with its own
packing width and net on the root grid `c`); every group's pieces sum above its net (with the
`2^extra` scale), and the group nets sum above the root `x` (with no scale). Same bound as one
`elevSumOK c extra _ x qs`, but each group is a separate kernel check. -/
theorem elevSumOK_groups_eval {c : Cfg} (hn : 0 < c.n0 ∧ 0 < c.n1 ∧ 0 < c.n2)
    {extra We x : ℕ} (gs : List (ℕ × ℕ × List (Cfg × ℕ)))
    (hqok : ∀ g ∈ gs, ∀ q ∈ g.2.2, q.1.Ok q.2)
    (hgel : ∀ g ∈ gs, elevSumOK c extra g.1 g.2.1 g.2.2 = true)
    (hgx : ∀ g ∈ gs, okBFast c g.2.1 = true)
    (helev : elevSumOK c 0 We x (gs.map fun g => (c, g.2.1)) = true)
    (z : Fin 3 → ℝ) (hzI : ∀ i, z i ∈ Set.Icc 0 1) :
    ((2 ^ extra : ℕ) : ℝ) * eval z (bernsteinExpansion c.deg fun k => (c.decode x k : ℝ)) ≤
      ((gs.map fun g => g.2.2).flatten.map fun q =>
        eval z (bernsteinExpansion q.1.deg fun k => (q.1.decode q.2 k : ℝ))).sum := by
  have hout := elevSumOK_eval hn (qs := gs.map fun g => (c, g.2.1))
    (fun q hq => by
      simp only [List.mem_map] at hq
      obtain ⟨g, hg, rfl⟩ := hq
      exact Cfg.okB_spec (okB_of_Fast (hgx g hg))) helev z hzI
  simp only [pow_zero, Nat.cast_one, one_mul, List.map_map] at hout
  have hin : ∀ l : List (ℕ × ℕ × List (Cfg × ℕ)), (∀ g ∈ l, g ∈ gs) →
      ((2 ^ extra : ℕ) : ℝ) * (l.map ((fun q : Cfg × ℕ =>
        eval z (bernsteinExpansion q.1.deg fun k => (q.1.decode q.2 k : ℝ))) ∘
          fun g => (c, g.2.1))).sum ≤
      ((l.map fun g => g.2.2).flatten.map fun q =>
        eval z (bernsteinExpansion q.1.deg fun k => (q.1.decode q.2 k : ℝ))).sum := by
    intro l hl
    induction l with
    | nil => simp
    | cons g l ih =>
      have hg : g ∈ gs := hl g (by simp)
      simp only [List.map_cons, List.sum_cons, List.flatten_cons, List.map_append,
        List.sum_append, mul_add, Function.comp]
      exact add_le_add
        (elevSumOK_eval hn (hqok g hg) (hgel g hg) z hzI)
        (by simpa [Function.comp] using ih fun r hr => hl r (by simp [hr]))
  exact (mul_le_mul_of_nonneg_left hout (by positivity)).trans (hin gs fun _ h => h)

/-- **Piece-split soundness with two-level elevation.** As `sound_FEx_elev_pieces`, with the
single `elevSumOK` replaced by `elevSumOK_groups_eval`'s hypotheses. -/
theorem sound_FEx_elev_groups {c : Cfg} (hc : c.Good)
    {P : List ℕ} (hP : ∀ p ∈ P, 0 < p) {i2 : ℕ}
    {shL shR extra We x y kg FG : ℕ}
    (ps : List (FEx × Cfg × List ℕ × ℕ × ℕ))
    (hp : ∀ q ∈ ps,
      bindFExScaled q.2.1 P i2 q.1 q.2.2.1 q.2.2.2.1 (shL + extra) shR q.2.2.2.2 = true)
    (hqB : ∀ q ∈ ps, okBFast q.2.1 q.2.2.2.2 = true)
    (gs : List (ℕ × ℕ × List (Cfg × ℕ)))
    (hgs : (gs.map fun g => g.2.2).flatten = ps.map fun q => (q.2.1, q.2.2.2.2))
    (hgel : ∀ g ∈ gs, elevSumOK c extra g.1 g.2.1 g.2.2 = true)
    (hgx : ∀ g ∈ gs, okBFast c g.2.1 = true)
    (helev : elevSumOK c 0 We x (gs.map fun g => (c, g.2.1)) = true)
    (hx : okBFast c x = true) (hy : okBFast c y = true) {G : List Term}
    (hG : Terms.fits c G = true) (hbG : bindUpFast c y kg FG (Terms.conv c G) = true)
    (t : Tree) (hchk : check c t x y = true)
    (z : Fin 3 → ℝ) (hz : ∀ i, z i ∈ Set.Icc 0 1) (hz0 : 0 ≤ Terms.ev G z) :
    0 ≤ (ps.map fun q => (q.1.toEx P i2).ev P z).sum := by
  obtain ⟨n0, n1, n2, hrest⟩ := hc
  have hF : 0 < ∏ i, ((c.deg i).factorial : ℝ) := by
    rw [Fin.prod_univ_three]; positivity
  have hdivG : eval z (bernsteinExpansion c.deg
        fun k => (Terms.rt (Terms.conv c G) k : ℝ) / 2 ^ kg) =
      (∏ i, ((c.deg i).factorial : ℝ)) * Terms.ev G z / 2 ^ kg := by
    rw [← Terms.eval_bernsteinExpansion_rt ⟨n0, n1, n2, hrest⟩ hG z, eval_bernsteinExpansion_eq,
      eval_bernsteinExpansion_eq]
    simp only [div_eq_mul_inv, Finset.sum_mul]
    exact sum_congr rfl fun k _ => by ring
  have htree : 0 ≤ eval z (bernsteinExpansion c.deg fun k => (c.decode x k : ℝ)) :=
    check_sound_of_good ⟨n0, n1, n2, hrest⟩ t (Cfg.okB_spec (okB_of_Fast hx))
      (Cfg.okB_spec (okB_of_Fast hy))
      (fun k => (c.decode x k : ℝ))
      (fun k => (Terms.rt (Terms.conv c G) k : ℝ) / 2 ^ kg)
      (fun _ _ => le_rfl)
      (bindUp_spec ⟨n0, n1, n2, hrest⟩ (bindUp_of_Fast hbG)) hchk z hz
      (by rw [hdivG]; exact div_nonneg (mul_nonneg hF.le hz0) (by positivity))
  have hmemg : ∀ r ∈ ps, ∃ g ∈ gs, (r.2.1, r.2.2.2.2) ∈ g.2.2 := by
    intro r hr
    have : (r.2.1, r.2.2.2.2) ∈ (gs.map fun g => g.2.2).flatten := by
      rw [hgs]; exact List.mem_map.2 ⟨r, hr, rfl⟩
    simp only [List.mem_flatten, List.mem_map] at this
    obtain ⟨l, ⟨g, hg, rfl⟩, hl⟩ := this
    exact ⟨g, hg, hl⟩
  have hqok : ∀ g ∈ gs, ∀ q ∈ g.2.2, q.1.Ok q.2 := by
    intro g hg q hq
    have : q ∈ ps.map fun r => (r.2.1, r.2.2.2.2) := by
      rw [← hgs]; exact List.mem_flatten.2 ⟨g.2.2, List.mem_map.2 ⟨g, hg, rfl⟩, hq⟩
    simp only [List.mem_map] at this
    obtain ⟨r, hr, rfl⟩ := this
    exact Cfg.okB_spec (okB_of_Fast (hqB r hr))
  have hshapes : ∀ r ∈ ps, 0 < r.2.1.n0 ∧ 0 < r.2.1.n1 ∧ 0 < r.2.1.n2 := by
    intro r hr
    obtain ⟨g, hg, hrg⟩ := hmemg r hr
    have h := hgel g hg
    simp only [elevSumOK, bindNat_eq, Bool.and_eq_true, List.all_eq_true,
      decide_eq_true_eq, Nat.ble_eq] at h
    have hs := h.1.1.2 _ hrg
    exact ⟨hs.1.1.1.1.1, hs.1.1.1.2, hs.1.2⟩
  have hup := elevSumOK_groups_eval ⟨n0, n1, n2⟩ gs hqok hgel hgx helev z hz
  rw [hgs, List.map_map] at hup
  have hbound : (ps.map fun q =>
        eval z (bernsteinExpansion q.2.1.deg fun k => (q.2.1.decode q.2.2.2.2 k : ℝ))).sum ≤
      ((2 ^ (shL + extra) : ℕ) : ℝ) / ((2 ^ shR : ℕ) : ℝ) *
        (ps.map fun q => (q.1.toEx P i2).ev P z).sum := by
    rw [← List.sum_map_mul_left]
    clear hup helev htree hqok hdivG hchk hbG hG hy hx hmemg hgs hgel hgx
    induction ps with
    | nil => simp
    | cons r rs ih =>
      simp only [List.map_cons, List.sum_cons]
      exact add_le_add
        (bindFExScaled_eval (hshapes r (by simp)) hP (hp r (by simp)) z hz)
        (ih (fun q hq => hp q (by simp [hq])) (fun q hq => hqB q (by simp [hq]))
          (fun q hq => hshapes q (by simp [hq])))
  have h0_le : 0 ≤ ((2 ^ (shL + extra) : ℕ) : ℝ) / ((2 ^ shR : ℕ) : ℝ) *
      (ps.map fun q => (q.1.toEx P i2).ev P z).sum :=
    (mul_nonneg (by positivity) htree).trans (hup.trans hbound)
  exact nonneg_of_mul_nonneg_right h0_le (by positivity)

end D4Packing.CasePairs.T2a.W19.FastFExPieces
