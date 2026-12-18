/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.JaswalSlices.Kron.L1

/-!
# Reading the coefficients of a polynomial off one value (Kronecker substitution)

Put `κᵢ = 2^(w·17^i)`. A polynomial `P` in `n` variables of total degree at most `16`, with
`d • P` integral and `d · l1 P < 2^(w−1)`, is determined by the one number `d · P(κ)`: its
coefficients `d · P_m` are the balanced base-`2^w` digits of that number, at the positions
`code m = Σᵢ mᵢ 17^i`. So `l1 P` is the sum of the absolute values of the first `17^n` digits,
divided by `d` (`l1_eq_absDigSum`). The digits are computed by `absDigSum`, which the kernel
evaluates with its big-integer arithmetic.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Geometry.JaswalSlices.Kron

open MvPolynomial D4Packing.Capture.Files

/-! ### Balanced digits -/

/-- The balanced digit of `N` in base `2^w`: the residue in `[−2^(w−1), 2^(w−1))`. -/
def bdig (w : ℕ) (N : ℤ) : ℤ :=
  if N % 2 ^ w < 2 ^ (w - 1) then N % 2 ^ w else N % 2 ^ w - 2 ^ w

/-- `N` without its last balanced digit, shifted. -/
def bnext (w : ℕ) (N : ℤ) : ℤ := (N - bdig w N) / 2 ^ w

/-- The sum of the absolute values of the first `L` balanced digits of `N`. -/
def absDigSum (w : ℕ) : ℕ → ℤ → ℤ
  | 0, _ => 0
  | L + 1, N => |bdig w N| + absDigSum w L (bnext w N)

/-- `Σ_{j<L} f j 2^(wj)`, written from the last digit. -/
def valR (w : ℕ) : ℕ → (ℕ → ℤ) → ℤ
  | 0, _ => 0
  | L + 1, f => f 0 + 2 ^ w * valR w L (fun j => f (j + 1))

lemma bdig_add_mul (w : ℕ) (hw : 1 ≤ w) (x M : ℤ) (hx : |x| < 2 ^ (w - 1)) :
    bdig w (x + 2 ^ w * M) = x := by
  have h2 : (2 : ℤ) ^ w = 2 * 2 ^ (w - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hpos : (0 : ℤ) < 2 ^ (w - 1) := by positivity
  have hm : (x + 2 ^ w * M) % 2 ^ w = x % 2 ^ w := Int.add_mul_emod_self_left x _ M
  rw [abs_lt] at hx
  unfold bdig
  rw [hm]
  rcases le_or_gt 0 x with h0 | h0
  · have : x % 2 ^ w = x := Int.emod_eq_of_lt h0 (by omega)
    rw [this]; simp only [hx.2, ↓reduceIte]
  · have : x % 2 ^ w = x + 2 ^ w := by
      rw [← Int.add_emod_right]; exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [this]
    have hn : ¬ (x + 2 ^ w < 2 ^ (w - 1)) := by omega
    simp only [hn, ↓reduceIte]; ring

lemma bnext_add_mul (w : ℕ) (hw : 1 ≤ w) (x M : ℤ) (hx : |x| < 2 ^ (w - 1)) :
    bnext w (x + 2 ^ w * M) = M := by
  unfold bnext
  rw [bdig_add_mul w hw x M hx, add_sub_cancel_left]
  exact Int.mul_ediv_cancel_left _ (by positivity)

lemma absDigSum_valR (w : ℕ) (hw : 1 ≤ w) :
    ∀ (L : ℕ) (f : ℕ → ℤ), (∀ j < L, |f j| < 2 ^ (w - 1)) →
      absDigSum w L (valR w L f) = ∑ j ∈ Finset.range L, |f j|
  | 0, _, _ => rfl
  | L + 1, f, hf => by
      simp only [valR, absDigSum]
      rw [bdig_add_mul w hw _ _ (hf 0 (by omega)), bnext_add_mul w hw _ _ (hf 0 (by omega)),
        absDigSum_valR w hw L _ (fun j hj => hf (j + 1) (by omega)), Finset.sum_range_succ',
        add_comm]

lemma valR_eq_sum (w : ℕ) : ∀ (L : ℕ) (f : ℕ → ℤ),
    valR w L f = ∑ j ∈ Finset.range L, f j * 2 ^ (w * j)
  | 0, _ => rfl
  | L + 1, f => by
      rw [valR, valR_eq_sum w L, Finset.sum_range_succ', Finset.mul_sum]
      simp only [mul_add, mul_zero, pow_zero, mul_one, pow_add]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      ring

/-! ### Positions of the monomials -/

/-- The position `Σᵢ mᵢ 17^i` of an exponent vector. -/
def code {n : ℕ} (m : Fin n → ℕ) : ℕ := ∑ i, m i * 17 ^ (i : ℕ)

lemma code_succ {n : ℕ} (m : Fin (n + 1) → ℕ) : code m = m 0 + 17 * code (Fin.tail m) := by
  unfold code
  rw [Fin.sum_univ_succ, Finset.mul_sum]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, Fin.tail]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pow_succ]; ring

lemma code_lt {n : ℕ} (m : Fin n → ℕ) (hm : ∀ i, m i < 17) : code m < 17 ^ n := by
  induction n with
  | zero => simp [code]
  | succ n ih =>
      rw [code_succ, pow_succ]
      have := ih (Fin.tail m) (fun i => hm i.succ)
      have := hm 0
      omega

lemma code_inj {n : ℕ} (m m' : Fin n → ℕ) (hm : ∀ i, m i < 17) (hm' : ∀ i, m' i < 17)
    (h : code m = code m') : m = m' := by
  induction n with
  | zero => funext i; exact i.elim0
  | succ n ih =>
      rw [code_succ, code_succ] at h
      have h0 := hm 0; have h0' := hm' 0
      have e0 : m 0 = m' 0 := by omega
      have et : Fin.tail m = Fin.tail m' :=
        ih _ _ (fun i => hm i.succ) (fun i => hm' i.succ) (by omega)
      funext i
      refine Fin.cases e0 (fun j => ?_) i
      exact congrFun et j

/-! ### The coefficients from one value -/

/-- The point `κᵢ = 2^(w·17^i)`. -/
def kappa (w : ℕ) {n : ℕ} (i : Fin n) : ℚ := 2 ^ (w * 17 ^ (i : ℕ))

lemma abs_sum_of_card_le_one {ι : Type*} (s : Finset ι) (g : ι → ℤ) (hs : s.card ≤ 1) :
    |∑ i ∈ s, g i| = ∑ i ∈ s, |g i| := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · simp
  · rw [Finset.eq_singleton_iff_unique_mem.mpr ⟨ha, fun b hb => Finset.card_le_one.mp hs b hb a ha⟩]
    simp

lemma prod_kappa_pow (w : ℕ) {n : ℕ} (m : Fin n →₀ ℕ) :
    ∏ i, kappa w i ^ m i = (2 : ℚ) ^ (w * code (fun i => m i)) := by
  unfold kappa code
  simp only [← pow_mul]
  rw [Finset.prod_pow_eq_pow_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- **Reading off `l1`.** If `P` has total degree at most `16`, `d • P` is integral and
`d · l1 P < 2^(w−1)`, then `l1 P` is the sum of the absolute values of the first `17^n` balanced
base-`2^w` digits of `N = d · P(κ)`, divided by `d`. -/
theorem l1_eq_absDigSum {n : ℕ} (w : ℕ) (hw : 1 ≤ w) (d : ℕ) (hd : 0 < d)
    (P : MvPolynomial (Fin n) ℚ) (hdeg : P.totalDegree ≤ 16) (hint : IsIntD d P)
    (hmag : (d : ℚ) * l1 P < 2 ^ (w - 1)) (N : ℤ) (hN : (N : ℚ) = d * aeval (kappa w) P) :
    l1 P = (absDigSum w (17 ^ n) N : ℚ) / d := by
  classical
  choose c hc using hint
  set S := P.support
  have hbox : ∀ m ∈ S, ∀ i, m i < 17 := fun m hm i => by
    have h1 : m i ≤ m.sum fun _ e => e := by
      rw [Finsupp.sum]
      by_cases hi : i ∈ m.support
      · exact Finset.single_le_sum (f := fun j => m j) (fun _ _ => Nat.zero_le _) hi
      · rw [Finsupp.notMem_support_iff.mp hi]; exact Nat.zero_le _
    have h2 := le_totalDegree hm
    omega
  have hcode : ∀ m ∈ S, code (fun i => m i) ∈ Finset.range (17 ^ n) := fun m hm =>
    Finset.mem_range.mpr (code_lt _ (hbox m hm))
  set f : ℕ → ℤ := fun j => ∑ m ∈ S.filter (fun m => code (fun i => m i) = j), c m
  have hdq : (0 : ℚ) < d := by exact_mod_cast hd
  -- `Σ |c m| = d · l1 P`
  have hcabs : ((∑ m ∈ S, |c m| : ℤ) : ℚ) = d * l1 P := by
    rw [l1, Finset.mul_sum]; push_cast
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← hc, abs_mul, abs_of_pos hdq]
  -- the digits are small
  have hf : ∀ j < 17 ^ n, |f j| < 2 ^ (w - 1) := fun j _ => by
    have h1 : |f j| ≤ ∑ m ∈ S, |c m| :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ => abs_nonneg _)
    have h2 : ((|f j| : ℤ) : ℚ) < 2 ^ (w - 1) := by
      calc ((|f j| : ℤ) : ℚ) ≤ ((∑ m ∈ S, |c m| : ℤ) : ℚ) := by exact_mod_cast h1
        _ < 2 ^ (w - 1) := by rw [hcabs]; exact hmag
    exact_mod_cast h2
  -- `N` is the value of the digits
  have hval : N = valR w (17 ^ n) f := by
    have : ((valR w (17 ^ n) f : ℤ) : ℚ) = N := by
      rw [valR_eq_sum, hN, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.mul_sum]
      simp only [Algebra.algebraMap_self, RingHom.id_apply]
      push_cast
      rw [← Finset.sum_fiberwise_of_maps_to hcode]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [f]; push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [(Finset.mem_filter.mp hm).2.symm, prod_kappa_pow]
      have := hc m
      rw [← this]; ring
    exact_mod_cast this.symm
  -- the sum of the digits
  have hsum : ∑ j ∈ Finset.range (17 ^ n), |f j| = ∑ m ∈ S, |c m| := by
    rw [← Finset.sum_fiberwise_of_maps_to hcode]
    refine Finset.sum_congr rfl fun j _ => abs_sum_of_card_le_one _ _ ?_
    refine Finset.card_le_one.mpr fun a ha b hb => ?_
    rw [Finset.mem_filter] at ha hb
    have := code_inj _ _ (hbox a ha.1) (hbox b hb.1) (ha.2.trans hb.2.symm)
    exact DFunLike.coe_injective this
  rw [hval, absDigSum_valR w hw _ _ hf, hsum, hcabs]
  field_simp

end MathlibExt.Geometry.JaswalSlices.Kron
