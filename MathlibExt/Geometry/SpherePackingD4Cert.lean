/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingD4CertData
public import MathlibExt.Geometry.SpherePackingPeriodicApprox
public import MathlibExt.Analysis.Fourier.RadialLaguerreGaussian
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Exact Cohn–Elkies certificate for sphere packing in dimension four

Constructs an explicit degree-31 Laguerre–Gaussian Schwartz function
`f(x) = P(π ‖x‖²) exp(-π ‖x‖²)` on `ℝ⁴` with `𝓕 f(ξ) = Q(π ‖ξ‖²) exp(-π ‖ξ‖²)` and verifies by
pure integer polynomial arithmetic (with no `native_decide` and only standard axioms) that:
1. `Q(s) ≥ 0` for all `s ≥ 0`, via an exact pure sum-of-squares decomposition;
2. `P(y) ≤ 0` for all `y ≥ T = 2992 / 661`, via an exact shifted sum-of-squares decomposition;
3. `(T² / (16 π²)) · (P(0) / Q(0)) ≤ 13126 / 100000 < 13127 / 100000`.

Combining with `spherePackingDensity4_le_of_cohnElkies` proves both the Cohn–Elkies (2003)
Table 3 center-density upper bound `0.13126` (`upperBound_CE2003_new_proved`) and the Rogers
center-density upper bound `0.13127` (`upperBound_CE2003_Rogers_proved`).
-/

@[expose] public section

open MeasureTheory Metric Real Polynomial
open MathlibExt.Geometry.SpherePackingDensityFourWanted
open MathlibExt.Geometry.SpherePackingPeriodicApprox
open MathlibExt.Geometry.SpherePackingD4CertData
open MathlibExt.Analysis.Fourier.RadialLaguerreGaussian

namespace MathlibExt.Geometry.SpherePackingD4Cert

/-! ### Pure integer polynomial reflection kernel -/

/-- Horner evaluation of an integer polynomial `List ℤ` at a real number `x`. -/
def evalIntPoly : List ℤ → ℝ → ℝ
  | [], _ => 0
  | c :: p, x => (c : ℝ) + x * evalIntPoly p x

@[simp] lemma evalIntPoly_nil (x : ℝ) : evalIntPoly [] x = 0 := rfl

@[simp] lemma evalIntPoly_cons (c : ℤ) (p : List ℤ) (x : ℝ) :
    evalIntPoly (c :: p) x = (c : ℝ) + x * evalIntPoly p x := rfl

lemma evalIntPoly_zero (p : List ℤ) : evalIntPoly p 0 = (p.headD 0 : ℝ) := by
  cases p <;> simp

/-- Addition of integer polynomials represented as coefficient lists. -/
def intPolyAdd : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: intPolyAdd p q

lemma evalIntPoly_add (p q : List ℤ) (x : ℝ) :
    evalIntPoly (intPolyAdd p q) x = evalIntPoly p x + evalIntPoly q x := by
  induction p generalizing q with
  | nil => simp [intPolyAdd]
  | cons a p ih =>
    cases q with
    | nil => simp [intPolyAdd]
    | cons b q =>
      simp only [intPolyAdd, evalIntPoly_cons, Int.cast_add, ih q]
      ring

/-- Scalar multiplication of an integer polynomial by an integer. -/
def intPolyScale (s : ℤ) (p : List ℤ) : List ℤ := p.map (s * ·)

lemma evalIntPoly_scale (s : ℤ) (p : List ℤ) (x : ℝ) :
    evalIntPoly (intPolyScale s p) x = (s : ℝ) * evalIntPoly p x := by
  induction p with
  | nil => simp [intPolyScale]
  | cons a p ih =>
    simp only [intPolyScale, List.map_cons, evalIntPoly_cons, Int.cast_mul]
    rw [show evalIntPoly (p.map (s * ·)) x = (s : ℝ) * evalIntPoly p x from ih]
    ring

/-- Multiplication of integer polynomials represented as coefficient lists. -/
def intPolyMul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: p, q => intPolyAdd (intPolyScale a q) (0 :: intPolyMul p q)

lemma evalIntPoly_mul (p q : List ℤ) (x : ℝ) :
    evalIntPoly (intPolyMul p q) x = evalIntPoly p x * evalIntPoly q x := by
  induction p with
  | nil => simp [intPolyMul]
  | cons a p ih =>
    simp only [intPolyMul, evalIntPoly_add, evalIntPoly_scale, evalIntPoly_cons, Int.cast_zero,
      zero_add, ih]
    ring

/-- Given `p` of length `L`, computes `b^(L-1) · p(a/b + v)` as an integer polynomial in `v`. -/
def intPolyShiftRat : List ℤ → ℤ → ℤ → List ℤ
  | [], _, _ => []
  | [c], _, _ => [c]
  | c :: c' :: rest, a, b =>
    intPolyAdd [c * b ^ (rest.length + 1)]
      (intPolyMul [a, b] (intPolyShiftRat (c' :: rest) a b))

lemma evalIntPoly_shiftRat (p : List ℤ) (a b : ℤ) (hb : (b : ℝ) ≠ 0) (v : ℝ) :
    evalIntPoly (intPolyShiftRat p a b) v =
      (b : ℝ) ^ (p.length - 1) * evalIntPoly p ((a : ℝ) / (b : ℝ) + v) := by
  induction p with
  | nil => simp [intPolyShiftRat]
  | cons c rest ih =>
    cases rest with
    | nil => simp [intPolyShiftRat]
    | cons c' rest' =>
      simp only [intPolyShiftRat, evalIntPoly_add, evalIntPoly_mul, evalIntPoly_cons,
        evalIntPoly_nil, mul_zero, add_zero, Int.cast_mul, Int.cast_pow, ih, List.length_cons,
        Nat.add_sub_cancel]
      rw [pow_succ']
      field_simp [hb]

/-- Checks whether every entry of an integer list is zero. -/
def listAllZero : List ℤ → Bool
  | [] => true
  | a :: p => decide (a = 0) && listAllZero p

lemma evalIntPoly_eq_zero_of_listAllZero (p : List ℤ) (h : listAllZero p = true) (x : ℝ) :
    evalIntPoly p x = 0 := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [listAllZero, Bool.and_eq_true, decide_eq_true_eq] at h
    simp [h.1, ih h.2]

/-- Structurally recursive coefficient equality up to trailing zeros. -/
def polyEq : List ℤ → List ℤ → Bool
  | [], q => listAllZero q
  | p, [] => listAllZero p
  | a :: p, b :: q => decide (a = b) && polyEq p q

lemma evalIntPoly_eq_of_polyEq (p q : List ℤ) (h : polyEq p q = true) (x : ℝ) :
    evalIntPoly p x = evalIntPoly q x := by
  induction p generalizing q with
  | nil =>
    simp only [polyEq] at h
    simp [evalIntPoly_eq_zero_of_listAllZero q h x]
  | cons a p ih =>
    cases q with
    | nil =>
      simp only [polyEq] at h
      simp [evalIntPoly_eq_zero_of_listAllZero (a :: p) h x]
    | cons b q =>
      simp only [polyEq, Bool.and_eq_true, decide_eq_true_eq] at h
      simp [h.1, ih q h.2]

/-- Weighted sum of squares `∑ w_i p_i(x)^2`. -/
def sosSum : List (ℤ × List ℤ) → List ℤ
  | [] => []
  | (w, p) :: rest => intPolyAdd (intPolyScale w (intPolyMul p p)) (sosSum rest)

/-- Checks that every weight in a weighted-SOS list is nonnegative. -/
def allWeightsNonneg (ts : List (ℤ × List ℤ)) : Bool :=
  ts.all fun t => decide (0 ≤ t.1)

lemma evalIntPoly_sosSum_nonneg (ts : List (ℤ × List ℤ)) (h : allWeightsNonneg ts = true) (x : ℝ) :
    0 ≤ evalIntPoly (sosSum ts) x := by
  induction ts with
  | nil => simp [sosSum]
  | cons hd rest ih =>
    rcases hd with ⟨w, p⟩
    simp only [allWeightsNonneg, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [sosSum, evalIntPoly_add, evalIntPoly_scale, evalIntPoly_mul]
    have hw : (0 : ℝ) ≤ (w : ℝ) := by exact_mod_cast h.1
    have hsq : 0 ≤ evalIntPoly p x * evalIntPoly p x := mul_self_nonneg _
    exact add_nonneg (mul_nonneg hw hsq) (ih h.2)

/-- Combined SOS polynomial `∑ w_i p_i(x)^2 + x · ∑ v_j q_j(x)^2`. -/
def sosPoly (t0 t1 : List (ℤ × List ℤ)) : List ℤ :=
  intPolyAdd (sosSum t0) (0 :: sosSum t1)

lemma evalIntPoly_sosPoly_nonneg (t0 t1 : List (ℤ × List ℤ))
    (h0 : allWeightsNonneg t0 = true) (h1 : allWeightsNonneg t1 = true) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ evalIntPoly (sosPoly t0 t1) x := by
  simp only [sosPoly, evalIntPoly_add, evalIntPoly_cons, Int.cast_zero, zero_add]
  exact add_nonneg (evalIntPoly_sosSum_nonneg t0 h0 x)
    (mul_nonneg hx (evalIntPoly_sosSum_nonneg t1 h1 x))

/-! ### Bridge to `Polynomial ℂ` and `RadialLaguerreGaussian.laguerreProfile` -/

/-- Converts an integer coefficient list into a complex polynomial. -/
noncomputable def toPolyC : List ℤ → ℂ[X]
  | [] => 0
  | c :: p => Polynomial.C (c : ℂ) + Polynomial.X * toPolyC p

lemma eval_toPolyC (p : List ℤ) (x : ℝ) :
    (toPolyC p).eval (x : ℂ) = ((evalIntPoly p x : ℝ) : ℂ) := by
  induction p with
  | nil => simp [toPolyC]
  | cons c p ih =>
    simp only [toPolyC, eval_add, eval_C, eval_mul, eval_X, evalIntPoly_cons, ih]
    push_cast
    ring

lemma toPolyC_add (p q : List ℤ) : toPolyC (intPolyAdd p q) = toPolyC p + toPolyC q := by
  induction p generalizing q with
  | nil => simp [intPolyAdd, toPolyC]
  | cons a p ih =>
    cases q with
    | nil => simp [intPolyAdd, toPolyC]
    | cons b q =>
      simp only [intPolyAdd, toPolyC, Int.cast_add, map_add, ih q]
      ring

lemma toPolyC_scale (s : ℤ) (p : List ℤ) : toPolyC (intPolyScale s p) = (s : ℂ) • toPolyC p := by
  induction p with
  | nil => simp [intPolyScale, toPolyC]
  | cons a p ih =>
    simp only [intPolyScale, List.map_cons, toPolyC, Int.cast_mul, map_mul]
    rw [show toPolyC (p.map (s * ·)) = (s : ℂ) • toPolyC p from ih]
    simp only [smul_eq_C_mul]
    ring

lemma coeff_toPolyC (p : List ℤ) (j : ℕ) : (toPolyC p).coeff j = (p.getD j 0 : ℂ) := by
  induction p generalizing j with
  | nil => simp [toPolyC]
  | cons c p ih =>
    cases j with
    | zero => simp [toPolyC]
    | succ j =>
      rw [toPolyC, Polynomial.coeff_add, Polynomial.coeff_C_succ, zero_add,
        Polynomial.coeff_X_mul, ih j]
      rfl

/-- Precomputed `31!` for fast kernel division without repeated factorial evaluation. -/
def fact31Val : ℕ := 8222838654177922817725562880000000

lemma fact31Val_eq : fact31Val = Nat.factorial 31 := by decide

/-- Precomputed `15!` for the Laguerre `α = 0` basis polynomials `Z_j`. -/
def fact15Val : ℕ := 1307674368000

/-- Fast binomial coefficient `n! / (k! (n - k)!)` (linear in `n` in the kernel). -/
def fastChoose (n k : ℕ) : ℕ :=
  n.factorial / (k.factorial * (n - k).factorial)

lemma fastChoose_eq_choose {n k : ℕ} (hk : k ≤ n) : fastChoose n k = Nat.choose n k := by
  rw [fastChoose, Nat.choose_eq_factorial_div_factorial hk]

/-- Exact integer `j`-th coefficient of `31! · L_k^{(1)}(2u)`. -/
def lag31Coeff (k j : ℕ) : ℤ :=
  (-2 : ℤ) ^ j * ((fastChoose (k + 1) (j + 1) * (fact31Val / j.factorial) : ℕ) : ℤ)

/-- Exact integer polynomial `31! · L_k^{(1)}(2u)`. -/
def lag31Int (k : ℕ) : List ℤ :=
  (List.range (k + 1)).map (lag31Coeff k)

private lemma prod_shift_eq_factorial_mul_choose (j m : ℕ) :
    (∏ i ∈ Finset.range m, (2 + j + i)) = m.factorial * Nat.choose (j + 1 + m) m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ]
    have hch := Nat.add_one_mul_choose_eq (j + 1 + m) m
    have h1 : j + 1 + m + 1 = j + 1 + (m + 1) := by omega
    have h2 : 2 + j + m = j + 1 + m + 1 := by omega
    rw [h1] at hch
    rw [h2]
    calc m.factorial * Nat.choose (j + 1 + m) m * (j + 1 + m + 1)
        = m.factorial * ((j + 1 + (m + 1)) * Nat.choose (j + 1 + m) m) := by rw [h1]; ring
      _ = m.factorial * ((m + 1) * Nat.choose (j + 1 + (m + 1)) (m + 1)) := by
          rw [hch, mul_comm (Nat.choose _ _)]
      _ = (m + 1) * m.factorial * Nat.choose (j + 1 + (m + 1)) (m + 1) := by ring

lemma toPolyC_lag31Int {k : ℕ} (hk : k ≤ 31) :
    toPolyC (lag31Int k) = ((Nat.factorial 31 : ℂ)) • laguerreProfile 2 k := by
  ext j
  rw [coeff_toPolyC, smul_eq_C_mul, coeff_C_mul, coeff_laguerreProfile]
  by_cases hj : j ≤ k
  · simp only [hj, ↓reduceIte]
    have hget : (lag31Int k).getD j 0 = lag31Coeff k j := by
      simp [lag31Int, List.getD_eq_getElem?_getD, Nat.lt_succ_of_le hj]
    rw [hget, lag31Coeff, fastChoose_eq_choose (by omega), fact31Val_eq, lagCoeff]
    have hprod_nat :
        (∏ i ∈ Finset.range (k - j), ((2 : ℂ) + (j : ℂ) + (i : ℂ))) =
          ((∏ i ∈ Finset.range (k - j), (2 + j + i) : ℕ) : ℂ) := by
      push_cast
      refine Finset.prod_congr rfl fun i _ => by ring
    rw [hprod_nat, prod_shift_eq_factorial_mul_choose]
    have hkj : j + 1 + (k - j) = k + 1 := by omega
    rw [hkj, show Nat.choose (k + 1) (k - j) = Nat.choose (k + 1) (j + 1) from by
      rw [show k - j = (k + 1) - (j + 1) by omega]
      exact Nat.choose_symm (by omega : j + 1 ≤ k + 1)]
    have hdvd : j.factorial ∣ Nat.factorial 31 := Nat.factorial_dvd_factorial (by omega)
    have hdiv : ((Nat.factorial 31 / j.factorial : ℕ) : ℂ) * (j.factorial : ℂ) =
        (Nat.factorial 31 : ℂ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    have hjf : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos j).ne'
    have hkmjf : ((k - j).factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (k - j)).ne'
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_ofNat, Int.cast_natCast,
      Nat.cast_mul]
    rw [← hdiv]
    field_simp [hjf, hkmjf]
  · simp only [hj, ↓reduceIte, mul_zero]
    have hlen : (lag31Int k).length ≤ j := by simp [lag31Int]; omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hlen]

/-- Builds `∑_{i} c_i · (31! L_{k+i}^{(1)}(2u))`. -/
def buildLagSumAux (k : ℕ) : List ℤ → List ℤ
  | [] => []
  | c :: cs => intPolyAdd (intPolyScale c (lag31Int k)) (buildLagSumAux (k + 1) cs)

/-- Builds `∑_{i} (-1)^{k+i} c_i · (31! L_{k+i}^{(1)}(2u))`. -/
def buildLagSumAltAux (k : ℕ) : List ℤ → List ℤ
  | [] => []
  | c :: cs =>
    intPolyAdd (intPolyScale (((-1 : ℤ) ^ k) * c) (lag31Int k)) (buildLagSumAltAux (k + 1) cs)

lemma toPolyC_buildLagSumAux (k : ℕ) (cs : List ℤ) (hk : k + cs.length ≤ 32) :
    toPolyC (buildLagSumAux k cs) =
      ∑ i ∈ Finset.range cs.length,
        ((cs.getD i 0 : ℂ) * (Nat.factorial 31 : ℂ)) • laguerreProfile 2 (k + i) := by
  induction cs generalizing k with
  | nil => simp [buildLagSumAux, toPolyC]
  | cons c cs ih =>
    simp only [List.length_cons] at hk ⊢
    rw [buildLagSumAux, toPolyC_add, toPolyC_scale, toPolyC_lag31Int (by omega),
      ih (k + 1) (by omega), Finset.sum_range_succ']
    simp only [add_zero, List.getD_cons_zero, List.getD_cons_succ, smul_smul]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show k + 1 + i = k + (i + 1) by omega]

lemma toPolyC_buildLagSumAltAux (k : ℕ) (cs : List ℤ) (hk : k + cs.length ≤ 32) :
    toPolyC (buildLagSumAltAux k cs) =
      ∑ i ∈ Finset.range cs.length,
        ((-1 : ℂ) ^ (k + i) * ((cs.getD i 0 : ℂ) * (Nat.factorial 31 : ℂ))) •
          laguerreProfile 2 (k + i) := by
  induction cs generalizing k with
  | nil => simp [buildLagSumAltAux, toPolyC]
  | cons c cs ih =>
    simp only [List.length_cons] at hk ⊢
    rw [buildLagSumAltAux, toPolyC_add, toPolyC_scale, toPolyC_lag31Int (by omega),
      ih (k + 1) (by omega), Finset.sum_range_succ']
    simp only [add_zero, List.getD_cons_zero, List.getD_cons_succ, smul_smul]
    rw [add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [show k + 1 + i = k + (i + 1) by omega]
    · congr 1
      push_cast
      ring

/-! ### Exact `d = 4` certificate polynomials and kernel-checked SOS decompositions -/

/-- Exact integer polynomial `P_int(u) = D_a · 31! · P(u)`. -/
def d4PInt : List ℤ := buildLagSumAux 0 aInt

/-- Exact integer polynomial `Q_int(u) = D_a · 31! · Q(u)`. -/
def d4QInt : List ℤ := buildLagSumAltAux 0 aInt

/-- Scaled Laguerre `α = 0` basis polynomial `15! · L_k^{(0)}(u)`. -/
def lag0Int15 (k : ℕ) : List ℤ :=
  (List.range (k + 1)).map fun j =>
    (-1 : ℤ) ^ j * ((fastChoose k j * (fact15Val / j.factorial) : ℕ) : ℤ)

/-- Precomputed table of `15! · L_k^{(0)}(u)` for `k = 0..15`. -/
def zTable : List (List ℤ) := (List.range 16).map lag0Int15

/-- Linear combination of `Z_i` (`i ≥ k`) weighted by a Cholesky column. -/
def colPoly (k : ℕ) (col : List ℤ) : List ℤ :=
  (List.zip col (zTable.drop k)).foldl
    (fun acc cz => intPolyAdd acc (intPolyScale cz.1 cz.2)) []

/-- Builds the Cholesky SOS terms from diagonal weights and columns. -/
def buildCholTerms (mult : ℤ) (ds : List ℤ) (cols : List (List ℤ)) : List (ℤ × List ℤ) :=
  (List.zip ds cols).zipIdx.map fun ⟨⟨d, col⟩, k⟩ => (mult * d, colPoly k col)

/-- Builds the diagonal residual SOS terms `α_j · Z_j^2`. -/
def buildDiagTerms (ws : List ℤ) : List (ℤ × List ℤ) :=
  List.zip ws zTable

/-- Weighted SOS terms for the `G0` block of `Q`. -/
def termsQ0 : List (ℤ × List ℤ) :=
  buildCholTerms multQChol dQ0 lQ0 ++ buildDiagTerms alphaQInt

/-- Weighted SOS terms for the `G1` block of `Q`. -/
def termsQ1 : List (ℤ × List ℤ) :=
  buildCholTerms multQChol dQ1 lQ1 ++ buildDiagTerms betaQInt

/-- Weighted SOS terms for the `H0` block of `-P(T + v)`. -/
def termsH0 : List (ℤ × List ℤ) :=
  buildCholTerms multHChol dH0 lH0 ++ buildDiagTerms alphaHInt

/-- Weighted SOS terms for the `H1` block of `-P(T + v)`. -/
def termsH1 : List (ℤ × List ℤ) :=
  buildCholTerms multHChol dH1 lH1 ++ buildDiagTerms betaHInt

private lemma check_aInt_len : aInt.length = 32 := by decide

private lemma check_d4PInt_len : d4PInt.length = 32 := by decide

private lemma check_scaleQ_pos : 0 < scaleQ := by decide

private lemma check_scaleH_pos : 0 < scaleH := by decide

private lemma check_Q_weights :
    allWeightsNonneg termsQ0 = true ∧ allWeightsNonneg termsQ1 = true := by decide

private lemma check_H_weights :
    allWeightsNonneg termsH0 = true ∧ allWeightsNonneg termsH1 = true := by decide

private lemma check_Q_sos :
    polyEq (intPolyScale scaleQ d4QInt) (sosPoly termsQ0 termsQ1) = true := by decide +kernel

private lemma check_H_sos :
    polyEq (intPolyScale (-scaleH) (intPolyShiftRat d4PInt numT denT))
      (sosPoly termsH0 termsH1) = true := by decide +kernel

private lemma check_at_zero_pos :
    0 < d4QInt.headD 0 ∧ 0 < d4PInt.headD 0 := by decide

private lemma check_bound_int :
    numT ^ 2 * d4PInt.headD 0 * 100000 * 1000000 ^ 2 ≤
      16 * denT ^ 2 * d4QInt.headD 0 * 13126 * 3141592 ^ 2 := by decide

/-! ### Analytic sign properties and Fourier duality in `ℝ⁴` -/

lemma halfDim_space : halfDim Space = 2 := by
  rw [halfDim, finrank_euclideanSpace_fin]
  norm_num

/-- The degree-31 Laguerre–Gaussian Cohn–Elkies witness in `𝓢(ℝ⁴, ℂ)`. -/
noncomputable def d4Witness : SchwartzMap Space ℂ := polyGaussC (toPolyC d4PInt)

lemma fourier_d4Witness (ξ : Space) :
    FourierTransform.fourier (⇑d4Witness) ξ = polyGaussC (toPolyC d4QInt) ξ := by
  have h1 : toPolyC d4PInt =
      ∑ k ∈ Finset.range 32,
        ((aInt.getD k 0 : ℂ) * (Nat.factorial 31 : ℂ)) • laguerreProfile (halfDim Space) k := by
    rw [d4PInt, toPolyC_buildLagSumAux 0 aInt (by rw [check_aInt_len]), check_aInt_len,
      halfDim_space]
    refine Finset.sum_congr rfl fun k _ => by simp
  have h2 : toPolyC d4QInt =
      ∑ k ∈ Finset.range 32,
        ((-1 : ℂ) ^ k * ((aInt.getD k 0 : ℂ) * (Nat.factorial 31 : ℂ))) •
          laguerreProfile (halfDim Space) k := by
    rw [d4QInt, toPolyC_buildLagSumAltAux 0 aInt (by rw [check_aInt_len]), check_aInt_len,
      halfDim_space]
    refine Finset.sum_congr rfl fun k _ => by simp
  have hF : (FourierTransform.fourier d4Witness : SchwartzMap Space ℂ) =
      polyGaussC (toPolyC d4QInt) := by
    rw [d4Witness, h1, h2]
    exact fourier_laguerreSum (V := Space) (Finset.range 32)
      (fun k => (aInt.getD k 0 : ℂ) * (Nat.factorial 31 : ℂ))
  have hcoe := congrArg (fun g : SchwartzMap Space ℂ => g ξ) hF
  rw [SchwartzMap.fourier_coe] at hcoe
  exact hcoe

lemma eval_d4QInt_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ evalIntPoly d4QInt s := by
  have heq := evalIntPoly_eq_of_polyEq _ _ check_Q_sos s
  rw [evalIntPoly_scale] at heq
  have hsos := evalIntPoly_sosPoly_nonneg termsQ0 termsQ1 check_Q_weights.1 check_Q_weights.2 hs
  rw [← heq] at hsos
  have hsc : (0 : ℝ) < (scaleQ : ℝ) := by exact_mod_cast check_scaleQ_pos
  exact nonneg_of_mul_nonneg_right hsos hsc

lemma eval_d4PInt_nonpos {y : ℝ} (hy : (numT : ℝ) / (denT : ℝ) ≤ y) :
    evalIntPoly d4PInt y ≤ 0 := by
  set v : ℝ := y - (numT : ℝ) / (denT : ℝ)
  have hv : 0 ≤ v := sub_nonneg.2 hy
  have hden : (denT : ℝ) ≠ 0 := by norm_num [denT]
  have hden_pos : (0 : ℝ) < (denT : ℝ) := by norm_num [denT]
  have heq := evalIntPoly_eq_of_polyEq _ _ check_H_sos v
  rw [evalIntPoly_scale, evalIntPoly_shiftRat d4PInt numT denT hden v] at heq
  have harg : (numT : ℝ) / (denT : ℝ) + v = y := by ring
  rw [harg] at heq
  have hsos := evalIntPoly_sosPoly_nonneg termsH0 termsH1 check_H_weights.1 check_H_weights.2 hv
  rw [← heq] at hsos
  have hsc : (0 : ℝ) < (scaleH : ℝ) := by exact_mod_cast check_scaleH_pos
  have hfac : (0 : ℝ) < (scaleH : ℝ) * (denT : ℝ) ^ (d4PInt.length - 1) := by positivity
  have hmul : 0 ≤ ((scaleH : ℝ) * (denT : ℝ) ^ (d4PInt.length - 1)) * (-evalIntPoly d4PInt y) := by
    push_cast at hsos
    linarith
  have hneg := nonneg_of_mul_nonneg_right hmul hfac
  linarith

private lemma re_polyGaussC_toPolyC (p : List ℤ) (x : Space) :
    (polyGaussC (toPolyC p) x).re =
      evalIntPoly p (Real.pi * ‖x‖ ^ 2) * Real.exp (-(Real.pi * ‖x‖ ^ 2)) := by
  rw [polyGaussC_apply, eval_toPolyC]
  simp only [radVar, ← Complex.ofReal_mul, Complex.ofReal_re]

/-! ### Cohn–Elkies (2003) and Rogers upper bounds in dimension four -/

/-- **Cohn–Elkies (2003) upper bound in dimension four.** The sphere packing density of `ℝ⁴`
satisfies `Δ₄ ≤ (π² / 2) · (13126 / 100000)`. -/
theorem upperBound_CE2003_new_proved :
    spherePackingDensity4 ≤ ENNReal.ofReal ((Real.pi ^ 2 / 2) * ((13126 : ℝ) / 100000)) := by
  set T : ℝ := (numT : ℝ) / (denT : ℝ)
  have hT_pos : 0 < T := by norm_num [T, numT, denT]
  set r : ℝ := Real.sqrt (T / Real.pi)
  have hr_pos : 0 < r := Real.sqrt_pos.2 (div_pos hT_pos Real.pi_pos)
  have hr_sq : Real.pi * r ^ 2 = T := by
    rw [Real.sq_sqrt (div_nonneg hT_pos.le Real.pi_pos.le)]
    field_simp [Real.pi_ne_zero]
  have hf : ∀ y : Space, r ≤ ‖y‖ → (d4Witness y).re ≤ 0 := by
    intro y hy
    rw [d4Witness, re_polyGaussC_toPolyC]
    refine mul_nonpos_of_nonpos_of_nonneg (eval_d4PInt_nonpos ?_) (Real.exp_pos _).le
    change T ≤ Real.pi * ‖y‖ ^ 2
    rw [← hr_sq]
    exact mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) hy) Real.pi_pos.le
  have hFf : ∀ ξ : Space, 0 ≤ (FourierTransform.fourier (⇑d4Witness) ξ).re := by
    intro ξ
    rw [fourier_d4Witness, re_polyGaussC_toPolyC]
    exact mul_nonneg (eval_d4QInt_nonneg (by positivity)) (Real.exp_pos _).le
  have hF0 : 0 < (FourierTransform.fourier (⇑d4Witness) 0).re := by
    rw [fourier_d4Witness, re_polyGaussC_toPolyC]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      neg_zero, Real.exp_zero, mul_one, evalIntPoly_zero]
    exact_mod_cast check_at_zero_pos.1
  have hce := spherePackingDensity4_le_of_cohnElkies hr_pos d4Witness hf hFf hF0
  refine hce.trans (ENNReal.ofReal_le_ofReal ?_)
  have hvol : (volume (ball (0 : Space) (r / 2))).toReal =
      (Real.pi ^ 2 / 2) * (T ^ 2 / (16 * Real.pi ^ 2)) := by
    rw [Measure.addHaar_ball volume (0 : Space) (by positivity : 0 ≤ r / 2),
      finrank_euclideanSpace_fin]
    change (ENNReal.ofReal ((r / 2) ^ 4) * unitBallVolume4).toReal = _
    rw [unitBallVolume4_eq, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (by positivity)]
    have hr4 : (r / 2) ^ 4 = (r ^ 2) ^ 2 / 16 := by ring
    have hr2 : r ^ 2 = T / Real.pi := by
      rw [Real.sq_sqrt (div_nonneg hT_pos.le Real.pi_pos.le)]
    rw [hr4, hr2]
    field_simp [Real.pi_ne_zero]
  have hf0 : (d4Witness 0).re = (d4PInt.headD 0 : ℝ) := by
    rw [d4Witness, re_polyGaussC_toPolyC]
    simp [evalIntPoly_zero]
  have hFf0 : (FourierTransform.fourier (⇑d4Witness) 0).re = (d4QInt.headD 0 : ℝ) := by
    rw [fourier_d4Witness, re_polyGaussC_toPolyC]
    simp [evalIntPoly_zero]
  rw [hvol, hf0, hFf0]
  have hP0_raw : (0 : ℝ) < (d4PInt.headD 0 : ℝ) := Int.cast_pos.2 check_at_zero_pos.2
  have hQ0_raw : (0 : ℝ) < (d4QInt.headD 0 : ℝ) := Int.cast_pos.2 check_at_zero_pos.1
  have hint_raw : ((numT : ℝ) ^ 2 * (d4PInt.headD 0 : ℝ) * 100000 * 1000000 ^ 2) ≤
      16 * (denT : ℝ) ^ 2 * (d4QInt.headD 0 : ℝ) * 13126 * 3141592 ^ 2 := by
    have h := (Int.cast_le (R := ℝ)).2 check_bound_int
    push_cast at h
    norm_num at h ⊢
    exact h
  set P0 : ℝ := (d4PInt.headD 0 : ℝ)
  set Q0 : ℝ := (d4QInt.headD 0 : ℝ)
  have hP0 : 0 < P0 := hP0_raw
  have hQ0 : 0 < Q0 := hQ0_raw
  have hint : ((numT : ℝ) ^ 2 * P0 * 100000 * 1000000 ^ 2) ≤
      16 * (denT : ℝ) ^ 2 * Q0 * 13126 * 3141592 ^ 2 := hint_raw
  have hpi_lo : (3141592 : ℝ) / 1000000 < Real.pi := by
    have := Real.pi_gt_d6
    linarith
  have hpi_sq : ((3141592 : ℝ) / 1000000) ^ 2 < Real.pi ^ 2 := by nlinarith [Real.pi_pos]
  have hstep1 : T ^ 2 * P0 / (16 * ((3141592 : ℝ) / 1000000) ^ 2 * Q0) ≤
      (13126 : ℝ) / 100000 := by
    have hden_pos : (0 : ℝ) < (denT : ℝ) := by norm_num [denT]
    simp only [T]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul := div_le_div_of_nonneg_right hint (by positivity : (0 : ℝ) ≤ (denT : ℝ) ^ 2)
    have h1 : (numT : ℝ) ^ 2 * P0 * 100000 * 1000000 ^ 2 / (denT : ℝ) ^ 2 =
        ((numT : ℝ) / (denT : ℝ)) ^ 2 * P0 * 100000 * 1000000 ^ 2 := by
      field_simp [hden_pos.ne']
    have h2 : 16 * (denT : ℝ) ^ 2 * Q0 * 13126 * 3141592 ^ 2 / (denT : ℝ) ^ 2 =
        16 * Q0 * 13126 * 3141592 ^ 2 := by
      field_simp [hden_pos.ne']
    rw [h1, h2] at hmul
    nlinarith
  have hstep2 : T ^ 2 * P0 / (16 * Real.pi ^ 2 * Q0) ≤
      T ^ 2 * P0 / (16 * ((3141592 : ℝ) / 1000000) ^ 2 * Q0) := by
    gcongr
  have hcomb : T ^ 2 * P0 / (16 * Real.pi ^ 2 * Q0) ≤ (13126 : ℝ) / 100000 :=
    hstep2.trans hstep1
  have hrew : (Real.pi ^ 2 / 2) * (T ^ 2 / (16 * Real.pi ^ 2)) * P0 / Q0 =
      (Real.pi ^ 2 / 2) * (T ^ 2 * P0 / (16 * Real.pi ^ 2 * Q0)) := by
    field_simp [Real.pi_ne_zero, hQ0.ne']
  rw [hrew]
  exact mul_le_mul_of_nonneg_left hcomb (by positivity)

/-- **Rogers upper bound in dimension four.** Follows immediately from the sharper
Cohn–Elkies (2003) bound `0.13126 ≤ 0.13127`. -/
theorem upperBound_CE2003_Rogers_proved :
    spherePackingDensity4 ≤ ENNReal.ofReal ((Real.pi ^ 2 / 2) * ((13127 : ℝ) / 100000)) := by
  refine upperBound_CE2003_new_proved.trans (ENNReal.ofReal_le_ofReal ?_)
  have hpi : 0 ≤ Real.pi ^ 2 / 2 := by positivity
  nlinarith

end MathlibExt.Geometry.SpherePackingD4Cert
