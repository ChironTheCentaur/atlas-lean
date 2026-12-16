/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.WeightedFlags.IntegralTestTree
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Choose.Basic

/-!
# Fast forms of the scalar integral test

Faster computable forms of the pieces of Jaswal's integral test (field `scalar`, `ineq25Test 42`),
each proved equal to the package definition, so that a check by `decide +kernel` may use them.

* `pascal`: a change of basis by Pascal steps, `O(n²)` additions and no binomial coefficients;
  `changeF`, `halfLF` and `halfRF` are `change`, `halfL` and `halfR` (`changeF_eq`, `halfLF_eq`,
  `halfRF_eq`).
* `transposeS`, `chunks`: a structural transpose and a one-pass cut into blocks, equal to
  `transpose` and to the `drop`/`take` blocks on rows of the stated length (`transposeS_eq`,
  `chunks_eq`); `splitTF` is `splitT` on a tensor whose rows have the right length (`splitTF_eq`).
* `wtab`, `boundT`, `boxMissedF`: the weights and factorials of `bound` computed once per box and
  read in step with the coefficients; `boxMissedF` is `boxMissedC` (`boxMissedF_eq`).
* `convRow`, `convertOfRows`, `convertF`: the root tensor cut by the power `k` of `η`, with the fast
  change of basis; `convertF` is `convert` (`convertF_eq`).
* `BoxTree.PassesF`: `Passes` with the fast forms; it implies `Passes`, so a passing tree on
  `convertF (termsB 42) 42` gives the field `scalar` (`ineq25Check_of_passesF`).
-/

@[expose] public section

namespace D4Packing.Scalar.Dep

open Finset

/-! ## The binomial coefficient -/

theorem bin_succ (n k : ℕ) : bin n (k + 1) = bin n k * (n - k) / (k + 1) := by
  simp [bin, List.range_succ, List.foldl_append]

/-- `bin` is `Nat.choose`. -/
theorem bin_eq_choose (n k : ℕ) : bin n k = n.choose k := by
  induction k with
  | zero => simp [bin]
  | succ k ih =>
    rw [bin_succ, ih, ← Nat.choose_succ_right_eq]
    exact Nat.mul_div_cancel _ (Nat.succ_pos k)

/-- A sum over `List.range` is the `Finset` sum over `range`. -/
theorem list_sum_range {M : Type*} [AddCommMonoid M] (m : ℕ) (f : ℕ → M) :
    ((List.range m).map f).sum = ∑ i ∈ range m, f i := by
  induction m with
  | zero => simp
  | succ m ih => simp [List.range_succ, Finset.sum_range_succ, ih]

/-! ## Pascal steps -/

/-- One Pascal step: multiply the homogeneous polynomial with coefficients `g` by `s + c u` and add
`a sᵐ`, `m` being the new degree. -/
def pstep (c : ℤ) (g : List ℤ) (a : ℤ) : List ℤ :=
  List.zipWith (· + ·) (g.map (c * ·) ++ [a]) (0 :: g)

/-- `Σᵢ vsᵢ sⁱ (s + c u)^(L−1−i)` in the basis `sʲ u^(L−1−j)`, `L` the length of `vs`. -/
def pascal (c : ℤ) (vs : List ℤ) : List ℤ := vs.foldl (pstep c) []

/-- Entry `j` of `pascal c vs` with `L` the length of `vs` and `w i = vsᵢ`. -/
def pent (c : ℤ) (w : ℕ → ℤ) (L j : ℕ) : ℤ :=
  ∑ i ∈ range (j + 1), c ^ (L - 1 - j) * ((L - 1 - i).choose (j - i) : ℤ) * w i

/-- Entry `k + 1 < L` of a Pascal step. -/
theorem pent_step_mid (c : ℤ) (w w' : ℕ → ℤ) (L k : ℕ) (hk : k + 1 < L)
    (hw : ∀ i < L, w' i = w i) :
    c * pent c w L (k + 1) + pent c w L k = pent c w' (L + 1) (k + 1) := by
  unfold pent
  rw [Finset.sum_range_succ (n := k + 1), Finset.sum_range_succ (n := k + 1), mul_add,
    Finset.mul_sum, add_right_comm, ← Finset.sum_add_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    rw [hw i (by omega)]
    have e1 : L - i = (L - 1 - i) + 1 := by omega
    have e2 : k + 1 - i = (k - i) + 1 := by omega
    have e3 : L + 1 - 1 - (k + 1) = (L - 1 - (k + 1)) + 1 := by omega
    have e4 : L - 1 - k = (L - 1 - (k + 1)) + 1 := by omega
    rw [show L + 1 - 1 - i = L - i by omega, e1, e2, Nat.choose_succ_succ', e3, e4]
    push_cast
    ring
  · rw [hw (k + 1) hk]
    simp only [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one]
    rw [show L + 1 - 1 - (k + 1) = (L - 1 - (k + 1)) + 1 by omega, pow_succ]
    ring

/-- Entry `0` of a Pascal step, `0 < L`. -/
theorem pent_step_zero (c : ℤ) (w w' : ℕ → ℤ) (L : ℕ) (hL : 0 < L)
    (hw : ∀ i < L, w' i = w i) : c * pent c w L 0 = pent c w' (L + 1) 0 := by
  simp only [pent, zero_add, Finset.sum_range_one, Nat.sub_zero, Nat.choose_zero_right,
    Nat.cast_one, hw 0 hL, Nat.add_sub_cancel]
  rw [show L = (L - 1) + 1 by omega, pow_succ]
  simp only [Nat.add_sub_cancel]
  ring

/-- The last entry `k + 1 = L` of a Pascal step. -/
theorem pent_step_last (c : ℤ) (w w' : ℕ → ℤ) (L k : ℕ) (hk : k + 1 = L) (a : ℤ)
    (hw : ∀ i < L, w' i = w i) (ha : w' L = a) :
    a + pent c w L k = pent c w' (L + 1) (k + 1) := by
  subst hk
  unfold pent
  rw [Finset.sum_range_succ (n := k + 1)]
  simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul, Nat.choose_zero_right,
    Nat.cast_one, ha]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  rw [hw i (by omega), show k + 1 - i = k - i + 1 by omega, Nat.choose_self, Nat.choose_self]

theorem pascal_eq (c : ℤ) (vs : List ℤ) :
    pascal c vs = (List.range vs.length).map (pent c (fun i => vs.getD i 0) vs.length) := by
  induction vs using List.reverseRecOn with
  | nil => rfl
  | append_singleton vs a ih =>
    have hp : pascal c (vs ++ [a]) = pstep c (pascal c vs) a := by
      simp [pascal, List.foldl_append]
    rw [hp, ih]
    apply List.ext_getElem
    · simp [pstep]
    intro j h1 h2
    simp only [List.length_append, List.length_singleton] at h2
    simp only [pstep, List.getElem_zipWith, List.getElem_map, List.getElem_range]
    have hw : ∀ i < vs.length, (vs ++ [a]).getD i 0 = vs.getD i 0 := by
      intro i hi
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
    have ha : (vs ++ [a]).getD vs.length 0 = a := by simp
    simp only [List.length_append, List.length_singleton, List.length_map,
      List.length_range] at h2 ⊢
    rcases j with _ | k
    · rcases Nat.eq_zero_or_pos vs.length with h0 | h0
      · obtain rfl : vs = [] := List.eq_nil_of_length_eq_zero h0
        simp [pent]
      · rw [List.getElem_append_left (by simpa using h0)]
        simp only [List.getElem_map, List.getElem_range, List.getElem_cons_zero, add_zero]
        exact pent_step_zero c _ _ _ h0 hw
    · simp only [List.getElem_cons_succ, List.getElem_map, List.getElem_range]
      rcases Nat.lt_or_ge (k + 1) vs.length with hk | hk
      · rw [List.getElem_append_left (by simpa using hk)]
        simp only [List.getElem_map, List.getElem_range]
        exact pent_step_mid c _ _ _ _ hk hw
      · rw [List.getElem_append_right (by simpa using hk)]
        simp only [List.getElem_singleton]
        exact pent_step_last c _ _ _ _ (by omega) a hw ha

/-! ## The change of basis and the de Casteljau halves -/

/-- The first `n` coefficients of `v`, padded with zeros. -/
def padTo (n : ℕ) (v : List ℤ) : List ℤ := (v ++ List.replicate n 0).take n

theorem length_padTo (n : ℕ) (v : List ℤ) : (padTo n v).length = n := by
  simp [padTo]

theorem getD_padTo {n j : ℕ} (v : List ℤ) (hj : j < n) : (padTo n v).getD j 0 = coef v j := by
  unfold padTo coef
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hj, ite_true]
  rcases Nat.lt_or_ge j v.length with h | h
  · rw [List.getElem?_append_left h]
  · rw [List.getElem?_append_right h, List.getElem?_eq_none h]
    simp [show j - v.length < n by omega]

/-- `change` by Pascal steps. -/
def changeF (n : ℕ) (v : List ℤ) : List ℤ := pascal 1 (padTo (n + 1) v)

theorem changeF_eq (n : ℕ) (v : List ℤ) : changeF n v = change n v := by
  rw [changeF, pascal_eq, length_padTo, change]
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  rw [list_sum_range, pent]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  rw [getD_padTo v (by omega), bin_eq_choose, one_pow, one_mul, Nat.add_sub_cancel]

/-- `halfL` by Pascal steps. -/
def halfLF (v : List ℤ) : List ℤ := if v = [] then [0] else pascal 2 v

theorem halfLF_eq (v : List ℤ) : halfLF v = halfL v := by
  rcases eq_or_ne v [] with rfl | hv
  · rfl
  simp only [halfLF, hv, ↓reduceIte]
  rw [pascal_eq, halfL]
  have hL : v.length - 1 + 1 = v.length := Nat.sub_add_cancel (List.length_pos_iff.2 hv)
  simp only [hL]
  apply List.map_congr_left
  intro j hj
  rw [list_sum_range, pent]
  apply Finset.sum_congr rfl
  intro i hi
  rw [bin_eq_choose]
  rfl

/-- `halfR` by Pascal steps. -/
def halfRF (v : List ℤ) : List ℤ := (halfLF v.reverse).reverse

theorem halfRF_eq (v : List ℤ) : halfRF v = halfR v := by
  rw [halfRF, halfLF_eq, halfR]

/-! ## Structural transposes and blocks -/

/-- The transpose of a matrix whose rows all have length `ncols`, by zipping rows. -/
def transposeS (ncols : ℕ) (M : Mat) : Mat :=
  M.foldr (fun row acc => List.zipWith List.cons row acc) (List.replicate ncols [])

theorem length_transpose (M : Mat) (ncols : ℕ) : (transpose M ncols).length = ncols := by
  simp [transpose]

theorem transposeS_eq {ncols : ℕ} :
    ∀ M : Mat, (∀ row ∈ M, row.length = ncols) → transposeS ncols M = transpose M ncols
  | [], _ => by
    apply List.ext_getElem <;> simp [transposeS, transpose]
  | row :: M, h => by
    have ih := transposeS_eq M (fun r hr => h r (List.mem_cons_of_mem _ hr))
    have hrow := h row List.mem_cons_self
    change List.zipWith List.cons row (transposeS ncols M) = _
    rw [ih]
    apply List.ext_getElem
    · simp [length_transpose, hrow]
    intro j h1 h2
    have hj : j < row.length := by simp [length_transpose] at h2; omega
    simp [transpose, coef, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]

/-- `l` cut into `m` blocks of length `k`. -/
def chunks (k : ℕ) : ℕ → List ℤ → Mat
  | 0, _ => []
  | m + 1, l => l.take k :: chunks k m (l.drop k)

theorem chunks_eq (k : ℕ) :
    ∀ (m : ℕ) (l : List ℤ),
      chunks k m l = (List.range m).map fun i => (l.drop (i * k)).take k
  | 0, _ => rfl
  | m + 1, l => by
    rw [chunks, chunks_eq k m, List.range_succ_eq_map]
    simp [List.drop_drop, Nat.succ_mul, Nat.add_comm]

/-! ## Halving a tensor -/

theorem length_halfL {v : List ℤ} (hv : v ≠ []) : (halfL v).length = v.length := by
  have := List.length_pos_iff.2 hv
  simp only [halfL, List.length_map, List.length_range]
  omega

theorem length_halfR {v : List ℤ} (hv : v ≠ []) : (halfR v).length = v.length := by
  simp [halfR, length_halfL (List.reverse_ne_nil_iff.2 hv)]

/-- `splitT` with blocks cut in one pass, structural transposes and Pascal halves. -/
def splitTF (U : Mat) (n r : ℕ) (axis : Bool) (side : Bool) : Mat :=
  U.map fun row =>
    let V : Mat := chunks (r + 1) (n + 1) row
    let h := if side then halfRF else halfLF
    let W : Mat := if axis then V.map h else transposeS (n + 1) ((transposeS (r + 1) V).map h)
    W.flatten

theorem rowsOK_iff {n r : ℕ} {U : Mat} :
    BoxTree.RowsOK n r U ↔ ∀ row ∈ U, row.length = (n + 1) * (r + 1) := by
  simp [BoxTree.RowsOK, List.all_eq_true]

theorem splitTF_eq {n r : ℕ} {U : Mat} (hU : BoxTree.RowsOK n r U) (axis side : Bool) :
    splitTF U n r axis side = splitT U n r axis side := by
  rw [rowsOK_iff] at hU
  have hh : (if side then halfRF else halfLF) = (if side then halfR else halfL) := by
    cases side
    · exact funext halfLF_eq
    · exact funext halfRF_eq
  have hlen : ∀ v : List ℤ, v ≠ [] → ((if side then halfR else halfL) v).length = v.length := by
    intro v hv
    cases side
    · exact length_halfL hv
    · exact length_halfR hv
  unfold splitTF splitT
  apply List.map_congr_left
  intro row hrow
  have hr := hU row hrow
  simp only [chunks_eq, hh]
  cases axis
  · have hV : ∀ c ∈ (List.range (n + 1)).map (fun k => (row.drop (k * (r + 1))).take (r + 1)),
        c.length = r + 1 := by
      intro c hc
      simp only [List.mem_map, List.mem_range] at hc
      obtain ⟨k, hk, rfl⟩ := hc
      have : (k + 1) * (r + 1) ≤ (n + 1) * (r + 1) := Nat.mul_le_mul_right _ hk
      simp only [List.length_take, List.length_drop, hr]
      rw [Nat.succ_mul] at this
      omega
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [transposeS_eq _ hV, transposeS_eq]
    intro c hc
    simp only [List.mem_map] at hc
    obtain ⟨d, hd, rfl⟩ := hc
    simp only [transpose, List.mem_map, List.mem_range] at hd
    obtain ⟨j, _, rfl⟩ := hd
    rw [hlen _ (by simp)]
    simp
  · rfl

/-! ## The test of a box -/

/-- The table `(j! (n−j)!, (weight n θ)ⱼ)` for `j ≤ n`, computed once per box. -/
def wtab (n : ℕ) (θ : ℚ) : List (ℤ × ℤ) :=
  let w := weight n θ
  (List.range (n + 1)).map fun j => ((Nat.factorial j : ℤ) * (Nat.factorial (n - j) : ℤ), coef w j)

/-- `bound` with its weights and factorials read from a table, in step with the coefficients. -/
def boundT (v : List ℤ) (tab : List (ℤ × ℤ)) : ℤ :=
  let step := fun (acc : ℤ × ℤ) (x : ℤ × ℤ × ℤ) =>
    let z := min acc.1 (x.1 * x.2.1)
    (z, acc.2 + z * x.2.2)
  (v.zip tab).foldl step (coef v 0 * (tab.headD (0, 0)).1, 0) |>.2

theorem zip_map_range {α : Type*} (v : List ℤ) (f : ℕ → α) :
    v.zip ((List.range v.length).map f) = ((List.range v.length).zip v).map
      fun p => (p.2, f p.1) := by
  apply List.ext_getElem <;> simp

theorem boundT_wtab (v : List ℤ) (θ : ℚ) : boundT v (wtab (v.length - 1) θ) = bound v θ := by
  rcases eq_or_ne v [] with rfl | hv
  · rfl
  have hL : v.length - 1 + 1 = v.length := Nat.sub_add_cancel (List.length_pos_iff.2 hv)
  unfold boundT wtab bound
  simp only [hL, zip_map_range, List.foldl_map]
  have h0 : ((List.map (fun j => ((Nat.factorial j : ℤ) * (Nat.factorial (v.length - 1 - j) : ℤ),
      coef (weight (v.length - 1) θ) j)) (List.range v.length)).headD (0, 0)).1 =
      (Nat.factorial (v.length - 1) : ℤ) := by
    rw [← hL]
    simp [List.range_succ_eq_map]
  rw [h0]
  congr 2
  funext acc jv
  simp [mul_assoc]

/-- `boxMissedC` with the columns taken by a structural transpose and the bound read from the
table `tab`, under the flag `ok` for `weightOK`. -/
def boxMissedT (U : Mat) (n r : ℕ) (x B dx dB : ℚ) (ok : Bool) (tab : List (ℤ × ℤ)) :
    Option ℕ :=
  let ncol := (n + 1) * (r + 1)
  ((List.range ncol).zip (transposeS ncol U)).foldl (fun acc jm =>
    acc.bind fun miss =>
      let j := jm.1
      let m := jm.2
      if m.all (0 ≤ ·) then some miss
      else (if ok then some (boundT m tab) else none).bind fun v =>
        if 0 ≤ v then some miss
        else
          let k := j / (r + 1)
          let l := j % (r + 1)
          if (k = 0 ∨ k = n) ∧ (l = 0 ∨ l = r) then
            let a := x + (if k = n then dx else 0)
            let b := B + (if l = r then dB else 0)
            (boundC m (thetaOf a b)).bind fun w => if 0 ≤ w then some (miss + 1) else none
          else some (miss + 1)) (some 0)

/-- `boxMissedC` with the weight table computed once for the box. -/
def boxMissedF (U : Mat) (n r : ℕ) (x B dx dB : ℚ) : Option ℕ :=
  let θ := thetaOf x B
  boxMissedT U n r x B dx dB (weightOK (U.length - 1) θ) (wtab (U.length - 1) θ)

theorem zip_range_transpose (U : Mat) (ncol : ℕ) :
    (List.range ncol).zip (transpose U ncol) =
      (List.range ncol).map fun j => (j, U.map fun row => coef row j) := by
  apply List.ext_getElem <;> simp [transpose]

theorem boxMissedF_eq {n r : ℕ} {U : Mat} (hU : BoxTree.RowsOK n r U) (x B dx dB : ℚ) :
    boxMissedF U n r x B dx dB = boxMissedC U n r x B dx dB := by
  rw [rowsOK_iff] at hU
  unfold boxMissedF boxMissedT boxMissedC
  dsimp only
  rw [transposeS_eq U hU, zip_range_transpose, List.foldl_map]
  congr 1
  funext acc j
  have hb : ∀ m : List ℤ, m.length = U.length →
      (if weightOK (U.length - 1) (thetaOf x B) then
        some (boundT m (wtab (U.length - 1) (thetaOf x B))) else none) =
        boundC m (thetaOf x B) := by
    intro m hm
    rw [boundC, ← hm, boundT_wtab]
  simp only [hb _ (List.length_map _)]

/-! ## The root tensor -/

/-- Row `k` of the root tensor before the change of basis in `η`: the coefficient of `ηᵏ`, in the
Bernstein bases in `ξ` and `B`, computed with Pascal changes of basis and structural transposes. -/
def convRow (t : List Term) (N k : ℕ) : List ℤ :=
  let dx := 2 * N + 2
  let db := 3 * N + 4
  let extra := (List.range (N + 1)).map fun l => pmul (pmon l) (ppow two_plus_X (N - l))
  let base : ℕ → List ℤ := fun x =>
    ((t.filter fun tm => decide (k ≤ tm.1) && tm.2.1 == x).map fun tm => tm.2.2).foldl padd []
  let columns : List (List ℤ) := (List.range (dx + 1)).map fun xc =>
    ((List.range (N - k + 1)).flatMap fun l =>
      if l ≤ xc ∧ xc - l ≤ N + 2 then
        [psmul (bin (N - k) l : ℤ) (pmul (extra.getD l []) (base (xc - l)))]
      else []).foldl padd []
  let colsB := columns.map (changeF db)
  let W := transposeS (dx + 1) (transposeS (db + 1) colsB |>.map (changeF dx))
  W.flatten

/-- The root tensor from its rows `convRow t N k`, `k ≤ N`: the change of basis in `η`. -/
def convertOfRows (N : ℕ) (rows : Mat) : Mat :=
  transposeS (N + 1) ((transposeS ((2 * N + 3) * (3 * N + 5)) rows).map (changeF N))

/-- `convert` with Pascal changes of basis and structural transposes, cut by rows `k`. -/
def convertF (t : List Term) (N : ℕ) : Mat :=
  convertOfRows N ((List.range (N + 1)).map (convRow t N))

theorem length_change (n : ℕ) (v : List ℤ) : (change n v).length = n + 1 := by
  simp [change]

theorem transposeS_map_change {α : Type*} (n : ℕ) (L : List α) (f : α → List ℤ) :
    transposeS (n + 1) (L.map fun a => change n (f a)) =
      transpose (L.map fun a => change n (f a)) (n + 1) := by
  apply transposeS_eq
  intro row hrow
  simp only [List.mem_map] at hrow
  obtain ⟨a, _, rfl⟩ := hrow
  exact length_change n _

theorem transposeS_change (n : ℕ) (L : Mat) :
    transposeS (n + 1) (L.map (change n)) = transpose (L.map (change n)) (n + 1) :=
  transposeS_map_change n L id

theorem length_flatten_transpose (Y : Mat) (a : ℕ) :
    (transpose Y a).flatten.length = a * Y.length := by
  simp [transpose, List.length_flatten, Function.comp_def, List.sum_replicate]

theorem convertF_eq (t : List Term) (N : ℕ) : convertF t N = convert t N := by
  have hc : changeF = change := funext fun n => funext (changeF_eq n)
  unfold convertF convertOfRows convRow convert
  dsimp only
  simp only [hc, transposeS_change]
  rw [transposeS_eq]
  intro row hrow
  simp only [List.mem_map, List.mem_range] at hrow
  obtain ⟨k, _, rfl⟩ := hrow
  rw [length_flatten_transpose]
  simp [length_transpose]

/-! ## The subdivision with the fast forms -/

namespace BoxTree

/-- `Passes` with `boxMissedF` and `splitTF`. -/
def PassesF (n r : ℕ) : BoxTree → Mat → ℕ → ℚ → ℚ → ℚ → ℚ → Prop
  | leaf, U, _, x, B, dx, dB => RowsOK n r U ∧ boxMissedF U n r x B dx dB = some 0
  | node t0 t1, U, plen, x, B, dx, dB =>
    RowsOK n r U ∧ (∃ k, boxMissedF U n r x B dx dB = some (k + 1)) ∧ plen < 12 ∧
      let axisB : Bool := plen % 2 == 0
      let dx' := if axisB then dx else dx / 2
      let dB' := if axisB then dB / 2 else dB
      PassesF n r t0 (splitTF U n r axisB false) (plen + 1) x B dx' dB' ∧
      PassesF n r t1 (splitTF U n r axisB true) (plen + 1)
        (if axisB then x else x + dx') (if axisB then B + dB' else B) dx' dB'

theorem PassesF.passes {n r : ℕ} :
    ∀ (t : BoxTree) (U : Mat) (plen : ℕ) (x B dx dB : ℚ),
      t.PassesF n r U plen x B dx dB → t.Passes n r U plen x B dx dB
  | leaf, U, plen, x, B, dx, dB, ⟨hrow, hmiss⟩ => ⟨hrow, by rwa [← boxMissedF_eq hrow]⟩
  | node t0 t1, U, plen, x, B, dx, dB, ⟨hrow, ⟨k, hmiss⟩, hplen, h0, h1⟩ => by
    refine ⟨hrow, ⟨k, by rwa [← boxMissedF_eq hrow]⟩, hplen, ?_, ?_⟩
    · rw [← splitTF_eq hrow]
      exact PassesF.passes t0 _ _ _ _ _ _ h0
    · rw [← splitTF_eq hrow]
      exact PassesF.passes t1 _ _ _ _ _ _ h1

end BoxTree

/-- The field `scalar` of Jaswal's certificate checks from a subdivision of depth at most `12`
that passes with the fast forms, on the root tensor `convertF`. -/
theorem ineq25Check_of_passesF (hconv : convertOK (termsB 42) 42 = true) (t : BoxTree)
    (ht : t.PassesF 86 130 (convertF (termsB 42) 42) 0 0 0 1 1) (hdepth : t.depth ≤ 12) :
    D4Packing.Scalar.Ineq25Check := by
  rw [convertF_eq] at ht
  exact ineq25Check_of_passes hconv t (BoxTree.PassesF.passes t _ _ _ _ _ _ ht) hdepth

end D4Packing.Scalar.Dep
