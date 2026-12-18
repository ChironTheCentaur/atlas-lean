/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.WeightedFlags.RootBound
public import MathlibExt.Geometry.SpherePackingDimensionFour.WeightedFlags.RootBernstein
public import MathlibExt.Geometry.SpherePackingDimensionFour.WeightedFlags.PackedLeafTest
public import MathlibExt.RingTheory.Polynomial.PackedSubdivision
public import MathlibExt.RingTheory.MvPolynomial.BernsteinSubdivision

/-!
# From the root tensor to a leaf, on the packed layout

The root tensor `rootP` (`RootBound`) holds, in lane `i + 43 b + 3741 x` (66 bits), a rounded-down
normalized Bernstein coefficient of `E` of index `(i, x, b)` along `(r, ξ, B)`, plus `2⁵⁰`. A leaf
of the subdivision tree is reached by halvings, along `B` at even depth and along `ξ` at odd
depth, then a cut along `r` at `p / 2¹²`. This file runs that path on the packed layout and proves
what every lane of the result is a lower bound of.

* `idx ℓ` is the index `(i, x, b)` of lane `ℓ` (`idx_enc`).
* `zB`, `zX`, `zR`, `lowH`, `lowC` are the masks the packed halvings need on this layout
  (strides `43`, `3741`, `1`), each identified with its lane form.
* `walkP k path P` runs the halvings (`true` = right half), starting at depth `k`;
  `leafP path p = cutP p (walkP 0 path rootN)`, with `rootN` the root written so that the
  kernel can compute it (`rootN_eq`).
* `mWalk` / `mLeaf` are the same subdivisions of a real tensor indexed by `Fin 3 → ℕ`, with the
  `MvPolynomial` Bernstein library (`MvPolynomial.bernsteinSubdivideLeft` / `Right`).
* **`leafP_lanes`**: every lane of `leafP path p`, less `2⁵⁰`, is at most `2⁻⁹²` times the same
  lane of `mLeaf path p (bernsteinCoeff nDeg (Edep (termsB 42)))`: the rounded packed path stays
  below the exact subdivision of the exact Bernstein coefficients of `E`
  (`root_lower` from `root_lane` and `bernsteinCoeff_Edep`, then `Nat.lanes_halfLP` /
  `Nat.lanes_halfRP` at each step).
* **`leafP_sound`** / **`leafP_chunk_sound`**: if the leaf test `leafPass` passes on `leafP path p`
  (whole, or on a block of columns), then for every column `c = b + 87 x` and every continuous `η`
  with `0 ≤ η(ω) ≤ 1 − θω²`, `∫₀¹ Σᵢ C(42,i) dᵢ η(ω)ⁱ(1−η(ω))⁴²⁻ⁱ dω ≥ 0`, where `dᵢ` is the
  exact subdivided Bernstein coefficient of `E` of index `(i, x, b)`.
-/

@[expose] public section

set_option autoImplicit false

namespace D4Packing.Scalar.Dep.Root

open Nat MvPolynomial bernsteinPolynomial

/-! ## Lanes of a number -/

theorem eq_lanePack_lane {w : ℕ} : ∀ {L x : ℕ}, x < 2 ^ (w * L) → x = lanePack w L (lane w x)
  | 0, x, h => by simp at h; simp [h, lanePack]
  | L + 1, x, h => by
    have hy := eq_lanePack_lane (L := L) (x := x % 2 ^ (w * L)) (Nat.mod_lt _ (by positivity))
    rw [lanePack_succ, ← lanePack_congr (f := lane w (x % 2 ^ (w * L))) (fun i hi => lane_mod x hi),
      ← hy]
    have h1 : x >>> (w * L) < 2 ^ w := by
      rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (by positivity), ← Nat.pow_add]
      rw [show w + w * L = w * (L + 1) by ring]; exact h
    have h2 : lane w x L = x / 2 ^ (w * L) := by
      rw [lane, Nat.mod_eq_of_lt h1, Nat.shiftRight_eq_div_pow]
    rw [h2]
    exact (Nat.div_add_mod x _).symm

/-- `2^w − 2^B` in every lane: a lane `f i < 2^w` with no bit in common is below `2^B`. -/
theorem lanesLt_of_land {w B L : ℕ} (hw : 0 < w) (hBw : B ≤ w) {f : ℕ → ℕ} (hf : LanesLt w L f)
    (h : lanePack w L f &&& rep (2 ^ w - 2 ^ B) w L = 0) : LanesLt B L f := by
  have hm : LanesLt w L (fun _ => 2 ^ w - 2 ^ B) := fun _ _ => by
    have := Nat.two_pow_pos B; have := Nat.two_pow_pos w
    change 2 ^ w - 2 ^ B < 2 ^ w; omega
  rw [rep_eq _ hw, lanePack_land hw hf (fun i hi => hm i hi)] at h
  intro i hi
  have hl := congrArg (fun x => lane w x i) h
  simp only [lane_lanePack (fun j hj => lt_of_le_of_lt Nat.and_le_right (hm j hj)), hi,
    ↓reduceIte] at hl
  change _ = lane w 0 i at hl
  simp only [lane, Nat.zero_shiftRight, Nat.zero_mod] at hl
  apply Nat.lt_pow_two_of_testBit
  intro r hr
  by_cases hrw : r < w
  · have hb : (2 ^ w - 2 ^ B).testBit r = true := by
      rw [show 2 ^ w - 2 ^ B = (2 ^ (w - B) - 1) <<< B by
        rw [Nat.shiftLeft_eq, Nat.sub_mul, one_mul, ← Nat.pow_add, Nat.sub_add_cancel hBw]]
      rw [Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
      simp [hr]; omega
    have := congrArg (fun x => x.testBit r) hl
    simp only [Nat.testBit_and, hb, Bool.and_true, Nat.zero_testBit] at this
    exact this
  · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (hf i hi)
      (Nat.pow_le_pow_right (by norm_num) (by omega)))

/-! ## The layout -/

/-- Lanes of the tensor: `43 × 87 × 45`. -/
abbrev L : ℕ := 168345

/-- The index `(i, x, b)` (along `r`, `ξ`, `B`) of lane `ℓ`. -/
def idx (ℓ : ℕ) : Fin 3 → ℕ := ![axIdx 1 42 ℓ, axIdx 3741 44 ℓ, axIdx 43 86 ℓ]

theorem idx_enc {i x b : ℕ} (hi : i ≤ 42) (hx : x ≤ 44) (hb : b ≤ 86) :
    idx (i + 43 * b + 3741 * x) = ![i, x, b] := by
  funext k
  fin_cases k <;> simp [idx, axIdx] <;> omega

theorem enc_idx {ℓ : ℕ} (hℓ : ℓ < L) : idx ℓ 0 + 43 * idx ℓ 2 + 3741 * idx ℓ 1 = ℓ := by
  simp only [L] at hℓ
  simp [idx, axIdx]; omega

theorem idx_le {ℓ : ℕ} : idx ℓ 0 ≤ 42 ∧ idx ℓ 1 ≤ 44 ∧ idx ℓ 2 ≤ 86 :=
  ⟨axIdx_le _ _ _, axIdx_le _ _ _, axIdx_le _ _ _⟩

/-- Moving inside a fiber along `B` changes only the index `b`. -/
theorem idx_B {ℓ j : ℕ} (hj : j ≤ 86) :
    idx (ℓ - 43 * axIdx 43 86 ℓ + 43 * j) = Function.update (idx ℓ) 2 j := by
  funext k
  fin_cases k <;> simp [idx, axIdx, Function.update] <;> omega

theorem idx_B' {ℓ j : ℕ} (hj : axIdx 43 86 ℓ + j ≤ 86) :
    idx (ℓ + 43 * j) = Function.update (idx ℓ) 2 (idx ℓ 2 + j) := by
  simp only [idx, axIdx] at hj ⊢
  funext k
  fin_cases k <;> simp [Function.update] <;> omega

theorem idx_X {ℓ j : ℕ} (hj : j ≤ 44) :
    idx (ℓ - 3741 * axIdx 3741 44 ℓ + 3741 * j) = Function.update (idx ℓ) 1 j := by
  funext k
  fin_cases k <;> simp [idx, axIdx, Function.update] <;> omega

theorem idx_X' {ℓ j : ℕ} (hj : axIdx 3741 44 ℓ + j ≤ 44) :
    idx (ℓ + 3741 * j) = Function.update (idx ℓ) 1 (idx ℓ 1 + j) := by
  simp only [idx, axIdx] at hj ⊢
  funext k
  fin_cases k <;> simp [Function.update] <;> omega

theorem idx_R {ℓ j : ℕ} (hj : j ≤ 42) :
    idx (ℓ - 1 * axIdx 1 42 ℓ + 1 * j) = Function.update (idx ℓ) 0 j := by
  funext k
  fin_cases k <;> simp [idx, axIdx, Function.update] <;> omega

/-! ## Masks -/

/-- The low `65` bits of every lane (a halving divides by `2`). -/
def lowH : ℕ := rep (2 ^ 65 - 1) 66 L

/-- The low `54` bits of every lane (the cut divides by `2¹²`). -/
def lowC : ℕ := rep (2 ^ 54 - 1) 66 L

/-- Index `b = 0`: the first `43` lanes of every block of `3741`. -/
def zB : ℕ := rep (rep (2 ^ 66 - 1) 66 43) (66 * 3741) 45

/-- Index `x = 0`: the first `3741` lanes. -/
def zX : ℕ := rep (2 ^ 66 - 1) 66 3741

/-- Index `i = 0`: one lane in `43`. -/
def zR : ℕ := rep (2 ^ 66 - 1) (66 * 43) 3915

/-- Lanes `54` to `65` of every lane. -/
def hiC : ℕ := rep (2 ^ 66 - 2 ^ 54) 66 L

theorem lowH_eq : lowH = lanePack 66 L (fun _ => 2 ^ (66 - 1) - 1) := rep_eq _ (by norm_num) _

theorem lowC_eq : lowC = lanePack 66 L (fun _ => 2 ^ (66 - 12) - 1) := rep_eq _ (by norm_num) _

theorem zX_eq : zX = lanePack 66 (3741 * (44 + 1) * 1)
    (fun ℓ => if axIdx 3741 44 ℓ = 0 then 2 ^ 66 - 1 else 0) := by
  rw [zX, rep_eq _ (by norm_num), lanePack_of_zero (L := 3741) (M := 3741 * (44 + 1) * 1)
    (by norm_num)]
  · exact lanePack_congr fun ℓ hℓ => by simp [axIdx, Nat.div_eq_of_lt hℓ]
  · intro ℓ h1 h2
    have : ¬ ℓ / 3741 % 45 = 0 := by omega
    simp [axIdx, this]

theorem zR_eq : zR = lanePack 66 (1 * (42 + 1) * 3915)
    (fun ℓ => if axIdx 1 42 ℓ = 0 then 2 ^ 66 - 1 else 0) := by
  have h1 : 2 ^ 66 - 1 = lanePack 66 43 (fun r => if r = 0 then 2 ^ 66 - 1 else 0) := by
    rw [lanePack_of_zero (L := 1) (by norm_num) (fun i h _ => by simp [show i ≠ 0 by omega])]
    simp [lanePack]
  rw [zR, rep_eq _ (by norm_num)]
  rw [show (fun _ : ℕ => 2 ^ 66 - 1) =
      fun _ => lanePack 66 43 (fun r => if r = 0 then 2 ^ 66 - 1 else 0) from funext fun _ => h1,
    lanePack_regroup 66 43 (by norm_num)]
  exact lanePack_congr fun ℓ _ => by simp [axIdx]

theorem zB_eq : zB = lanePack 66 (43 * (86 + 1) * 45)
    (fun ℓ => if axIdx 43 86 ℓ = 0 then 2 ^ 66 - 1 else 0) := by
  have h1 : rep (2 ^ 66 - 1) 66 43 =
      lanePack 66 3741 (fun r => if r < 43 then 2 ^ 66 - 1 else 0) := by
    rw [rep_eq _ (by norm_num), lanePack_of_zero (L := 43) (M := 3741) (by norm_num)
      (fun i h _ => by simp [show ¬ i < 43 by omega])]
    exact lanePack_congr fun i hi => by simp [hi]
  rw [zB, h1, rep_eq _ (by norm_num), lanePack_regroup 66 3741 (by norm_num)]
  refine lanePack_congr fun ℓ hℓ => ?_
  have : (ℓ % 3741 < 43) ↔ (ℓ / 43 % 87 = 0) := by omega
  simp only [axIdx, this]
  rfl

/-! ## The packed path -/

/-- One halving along `B` (`true`: the right half). -/
def halfB (dir : Bool) (P : ℕ) : ℕ :=
  if dir then halfRP 66 43 (2 ^ 1 - 1) 1 1 lowH zB 86 P
  else halfLP 66 43 (2 ^ 1 - 1) 1 1 lowH zB 86 P

/-- One halving along `ξ`. -/
def halfX (dir : Bool) (P : ℕ) : ℕ :=
  if dir then halfRP 66 3741 (2 ^ 1 - 1) 1 1 lowH zX 44 P
  else halfLP 66 3741 (2 ^ 1 - 1) 1 1 lowH zX 44 P

/-- The halvings of a path from depth `k`: along `B` at even depth, along `ξ` at odd depth. -/
def walkP : ℕ → List Bool → ℕ → ℕ
  | _, [], P => P
  | k, d :: ds, P => walkP (k + 1) ds (if k % 2 = 0 then halfB d P else halfX d P)

theorem walkP_append : ∀ (a b : List Bool) (k P : ℕ),
    walkP k (a ++ b) P = walkP (k + a.length) b (walkP k a P)
  | [], _, _, _ => rfl
  | d :: a, b, k, P => by
    rw [List.cons_append, walkP, walkP, walkP_append a b, List.length_cons]
    congr 1
    omega

/-- The cut along `r` at `p / 2¹²`: the left part. -/
def cutP (p P : ℕ) : ℕ := halfLP 66 1 (2 ^ 12 - p) p 12 lowC zR 42 P

/-- The root tensor, as the kernel computes it: the 45 slices, lowest first. -/
noncomputable def rootN : ℕ := ofChunks (66 * 3741) rootSlices

/-- The leaf tensor at the end of `path`, cut at `p / 2¹²`. -/
noncomputable def leafP (path : List Bool) (p : ℕ) : ℕ := cutP p (walkP 0 path rootN)

theorem ofChunks_eq (b : ℕ) :
    ∀ l : List ℕ, ofChunks b l = lanePack b l.length (fun i => l.getD i 0)
  | [] => by simp [ofChunks, lanePack]
  | c :: l => by
    rw [ofChunks, ofChunks_eq b l, List.length_cons]
    simp only [lanePack]
    rw [Finset.sum_range_succ', Finset.mul_sum]
    simp only [List.getD_cons_succ, List.getD_cons_zero, mul_zero, pow_zero, mul_one]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_add, mul_one, pow_add]; ring

/-- A block of a number written by `ofChunks`: chunk `j`, cut to its low `m ≤ b` bits. -/
theorem block_of_ofChunks {b : ℕ} {l : List ℕ} (hl : ∀ i < l.length, l.getD i 0 < 2 ^ b) {j m : ℕ}
    (hj : j < l.length) (hm : m ≤ b) (hcm : l.getD j 0 < 2 ^ m) :
    (ofChunks b l >>> (b * j)) % 2 ^ m = l.getD j 0 := by
  have h1 : (ofChunks b l >>> (b * j)) % 2 ^ b = l.getD j 0 := by
    have := lane_lanePack (w := b) (L := l.length) (f := fun i => l.getD i 0) hl j
    rw [ofChunks_eq]
    simpa [lane, hj] using this
  rw [← Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hm), h1, Nat.mod_eq_of_lt hcm]

theorem rootN_eq : rootN = rootP := by
  rw [rootN, ofChunks_eq, rootP, show rootSlices.length = 45 from rfl]
  rfl

/-! ## The real path -/

/-- One real halving along coordinate `co` (`true`: the right half). -/
noncomputable def mHalf (co : Fin 3) (dir : Bool) (d : (Fin 3 → ℕ) → ℝ) : (Fin 3 → ℕ) → ℝ :=
  if dir then bernsteinSubdivideRight nDeg co ((1 : ℕ) / 2 ^ 1) d
  else bernsteinSubdivideLeft co ((1 : ℕ) / 2 ^ 1) d

/-- One real subdivision step at depth `k` (`B` at even depth, `ξ` at odd depth, `t = 1/2`). -/
noncomputable def mStep (k : ℕ) (dir : Bool) (d : (Fin 3 → ℕ) → ℝ) : (Fin 3 → ℕ) → ℝ :=
  if k % 2 = 0 then mHalf 2 dir d else mHalf 1 dir d

/-- The real subdivisions of a path from depth `k`. -/
noncomputable def mWalk : ℕ → List Bool → ((Fin 3 → ℕ) → ℝ) → (Fin 3 → ℕ) → ℝ
  | _, [], d => d
  | k, dir :: ds, d => mWalk (k + 1) ds (mStep k dir d)

/-- The real leaf: the path, then the left part along `r` at `p / 2¹²`. -/
noncomputable def mLeaf (path : List Bool) (p : ℕ) (d : (Fin 3 → ℕ) → ℝ) : (Fin 3 → ℕ) → ℝ :=
  bernsteinSubdivideLeft 0 ((p : ℝ) / 2 ^ 12) (mWalk 0 path d)

/-! ## Lower bounds through the path -/

attribute [local irreducible] Nat.lanePack rootN

/-- The invariant: the tensor is packed, its lanes are below `2⁵⁴`, and lane `ℓ`, less `2⁵⁰`, is
at most `S · d (idx ℓ)`. -/
def Lower (S : ℝ) (P : ℕ) (d : (Fin 3 → ℕ) → ℝ) : Prop :=
  ∃ f : ℕ → ℕ, P = lanePack 66 L f ∧ LanesLt 54 L f ∧
    ∀ ℓ < L, (((f ℓ : ℤ) - 2 ^ 50 : ℤ) : ℝ) ≤ S * d (idx ℓ)

section steps

variable {S : ℝ} {P : ℕ} {d : (Fin 3 → ℕ) → ℝ}

set_option maxRecDepth 100000 in
theorem lower_halfB (hS : 0 ≤ S) (dir : Bool) (h : Lower S P d) :
    Lower S (halfB dir P) (mHalf 2 dir d) := by
  obtain ⟨f, rfl, hf, hd⟩ := h
  cases dir
  · obtain ⟨g, hg, hgl, hgd⟩ := lanes_halfLP (w := 66) (q := 1) (p := 1) (s := 43) (n := 86)
      (Q := 45) (B := 54) (low := lowH) (z := zB) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) lowH_eq zB_eq hf hS (D := fun ℓ => d (idx ℓ)) hd
    refine ⟨g, by
      simp only [halfB, Bool.false_eq_true, ↓reduceIte]; exact hg, hgl,
      fun ℓ hℓ => (hgd ℓ hℓ).trans_eq ?_⟩
    simp only [mHalf, Bool.false_eq_true, ↓reduceIte, subL, bernsteinSubdivideLeft]
    refine congrArg (S * ·) ?_
    have hm : axIdx 43 86 ℓ = idx ℓ 2 := rfl
    rw [hm]
    exact deCasteljau_congr _ _ fun j hj => by
      rw [← hm, idx_B (hj.trans (by rw [← hm]; exact axIdx_le _ _ _))]
  · obtain ⟨g, hg, hgl, hgd⟩ := lanes_halfRP (w := 66) (q := 1) (p := 1) (s := 43) (n := 86)
      (Q := 45) (B := 54) (low := lowH) (z := zB) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) lowH_eq zB_eq hf hS (D := fun ℓ => d (idx ℓ)) hd
    refine ⟨g, by
      simp only [halfB, ↓reduceIte]; exact hg, hgl,
      fun ℓ hℓ => (hgd ℓ hℓ).trans_eq ?_⟩
    simp only [mHalf, ↓reduceIte, subR, bernsteinSubdivideRight]
    refine congrArg (S * ·) ?_
    have hm : axIdx 43 86 ℓ = idx ℓ 2 := rfl
    rw [show nDeg 2 = 86 from rfl, ← hm]
    refine deCasteljau_congr _ _ fun j hj => ?_
    have h1 : axIdx 43 86 ℓ + j ≤ 86 := by have := axIdx_le 43 86 ℓ; omega
    rw [idx_B' h1, hm]

set_option maxRecDepth 100000 in
theorem lower_halfX (hS : 0 ≤ S) (dir : Bool) (h : Lower S P d) :
    Lower S (halfX dir P) (mHalf 1 dir d) := by
  obtain ⟨f, rfl, hf, hd⟩ := h
  cases dir
  · obtain ⟨g, hg, hgl, hgd⟩ := lanes_halfLP (w := 66) (q := 1) (p := 1) (s := 3741) (n := 44)
      (Q := 1) (B := 54) (low := lowH) (z := zX) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) lowH_eq zX_eq hf hS (D := fun ℓ => d (idx ℓ)) hd
    refine ⟨g, by
      simp only [halfX, Bool.false_eq_true, ↓reduceIte]; exact hg, hgl,
      fun ℓ hℓ => (hgd ℓ hℓ).trans_eq ?_⟩
    simp only [mHalf, Bool.false_eq_true, ↓reduceIte, subL, bernsteinSubdivideLeft]
    refine congrArg (S * ·) ?_
    have hm : axIdx 3741 44 ℓ = idx ℓ 1 := rfl
    rw [hm]
    exact deCasteljau_congr _ _ fun j hj => by
      rw [← hm, idx_X (hj.trans (by rw [← hm]; exact axIdx_le _ _ _))]
  · obtain ⟨g, hg, hgl, hgd⟩ := lanes_halfRP (w := 66) (q := 1) (p := 1) (s := 3741) (n := 44)
      (Q := 1) (B := 54) (low := lowH) (z := zX) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) lowH_eq zX_eq hf hS (D := fun ℓ => d (idx ℓ)) hd
    refine ⟨g, by
      simp only [halfX, ↓reduceIte]; exact hg, hgl,
      fun ℓ hℓ => (hgd ℓ hℓ).trans_eq ?_⟩
    simp only [mHalf, ↓reduceIte, subR, bernsteinSubdivideRight]
    refine congrArg (S * ·) ?_
    have hm : axIdx 3741 44 ℓ = idx ℓ 1 := rfl
    rw [show nDeg 1 = 44 from rfl, ← hm]
    refine deCasteljau_congr _ _ fun j hj => ?_
    have h1 : axIdx 3741 44 ℓ + j ≤ 44 := by have := axIdx_le 3741 44 ℓ; omega
    rw [idx_X' h1, hm]

set_option maxRecDepth 100000 in
theorem lower_cut (hS : 0 ≤ S) {p : ℕ} (hp : p ≤ 2 ^ 12) (h : Lower S P d) :
    Lower S (cutP p P) (bernsteinSubdivideLeft 0 ((p : ℝ) / 2 ^ 12) d) := by
  obtain ⟨f, rfl, hf, hd⟩ := h
  obtain ⟨g, hg, hgl, hgd⟩ := lanes_halfLP (w := 66) (q := 12) (p := p) (s := 1) (n := 42)
    (Q := 3915) (B := 54) (low := lowC) (z := zR) (by norm_num) (by norm_num) hp
    (by norm_num) (by norm_num) (by norm_num) lowC_eq zR_eq hf hS (D := fun ℓ => d (idx ℓ)) hd
  refine ⟨g, hg, hgl, fun ℓ hℓ => (hgd ℓ hℓ).trans_eq ?_⟩
  simp only [subL, bernsteinSubdivideLeft]
  refine congrArg (S * ·) ?_
  have hm : axIdx 1 42 ℓ = idx ℓ 0 := rfl
  rw [hm]
  exact deCasteljau_congr _ _ fun j hj => by
    rw [← hm, idx_R (hj.trans (by rw [← hm]; exact axIdx_le _ _ _))]

theorem lower_walk (hS : 0 ≤ S) :
    ∀ (path : List Bool) (k : ℕ) {P : ℕ} {d : (Fin 3 → ℕ) → ℝ}, Lower S P d →
      Lower S (walkP k path P) (mWalk k path d)
  | [], _, _, _, h => h
  | dir :: ds, k, P, d, h => by
    simp only [walkP, mWalk]
    apply lower_walk hS ds (k + 1)
    by_cases hk : k % 2 = 0
    · simp only [mStep, hk, ↓reduceIte]; exact lower_halfB hS dir h
    · simp only [mStep, hk, ↓reduceIte]; exact lower_halfX hS dir h

end steps

/-! ## The root -/

/-- The exact Bernstein coefficients of `E` over `termsB 42`. -/
noncomputable def E0 : (Fin 3 → ℕ) → ℝ := bernsteinCoeff nDeg (Edep (termsB 42))

/-- **The root lanes are lower bounds** (given that they are below `2⁵⁴`). -/
theorem root_lower (hhi : rootN &&& hiC = 0) : Lower (1 / 2 ^ 92) rootN E0 := by
  have hlt : rootN < 2 ^ (66 * L) := by
    rw [rootN_eq, rootP, show 66 * L = 66 * 3741 * 45 by norm_num]
    exact lanePack_lt fun k hk => by
      have := sliceCheck_lt (sliceCheck_root k (by omega)); rwa [SL_val] at this
  have hpack := eq_lanePack_lane hlt
  have hw : LanesLt 66 L (lane 66 rootN) := fun i _ => Nat.mod_lt _ (by positivity)
  refine ⟨lane 66 rootN, hpack, lanesLt_of_land (by norm_num) (by norm_num) hw ?_, fun ℓ hℓ => ?_⟩
  · rw [← hpack]; exact hhi
  · obtain ⟨h0, h1, h2⟩ := idx_le (ℓ := ℓ)
    have he := enc_idx hℓ
    generalize idx ℓ 0 = i, idx ℓ 1 = x, idx ℓ 2 = b at h0 h1 h2 he
    subst he
    rw [idx_enc h0 h1 h2, rootN_eq, root_lane h1 h0 h2, add_sub_cancel_right, E0]
    have hts : termsOK (termsB 42) = true := by rw [termsB_42]; exact termsOK_lit
    rw [bernsteinCoeff_Edep hts h0 h1 h2]
    set a := bernE (termsB 42) x i b
    set C : ℕ := (42 : ℕ).choose i * (44 : ℕ).choose x * (86 : ℕ).choose b
    have hC : (44 : ℕ).choose x * (42 : ℕ).choose i * (86 : ℕ).choose b = C := by
      simp only [C]; ring
    rw [hC]
    have hCpos : (0 : ℤ) < (C : ℤ) * 2 ^ 92 := by
      have : 0 < C := Nat.mul_pos (Nat.mul_pos (Nat.choose_pos h0) (Nat.choose_pos h1))
        (Nat.choose_pos h2)
      positivity
    have hfl : ((a / ((C : ℤ) * 2 ^ 92) : ℤ) : ℝ) * ((C : ℝ) * 2 ^ 92) ≤ (a : ℝ) := by
      exact_mod_cast Int.ediv_mul_le a hCpos.ne'
    have hCR : (0 : ℝ) < (C : ℝ) * 2 ^ 92 := by exact_mod_cast hCpos
    calc (((a / ((C : ℤ) * 2 ^ 92) : ℤ) : ℝ)) ≤ (a : ℝ) / ((C : ℝ) * 2 ^ 92) :=
          (le_div_iff₀ hCR).mpr hfl
      _ = 1 / 2 ^ 92 * ((a : ℝ) / C) := by field_simp

/-- The root lanes are below `2⁵⁴` (one kernel check on the whole root). -/
theorem rootN_hiC : rootN &&& hiC = 0 := by decide +kernel

/-! ## The leaf -/

/-- **Every lane of a leaf is a lower bound** of the exact subdivided Bernstein coefficient of `E`
of its index, at scale `2⁻⁹²`, for every path and every cut `p ≤ 2¹²`. -/
theorem leafP_lower (path : List Bool) {p : ℕ} (hp : p ≤ 2 ^ 12) :
    Lower (1 / 2 ^ 92) (leafP path p) (mLeaf path p E0) :=
  lower_cut (by positivity) hp (lower_walk (by positivity) path 0 (root_lower rootN_hiC))

theorem leafP_lanes (path : List Bool) {p : ℕ} (hp : p ≤ 2 ^ 12) {ℓ : ℕ} (hℓ : ℓ < L) :
    (((lane 66 (leafP path p) ℓ : ℤ) - 2 ^ 50 : ℤ) : ℝ) ≤ 1 / 2 ^ 92 * mLeaf path p E0 (idx ℓ) := by
  obtain ⟨g, hg, hgl, hgd⟩ := leafP_lower path hp
  rw [hg, lane_lanePack (hgl.mono (by norm_num))]
  simpa only [hℓ, ↓reduceIte] using hgd ℓ hℓ

theorem leafP_chunk_sound_aux (path : List Bool) {p : ℕ} (hp : p ≤ 2 ^ 12) {θ : ℚ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {o k : ℕ} (hk : o + k ≤ 3915)
    (h : leafPass 66 k 42 (2 ^ 50) θ
      ((leafP path p >>> (66 * ((42 + 1) * o))) % 2 ^ (66 * ((42 + 1) * k))) = true)
    {c : ℕ} (hc : c < k) {η : ℝ → ℝ} (hηc : Continuous η)
    (hη : ∀ ω, 0 ≤ ω → ω ≤ 1 → 0 ≤ η ω ∧ η ω ≤ 1 - (θ : ℝ) * ω ^ 2) :
    0 ≤ ∫ ω in (0 : ℝ)..1,
      bnorm 42 (fun i => mLeaf path p E0 (idx ((42 + 1) * (o + c) + i))) (η ω) := by
  refine leafPass_chunk_sound h hθ0 hθ1 (S := 1 / 2 ^ 92) (by positivity)
    (d := fun c i => mLeaf path p E0 (idx ((42 + 1) * (o + c) + i))) (fun c' hc' i hi => ?_) hc
    hηc hη
  exact leafP_lanes path hp (by simp only [L]; omega)

theorem bnorm_congr {n : ℕ} {d d' : ℕ → ℝ} (h : ∀ i ≤ n, d i = d' i) (t : ℝ) :
    bnorm n d t = bnorm n d' t := by
  unfold bnorm
  exact Finset.sum_congr rfl fun i hi => by rw [h i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]

/-- **The leaf test on a block of columns, joined to the root.** If `leafPass` passes on the `k`
columns from column `o` of `leafP path p`, then for every column `b + 87 x` among them and every
continuous `η` with `0 ≤ η(ω) ≤ 1 − θω²`, `∫₀¹ Σᵢ C(42,i) dᵢ η(ω)ⁱ(1−η(ω))⁴²⁻ⁱ dω ≥ 0`, where
`dᵢ` is the exact subdivided Bernstein coefficient of `E` of index `(i, x, b)`. -/
theorem leafP_chunk_sound (path : List Bool) {p : ℕ} (hp : p ≤ 2 ^ 12) {θ : ℚ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1) {o k : ℕ} (hk : o + k ≤ 3915)
    (h : leafPass 66 k 42 (2 ^ 50) θ
      ((leafP path p >>> (66 * ((42 + 1) * o))) % 2 ^ (66 * ((42 + 1) * k))) = true)
    {x b : ℕ} (hx : x ≤ 44) (hb : b ≤ 86) (h1 : o ≤ b + 87 * x) (h2 : b + 87 * x < o + k)
    {η : ℝ → ℝ} (hηc : Continuous η)
    (hη : ∀ ω, 0 ≤ ω → ω ≤ 1 → 0 ≤ η ω ∧ η ω ≤ 1 - (θ : ℝ) * ω ^ 2) :
    0 ≤ ∫ ω in (0 : ℝ)..1, bnorm 42 (fun i => mLeaf path p E0 ![i, x, b]) (η ω) := by
  have key := leafP_chunk_sound_aux path hp hθ0 hθ1 hk h (c := b + 87 * x - o) (by omega) hηc hη
  refine le_of_le_of_eq key (intervalIntegral.integral_congr fun ω _ => bnorm_congr
    (fun i hi => ?_) _)
  rw [show (42 + 1) * (o + (b + 87 * x - o)) + i = i + 43 * b + 3741 * x by omega,
    idx_enc hi hx hb]

end D4Packing.Scalar.Dep.Root
