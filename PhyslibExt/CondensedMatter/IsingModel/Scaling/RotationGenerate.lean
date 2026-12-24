/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.AngularInduction
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.ContinuumOSShift
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# All of `O(d)` from Plane Rotations and Sign Flips

The last sentence of Z. Qiu, *Universal rotational invariance of three-dimensional spin models*
(arXiv:2612.26587), `angle.tex`: "Coordinate permutations give the other planar rotations, and
the coordinate reflections then give spatial `O(3)`."

* `orth_mem_of_generators` (pure linear algebra, any `d`): a set of matrices closed under
  products, containing `1`, every coordinate-plane rotation `planeMat i j s` (`i ≠ j`) and every
  single-coordinate sign flip, contains every orthogonal matrix. Proof by Givens elimination:
  rotations in the planes `(m, l)`, `l > m`, move column `m` onto `± e_m` while fixing
  `e_0, …, e_{m-1}`, and a flip fixes the sign.
* `invUnder_of_orth`: the limit moments of an `IsMomentLimit` are invariant under every
  orthogonal map on internally separated test tuples, once they are invariant under every
  coordinate-plane rotation (`RotInvariantSep` of `coordRot`, all orders). The sign flips come
  from `IsMomentLimit.signedPerm_invariant` (#1074).
* `thm_sep`: Qiu's Theorem `thm:sep` (separated moments are `O(d)` invariant) from the angular
  inputs of `AngularInduction` for every coordinate plane, in the form `MomentRotInvSep`.

`MomentRotInvSep` is `LatticeDefect.MomentRotInv` (#1167) restricted to tests with pairwise
disjoint supports, with the moment functional of an `IsMomentLimit` in place of `isingMoment`
and one common box radius.
-/

@[expose] public section

namespace StatMech.Ising.Scaling.AngularInduction

open Matrix Filter Topology
open StatMech.Ising.Scaling.Transfer StatMech.Ising.Scaling.LatticeReflection

variable {d : ℕ}

/-! ## Plane rotations as matrices -/

/-- The matrix of `planeRot i j s`. -/
noncomputable def planeMat (i j : Fin d) (s : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun a b => planeRot i j s (Pi.single b 1) a

theorem planeMat_mulVec (i j : Fin d) (s : ℝ) (z : Fin d → ℝ) :
    (planeMat i j s) *ᵥ z = planeRot i j s z := by
  funext a
  simp only [planeMat, mulVec, dotProduct, of_apply, planeRot]
  split_ifs <;> simp [Pi.single_apply, mul_sub, mul_add, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, mul_ite, Finset.sum_ite_eq, mul_comm]

variable {i j : Fin d}

theorem planeMat_mul (hij : i ≠ j) (s t : ℝ) :
    planeMat i j s * planeMat i j t = planeMat (d := d) i j (s + t) := by
  refine Matrix.toLin'.injective (LinearMap.ext fun z => ?_)
  simp only [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, planeMat_mulVec]
  exact planeRot_add hij s t z

theorem planeMat_zero (i j : Fin d) : planeMat i j 0 = 1 := by
  refine Matrix.toLin'.injective (LinearMap.ext fun z => ?_)
  simp only [Matrix.toLin'_apply, planeMat_mulVec, Matrix.one_mulVec]
  exact planeRot_zero z

theorem planeMat_transpose (hij : i ≠ j) (s : ℝ) :
    (planeMat (d := d) i j s)ᵀ = planeMat i j (-s) := by
  ext a b
  simp only [transpose_apply, planeMat, of_apply, planeRot, Pi.single_apply, Real.cos_neg,
    Real.sin_neg]
  by_cases hai : a = i <;> by_cases haj : a = j <;> by_cases hbi : b = i <;>
    by_cases hbj : b = j <;> subst_vars <;> simp_all [eq_comm]

theorem planeMat_orth (hij : i ≠ j) (s : ℝ) : (planeMat (d := d) i j s)ᵀ * planeMat i j s = 1 := by
  rw [planeMat_transpose hij, planeMat_mul hij, neg_add_cancel, planeMat_zero]

/-- The sign flip of coordinate `a`. -/
noncomputable def flipMat (a : Fin d) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.diagonal fun i => if i = a then -1 else 1

theorem flipMat_transpose (a : Fin d) : (flipMat a)ᵀ = flipMat a := diagonal_transpose _

theorem flipMat_orth (a : Fin d) : (flipMat a)ᵀ * flipMat a = 1 := by
  rw [flipMat_transpose, flipMat, diagonal_mul_diagonal, ← diagonal_one]
  congr 1; funext i; split_ifs <;> norm_num

/-! ## Givens elimination -/

theorem orth_mul {A B : Matrix (Fin d) (Fin d) ℝ} (hA : Aᵀ * A = 1) (hB : Bᵀ * B = 1) :
    (A * B)ᵀ * (A * B) = 1 := by
  rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Aᵀ, hA, Matrix.one_mul, hB]

theorem dot_mulVec_orth {G : Matrix (Fin d) (Fin d) ℝ} (hG : Gᵀ * G = 1) (v : Fin d → ℝ) :
    (G *ᵥ v) ⬝ᵥ (G *ᵥ v) = v ⬝ᵥ v := by
  calc (G *ᵥ v) ⬝ᵥ (G *ᵥ v) = (v ᵥ* Gᵀ) ⬝ᵥ (G *ᵥ v) := by rw [vecMul_transpose]
    _ = v ⬝ᵥ (Gᵀ *ᵥ (G *ᵥ v)) := by rw [← dotProduct_mulVec]
    _ = v ⬝ᵥ v := by rw [Matrix.mulVec_mulVec, hG, Matrix.one_mulVec]

/-- The matrices of a set that keep `e_a` fixed for `a < m`, together with their transposes. -/
def GoodFix (S : Set (Matrix (Fin d) (Fin d) ℝ)) (m : ℕ) (G : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  G ∈ S ∧ Gᵀ ∈ S ∧ Gᵀ * G = 1 ∧ ∀ a : Fin d, a.val < m → ∀ i, G i a = if i = a then 1 else 0

/-- **One Givens step**: a plane rotation in `(a₀, l)` kills coordinate `l` of `w`. -/
theorem exists_planeRot_kill (a₀ l : Fin d) (hne : a₀ ≠ l) (w : Fin d → ℝ) :
    ∃ s, planeRot a₀ l s w l = 0 := by
  by_cases h0 : w a₀ = 0
  · refine ⟨Real.pi / 2, ?_⟩
    simp [planeRot, hne.symm, h0]
  · set t := Real.arctan (-(w l / w a₀)) with htdef
    refine ⟨t, ?_⟩
    simp only [planeRot, hne.symm, if_false, if_true]
    have hc : 0 < Real.cos t := Real.cos_arctan_pos _
    have ht : Real.tan t = -(w l / w a₀) := Real.tan_arctan _
    rw [Real.tan_eq_sin_div_cos, div_eq_iff hc.ne'] at ht
    rw [ht]; field_simp; ring

section Generators

variable {S : Set (Matrix (Fin d) (Fin d) ℝ)}
  (hmul : ∀ A ∈ S, ∀ B ∈ S, A * B ∈ S) (h1 : (1 : Matrix (Fin d) (Fin d) ℝ) ∈ S)
  (hrot : ∀ i j : Fin d, i ≠ j → ∀ s, planeMat i j s ∈ S) (hflip : ∀ a : Fin d, flipMat a ∈ S)
include hmul in
theorem goodFix_mul {m : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ} (hA : GoodFix S m A)
    (hB : GoodFix S m B) : GoodFix S m (A * B) := by
  refine ⟨hmul _ hA.1 _ hB.1, ?_, orth_mul hA.2.2.1 hB.2.2.1, fun a ha i => ?_⟩
  · rw [transpose_mul]; exact hmul _ hB.2.1 _ hA.2.1
  · rw [Matrix.mul_apply]
    simp_rw [hB.2.2.2 a ha]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact hA.2.2.2 a ha i

include h1 in
theorem goodFix_one (m : ℕ) : GoodFix S m 1 :=
  ⟨h1, by rw [transpose_one]; exact h1, by simp, fun a _ i => by simp [Matrix.one_apply]⟩

include hrot in
theorem goodFix_planeMat {m : ℕ} {a₀ l : Fin d} (ha₀ : a₀.val = m) (hl : m < l.val) (s : ℝ) :
    GoodFix S m (planeMat a₀ l s) := by
  have hne : a₀ ≠ l := fun h => by rw [← h] at hl; omega
  refine ⟨hrot _ _ hne s, by rw [planeMat_transpose hne]; exact hrot _ _ hne _,
    planeMat_orth hne s, fun a ha i => ?_⟩
  have ha0 : a ≠ a₀ := fun h => by rw [h] at ha; omega
  have hal : a ≠ l := fun h => by rw [h] at ha; omega
  simp only [planeMat, of_apply, planeRot, Pi.single_apply, ha0.symm, hal.symm, if_false,
    mul_zero, sub_zero, add_zero]
  split_ifs with h1 h2 <;> subst_vars <;> simp_all

include hmul h1 hrot in
/-- **Givens elimination of one column**: rotations in the planes `(a₀, l)`, `l > a₀`, kill every
coordinate of `v` above `a₀`, fix `e_a` for `a < a₀`, and leave the lower coordinates alone. -/
theorem exists_givens {m : ℕ} {a₀ : Fin d} (ha₀ : a₀.val = m) (v : Fin d → ℝ) :
    ∀ T : Finset (Fin d), (∀ l ∈ T, m < l.val) → ∃ G, GoodFix S m G ∧
      (∀ l ∈ T, (G *ᵥ v) l = 0) ∧ ∀ l, l ∉ T → l ≠ a₀ → (G *ᵥ v) l = v l := by
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨1, goodFix_one h1 m, by simp, fun l _ _ => by simp⟩
  | insert l T hlT ih =>
    intro hT
    obtain ⟨G, hG, hz, hrest⟩ := ih fun t ht => hT t (Finset.mem_insert_of_mem ht)
    have hl : m < l.val := hT l (Finset.mem_insert_self _ _)
    have hne : a₀ ≠ l := fun h => by rw [← h] at hl; omega
    obtain ⟨s, hs⟩ := exists_planeRot_kill a₀ l hne (G *ᵥ v)
    refine ⟨planeMat a₀ l s * G,
      goodFix_mul hmul (goodFix_planeMat hrot ha₀ hl s) hG,
      fun t ht => ?_, fun t ht hta => ?_⟩
    · rw [← Matrix.mulVec_mulVec, planeMat_mulVec]
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact hs
      · have htl : t ≠ l := fun h => hlT (h ▸ ht)
        have hta : t ≠ a₀ := fun e => by
          have := hT t (Finset.mem_insert_of_mem ht); rw [e] at this; omega
        simp only [planeRot, hta, htl, if_false]
        exact hz t ht
    · have htl : t ≠ l := fun h => ht (h ▸ Finset.mem_insert_self _ _)
      have htT : t ∉ T := fun h => ht (Finset.mem_insert_of_mem h)
      rw [← Matrix.mulVec_mulVec, planeMat_mulVec]
      simp only [planeRot, hta, htl, if_false]
      exact hrest t htT hta

include hflip in
theorem goodFix_flip {m : ℕ} {a₀ : Fin d} (ha₀ : a₀.val = m) : GoodFix S m (flipMat a₀) := by
  refine ⟨hflip a₀, by rw [flipMat_transpose]; exact hflip a₀, flipMat_orth a₀,
    fun a ha i => ?_⟩
  have ha0 : a ≠ a₀ := fun h => by rw [h] at ha; omega
  simp only [flipMat, diagonal_apply, ha0, if_false]
  split_ifs with h <;> simp_all

include hmul h1 hrot hflip in
/-- **Every orthogonal matrix is generated**, by downward induction on the number of fixed
leading basis vectors. -/
theorem orth_mem_of_generators :
    ∀ O : Matrix (Fin d) (Fin d) ℝ, Oᵀ * O = 1 → O ∈ S := by
  -- `P m`: orthogonal matrices fixing `e_a` for `a < m` lie in `S`
  suffices H : ∀ n m, m + n = d → ∀ O : Matrix (Fin d) (Fin d) ℝ, Oᵀ * O = 1 →
      (∀ a : Fin d, a.val < m → ∀ i, O i a = if i = a then 1 else 0) → O ∈ S by
    intro O hO
    exact H d 0 (by omega) O hO fun a ha => absurd ha (Nat.not_lt_zero _)
  intro n
  induction n with
  | zero =>
    intro m hm O _ hfix
    have : O = 1 := by
      ext i a
      rw [hfix a (by omega) i, Matrix.one_apply]
    rw [this]; exact h1
  | succ n ih =>
    intro m hm O hO hfix
    have hmd : m < d := by omega
    set a₀ : Fin d := ⟨m, hmd⟩ with ha₀def
    have ha₀ : a₀.val = m := rfl
    set v : Fin d → ℝ := fun i => O i a₀ with hv
    -- the lower coordinates of column `m` vanish (orthogonality to `e_a`, `a < m`)
    have hcol : ∀ a b, (Oᵀ * O) a b = ∑ i, O i a * O i b := fun a b => by
      simp [Matrix.mul_apply]
    have hvlow : ∀ i : Fin d, i.val < m → v i = 0 := fun i hi => by
      have h := hcol i a₀
      rw [hO, Matrix.one_apply, if_neg (fun e => by rw [e] at hi; omega)] at h
      simp_rw [hfix i hi] at h
      simpa [hv] using h.symm
    have hvv : v ⬝ᵥ v = 1 := by
      have h := hcol a₀ a₀
      rw [hO, Matrix.one_apply, if_pos rfl] at h
      simpa [dotProduct, hv] using h.symm
    obtain ⟨G, hG, hz, hrest⟩ := exists_givens hmul h1 hrot ha₀ v
      (Finset.univ.filter fun l : Fin d => m < l.val) (fun l hl => by simpa using hl)
    set w := G *ᵥ v with hw
    have hwz : ∀ i, i ≠ a₀ → w i = 0 := fun i hi => by
      rcases lt_trichotomy i.val m with h | h | h
      · rw [hrest i (by simp; omega) hi]; exact hvlow i h
      · exact absurd (Fin.ext h) hi
      · exact hz i (by simpa using h)
    have hww : w a₀ * w a₀ = 1 := by
      have h := dot_mulVec_orth hG.2.2.1 v
      rw [hvv] at h
      rw [← h, ← hw, dotProduct, Finset.sum_eq_single a₀ (fun i _ hi => by rw [hwz i hi, mul_zero])
        (by simp)]
    -- fix the sign of `w a₀` with a flip
    obtain ⟨F, hF, hFw⟩ : ∃ F, GoodFix S m F ∧ F *ᵥ w = Pi.single a₀ 1 := by
      have hpm : w a₀ = 1 ∨ w a₀ = -1 := by
        have : (w a₀ - 1) * (w a₀ + 1) = 0 := by ring_nf; linarith
        rcases mul_eq_zero.mp this with h | h
        · left; linarith
        · right; linarith
      rcases hpm with hp | hp
      · refine ⟨1, goodFix_one h1 m, ?_⟩
        rw [Matrix.one_mulVec]
        funext i
        by_cases hi : i = a₀
        · subst hi; simp [hp]
        · simp [Pi.single_apply, hi, hwz i hi]
      · refine ⟨flipMat a₀, goodFix_flip hflip ha₀, ?_⟩
        funext i
        simp only [flipMat, mulVec_diagonal]
        by_cases hi : i = a₀
        · subst hi; simp [hp]
        · simp [Pi.single_apply, hi, hwz i hi]
    have hH := goodFix_mul hmul hF hG
    set H := F * G with hHdef
    have hHv : H *ᵥ v = Pi.single a₀ 1 := by rw [hHdef, ← Matrix.mulVec_mulVec, ← hw, hFw]
    -- `H O` fixes `e_a` for `a ≤ m`
    have hO' : (H * O)ᵀ * (H * O) = 1 := orth_mul hH.2.2.1 hO
    have hfix' : ∀ a : Fin d, a.val < m + 1 → ∀ i, (H * O) i a = if i = a then 1 else 0 := by
      intro a ha i
      rcases Nat.lt_succ_iff_lt_or_eq.mp ha with ha | ha
      · rw [Matrix.mul_apply]
        simp_rw [hfix a ha]
        simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        exact hH.2.2.2 a ha i
      · have hae : a = a₀ := Fin.ext ha
        subst hae
        have := congrFun hHv i
        simp only [mulVec, dotProduct, hv] at this
        rw [Matrix.mul_apply, this, Pi.single_apply]
    have hmem := ih (m + 1) (by omega) (H * O) hO' hfix'
    -- `O = Hᵀ (H O)`
    have hOeq : O = Hᵀ * (H * O) := by rw [← Matrix.mul_assoc, hH.2.2.1, Matrix.one_mul]
    rw [hOeq]
    exact hmul _ hH.2.1 _ hmem

end Generators

/-! ## Invariance of the limit moments -/

/-- **Moment invariance under a map `L`** on internally separated tuples: the tests are pulled
back by `L`; the box radii on the two sides are arbitrary admissible ones. -/
def InvUnder (M : (k : ℕ) → (Fin k → ℕ) → (Fin k → (Fin d → ℝ) → ℝ) → ℝ)
    (L : (Fin d → ℝ) → (Fin d → ℝ)) : Prop :=
  ∀ (k N N' : ℕ) (h : Fin k → (Fin d → ℝ) → ℝ), 1 ≤ N → 1 ≤ N' → (∀ i, Continuous (h i)) →
    (∀ i, SupportedIn (N : ℝ) (h i)) → (∀ i, SupportedIn (N' : ℝ) (h i ∘ L)) →
    Pairwise (fun i j => Disjoint (tsupport (h i)) (tsupport (h j))) →
    M k (fun _ => N') (fun i => h i ∘ L) = M k (fun _ => N) h

/-- **Rotation invariance of the separated limit moments** (`thm:sep`), separated-test form of
`LatticeDefect.MomentRotInv`: `M_k(t ∘ Oᵀ) = M_k(t)` for orthogonal `O`. -/
def MomentRotInvSep (M : (k : ℕ) → (Fin k → ℕ) → (Fin k → (Fin d → ℝ) → ℝ) → ℝ) (k : ℕ) : Prop :=
  ∀ O : Matrix (Fin d) (Fin d) ℝ, Oᵀ * O = 1 → ∀ (N : ℕ) (h : Fin k → (Fin d → ℝ) → ℝ), 1 ≤ N →
    (∀ i, Continuous (h i)) → (∀ i, SupportedIn (N : ℝ) (h i)) →
    (∀ i, SupportedIn (N : ℝ) fun z => h i (Oᵀ *ᵥ z)) →
    Pairwise (fun i j => Disjoint (tsupport (h i)) (tsupport (h j))) →
    M k (fun _ => N) (fun i z => h i (Oᵀ *ᵥ z)) = M k (fun _ => N) h

theorem abs_entry_le_one {O : Matrix (Fin d) (Fin d) ℝ} (hO : Oᵀ * O = 1) (l a : Fin d) :
    |O l a| ≤ 1 := by
  have h : ∑ i, O i a * O i a = 1 := by
    have := congrFun (congrFun hO a) a
    simpa [Matrix.mul_apply] using this
  have : O l a * O l a ≤ ∑ i, O i a * O i a :=
    Finset.single_le_sum (f := fun i => O i a * O i a) (fun i _ => mul_self_nonneg _)
      (Finset.mem_univ l)
  rw [h] at this
  rw [abs_le]; constructor <;> nlinarith [sq_nonneg (O l a)]

/-- Pulling a test back by an orthogonal map multiplies its box radius by at most `d`. -/
theorem supportedIn_comp_orth {O : Matrix (Fin d) (Fin d) ℝ} (hO : Oᵀ * O = 1) {B : ℝ}
    (hB : 0 ≤ B) {f : (Fin d → ℝ) → ℝ} (hf : SupportedIn B f) :
    SupportedIn (d * B) (f ∘ (O *ᵥ ·)) := by
  intro z hz a
  have hbd := hf _ hz
  have hzO : z = Oᵀ *ᵥ (O *ᵥ z) := by rw [Matrix.mulVec_mulVec, hO, Matrix.one_mulVec]
  rw [hzO]
  simp only [mulVec, dotProduct, transpose_apply]
  calc |∑ l, O l a * (O *ᵥ z) l| ≤ ∑ l, |O l a * (O *ᵥ z) l| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _l : Fin d, B := by
        refine Finset.sum_le_sum fun l _ => ?_
        rw [abs_mul]
        have h1 := abs_entry_le_one hO l a
        have h2 := hbd l
        nlinarith [abs_nonneg (O l a), abs_nonneg ((O *ᵥ z) l)]
    _ = d * B := by simp

theorem disjoint_comp {k : ℕ} {h : Fin k → (Fin d → ℝ) → ℝ} {L : (Fin d → ℝ) → (Fin d → ℝ)}
    (hL : Continuous L) (hdis : Pairwise (fun i j => Disjoint (tsupport (h i)) (tsupport (h j)))) :
    Pairwise (fun i j => Disjoint (tsupport (h i ∘ L)) (tsupport (h j ∘ L))) := fun i j hij =>
  ((hdis hij).preimage L).mono (tsupport_comp_subset_preimage _ hL)
    (tsupport_comp_subset_preimage _ hL)

variable {M : (k : ℕ) → (Fin k → ℕ) → (Fin k → (Fin d → ℝ) → ℝ) → ℝ} {φ : ℕ → ℕ}

theorem continuous_mulVec' (O : Matrix (Fin d) (Fin d) ℝ) : Continuous (O *ᵥ ·) :=
  continuous_const.matrix_mulVec continuous_id

/-- **Products.** Invariance under `A` and `B` gives invariance under `A B` (tests pulled back by
`z ↦ A B z`). -/
theorem invUnder_mul {A B : Matrix (Fin d) (Fin d) ℝ} (hA : Aᵀ * A = 1)
    (hIA : InvUnder M (A *ᵥ ·)) (hIB : InvUnder M (B *ᵥ ·)) : InvUnder M ((A * B) *ᵥ ·) := by
  intro k N N' h hN hN' hc hs hs' hdis
  obtain ⟨N'', hN''⟩ : ∃ N'' : ℕ, N'' = d * N + 1 := ⟨_, rfl⟩
  have hsA : ∀ i, SupportedIn (N'' : ℝ) (h i ∘ (A *ᵥ ·)) := fun i =>
    SupportedIn.mono (by rw [hN'']; push_cast; linarith)
      (supportedIn_comp_orth hA (by positivity) (hs i))
  have e : (fun i => h i ∘ ((A * B) *ᵥ ·)) = fun i => (h i ∘ (A *ᵥ ·)) ∘ (B *ᵥ ·) := by
    funext i z; simp [Function.comp, Matrix.mulVec_mulVec]
  have hs'' : ∀ i, SupportedIn (N' : ℝ) ((h i ∘ (A *ᵥ ·)) ∘ (B *ᵥ ·)) := fun i => by
    rw [← congrFun e i]; exact hs' i
  rw [e]
  have hcA : ∀ i, Continuous (h i ∘ (A *ᵥ ·)) := fun i => (hc i).comp (continuous_mulVec' A)
  rw [hIB k N'' N' _ (by omega) hN' hcA hsA hs'' (disjoint_comp (continuous_mulVec' A) hdis)]
  exact hIA k N N'' h hN (by omega) hc hs hsA hdis

/-- Box change for a moment limit. -/
theorem box_max (hφ : Tendsto φ atTop atTop) (hM : IsMomentLimit d φ M) {k N N' : ℕ}
    (hN : 1 ≤ N) {h : Fin k → (Fin d → ℝ) → ℝ} (hc : ∀ i, Continuous (h i))
    (hs : ∀ i, SupportedIn (N : ℝ) (h i)) :
    M k (fun _ => N) h = M k (fun _ => N + N') h :=
  hM.box_indep hφ (fun _ => by omega) (fun _ => hN) hc hs

theorem invUnder_one (hφ : Tendsto φ atTop atTop) (hM : IsMomentLimit d φ M) :
    InvUnder M ((1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ ·) := by
  intro k N N' h hN hN' hc hs hs' _
  have e : (fun i => h i ∘ ((1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ ·)) = h := by
    funext i z; simp
  have hs'' : ∀ i, SupportedIn (N' : ℝ) (h i) := fun i => by
    have := hs' i; rwa [congrFun e i] at this
  rw [e]
  rw [box_max hφ hM hN' hc hs'' (N' := N), box_max hφ hM hN hc hs (N' := N'), add_comm]

/-- **Plane rotations**, from `RotInvariantSep` of `coordRot` at every order. -/
theorem invUnder_planeMat (hφ : Tendsto φ atTop atTop) (hM : IsMomentLimit d φ M) {i j : Fin d}
    (hij : i ≠ j) (hrot : ∀ k, RotInvariantSep M (coordRot hij).rot k) (s : ℝ) :
    InvUnder M (planeMat i j s *ᵥ ·) := by
  intro k N N' h hN hN' hc hs hs' hdis
  have hL : (planeMat i j s *ᵥ ·) = (coordRot hij).rot (-s) := by
    funext z; rw [planeMat_mulVec]; simp [coordRot]
  rw [hL] at hs' ⊢
  have hcL : Continuous ((coordRot hij).rot (-s)) := (coordRot hij).continuous_rot _
  have hcomp : ∀ i, Continuous (h i ∘ (coordRot hij).rot (-s)) := fun l => (hc l).comp hcL
  rw [box_max hφ hM hN' hcomp hs' (N' := N), box_max hφ hM hN hc hs (N' := N'), add_comm N' N]
  exact hrot k (N + N') h (-s) (by omega) hc
    (fun l => SupportedIn.mono (by push_cast; linarith) (hs l))
    (fun l => SupportedIn.mono (by push_cast; linarith) (hs' l)) (disjoint_comp hcL hdis)

/-- **Sign flips**, from cubic invariance (`IsMomentLimit.signedPerm_invariant`, #1074). -/
theorem invUnder_flipMat (hφ : Tendsto φ atTop atTop) (hM : IsMomentLimit d φ M) (a : Fin d) :
    InvUnder M (flipMat a *ᵥ ·) := by
  intro k N N' h hN hN' hc hs hs' _
  set u : Fin d → ℤˣ := fun i => if i = a then -1 else 1
  have hL : (flipMat a *ᵥ ·) = signedPermR (Equiv.refl _) u := by
    funext z i
    simp only [flipMat, mulVec_diagonal, signedPermR, Equiv.refl_apply, u]
    split_ifs <;> simp
  rw [hL] at hs' ⊢
  have hcL : Continuous (signedPermR (d := d) (Equiv.refl _) u) :=
    continuous_pi fun i => continuous_const.mul (continuous_apply _)
  have hcomp : ∀ i, Continuous (h i ∘ signedPermR (Equiv.refl _) u) := fun l => (hc l).comp hcL
  rw [box_max hφ hM hN' hcomp hs' (N' := N), box_max hφ hM hN hc hs (N' := N'), add_comm N' N]
  exact hM.signedPerm_invariant (fun _ => N + N') (fun _ => by omega) h hc _ u

/-- **All orthogonal maps**, from the coordinate-plane rotations and the sign flips. -/
theorem invUnder_of_orth (hφ : Tendsto φ atTop atTop) (hM : IsMomentLimit d φ M)
    (hrot : ∀ (i j : Fin d) (hij : i ≠ j) k, RotInvariantSep M (coordRot hij).rot k) :
    ∀ O : Matrix (Fin d) (Fin d) ℝ, Oᵀ * O = 1 → InvUnder M (O *ᵥ ·) := by
  have key := orth_mem_of_generators (S := {O | Oᵀ * O = 1 ∧ InvUnder M (O *ᵥ ·)})
    (fun A hA B hB => ⟨orth_mul hA.1 hB.1, invUnder_mul hA.1 hA.2 hB.2⟩)
    ⟨by simp, invUnder_one hφ hM⟩
    (fun i j hij s => ⟨planeMat_orth hij s, invUnder_planeMat hφ hM hij (hrot i j hij) s⟩)
    (fun a => ⟨flipMat_orth a, invUnder_flipMat hφ hM a⟩)
  exact fun O hO => (key O hO).2

/-- **Qiu's Theorem `thm:sep`** (separated moments are `O(d)` invariant), from the named inputs
of the angular induction for every coordinate-plane rotation. -/
theorem thm_sep (hφ : Tendsto φ atTop atTop) (hM : IsMomentLimit d φ M)
    (A : ∀ (i j : Fin d) (hij : i ≠ j), AngularInputs M (coordRot hij)) :
    ∀ k, MomentRotInvSep M k := by
  intro k O hO N h hN hc hs hs' hdis
  have hOt : Oᵀᵀ * Oᵀ = 1 := by rw [transpose_transpose]; exact mul_eq_one_comm.mp hO
  exact invUnder_of_orth hφ hM (fun i j hij => rotInvariantSep_all _ (A i j hij)) Oᵀ hOt k N N h
    hN hN hc hs hs' hdis

end StatMech.Ising.Scaling.AngularInduction
