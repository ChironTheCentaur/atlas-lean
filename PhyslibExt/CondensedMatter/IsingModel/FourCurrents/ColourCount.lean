/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.FourCurrents.SignModel

/-!
# Colouring the edges of a multigraph with four colours

Fix a finite multigraph with edges `e : ι` from `u e` to `v e`, and four marked vertices
`x : Colour → V` (repetitions allowed). `colourCount u v x p` is the number of colourings of the
edges by four colours in which, for each colour `q`, the vertices of odd `q`-degree are the marks
`x i` with `p i = q`, counted modulo two.

The main result `sq_colourCount_const_le` compares the number `L` of colourings with all four marks
in one colour with the numbers `R₁, R₂, R₃` in which the marks are split into two pairs of
different colours: `L² ≤ R₁² + R₂² + R₃²`. This is the first inequality of Proposition 3.1 of
T. C. Huang, *A one-bubble inequality and non-Gaussian limits of the critical three-dimensional
Ising model* (Hexagon preprint 2612.01421v1, not refereed). In the random current expansion, a
colouring is a splitting of a fixed total current into four currents.
-/

@[expose] public section

namespace StatMech.Ising.FourCurrents

open Finset

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]

/-- The degree of `y` in colour `q`, a loop counting twice, plus the number of marks of colour `q`
at `y`. -/
def colourDegree (u v : ι → V) (x : Colour → V) (p : Colour → Colour) (c : ι → Colour)
    (q : Colour) (y : V) : ℕ :=
  #{e | c e = q ∧ u e = y} + #{e | c e = q ∧ v e = y} + #{i | p i = q ∧ x i = y}

/-- The number of colourings of the edges for which the odd vertices of colour `q` are the marks
`x i` with `p i = q`, modulo two. -/
def colourCount (u v : ι → V) (x : Colour → V) (p : Colour → Colour) : ℕ :=
  #{c : ι → Colour | ∀ q y, Even (colourDegree u v x p c q y)}

/-- The spin sum that counts colourings: four signs per vertex, one for each colour. -/
def moment (u v : ι → V) (x : Colour → V) (p : Colour → Colour) : ℤ :=
  ∑ s : V → Colour → Bool, (∏ e, ∑ q, sg (s (u e) q) * sg (s (v e) q)) * ∏ i, sg (s (x i) (p i))

lemma sum_sign_pow (n : ℕ) : ∑ b : Bool, sg b ^ n = if Even n then 2 else 0 := by
  rw [Fintype.sum_bool]
  split_ifs with h
  · simp [sg, h.neg_one_pow]
  · simp [sg, (Nat.not_even_iff_odd.mp h).neg_one_pow]

lemma prod_sign_eq_prod_pow {κ : Type*} [Fintype κ] (w : κ → V) (g : κ → Colour)
    (s : V → Colour → Bool) :
    ∏ k, sg (s (w k) (g k)) = ∏ y, ∏ q, sg (s y q) ^ #{k | g k = q ∧ w k = y} := by
  rw [← Finset.prod_fiberwise_of_maps_to (s := univ) (t := univ) (g := w)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.prod_congr rfl fun y _ => ?_
  rw [← Finset.prod_fiberwise_of_maps_to (s := univ.filter fun k => w k = y) (t := univ) (g := g)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.prod_congr rfl fun q _ => ?_
  rw [Finset.filter_filter, Finset.prod_congr rfl (g := fun _ => sg (s y q)), Finset.prod_const]
  · congr 2
    ext k; simp [and_comm]
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    rw [hk.1, hk.2]

/-- The spin sum is the number of colourings, up to a power of two. -/
theorem moment_eq (u v : ι → V) (x : Colour → V) (p : Colour → Colour) :
    moment u v x p = (2 ^ 4) ^ Fintype.card V * colourCount u v x p := by
  have h1 : ∀ s : V → Colour → Bool,
      (∏ e, ∑ q, sg (s (u e) q) * sg (s (v e) q)) * ∏ i, sg (s (x i) (p i))
      = ∑ c : ι → Colour, ∏ y, ∏ q, sg (s y q) ^ colourDegree u v x p c q y := by
    intro s
    rw [Fintype.prod_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.prod_mul_distrib, prod_sign_eq_prod_pow u c s, prod_sign_eq_prod_pow v c s,
      prod_sign_eq_prod_pow x p s, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun y _ => ?_
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun q _ => by rw [colourDegree, pow_add, pow_add]
  unfold moment
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ c : ι → Colour,
      ∑ s : V → Colour → Bool, ∏ y, ∏ q, sg (s y q) ^ colourDegree u v x p c q y
      = if ∀ q y, Even (colourDegree u v x p c q y) then (2 ^ 4) ^ Fintype.card V else 0 := by
    intro c
    rw [← Fintype.prod_sum
      (fun (y : V) (r : Colour → Bool) => ∏ q, sg (r q) ^ colourDegree u v x p c q y)]
    have : ∀ y, ∑ r : Colour → Bool, ∏ q, sg (r q) ^ colourDegree u v x p c q y
        = ∏ q, if Even (colourDegree u v x p c q y) then (2 : ℤ) else 0 := by
      intro y
      rw [← Fintype.prod_sum
        (fun (q : Colour) (b : Bool) => sg b ^ colourDegree u v x p c q y)]
      exact Finset.prod_congr rfl fun q _ => sum_sign_pow _
    simp_rw [this]
    split_ifs with h
    · rw [Finset.prod_congr rfl fun y _ => Finset.prod_congr rfl fun q _ => ite_eq_left (h q y)]
      simp [Finset.card_univ]
    · simp only [not_forall] at h
      obtain ⟨q, y, hq⟩ := h
      exact Finset.prod_eq_zero (Finset.mem_univ y)
        (Finset.prod_eq_zero (Finset.mem_univ q) (ite_eq_right hq))
  simp_rw [h2]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rfl

omit [DecidableEq ι] in
/-- The sum of products of `phi` over all sign configurations is nonnegative. -/
lemma sum_config_nonneg (u v : ι → V) (x : Colour → V) (b : Colour → Colour × Colour) :
    0 ≤ ∑ ω : V → Site, (∏ e, ∑ a, phi a (ω (u e)) * phi a (ω (v e)))
      * ∏ i, phi (b i) (ω (x i)) := by
  classical
  have h1 : ∀ ω : V → Site, (∏ e, ∑ a, phi a (ω (u e)) * phi a (ω (v e)))
      * ∏ i, phi (b i) (ω (x i))
      = ∑ c : ι → Colour × Colour, ∏ y, ∏ k : ι ⊕ ι ⊕ Colour with
          Sum.elim u (Sum.elim v x) k = y, phi (Sum.elim c (Sum.elim c b) k) (ω y) := by
    intro ω
    rw [Fintype.prod_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    have : (∏ e, phi (c e) (ω (u e)) * phi (c e) (ω (v e))) * ∏ i, phi (b i) (ω (x i))
        = ∏ k : ι ⊕ ι ⊕ Colour, phi (Sum.elim c (Sum.elim c b) k)
          (ω (Sum.elim u (Sum.elim v x) k)) := by
      rw [Finset.prod_mul_distrib, Fintype.prod_sum_type, Fintype.prod_sum_type]
      simp [mul_assoc]
    rw [this, ← Finset.prod_fiberwise_of_maps_to (s := univ) (t := univ)
      (g := Sum.elim u (Sum.elim v x)) (fun _ _ => Finset.mem_univ _)]
    refine Finset.prod_congr rfl fun y _ => Finset.prod_congr rfl fun k hk => ?_
    rw [(Finset.mem_filter.mp hk).2]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_nonneg fun c _ => ?_
  rw [← Fintype.prod_sum (fun (y : V) (r : Site) => ∏ k : ι ⊕ ι ⊕ Colour with
          Sum.elim u (Sum.elim v x) k = y, phi (Sum.elim c (Sum.elim c b) k) r)]
  exact Finset.prod_nonneg fun y _ => sum_prod_phi_nonneg _ _

omit [DecidableEq ι] in
/-- The quadratic form in the four-colour moments given by the signed Walsh matrix is
nonnegative. -/
theorem sum_walsh_mul_sq_moment_nonneg (u v : ι → V) (x : Colour → V) :
    0 ≤ ∑ p : Colour → Colour, (∏ i, walsh i (p i)) * moment u v x p ^ 2 := by
  classical
  have h0 := sum_config_nonneg u v x fun i => ((false, false), i)
  have hadd : ∀ p, add p (false, false) = p := by decide
  have h1 : ∑ ω : V → Site, (∏ e, ∑ a, phi a (ω (u e)) * phi a (ω (v e)))
      * ∏ i, phi ((false, false), i) (ω (x i))
      = 4 ^ Fintype.card ι
        * ∑ p : Colour → Colour, (∏ i, walsh i (p i)) * moment u v x p ^ 2 := by
    rw [← (Equiv.arrowProdEquivProdArrow V (fun _ => Colour → Bool)
      (fun _ => Colour → Bool)).symm.sum_comp, Fintype.sum_prod_type]
    have h2 : ∀ s t : V → Colour → Bool,
        (∏ e, ∑ a, phi a (s (u e), t (u e)) * phi a (s (v e), t (v e)))
          * ∏ i, phi ((false, false), i) (s (x i), t (x i))
        = 4 ^ Fintype.card ι * ∑ p : Colour → Colour, (∏ i, walsh i (p i)) *
          (((∏ e, ∑ q, sg (s (u e) q) * sg (s (v e) q)) * ∏ i, sg (s (x i) (p i)))
          * ((∏ e, ∑ q, sg (t (u e) q) * sg (t (v e) q)) * ∏ i, sg (t (x i) (p i)))) := by
      intro s t
      simp_rw [sum_phi_mul_phi, phi, hadd]
      rw [Fintype.prod_sum, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      ring
    simp only [Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_symm_mk]
    simp_rw [h2, ← Finset.mul_sum]
    congr 1
    simp_rw [Finset.sum_comm (s := (univ : Finset (V → Colour → Bool)))
      (t := (univ : Finset (Colour → Colour)))]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    rw [sq]
    rfl
  rw [h1] at h0
  exact nonneg_of_mul_nonneg_right h0 (by positivity)

omit [DecidableEq ι] in
/-- Renaming the colours does not change the moments. -/
lemma moment_perm (u v : ι → V) (x : Colour → V) (p : Colour → Colour) (σ : Equiv.Perm Colour) :
    moment u v x (σ ∘ p) = moment u v x p := by
  unfold moment
  refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl V)
    (Equiv.arrowCongr σ.symm (Equiv.refl Bool))) _ _ fun s => ?_
  simp only [Equiv.arrowCongr_apply, Equiv.refl_symm, Equiv.coe_refl, Function.comp_apply, id,
    Equiv.symm_symm]
  congr 1
  refine Finset.prod_congr rfl fun e _ => ?_
  exact (Equiv.sum_comp σ fun q => sg (s (u e) q) * sg (s (v e) q)).symm

lemma sum_card_fiber {κ : Type*} [Fintype κ] (P : κ → Prop) [DecidablePred P] (w : κ → V) :
    ∑ y, #{k | P k ∧ w k = y} = #{k | P k} := by
  rw [Finset.card_eq_sum_card_fiberwise (f := w) (t := univ) fun _ _ => Finset.mem_univ _]
  exact Finset.sum_congr rfl fun y _ => by rw [Finset.filter_filter]

/-- A colour that carries an odd number of marks cannot occur. -/
lemma colourCount_eq_zero (u v : ι → V) (x : Colour → V) (p : Colour → Colour) (q : Colour)
    (hq : ¬ Even #{i | p i = q}) : colourCount u v x p = 0 := by
  rw [colourCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro c _ h
  have hs : Even (∑ y, colourDegree u v x p c q y) := Finset.even_sum _ fun y _ => h q y
  simp only [colourDegree, Finset.sum_add_distrib] at hs
  rw [sum_card_fiber (fun e => c e = q) u, sum_card_fiber (fun e => c e = q) v,
    sum_card_fiber (fun i => p i = q) x] at hs
  exact hq ((Nat.even_add.mp hs).mp ⟨_, rfl⟩)

/-- All four marks in the first colour. -/
def together : Colour → Colour := fun _ => (false, false)

/-- The marks `0` and `h` in the first colour, the other two in the second colour. -/
def split (h : Colour) : Colour → Colour :=
  fun i => if i = (false, false) ∨ i = h then (false, false) else (true, false)

/-- The colourings of the marks that are constant on the pairs `{i, i + h}` and on no larger set. -/
abbrev IsSplit (h : Colour) (p : Colour → Colour) : Prop :=
  ∀ i j, p i = p j ↔ (j = i ∨ j = add i h)

/-- The colourings of the marks that are constant. -/
abbrev IsTogether (p : Colour → Colour) : Prop := ∀ i, p i = p (false, false)

lemma exists_perm_of_isTogether (p : Colour → Colour) (hp : IsTogether p) :
    ∃ σ : Equiv.Perm Colour, p = σ ∘ together :=
  ⟨Equiv.swap (false, false) (p (false, false)), by
    funext i; simp [together, hp i]⟩

lemma eq_perm_of_isSplit : ∀ (h : Colour), h ≠ (false, false) → ∀ p : Colour → Colour,
    IsSplit h p → ∀ i, p i =
      (Equiv.swap (Equiv.swap (false, false) (p (false, false)) (true, false))
      (p (if h = (true, false) then (false, true) else (true, false)))
        * Equiv.swap (false, false) (p (false, false))) (split h i) := by
  decide +kernel

lemma mark_cases : ∀ p : Colour → Colour, IsTogether p ∨ IsSplit (true, false) p ∨
    IsSplit (false, true) p ∨ IsSplit (true, true) p ∨ ∃ q, ¬ Even #{i | p i = q} := by
  decide +kernel

lemma not_isSplit_of_isTogether : ∀ h : Colour, h ≠ (false, false) → ∀ p : Colour → Colour,
    IsTogether p → ¬ IsSplit h p := by
  decide +kernel

lemma not_isSplit_of_isSplit : ∀ h h' : Colour, h ≠ h' → ∀ p : Colour → Colour,
    IsSplit h p → ¬ IsSplit h' p := by
  decide +kernel

lemma not_isTogether_of_odd : ∀ (p : Colour → Colour) (q : Colour), ¬ Even #{i | p i = q} →
    ¬ IsTogether p := by
  decide +kernel

lemma not_isSplit_of_odd : ∀ h : Colour, h ≠ (false, false) → ∀ (p : Colour → Colour)
    (q : Colour), ¬ Even #{i | p i = q} → ¬ IsSplit h p := by
  decide +kernel

lemma moment_of_isTogether (u v : ι → V) (x : Colour → V) {p : Colour → Colour}
    (hp : IsTogether p) :
    moment u v x p = (2 ^ 4) ^ Fintype.card V * colourCount u v x together := by
  obtain ⟨σ, rfl⟩ := exists_perm_of_isTogether p hp
  rw [moment_perm, moment_eq]

lemma moment_of_isSplit (u v : ι → V) (x : Colour → V) {h : Colour} (hh : h ≠ (false, false))
    {p : Colour → Colour} (hp : IsSplit h p) :
    moment u v x p = (2 ^ 4) ^ Fintype.card V * colourCount u v x (split h) := by
  rw [← moment_eq, ← moment_perm u v x (split h)]
  exact congrArg _ (funext (eq_perm_of_isSplit h hh p hp))

lemma sum_walsh_isTogether :
    ∑ p : Colour → Colour, (∏ i, walsh i (p i)) * (if IsTogether p then 1 else 0) = -4 := by
  decide +kernel

lemma sum_walsh_isSplit : ∀ h : Colour, h ≠ (false, false) →
    ∑ p : Colour → Colour, (∏ i, walsh i (p i)) * (if IsSplit h p then 1 else 0) = 4 := by
  decide +kernel

/-- **The four-colour inequality.** On any finite multigraph and for any four marks, the number of
colourings with all marks in one colour is at most the Euclidean norm of the three numbers of
colourings with the marks split into two pairs. -/
theorem sq_colourCount_together_le (u v : ι → V) (x : Colour → V) :
    colourCount u v x together ^ 2 ≤ colourCount u v x (split (true, false)) ^ 2
      + colourCount u v x (split (false, true)) ^ 2
      + colourCount u v x (split (true, true)) ^ 2 := by
  set L := colourCount u v x together with hL
  set R : Colour → ℕ := fun h => colourCount u v x (split h) with hR
  set M : ℤ := (2 ^ 4) ^ Fintype.card V with hM
  have hm : ∀ p, (moment u v x p) ^ 2 = M ^ 2 *
      ((if IsTogether p then 1 else 0) * (L : ℤ) ^ 2
        + (if IsSplit (true, false) p then 1 else 0) * (R (true, false) : ℤ) ^ 2
        + (if IsSplit (false, true) p then 1 else 0) * (R (false, true) : ℤ) ^ 2
        + (if IsSplit (true, true) p then 1 else 0) * (R (true, true) : ℤ) ^ 2) := by
    intro p
    have e0 : IsTogether p → ¬ IsSplit (true, false) p ∧ ¬ IsSplit (false, true) p
        ∧ ¬ IsSplit (true, true) p := fun h =>
      ⟨not_isSplit_of_isTogether _ (by decide) p h, not_isSplit_of_isTogether _ (by decide) p h,
        not_isSplit_of_isTogether _ (by decide) p h⟩
    have e1 : IsSplit (true, false) p → ¬ IsSplit (false, true) p ∧ ¬ IsSplit (true, true) p :=
      fun h => ⟨not_isSplit_of_isSplit _ _ (by decide) p h,
        not_isSplit_of_isSplit _ _ (by decide) p h⟩
    have e2 : IsSplit (false, true) p → ¬ IsSplit (true, true) p :=
      not_isSplit_of_isSplit _ _ (by decide) p
    rcases mark_cases p with h | h | h | h | h
    · obtain ⟨h1, h2, h3⟩ := e0 h
      rw [moment_of_isTogether u v x h, ite_eq_left h, ite_eq_right h1, ite_eq_right h2,
        ite_eq_right h3]
      ring
    · obtain ⟨h2, h3⟩ := e1 h
      rw [moment_of_isSplit u v x (by decide) h, ite_eq_left h, ite_eq_right h2, ite_eq_right h3,
        ite_eq_right fun h0 => (e0 h0).1 h]
      ring
    · rw [moment_of_isSplit u v x (by decide) h, ite_eq_left h, ite_eq_right (e2 h),
        ite_eq_right fun h0 => (e0 h0).2.1 h, ite_eq_right fun h0 => (e1 h0).1 h]
      ring
    · rw [moment_of_isSplit u v x (by decide) h, ite_eq_left h,
        ite_eq_right fun h0 => (e0 h0).2.2 h, ite_eq_right fun h0 => (e1 h0).2 h,
        ite_eq_right fun h0 => e2 h0 h]
      ring
    · obtain ⟨q, hq⟩ := h
      have h0 := not_isTogether_of_odd p q hq
      have h1 := not_isSplit_of_odd (true, false) (by decide) p q hq
      have h2 := not_isSplit_of_odd (false, true) (by decide) p q hq
      have h3 := not_isSplit_of_odd (true, true) (by decide) p q hq
      rw [moment_eq, colourCount_eq_zero u v x p q hq, ite_eq_right h0, ite_eq_right h1,
        ite_eq_right h2, ite_eq_right h3]
      simp
  have hpos := sum_walsh_mul_sq_moment_nonneg u v x
  have hsum : ∑ p : Colour → Colour, (∏ i, walsh i (p i)) * moment u v x p ^ 2
      = M ^ 2 * (4 * ((R (true, false) : ℤ) ^ 2 + (R (false, true) : ℤ) ^ 2
        + (R (true, true) : ℤ) ^ 2 - (L : ℤ) ^ 2)) := by
    have : ∀ p : Colour → Colour, (∏ i, walsh i (p i)) * moment u v x p ^ 2 = M ^ 2 * (
        ((∏ i, walsh i (p i)) * (if IsTogether p then 1 else 0)) * (L : ℤ) ^ 2
        + ((∏ i, walsh i (p i)) * (if IsSplit (true, false) p then 1 else 0))
          * (R (true, false) : ℤ) ^ 2
        + ((∏ i, walsh i (p i)) * (if IsSplit (false, true) p then 1 else 0))
          * (R (false, true) : ℤ) ^ 2
        + ((∏ i, walsh i (p i)) * (if IsSplit (true, true) p then 1 else 0))
          * (R (true, true) : ℤ) ^ 2) := fun p => by rw [hm]; ring
    simp_rw [this]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul,
      sum_walsh_isTogether, sum_walsh_isSplit _ (by decide), sum_walsh_isSplit _ (by decide),
      sum_walsh_isSplit _ (by decide)]
    ring
  rw [hsum] at hpos
  have h4 := nonneg_of_mul_nonneg_right hpos (by positivity)
  have : (L : ℤ) ^ 2 ≤ (R (true, false) : ℤ) ^ 2 + (R (false, true) : ℤ) ^ 2
      + (R (true, true) : ℤ) ^ 2 := by linarith
  exact_mod_cast this

end StatMech.Ising.FourCurrents
