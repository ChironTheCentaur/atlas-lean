/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawPolar
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.ContinuumLawFamily

/-!
# A Supported Test Family Closed Under Signed Sums

The product bound `polar_law` (Qiu, arXiv:2612.26587, Lemma `lem:sparse`, eq. `(polar)`) asks
that the signed sums `∑ ε_ℓ X(f_ℓ)` of disjoint-support tests be coordinates of the family. The
supported family `suppFamily base` of `ContinuumLawFamily` is not closed under sums (its tests are
`f_b ∘ g⁻¹`). We enlarge the **base**: `sumBase base` has as tests the integer combinations
`∑ c f_b ∘ g⁻¹` (`b` a base index, `g ∈ symGroup`) with an explicit box `A₀`. Then
`suppFamily (sumBase base)` is again a supported family, so the group invariance
`measurePreserving_suppσ`, the reflections `suppRefl` and everything stated for a general
`TestFamily` apply unchanged.

Main results (`T = suppFamily (sumBase base)`):
* `exists_index_single`, `exists_index_of_suppFamily`: every base test, and every test of
  `suppFamily base`, is a test of `T` with the same box;
* `exists_index_signedSum`: `∑ c_ℓ T.f (j ℓ)` is a test of `T` with any box `A ≥ T.A (j ℓ)`;
* `ae_eval_eq_sum`: `x a = ∑ c_ℓ x (j ℓ)` a.e. for any supported family (boxes may differ);
* `abs_sum_le_of_disjoint`: disjoint supports keep the sup bound;
* `hsum_of_sumFamily`: **the hypothesis `hsum` of `polar_law`** from factors
  `F_ℓ = c_ℓ X(r_ℓ) + i c'_ℓ X(s_ℓ)` a.e. with disjoint supports.
-/

@[expose] public section

namespace StatMech.Ising.Scaling.Law.Polar

open Finset MeasureTheory
open StatMech.Lattice StatMech.Ising.Scaling.Transfer

variable {d : ℕ}

/-! ## Linearity of the limit coordinates on supported families -/

theorem latticeField_finsetSum {ι : Type*} (s : Finset ι) (A n : ℕ) (c : ι → ℝ)
    (f : ι → (Fin d → ℝ) → ℝ) (ω : ConfigSpace (Site d)) :
    latticeField d A n (∑ ℓ ∈ s, c ℓ • f ℓ) ω = ∑ ℓ ∈ s, c ℓ * latticeField d A n (f ℓ) ω := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h := latticeField_smul A n 0 (0 : (Fin d → ℝ) → ℝ) ω
    simpa using h
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, latticeField_add, latticeField_smul, ih]

/-- **A.e. linearity on supported families**: if `T.f a = ∑ c_ℓ T.f (j ℓ)` with every test
supported in its box and `T.A (j ℓ) ≤ T.A a`, then `x a = ∑ c_ℓ x (j ℓ)` under the limit law. -/
theorem ae_eval_eq_sum [MomentScales d] (T : TestFamily d) (hd : 2 < d)
    (hsupp : ∀ j, SupportedIn (T.A j : ℝ) (T.f j)) {J : ℕ} (a : ℕ) (j : Fin J → ℕ)
    (c : Fin J → ℝ) (hf : T.f a = fun z => ∑ ℓ, c ℓ * T.f (j ℓ) z)
    (hj : ∀ ℓ, T.A (j ℓ) ≤ T.A a) :
    ∀ᵐ x ∂(isingLaw T hd : Measure (ℕ → ℝ)), x a = ∑ ℓ, c ℓ * x (j ℓ) := by
  refine ae_mem_of_isClosed T hd (F := {x | x a = ∑ ℓ, c ℓ * x (j ℓ)})
    (isClosed_eq (continuous_apply a)
      (continuous_finsetSum _ fun ℓ _ => continuous_const.mul (continuous_apply _))) ?_
  intro n hn ω
  have hf' : T.f a = ∑ ℓ, c ℓ • T.f (j ℓ) := by
    rw [hf]; funext z; simp [Finset.sum_apply]
  simp only [Set.mem_ofPred_eq, latticeVec, hf', latticeField_finsetSum]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [latticeField_eq_of_supp (by omega)
    (supportedIn_mono (hsupp (j ℓ)) (by exact_mod_cast hj ℓ)) (hsupp (j ℓ))]

/-- **Disjoint supports keep the sup bound**: `|∑ c_ℓ f_ℓ| ≤ B` for `|c_ℓ| ≤ 1`, `|f_ℓ| ≤ B`. -/
theorem abs_sum_le_of_disjoint {J : ℕ} (f : Fin J → (Fin d → ℝ) → ℝ) (c : Fin J → ℝ)
    {B : ℝ} (hB0 : 0 ≤ B) (hc : ∀ ℓ, |c ℓ| ≤ 1) (hB : ∀ ℓ y, |f ℓ y| ≤ B)
    (hdisj : ∀ ℓ ℓ' y, ℓ ≠ ℓ' → f ℓ y ≠ 0 → f ℓ' y = 0) (y : Fin d → ℝ) :
    |∑ ℓ, c ℓ * f ℓ y| ≤ B := by
  by_cases h : ∃ ℓ, f ℓ y ≠ 0
  · obtain ⟨ℓ, hℓ⟩ := h
    rw [Finset.sum_eq_single ℓ (fun ℓ' _ hne => by rw [hdisj ℓ ℓ' y hne.symm hℓ, mul_zero])
      (fun h => absurd (Finset.mem_univ ℓ) h), abs_mul]
    calc |c ℓ| * |f ℓ y| ≤ 1 * B :=
          mul_le_mul (hc ℓ) (hB ℓ y) (abs_nonneg _) zero_le_one
      _ = B := one_mul B
  · push Not at h
    simp [h, hB0]

/-! ## The signed-sum base -/

section SumBase

variable {B : Type*} (base : B → SuppBase d)

/-- The test of a signed list `[(c, b, g)]`: `z ↦ ∑ c f_b (g⁻¹ z)`. -/
noncomputable def sumTest (L : List (ℤ × B × symGroup d)) (z : Fin d → ℝ) : ℝ :=
  (L.map fun e => (e.1 : ℝ) * (base e.2.1).f (((e.2.2 : symGroup d) :
    Equiv.Perm (Fin d → ℝ))⁻¹ z)).sum

theorem sumTest_nil : sumTest base ([] : List (ℤ × B × symGroup d)) = 0 := by
  funext z; simp [sumTest]

theorem sumTest_cons (e : ℤ × B × symGroup d) (L : List (ℤ × B × symGroup d)) (z : Fin d → ℝ) :
    sumTest base (e :: L) z = (e.1 : ℝ) * (base e.2.1).f (((e.2.2 : symGroup d) :
      Equiv.Perm (Fin d → ℝ))⁻¹ z) + sumTest base L z := by
  simp [sumTest]

theorem sumTest_append (L₁ L₂ : List (ℤ × B × symGroup d)) (z : Fin d → ℝ) :
    sumTest base (L₁ ++ L₂) z = sumTest base L₁ z + sumTest base L₂ z := by
  simp [sumTest]

theorem sumTest_scale (k : ℤ) (L : List (ℤ × B × symGroup d)) (z : Fin d → ℝ) :
    sumTest base (L.map fun e => (k * e.1, e.2)) z = k * sumTest base L z := by
  induction L with
  | nil => simp [sumTest]
  | cons e L ih =>
    rw [List.map_cons, sumTest_cons, sumTest_cons, ih]; push_cast; ring

theorem sumTest_push (h : symGroup d) (L : List (ℤ × B × symGroup d)) (z : Fin d → ℝ) :
    sumTest base (L.map fun e => (e.1, e.2.1, h * e.2.2)) z =
      sumTest base L (((h : symGroup d) : Equiv.Perm (Fin d → ℝ))⁻¹ z) := by
  induction L with
  | nil => simp [sumTest]
  | cons e L ih =>
    rw [List.map_cons, sumTest_cons, sumTest_cons, ih]
    simp [mul_inv_rev, Equiv.Perm.mul_apply]

theorem continuous_sumTest (L : List (ℤ × B × symGroup d)) : Continuous (sumTest base L) := by
  induction L with
  | nil => rw [sumTest_nil]; exact continuous_const
  | cons e L ih =>
    have he : Continuous fun z => (e.1 : ℝ) * (base e.2.1).f (((e.2.2 : symGroup d) :
        Equiv.Perm (Fin d → ℝ))⁻¹ z) :=
      continuous_const.mul ((base e.2.1).cont.comp
        (isNormIso_of_mem_symGroup (inv_mem e.2.2.2)).continuous)
    exact (he.add ih).congr fun z => (sumTest_cons base e L z).symm

theorem bdd_sumTest (L : List (ℤ × B × symGroup d)) : ∃ M, ∀ y, |sumTest base L y| ≤ M := by
  induction L with
  | nil => exact ⟨0, fun y => by simp [sumTest_nil]⟩
  | cons e L ih =>
    obtain ⟨M, hM⟩ := ih
    obtain ⟨M', hM'⟩ := (base e.2.1).bdd
    refine ⟨|(e.1 : ℝ)| * M' + M, fun y => ?_⟩
    rw [sumTest_cons]
    refine (abs_add_le _ _).trans (add_le_add ?_ (hM y))
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hM' _) (abs_nonneg _)

theorem sumTest_flatMap {ι : Type*} (L : List ι) (G : ι → List (ℤ × B × symGroup d))
    (z : Fin d → ℝ) : sumTest base (L.flatMap G) z = (L.map fun i => sumTest base (G i) z).sum := by
  induction L with
  | nil => simp [sumTest]
  | cons i L ih => rw [List.flatMap_cons, sumTest_append, ih, List.map_cons, List.sum_cons]

/-- The indices of the signed-sum base: an explicit box `A₀ ≥ 1` and a signed list whose test is
supported in that box. -/
def SumIdx : Type _ :=
  {p : ℕ × List (ℤ × B × symGroup d) // 1 ≤ p.1 ∧ SupportedIn (p.1 : ℝ) (sumTest base p.2)}

variable [Countable B]

instance : Countable (SumIdx base) := by unfold SumIdx; infer_instance

/-- **The signed-sum base** of a supported base. -/
noncomputable def sumBase : SumIdx base → SuppBase d := fun p =>
  { A := p.1.1
    f := sumTest base p.1.2
    one_le := p.2.1
    cont := continuous_sumTest base p.1.2
    bdd := bdd_sumTest base p.1.2
    supp := p.2.2 }

/-- The signed list of an index of `suppFamily (sumBase base)`. -/
noncomputable def entries (j : ℕ) : List (ℤ × B × symGroup d) :=
  match orbitEquiv (symGroup d) (SumIdx base) j with
  | .inl (p, h) => p.1.2.map fun e => (e.1, e.2.1, h * e.2.2)
  | .inr _ => []

theorem f_eq_sumTest (j : ℕ) :
    (suppFamily (sumBase base)).f j = sumTest base (entries base j) := by
  funext z
  simp only [suppFamily, orbitFamily_f, entries]
  rcases orbitEquiv (symGroup d) (SumIdx base) j with ⟨p, h⟩ | n
  · simp only [orbitF]
    rw [sumTest_push]
    rfl
  · simp [orbitF, sumTest]

/-- **Signed sums are tests**: for indices `j ℓ` of `T = suppFamily (sumBase base)` with boxes
`≤ A` and integer coefficients `c ℓ`, some index has box exactly `A` and test `∑ c_ℓ T.f (j ℓ)`. -/
theorem exists_index_signedSum {J : ℕ} (j : Fin J → ℕ) (c : Fin J → ℤ) {A : ℕ} (hA : 1 ≤ A)
    (hj : ∀ ℓ, (suppFamily (sumBase base)).A (j ℓ) ≤ A) :
    ∃ a, (suppFamily (sumBase base)).A a = A ∧
      (suppFamily (sumBase base)).f a =
        fun z => ∑ ℓ, (c ℓ : ℝ) * (suppFamily (sumBase base)).f (j ℓ) z := by
  set T := suppFamily (sumBase base) with hT
  set L : List (ℤ × B × symGroup d) :=
    (List.finRange J).flatMap fun ℓ => (entries base (j ℓ)).map fun e => (c ℓ * e.1, e.2) with hL
  have hLz : ∀ z, sumTest base L z = ∑ ℓ, (c ℓ : ℝ) * T.f (j ℓ) z := by
    intro z
    rw [hL, sumTest_flatMap, Fin.sum_univ_def]
    congr 1
    refine List.map_congr_left fun ℓ _ => ?_
    rw [sumTest_scale, hT, f_eq_sumTest]
  have hsupp : SupportedIn (A : ℝ) (sumTest base L) := by
    intro y hy i
    rw [hLz] at hy
    obtain ⟨ℓ, _, hℓ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
    have hfℓ : T.f (j ℓ) y ≠ 0 := fun h0 => hℓ (by rw [h0, mul_zero])
    exact ((suppFamily_supportedIn (sumBase base) (j ℓ)) y hfℓ i).trans
      (by exact_mod_cast hj ℓ)
  let p : SumIdx base := ⟨(A, L), hA, hsupp⟩
  refine ⟨(orbitEquiv (symGroup d) (SumIdx base)).symm (.inl (p, 1)), ?_, ?_⟩
  · simp [hT, suppFamily, orbitFamily_A, orbitA, sumBase, p]
  · funext z
    simp only [hT, suppFamily, orbitFamily_f, Equiv.apply_symm_apply, orbitF]
    simp only [OneMemClass.coe_one, inv_one, Equiv.Perm.coe_one, id_eq]
    exact hLz z

/-- Every base test is a test of `suppFamily (sumBase base)`, with the same box. -/
theorem exists_index_single (b : B) :
    ∃ j, (suppFamily (sumBase base)).A j = (base b).A ∧
      (suppFamily (sumBase base)).f j = (base b).f := by
  have hL : sumTest base [((1 : ℤ), b, (1 : symGroup d))] = (base b).f := by
    funext z; simp [sumTest]; rfl
  let p : SumIdx base := ⟨((base b).A, [((1 : ℤ), b, (1 : symGroup d))]), (base b).one_le,
    by rw [hL]; exact (base b).supp⟩
  obtain ⟨j, hjA, hjf⟩ := exists_index_suppBase (sumBase base) p
  exact ⟨j, hjA, hjf.trans hL⟩

/-- Every test of `suppFamily base` is a test of `suppFamily (sumBase base)`, with the same box
(so existence and density statements transfer). -/
theorem exists_index_of_suppFamily (j' : ℕ) :
    ∃ j, (suppFamily (sumBase base)).A j = (suppFamily base).A j' ∧
      (suppFamily (sumBase base)).f j = (suppFamily base).f j' := by
  obtain ⟨L, hL⟩ : ∃ L : List (ℤ × B × symGroup d), sumTest base L = (suppFamily base).f j' := by
    simp only [suppFamily, orbitFamily_f]
    rcases orbitEquiv (symGroup d) B j' with ⟨b, g⟩ | n
    · exact ⟨[((1 : ℤ), b, g)], by funext z; simp [sumTest, orbitF]⟩
    · exact ⟨[], by funext z; simp [sumTest, orbitF]⟩
  have hA1 : 1 ≤ (suppFamily base).A j' := (suppFamily base).one_le j'
  let p : SumIdx base := ⟨((suppFamily base).A j', L), hA1,
    by rw [hL]; exact suppFamily_supportedIn base j'⟩
  obtain ⟨j, hjA, hjf⟩ := exists_index_suppBase (sumBase base) p
  exact ⟨j, hjA, hjf.trans hL⟩

/-- **The hypothesis `hsum` of `polar_law` on `suppFamily (sumBase base)`**: if each factor is
`F_ℓ = c_ℓ X(r_ℓ) + i c'_ℓ X(s_ℓ)` a.e. (`|c|, |c'| ≤ 1`), the tests `r_ℓ` (resp. `s_ℓ`) have
boxes `≤ A`, sup bound `B` and pairwise disjoint supports, then every signed sum of the factors is
`X(a) + i X(b)` a.e. for tests `a, b` of box `A` and sup bound `B`. -/
theorem hsum_of_sumFamily [MomentScales d]
    (hd : 2 < d) {J : ℕ} (F : Fin J → (ℕ → ℝ) → ℂ) (r s : Fin J → ℕ)
    (c c' : Fin J → ℤ) (hc : ∀ ℓ, |c ℓ| ≤ 1) (hc' : ∀ ℓ, |c' ℓ| ≤ 1) {A : ℕ} (hA : 1 ≤ A)
    {Bd : ℝ} (hB0 : 0 ≤ Bd)
    (hrA : ∀ ℓ, (suppFamily (sumBase base)).A (r ℓ) ≤ A)
    (hsA : ∀ ℓ, (suppFamily (sumBase base)).A (s ℓ) ≤ A)
    (hrB : ∀ ℓ y, |(suppFamily (sumBase base)).f (r ℓ) y| ≤ Bd)
    (hsB : ∀ ℓ y, |(suppFamily (sumBase base)).f (s ℓ) y| ≤ Bd)
    (hrd : ∀ ℓ ℓ' y, ℓ ≠ ℓ' → (suppFamily (sumBase base)).f (r ℓ) y ≠ 0 →
      (suppFamily (sumBase base)).f (r ℓ') y = 0)
    (hsd : ∀ ℓ ℓ' y, ℓ ≠ ℓ' → (suppFamily (sumBase base)).f (s ℓ) y ≠ 0 →
      (suppFamily (sumBase base)).f (s ℓ') y = 0)
    (hF : ∀ ℓ, F ℓ =ᵐ[(isingLaw (suppFamily (sumBase base)) hd : Measure (ℕ → ℝ))]
      fun x => (c ℓ : ℂ) * (x (r ℓ) : ℂ) + Complex.I * ((c' ℓ : ℂ) * (x (s ℓ) : ℂ))) :
    ∀ ε : Fin J → Bool, ∃ a b : ℕ, (suppFamily (sumBase base)).A a = A ∧
      (suppFamily (sumBase base)).A b = A ∧ (∀ y, |(suppFamily (sumBase base)).f a y| ≤ Bd) ∧
      (∀ y, |(suppFamily (sumBase base)).f b y| ≤ Bd) ∧
      (fun x => ∑ ℓ, sgn (ε ℓ) * F ℓ x) =ᵐ[(isingLaw (suppFamily (sumBase base)) hd :
        Measure (ℕ → ℝ))] fun x => (x a : ℂ) + Complex.I * x b := by
  intro ε
  set T := suppFamily (sumBase base) with hT
  let e : Fin J → ℤ := fun ℓ => (if ε ℓ then 1 else -1) * c ℓ
  let e' : Fin J → ℤ := fun ℓ => (if ε ℓ then 1 else -1) * c' ℓ
  have he : ∀ ℓ, |((e ℓ : ℤ) : ℝ)| ≤ 1 := fun ℓ => by
    have : |(c ℓ : ℝ)| ≤ 1 := by exact_mod_cast hc ℓ
    simp only [e]; split_ifs <;> push_cast <;> simpa [abs_neg] using this
  have he' : ∀ ℓ, |((e' ℓ : ℤ) : ℝ)| ≤ 1 := fun ℓ => by
    have : |(c' ℓ : ℝ)| ≤ 1 := by exact_mod_cast hc' ℓ
    simp only [e']; split_ifs <;> push_cast <;> simpa [abs_neg] using this
  obtain ⟨a, haA, haf⟩ := exists_index_signedSum base r e hA hrA
  obtain ⟨b, hbA, hbf⟩ := exists_index_signedSum base s e' hA hsA
  refine ⟨a, b, haA, hbA, ?_, ?_, ?_⟩
  · intro y; rw [haf]
    exact abs_sum_le_of_disjoint (fun ℓ => T.f (r ℓ)) _ hB0 he hrB hrd y
  · intro y; rw [hbf]
    exact abs_sum_le_of_disjoint (fun ℓ => T.f (s ℓ)) _ hB0 he' hsB hsd y
  have hsupp := suppFamily_supportedIn (sumBase base)
  have ha := ae_eval_eq_sum T hd hsupp a r (fun ℓ => (e ℓ : ℝ)) haf (fun ℓ => haA ▸ hrA ℓ)
  have hb := ae_eval_eq_sum T hd hsupp b s (fun ℓ => (e' ℓ : ℝ)) hbf (fun ℓ => hbA ▸ hsA ℓ)
  filter_upwards [ae_all_iff.2 hF, ha, hb] with x hx hxa hxb
  rw [hxa, hxb]
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [hx ℓ]
  simp only [e, e']
  cases ε ℓ <;> simp [sgn]
  ring

end SumBase

end StatMech.Ising.Scaling.Law.Polar
